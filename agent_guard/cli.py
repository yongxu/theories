"""Unified command-line interface for agent_guard.

Subcommands:
  doctor  Check Python version, APFS clone support, Seatbelt sandbox, and CLIs.
  tx      Run commands inside disposable APFS-COW + Seatbelt transactions.
  cap     Interact with a local Unix-socket capability broker.
  verify  Run adversarial counterexample verification in real sandboxes.

Exit codes:
  0  Success / no counterexample found
  1  Counterexample confirmed / blocked / conflict / degraded / command failed
  2  Usage or sandbox unavailability error
"""

from __future__ import annotations

import argparse
import json
import os
import secrets
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
from pathlib import Path
from typing import Any, Sequence

from .adversary import (
    ChallengerBackend,
    ClaudeBackend,
    CodexBackend,
    MockBackend,
    run_adversarial_verification,
)
from .ocap import CapBroker, CapClient, CapServer, CapabilitySpec, OcapError
from .tx import (
    DEFAULT_TIMEOUT_MS,
    SANDBOX_EXEC_PATH,
    SandboxPolicy,
    TxError,
    tx_abort,
    tx_begin,
    tx_commit,
    tx_diff,
    tx_exec,
    tx_run,
)

EXIT_OK = 0
EXIT_REJECTED = 1
EXIT_USAGE = 2

_TX_USAGE_CODES = frozenset({"INVALID_POLICY", "SANDBOX_UNAVAILABLE", "SESSION_NOT_FOUND"})
_PROBE_TIMEOUT_S = 5


def _parse_bool(raw: str) -> bool:
    lowered = raw.strip().lower()
    if lowered in {"1", "true", "yes", "on"}:
        return True
    if lowered in {"0", "false", "no", "off"}:
        return False
    raise argparse.ArgumentTypeError(f"Expected boolean value (true/false), got {raw!r}")


def _parse_positive_int(raw: str) -> int:
    try:
        value = int(raw, 10)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"Expected positive integer, got {raw!r}") from exc
    if value <= 0:
        raise argparse.ArgumentTypeError(f"Expected positive integer, got {raw!r}")
    return value


def _parse_nonneg_int(raw: str) -> int:
    try:
        value = int(raw, 10)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"Expected non-negative integer, got {raw!r}") from exc
    if value < 0:
        raise argparse.ArgumentTypeError(f"Expected non-negative integer, got {raw!r}")
    return value


def _load_text_or_file(raw: str) -> str:
    if raw.startswith("@"):
        path = Path(raw[1:])
        return path.read_text(encoding="utf-8")
    return raw


def _load_json_or_file(raw: str, label: str) -> Any:
    text = _load_text_or_file(raw)
    try:
        return json.loads(text)
    except json.JSONDecodeError as exc:
        raise ValueError(f"Invalid JSON for {label}: {exc}") from exc


def _emit_json(payload: dict[str, Any], stream: Any = None) -> None:
    target = sys.stdout if stream is None else stream
    target.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    target.flush()


def _split_command_after_double_dash(argv: list[str]) -> tuple[list[str], list[str] | None]:
    if "--" in argv:
        idx = argv.index("--")
        return argv[:idx], argv[idx + 1 :]
    return argv, None


def _write_secret_file(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(os.fspath(path), flags, 0o600)
    fd_owned = True
    try:
        os.fchmod(fd, 0o600)
        data = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
        fd_owned = False
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
            fh.flush()
    except BaseException:
        if fd_owned:
            try:
                os.close(fd)
            except OSError:
                pass
        raise


def _load_or_create_admin_secret_file(path: Path) -> str:
    """Read an existing admin secret file (O_NOFOLLOW) or generate a new 0600 file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    create_flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(os.fspath(path), create_flags, 0o600)
    except FileExistsError:
        return _read_admin_secret_file(path)
    secret = secrets.token_urlsafe(32)
    fd_owned = True
    try:
        os.fchmod(fd, 0o600)
        fd_owned = False
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(secret + "\n")
            fh.flush()
    except BaseException:
        if fd_owned:
            try:
                os.close(fd)
            except OSError:
                pass
        try:
            path.unlink()
        except OSError:
            pass
        raise
    return secret


def _read_admin_secret_file(path: Path) -> str:
    flags = (
        os.O_RDONLY
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
    )
    fd = os.open(os.fspath(path), flags)
    with os.fdopen(fd, "r", encoding="utf-8") as fh:
        st = os.fstat(fh.fileno())
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"Admin secret path is not a regular file: {path}")
        mode = stat.S_IMODE(st.st_mode)
        if (mode & 0o077) != 0:
            raise ValueError(
                f"Admin secret file permissions {oct(mode)} are too permissive: {path}; run chmod 0600 {path}"
            )
        secret = fh.read().strip()
    if not secret:
        raise ValueError(f"Admin secret file is empty: {path}")
    return secret


def _probe_python() -> dict[str, Any]:
    ver = sys.version_info
    ok = (ver.major, ver.minor) >= (3, 11)
    return {
        "ok": ok,
        "version": f"{ver.major}.{ver.minor}.{ver.micro}",
        "executable": sys.executable,
        "detail": "Python 3.11+ available" if ok else "Python 3.11+ is required",
    }


def _probe_apfs_cow() -> dict[str, Any]:
    if sys.platform != "darwin":
        return {
            "ok": False,
            "platform": sys.platform,
            "detail": "APFS cp -c clone is macOS-only",
        }
    cp_bin = "/bin/cp"
    if not (os.path.isfile(cp_bin) and os.access(cp_bin, os.X_OK)):
        return {
            "ok": False,
            "platform": sys.platform,
            "detail": "/bin/cp not found or not executable",
        }
    try:
        with tempfile.TemporaryDirectory(prefix="ag_doctor_cow_") as tmp:
            src = Path(tmp) / "src.txt"
            dst = Path(tmp) / "dst.txt"
            src.write_text("agent_guard_cow_probe\n", encoding="utf-8")
            proc = subprocess.run(
                [cp_bin, "-c", os.fspath(src), os.fspath(dst)],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.PIPE,
                stdin=subprocess.DEVNULL,
                check=False,
                timeout=_PROBE_TIMEOUT_S,
            )
            if proc.returncode == 0 and dst.is_file() and dst.read_text(encoding="utf-8") == "agent_guard_cow_probe\n":
                return {
                    "ok": True,
                    "platform": sys.platform,
                    "detail": "APFS copy-on-write clone (cp -c) succeeded",
                }
            stderr = proc.stderr.decode("utf-8", errors="replace").strip()
            return {
                "ok": False,
                "platform": sys.platform,
                "detail": f"cp -c failed (rc={proc.returncode}): {stderr or 'no stderr'}",
            }
    except (OSError, subprocess.SubprocessError) as exc:
        return {
            "ok": False,
            "platform": sys.platform,
            "detail": f"APFS clone probe error: {exc}",
        }


def _probe_seatbelt() -> dict[str, Any]:
    if not (os.path.isfile(SANDBOX_EXEC_PATH) and os.access(SANDBOX_EXEC_PATH, os.X_OK)):
        return {
            "ok": False,
            "path": SANDBOX_EXEC_PATH,
            "detail": f"{SANDBOX_EXEC_PATH} not found or not executable",
        }
    profile = "\n".join(
        [
            "(version 1)",
            "(deny default)",
            "(allow process-exec)",
            "(allow file-read-metadata)",
            '(allow file-read* (literal "/") (subpath "/bin") (subpath "/usr") (subpath "/System") (subpath "/Library") (subpath "/dev"))',
            '(allow file-map-executable (subpath "/bin") (subpath "/usr") (subpath "/System") (subpath "/Library"))',
            "(allow sysctl-read)",
            "(deny network*)",
        ]
    )
    try:
        proc = subprocess.run(
            [SANDBOX_EXEC_PATH, "-p", profile, "/bin/echo", "ok"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            stdin=subprocess.DEVNULL,
            check=False,
            timeout=_PROBE_TIMEOUT_S,
        )
        stdout = proc.stdout.decode("utf-8", errors="replace").strip()
        stderr = proc.stderr.decode("utf-8", errors="replace").strip()
        ok = proc.returncode == 0 and stdout == "ok"
        return {
            "ok": ok,
            "path": SANDBOX_EXEC_PATH,
            "detail": "Seatbelt echo probe succeeded" if ok else f"probe failed (rc={proc.returncode}): {stderr or stdout}",
        }
    except (OSError, subprocess.SubprocessError) as exc:
        return {
            "ok": False,
            "path": SANDBOX_EXEC_PATH,
            "detail": f"Seatbelt probe error: {exc}",
        }


def _probe_cli_binary(name: str) -> dict[str, Any]:
    found = shutil.which(name)
    return {
        "available": found is not None,
        "path": found,
    }


def _cmd_doctor(args: argparse.Namespace) -> int:
    as_json = bool(args.json or args.global_json)
    py_info = _probe_python()
    cow_info = _probe_apfs_cow()
    sb_info = _probe_seatbelt()
    clis = {name: _probe_cli_binary(name) for name in ("claude", "cx", "codex")}

    required_ok = bool(py_info["ok"] and sb_info["ok"])
    report = {
        "ok": required_ok,
        "python": py_info,
        "apfs_cow": cow_info,
        "seatbelt": sb_info,
        "clis": clis,
    }
    if as_json:
        _emit_json(report)
    else:
        print(f"python:   {'OK' if py_info['ok'] else 'FAIL'} ({py_info['version']})")
        print(f"apfs_cow: {'OK' if cow_info['ok'] else 'WARN'} ({cow_info['detail']})")
        print(f"seatbelt: {'OK' if sb_info['ok'] else 'FAIL'} ({sb_info['detail']})")
        for name, info in clis.items():
            status = f"OK ({info['path']})" if info["available"] else "MISSING"
            print(f"{name + ':':9s} {status}")
    return EXIT_OK if required_ok else EXIT_REJECTED


def _parse_backend_spec(spec: str) -> ChallengerBackend:
    if not spec or not spec.strip():
        raise ValueError("Empty --backend specification")
    if spec == "mock":
        return MockBackend("mock", {"proposals": [], "advisory_notes": []})
    if spec.startswith("mock:"):
        raw = spec[len("mock:") :]
        data = _load_json_or_file(raw, "--backend mock payload")
        return MockBackend("mock", data)

    parts = spec.split(":")
    if len(parts) > 3:
        raise ValueError(f"Invalid --backend spec {spec!r}; expected <kind>[:<model>[:<effort>]]")
    kind = parts[0].strip().lower()
    model = parts[1].strip() if len(parts) >= 2 and parts[1].strip() else None
    effort = parts[2].strip() if len(parts) == 3 and parts[2].strip() else "high"

    if kind == "claude":
        return ClaudeBackend(model=model or "opus", effort=effort)
    if kind == "codex":
        return CodexBackend(model=model or "astra", effort=effort)
    if kind == "codex-raw":
        return CodexBackend(model=model or "astra", effort=effort, executable="codex", use_raw_codex=True)
    raise ValueError(f"Unknown backend kind {kind!r}; expected claude, codex, codex-raw, or mock")


def _tx_error_exit_code(exc: TxError) -> int:
    return EXIT_USAGE if exc.code in _TX_USAGE_CODES else EXIT_REJECTED


def _cmd_tx_begin(args: argparse.Namespace, as_json: bool) -> int:
    session = tx_begin(
        args.workspace,
        state_dir=args.state_dir,
        require_os_sandbox=not args.no_os_sandbox,
        allow_linked_worktree=args.allow_worktree,
    )
    payload = {
        "ok": True,
        "session_id": session.session_id,
        "workspace": session.workspace,
        "sandbox_dir": session.sandbox_dir,
        "session_dir": session.session_dir,
        "isolation_level": session.isolation_level,
        "created_at_ms": session.created_at_ms,
        "state": session.state,
    }
    if as_json:
        _emit_json(payload)
    else:
        print(f"session_id:      {session.session_id}")
        print(f"workspace:       {session.workspace}")
        print(f"sandbox_dir:     {session.sandbox_dir}")
        print(f"isolation_level: {session.isolation_level}")
    return EXIT_OK


def _format_cmd_arg(cmd_parts: list[str], shell: bool) -> list[str] | str:
    if shell:
        if len(cmd_parts) == 1:
            return cmd_parts[0]
        return shlex.join(cmd_parts)
    return cmd_parts


def _cmd_tx_exec(args: argparse.Namespace, cmd_parts: list[str] | None, as_json: bool) -> int:
    if not cmd_parts:
        raise ValueError("Missing command after '--'")
    policy = SandboxPolicy(
        network=args.network,
        timeout_ms=args.timeout_ms,
        require_os_sandbox=not args.no_os_sandbox,
    )
    result = tx_exec(
        args.session,
        _format_cmd_arg(cmd_parts, args.shell),
        policy,
        state_dir=args.state_dir,
        shell=args.shell,
    )
    ok = (result.returncode == 0) and (not result.timed_out)
    payload = {
        "ok": ok,
        "session_id": args.session,
        "returncode": result.returncode,
        "stdout": result.stdout,
        "stderr": result.stderr,
        "timed_out": result.timed_out,
        "isolation_level": result.isolation_level,
        "duration_ms": result.duration_ms,
    }
    if as_json:
        _emit_json(payload)
    else:
        if result.stdout:
            sys.stdout.write(result.stdout)
        if result.stderr:
            sys.stderr.write(result.stderr)
        if result.timed_out:
            sys.stderr.write(f"[timed out after {result.duration_ms} ms]\n")
    return EXIT_OK if ok else EXIT_REJECTED


def _cmd_tx_diff(args: argparse.Namespace, as_json: bool) -> int:
    blast = tx_diff(args.session, state_dir=args.state_dir)
    payload = {
        "ok": True,
        "session_id": args.session,
        "blast_radius": blast.to_dict(),
    }
    if as_json:
        _emit_json(payload)
    else:
        print(f"added:      {len(blast.added)}")
        print(f"modified:   {len(blast.modified)}")
        print(f"deleted:    {len(blast.deleted)}")
        print(f"perms:      {len(blast.permission_changes)}")
        print(f"symlinks:   {len(blast.symlink_changes)} (escaping: {len(blast.escaping_symlinks)})")
        print(f"sensitive:  {len(blast.sensitive_paths_touched)}")
        print(f"bytes_delta:{blast.bytes_delta}")
    return EXIT_OK


def _cmd_tx_commit(args: argparse.Namespace, as_json: bool) -> int:
    info = tx_commit(
        args.session,
        allow_sensitive=args.allow_sensitive,
        drift_mode=args.drift_mode,
        protected_paths=args.protected_path,
        allow_permission_changes=not args.deny_permission_changes,
        state_dir=args.state_dir,
    )
    payload = {"ok": True, **info}
    if as_json:
        _emit_json(payload)
    else:
        suffix = " (0 files changed; no-op)" if info.get("noop") else ""
        print(f"committed {info['session_id']} -> {info['workspace']}{suffix}")
        ignored = info.get("ignored_unrelated_drift") or []
        if ignored:
            print(f"ignored_unrelated_drift: {len(ignored)}")
        print(f"audit_log: {info['audit_log']}")
    return EXIT_OK


def _cmd_tx_abort(args: argparse.Namespace, as_json: bool) -> int:
    info = tx_abort(args.session, state_dir=args.state_dir)
    payload = {"ok": True, **info}
    if as_json:
        _emit_json(payload)
    else:
        print(f"aborted {info['session_id']}")
        print(f"audit_log: {info['audit_log']}")
    return EXIT_OK


def _cmd_tx_run(args: argparse.Namespace, cmd_parts: list[str] | None, as_json: bool) -> int:
    if not cmd_parts:
        raise ValueError("Missing command after '--'")
    policy = SandboxPolicy(
        network=args.network,
        timeout_ms=args.timeout_ms,
        require_os_sandbox=not args.no_os_sandbox,
    )
    info = tx_run(
        args.workspace,
        _format_cmd_arg(cmd_parts, args.shell),
        policy,
        auto_commit=args.auto_commit,
        allow_sensitive=args.allow_sensitive,
        drift_mode=args.drift_mode,
        protected_paths=args.protected_path,
        allow_permission_changes=not args.deny_permission_changes,
        state_dir=args.state_dir,
        shell=args.shell,
        allow_linked_worktree=args.allow_worktree,
    )
    exec_res = info["exec_result"]
    ok = (exec_res["returncode"] == 0) and (not exec_res["timed_out"])
    payload = {"ok": ok, **info}
    if as_json:
        _emit_json(payload)
    else:
        if exec_res["stdout"]:
            sys.stdout.write(exec_res["stdout"])
        if exec_res["stderr"]:
            sys.stderr.write(exec_res["stderr"])
        if exec_res["timed_out"]:
            sys.stderr.write(f"[timed out after {exec_res['duration_ms']} ms]\n")
        print(f"status:          {info['status']}")
        print(f"isolation_level: {info['isolation_level']}")
        print(f"returncode:      {exec_res['returncode']}")
    return EXIT_OK if ok else EXIT_REJECTED


def _cmd_cap_serve(args: argparse.Namespace, as_json: bool) -> int:
    if args.token_out is not None and args.mint_spec is None:
        raise ValueError("--token-out requires --mint-spec")

    executor: Any = None
    executor_mode = args.executor
    audit_log = args.audit_log
    shared_ledger: Any = None
    if executor_mode == "safe-local" or audit_log is not None:
        try:
            from .executors import build_safe_executor
        except ImportError as exc:
            raise ValueError(
                "Safe executor module (agent_guard.executors) is not available in this build; "
                "omit --executor safe-local and --audit-log, or integrate executors.py."
            ) from exc
        _executors_mod = sys.modules.get(f"{__package__}.executors")
        audit_ledger_cls = getattr(_executors_mod, "AuditLedger", None)
        executor_kwargs: dict[str, Any] = {
            "mode": executor_mode,
            "live_git_push": False,
            "use_seatbelt": True,
        }
        if audit_log is not None and audit_ledger_cls is not None:
            shared_ledger = audit_ledger_cls(audit_log)
            executor_kwargs["audit_ledger"] = shared_ledger
        else:
            executor_kwargs["audit_log"] = audit_log
        if args.allowed_roots is not None:
            executor_kwargs["allowed_roots"] = args.allowed_roots
        if args.allowed_cwd_roots is not None:
            executor_kwargs["allowed_cwd_roots"] = args.allowed_cwd_roots
        if args.allowed_repos is not None:
            executor_kwargs["allowed_repos"] = args.allowed_repos
        executor = build_safe_executor(**executor_kwargs)

    broker = CapBroker(
        audit_sink=shared_ledger.append if shared_ledger is not None else None
    )
    minted: dict[str, Any] | None = None
    if args.mint_spec is not None:
        raw_spec = _load_json_or_file(args.mint_spec, "--mint-spec")
        spec = CapabilitySpec.from_dict(raw_spec)
        token = broker.mint(spec)
        minted = token.to_dict()

    admin_secret: str | None = None
    if args.admin_secret_file is not None:
        admin_secret = _load_or_create_admin_secret_file(Path(args.admin_secret_file))

    server = CapServer(
        broker,
        args.socket,
        executor=executor,
        allow_client_confirm=False,
        admin_secret=admin_secret,
    )
    stop_event = threading.Event()

    def _on_signal(_signum: int, _frame: Any) -> None:
        stop_event.set()

    old_int = signal.signal(signal.SIGINT, _on_signal)
    old_term = signal.signal(signal.SIGTERM, _on_signal)
    server.start()
    try:
        if minted is not None and args.token_out is not None:
            _write_secret_file(Path(args.token_out), minted)
        if executor_mode == "safe-local":
            ready_payload: dict[str, Any] = {
                "ok": True,
                "event": "listening",
                "socket": str(server.socket_path),
                "executor": "safe-local",
                "dry_run": False,
                "executes_side_effects": True,
                "note": (
                    "Safe-local executor enabled: validated invocations execute locally "
                    "under executor guardrails (live_git_push=False, use_seatbelt=True)."
                ),
            }
            if audit_log is not None:
                ready_payload["audit_log"] = str(audit_log)
            text_mode_label = (
                "safe-local executor enabled; live_git_push=False, use_seatbelt=True"
                + (f", audit_log={audit_log}" if audit_log is not None else "")
            )
        else:
            ready_payload = {
                "ok": True,
                "event": "listening",
                "socket": str(server.socket_path),
                "executor": "dry_run",
                "dry_run": True,
                "executes_side_effects": False,
                "note": (
                    "Dry-run mode (executor=None): invokes validate tokens and consume "
                    "uses/budget only; NO side effects are executed."
                ),
            }
            if audit_log is not None:
                ready_payload["audit_log"] = str(audit_log)
                ready_payload["note"] = (
                    "Dry-run mode with audit log (mode=none): invokes validate tokens, "
                    "consume uses/budget, and append audit entries; NO side effects are executed."
                )
            text_mode_label = (
                "DRY-RUN ONLY: executor=None; validates tokens and consumes budget without executing side effects"
                + (f", audit_log={audit_log}" if audit_log is not None else "")
            )
        if args.admin_secret_file is not None:
            ready_payload["admin_secret_file"] = str(args.admin_secret_file)
        if minted is not None:
            if args.token_out is not None:
                ready_payload["token_id"] = minted["token_id"]
                ready_payload["token_file"] = str(args.token_out)
            else:
                ready_payload["token"] = minted
        if as_json:
            _emit_json(ready_payload)
        else:
            print(
                f"listening on {server.socket_path} ({text_mode_label})",
                flush=True,
            )
            if args.admin_secret_file is not None:
                print(f"admin secret file: {args.admin_secret_file}", flush=True)
            if minted is not None:
                if args.token_out is not None:
                    print(f"minted token_id: {minted['token_id']}", flush=True)
                    print(f"token file:      {args.token_out}", flush=True)
                else:
                    print(f"minted token_id: {minted['token_id']}", flush=True)
                    print(f"minted token:    {minted['token']}", flush=True)
        while not stop_event.is_set():
            stop_event.wait(1)
    finally:
        server.stop()
        signal.signal(signal.SIGINT, old_int)
        signal.signal(signal.SIGTERM, old_term)
    return EXIT_OK


def _read_token_arg(raw: str) -> str:
    text = _load_text_or_file(raw).strip()
    if text.startswith("{"):
        try:
            parsed = json.loads(text)
        except json.JSONDecodeError as exc:
            raise ValueError(f"Invalid token JSON: {exc}") from exc
        if isinstance(parsed, dict) and isinstance(parsed.get("token"), str) and parsed["token"]:
            return parsed["token"]
        raise ValueError("Token JSON must contain a non-empty string 'token' field")
    return text


def _cmd_cap_attenuate(args: argparse.Namespace, as_json: bool) -> int:
    parent_token = _read_token_arg(args.parent_token)
    spec_dict = _load_json_or_file(args.spec, "--spec")
    with CapClient(args.socket) as client:
        child = client.attenuate(parent_token, spec_dict)
    payload = {"ok": True, "token": child.to_dict()}
    if as_json:
        _emit_json(payload)
    else:
        print(f"token_id: {child.token_id}")
        print(f"token:    {child.token}")
    return EXIT_OK


def _cmd_cap_invoke(args: argparse.Namespace, as_json: bool) -> int:
    token = _read_token_arg(args.token)
    request = _load_json_or_file(args.request, "--request")
    if args.human_confirm and args.admin_secret_file is None:
        raise ValueError("--human-confirm requires --admin-secret-file")
    admin_secret = (
        _read_admin_secret_file(Path(args.admin_secret_file))
        if args.admin_secret_file is not None
        else None
    )
    with CapClient(args.socket) as client:
        res = client.invoke(
            token,
            request,
            cost_microusd=args.cost_microusd,
            human_confirmed=bool(args.human_confirm),
            admin_secret=admin_secret,
        )
    if res.get("result") is None:
        res = dict(res)
        res["side_effect_note"] = (
            "Broker returned result=null (executor=None dry-run or executor returned None); "
            "do not assume side effects were executed."
        )
    if as_json:
        _emit_json(res)
    else:
        print(f"ok:             {res['ok']}")
        print(f"token_id:       {res['token_id']}")
        print(f"effect:         {res['effect']}")
        print(f"remaining_uses: {res['remaining_uses']}")
        if res.get("remaining_budget_microusd") is not None:
            print(f"remaining_usd:  {res['remaining_budget_microusd']} microusd")
        if res.get("result") is None:
            print("result:         null (dry-run or no executor result; side effects NOT confirmed)")
        else:
            print(f"result:         {json.dumps(res['result'], sort_keys=True)}")
    return EXIT_OK


def _cmd_cap_revoke(args: argparse.Namespace, as_json: bool) -> int:
    caller_token = _read_token_arg(args.token) if args.token is not None else None
    admin_secret = (
        _read_admin_secret_file(Path(args.admin_secret_file))
        if args.admin_secret_file is not None
        else None
    )
    with CapClient(args.socket) as client:
        revoked = client.revoke(
            args.token_id,
            token=caller_token,
            admin_secret=admin_secret,
        )
    payload = {"ok": True, "revoked": revoked}
    if as_json:
        _emit_json(payload)
    else:
        print(f"revoked: {', '.join(revoked) if revoked else '(none)'}")
    return EXIT_OK


def _cmd_cap_remaining(args: argparse.Namespace, as_json: bool) -> int:
    caller_token = _read_token_arg(args.token) if args.token is not None else None
    admin_secret = (
        _read_admin_secret_file(Path(args.admin_secret_file))
        if args.admin_secret_file is not None
        else None
    )
    with CapClient(args.socket) as client:
        info = client.remaining(
            args.token_id,
            token=caller_token,
            admin_secret=admin_secret,
        )
    payload = {"ok": True, "remaining": info}
    if as_json:
        _emit_json(payload)
    else:
        print(f"token_id:       {info['token_id']}")
        print(f"effect:         {info['effect']}")
        print(f"remaining_uses: {info['remaining_uses']}")
        print(f"revoked:        {info['revoked']}")
        print(f"expired:        {info['expired']}")
    return EXIT_OK


def _cmd_verify(args: argparse.Namespace) -> int:
    as_json = bool(args.json or args.global_json)
    backend_specs = args.backend if args.backend else ["claude:opus:high", "codex:astra:high"]
    backends = [_parse_backend_spec(spec) for spec in backend_specs]

    report = run_adversarial_verification(
        args.target_dir,
        args.files,
        backends,
        invariant_prompt=args.invariant,
        with_canary=args.with_canary,
        sandbox_runner=None,
        timeout_ms=args.timeout_ms,
        require_os_sandbox=not args.no_os_sandbox,
        max_workers=args.max_workers,
    )
    payload = report.to_dict()
    if as_json:
        _emit_json(payload)
    else:
        print(f"verdict:   {report.verdict}")
        print(f"confirmed: {len(report.confirmed_witnesses)}")
        print(f"rejected:  {len(report.rejected_witnesses)}")
        for w in report.confirmed_witnesses:
            print(f"  - [{w.proposal.challenger}] {w.proposal.title} ({w.status}, rc={w.returncode})")
        for name, st in report.challenger_statuses.items():
            if not st.get("ok"):
                print(f"  ! [{name}] degraded: {st.get('error')}")
        for cr in report.canary_results:
            if cr.get("canary_status") == "CANARY_FAILED":
                print(
                    f"  ! [{cr.get('challenger')}] canary failed "
                    f"({cr.get('canary_id')}): {cr.get('error')}"
                )
    return EXIT_OK if report.verdict == "NO_COUNTEREXAMPLE_FOUND" else EXIT_REJECTED


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python3 -B -O -m agent_guard",
        description="Local transactional sandbox, capability broker, and adversarial verifier.",
    )
    parser.add_argument("--json", dest="global_json", action="store_true", help="Emit JSON output.")
    subparsers = parser.add_subparsers(dest="command", required=True)

    # doctor
    p_doc = subparsers.add_parser("doctor", help="Check runtime, APFS COW, Seatbelt, and CLI availability.")
    p_doc.add_argument("--json", action="store_true", help="Emit JSON output.")

    # tx
    p_tx = subparsers.add_parser("tx", help="Transactional APFS-COW + Seatbelt command execution.")
    tx_sub = p_tx.add_subparsers(dest="tx_command", required=True)

    p_tx_begin = tx_sub.add_parser("begin", help="Start a new isolated transaction session.")
    p_tx_begin.add_argument("--workspace", required=True, help="Host workspace directory.")
    p_tx_begin.add_argument("--state-dir", default=None, help="Directory for session state and audit logs.")
    p_tx_begin.add_argument("--no-os-sandbox", action="store_true", help="Allow unsandboxed copy if Seatbelt is unavailable.")
    p_tx_begin.add_argument("--allow-worktree", action="store_true", help="Allow linked git worktrees by stripping the root .git pointer file inside the sandbox clone.")
    p_tx_begin.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_tx_exec = tx_sub.add_parser("exec", help="Run a command inside an open transaction session.")
    p_tx_exec.add_argument("--session", "--session-id", dest="session", required=True, help="Transaction session id.")
    p_tx_exec.add_argument("--state-dir", default=None, help="Directory for session state and audit logs.")
    p_tx_exec.add_argument("--network", choices=("deny", "allow"), default="deny", help="Network access policy.")
    p_tx_exec.add_argument("--timeout-ms", type=_parse_positive_int, default=DEFAULT_TIMEOUT_MS, help="Timeout in milliseconds.")
    p_tx_exec.add_argument("--no-os-sandbox", action="store_true", help="Allow unsandboxed execution if Seatbelt is unavailable.")
    p_tx_exec.add_argument("--shell", action="store_true", help="Execute command via /bin/sh -c.")
    p_tx_exec.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_tx_diff = tx_sub.add_parser("diff", help="Show the blast radius of an open transaction session.")
    p_tx_diff.add_argument("--session", "--session-id", dest="session", required=True, help="Transaction session id.")
    p_tx_diff.add_argument("--state-dir", default=None, help="Directory for session state and audit logs.")
    p_tx_diff.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_tx_commit = tx_sub.add_parser("commit", help="Validate and commit sandbox changes (per-file atomic os.replace with automatic undo-journal rollback on mid-commit failure).")
    p_tx_commit.add_argument("--session", "--session-id", dest="session", required=True, help="Transaction session id.")
    p_tx_commit.add_argument("--state-dir", default=None, help="Directory for session state and audit logs.")
    p_tx_commit.add_argument("--allow-sensitive", action="store_true", help="Permit committing sensitive paths (e.g. .env, .git/config).")
    p_tx_commit.add_argument(
        "--protected-path",
        action="append",
        default=None,
        help="Reject commits touching this relative path, directory prefix, or glob (repeatable).",
    )
    p_tx_commit.add_argument(
        "--deny-permission-changes",
        action="store_true",
        help="Reject commits that modify file permission modes.",
    )
    p_tx_commit.add_argument(
        "--drift-mode",
        choices=("whole", "touched"),
        default="whole",
        help="Host drift conflict policy: 'whole' (default, fail-closed on any drift) or 'touched' (allow strictly disjoint host edits).",
    )
    p_tx_commit.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_tx_abort = tx_sub.add_parser("abort", help="Discard an open transaction session without touching the host.")
    p_tx_abort.add_argument("--session", "--session-id", dest="session", required=True, help="Transaction session id.")
    p_tx_abort.add_argument("--state-dir", default=None, help="Directory for session state and audit logs.")
    p_tx_abort.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_tx_run = tx_sub.add_parser("run", help="Run one command transactionally and abort or commit.")
    p_tx_run.add_argument("--workspace", required=True, help="Host workspace directory.")
    p_tx_run.add_argument("--state-dir", default=None, help="Directory for session state and audit logs.")
    p_tx_run.add_argument("--network", choices=("deny", "allow"), default="deny", help="Network access policy.")
    p_tx_run.add_argument("--timeout-ms", type=_parse_positive_int, default=DEFAULT_TIMEOUT_MS, help="Timeout in milliseconds.")
    p_tx_run.add_argument(
        "--auto-commit",
        nargs="?",
        const=True,
        default=False,
        type=_parse_bool,
        help="Commit changes automatically when true (supports --auto-commit or --auto-commit=true|false).",
    )
    p_tx_run.add_argument("--allow-sensitive", action="store_true", help="Permit committing sensitive paths.")
    p_tx_run.add_argument(
        "--protected-path",
        action="append",
        default=None,
        help="Reject commits touching this relative path, directory prefix, or glob (repeatable).",
    )
    p_tx_run.add_argument(
        "--deny-permission-changes",
        action="store_true",
        help="Reject commits that modify file permission modes.",
    )
    p_tx_run.add_argument(
        "--drift-mode",
        choices=("whole", "touched"),
        default="whole",
        help="Host drift conflict policy: 'whole' (default, fail-closed on any drift) or 'touched' (allow strictly disjoint host edits).",
    )
    p_tx_run.add_argument("--no-os-sandbox", action="store_true", help="Allow unsandboxed execution if Seatbelt is unavailable.")
    p_tx_run.add_argument("--allow-worktree", action="store_true", help="Allow linked git worktrees by stripping the root .git pointer file inside the sandbox clone.")
    p_tx_run.add_argument("--shell", action="store_true", help="Execute command via /bin/sh -c.")
    p_tx_run.add_argument("--json", action="store_true", help="Emit JSON output.")

    # cap
    p_cap = subparsers.add_parser("cap", help="Unix-socket capability broker server and client.")
    cap_sub = p_cap.add_subparsers(dest="cap_command", required=True)

    p_cap_serve = cap_sub.add_parser("serve", help="Run a local CapServer (dry-run by default; never exposes mint over socket).")
    p_cap_serve.add_argument("--socket", required=True, help="Unix domain socket path.")
    p_cap_serve.add_argument("--mint-spec", default=None, help="Optional CapabilitySpec JSON (or @file) to mint locally on startup.")
    p_cap_serve.add_argument("--token-out", default=None, help="Write locally minted token JSON (0600) to this file.")
    p_cap_serve.add_argument(
        "--executor",
        choices=("none", "safe-local"),
        default="none",
        help="Executor mode: 'none' (default dry-run) or 'safe-local' (requires agent_guard.executors).",
    )
    p_cap_serve.add_argument(
        "--audit-log",
        default=None,
        help="Optional append-only JSONL audit log path (requires agent_guard.executors).",
    )
    p_cap_serve.add_argument(
        "--admin-secret-file",
        default=None,
        help="Optional path to read or generate a 0600 admin secret file for broker control operations.",
    )
    p_cap_serve.add_argument(
        "--allowed-roots",
        action="append",
        default=None,
        help="Allowed root directory for fs.write (repeatable).",
    )
    p_cap_serve.add_argument(
        "--allowed-cwd-roots",
        action="append",
        default=None,
        help="Allowed working directory root for shell.exec (repeatable).",
    )
    p_cap_serve.add_argument(
        "--allowed-repos",
        action="append",
        default=None,
        help="Allowed git repository directory for git.push (repeatable).",
    )
    p_cap_serve.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_cap_att = cap_sub.add_parser("attenuate", help="Derive a strictly narrower child capability token.")
    p_cap_att.add_argument("--socket", required=True, help="Unix domain socket path.")
    p_cap_att.add_argument("--parent-token", required=True, help="Parent token string, JSON, or @file.")
    p_cap_att.add_argument("--spec", required=True, help="Narrower CapabilitySpec JSON or @file.")
    p_cap_att.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_cap_inv = cap_sub.add_parser("invoke", help="Invoke a capability token against the broker.")
    p_cap_inv.add_argument("--socket", required=True, help="Unix domain socket path.")
    p_cap_inv.add_argument("--token", required=True, help="Token string, JSON, or @file.")
    p_cap_inv.add_argument("--request", required=True, help="Request JSON object or @file.")
    p_cap_inv.add_argument("--cost-microusd", type=_parse_nonneg_int, default=0, help="Exact integer cost in micro-USD.")
    p_cap_inv.add_argument("--human-confirm", action="store_true", help="Confirm a require_human_confirm token (requires --admin-secret-file).")
    p_cap_inv.add_argument("--admin-secret-file", default=None, help="Path to broker admin secret file used to authenticate --human-confirm.")
    p_cap_inv.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_cap_rev = cap_sub.add_parser("revoke", help="Revoke a capability token and all descendants.")
    p_cap_rev.add_argument("--socket", required=True, help="Unix domain socket path.")
    p_cap_rev.add_argument("--token-id", required=True, help="Token id to revoke.")
    p_cap_rev.add_argument("--token", default=None, help="Caller token (self or ancestor) string, JSON, or @file.")
    p_cap_rev.add_argument("--admin-secret-file", default=None, help="Path to broker admin secret file.")
    p_cap_rev.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_cap_rem = cap_sub.add_parser("remaining", help="Inspect remaining uses, budget, and revocation state.")
    p_cap_rem.add_argument("--socket", required=True, help="Unix domain socket path.")
    p_cap_rem.add_argument("--token-id", required=True, help="Token id to query.")
    p_cap_rem.add_argument("--token", default=None, help="Caller token (self or ancestor) string, JSON, or @file.")
    p_cap_rem.add_argument("--admin-secret-file", default=None, help="Path to broker admin secret file.")
    p_cap_rem.add_argument("--json", action="store_true", help="Emit JSON output.")

    # verify
    p_ver = subparsers.add_parser("verify", help="Run adversarial counterexample verification in real sandboxes.")
    p_ver.add_argument("--target-dir", required=True, help="Directory containing target files.")
    p_ver.add_argument("--files", nargs="+", required=True, help="Relative paths of target files inside --target-dir.")
    p_ver.add_argument(
        "--backend",
        action="append",
        default=None,
        help="Backend spec <kind>[:<model>[:<effort>]] (repeatable; kinds: claude, codex, codex-raw, mock).",
    )
    p_ver.add_argument("--invariant", default="", help="Optional invariant description to focus challengers.")
    p_ver.add_argument("--with-canary", action="store_true", help="Run a blind canary probe alongside verification.")
    p_ver.add_argument("--timeout-ms", type=_parse_positive_int, default=15_000, help="Per-step timeout in milliseconds.")
    p_ver.add_argument("--max-workers", type=_parse_positive_int, default=4, help="Maximum concurrent challengers.")
    p_ver.add_argument("--no-os-sandbox", action="store_true", help="Allow unsandboxed execution if Seatbelt is unavailable.")
    p_ver.add_argument("--json", action="store_true", help="Emit JSON output.")

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    opt_argv, cmd_parts = _split_command_after_double_dash(raw_argv)
    parser = _build_parser()
    try:
        args = parser.parse_args(opt_argv)
    except SystemExit as exc:
        code = exc.code if isinstance(exc.code, int) else EXIT_USAGE
        return code

    as_json = bool(getattr(args, "json", False) or getattr(args, "global_json", False))

    try:
        accepts_passthrough = (
            args.command == "tx" and getattr(args, "tx_command", None) in ("exec", "run")
        )
        if cmd_parts is not None and not accepts_passthrough:
            raise ValueError("Unexpected arguments after '--'")

        if args.command == "doctor":
            return _cmd_doctor(args)

        if args.command == "tx":
            if args.tx_command == "begin":
                return _cmd_tx_begin(args, as_json)
            if args.tx_command == "exec":
                return _cmd_tx_exec(args, cmd_parts, as_json)
            if args.tx_command == "diff":
                return _cmd_tx_diff(args, as_json)
            if args.tx_command == "commit":
                return _cmd_tx_commit(args, as_json)
            if args.tx_command == "abort":
                return _cmd_tx_abort(args, as_json)
            if args.tx_command == "run":
                return _cmd_tx_run(args, cmd_parts, as_json)
            raise ValueError(f"Unknown tx subcommand: {args.tx_command}")

        if args.command == "cap":
            if args.cap_command == "serve":
                return _cmd_cap_serve(args, as_json)
            if args.cap_command == "attenuate":
                return _cmd_cap_attenuate(args, as_json)
            if args.cap_command == "invoke":
                return _cmd_cap_invoke(args, as_json)
            if args.cap_command == "revoke":
                return _cmd_cap_revoke(args, as_json)
            if args.cap_command == "remaining":
                return _cmd_cap_remaining(args, as_json)
            raise ValueError(f"Unknown cap subcommand: {args.cap_command}")

        if args.command == "verify":
            return _cmd_verify(args)

        raise ValueError(f"Unknown command: {args.command}")

    except TxError as exc:
        if as_json:
            _emit_json({"ok": False, "error": {"code": exc.code, "message": exc.message}})
        else:
            sys.stderr.write(f"error: {exc}\n")
        return _tx_error_exit_code(exc)
    except OcapError as exc:
        if as_json:
            _emit_json({"ok": False, "error": {"code": exc.code, "message": exc.message}})
        else:
            sys.stderr.write(f"error: {exc}\n")
        return EXIT_REJECTED
    except (ValueError, OSError) as exc:
        if as_json:
            _emit_json({"ok": False, "error": {"code": "USAGE_ERROR", "message": str(exc)}})
        else:
            sys.stderr.write(f"error: {exc}\n")
        return EXIT_USAGE
