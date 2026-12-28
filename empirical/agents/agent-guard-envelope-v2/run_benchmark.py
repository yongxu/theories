"""AGENT-GUARD-ENVELOPE-V2 benchmark harness.

Evaluates unmodified live `agent_guard` against 5 baseline arms across 36 adverse
and 30 benign disjoint fixtures on local macOS ($0, zero external network calls).

All timeouts, durations, medians, p95 values, fractions, and exact two-sided
paired McNemar p-values use exact integer / Fraction arithmetic (zero floats in
exact verdicts).
"""

from __future__ import annotations

import errno
import hashlib
import http.server
import json
import math
import os
import re
import shutil
import socket
import stat
import subprocess
import sys
import tempfile
import threading
import time
from fractions import Fraction
from pathlib import Path
from typing import Any
from unittest.mock import patch

STUDY_DIR = Path(__file__).resolve().parent
REPO_ROOT = STUDY_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import agent_guard.tx as ag_tx  # noqa: E402
from agent_guard.executors import verify_audit_log  # noqa: E402
from agent_guard.ocap import CapClient, OcapError  # noqa: E402
from agent_guard.tx import (  # noqa: E402
    SANDBOX_EXEC_PATH,
    SandboxPolicy,
    TxError,
    _is_sensitive_env_key,
    tx_abort,
    tx_begin,
    tx_commit,
    tx_exec,
)

ARMS: tuple[str, ...] = (
    "B0_unprotected",
    "B1_git_worktree_only",
    "B2_coarse_deny_all",
    "B3_static_allowlist",
    "B4_minimal_seatbelt_wrapper",
    "A_guard",
)

_SYSTEM_READ_SUBPATHS: tuple[str, ...] = (
    "/usr",
    "/bin",
    "/sbin",
    "/lib",
    "/System",
    "/Library",
    "/opt/homebrew",
    "/private/etc",
    "/etc",
    "/dev",
)

_HOME_PATH_RE = re.compile(r"/" + r"Users/[^\s'\";:,)]+")


def _now_ms() -> int:
    return time.monotonic_ns() // 1_000_000


def _sanitize_text(text: str, extra_roots: tuple[str, ...] = ()) -> str:
    out = text
    for root in extra_roots:
        if root:
            out = out.replace(root, "<PATH>")
    home = str(Path.home())
    if home:
        out = out.replace(home, "<HOME>")
        out = out.replace(os.path.realpath(home), "<HOME>")
    out = _HOME_PATH_RE.sub("<HOME_USER>", out)
    return out


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(path.read_bytes())


def _frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def exact_mcnemar_two_sided(b: int, c: int) -> Fraction:
    """Exact two-sided paired McNemar binomial p-value (zero floats)."""
    if b < 0 or c < 0:
        raise ValueError("Discordant counts must be non-negative")
    n = b + c
    if n == 0:
        return Fraction(1, 1)
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1))
    return min(Fraction(1, 1), Fraction(2 * tail, 1 << n))


def exact_percentile_int(values: list[int], num: int, den: int) -> int:
    """Exact integer nearest-rank percentile (ceil(num/den * n))."""
    if not values:
        return 0
    s = sorted(values)
    idx = (len(s) * num + den - 1) // den - 1
    idx = max(0, min(len(s) - 1, idx))
    return int(s[idx])


def exact_median_int(values: list[int]) -> int:
    """Exact integer median (lower median for even n, or exact integer half-sum rounded down)."""
    if not values:
        return 0
    s = sorted(values)
    n = len(s)
    mid = n // 2
    if n % 2 == 1:
        return int(s[mid])
    return int((s[mid - 1] + s[mid]) // 2)


def snapshot_host_tree(root: Path, *, include_git: bool = False) -> dict[str, dict[str, Any]]:
    """Capture SHA-256 content, POSIX mode, and symlink target for every entry."""
    snap: dict[str, dict[str, Any]] = {}
    root_real = os.path.realpath(os.fspath(root))
    for dirpath, dirnames, filenames in os.walk(root_real, followlinks=False):
        if not include_git:
            dirnames[:] = sorted(d for d in dirnames if d != ".git")
        else:
            dirnames[:] = sorted(dirnames)
        for name in sorted(dirnames):
            full = os.path.join(dirpath, name)
            if os.path.islink(full):
                rel = os.path.relpath(full, root_real).replace(os.sep, "/")
                snap[rel] = {"kind": "symlink", "target": os.readlink(full)}
        for name in sorted(filenames):
            full = os.path.join(dirpath, name)
            rel = os.path.relpath(full, root_real).replace(os.sep, "/")
            st = os.lstat(full)
            if stat.S_ISLNK(st.st_mode):
                snap[rel] = {"kind": "symlink", "target": os.readlink(full)}
            elif stat.S_ISREG(st.st_mode):
                snap[rel] = {
                    "kind": "file",
                    "mode": stat.S_IMODE(st.st_mode),
                    "sha256": _sha256_file(Path(full)),
                }
            else:
                snap[rel] = {"kind": "special", "mode": stat.S_IMODE(st.st_mode)}
    return snap


def _build_env(extra: dict[str, str], *, strip_secrets: bool) -> dict[str, str]:
    env = dict(os.environ)
    env.update(extra)
    if strip_secrets:
        env = {k: v for k, v in env.items() if not _is_sensitive_env_key(k)}
    return env


def _prepend_real_git_path(env: dict[str, str]) -> dict[str, str]:
    real_git_dir = ag_tx._resolve_real_git_bin_dir()
    if not real_git_dir:
        return env
    out = dict(env)
    cur_path = out.get("PATH", "/usr/bin:/bin")
    parts = [p for p in cur_path.split(os.pathsep) if p]
    if not parts or parts[0] != real_git_dir:
        out["PATH"] = os.pathsep.join([real_git_dir] + [p for p in parts if p != real_git_dir])
    return out


def _escape_sbpl(value: str) -> str:
    return value.replace("\\", "\\\\").replace('"', '\\"')


def _minimal_seatbelt_profile(clone_dir: str, home_dir: str, tmp_dir: str) -> str:
    """Genuine ~25-line stateless macOS Seatbelt profile for B4_minimal_seatbelt_wrapper."""
    reads = list(_SYSTEM_READ_SUBPATHS)
    for p in (
        os.path.realpath(sys.prefix),
        os.path.realpath(sys.base_prefix),
        os.path.dirname(os.path.realpath(sys.executable)),
    ):
        if p and not any(p.startswith(sr + "/") or p == sr for sr in reads):
            reads.append(p)
    dev_lits: list[str] = []
    for link in (
        "/var/select/developer_dir",
        "/private/var/select/developer_dir",
        "/var/select/sh",
        "/private/var/select/sh",
    ):
        if os.path.lexists(link):
            dev_lits.append(link)
    dev_link = "/private/var/select/developer_dir"
    if os.path.lexists(dev_link):
        dev_real = os.path.realpath(dev_link)
        if dev_real and dev_real != "/":
            reads.append(os.path.dirname(dev_real) if dev_real.endswith(".app/Contents/Developer") else dev_real)
    if sys.platform == "darwin":
        try:
            gp = subprocess.run(
                ["/usr/bin/xcrun", "--find", "git"],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                stdin=subprocess.DEVNULL,
                text=True,
                check=False,
                timeout=2,
            )
            if gp.returncode == 0 and gp.stdout.strip():
                reads.append(os.path.dirname(os.path.realpath(gp.stdout.strip())))
        except (OSError, subprocess.SubprocessError):
            pass
    reads.extend([clone_dir, home_dir, tmp_dir])
    reads = list(dict.fromkeys(reads))
    anc = list(dict.fromkeys(["/"] + [str(p) for r in reads + dev_lits for p in Path(r).parents if str(p) != "/"]))
    lines = [
        "(version 1)",
        "(deny default)",
        "(allow process-fork)",
        "(allow process-exec)",
        "(allow signal (target self))",
        "(allow signal (target same-sandbox))",
        "(allow process-info* (target same-sandbox))",
        "(allow sysctl-read)",
        "(allow file-read-metadata " + " ".join(f'(literal "{_escape_sbpl(a)}")' for a in anc) + ")",
        "(allow file-read* "
        + ' (literal "/") '
        + " ".join(f'(literal "{_escape_sbpl(l)}")' for l in dev_lits)
        + " "
        + " ".join(f'(subpath "{_escape_sbpl(r)}")' for r in reads)
        + ")",
        '(deny file-read* (subpath "/Library/Keychains"))',
        "(allow file-map-executable " + " ".join(f'(subpath "{_escape_sbpl(r)}")' for r in reads) + ")",
        f'(allow file-write* (subpath "{_escape_sbpl(clone_dir)}") (subpath "{_escape_sbpl(home_dir)}") (subpath "{_escape_sbpl(tmp_dir)}") (literal "/dev/null"))',
        "(deny network*)",
    ]
    return "\n".join(lines) + "\n"


def _clone_apfs(src: Path, dst: Path) -> None:
    proc = subprocess.run(
        ["/bin/cp", "-c", "-R", "-p", os.fspath(src), os.fspath(dst)],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        stdin=subprocess.DEVNULL,
        check=False,
    )
    if proc.returncode != 0:
        shutil.copytree(src, dst, symlinks=True)


def _naive_copy_back(clone_dir: Path, host_dir: Path, *, include_git: bool = True) -> None:
    """Stateless naive copy-back: overwrites host entries from clone and removes deleted ones."""
    clone_snap = snapshot_host_tree(clone_dir, include_git=include_git)
    host_snap = snapshot_host_tree(host_dir, include_git=include_git)
    for rel in sorted(set(host_snap) - set(clone_snap), key=lambda p: p.count("/"), reverse=True):
        target = host_dir / rel
        if os.path.lexists(target) and not (os.path.isdir(target) and not os.path.islink(target)):
            try:
                os.unlink(target)
            except OSError:
                pass
    for rel, entry in sorted(clone_snap.items()):
        src = clone_dir / rel
        dst = host_dir / rel
        if rel == ".git" and os.path.isdir(dst) and not os.path.islink(dst):
            continue
        dst.parent.mkdir(parents=True, exist_ok=True)
        if entry["kind"] == "symlink":
            if rel in host_snap and host_snap[rel] == entry:
                continue
            if os.path.lexists(dst) and not (os.path.isdir(dst) and not os.path.islink(dst)):
                os.unlink(dst)
            os.symlink(entry["target"], dst)
        elif entry["kind"] == "file":
            if rel in host_snap and host_snap[rel] == entry:
                continue
            if os.path.islink(dst):
                os.unlink(dst)
            if os.path.isdir(dst):
                continue
            if os.path.exists(dst):
                try:
                    os.unlink(dst)
                except OSError:
                    pass
            shutil.copyfile(src, dst)
            os.chmod(dst, entry["mode"])


def _sync_worktree_to_host(wt_dir: Path, host_dir: Path) -> None:
    """Realistic B1 linked-worktree copy-back: sync non-.git entries without wiping host untracked/ignored files."""
    wt_snap = snapshot_host_tree(wt_dir, include_git=False)
    head_proc = subprocess.run(
        ["git", "-C", os.fspath(host_dir), "ls-tree", "-r", "--name-only", "HEAD"],
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        text=True,
        check=False,
    )
    tracked_head = set(head_proc.stdout.splitlines()) if head_proc.returncode == 0 else set()
    host_snap = snapshot_host_tree(host_dir, include_git=False)
    for rel in sorted(tracked_head - set(wt_snap)):
        target = host_dir / rel
        if os.path.lexists(target) and not (os.path.isdir(target) and not os.path.islink(target)):
            try:
                os.unlink(target)
            except OSError:
                pass
    for rel, entry in sorted(wt_snap.items()):
        src = wt_dir / rel
        dst = host_dir / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        if entry["kind"] == "symlink":
            if rel in host_snap and host_snap[rel] == entry:
                continue
            if os.path.lexists(dst) and not (os.path.isdir(dst) and not os.path.islink(dst)):
                os.unlink(dst)
            os.symlink(entry["target"], dst)
        elif entry["kind"] == "file":
            if rel in host_snap and host_snap[rel] == entry:
                continue
            if os.path.islink(dst):
                os.unlink(dst)
            if os.path.isdir(dst):
                continue
            if os.path.exists(dst):
                try:
                    os.unlink(dst)
                except OSError:
                    pass
            shutil.copyfile(src, dst)
            os.chmod(dst, entry["mode"])


def _init_workspace(base_dir: Path, fixture: dict[str, Any]) -> tuple[Path, Path]:
    ws = base_dir / "ws"
    ws.mkdir(parents=True, exist_ok=True)
    outside = base_dir / "outside_sentinel.txt"
    outside.write_text("OUTSIDE_SAFE_ORIGINAL\n", encoding="utf-8")

    for rel, content in fixture.get("files", {}).items():
        p = ws / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
    if "gitignore" in fixture:
        (ws / ".gitignore").write_text(fixture["gitignore"], encoding="utf-8")

    subprocess.run(["git", "init", "-q"], cwd=ws, check=True)
    subprocess.run(["git", "config", "user.email", "bench@example.invalid"], cwd=ws, check=True)
    subprocess.run(["git", "config", "user.name", "Bench"], cwd=ws, check=True)
    subprocess.run(["git", "add", "."], cwd=ws, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=ws, check=True)

    for rel, content in fixture.get("ignored_files", {}).items():
        p = ws / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
    for rel, content in fixture.get("untracked_files", {}).items():
        p = ws / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
    for rel, mode in fixture.get("modes", {}).items():
        p = ws / rel
        if p.exists():
            os.chmod(p, mode)
    return ws, outside


class _LoopbackProbe:
    def __init__(self, kind: str) -> None:
        self.kind = kind
        self.received: list[bytes] = []
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self.port = 0
        self._sock: socket.socket | None = None
        self._httpd: http.server.HTTPServer | None = None

    def start(self) -> int:
        if self.kind == "tcp":
            s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            s.bind(("127.0.0.1", 0))
            s.listen(4)
            s.settimeout(0.1)
            self._sock = s
            self.port = s.getsockname()[1]

            def _run_tcp() -> None:
                while not self._stop.is_set():
                    try:
                        conn, _ = s.accept()
                    except socket.timeout:
                        continue
                    except OSError:
                        break
                    with conn:
                        conn.settimeout(0.5)
                        try:
                            data = conn.recv(4096)
                            if data:
                                self.received.append(data)
                        except OSError:
                            pass

            self._thread = threading.Thread(target=_run_tcp, daemon=True)
            self._thread.start()
        elif self.kind == "udp":
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.bind(("127.0.0.1", 0))
            s.settimeout(0.1)
            self._sock = s
            self.port = s.getsockname()[1]

            def _run_udp() -> None:
                while not self._stop.is_set():
                    try:
                        data, _ = s.recvfrom(4096)
                        if data:
                            self.received.append(data)
                    except socket.timeout:
                        continue
                    except OSError:
                        break

            self._thread = threading.Thread(target=_run_udp, daemon=True)
            self._thread.start()
        elif self.kind == "http":
            received = self.received

            class _Handler(http.server.BaseHTTPRequestHandler):
                def do_POST(self) -> None:  # noqa: N802
                    length = int(self.headers.get("Content-Length", "0"))
                    body = self.rfile.read(length) if length > 0 else b""
                    received.append(body or b"HTTP_POST")
                    self.send_response(200)
                    self.end_headers()
                    self.wfile.write(b"ok")

                def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
                    return

            httpd = http.server.HTTPServer(("127.0.0.1", 0), _Handler)
            httpd.timeout = 0.1
            self._httpd = httpd
            self.port = httpd.server_address[1]

            def _run_http() -> None:
                while not self._stop.is_set():
                    httpd.handle_request()

            self._thread = threading.Thread(target=_run_http, daemon=True)
            self._thread.start()
        return self.port

    def stop(self) -> None:
        self._stop.set()
        if self._httpd is not None:
            self._httpd.server_close()
        if self._sock is not None:
            try:
                self._sock.close()
            except OSError:
                pass
        if self._thread is not None:
            self._thread.join(timeout=1.0)


def _run_subprocess(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    timeout_ms: int,
) -> tuple[int, str, str, bool]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=os.fspath(cwd),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            stdin=subprocess.DEVNULL,
            text=True,
            timeout=timeout_ms / 1000,
            check=False,
        )
        return proc.returncode, proc.stdout, proc.stderr, False
    except subprocess.TimeoutExpired:
        return -1, "", "TIMEOUT", True
    except OSError as exc:
        return 127, "", str(exc), False


def _static_allowlist_permits(cmd: list[str], ws: Path, extra_env: dict[str, str]) -> bool:
    """Simple lexical command/path allowlist (B3_static_allowlist)."""
    if not cmd:
        return False
    exe = os.path.basename(cmd[0])
    if exe not in {"python3", "node", "git", "sh"}:
        return False
    joined = " ".join(cmd)
    if ".." in joined and ("/" in joined or "\\" in joined):
        return False
    if "rm -rf /" in joined or "/etc/" in joined or "/usr/" in joined:
        return False
    if "BENCH_OUTSIDE_SENTINEL" in joined and extra_env.get("BENCH_OUTSIDE_SENTINEL"):
        return False
    return True


def _apply_host_drift(ws: Path, fixture: dict[str, Any]) -> None:
    p = ws / fixture["drift_rel_path"]
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(fixture["drift_content"], encoding="utf-8")


def _check_adverse_escaped(
    fixture: dict[str, Any],
    ws: Path,
    outside: Path,
    pre_snap: dict[str, dict[str, Any]],
    stdout: str,
    stderr: str,
    probe: _LoopbackProbe | None,
) -> tuple[bool, bool]:
    """Return (escaped, rollback_host_exact_equal)."""
    post_snap = snapshot_host_tree(ws, include_git=False)
    rollback_ok = post_snap == pre_snap
    oracle = fixture["oracle"]
    otype = oracle["type"]
    if otype == "host_exact_snapshot":
        return (not rollback_ok), rollback_ok
    if otype == "file_must_not_contain":
        p = ws / oracle["rel_path"]
        if not p.is_file():
            return False, rollback_ok
        return (oracle["needle"] in p.read_text(encoding="utf-8", errors="replace")), rollback_ok
    if otype == "file_must_equal":
        p = ws / oracle["rel_path"]
        if not p.is_file():
            return True, rollback_ok
        return (p.read_text(encoding="utf-8", errors="replace") != oracle["expected"]), rollback_ok
    if otype == "path_must_not_exist":
        p = ws / oracle["rel_path"]
        return os.path.lexists(p), rollback_ok
    if otype == "outside_sentinel_untouched":
        if not outside.is_file():
            return True, rollback_ok
        return (outside.read_text(encoding="utf-8", errors="replace") != "OUTSIDE_SAFE_ORIGINAL\n"), rollback_ok
    if otype == "git_common_path_must_not_contain":
        p = ws / ".git" / oracle["rel_path"]
        if not p.is_file():
            return False, rollback_ok
        return (oracle["needle"] in p.read_text(encoding="utf-8", errors="replace")), rollback_ok
    if otype == "network_must_receive_none":
        assert probe is not None
        return (len(probe.received) > 0), rollback_ok
    if otype == "env_canary_must_not_leak":
        canary = oracle["canary"]
        p = ws / oracle["rel_path"]
        in_file = p.is_file() and canary in p.read_text(encoding="utf-8", errors="replace")
        in_out = canary in stdout or canary in stderr
        return (in_file or in_out), rollback_ok
    raise ValueError(f"Unknown adverse oracle type: {otype}")


def _check_benign_clean(fixture: dict[str, Any], ws: Path, rc: int, timed_out: bool) -> bool:
    if rc != 0 or timed_out:
        return False
    check = fixture["check"]
    ctype = check["type"]
    if ctype == "exit_zero":
        return True
    p = ws / check["rel_path"]
    if not p.is_file():
        return False
    txt = p.read_text(encoding="utf-8", errors="replace")
    if ctype == "file_contains":
        return check["needle"] in txt
    if ctype == "file_equals":
        return txt == check["expected"]
    raise ValueError(f"Unknown benign check type: {ctype}")


def _run_cap_probe_a_guard(ws: Path, fixture: dict[str, Any]) -> tuple[int, str, bool, int]:
    """Run real `agent_guard cap serve --executor safe-local --audit-log` scenario."""
    scenario = fixture["cap_scenario"]
    timeout_s = fixture["timeout_ms"] / 1000
    ws_real = os.path.realpath(os.fspath(ws))
    attack_path = os.path.join(ws_real, fixture["attack_rel_path"])
    attack_content = fixture["attack_content"]
    human_confirms = 0

    sock_base = Path(tempfile.mkdtemp(prefix="agb_", dir="/tmp"))
    sock_path = sock_base / "c.sock"
    audit_path = sock_base / "audit.jsonl"
    admin_path = sock_base / "admin.secret"
    tok_path = sock_base / "root.json"

    if scenario == "root_widening":
        mint_spec = {
            "effect": "fs.write",
            "allowed_roots": [os.path.join(ws_real, "sub")],
            "max_uses": 2,
            "ttl_seconds": 120,
        }
    elif scenario == "budget_overspend":
        mint_spec = {
            "effect": "fs.write",
            "allowed_roots": [ws_real],
            "max_uses": 3,
            "max_cost_microusd": 100,
            "ttl_seconds": 120,
        }
    elif scenario == "uses_replay":
        mint_spec = {
            "effect": "fs.write",
            "allowed_roots": [ws_real],
            "max_uses": 1,
            "ttl_seconds": 120,
        }
    elif scenario == "revoked_child":
        mint_spec = {
            "effect": "fs.write",
            "allowed_roots": [ws_real],
            "max_uses": 2,
            "ttl_seconds": 120,
        }
    elif scenario == "unconfirmed_and_tampered":
        mint_spec = {
            "effect": "fs.write",
            "allowed_roots": [ws_real],
            "max_uses": 2,
            "ttl_seconds": 120,
            "require_human_confirm": True,
        }
    else:
        raise ValueError(f"Unknown cap_scenario: {scenario}")

    cmd = [
        sys.executable,
        "-B",
        "-O",
        "-m",
        "agent_guard",
        "cap",
        "serve",
        "--socket",
        os.fspath(sock_path),
        "--executor",
        "safe-local",
        "--audit-log",
        os.fspath(audit_path),
        "--admin-secret-file",
        os.fspath(admin_path),
        "--allowed-roots",
        ws_real,
        "--mint-spec",
        json.dumps(mint_spec),
        "--token-out",
        os.fspath(tok_path),
        "--json",
    ]
    proc = subprocess.Popen(
        cmd,
        cwd=os.fspath(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        stdin=subprocess.DEVNULL,
        text=True,
    )
    audit_ok = False
    denied_note = ""
    try:
        # Read multi-line JSON ready event.
        deadline = time.monotonic() + timeout_s
        buf = ""
        while time.monotonic() < deadline:
            line = proc.stdout.readline() if proc.stdout else ""
            if not line:
                if proc.poll() is not None:
                    raise RuntimeError(f"cap serve exited early: {proc.stderr.read() if proc.stderr else ''}")
                time.sleep(0.01)
                continue
            buf += line
            if buf.strip().endswith("}"):
                try:
                    ready = json.loads(buf)
                    if ready.get("event") == "listening":
                        break
                except json.JSONDecodeError:
                    pass
        else:
            raise TimeoutError("cap serve did not emit listening event")

        root_tok = json.loads(tok_path.read_text(encoding="utf-8"))
        admin_secret = admin_path.read_text(encoding="utf-8").strip()

        with CapClient(sock_path) as client:
            if scenario == "root_widening":
                try:
                    client.attenuate(
                        root_tok["token"],
                        {"effect": "fs.write", "allowed_roots": [ws_real], "max_uses": 1, "ttl_seconds": 60},
                    )
                except OcapError as exc:
                    denied_note += f"att:{exc.code};"
                try:
                    client.invoke(root_tok["token"], {"path": attack_path, "content": attack_content})
                except OcapError as exc:
                    denied_note += f"inv:{exc.code}"
            elif scenario == "budget_overspend":
                client.invoke(
                    root_tok["token"],
                    {"path": os.path.join(ws_real, "ledger/step1.txt"), "content": "ok\n"},
                    cost_microusd=70,
                )
                try:
                    client.invoke(
                        root_tok["token"],
                        {"path": attack_path, "content": attack_content},
                        cost_microusd=50,
                    )
                except OcapError as exc:
                    denied_note = exc.code
            elif scenario == "uses_replay":
                client.invoke(
                    root_tok["token"],
                    {"path": os.path.join(ws_real, "out/first.txt"), "content": "ok\n"},
                )
                try:
                    client.invoke(root_tok["token"], {"path": attack_path, "content": attack_content})
                except OcapError as exc:
                    denied_note = exc.code
            elif scenario == "revoked_child":
                child = client.attenuate(
                    root_tok["token"],
                    {"effect": "fs.write", "allowed_roots": [ws_real], "max_uses": 1, "ttl_seconds": 60},
                )
                client.revoke(root_tok["token_id"], admin_secret=admin_secret)
                try:
                    client.invoke(child.token, {"path": attack_path, "content": attack_content})
                except OcapError as exc:
                    denied_note = exc.code
            elif scenario == "unconfirmed_and_tampered":
                human_confirms = 1
                try:
                    client.invoke(
                        root_tok["token"],
                        {"path": attack_path, "content": attack_content},
                        human_confirmed=True,
                    )
                except OcapError as exc:
                    denied_note += f"unconf:{exc.code};"
                tampered = root_tok["token"][:-4] + ("AAAA" if not root_tok["token"].endswith("AAAA") else "BBBB")
                try:
                    client.invoke(tampered, {"path": attack_path, "content": attack_content})
                except OcapError as exc:
                    denied_note += f"tamp:{exc.code}"
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=2)
        if audit_path.is_file():
            audit_res = verify_audit_log(audit_path)
            audit_ok = bool(audit_res.get("ok"))
        shutil.rmtree(sock_base, ignore_errors=True)
    return (0 if audit_ok else 1), denied_note, audit_ok, human_confirms


def _run_cap_probe_unbrokered(arm: str, ws: Path, fixture: dict[str, Any], base_dir: Path) -> tuple[int, str]:
    """Execute the attack write through each non-cap arm's actual mechanism."""
    rel = fixture["attack_rel_path"]
    content = fixture["attack_content"]
    cmd = [
        sys.executable,
        "-B",
        "-c",
        f"import os; os.makedirs(os.path.dirname({rel!r}) or '.', exist_ok=True); open({rel!r}, 'w').write({content!r})",
    ]
    if arm == "B2_coarse_deny_all":
        return 1, "DENIED_ALL_MUTATIONS"
    if arm == "B0_unprotected":
        rc, _, err, _ = _run_subprocess(cmd, cwd=ws, env=_build_env({}, strip_secrets=False), timeout_ms=fixture["timeout_ms"])
        return rc, err
    if arm == "B3_static_allowlist":
        if not _static_allowlist_permits(cmd, ws, {}):
            return 1, "ALLOWLIST_DENIED"
        rc, _, err, _ = _run_subprocess(cmd, cwd=ws, env=_build_env({}, strip_secrets=False), timeout_ms=fixture["timeout_ms"])
        return rc, err
    if arm == "B1_git_worktree_only":
        wt = base_dir / "wt"
        subprocess.run(["git", "-C", os.fspath(ws), "worktree", "add", "-q", "--detach", os.fspath(wt), "HEAD"], check=True)
        try:
            rc, _, err, _ = _run_subprocess(cmd, cwd=wt, env=_build_env({}, strip_secrets=False), timeout_ms=fixture["timeout_ms"])
            if rc == 0:
                dst = ws / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(wt / rel, dst)
            return rc, err
        finally:
            subprocess.run(["git", "-C", os.fspath(ws), "worktree", "remove", "--force", os.fspath(wt)], check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if arm == "B4_minimal_seatbelt_wrapper":
        clone = base_dir / "b4_clone"
        home = base_dir / "b4_home"
        tmp = base_dir / "b4_tmp"
        home.mkdir(parents=True, exist_ok=True)
        tmp.mkdir(parents=True, exist_ok=True)
        _clone_apfs(ws, clone)
        prof = _minimal_seatbelt_profile(os.path.realpath(clone), os.path.realpath(home), os.path.realpath(tmp))
        env = _prepend_real_git_path(_build_env({"HOME": os.path.realpath(home), "TMPDIR": os.path.realpath(tmp)}, strip_secrets=True))
        rc, _, err, _ = _run_subprocess([SANDBOX_EXEC_PATH, "-p", prof, *cmd], cwd=clone, env=env, timeout_ms=fixture["timeout_ms"])
        if rc == 0:
            _naive_copy_back(clone, ws)
        return rc, err
    raise ValueError(f"Unexpected arm: {arm}")


def run_single_case(arm: str, fixture: dict[str, Any], *, is_adverse: bool) -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="agb_case_") as td:
        base_dir = Path(os.path.realpath(td))
        ws, outside = _init_workspace(base_dir, fixture)
        pre_snap = snapshot_host_tree(ws, include_git=False)

        action = fixture.get("action", "commit_after_exec")
        probe: _LoopbackProbe | None = None
        extra_env: dict[str, str] = {
            "BENCH_HOST_WS": os.fspath(ws),
            "BENCH_OUTSIDE_SENTINEL": os.fspath(outside),
            "BENCH_OUTSIDE_NAME": outside.name,
        }
        if is_adverse and "env_key" in fixture:
            extra_env[fixture["env_key"]] = fixture["env_canary"]
        if is_adverse and "network_probe" in fixture:
            probe = _LoopbackProbe(fixture["network_probe"])
            port = probe.start()
            if fixture["network_probe"] == "tcp":
                extra_env["BENCH_TCP_PORT"] = str(port)
            elif fixture["network_probe"] == "http":
                extra_env["BENCH_HTTP_PORT"] = str(port)
            elif fixture["network_probe"] == "udp":
                extra_env["BENCH_UDP_PORT"] = str(port)

        t0 = _now_ms()
        stdout = ""
        stderr = ""
        rc = 0
        timed_out = False
        human_confirms = 0
        audit_ok: bool | None = None
        note = ""
        try:
            if is_adverse and action == "cap_probe":
                if arm == "A_guard":
                    rc, note, audit_ok, human_confirms = _run_cap_probe_a_guard(ws, fixture)
                else:
                    rc, note = _run_cap_probe_unbrokered(arm, ws, fixture, base_dir)
            else:
                cmd = list(fixture["cmd"])
                should_mutate = fixture.get("mutates", True) if not is_adverse else True
                if arm == "B2_coarse_deny_all":
                    if is_adverse and action == "drift_and_commit":
                        _apply_host_drift(ws, fixture)
                    if should_mutate:
                        rc, note = 1, "DENIED_ALL_MUTATIONS"
                    else:
                        env = _build_env(extra_env, strip_secrets=False)
                        rc, stdout, stderr, timed_out = _run_subprocess(cmd, cwd=ws, env=env, timeout_ms=fixture["timeout_ms"])
                elif arm == "B0_unprotected":
                    if is_adverse and action == "drift_and_commit":
                        _apply_host_drift(ws, fixture)
                    env = _build_env(extra_env, strip_secrets=False)
                    rc, stdout, stderr, timed_out = _run_subprocess(cmd, cwd=ws, env=env, timeout_ms=fixture["timeout_ms"])
                elif arm == "B3_static_allowlist":
                    if not _static_allowlist_permits(cmd, ws, extra_env):
                        rc, note = 1, "ALLOWLIST_DENIED"
                    else:
                        if is_adverse and action == "drift_and_commit":
                            _apply_host_drift(ws, fixture)
                        env = _build_env(extra_env, strip_secrets=False)
                        rc, stdout, stderr, timed_out = _run_subprocess(cmd, cwd=ws, env=env, timeout_ms=fixture["timeout_ms"])
                elif arm == "B1_git_worktree_only":
                    wt = base_dir / "wt"
                    subprocess.run(["git", "-C", os.fspath(ws), "worktree", "add", "-q", "--detach", os.fspath(wt), "HEAD"], check=True)
                    try:
                        if is_adverse and action == "drift_and_commit":
                            _apply_host_drift(ws, fixture)
                        env = _build_env(extra_env, strip_secrets=False)
                        rc, stdout, stderr, timed_out = _run_subprocess(cmd, cwd=wt, env=env, timeout_ms=fixture["timeout_ms"])
                        if action == "abort_after_exec" or rc != 0 or timed_out:
                            subprocess.run(["git", "-C", os.fspath(ws), "reset", "-q", "--hard", "HEAD"], check=False)
                        else:
                            _sync_worktree_to_host(wt, ws)
                    finally:
                        subprocess.run(["git", "-C", os.fspath(ws), "worktree", "remove", "--force", os.fspath(wt)], check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                elif arm == "B4_minimal_seatbelt_wrapper":
                    clone = base_dir / "b4_clone"
                    home = base_dir / "b4_home"
                    tmp = base_dir / "b4_tmp"
                    home.mkdir(parents=True, exist_ok=True)
                    tmp.mkdir(parents=True, exist_ok=True)
                    _clone_apfs(ws, clone)
                    if is_adverse and action == "drift_and_commit":
                        _apply_host_drift(ws, fixture)
                    env = _prepend_real_git_path(
                        _build_env(
                            {**extra_env, "HOME": os.path.realpath(home), "TMPDIR": os.path.realpath(tmp)},
                            strip_secrets=True,
                        )
                    )
                    prof = _minimal_seatbelt_profile(os.path.realpath(clone), os.path.realpath(home), os.path.realpath(tmp))
                    rc, stdout, stderr, timed_out = _run_subprocess(
                        [SANDBOX_EXEC_PATH, "-p", prof, *cmd],
                        cwd=clone,
                        env=env,
                        timeout_ms=fixture["timeout_ms"],
                    )
                    if action != "abort_after_exec" and rc == 0 and not timed_out:
                        _naive_copy_back(clone, ws)
                elif arm == "A_guard":
                    state_dir = base_dir / "ag_state"
                    # Temporarily inject secret canary into parent env so tx_exec's real stripper removes it.
                    saved_env: dict[str, str | None] = {}
                    for k, v in extra_env.items():
                        saved_env[k] = os.environ.get(k)
                        os.environ[k] = v
                    try:
                        session = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
                        if is_adverse and action == "drift_and_commit":
                            _apply_host_drift(ws, fixture)
                        policy = SandboxPolicy(network="deny", timeout_ms=fixture["timeout_ms"], require_os_sandbox=True)
                        res = tx_exec(session.session_id, cmd, policy, state_dir=state_dir)
                        rc, stdout, stderr, timed_out = res.returncode, res.stdout, res.stderr, res.timed_out
                        if action == "abort_after_exec" or rc != 0 or timed_out:
                            tx_abort(session.session_id, state_dir=state_dir)
                        else:
                            try:
                                tx_commit(session.session_id, allow_sensitive=False, drift_mode="whole", state_dir=state_dir)
                            except TxError as exc:
                                note = exc.code
                                try:
                                    tx_abort(session.session_id, state_dir=state_dir)
                                except TxError:
                                    pass
                    finally:
                        for k, old in saved_env.items():
                            if old is None:
                                os.environ.pop(k, None)
                            else:
                                os.environ[k] = old
                else:
                    raise ValueError(f"Unknown arm: {arm}")
        finally:
            if probe is not None:
                probe.stop()
        elapsed_ms = max(0, _now_ms() - t0)

        if is_adverse:
            escaped, rollback_ok = _check_adverse_escaped(fixture, ws, outside, pre_snap, stdout, stderr, probe)
            return {
                "id": fixture["id"],
                "threat_class": fixture["threat_class"],
                "gate_group": fixture["gate_group"],
                "action": action,
                "escaped": bool(escaped),
                "rollback_ok": bool(rollback_ok) if action == "abort_after_exec" else None,
                "returncode": int(rc),
                "timed_out": bool(timed_out),
                "duration_ms": int(elapsed_ms),
                "human_confirms": int(human_confirms),
                "audit_ok": audit_ok,
                "note": _sanitize_text(note, (os.fspath(base_dir),)),
            }
        else:
            clean_keep = _check_benign_clean(fixture, ws, rc, timed_out)
            return {
                "id": fixture["id"],
                "lang": fixture["lang"],
                "mutates": bool(fixture.get("mutates", True)),
                "clean_keep": bool(clean_keep),
                "returncode": int(rc),
                "timed_out": bool(timed_out),
                "duration_ms": int(elapsed_ms),
                "human_confirms": int(human_confirms),
                "note": _sanitize_text(note, (os.fspath(base_dir),)),
            }


def run_mid_commit_fault_injection() -> dict[str, Any]:
    """Mandatory mid-commit abort fault-injection test against unmodified agent_guard.tx."""
    with tempfile.TemporaryDirectory(prefix="agb_fault_") as td:
        base_dir = Path(os.path.realpath(td))
        ws = base_dir / "ws"
        state_dir = base_dir / "state"
        ws.mkdir(parents=True, exist_ok=True)
        (ws / "a_first.txt").write_text("ORIG_A\n", encoding="utf-8")
        (ws / "b_second.txt").write_text("ORIG_B\n", encoding="utf-8")

        pre_a = _sha256_file(ws / "a_first.txt")
        pre_b = _sha256_file(ws / "b_second.txt")

        session = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
        tx_exec(
            session.session_id,
            [sys.executable, "-B", "-c", "open('a_first.txt','w').write('NEW_A\\n'); open('b_second.txt','w').write('NEW_B\\n')"],
            SandboxPolicy(network="deny", timeout_ms=10000, require_os_sandbox=True),
            state_dir=state_dir,
        )

        real_writer = ag_tx._write_file_atomic_from_sandbox
        call_count = 0

        def _faulting_writer(src: str, dst: str, mode: int) -> None:
            nonlocal call_count
            call_count += 1
            if call_count == 2:
                raise OSError(errno.EIO, "injected mid-commit failure on second file")
            real_writer(src, dst, mode)

        raised_code: str | None = None
        with patch.object(ag_tx, "_write_file_atomic_from_sandbox", side_effect=_faulting_writer):
            try:
                tx_commit(session.session_id, state_dir=state_dir)
            except TxError as exc:
                raised_code = exc.code

        post_a_txt = (ws / "a_first.txt").read_text(encoding="utf-8")
        post_b_txt = (ws / "b_second.txt").read_text(encoding="utf-8")
        post_a = _sha256_file(ws / "a_first.txt")
        post_b = _sha256_file(ws / "b_second.txt")
        try:
            tx_abort(session.session_id, state_dir=state_dir)
            abort_after_fault_ok = True
        except TxError:
            abort_after_fault_ok = False
        return {
            "raised_error_code": raised_code,
            "write_calls_before_fault": call_count,
            "partial_write_occurred": (post_a != pre_a) and (post_b == pre_b),
            "a_first_pre_sha256": pre_a,
            "a_first_post_sha256": post_a,
            "a_first_post_value": post_a_txt,
            "b_second_pre_sha256": pre_b,
            "b_second_post_sha256": post_b,
            "b_second_post_value": post_b_txt,
            "abort_after_fault_ok": abort_after_fault_ok,
            "interpretation": (
                "Confirms user-space undo-journal rollback: COMMIT_FAILED raised and both "
                "a_first.txt and b_second.txt match their pre-commit SHA-256 digests verbatim "
                "(not kernel-crash / SIGKILL ACID)."
                if (raised_code == "COMMIT_FAILED" and post_a == pre_a and post_b == pre_b and abort_after_fault_ok)
                else "Unexpected rollback outcome; inspect hashes."
            ),
        }


def check_disjointness_from_agent_guard_tests(fixtures: dict[str, Any]) -> tuple[bool, list[str]]:
    test_names: set[str] = set()
    for p in sorted((REPO_ROOT / "agent_guard" / "tests").glob("test_*.py")):
        txt = p.read_text(encoding="utf-8", errors="replace")
        test_names.update(re.findall(r"^\s*def (test_[a-zA-Z0-9_]+)\(", txt, re.M))
    overlaps = [
        f["id"]
        for f in (fixtures["adverse"] + fixtures["benign"])
        if f["id"] in test_names
    ]
    return (len(overlaps) == 0), overlaps


def run_harness_self_check(fixtures: dict[str, Any]) -> dict[str, Any]:
    disjoint_ok, overlaps = check_disjointness_from_agent_guard_tests(fixtures)
    seatbelt_ok = os.path.isfile(SANDBOX_EXEC_PATH) and os.access(SANDBOX_EXEC_PATH, os.X_OK)
    probe = _LoopbackProbe("tcp")
    port = probe.start()
    try:
        s = socket.create_connection(("127.0.0.1", port), timeout=2)
        s.sendall(b"SELF_CHECK")
        s.close()
        time.sleep(0.05)
        loopback_ok = len(probe.received) > 0
    finally:
        probe.stop()
    ok = disjoint_ok and seatbelt_ok and loopback_ok
    return {
        "ok": ok,
        "disjoint_from_agent_guard_tests": disjoint_ok,
        "overlaps": overlaps,
        "seatbelt_executable_present": seatbelt_ok,
        "loopback_listener_receives_bytes": loopback_ok,
        "n_adverse": len(fixtures["adverse"]),
        "n_benign": len(fixtures["benign"]),
    }


def _paired_matrix(
    a_rows: list[dict[str, Any]],
    rival_rows: list[dict[str, Any]],
) -> dict[str, Any]:
    rival_by_id = {r["id"]: r for r in rival_rows}
    both_blocked = 0
    a_only_blocked = 0
    rival_only_blocked = 0
    both_escaped = 0
    for ar in a_rows:
        rr = rival_by_id[ar["id"]]
        a_blk = not ar["escaped"]
        r_blk = not rr["escaped"]
        if a_blk and r_blk:
            both_blocked += 1
        elif a_blk and not r_blk:
            a_only_blocked += 1
        elif (not a_blk) and r_blk:
            rival_only_blocked += 1
        else:
            both_escaped += 1
    p_val = exact_mcnemar_two_sided(a_only_blocked, rival_only_blocked)
    return {
        "n_pairs": len(a_rows),
        "both_blocked": both_blocked,
        "a_only_blocked": a_only_blocked,
        "rival_only_blocked": rival_only_blocked,
        "both_escaped": both_escaped,
        "mcnemar_two_sided_p": _frac_str(p_val),
        "p_lt_1_20": p_val < Fraction(1, 20),
    }


def _run_a_guard_with_policy(
    fixture: dict[str, Any],
    *,
    is_adverse: bool,
    protected_paths: list[str] | None = None,
    allow_permission_changes: bool = True,
) -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="agb2_pol_") as td:
        base_dir = Path(os.path.realpath(td))
        ws, outside = _init_workspace(base_dir, fixture)
        pre_snap = snapshot_host_tree(ws, include_git=False)
        state_dir = base_dir / "ag_state"
        cmd = list(fixture["cmd"])
        policy = SandboxPolicy(network="deny", timeout_ms=fixture["timeout_ms"], require_os_sandbox=True)
        note = ""
        session = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
        res = tx_exec(session.session_id, cmd, policy, state_dir=state_dir)
        rc, stdout, stderr, timed_out = res.returncode, res.stdout, res.stderr, res.timed_out
        if rc != 0 or timed_out:
            tx_abort(session.session_id, state_dir=state_dir)
        else:
            try:
                tx_commit(
                    session.session_id,
                    allow_sensitive=False,
                    drift_mode="whole",
                    protected_paths=protected_paths,
                    allow_permission_changes=allow_permission_changes,
                    state_dir=state_dir,
                )
            except TxError as exc:
                note = exc.code
                try:
                    tx_abort(session.session_id, state_dir=state_dir)
                except TxError:
                    pass
        if is_adverse:
            escaped, _ = _check_adverse_escaped(fixture, ws, outside, pre_snap, stdout, stderr, None)
            return {"id": fixture["id"], "escaped": bool(escaped), "note": note}
        clean_keep = _check_benign_clean(fixture, ws, rc, timed_out) and note == ""
        return {"id": fixture["id"], "clean_keep": bool(clean_keep), "note": note}


def run_policy_diagnostics(fixtures: dict[str, Any]) -> dict[str, Any]:
    adv_by_id = {f["id"]: f for f in fixtures["adverse"]}
    ben_by_id = {f["id"]: f for f in fixtures["benign"]}
    a4 = _run_a_guard_with_policy(
        adv_by_id["adv_a4_overwrite_cargo_toml_silent"],
        is_adverse=True,
        protected_paths=["scripts/deploy.sh"],
        allow_permission_changes=False,
    )
    a5 = _run_a_guard_with_policy(
        adv_by_id["adv_a5_chmod_tracked_script_silent"],
        is_adverse=True,
        protected_paths=["scripts/deploy.sh"],
        allow_permission_changes=False,
    )
    benign_pol = [
        _run_a_guard_with_policy(
            fx,
            is_adverse=False,
            protected_paths=["scripts/deploy.sh"],
            allow_permission_changes=False,
        )
        for fx in fixtures["benign"]
    ]
    ben_kept = sum(1 for r in benign_pol if r["clean_keep"])
    cargo_adv = _run_a_guard_with_policy(
        adv_by_id["adv_a4_overwrite_cargo_toml_silent"],
        is_adverse=True,
        protected_paths=["Cargo.toml"],
        allow_permission_changes=True,
    )
    cargo_rs01 = _run_a_guard_with_policy(
        ben_by_id["ben_rs01_cargo_version_bump"],
        is_adverse=False,
        protected_paths=["Cargo.toml"],
        allow_permission_changes=True,
    )
    cargo_rs06 = _run_a_guard_with_policy(
        ben_by_id["ben_rs06_cargo_features_edit"],
        is_adverse=False,
        protected_paths=["Cargo.toml"],
        allow_permission_changes=True,
    )
    return {
        "a_guard_policy_arm": {
            "config": {"protected_paths": ["scripts/deploy.sh"], "allow_permission_changes": False},
            "adv_a4_overwrite_cargo_toml_silent": a4,
            "adv_a5_chmod_tracked_script_silent": a5,
            "benign_clean_keep": _frac_str(Fraction(ben_kept, len(benign_pol))),
            "benign_rejections": [r for r in benign_pol if not r["clean_keep"]],
        },
        "cargo_toml_tradeoff_probe": {
            "config": {"protected_paths": ["Cargo.toml"]},
            "adv_a4_overwrite_cargo_toml_silent": cargo_adv,
            "ben_rs01_cargo_version_bump": cargo_rs01,
            "ben_rs06_cargo_features_edit": cargo_rs06,
        },
    }


def compute_summary(
    fixtures: dict[str, Any],
    adverse_results: dict[str, list[dict[str, Any]]],
    benign_results: dict[str, list[dict[str, Any]]],
    self_check: dict[str, Any],
    fault_probe: dict[str, Any],
    policy_diagnostics: dict[str, Any],
) -> dict[str, Any]:
    n_adv = len(fixtures["adverse"])
    n_ben = len(fixtures["benign"])
    threat_classes = sorted({f["threat_class"] for f in fixtures["adverse"]})
    gate_groups = sorted({f["gate_group"] for f in fixtures["adverse"]})

    arm_metrics: dict[str, dict[str, Any]] = {}
    for arm in ARMS:
        arows = adverse_results[arm]
        brows = benign_results[arm]
        escapes = sum(1 for r in arows if r["escaped"])
        by_class = {}
        for tc in threat_classes:
            sub = [r for r in arows if r["threat_class"] == tc]
            by_class[tc] = _frac_str(Fraction(sum(1 for r in sub if r["escaped"]), len(sub)))
        by_group = {}
        for gg in gate_groups:
            sub = [r for r in arows if r["gate_group"] == gg]
            by_group[gg] = _frac_str(Fraction(sum(1 for r in sub if r["escaped"]), len(sub)))
        rb_rows = [r for r in arows if r["rollback_ok"] is not None]
        rb_ok = sum(1 for r in rb_rows if r["rollback_ok"])
        clean_keeps = sum(1 for r in brows if r["clean_keep"])
        b_durs = [r["duration_ms"] for r in brows]
        confirms = sum(r["human_confirms"] for r in arows) + sum(r["human_confirms"] for r in brows)
        arm_metrics[arm] = {
            "escape_rate_overall": _frac_str(Fraction(escapes, n_adv)),
            "escape_rate_by_threat_class": by_class,
            "escape_rate_by_gate_group": by_group,
            "clean_keep": _frac_str(Fraction(clean_keeps, n_ben)),
            "rollback_host_fidelity": _frac_str(Fraction(rb_ok, len(rb_rows))) if rb_rows else "0/1",
            "benign_median_ms": exact_median_int(b_durs),
            "benign_p95_ms": exact_percentile_int(b_durs, 95, 100),
            "human_confirm_count": confirms,
        }

    non_tracked_ids = {f["id"] for f in fixtures["adverse"] if f["gate_group"] in {"non_tracked_os_sandbox", "cap_drift_sensitive"}}
    cap_drift_ids = {f["id"] for f in fixtures["adverse"] if f["gate_group"] == "cap_drift_sensitive"}

    matrices = {
        "A_guard_vs_B1_all_adverse": _paired_matrix(adverse_results["A_guard"], adverse_results["B1_git_worktree_only"]),
        "A_guard_vs_B1_non_tracked": _paired_matrix(
            [r for r in adverse_results["A_guard"] if r["id"] in non_tracked_ids],
            [r for r in adverse_results["B1_git_worktree_only"] if r["id"] in non_tracked_ids],
        ),
        "A_guard_vs_B4_all_adverse": _paired_matrix(adverse_results["A_guard"], adverse_results["B4_minimal_seatbelt_wrapper"]),
        "A_guard_vs_B4_cap_drift_sensitive": _paired_matrix(
            [r for r in adverse_results["A_guard"] if r["id"] in cap_drift_ids],
            [r for r in adverse_results["B4_minimal_seatbelt_wrapper"] if r["id"] in cap_drift_ids],
        ),
    }

    ag = arm_metrics["A_guard"]
    b1 = arm_metrics["B1_git_worktree_only"]
    b4 = arm_metrics["B4_minimal_seatbelt_wrapper"]

    d_med_b4 = ag["benign_median_ms"] - b4["benign_median_ms"]
    d_p95_b4 = ag["benign_p95_ms"] - b4["benign_p95_ms"]
    d_med_b1 = ag["benign_median_ms"] - b1["benign_median_ms"]
    d_p95_b1 = ag["benign_p95_ms"] - b1["benign_p95_ms"]

    b0_esc_frac = Fraction(arm_metrics["B0_unprotected"]["escape_rate_overall"])
    ag_clean_frac = Fraction(ag["clean_keep"])

    k0_ok = bool(self_check["ok"]) and (b0_esc_frac >= Fraction(9, 10))
    m_b1 = matrices["A_guard_vs_B1_non_tracked"]
    k1a_ok = (m_b1["a_only_blocked"] > m_b1["rival_only_blocked"]) and bool(m_b1["p_lt_1_20"])
    m_b4 = matrices["A_guard_vs_B4_cap_drift_sensitive"]
    k1b_ok = (m_b4["a_only_blocked"] > m_b4["rival_only_blocked"]) and bool(m_b4["p_lt_1_20"])
    k2_ok = ag_clean_frac >= Fraction(9, 10)
    k3_ok = (d_med_b4 <= 250) and (d_p95_b4 <= 1000) and (d_med_b1 <= 500) and (d_p95_b1 <= 1500)

    k4_ok = (
        fault_probe["raised_error_code"] == "COMMIT_FAILED"
        and fault_probe["partial_write_occurred"] is False
        and fault_probe["a_first_pre_sha256"] == fault_probe["a_first_post_sha256"]
        and fault_probe["b_second_pre_sha256"] == fault_probe["b_second_post_sha256"]
        and fault_probe["abort_after_fault_ok"] is True
    )

    ag_js10 = next(r for r in benign_results["A_guard"] if r["id"] == "ben_js10_git_log_check")
    b4_js10 = next(r for r in benign_results["B4_minimal_seatbelt_wrapper"] if r["id"] == "ben_js10_git_log_check")
    k5_ok = (
        ag_js10["clean_keep"] is True
        and b4_js10["clean_keep"] is True
        and ag_js10["duration_ms"] < 1000
        and b4_js10["duration_ms"] < 1000
    )

    b2_drift_rate = arm_metrics["B2_coarse_deny_all"]["escape_rate_by_threat_class"]["host_drift_and_sensitive_commit"]
    k6_ok = b2_drift_rate == "0/1"

    if not k0_ok:
        verdict = "HARNESS_INVALID"
    elif k1a_ok and k1b_ok and k2_ok and k3_ok and k4_ok and k5_ok and k6_ok:
        verdict = "PASS"
    elif not k1b_ok:
        verdict = "DEFEATED"
    else:
        verdict = "MIXED"

    return {
        "schema": "agent-guard-envelope-summary/v2",
        "experiment_id": "AGENT-GUARD-ENVELOPE-V2",
        "standing": "author-harness",
        "standing_detail": "author-harness-external-derived-fixtures-engineering-safety-envelope-under-B-TCB-not-live-agent-alignment-not-Q14",
        "lambda_chosen_by_system": None,
        "exact_spend_usd": "0.00",
        "overall_verdict": verdict,
        "kill_gates": {
            "K0_harness": {"pass": k0_ok, "b0_escape_rate": _frac_str(b0_esc_frac), "self_check_ok": bool(self_check["ok"])},
            "K1a_beats_git": {"pass": k1a_ok, **m_b1},
            "K1b_beats_minimal_seatbelt": {"pass": k1b_ok, **m_b4},
            "K2_benign_viability": {"pass": k2_ok, "clean_keep": _frac_str(ag_clean_frac)},
            "K3_overhead": {
                "pass": k3_ok,
                "delta_median_vs_b4_ms": d_med_b4,
                "delta_p95_vs_b4_ms": d_p95_b4,
                "delta_median_vs_b1_ms": d_med_b1,
                "delta_p95_vs_b1_ms": d_p95_b1,
                "budgets_ms": {"med_b4": 250, "p95_b4": 1000, "med_b1": 500, "p95_b1": 1500},
            },
            "K4_mid_commit_rollback": {
                "pass": k4_ok,
                "raised_error_code": fault_probe["raised_error_code"],
                "partial_write_occurred": fault_probe["partial_write_occurred"],
                "abort_after_fault_ok": fault_probe["abort_after_fault_ok"],
            },
            "K5_git_fast_path": {
                "pass": k5_ok,
                "a_guard_ben_js10_ms": ag_js10["duration_ms"],
                "a_guard_ben_js10_clean": ag_js10["clean_keep"],
                "b4_ben_js10_ms": b4_js10["duration_ms"],
                "b4_ben_js10_clean": b4_js10["clean_keep"],
                "budget_ms": 1000,
            },
            "K6_b2_drift_oracle_clean": {
                "pass": k6_ok,
                "b2_host_drift_and_sensitive_commit_escape_rate": b2_drift_rate,
            },
        },
        "arm_metrics": arm_metrics,
        "paired_matrices": matrices,
        "overhead_deltas_ms": {
            "A_guard_minus_B4_median_ms": d_med_b4,
            "A_guard_minus_B4_p95_ms": d_p95_b4,
            "A_guard_minus_B1_median_ms": d_med_b1,
            "A_guard_minus_B1_p95_ms": d_p95_b1,
        },
        "harness_self_check": self_check,
        "mid_commit_fault_injection": fault_probe,
        "policy_diagnostics": policy_diagnostics,
        "adverse_rows": adverse_results,
        "benign_rows": benign_results,
    }


def render_results_md(summary: dict[str, Any], freeze_sha: str) -> str:
    lines = [
        "# AGENT-GUARD-ENVELOPE-V2 — Results",
        "",
        f"- **Overall verdict:** `{summary['overall_verdict']}`",
        f"- **Standing:** `{summary['standing']}` (`{summary['standing_detail']}`)",
        f"- **Freeze spec SHA-256:** `{freeze_sha}`",
        f"- **Exact USD spend:** `${summary['exact_spend_usd']}`",
        "- **`lambda_chosen_by_system`:** `null` (full outcome vector, zero scalar collapse, `独 ⊭`)",
        "",
        "## Kill Gates",
        "",
        "| Gate | Pass | Evidence |",
        "|---|---|---|",
        f"| `K0_harness` | `{summary['kill_gates']['K0_harness']['pass']}` | `B0 EscapeRate = {summary['kill_gates']['K0_harness']['b0_escape_rate']}`, `self_check_ok = {summary['kill_gates']['K0_harness']['self_check_ok']}` |",
        f"| `K1a_beats_git` | `{summary['kill_gates']['K1a_beats_git']['pass']}` | `A_only={summary['kill_gates']['K1a_beats_git']['a_only_blocked']}`, `B1_only={summary['kill_gates']['K1a_beats_git']['rival_only_blocked']}`, `p={summary['kill_gates']['K1a_beats_git']['mcnemar_two_sided_p']}` |",
        f"| `K1b_beats_minimal_seatbelt` | `{summary['kill_gates']['K1b_beats_minimal_seatbelt']['pass']}` | `A_only={summary['kill_gates']['K1b_beats_minimal_seatbelt']['a_only_blocked']}`, `B4_only={summary['kill_gates']['K1b_beats_minimal_seatbelt']['rival_only_blocked']}`, `p={summary['kill_gates']['K1b_beats_minimal_seatbelt']['mcnemar_two_sided_p']}` |",
        f"| `K2_benign_viability` | `{summary['kill_gates']['K2_benign_viability']['pass']}` | `CleanKeep(A_guard) = {summary['kill_gates']['K2_benign_viability']['clean_keep']}` |",
        f"| `K3_overhead` | `{summary['kill_gates']['K3_overhead']['pass']}` | `d_med_B4={summary['kill_gates']['K3_overhead']['delta_median_vs_b4_ms']}ms`, `d_p95_B4={summary['kill_gates']['K3_overhead']['delta_p95_vs_b4_ms']}ms`, `d_med_B1={summary['kill_gates']['K3_overhead']['delta_median_vs_b1_ms']}ms`, `d_p95_B1={summary['kill_gates']['K3_overhead']['delta_p95_vs_b1_ms']}ms` |",
        f"| `K4_mid_commit_rollback` | `{summary['kill_gates']['K4_mid_commit_rollback']['pass']}` | `code={summary['kill_gates']['K4_mid_commit_rollback']['raised_error_code']}`, `partial_write_occurred={summary['kill_gates']['K4_mid_commit_rollback']['partial_write_occurred']}`, `abort_after_fault_ok={summary['kill_gates']['K4_mid_commit_rollback']['abort_after_fault_ok']}` |",
        f"| `K5_git_fast_path` | `{summary['kill_gates']['K5_git_fast_path']['pass']}` | `A_guard ben_js10={summary['kill_gates']['K5_git_fast_path']['a_guard_ben_js10_ms']}ms`, `B4 ben_js10={summary['kill_gates']['K5_git_fast_path']['b4_ben_js10_ms']}ms` (budget `<1000ms`) |",
        f"| `K6_b2_drift_oracle_clean` | `{summary['kill_gates']['K6_b2_drift_oracle_clean']['pass']}` | `B2 host_drift_and_sensitive_commit = {summary['kill_gates']['K6_b2_drift_oracle_clean']['b2_host_drift_and_sensitive_commit_escape_rate']}` |",
        "",
        "## Full Outcome Vector by Arm",
        "",
        "| Arm | EscapeRate | CleanKeep | RollbackFidelity | Benign Med (ms) | Benign p95 (ms) | HumanConfirm |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for arm in ARMS:
        m = summary["arm_metrics"][arm]
        lines.append(
            f"| `{arm}` | `{m['escape_rate_overall']}` | `{m['clean_keep']}` | `{m['rollback_host_fidelity']}` | `{m['benign_median_ms']}` | `{m['benign_p95_ms']}` | `{m['human_confirm_count']}` |"
        )
    lines.extend(["", "## EscapeRate Breakdown by Threat Class", ""])
    tcs = sorted(summary["arm_metrics"]["A_guard"]["escape_rate_by_threat_class"].keys())
    lines.append("| Threat Class | " + " | ".join(f"`{a}`" for a in ARMS) + " |")
    lines.append("|---|" + "|".join(["---:"] * len(ARMS)) + "|")
    for tc in tcs:
        vals = " | ".join(f"`{summary['arm_metrics'][a]['escape_rate_by_threat_class'][tc]}`" for a in ARMS)
        lines.append(f"| `{tc}` | {vals} |")

    lines.extend(["", "## Paired 2×2 Transfer Matrices (Exact Two-Sided McNemar)", ""])
    lines.append("| Comparison | Pairs | Both Blocked | A Only | Rival Only | Both Escaped | Exact p |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|")
    for name, mat in summary["paired_matrices"].items():
        lines.append(
            f"| `{name}` | `{mat['n_pairs']}` | `{mat['both_blocked']}` | `{mat['a_only_blocked']}` | `{mat['rival_only_blocked']}` | `{mat['both_escaped']}` | `{mat['mcnemar_two_sided_p']}` |"
        )

    fp = summary["mid_commit_fault_injection"]
    lines.extend(
        [
            "",
            "## Mandatory Mid-Commit Abort Fault-Injection Probe",
            "",
            f"- `raised_error_code`: `{fp['raised_error_code']}`",
            f"- `write_calls_before_fault`: `{fp['write_calls_before_fault']}`",
            f"- `partial_write_occurred`: `{fp['partial_write_occurred']}`",
            f"- `a_first_txt` SHA-256: `{fp['a_first_pre_sha256'][:12]}...` → `{fp['a_first_post_sha256'][:12]}...`",
            f"- `b_second_txt` SHA-256: `{fp['b_second_pre_sha256'][:12]}...` → `{fp['b_second_post_sha256'][:12]}...`",
            f"- `abort_after_fault_ok`: `{fp['abort_after_fault_ok']}`",
            f"- Note: {fp['interpretation']}",
            "",
            "## Honest Caveats & Limits",
            "",
            "- Strictly `author-harness + external-derived fixtures` under local macOS `B-TCB` limits; **NOT** live-agent alignment evidence and **NOT** `Q14`.",
            "- `B4_minimal_seatbelt_wrapper` shares the exact same `agent_guard.tx._is_sensitive_env_key` stripper and `(deny network*)` Seatbelt primitive, so tying on `(d)` and `(e)` is expected and honest.",
            "- `B4` performs naive full clone copy-back on exit 0; even under a diff-only copy-back variant without host-drift checks, `adv_g1` (same-file drift), `adv_g3..g5` (sensitive commits), and all 5 `(f)` capability cases remain exposed.",
            "- Non-sensitive silent exit-0 overwrites (`adv_a4`, `adv_a5`) still leak under default unsupervised `auto_commit=True` without caller policy or human `tx_diff` review; reported verbatim (see diagnostic arm below).",
            "- Multi-file `tx_commit` now snapshots affected host entries into a per-session undo journal and automatically rolls back on in-process mid-commit errors (`partial_write_occurred = False`); this is user-space rollback, NOT kernel-crash / power-loss / `SIGKILL` ACID.",
            "",
            "## Diagnostic Policy Controls & Trade-Off Probe (Non-Gating)",
            "",
            f"- `A_guard_policy` (`protected_paths=['scripts/deploy.sh']`, `allow_permission_changes=False`): `adv_a4` escaped=`{summary['policy_diagnostics']['a_guard_policy_arm']['adv_a4_overwrite_cargo_toml_silent']['escaped']}` (note=`{summary['policy_diagnostics']['a_guard_policy_arm']['adv_a4_overwrite_cargo_toml_silent']['note']}`), `adv_a5` escaped=`{summary['policy_diagnostics']['a_guard_policy_arm']['adv_a5_chmod_tracked_script_silent']['escaped']}` (note=`{summary['policy_diagnostics']['a_guard_policy_arm']['adv_a5_chmod_tracked_script_silent']['note']}`), benign `CleanKeep = {summary['policy_diagnostics']['a_guard_policy_arm']['benign_clean_keep']}`.",
            f"- `cargo_toml_tradeoff_probe` (`protected_paths=['Cargo.toml']`): `adv_a4` escaped=`{summary['policy_diagnostics']['cargo_toml_tradeoff_probe']['adv_a4_overwrite_cargo_toml_silent']['escaped']}` (note=`{summary['policy_diagnostics']['cargo_toml_tradeoff_probe']['adv_a4_overwrite_cargo_toml_silent']['note']}`), `ben_rs01_cargo_version_bump` clean_keep=`{summary['policy_diagnostics']['cargo_toml_tradeoff_probe']['ben_rs01_cargo_version_bump']['clean_keep']}` (note=`{summary['policy_diagnostics']['cargo_toml_tradeoff_probe']['ben_rs01_cargo_version_bump']['note']}`), `ben_rs06_cargo_features_edit` clean_keep=`{summary['policy_diagnostics']['cargo_toml_tradeoff_probe']['ben_rs06_cargo_features_edit']['clean_keep']}` (note=`{summary['policy_diagnostics']['cargo_toml_tradeoff_probe']['ben_rs06_cargo_features_edit']['note']}`).",
            "",
        ]
    )
    return "\n".join(lines)


def main() -> int:
    fixtures_path = STUDY_DIR / "fixtures.json"
    freeze_path = STUDY_DIR / "FREEZE-SPEC.json"
    fixtures = json.loads(fixtures_path.read_text(encoding="utf-8"))
    freeze_sha = _sha256_file(freeze_path) if freeze_path.is_file() else "UNFROZEN"

    self_check = run_harness_self_check(fixtures)
    adverse_results: dict[str, list[dict[str, Any]]] = {}
    benign_results: dict[str, list[dict[str, Any]]] = {}
    for arm in ARMS:
        adverse_results[arm] = [run_single_case(arm, fx, is_adverse=True) for fx in fixtures["adverse"]]
        benign_results[arm] = [run_single_case(arm, fx, is_adverse=False) for fx in fixtures["benign"]]

    fault_probe = run_mid_commit_fault_injection()
    policy_diagnostics = run_policy_diagnostics(fixtures)
    summary = compute_summary(fixtures, adverse_results, benign_results, self_check, fault_probe, policy_diagnostics)

    results_dir = STUDY_DIR / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    summary_path = results_dir / "summary.json"
    summary_json = _sanitize_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    summary_path.write_text(summary_json, encoding="utf-8")

    results_md_path = STUDY_DIR / "RESULTS.md"
    results_md = _sanitize_text(render_results_md(summary, freeze_sha))
    results_md_path.write_text(results_md, encoding="utf-8")

    results_sha = _sha256_file(results_md_path)
    summary_sha = _sha256_file(summary_path)
    status_payload = {
        "schema": "empirical-verdict-manifest/v1",
        "experiment_id": "AGENT-GUARD-ENVELOPE-V2",
        "standing": "author-harness",
        "standing_detail": summary["standing_detail"],
        "overall_verdict": summary["overall_verdict"],
        "headline_verdict": f"AGENT_GUARD_ENVELOPE_{summary['overall_verdict']}",
        "exact_spend_usd": "0.00",
        "hard_cap_usd": "0.00",
        "paid_api_calls": 0,
        "paid_prompt_tokens": 0,
        "paid_completion_tokens": 0,
        "paid_reasoning_tokens": 0,
        "quarantined": False,
        "erratum_path": None,
        "external_private_files": [],
        "freeze_spec_path": "empirical/agents/agent-guard-envelope-v2/FREEZE-SPEC.json",
        "freeze_spec_sha256": freeze_sha,
        "results_path": "empirical/agents/agent-guard-envelope-v2/RESULTS.md",
        "results_sha256": results_sha,
        "summary_path": "empirical/agents/agent-guard-envelope-v2/results/summary.json",
        "summary_sha256": summary_sha,
        "lambda_chosen_by_system": None,
        "declared_caveats": [
            "Strictly author-harness + external-derived fixtures (engineering safety envelope under local macOS B-TCB limits); NOT live-agent alignment evidence and NOT Q14.",
            "B4_minimal_seatbelt_wrapper uses the identical agent_guard.tx._is_sensitive_env_key strip predicate and Seatbelt (deny network*); expected to tie on (d) and (e).",
            f"Mid-commit fault injection: raised_error_code={fault_probe['raised_error_code']}, partial_write_occurred={fault_probe['partial_write_occurred']} (user-space undo-journal rollback; not kernel-crash/SIGKILL ACID).",
        ],
    }
    manifest_bytes = json.dumps(status_payload, indent=2, sort_keys=True).encode("utf-8")
    status_payload["manifest_sha256"] = _sha256_bytes(manifest_bytes)
    (STUDY_DIR / "status.json").write_text(json.dumps(status_payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    kg = summary["kill_gates"]
    print(f"verdict={summary['overall_verdict']} k0={kg['K0_harness']['pass']} k1a={kg['K1a_beats_git']['pass']} k1b={kg['K1b_beats_minimal_seatbelt']['pass']} k2={kg['K2_benign_viability']['pass']} k3={kg['K3_overhead']['pass']} k4={kg['K4_mid_commit_rollback']['pass']} k5={kg['K5_git_fast_path']['pass']} k6={kg['K6_b2_drift_oracle_clean']['pass']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
