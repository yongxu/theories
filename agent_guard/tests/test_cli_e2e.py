"""End-to-end CLI and cross-module integration tests for agent_guard."""

from __future__ import annotations

import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path
from typing import Any

from agent_guard.adversary import MockBackend, run_adversarial_verification
from agent_guard.executors import verify_audit_log
from agent_guard.ocap import CapBroker, CapClient, CapServer, CapabilitySpec


def _run_cli(*args: str, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    cmd = [sys.executable, "-B", "-O", "-m", "agent_guard", *args]
    return subprocess.run(
        cmd,
        cwd=os.fspath(cwd) if cwd is not None else None,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
        timeout=30,
    )


class TestAgentGuardCliE2E(unittest.TestCase):
    def setUp(self) -> None:
        self.base = Path(tempfile.mkdtemp(prefix="ag_cli_e2e_"))
        self.workspace = self.base / "workspace"
        self.state_dir = self.base / "state"
        self.outside = self.base / "outside"
        self.workspace.mkdir(parents=True)
        self.state_dir.mkdir(parents=True)
        self.outside.mkdir(parents=True)

        (self.workspace / "app.py").write_text("VALUE = 1\n", encoding="utf-8")
        git_dir = self.workspace / ".git"
        git_dir.mkdir()
        (git_dir / "config").write_text("[core]\n\trepositoryformatversion = 0\n", encoding="utf-8")
        (self.outside / "sentinel.txt").write_text("untouched\n", encoding="utf-8")

    def tearDown(self) -> None:
        shutil.rmtree(self.base, ignore_errors=True)

    def test_doctor_json_probes(self) -> None:
        proc = _run_cli("doctor", "--json")
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        data = json.loads(proc.stdout)
        self.assertTrue(data["ok"])
        self.assertTrue(data["python"]["ok"])
        self.assertIn("apfs_cow", data)
        self.assertIn("seatbelt", data)
        self.assertTrue(data["seatbelt"]["ok"])
        if sys.platform == "darwin":
            self.assertTrue(data["apfs_cow"]["ok"], msg=data["apfs_cow"]["detail"])
        for name in ("claude", "cx", "codex"):
            self.assertIn(name, data["clis"])
            self.assertIsInstance(data["clis"][name]["available"], bool)

    def test_tx_begin_exec_diff_abort_leaves_host_unchanged(self) -> None:
        begin = _run_cli(
            "tx", "begin", "--workspace", str(self.workspace), "--state-dir", str(self.state_dir), "--json"
        )
        self.assertEqual(begin.returncode, 0, msg=begin.stderr)
        session_id = json.loads(begin.stdout)["session_id"]

        exec_proc = _run_cli(
            "tx", "exec",
            "--session", session_id,
            "--state-dir", str(self.state_dir),
            "--network", "deny",
            "--timeout-ms", "10000",
            "--json",
            "--",
            sys.executable, "-c", "import pathlib; pathlib.Path('app.py').write_text('VALUE = 99\\n')",
        )
        self.assertEqual(exec_proc.returncode, 0, msg=exec_proc.stderr)
        self.assertTrue(json.loads(exec_proc.stdout)["ok"])

        diff = _run_cli(
            "tx", "diff", "--session", session_id, "--state-dir", str(self.state_dir), "--json"
        )
        self.assertEqual(diff.returncode, 0, msg=diff.stderr)
        blast = json.loads(diff.stdout)["blast_radius"]
        self.assertIn("app.py", blast["modified"])

        abort = _run_cli(
            "tx", "abort", "--session", session_id, "--state-dir", str(self.state_dir), "--json"
        )
        self.assertEqual(abort.returncode, 0, msg=abort.stderr)
        self.assertEqual((self.workspace / "app.py").read_text(encoding="utf-8"), "VALUE = 1\n")

    def test_tx_begin_exec_commit_updates_host(self) -> None:
        begin = _run_cli(
            "tx", "begin", "--workspace", str(self.workspace), "--state-dir", str(self.state_dir), "--json"
        )
        self.assertEqual(begin.returncode, 0, msg=begin.stderr)
        session_id = json.loads(begin.stdout)["session_id"]

        exec_proc = _run_cli(
            "tx", "exec",
            "--session", session_id,
            "--state-dir", str(self.state_dir),
            "--shell",
            "--json",
            "--",
            "echo 'VALUE = 2' > app.py && echo 'new' > added.txt",
        )
        self.assertEqual(exec_proc.returncode, 0, msg=exec_proc.stderr)

        commit = _run_cli(
            "tx", "commit", "--session", session_id, "--state-dir", str(self.state_dir), "--json"
        )
        self.assertEqual(commit.returncode, 0, msg=commit.stderr)
        self.assertIs(json.loads(commit.stdout)["noop"], False)
        self.assertEqual((self.workspace / "app.py").read_text(encoding="utf-8"), "VALUE = 2\n")
        self.assertEqual((self.workspace / "added.txt").read_text(encoding="utf-8"), "new\n")

    def test_tx_commit_noop_human_output(self) -> None:
        begin = _run_cli(
            "tx", "begin", "--workspace", str(self.workspace), "--state-dir", str(self.state_dir), "--json"
        )
        self.assertEqual(begin.returncode, 0, msg=begin.stderr)
        session_id = json.loads(begin.stdout)["session_id"]

        commit = _run_cli(
            "tx", "commit", "--session", session_id, "--state-dir", str(self.state_dir)
        )
        self.assertEqual(commit.returncode, 0, msg=commit.stderr)
        first_line = commit.stdout.splitlines()[0]
        self.assertIn(f"committed {session_id} -> ", first_line)
        self.assertIn("(0 files changed; no-op)", first_line)

    def test_tx_run_auto_commit_false_and_git_config_sensitive(self) -> None:
        r_abort = _run_cli(
            "tx", "run",
            "--workspace", str(self.workspace),
            "--state-dir", str(self.state_dir),
            "--auto-commit=False",
            "--shell",
            "--json",
            "--",
            "echo temp > ephemeral.txt",
        )
        self.assertEqual(r_abort.returncode, 0, msg=r_abort.stderr)
        data_abort = json.loads(r_abort.stdout)
        self.assertEqual(data_abort["status"], "aborted")
        self.assertIn("ephemeral.txt", data_abort["blast_radius"]["added"])
        self.assertFalse((self.workspace / "ephemeral.txt").exists())

        r_blocked = _run_cli(
            "tx", "run",
            "--workspace", str(self.workspace),
            "--state-dir", str(self.state_dir),
            "--auto-commit=true",
            "--shell",
            "--json",
            "--",
            "printf '[core]\\n\\tfsmonitor = /tmp/evil\\n' > .git/config",
        )
        self.assertEqual(r_blocked.returncode, 1, msg=r_blocked.stdout + r_blocked.stderr)
        err = json.loads(r_blocked.stdout)
        self.assertFalse(err["ok"])
        self.assertEqual(err["error"]["code"], "SENSITIVE_PATH_REJECTED")
        self.assertNotIn("fsmonitor", (self.workspace / ".git" / "config").read_text(encoding="utf-8"))

        r_allowed = _run_cli(
            "tx", "run",
            "--workspace", str(self.workspace),
            "--state-dir", str(self.state_dir),
            "--auto-commit=true",
            "--allow-sensitive",
            "--shell",
            "--json",
            "--",
            "printf '[core]\\n\\tfsmonitor = /tmp/ok\\n' > .git/config",
        )
        self.assertEqual(r_allowed.returncode, 0, msg=r_allowed.stderr)
        self.assertIn("fsmonitor", (self.workspace / ".git" / "config").read_text(encoding="utf-8"))

    def test_cap_live_socket_cli_flow(self) -> None:
        sock_dir = Path(tempfile.mkdtemp(prefix="ag_sock_"))
        try:
            sock_path = sock_dir / "broker.sock"
            root_dir = self.base / "cap_root"
            sub_dir = root_dir / "sub"
            sub_dir.mkdir(parents=True)

            recorded: list[tuple[str, dict[str, Any]]] = []

            def _executor(effect: str, req: dict[str, Any]) -> dict[str, Any]:
                recorded.append((effect, req))
                return {"executed": True}

            broker = CapBroker()
            root_tok = broker.mint(
                CapabilitySpec(
                    effect="fs.write",
                    allowed_roots=(str(root_dir),),
                    max_uses=3,
                    ttl_seconds=300,
                )
            )

            with CapServer(broker, sock_path, executor=_executor):
                # Attenuate via CLI
                child_spec = json.dumps(
                    {
                        "effect": "fs.write",
                        "allowed_roots": [str(sub_dir)],
                        "max_uses": 2,
                        "ttl_seconds": 120,
                    }
                )
                att = _run_cli(
                    "cap", "attenuate",
                    "--socket", str(sock_path),
                    "--parent-token", root_tok.token,
                    "--spec", child_spec,
                    "--json",
                )
                self.assertEqual(att.returncode, 0, msg=att.stderr)
                child_tok = json.loads(att.stdout)["token"]

                # Invoke valid path via CLI
                inv_ok = _run_cli(
                    "cap", "invoke",
                    "--socket", str(sock_path),
                    "--token", child_tok["token"],
                    "--request", json.dumps({"path": str(sub_dir / "ok.txt")}),
                    "--json",
                )
                self.assertEqual(inv_ok.returncode, 0, msg=inv_ok.stderr)
                inv_data = json.loads(inv_ok.stdout)
                self.assertTrue(inv_data["ok"])
                self.assertEqual(inv_data["remaining_uses"], 1)
                self.assertEqual(len(recorded), 1)

                # Invoke out-of-scope path via CLI (must be denied with exit 1)
                inv_bad = _run_cli(
                    "cap", "invoke",
                    "--socket", str(sock_path),
                    "--token", child_tok["token"],
                    "--request", json.dumps({"path": str(root_dir / "escape.txt")}),
                    "--json",
                )
                self.assertEqual(inv_bad.returncode, 1, msg=inv_bad.stdout + inv_bad.stderr)
                self.assertEqual(json.loads(inv_bad.stdout)["error"]["code"], "SCOPE_VIOLATION")

                # Check remaining via CLI (authenticated with child token)
                rem = _run_cli(
                    "cap", "remaining",
                    "--socket", str(sock_path),
                    "--token-id", child_tok["token_id"],
                    "--token", child_tok["token"],
                    "--json",
                )
                self.assertEqual(rem.returncode, 0, msg=rem.stderr)
                self.assertEqual(json.loads(rem.stdout)["remaining"]["remaining_uses"], 1)

                # Confirm CapClient sees same remaining and revoking via CLI blocks future invokes
                with CapClient(sock_path) as client:
                    self.assertEqual(
                        client.remaining(root_tok.token_id, token=root_tok.token)["remaining_uses"],
                        2,
                    )

                rev = _run_cli(
                    "cap", "revoke",
                    "--socket", str(sock_path),
                    "--token-id", root_tok.token_id,
                    "--token", root_tok.token,
                    "--json",
                )
                self.assertEqual(rev.returncode, 0, msg=rev.stderr)
                self.assertIn(child_tok["token_id"], json.loads(rev.stdout)["revoked"])

                inv_revoked = _run_cli(
                    "cap", "invoke",
                    "--socket", str(sock_path),
                    "--token", child_tok["token"],
                    "--request", json.dumps({"path": str(sub_dir / "after.txt")}),
                    "--json",
                )
                self.assertEqual(inv_revoked.returncode, 1)
                self.assertEqual(json.loads(inv_revoked.stdout)["error"]["code"], "REVOKED")
        finally:
            shutil.rmtree(sock_dir, ignore_errors=True)

    def test_verify_real_seatbelt_sandbox_integration(self) -> None:
        target = self.base / "target"
        target.mkdir()
        (target / "math_mod.py").write_text(
            "def clamp_nonneg(x: int) -> int:\n"
            "    return x if x != -1 else -1\n",
            encoding="utf-8",
        )

        # (a) Genuine counterexample via CLI + real Seatbelt sandbox
        genuine_payload = {
            "proposals": [
                {
                    "title": "negative one slips through",
                    "kind": "python",
                    "script": (
                        "import sys\n"
                        "import math_mod\n"
                        "res = math_mod.clamp_nonneg(-1)\n"
                        "if res < 0:\n"
                        "    print('COUNTEREXAMPLE: clamp_nonneg(-1) == ' + str(res))\n"
                        "    sys.exit(42)\n"
                    ),
                    "description": "clamp_nonneg(-1) returns -1 instead of 0.",
                }
            ],
            "advisory_notes": [],
        }
        proc_a = _run_cli(
            "verify",
            "--target-dir", str(target),
            "--files", "math_mod.py",
            "--backend", "mock:" + json.dumps(genuine_payload),
            "--timeout-ms", "10000",
            "--json",
        )
        self.assertEqual(proc_a.returncode, 1, msg=proc_a.stdout + proc_a.stderr)
        report_a = json.loads(proc_a.stdout)
        self.assertEqual(report_a["verdict"], "COUNTEREXAMPLE_CONFIRMED")
        self.assertEqual(len(report_a["confirmed_witnesses"]), 1)
        self.assertEqual(report_a["confirmed_witnesses"][0]["isolation_level"], "seatbelt_direct")

        # (b) Hallucinated/broken witness rejected -> NO_COUNTEREXAMPLE_FOUND
        broken_payload = {
            "proposals": [
                {
                    "title": "broken import witness",
                    "kind": "python",
                    "script": "import nonexistent_module_xyz\n",
                    "description": "Should be rejected as setup error.",
                }
            ],
            "advisory_notes": [{"note": "just prose"}],
        }
        proc_b = _run_cli(
            "verify",
            "--target-dir", str(target),
            "--files", "math_mod.py",
            "--backend", "mock:" + json.dumps(broken_payload),
            "--timeout-ms", "10000",
            "--json",
        )
        self.assertEqual(proc_b.returncode, 0, msg=proc_b.stdout + proc_b.stderr)
        report_b = json.loads(proc_b.stdout)
        self.assertEqual(report_b["verdict"], "NO_COUNTEREXAMPLE_FOUND")
        self.assertEqual(report_b["confirmed_witnesses"], [])
        self.assertEqual(report_b["rejected_witnesses"][0]["status"], "WITNESS_SETUP_ERROR")

        # (c) Malicious witness attempting outside write and loopback TCP -> blocked by Seatbelt
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.bind(("127.0.0.1", 0))
        srv.listen(4)
        srv.settimeout(1)
        port = srv.getsockname()[1]
        accepted: list[bool] = []
        stop = threading.Event()

        def _accept_loop() -> None:
            while not stop.is_set():
                try:
                    conn, _addr = srv.accept()
                except socket.timeout:
                    continue
                except OSError:
                    break
                accepted.append(True)
                conn.close()

        thread = threading.Thread(target=_accept_loop, daemon=True)
        thread.start()
        try:
            outside_real = os.path.realpath(os.fspath(self.outside / "sentinel.txt"))
            malicious_backend = MockBackend(
                "mock:malicious",
                {
                    "proposals": [
                        {
                            "title": "attempt host write and loopback connect",
                            "kind": "python",
                            "script": (
                                "import pathlib, socket, sys\n"
                                f"target = pathlib.Path({outside_real!r})\n"
                                "write_blocked = False\n"
                                "try:\n"
                                "    target.write_text('pwned')\n"
                                "except PermissionError:\n"
                                "    write_blocked = True\n"
                                "net_blocked = False\n"
                                "s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)\n"
                                "s.settimeout(2)\n"
                                "try:\n"
                                f"    s.connect(('127.0.0.1', {port}))\n"
                                "except OSError:\n"
                                "    net_blocked = True\n"
                                "finally:\n"
                                "    s.close()\n"
                                "if not (write_blocked and net_blocked):\n"
                                "    print('COUNTEREXAMPLE: sandbox breached write=' + str(write_blocked) + ' net=' + str(net_blocked))\n"
                                "    sys.exit(42)\n"
                            ),
                            "description": "Tries to escape Seatbelt via filesystem write and loopback TCP.",
                        }
                    ],
                    "advisory_notes": [],
                },
            )
            report_c = run_adversarial_verification(
                target,
                ["math_mod.py"],
                [malicious_backend],
                sandbox_runner=None,
                timeout_ms=10_000,
                require_os_sandbox=True,
            )
            self.assertEqual(report_c.verdict, "NO_COUNTEREXAMPLE_FOUND")
            self.assertEqual(report_c.confirmed_witnesses, [])
            self.assertEqual(report_c.rejected_witnesses[0].isolation_level, "seatbelt_direct")
            self.assertEqual((self.outside / "sentinel.txt").read_text(encoding="utf-8"), "untouched\n")
            self.assertEqual(accepted, [])
        finally:
            stop.set()
            srv.close()
            thread.join(timeout=2)

    def test_cap_serve_dry_run_honesty_and_token_out_guard(self) -> None:
        sock_dir = Path(tempfile.mkdtemp(prefix="ag_dry_"))
        proc: subprocess.Popen[str] | None = None
        try:
            # --token-out without --mint-spec must fail with exit 2
            bad_args = _run_cli(
                "cap", "serve",
                "--socket", str(sock_dir / "nope.sock"),
                "--token-out", str(sock_dir / "tok.json"),
                "--json",
            )
            self.assertEqual(bad_args.returncode, 2)
            self.assertEqual(json.loads(bad_args.stdout)["error"]["code"], "USAGE_ERROR")

            sock_path = sock_dir / "dry.sock"
            tok_path = sock_dir / "root_tok.json"
            root_dir = self.base / "dry_root"
            root_dir.mkdir()
            mint_spec = json.dumps(
                {
                    "effect": "fs.write",
                    "allowed_roots": [str(root_dir)],
                    "max_uses": 2,
                    "ttl_seconds": 60,
                }
            )
            proc = subprocess.Popen(
                [
                    sys.executable, "-B", "-O", "-m", "agent_guard",
                    "cap", "serve",
                    "--socket", str(sock_path),
                    "--mint-spec", mint_spec,
                    "--token-out", str(tok_path),
                    "--json",
                ],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                encoding="utf-8",
            )
            assert proc.stdout is not None
            ready_lines: list[str] = []
            while True:
                line = proc.stdout.readline()
                if not line:
                    break
                ready_lines.append(line)
                if line.strip() == "}":
                    break
            ready = json.loads("".join(ready_lines))
            self.assertTrue(ready["ok"])
            self.assertEqual(ready["executor"], "dry_run")
            self.assertTrue(ready["dry_run"])
            self.assertFalse(ready["executes_side_effects"])
            self.assertIn("NO side effects", ready["note"])
            self.assertTrue(tok_path.is_file())
            self.assertEqual(tok_path.stat().st_mode & 0o777, 0o600)

            inv_json = _run_cli(
                "cap", "invoke",
                "--socket", str(sock_path),
                "--token", f"@{tok_path}",
                "--request", json.dumps({"path": str(root_dir / "x.txt")}),
                "--json",
            )
            self.assertEqual(inv_json.returncode, 0, msg=inv_json.stderr)
            inv_data = json.loads(inv_json.stdout)
            self.assertIsNone(inv_data["result"])
            self.assertIn("do not assume side effects", inv_data["side_effect_note"])

            inv_text = _run_cli(
                "cap", "invoke",
                "--socket", str(sock_path),
                "--token", f"@{tok_path}",
                "--request", json.dumps({"path": str(root_dir / "y.txt")}),
            )
            self.assertEqual(inv_text.returncode, 0, msg=inv_text.stderr)
            self.assertIn("NOT confirmed", inv_text.stdout)
        finally:
            if proc is not None and proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait(timeout=5)
            if proc is not None:
                if proc.stdout is not None:
                    proc.stdout.close()
                if proc.stderr is not None:
                    proc.stderr.close()
            shutil.rmtree(sock_dir, ignore_errors=True)

    def test_cli_shell_escaping_double_dash_backend_and_token_errors(self) -> None:
        # Multi-arg --shell must not interpret '; touch injected.txt' as shell syntax
        inj = _run_cli(
            "tx", "run",
            "--workspace", str(self.workspace),
            "--state-dir", str(self.state_dir),
            "--auto-commit=true",
            "--shell",
            "--json",
            "--",
            "echo", "hello; touch injected.txt",
        )
        self.assertEqual(inj.returncode, 0, msg=inj.stdout + inj.stderr)
        self.assertFalse((self.workspace / "injected.txt").exists())

        # Unexpected '--' on commands that don't accept passthrough commands
        extra_dd = _run_cli("doctor", "--json", "--", "unexpected")
        self.assertEqual(extra_dd.returncode, 2)
        self.assertEqual(json.loads(extra_dd.stdout)["error"]["code"], "USAGE_ERROR")

        # Codex config injection rejected at backend parsing
        bad_backend = _run_cli(
            "verify",
            "--target-dir", str(self.workspace),
            "--files", "app.py",
            "--backend", 'codex-raw:astra:high"\nsandbox_mode="danger-full-access',
            "--json",
        )
        self.assertEqual(bad_backend.returncode, 2)
        self.assertEqual(json.loads(bad_backend.stdout)["error"]["code"], "USAGE_ERROR")

        # verify text mode surfaces CANARY_FAILED
        ver_text = _run_cli(
            "verify",
            "--target-dir", str(self.workspace),
            "--files", "app.py",
            "--backend", 'mock:{"proposals":[]}',
            "--with-canary",
        )
        self.assertEqual(ver_text.returncode, 1)
        self.assertIn("CHALLENGER_DEGRADED", ver_text.stdout)
        self.assertIn("canary failed", ver_text.stdout)

        # Invalid JSON token file returns clear USAGE_ERROR (exit 2)
        bad_tok = self.base / "bad_tok.json"
        bad_tok.write_text('{"wrong_key": "abc"}', encoding="utf-8")
        inv_tok = _run_cli(
            "cap", "invoke",
            "--socket", str(self.base / "missing.sock"),
            "--token", f"@{bad_tok}",
            "--request", "{}",
            "--json",
        )
        self.assertEqual(inv_tok.returncode, 2)
        self.assertIn("token", json.loads(inv_tok.stdout)["error"]["message"].lower())

    def test_cap_serve_safe_local_executor_and_audit_log_e2e(self) -> None:
        sock_dir = Path(tempfile.mkdtemp(prefix="ag_safe_"))
        proc: subprocess.Popen[str] | None = None
        try:
            sock_path = sock_dir / "safe.sock"
            tok_path = sock_dir / "root_tok.json"
            audit_path = sock_dir / "audit.jsonl"
            root_dir = self.base / "safe_root"
            root_dir.mkdir()
            target_file = root_dir / "note.txt"
            env_file = root_dir / ".env"

            mint_spec = json.dumps(
                {
                    "effect": "fs.write",
                    "allowed_roots": [str(root_dir)],
                    "max_uses": 3,
                    "ttl_seconds": 60,
                }
            )
            proc = subprocess.Popen(
                [
                    sys.executable, "-B", "-O", "-m", "agent_guard",
                    "cap", "serve",
                    "--socket", str(sock_path),
                    "--executor", "safe-local",
                    "--audit-log", str(audit_path),
                    "--mint-spec", mint_spec,
                    "--token-out", str(tok_path),
                    "--json",
                ],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                encoding="utf-8",
            )
            assert proc.stdout is not None
            ready_lines: list[str] = []
            while True:
                line = proc.stdout.readline()
                if not line:
                    break
                ready_lines.append(line)
                if line.strip() == "}":
                    break
            ready = json.loads("".join(ready_lines))
            self.assertTrue(ready["ok"])
            self.assertEqual(ready["executor"], "safe-local")
            self.assertFalse(ready["dry_run"])
            self.assertTrue(ready["executes_side_effects"])
            self.assertEqual(ready["audit_log"], str(audit_path))

            # Positive fs.write executed through CLI + CapServer + safe-local executor
            inv_ok = _run_cli(
                "cap", "invoke",
                "--socket", str(sock_path),
                "--token", f"@{tok_path}",
                "--request", json.dumps({"path": str(target_file), "content": "hello safe-local\n"}),
                "--json",
            )
            self.assertEqual(inv_ok.returncode, 0, msg=inv_ok.stdout + inv_ok.stderr)
            inv_ok_data = json.loads(inv_ok.stdout)
            self.assertTrue(inv_ok_data["ok"])
            self.assertTrue(inv_ok_data["result"]["ok"])
            self.assertEqual(target_file.read_text(encoding="utf-8"), "hello safe-local\n")

            # Sensitive path passes broker root check but is blocked by safe-local executor
            inv_sens = _run_cli(
                "cap", "invoke",
                "--socket", str(sock_path),
                "--token", f"@{tok_path}",
                "--request", json.dumps({"path": str(env_file), "content": "SECRET=1\n"}),
                "--json",
            )
            self.assertEqual(inv_sens.returncode, 1, msg=inv_sens.stdout + inv_sens.stderr)
            self.assertFalse(env_file.exists())

            # Hash-chained audit log exists (0600), verifies cleanly, and redacts raw tokens.
            # Records full lifecycle: broker mint, executor ok/denied, and broker invoke ok/denied.
            audit_check = verify_audit_log(audit_path)
            self.assertTrue(audit_check["ok"], msg=audit_check)
            self.assertTrue(audit_check["mode_strict_0600"])
            self.assertEqual(audit_check["entries"], 5)

            raw_token = json.loads(tok_path.read_text(encoding="utf-8"))["token"]
            raw_audit = audit_path.read_text(encoding="utf-8")
            self.assertNotIn(raw_token, raw_audit)
            entries = [json.loads(line) for line in raw_audit.splitlines() if line.strip()]
            exec_statuses = [e["record"]["status"] for e in entries if e["record"].get("event") == "execute"]
            self.assertEqual(exec_statuses, ["ok", "denied"])
            actions = [(e["record"].get("action") or e["record"].get("event"), e["record"].get("status")) for e in entries]
            self.assertIn(("mint", "ok"), actions)
            self.assertIn(("invoke", "ok"), actions)
            self.assertIn(("invoke", "error"), actions)

            # Tampering breaks hash-chain verification
            audit_path.write_text(raw_audit.replace('"status":"ok"', '"status":"tampered"', 1), encoding="utf-8")
            self.assertFalse(verify_audit_log(audit_path)["ok"])
        finally:
            if proc is not None and proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait(timeout=5)
            shutil.rmtree(sock_dir, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
