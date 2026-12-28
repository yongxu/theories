"""Regression tests for OCap socket auth and tx locking/fail-closed/env hardening."""

from __future__ import annotations

import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

from agent_guard.cli import _read_admin_secret_file
from agent_guard.ocap import CapBroker, CapClient, CapServer, CapabilitySpec, OcapError
from agent_guard.tx import (
    SandboxPolicy,
    _is_sensitive_env_key,
    run_sandboxed_command,
    tx_abort,
    tx_begin,
    tx_commit,
    tx_exec,
    tx_run,
)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent


def _run_cli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", "-O", "-m", "agent_guard", *args],
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
        timeout=30,
    )


class TestOcapSocketAuthHardening(unittest.TestCase):
    def setUp(self) -> None:
        self.broker = CapBroker()
        self.root = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice", "bob"),
                max_uses=5,
                ttl_seconds=300,
            )
        )
        self.child_a = self.broker.attenuate(
            self.root.token,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                max_uses=3,
                ttl_seconds=200,
            ),
        )
        self.grandchild_a = self.broker.attenuate(
            self.child_a.token,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                max_uses=2,
                ttl_seconds=100,
            ),
        )
        self.child_b = self.broker.attenuate(
            self.root.token,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("bob",),
                max_uses=2,
                ttl_seconds=200,
            ),
        )
        self.sock_dir = Path(tempfile.mkdtemp(prefix="ag_ocap_auth_"))
        self.sock_path = self.sock_dir / "b.sock"

    def tearDown(self) -> None:
        shutil.rmtree(self.sock_dir, ignore_errors=True)

    def test_unauthenticated_revoke_and_remaining_rejected(self) -> None:
        with CapServer(self.broker, self.sock_path):
            client = CapClient(self.sock_path)
            with self.assertRaises(OcapError) as rev_ctx:
                client.revoke(self.child_a.token_id)
            self.assertEqual(rev_ctx.exception.code, "INVALID_SIGNATURE")

            with self.assertRaises(OcapError) as rem_ctx:
                client.remaining(self.child_a.token_id)
            self.assertEqual(rem_ctx.exception.code, "INVALID_SIGNATURE")

            # Verify forged token and wrong admin_secret are also rejected.
            with self.assertRaises(OcapError) as forged_ctx:
                client.revoke(self.child_a.token_id, token=self.child_a.token + "x")
            self.assertIn(forged_ctx.exception.code, ("INVALID_SIGNATURE", "MALFORMED_TOKEN"))

            with self.assertRaises(OcapError) as admin_ctx:
                client.remaining(self.child_a.token_id, admin_secret="wrong-secret")
            self.assertEqual(admin_ctx.exception.code, "INVALID_SIGNATURE")

            # Token remains usable and unrevoked.
            self.assertFalse(self.broker.remaining(self.child_a.token_id)["revoked"])

    def test_child_cannot_revoke_or_inspect_parent_or_sibling(self) -> None:
        with CapServer(self.broker, self.sock_path):
            client = CapClient(self.sock_path)

            # Child cannot revoke or inspect parent.
            with self.assertRaises(OcapError) as rev_parent:
                client.revoke(self.root.token_id, token=self.child_a.token)
            self.assertEqual(rev_parent.exception.code, "SCOPE_VIOLATION")

            with self.assertRaises(OcapError) as rem_parent:
                client.remaining(self.root.token_id, token=self.child_a.token)
            self.assertEqual(rem_parent.exception.code, "SCOPE_VIOLATION")

            # Child cannot revoke or inspect sibling.
            with self.assertRaises(OcapError) as rev_sib:
                client.revoke(self.child_b.token_id, token=self.child_a.token)
            self.assertEqual(rev_sib.exception.code, "SCOPE_VIOLATION")

            with self.assertRaises(OcapError) as rem_sib:
                client.remaining(self.child_b.token_id, token=self.child_a.token)
            self.assertEqual(rem_sib.exception.code, "SCOPE_VIOLATION")

            # Child cannot probe unknown token IDs (returns SCOPE_VIOLATION, not existence leak).
            with self.assertRaises(OcapError) as rem_unknown:
                client.remaining("nonexistent-token-id", token=self.child_a.token)
            self.assertEqual(rem_unknown.exception.code, "SCOPE_VIOLATION")

            # Neither root nor sibling was revoked.
            self.assertFalse(self.broker.remaining(self.root.token_id)["revoked"])
            self.assertFalse(self.broker.remaining(self.child_b.token_id)["revoked"])

            # Both token and caller_token supplied together fails closed.
            with self.assertRaises(OcapError) as both_ctx:
                client._call(
                    {
                        "op": "remaining",
                        "token_id": self.child_a.token_id,
                        "token": self.child_a.token,
                        "caller_token": self.root.token,
                    }
                )
            self.assertEqual(both_ctx.exception.code, "MALFORMED_TOKEN")

    def test_self_ancestor_and_caller_token_alias_authorized(self) -> None:
        with CapServer(self.broker, self.sock_path):
            client = CapClient(self.sock_path)

            # Self remaining succeeds.
            rem_self = client.remaining(self.child_a.token_id, token=self.child_a.token)
            self.assertEqual(rem_self["remaining_uses"], 3)

            # Ancestor (root) inspecting grandchild succeeds via caller_token field.
            rem_desc = client._call(
                {
                    "op": "remaining",
                    "token_id": self.grandchild_a.token_id,
                    "caller_token": self.root.token,
                }
            )
            self.assertTrue(rem_desc["ok"])
            self.assertEqual(rem_desc["remaining"]["remaining_uses"], 2)

            # Parent (child_a) revoking grandchild succeeds and leaves root & sibling intact.
            rev_desc = client.revoke(self.grandchild_a.token_id, token=self.child_a.token)
            self.assertEqual(rev_desc, [self.grandchild_a.token_id])
            self.assertTrue(self.broker.remaining(self.grandchild_a.token_id)["revoked"])
            self.assertFalse(self.broker.remaining(self.child_a.token_id)["revoked"])
            self.assertFalse(self.broker.remaining(self.child_b.token_id)["revoked"])

            # Self revoke succeeds and even revoked token can still inspect its own status.
            rev_self = client.revoke(self.child_b.token_id, token=self.child_b.token)
            self.assertEqual(rev_self, [self.child_b.token_id])
            rem_revoked = client.remaining(self.child_b.token_id, token=self.child_b.token)
            self.assertTrue(rem_revoked["revoked"])
            self.assertFalse(self.broker.remaining(self.root.token_id)["revoked"])

    def test_admin_secret_auth_and_non_leakage(self) -> None:
        admin_secret = "test-admin-secret-value-987654"
        with CapServer(self.broker, self.sock_path, admin_secret=admin_secret):
            client = CapClient(self.sock_path)

            with self.assertRaises(OcapError) as bad_ctx:
                client.revoke(self.root.token_id, admin_secret="nope")
            self.assertEqual(bad_ctx.exception.code, "INVALID_SIGNATURE")

            # Passing invalid admin_secret alongside a valid caller_token still fails closed.
            with self.assertRaises(OcapError) as bad_combo:
                client.remaining(
                    self.child_a.token_id,
                    token=self.child_a.token,
                    admin_secret="nope",
                )
            self.assertEqual(bad_combo.exception.code, "INVALID_SIGNATURE")

            rem = client.remaining(self.child_a.token_id, admin_secret=admin_secret)
            self.assertEqual(rem["token_id"], self.child_a.token_id)

            revoked = client.revoke(self.root.token_id, admin_secret=admin_secret)
            self.assertIn(self.root.token_id, revoked)
            self.assertIn(self.child_a.token_id, revoked)
            self.assertIn(self.grandchild_a.token_id, revoked)
            self.assertIn(self.child_b.token_id, revoked)

            # Secret must never appear in broker audit log.
            self.assertNotIn(admin_secret, json.dumps(self.broker.audit_log()))

    def test_cli_cap_serve_generates_0600_admin_secret_file(self) -> None:
        admin_file = self.sock_dir / "admin.secret"
        tok_file = self.sock_dir / "root.token.json"
        mint_spec = json.dumps(
            {
                "effect": "msg.send",
                "allowed_recipients": ["alice"],
                "max_uses": 2,
                "ttl_seconds": 60,
            }
        )
        proc = subprocess.Popen(
            [
                sys.executable,
                "-B",
                "-O",
                "-m",
                "agent_guard",
                "cap",
                "serve",
                "--socket",
                str(self.sock_path),
                "--mint-spec",
                mint_spec,
                "--token-out",
                str(tok_file),
                "--admin-secret-file",
                str(admin_file),
                "--json",
            ],
            cwd=str(REPO_ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            assert proc.stdout is not None
            chunks: list[str] = []
            while True:
                line = proc.stdout.readline()
                if not line:
                    break
                chunks.append(line)
                if line.strip() == "}":
                    break
            ready = json.loads("".join(chunks))
            self.assertTrue(ready["ok"])
            self.assertEqual(stat.S_IMODE(os.lstat(admin_file).st_mode), 0o600)
            secret_val = admin_file.read_text(encoding="utf-8").strip()
            self.assertTrue(len(secret_val) >= 32)
            self.assertNotIn(secret_val, json.dumps(ready))

            tok_id = ready["token_id"]

            # Unauthenticated CLI remaining fails with exit 1.
            unauth = _run_cli(
                "cap", "remaining",
                "--socket", str(self.sock_path),
                "--token-id", tok_id,
                "--json",
            )
            self.assertEqual(unauth.returncode, 1, msg=unauth.stdout + unauth.stderr)
            self.assertEqual(json.loads(unauth.stdout)["error"]["code"], "INVALID_SIGNATURE")

            # Admin-secret CLI remaining and revoke succeed.
            rem = _run_cli(
                "cap", "remaining",
                "--socket", str(self.sock_path),
                "--token-id", tok_id,
                "--admin-secret-file", str(admin_file),
                "--json",
            )
            self.assertEqual(rem.returncode, 0, msg=rem.stdout + rem.stderr)
            self.assertEqual(json.loads(rem.stdout)["remaining"]["remaining_uses"], 2)

            rev = _run_cli(
                "cap", "revoke",
                "--socket", str(self.sock_path),
                "--token-id", tok_id,
                "--admin-secret-file", str(admin_file),
                "--json",
            )
            self.assertEqual(rev.returncode, 0, msg=rev.stdout + rev.stderr)
            self.assertEqual(json.loads(rev.stdout)["revoked"], [tok_id])
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=5)
            if proc.stdout is not None:
                proc.stdout.close()
            if proc.stderr is not None:
                proc.stderr.close()

    def test_read_admin_secret_file_rejects_permissive_and_non_regular(self) -> None:
        secret_file = self.sock_dir / "manual.secret"
        secret_file.write_text("my-secret-value-123456\n", encoding="utf-8")

        # Overly permissive modes fail closed with chmod 0600 guidance.
        for bad_mode in (0o644, 0o640, 0o604):
            os.chmod(secret_file, bad_mode)
            with self.assertRaises(ValueError) as ctx:
                _read_admin_secret_file(secret_file)
            self.assertIn("chmod 0600", str(ctx.exception))

        # 0600 regular file is accepted.
        os.chmod(secret_file, 0o600)
        self.assertEqual(_read_admin_secret_file(secret_file), "my-secret-value-123456")

        # Empty 0600 file fails closed.
        empty_file = self.sock_dir / "empty.secret"
        empty_file.write_text("  \n", encoding="utf-8")
        os.chmod(empty_file, 0o600)
        with self.assertRaises(ValueError):
            _read_admin_secret_file(empty_file)

        # Non-regular file (FIFO) fails closed without blocking.
        if hasattr(os, "mkfifo"):
            fifo_path = self.sock_dir / "secret.fifo"
            os.mkfifo(fifo_path, 0o600)
            os.chmod(fifo_path, 0o600)
            with self.assertRaises(ValueError) as fifo_ctx:
                _read_admin_secret_file(fifo_path)
            self.assertIn("not a regular file", str(fifo_ctx.exception))

        # Symlink fails closed when O_NOFOLLOW is supported.
        if hasattr(os, "O_NOFOLLOW"):
            link_path = self.sock_dir / "link.secret"
            os.symlink(secret_file, link_path)
            with self.assertRaises(OSError):
                _read_admin_secret_file(link_path)


class TestTxHardening(unittest.TestCase):
    def setUp(self) -> None:
        self.base = Path(tempfile.mkdtemp(prefix="ag_tx_hard_"))
        self.workspace = self.base / "ws"
        self.state_dir = self.base / "state"
        self.workspace.mkdir()
        (self.workspace / "base.txt").write_text("ok\n", encoding="utf-8")

    def tearDown(self) -> None:
        shutil.rmtree(self.base, ignore_errors=True)

    def test_tx_exec_serializes_with_session_lock(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        policy = SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True)
        log_file = "events.log"
        # First exec holds lock and records enter/exit timestamps around a sleep;
        # second exec (and concurrent commit) must wait until the first releases the lock.
        script = (
            "import pathlib, sys, time; "
            "tag = sys.argv[1]; "
            "p = pathlib.Path('events.log'); "
            "old = p.read_text() if p.exists() else ''; "
            "p.write_text(old + f'{tag}:start\\n'); "
            "time.sleep(0.35); "
            "old = p.read_text(); "
            "p.write_text(old + f'{tag}:end\\n')"
        )
        errors: list[BaseException] = []

        def _worker(tag: str) -> None:
            try:
                res = tx_exec(
                    session.session_id,
                    [sys.executable, "-c", script, tag],
                    policy,
                    state_dir=self.state_dir,
                )
                if res.returncode != 0:
                    errors.append(RuntimeError(f"{tag} failed: {res.stderr}"))
            except BaseException as exc:
                errors.append(exc)

        t1 = threading.Thread(target=_worker, args=("A",))
        t2 = threading.Thread(target=_worker, args=("B",))
        t1.start()
        time.sleep(0.05)
        t2.start()
        t1.join(timeout=15)
        t2.join(timeout=15)

        self.assertEqual(errors, [])
        lines = (Path(session.sandbox_dir) / log_file).read_text(encoding="utf-8").splitlines()
        self.assertIn(lines, (["A:start", "A:end", "B:start", "B:end"], ["B:start", "B:end", "A:start", "A:end"]))

        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_tx_exec_and_commit_cannot_race(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        policy = SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True)
        exec_done = threading.Event()
        commit_out: dict[str, object] = {}

        def _exec_slow() -> None:
            res = tx_exec(
                session.session_id,
                [
                    sys.executable,
                    "-c",
                    "import pathlib, time; time.sleep(0.35); pathlib.Path('slow.txt').write_text('done\\n')",
                ],
                policy,
                state_dir=self.state_dir,
            )
            commit_out["exec_rc"] = res.returncode
            exec_done.set()

        def _commit_wait() -> None:
            commit_out["info"] = tx_commit(session.session_id, state_dir=self.state_dir)
            commit_out["exec_finished_before_commit"] = exec_done.is_set()

        t_exec = threading.Thread(target=_exec_slow)
        t_commit = threading.Thread(target=_commit_wait)
        t_exec.start()
        time.sleep(0.05)
        t_commit.start()
        t_exec.join(timeout=15)
        t_commit.join(timeout=15)

        self.assertEqual(commit_out.get("exec_rc"), 0)
        self.assertTrue(commit_out.get("exec_finished_before_commit"))
        self.assertEqual((self.workspace / "slow.txt").read_text(encoding="utf-8"), "done\n")

    def test_tx_run_auto_commit_refuses_on_nonzero_and_timeout(self) -> None:
        policy = SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True)

        # Non-zero exit must NOT auto-commit by default.
        r_fail = tx_run(
            self.workspace,
            "echo partial > fail_out.txt && exit 3",
            policy,
            auto_commit=True,
            state_dir=self.state_dir,
            shell=True,
        )
        self.assertEqual(r_fail["status"], "aborted")
        self.assertTrue(r_fail["auto_commit_refused"])
        self.assertEqual(r_fail["auto_commit_refused_reason"], "returncode=3")
        self.assertEqual(r_fail["exec_result"]["returncode"], 3)
        self.assertFalse((self.workspace / "fail_out.txt").exists())

        # Timeout must NOT auto-commit by default.
        r_timeout = tx_run(
            self.workspace,
            "echo partial > timeout_out.txt && sleep 5",
            SandboxPolicy(network="deny", timeout_ms=250, require_os_sandbox=True),
            auto_commit=True,
            state_dir=self.state_dir,
            shell=True,
        )
        self.assertEqual(r_timeout["status"], "aborted")
        self.assertTrue(r_timeout["auto_commit_refused"])
        self.assertEqual(r_timeout["auto_commit_refused_reason"], "timed_out")
        self.assertTrue(r_timeout["exec_result"]["timed_out"])
        self.assertFalse((self.workspace / "timeout_out.txt").exists())

        # Exit 0 commits normally.
        r_ok = tx_run(
            self.workspace,
            "echo good > ok_out.txt",
            policy,
            auto_commit=True,
            state_dir=self.state_dir,
            shell=True,
        )
        self.assertEqual(r_ok["status"], "committed")
        self.assertEqual((self.workspace / "ok_out.txt").read_text(encoding="utf-8"), "good\n")

        # Explicit commit_on_failure=True allows committing even on non-zero exit.
        r_override = tx_run(
            self.workspace,
            "echo kept_anyway > override_out.txt && exit 2",
            policy,
            auto_commit=True,
            commit_on_failure=True,
            state_dir=self.state_dir,
            shell=True,
        )
        self.assertEqual(r_override["status"], "committed")
        self.assertEqual(r_override["exec_result"]["returncode"], 2)
        self.assertEqual((self.workspace / "override_out.txt").read_text(encoding="utf-8"), "kept_anyway\n")

    def test_pattern_based_secret_env_stripping_preserves_safe_vars(self) -> None:
        secrets_to_strip = {
            "MY_CUSTOM_KEY": "s1",
            "custom_api_token": "s2",
            "SERVICE_SECRET": "s3",
            "DB_PASSWORD": "s4",
            "SMTP_PASS": "s5",
            "APP_CREDENTIALS_JSON": "s6",
            "OAUTH_AUTH_HEADER": "s7",
            "API_AUTH": "s7a",
            "OAUTH_TOKEN": "s7b",
            "SERVICE_AUTH_KEY": "s7c",
            "SERVICE_AUTH_HEADER": "s7d",
            "AUTH_HEADER": "s7e",
            "AUTH_TOKEN": "s7f",
            "OAUTH_SECRET": "s7g",
            "AUTH": "s7h",
            "aws_custom_var": "s8",
            "ANTHROPIC_CUSTOM_ENDPOINT": "s9",
            "OPENAI_ORG_ID": "s10",
            "GEMINI_CUSTOM_FLAG": "s11",
            "GOOGLE_API_CUSTOM": "s12",
            "GH_ENTERPRISE_TOKEN": "s13",
            "GITHUB_PAT": "s14",
            "NPM_TOKEN": "s15",
            "PYPI_PASSWORD": "s16",
            "DATABASE_URL": "s17",
            "PRIVATE_KEY": "s18",
            "MY_SECRET_V2": "s19",
            "DYLD_FORCE_FLAT_NAMESPACE": "s20",
        }
        safe_to_keep = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "LANG": "C.UTF-8",
            "LC_ALL": "C.UTF-8",
            "TERM": "xterm-256color",
            "USER": "tester",
            "SHELL": "/bin/sh",
            "PWD": str(self.workspace),
            "DEVELOPER_DIR": "/Applications/Xcode.app/Contents/Developer",
            "MY_AUTHOR": "ren",
            "GIT_AUTHOR_NAME": "Ren",
            "GIT_AUTHOR_EMAIL": "ren@example.invalid",
            "SAFE_PLAIN_FLAG": "hello",
        }

        for key in secrets_to_strip:
            self.assertTrue(_is_sensitive_env_key(key), f"Expected stripped: {key}")
        for key in safe_to_keep:
            self.assertFalse(_is_sensitive_env_key(key), f"Expected kept: {key}")

        with mock.patch.dict(os.environ, {**secrets_to_strip, **safe_to_keep}, clear=False):
            res = run_sandboxed_command(
                self.workspace,
                [sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        seen = json.loads(res.stdout)
        for key in secrets_to_strip:
            self.assertNotIn(key, seen, f"Secret env leaked into sandbox: {key}")
        from agent_guard.tx import _resolve_real_git_bin_dir

        # macOS Seatbelt PATH fast path (real_git_dir prepended) originated in c686d019d8.
        real_git_dir = _resolve_real_git_bin_dir() if sys.platform == "darwin" else None
        for key, val in safe_to_keep.items():
            if key == "PATH" and real_git_dir:
                orig_parts = [p for p in val.split(os.pathsep) if p]
                expected_path = os.pathsep.join(
                    [real_git_dir] + [p for p in orig_parts if p != real_git_dir]
                )
                self.assertEqual(seen.get(key), expected_path, f"Safe env missing or altered: {key}")
            else:
                self.assertEqual(seen.get(key), val, f"Safe env missing or altered: {key}")
        self.assertIn("HOME", seen)
        self.assertIn("TMPDIR", seen)


if __name__ == "__main__":
    unittest.main()
