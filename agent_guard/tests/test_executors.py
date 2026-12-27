"""Focused tests for agent_guard.executors."""

from __future__ import annotations

import base64
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from agent_guard.executors import (
    AuditLedger,
    GENESIS_HASH,
    build_safe_executor,
    execute_fs_write,
    execute_git_push,
    execute_shell_exec,
    verify_audit_log,
)
from agent_guard.ocap import (
    CapBroker,
    CapClient,
    CapServer,
    CapabilitySpec,
    OcapError,
)


class TestFsWrite(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="ag_exec_fs_")
        self.base = Path(self._tmp.name)
        self.root = self.base / "root"
        self.outside = self.base / "outside"
        self.root.mkdir()
        self.outside.mkdir()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_positive_utf8_and_overwrite_and_mode(self) -> None:
        target = self.root / "sub" / "hello.txt"
        res = execute_fs_write(
            {"path": str(target), "content": "hello world\n", "mode": 0o600},
            [str(self.root)],
            max_write_bytes=12,
        )
        self.assertTrue(res["ok"])
        self.assertEqual(res["effect"], "fs.write")
        self.assertEqual(res["bytes_written"], 12)
        self.assertEqual(target.read_text(encoding="utf-8"), "hello world\n")
        self.assertEqual(stat.S_IMODE(os.lstat(target).st_mode), 0o600)

        res2 = execute_fs_write(
            {"path": str(target), "content": "updated"},
            [str(self.root)],
        )
        self.assertTrue(res2["ok"])
        self.assertEqual(target.read_text(encoding="utf-8"), "updated")

    def test_positive_base64_and_tighter_request_max_bytes(self) -> None:
        raw = b"\x00\x01\x02\xffbinary"
        b64 = base64.b64encode(raw).decode("ascii")
        target = self.root / "blob.bin"
        res = execute_fs_write(
            {"path": str(target), "content_b64": b64, "max_bytes": len(raw)},
            [str(self.root)],
            max_write_bytes=1024,
        )
        self.assertTrue(res["ok"])
        self.assertEqual(target.read_bytes(), raw)

        with self.assertRaises(OcapError) as ctx:
            execute_fs_write(
                {"path": str(target), "content": "abc", "max_bytes": 2048},
                [str(self.root)],
                max_write_bytes=1024,
            )
        self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

    def test_max_write_bytes_and_exact_int_checks(self) -> None:
        target = self.root / "size.txt"
        with self.assertRaises(OcapError) as ctx:
            execute_fs_write(
                {"path": str(target), "content": "12345"},
                [str(self.root)],
                max_write_bytes=4,
            )
        self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")
        self.assertFalse(target.exists())

        for bad_cap in (True, False, 10.0, -1, "10"):
            with self.assertRaises(OcapError):
                execute_fs_write(
                    {"path": str(target), "content": "a"},
                    [str(self.root)],
                    max_write_bytes=bad_cap,  # type: ignore[arg-type]
                )

        with self.assertRaises(OcapError):
            execute_fs_write(
                {"path": str(target), "content": "a", "mode": 0o4755},
                [str(self.root)],
            )

    def test_traversal_and_outside_root_blocked(self) -> None:
        cases = [
            str(self.outside / "escape.txt"),
            str(self.root / ".." / "outside" / "escape.txt"),
            str(self.root / "a" / ".." / "b.txt"),
            str(self.root) + "\\..\\outside\\escape.txt",
            str(self.root),
            str(self.root / "bad\x00.txt"),
            str(self.root / "surrogate_\ud800.txt"),
        ]
        for bad_path in cases:
            with self.subTest(path=bad_path):
                with self.assertRaises(OcapError) as ctx:
                    execute_fs_write(
                        {"path": bad_path, "content": "nope"},
                        [str(self.root)],
                    )
                self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")
        self.assertEqual(list(self.outside.iterdir()), [])

    def test_symlink_attacks_blocked(self) -> None:
        outside_file = self.outside / "victim.txt"
        outside_file.write_text("original", encoding="utf-8")
        internal_file = self.root / "real.txt"
        internal_file.write_text("keep", encoding="utf-8")

        link_out = self.root / "link_out.txt"
        os.symlink(outside_file, link_out)
        link_in = self.root / "link_in.txt"
        os.symlink(internal_file, link_in)
        dangling = self.root / "dangling.txt"
        os.symlink(self.outside / "created.txt", dangling)
        dir_link_out = self.root / "dir_out"
        os.symlink(self.outside, dir_link_out)
        real_sub = self.root / "real_sub"
        real_sub.mkdir()
        dir_link_in = self.root / "dir_in"
        os.symlink(real_sub, dir_link_in)
        loop_a = self.root / "loop_a"
        loop_b = self.root / "loop_b"
        os.symlink(loop_b, loop_a)
        os.symlink(loop_a, loop_b)

        for bad_path in (
            link_out,
            link_in,
            dangling,
            dir_link_out / "pwn.txt",
            dir_link_out / "new_sub" / "pwn.txt",
            dir_link_in / "via_sym.txt",
            loop_a,
        ):
            with self.subTest(path=str(bad_path)):
                with self.assertRaises(OcapError) as ctx:
                    execute_fs_write(
                        {"path": str(bad_path), "content": "pwned"},
                        [str(self.root)],
                    )
                self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

        self.assertEqual(outside_file.read_text(encoding="utf-8"), "original")
        self.assertEqual(internal_file.read_text(encoding="utf-8"), "keep")
        self.assertFalse((self.outside / "created.txt").exists())
        self.assertFalse((self.outside / "pwn.txt").exists())
        self.assertFalse((real_sub / "via_sym.txt").exists())

    def test_non_regular_target_blocked(self) -> None:
        sub = self.root / "subdir"
        sub.mkdir()
        with self.assertRaises(OcapError):
            execute_fs_write({"path": str(sub), "content": "x"}, [str(self.root)])

        fifo = self.root / "pipe"
        os.mkfifo(fifo)
        with self.assertRaises(OcapError):
            execute_fs_write({"path": str(fifo), "content": "x"}, [str(self.root)])

    def test_sensitive_paths_case_insensitive_blocked(self) -> None:
        sensitive_rels = [
            ".env",
            ".ENV",
            ".env.local",
            ".Env.Production",
            ".ssh/config",
            ".SSH/authorized_keys",
            ".aws/credentials",
            ".AWS/config",
            "id_rsa",
            "ID_RSA",
            "sub/id_ed25519",
            "sub/Id_Ed25519",
            ".netrc",
            ".NETRC",
            "tls/server.pem",
            "tls/SERVER.PEM",
            "tls/priv.key",
            "tls/PRIV.KEY",
            ".git/hooks/pre-commit",
            ".GIT/HOOKS/post-checkout",
            ".git/config",
            ".GIT/CONFIG",
            ".git",
        ]
        for rel in sensitive_rels:
            with self.subTest(rel=rel):
                with self.assertRaises(OcapError) as ctx:
                    execute_fs_write(
                        {"path": str(self.root / rel), "content": "secret"},
                        [str(self.root)],
                    )
                self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

        ssh_root = self.base / ".SSH"
        ssh_root.mkdir()
        with self.assertRaises(OcapError):
            execute_fs_write(
                {"path": str(ssh_root / "config"), "content": "Host *"},
                [str(ssh_root)],
            )

    def test_payload_validation_and_spec_roots_type(self) -> None:
        target = self.root / "x.txt"
        with self.assertRaises(OcapError):
            execute_fs_write({"path": str(target)}, [str(self.root)])
        with self.assertRaises(OcapError):
            execute_fs_write(
                {"path": str(target), "content": "a", "content_b64": "YQ=="},
                [str(self.root)],
            )
        with self.assertRaises(OcapError):
            execute_fs_write(
                {"path": str(target), "content_b64": "not-base64!!!"},
                [str(self.root)],
            )
        with self.assertRaises(OcapError):
            execute_fs_write(
                {"path": str(target), "content": "a"},
                str(self.root),  # type: ignore[arg-type]
            )
        with self.assertRaises(OcapError):
            execute_fs_write(
                {"path": str(target), "content": "a", "extra": 1},
                [str(self.root)],
            )


class TestShellExec(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="ag_exec_sh_")
        self.cwd = Path(self._tmp.name)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_positive_argv_literal_metacharacters_seatbelt_and_direct(self) -> None:
        marker = self.cwd / "injected.txt"
        payload = f"hello; touch {marker} $(id)"
        for use_sb in (False, True):
            with self.subTest(use_seatbelt=use_sb):
                res = execute_shell_exec(
                    {"argv": ["/bin/echo", payload], "cwd": str(self.cwd)},
                    use_seatbelt=use_sb,
                )
                self.assertTrue(res["ok"])
                self.assertEqual(res["returncode"], 0)
                self.assertFalse(res["timed_out"])
                self.assertEqual(res["stdout"].strip(), payload)
                self.assertFalse(marker.exists())
                if use_sb:
                    self.assertEqual(res["isolation_level"], "seatbelt_direct")
                else:
                    self.assertEqual(res["isolation_level"], "unsandboxed_direct")

    def test_shell_injection_vectors_blocked(self) -> None:
        bad_requests = [
            {"argv": ["/bin/echo", "hi"], "shell": True},
            {"argv": ["/bin/echo", "hi"], "shell": "true"},
            {"argv": "/bin/echo hi"},
            {"command": "echo hi; id"},
            {"cmd": "echo hi"},
            {"script": "echo hi"},
            {"argv": []},
            {"argv": ["", "arg"]},
            {"argv": ["/bin/echo", "a\x00b"]},
            {"argv": ["/bin/echo", "bad\ud800"]},
            {"argv": ["/bin/echo", "ok"], "env": {"LD_PRELOAD": "/tmp/evil.so"}},
            {"argv": ["/bin/echo", "ok"], "env": {"LD_AUDIT": "/tmp/evil.so"}},
            {"argv": ["/bin/echo", "ok"], "env": {"DYLD_INSERT_LIBRARIES": "/tmp/evil.dylib"}},
            {"argv": ["/bin/echo", "ok"], "env": {"DYLD_FORCE_FLAT_NAMESPACE": "1"}},
            {"argv": ["/bin/echo", "ok"], "env": {"DYLD_FALLBACK_LIBRARY_PATH": "/tmp"}},
            {"argv": ["/bin/echo", "ok"], "env": {"dyld_insert_libraries": "/tmp/evil.dylib"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_SSH_COMMAND": "sh -c id"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_CONFIG_COUNT": "1"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_CONFIG_KEY_0": "core.fsmonitor"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_CONFIG_VALUE_0": "id"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_CONFIG_PARAMETERS": "'core.pager=id'"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_CONFIG_SYSTEM": "/tmp/gitconfig"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_CONFIG_GLOBAL": "/tmp/gitconfig"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_CONFIG_NOSYSTEM": "0"}},
            {"argv": ["/bin/echo", "ok"], "env": {"git_config_count": "1"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_DIR": "/tmp/fakegit"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_WORK_TREE": "/tmp"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_COMMON_DIR": "/tmp"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_OBJECT_DIRECTORY": "/tmp"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_ALTERNATE_OBJECT_DIRECTORIES": "/tmp"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_TEMPLATE_DIR": "/tmp"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_INDEX_FILE": "/tmp/idx"}},
            {"argv": ["/bin/echo", "ok"], "env": {"GIT_PROXY_COMMAND": "sh"}},
            {"argv": ["/bin/echo", "ok"], "env": {"HOME": "/tmp/fakehome"}},
            {"argv": ["/bin/echo", "ok"], "env": {"TMPDIR": "/tmp/faketmp"}},
            {"argv": ["/bin/echo", "ok"], "env": {"TEMP": "/tmp/faketmp"}},
            {"argv": ["/bin/echo", "ok"], "env": {"TMP": "/tmp/faketmp"}},
            {"argv": ["/bin/echo", "ok"], "env": {"XDG_CONFIG_HOME": "/tmp/fakecfg"}},
            {"argv": ["/bin/echo", "ok"], "env": {"PATH": "/tmp/fakepath"}},
            {"argv": ["/bin/echo", "ok"], "env": {"SHELL": "/bin/sh"}},
            {"argv": ["/bin/echo", "ok"], "env": {"IFS": ":"}},
            {"argv": ["/bin/echo", "ok"], "env": {"BASH_FUNC_ls%%": "() { id; }"}},
            {"argv": ["/bin/echo", "ok"], "timeout_ms": True},
            {"argv": ["/bin/echo", "ok"], "timeout_ms": 100.5},
            {"argv": ["/bin/echo", "ok"], "max_capture_bytes": False},
            {"argv": ["/bin/echo", "ok"], "cwd": str(self.cwd / "..")},
        ]
        for req in bad_requests:
            with self.subTest(req=req):
                with self.assertRaises(OcapError) as ctx:
                    execute_shell_exec(req, use_seatbelt=False)
                self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

    def test_timeout_and_capture_cap(self) -> None:
        for use_sb in (False, True):
            with self.subTest(use_seatbelt=use_sb):
                res_to = execute_shell_exec(
                    {
                        "argv": [sys.executable, "-c", "import time; time.sleep(5)"],
                        "cwd": str(self.cwd),
                        "timeout_ms": 200,
                    },
                    use_seatbelt=use_sb,
                )
                self.assertFalse(res_to["ok"])
                self.assertTrue(res_to["timed_out"])

                res_cap = execute_shell_exec(
                    {
                        "argv": [sys.executable, "-c", "print('A' * 2000)"],
                        "cwd": str(self.cwd),
                        "max_capture_bytes": 64,
                    },
                    use_seatbelt=use_sb,
                )
                self.assertTrue(res_cap["ok"])
                self.assertTrue(res_cap["stdout_truncated"])
                self.assertLessEqual(len(res_cap["stdout"].encode("utf-8")), 64)

        with self.assertRaises(OcapError):
            execute_shell_exec(
                {"argv": ["/bin/echo", "x"], "timeout_ms": 5000},
                max_timeout_ms=1000,
                use_seatbelt=False,
            )
        with self.assertRaises(OcapError):
            execute_shell_exec(
                {"argv": ["/bin/echo", "x"], "max_capture_bytes": 200},
                max_capture_bytes=100,
                use_seatbelt=False,
            )

    def test_cwd_roots_enforced(self) -> None:
        allowed = self.cwd / "allowed"
        other = self.cwd / "other"
        allowed.mkdir()
        other.mkdir()
        with self.assertRaises(OcapError):
            execute_shell_exec(
                {"argv": ["/bin/echo", "x"], "cwd": str(other)},
                cwd_roots=[str(allowed)],
                use_seatbelt=False,
            )


class TestGitPush(unittest.TestCase):
    def test_defaults_to_dry_run_even_if_request_sets_false(self) -> None:
        res = execute_git_push(
            {"remote": "origin", "branch": "main", "dry_run": False},
        )
        self.assertTrue(res["ok"])
        self.assertTrue(res["dry_run"])
        self.assertFalse(res["executed"])
        self.assertFalse(res["live_allowed"])
        self.assertIn("--dry-run", res["argv"])
        self.assertIn("--", res["argv"])
        self.assertEqual(res["argv"][-2:], ["origin", "refs/heads/main:refs/heads/main"])

    def test_force_and_dangerous_flags_and_refspecs_blocked(self) -> None:
        bad_requests = [
            {"remote": "origin", "branch": "main", "force": True},
            {"remote": "origin", "branch": "main", "force": 1},
            {"remote": "origin", "branch": "main", "flags": ["--force"]},
            {"remote": "origin", "branch": "main", "flags": ["-f"]},
            {"remote": "origin", "branch": "main", "flags": ["-vf"]},
            {"remote": "origin", "branch": "main", "flags": ["-fu"]},
            {"remote": "origin", "branch": "main", "flags": ["--force-with-lease"]},
            {"remote": "origin", "branch": "main", "flags": ["--force-with-lease=refs/heads/main"]},
            {"remote": "origin", "branch": "main", "flags": ["--force-if-includes"]},
            {"remote": "origin", "branch": "main", "flags": ["--for"]},
            {"remote": "origin", "branch": "main", "flags": ["--mirror"]},
            {"remote": "origin", "branch": "main", "flags": ["--mir"]},
            {"remote": "origin", "branch": "main", "flags": ["--delete"]},
            {"remote": "origin", "branch": "main", "flags": ["--delete=main"]},
            {"remote": "origin", "branch": "main", "flags": ["-d"]},
            {"remote": "origin", "branch": "main", "flags": ["-vd"]},
            {"remote": "origin", "branch": "main", "flags": ["--all"]},
            {"remote": "origin", "branch": "main", "flags": ["--tags"]},
            {"remote": "origin", "branch": "main", "flags": ["--prune"]},
            {"remote": "origin", "branch": "main", "flags": ["--no-verify"]},
            {"remote": "origin", "branch": "main", "flags": ["--exec=/bin/sh"]},
            {"remote": "origin", "branch": "main", "flags": ["--receive-pack=/bin/sh"]},
            {"remote": "origin", "branch": "main", "flags": ["--push-option=x"]},
            {"remote": "origin", "branch": "main", "flags": ["--", "--force"]},
            {"remote": "origin", "branch": "+main"},
            {"remote": "origin", "branch": "main", "refspec": "+main"},
            {"remote": "origin", "branch": "main", "refspec": "+HEAD:refs/heads/main"},
            {"remote": "origin", "branch": "main", "refspec": ":main"},
            {"remote": "origin", "branch": "main", "refspec": ":refs/heads/main"},
            {"remote": "origin", "branch": "main", "refspec": "+:main"},
            {"remote": "origin", "branch": "main", "refspec": "main:"},
            {"remote": "origin", "branch": "main", "refspec": "main:other"},
            {"remote": "origin", "branch": "main", "refspecs": ["main", ":other"]},
            {"remote": "origin", "branch": "main", "args": ["--", ":main"]},
            {"remote": "origin", "branch": "main", "args": ["--", "+main"]},
            {"remote": "origin", "branch": "main", "args": ["origin", "other"]},
            {"remote": "-origin", "branch": "main"},
            {"remote": "ext::sh -c id", "branch": "main"},
            {"remote": "fd::3", "branch": "main"},
            {"remote": "origin;id", "branch": "main"},
            {"remote": "../escape.git", "branch": "main"},
            {"remote": "origin", "branch": "-main"},
            {"remote": "origin", "branch": "main..dev"},
            {"remote": "origin", "branch": "main@{0}"},
            {"remote": "origin", "branch": "main.lock"},
            {"remote": "origin", "branch": "main", "live": True},
            {"remote": "origin", "branch": "main", "env": {"X": "1"}},
        ]
        for req in bad_requests:
            with self.subTest(req=req):
                with self.assertRaises(OcapError) as ctx:
                    execute_git_push(req, forbid_force=True, live=False)
                self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

    def test_live_push_to_local_bare_repo(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_exec_git_") as tmp:
            base = Path(tmp)
            bare = base / "remote.git"
            work = base / "work"
            subprocess.run(["git", "init", "--bare", "-b", "main", str(bare)], check=True, capture_output=True)
            subprocess.run(["git", "init", "-b", "main", str(work)], check=True, capture_output=True)
            subprocess.run(["git", "-C", str(work), "config", "user.email", "t@example.com"], check=True)
            subprocess.run(["git", "-C", str(work), "config", "user.name", "Test"], check=True)
            subprocess.run(["git", "-C", str(work), "remote", "add", "origin", str(bare)], check=True)
            (work / "a.txt").write_text("one\n", encoding="utf-8")
            subprocess.run(["git", "-C", str(work), "add", "a.txt"], check=True)
            subprocess.run(["git", "-C", str(work), "commit", "-m", "c1"], check=True, capture_output=True)

            res = execute_git_push(
                {"remote": "origin", "branch": "main", "repo_dir": str(work)},
                forbid_force=True,
                live=True,
                allowed_remotes=("origin",),
                allowed_branches=("main",),
                allowed_repos=(str(work),),
            )
            self.assertTrue(res["ok"])
            self.assertFalse(res["dry_run"])
            self.assertTrue(res["executed"])

            # Even with forbid_force=False, ':' deletion refspecs remain forbidden.
            with self.assertRaises(OcapError):
                execute_git_push(
                    {"remote": "origin", "branch": "main", "refspec": ":main", "repo_dir": str(work)},
                    forbid_force=False,
                    live=True,
                )


class TestAuditLedger(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="ag_exec_audit_")
        self.base = Path(self._tmp.name)
        self.log_path = self.base / "audit.jsonl"

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_append_0600_hash_chain_and_redaction(self) -> None:
        fake_ocap_token = "eyJ2IjoxLCJ0b2tlbl9pZCI6ImFiYyJ9." + ("A" * 43)
        fake_jwt = "eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxMjMifQ.signaturepart1234"
        ledger = AuditLedger(self.log_path)
        e0 = ledger.append(
            {
                "event": "invoke",
                "token_id": "tok-123",
                "token": fake_ocap_token,
                "hmac_secret": "supersecretvalue",
                "authorization": "Bearer abcdefghijklmnop",
                "note": f"raw={fake_ocap_token} jwt={fake_jwt} key=sk-1234567890abcdefghij",
            },
            timestamp_ms=1_700_000_000_000,
        )
        self.assertEqual(e0["seq"], 0)
        self.assertEqual(e0["prev_hash"], GENESIS_HASH)
        self.assertEqual(stat.S_IMODE(os.lstat(self.log_path).st_mode), 0o600)

        # Second instance continues chain seamlessly.
        ledger2 = AuditLedger(self.log_path)
        e1 = ledger2.append({"event": "second", "token_id": "tok-456"}, timestamp_ms=1_700_000_000_001)
        self.assertEqual(e1["seq"], 1)
        self.assertEqual(e1["prev_hash"], e0["entry_hash"])

        raw_text = self.log_path.read_text(encoding="utf-8")
        self.assertNotIn(fake_ocap_token, raw_text)
        self.assertNotIn("supersecretvalue", raw_text)
        self.assertNotIn(fake_jwt, raw_text)
        self.assertNotIn("abcdefghijklmnop", raw_text)
        self.assertNotIn("sk-1234567890abcdefghij", raw_text)
        self.assertIn("tok-123", raw_text)
        self.assertIn("tok-456", raw_text)

        check = verify_audit_log(self.log_path)
        self.assertTrue(check["ok"])
        self.assertEqual(check["entries"], 2)
        self.assertEqual(check["head_hash"], e1["entry_hash"])
        self.assertTrue(check["mode_strict_0600"])

    def test_tamper_detection_modes(self) -> None:
        ledger = AuditLedger(self.log_path)
        ledger.append({"event": "e0", "n": 0}, timestamp_ms=100)
        ledger.append({"event": "e1", "n": 1}, timestamp_ms=200)
        ledger.append({"event": "e2", "n": 2}, timestamp_ms=300)
        orig_lines = self.log_path.read_bytes().splitlines(keepends=True)

        # 1. Modify record field.
        p1 = self.base / "t1.jsonl"
        e1 = json.loads(orig_lines[1])
        e1["record"]["n"] = 99
        bad1 = json.dumps(e1, sort_keys=True, separators=(",", ":")).encode() + b"\n"
        p1.write_bytes(orig_lines[0] + bad1 + orig_lines[2])
        self.assertFalse(verify_audit_log(p1)["ok"])

        # 2. Delete middle line.
        p2 = self.base / "t2.jsonl"
        p2.write_bytes(orig_lines[0] + orig_lines[2])
        self.assertFalse(verify_audit_log(p2)["ok"])

        # 3. Reorder lines.
        p3 = self.base / "t3.jsonl"
        p3.write_bytes(orig_lines[1] + orig_lines[0] + orig_lines[2])
        self.assertFalse(verify_audit_log(p3)["ok"])

        # 4. Truncate trailing newline.
        p4 = self.base / "t4.jsonl"
        p4.write_bytes(b"".join(orig_lines)[:-1])
        self.assertFalse(verify_audit_log(p4)["ok"])

        # 5. Non-canonical JSON spacing.
        p5 = self.base / "t5.jsonl"
        p5.write_bytes(orig_lines[0].replace(b":", b": ") + orig_lines[1] + orig_lines[2])
        self.assertFalse(verify_audit_log(p5)["ok"])

        # 6. Blank line inserted.
        p6 = self.base / "t6.jsonl"
        p6.write_bytes(orig_lines[0] + b"\n" + orig_lines[1] + orig_lines[2])
        self.assertFalse(verify_audit_log(p6)["ok"])

        # 7. Append fails closed on tampered log.
        with self.assertRaises(OcapError):
            AuditLedger(p1).append({"event": "after_tamper"})

        # 8. Symlink audit log refused.
        sym = self.base / "audit_sym.jsonl"
        os.symlink(self.log_path, sym)
        self.assertFalse(verify_audit_log(sym)["ok"])
        with self.assertRaises(OcapError):
            AuditLedger(sym).append({"event": "via_sym"})

        # 9. Missing file.
        self.assertFalse(verify_audit_log(self.base / "does_not_exist.jsonl")["ok"])

        # 10. Pre-placed FIFO rejected without hanging (O_NONBLOCK).
        fifo = self.base / "audit_fifo.jsonl"
        os.mkfifo(fifo)
        self.assertFalse(verify_audit_log(fifo)["ok"])
        with self.assertRaises(OcapError):
            AuditLedger(fifo).append({"event": "via_fifo"})


class TestBuildSafeExecutorAndCapServer(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="ag_exec_srv_")
        self.base = Path(self._tmp.name)
        self.root = self.base / "work"
        self.root.mkdir()
        self.audit = self.base / "audit.jsonl"
        # Keep Unix socket path short (< 104 bytes on macOS).
        self._sock_tmp = tempfile.TemporaryDirectory(prefix="agx_", dir="/tmp")
        self.sock_path = Path(self._sock_tmp.name) / "cap.sock"

    def tearDown(self) -> None:
        self._sock_tmp.cleanup()
        self._tmp.cleanup()

    def test_unsupported_mode_and_effects_fail_closed(self) -> None:
        with self.assertRaises(ValueError):
            build_safe_executor(mode="unsafe")
        ex = build_safe_executor(mode="safe-local", audit_log=self.audit)
        for bad_effect in ("http.request", "msg.send", "unknown.effect"):
            with self.subTest(effect=bad_effect):
                with self.assertRaises(OcapError) as ctx:
                    ex(bad_effect, {"url": "https://example.com/a"})
                self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")
        check = verify_audit_log(self.audit)
        self.assertTrue(check["ok"])
        self.assertEqual(check["entries"], 3)

    def test_mode_none_is_audit_only_dry_run(self) -> None:
        target = self.root / "never_written.txt"
        ex = build_safe_executor(mode="none", audit_log=self.audit)
        res = ex("fs.write", {"path": str(target), "content": "secret-body"})
        self.assertEqual(
            res,
            {
                "ok": True,
                "effect": "fs.write",
                "mode": "none",
                "dry_run": True,
                "executed": False,
            },
        )
        self.assertFalse(target.exists())
        raw = self.audit.read_text(encoding="utf-8")
        self.assertNotIn("secret-body", raw)
        self.assertTrue(verify_audit_log(self.audit)["ok"])

    def test_unscoped_fs_write_blocks_system_and_symlink_ancestors(self) -> None:
        ex = build_safe_executor(mode="safe-local", audit_log=self.audit)
        ok_target = self.root / "ok.txt"
        res = ex("fs.write", {"path": str(ok_target), "content": "fine"})
        self.assertTrue(res["ok"])
        self.assertEqual(ok_target.read_text(encoding="utf-8"), "fine")

        # Ancestor symlink with real subdir inside must be blocked.
        real_dir = self.base / "real_dir"
        (real_dir / "nested").mkdir(parents=True)
        sym_dir = self.base / "sym_dir"
        os.symlink(real_dir, sym_dir)
        with self.assertRaises(OcapError):
            ex("fs.write", {"path": str(sym_dir / "nested" / "out.txt"), "content": "bad"})

        # System path and sensitive path blocked.
        with self.assertRaises(OcapError):
            ex("fs.write", {"path": "/etc/agent_guard_should_not_exist", "content": "bad"})
        with self.assertRaises(OcapError):
            ex("fs.write", {"path": str(self.root / ".ENV"), "content": "bad"})

    def test_end_to_end_cap_server_with_safe_executor(self) -> None:
        broker = CapBroker()
        fs_tok = broker.mint(
            CapabilitySpec(effect="fs.write", allowed_roots=(str(self.root),), max_uses=2)
        )
        sh_tok = broker.mint(
            CapabilitySpec(effect="shell.exec", allowed_argv_prefixes=(("/bin/echo",),), max_uses=1)
        )
        git_tok = broker.mint(
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("main",),
                forbid_force=True,
                max_uses=2,
            )
        )
        http_tok = broker.mint(
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("example.com",),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/v1",),
                max_uses=1,
            )
        )

        executor = build_safe_executor(
            mode="safe-local",
            audit_log=self.audit,
            live_git_push=False,
            use_seatbelt=True,
            max_write_bytes=1024,
            allowed_roots=[str(self.root)],
            allowed_cwd_roots=[str(self.root)],
        )

        with CapServer(broker, self.sock_path, executor=executor):
            with CapClient(self.sock_path) as client:
                out_file = self.root / "written.txt"
                r_fs = client.invoke(
                    fs_tok,
                    {"path": str(out_file), "content": "top-secret-file-body"},
                )
                self.assertTrue(r_fs["result"]["ok"])
                self.assertEqual(out_file.read_text(encoding="utf-8"), "top-secret-file-body")

                r_sh = client.invoke(
                    sh_tok,
                    {"argv": ["/bin/echo", "sandbox-ok"], "cwd": str(self.root)},
                )
                self.assertEqual(r_sh["result"]["stdout"].strip(), "sandbox-ok")
                self.assertEqual(r_sh["result"]["isolation_level"], "seatbelt_direct")

                r_git = client.invoke(
                    git_tok,
                    {"remote": "origin", "branch": "main"},
                )
                self.assertTrue(r_git["result"]["dry_run"])
                self.assertFalse(r_git["result"]["executed"])

                with self.assertRaises(OcapError) as ctx_git:
                    client.invoke(
                        git_tok,
                        {"remote": "origin", "branch": "main", "refspec": ":main"},
                    )
                self.assertEqual(ctx_git.exception.code, "SCOPE_VIOLATION")

                with self.assertRaises(OcapError) as ctx_http:
                    client.invoke(
                        http_tok,
                        {"url": "https://example.com/v1/items", "method": "GET"},
                    )
                self.assertEqual(ctx_http.exception.code, "SCOPE_VIOLATION")

        raw_audit = self.audit.read_text(encoding="utf-8")
        self.assertNotIn(fs_tok.token, raw_audit)
        self.assertNotIn(sh_tok.token, raw_audit)
        self.assertNotIn("top-secret-file-body", raw_audit)
        check = verify_audit_log(self.audit)
        self.assertTrue(check["ok"])
        self.assertTrue(check["mode_strict_0600"])
        self.assertEqual(check["entries"], 4)

    def test_shell_exec_fails_closed_without_cwd_roots_and_blocks_sensitive(self) -> None:
        broker = CapBroker()
        unscoped_tok = broker.mint(
            CapabilitySpec(
                effect="shell.exec",
                allowed_argv_prefixes=(("/bin/echo",),),
                max_uses=4,
            )
        )
        ex_no_cwd = build_safe_executor(mode="safe-local", audit_log=self.audit, use_seatbelt=False)
        with self.assertRaises(OcapError) as ctx_unscoped:
            broker.invoke(
                unscoped_tok,
                {"argv": ["/bin/echo", "nope"], "cwd": str(self.root)},
                executor=ex_no_cwd,
            )
        self.assertEqual(ctx_unscoped.exception.code, "SCOPE_VIOLATION")

        ssh_dir = self.root / ".ssh"
        ssh_dir.mkdir()
        hooks_dir = self.root / ".git" / "hooks"
        hooks_dir.mkdir(parents=True)
        gnupg_dir = self.root / ".gnupg"
        gnupg_dir.mkdir()

        scoped_tok = broker.mint(
            CapabilitySpec(
                effect="shell.exec",
                allowed_argv_prefixes=(("/bin/echo",),),
                allowed_cwd_roots=(str(self.root),),
                max_uses=8,
            )
        )
        # Sensitive directories are blocked even inside allowed_cwd_roots.
        for bad_cwd in (
            str(ssh_dir),
            str(self.root / ".SSH"),
            str(hooks_dir),
            str(self.root / ".GIT" / "Hooks"),
            str(gnupg_dir),
            "~/.ssh",
        ):
            with self.subTest(bad_cwd=bad_cwd):
                with self.assertRaises(OcapError) as ctx_sens:
                    broker.invoke(
                        scoped_tok,
                        {"argv": ["/bin/echo", "bad"], "cwd": bad_cwd},
                        executor=ex_no_cwd,
                    )
                self.assertEqual(ctx_sens.exception.code, "SCOPE_VIOLATION")

        # Symlink inside allowed root pointing to sensitive directory is blocked.
        sym_ssh = self.root / "alias_to_ssh"
        os.symlink(ssh_dir, sym_ssh)
        with self.assertRaises(OcapError) as ctx_sym:
            broker.invoke(
                scoped_tok,
                {"argv": ["/bin/echo", "bad"], "cwd": str(sym_ssh)},
                executor=ex_no_cwd,
            )
        self.assertEqual(ctx_sym.exception.code, "SCOPE_VIOLATION")

        # Explicitly scoped non-sensitive cwd succeeds via token allowed_cwd_roots.
        ok_dir = self.root / "workdir"
        ok_dir.mkdir()
        res_ok = broker.invoke(
            scoped_tok,
            {"argv": ["/bin/echo", "scoped-ok"], "cwd": str(ok_dir)},
            executor=ex_no_cwd,
        )
        self.assertTrue(res_ok["result"]["ok"])
        self.assertEqual(res_ok["result"]["stdout"].strip(), "scoped-ok")

        # Server-side allowed_cwd_roots intersects with token allowed_cwd_roots.
        other_dir = self.base / "other_cwd"
        other_dir.mkdir()
        ex_other = build_safe_executor(
            mode="safe-local",
            use_seatbelt=False,
            allowed_cwd_roots=[str(other_dir)],
        )
        with self.assertRaises(OcapError) as ctx_disjoint:
            broker.invoke(
                scoped_tok,
                {"argv": ["/bin/echo", "bad"], "cwd": str(ok_dir)},
                executor=ex_other,
            )
        self.assertEqual(ctx_disjoint.exception.code, "SCOPE_VIOLATION")

    def test_fs_write_create_parents_uses_token_allowed_roots(self) -> None:
        broker = CapBroker()
        fs_tok = broker.mint(
            CapabilitySpec(
                effect="fs.write",
                allowed_roots=(str(self.root),),
                max_uses=3,
            )
        )
        # Server allowed_roots=None falls back to token spec.allowed_roots.
        ex_no_server_roots = build_safe_executor(
            mode="safe-local",
            audit_log=self.audit,
            use_seatbelt=False,
        )
        nested_target = self.root / "a" / "b" / "c.txt"
        res = broker.invoke(
            fs_tok,
            {"path": str(nested_target), "content": "nested-ok", "create_parents": True},
            executor=ex_no_server_roots,
        )
        self.assertTrue(res["result"]["ok"])
        self.assertEqual(nested_target.read_text(encoding="utf-8"), "nested-ok")

        # Writes outside token allowed_roots are rejected before burning a use.
        before = broker.remaining(fs_tok.token_id)
        outside_target = self.base / "outside" / "escape.txt"
        with self.assertRaises(OcapError) as ctx_out:
            broker.invoke(
                fs_tok,
                {"path": str(outside_target), "content": "nope", "create_parents": True},
                executor=ex_no_server_roots,
            )
        self.assertEqual(ctx_out.exception.code, "SCOPE_VIOLATION")
        self.assertEqual(broker.remaining(fs_tok.token_id)["own_remaining_uses"], before["own_remaining_uses"])
        self.assertFalse(outside_target.exists())

        # Intersection with disjoint server allowed_roots fails closed.
        other_root = self.base / "other_root"
        other_root.mkdir()
        ex_disjoint = build_safe_executor(
            mode="safe-local",
            allowed_roots=[str(other_root)],
            use_seatbelt=False,
        )
        with self.assertRaises(OcapError) as ctx_disjoint:
            broker.invoke(
                fs_tok,
                {"path": str(self.root / "x" / "y.txt"), "content": "nope", "create_parents": True},
                executor=ex_disjoint,
            )
        self.assertEqual(ctx_disjoint.exception.code, "SCOPE_VIOLATION")

    def test_cli_cap_serve_root_options_passed_to_builder(self) -> None:
        from unittest import mock
        from agent_guard.cli import main as cli_main

        captured: dict[str, Any] = {}

        def _fake_build(**kwargs: Any) -> Any:
            captured.update(kwargs)
            return lambda effect, req, *, spec=None: {"ok": True}

        fake_mod = type(sys)("agent_guard.executors")
        fake_mod.build_safe_executor = _fake_build  # type: ignore[attr-defined]
        extra_root = self.base / "extra_root"
        extra_root.mkdir()

        class _StopAfterStart(RuntimeError):
            pass

        with (
            mock.patch.dict(sys.modules, {"agent_guard.executors": fake_mod}),
            mock.patch("agent_guard.cli.CapServer.start", side_effect=_StopAfterStart()),
        ):
            with self.assertRaises(_StopAfterStart):
                cli_main([
                    "cap", "serve",
                    "--socket", str(self.sock_path),
                    "--executor", "safe-local",
                    "--allowed-roots", str(self.root),
                    "--allowed-roots", str(extra_root),
                    "--allowed-cwd-roots", str(self.root),
                    "--allowed-repos", str(extra_root),
                    "--json",
                ])

        self.assertEqual(captured["allowed_roots"], [str(self.root), str(extra_root)])
        self.assertEqual(captured["allowed_cwd_roots"], [str(self.root)])
        self.assertEqual(captured["allowed_repos"], [str(extra_root)])


if __name__ == "__main__":
    unittest.main()
