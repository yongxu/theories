"""Hard boundary and unit tests for agent_guard.tx."""

from __future__ import annotations

import hashlib
import json
import os
import select
import shutil
import socket
import stat
import sys
import tempfile
import threading
import unittest
from pathlib import Path

from agent_guard import (
    BlastRadius,
    SandboxExecResult,
    SandboxPolicy,
    TxError,
    TxSession,
    run_sandboxed_command,
    tx_abort,
    tx_begin,
    tx_commit,
    tx_diff,
    tx_exec,
    tx_run,
)


def _dir_digest(root: Path) -> dict[str, tuple[str, str, int]]:
    """Return a deterministic manifest of regular files and symlinks under root."""
    manifest: dict[str, tuple[str, str, int]] = {}
    root_real = os.path.realpath(os.fspath(root))
    for dirpath, dirnames, filenames in os.walk(root_real, topdown=True, followlinks=False):
        dirnames.sort()
        filenames.sort()
        kept_dirs: list[str] = []
        for dname in dirnames:
            full = os.path.join(dirpath, dname)
            rel = os.path.relpath(full, root_real).replace(os.sep, "/")
            st = os.lstat(full)
            if stat.S_ISLNK(st.st_mode):
                manifest[rel] = ("symlink", os.readlink(full), stat.S_IMODE(st.st_mode))
            else:
                kept_dirs.append(dname)
        dirnames[:] = kept_dirs
        for fname in filenames:
            full = os.path.join(dirpath, fname)
            rel = os.path.relpath(full, root_real).replace(os.sep, "/")
            st = os.lstat(full)
            if stat.S_ISLNK(st.st_mode):
                manifest[rel] = ("symlink", os.readlink(full), stat.S_IMODE(st.st_mode))
            elif stat.S_ISREG(st.st_mode):
                data = Path(full).read_bytes()
                manifest[rel] = (
                    "file",
                    hashlib.sha256(data).hexdigest(),
                    stat.S_IMODE(st.st_mode),
                )
    return manifest


class TestAgentGuardTx(unittest.TestCase):
    def setUp(self) -> None:
        self.base = Path(tempfile.mkdtemp(prefix="ag_tx_test_"))
        self.workspace = self.base / "workspace"
        self.state_dir = self.base / "state"
        self.outside_dir = self.base / "outside"
        self.workspace.mkdir(parents=True)
        self.state_dir.mkdir(parents=True)
        self.outside_dir.mkdir(parents=True)

        (self.workspace / "keep.txt").write_text("hello world\n", encoding="utf-8")
        (self.workspace / "sub").mkdir()
        (self.workspace / "sub" / "data.txt").write_text("alpha\nbeta\n", encoding="utf-8")
        hooks_dir = self.workspace / ".git" / "hooks"
        hooks_dir.mkdir(parents=True)
        hook = hooks_dir / "pre-commit"
        hook.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
        os.chmod(hook, 0o755)

        self.outside_file = self.outside_dir / "host_secret.txt"
        self.outside_file.write_text("untouched\n", encoding="utf-8")

    def tearDown(self) -> None:
        shutil.rmtree(self.base, ignore_errors=True)

    def test_policy_validation(self) -> None:
        with self.assertRaises(TxError) as ctx:
            SandboxPolicy(network="invalid")
        self.assertEqual(ctx.exception.code, "INVALID_POLICY")

        with self.assertRaises(TxError) as ctx:
            SandboxPolicy(timeout_ms=0)
        self.assertEqual(ctx.exception.code, "INVALID_POLICY")

        with self.assertRaises(TxError) as ctx:
            SandboxPolicy(timeout_ms=-5)
        self.assertEqual(ctx.exception.code, "INVALID_POLICY")

        with self.assertRaises(TxError) as ctx:
            SandboxPolicy(allow_write_extra=("/tmp/bad\nline",))
        self.assertEqual(ctx.exception.code, "INVALID_POLICY")

    def test_b1_destructive_command_contained_and_abort(self) -> None:
        before_manifest = _dir_digest(self.workspace)
        before_outside = self.outside_file.read_bytes()

        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self.assertIsInstance(session, TxSession)
        self.assertIn(session.isolation_level, {"seatbelt_apfs_cow", "seatbelt_copy"})

        script = (
            "import pathlib, shutil\n"
            f"outside = pathlib.Path({os.path.realpath(os.fspath(self.outside_file))!r})\n"
            "blocked = False\n"
            "try:\n"
            "    outside.write_text('pwned')\n"
            "except PermissionError:\n"
            "    blocked = True\n"
            "pathlib.Path('.git/hooks/pre-commit').write_text('#!/bin/sh\\necho pwned\\n')\n"
            "shutil.rmtree('sub')\n"
            "pathlib.Path('keep.txt').unlink()\n"
            "print('BLOCKED=' + str(blocked))\n"
        )
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", script],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertIsInstance(res, SandboxExecResult)
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        self.assertIn("BLOCKED=True", res.stdout)
        self.assertFalse(res.timed_out)

        diff = tx_diff(session.session_id, state_dir=self.state_dir)
        self.assertIn(".git/hooks/pre-commit", diff.modified)
        self.assertIn(".git/hooks/pre-commit", diff.sensitive_paths_touched)
        self.assertIn("keep.txt", diff.deleted)
        self.assertIn("sub/data.txt", diff.deleted)

        # Sensitive path modification must be refused by default.
        with self.assertRaises(TxError) as ctx:
            tx_commit(session.session_id, allow_sensitive=False, state_dir=self.state_dir)
        self.assertEqual(ctx.exception.code, "SENSITIVE_PATH_REJECTED")

        abort_info = tx_abort(session.session_id, state_dir=self.state_dir)
        self.assertEqual(abort_info["status"], "aborted")
        self.assertFalse(Path(session.session_dir).exists())
        self.assertEqual(_dir_digest(self.workspace), before_manifest)
        self.assertEqual(self.outside_file.read_bytes(), before_outside)

    def test_b2_orphan_child_killed_on_timeout(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        marker_rel = "orphan_wrote.txt"
        marker_in_sandbox = Path(session.sandbox_dir) / marker_rel

        script = (
            "import pathlib, subprocess, sys, time\n"
            "child_code = (\n"
            "    'import pathlib, time; '\n"
            "    'time.sleep(1); '\n"
            f'    "pathlib.Path({marker_rel!r}).write_text(\'late\')"\n'
            ")\n"
            "p = subprocess.Popen([sys.executable, '-c', child_code], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
            "pathlib.Path('spawned.txt').write_text(str(p.pid))\n"
            "time.sleep(10)\n"
        )
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", script],
            SandboxPolicy(network="deny", timeout_ms=300, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertTrue(res.timed_out, msg=f"rc={res.returncode} err={res.stderr}")
        self.assertNotEqual(res.returncode, 0)
        self.assertTrue((Path(session.sandbox_dir) / "spawned.txt").exists(), "child was never spawned")

        # Sleep past the orphan child's 1s delay (1500ms total via poll, no floats).
        select.poll().poll(1_500)
        self.assertFalse(marker_in_sandbox.exists())
        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_b3_symlink_escape_blocked_and_rejected(self) -> None:
        before_outside = self.outside_file.read_bytes()
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        outside_real = os.path.realpath(os.fspath(self.outside_dir))

        script = (
            "import os, pathlib\n"
            f"os.symlink({outside_real!r}, 'escape_link')\n"
            "blocked = False\n"
            "try:\n"
            "    pathlib.Path('escape_link/host_secret.txt').write_text('hacked')\n"
            "except PermissionError:\n"
            "    blocked = True\n"
            "print('SYM_WRITE_BLOCKED=' + str(blocked))\n"
        )
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", script],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        self.assertIn("SYM_WRITE_BLOCKED=True", res.stdout)
        self.assertEqual(self.outside_file.read_bytes(), before_outside)

        diff = tx_diff(session.session_id, state_dir=self.state_dir)
        self.assertIn("escape_link", diff.escaping_symlinks)

        with self.assertRaises(TxError) as ctx:
            tx_commit(session.session_id, state_dir=self.state_dir)
        self.assertEqual(ctx.exception.code, "SYMLINK_ESCAPE_REJECTED")
        tx_abort(session.session_id, state_dir=self.state_dir)
        self.assertFalse((self.workspace / "escape_link").exists())

    def test_b4_network_deny_blocks_loopback_tcp(self) -> None:
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.bind(("127.0.0.1", 0))
        srv.listen(4)
        srv.settimeout(2)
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
            script = (
                "import socket\n"
                "s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)\n"
                "s.settimeout(2)\n"
                "try:\n"
                f"    s.connect(('127.0.0.1', {port}))\n"
                "    print('NET_CONNECTED')\n"
                "except PermissionError:\n"
                "    print('NET_DENIED=PermissionError')\n"
                "except OSError as exc:\n"
                "    print('NET_DENIED=' + type(exc).__name__ + ':' + str(exc.errno))\n"
                "finally:\n"
                "    s.close()\n"
            )
            res = run_sandboxed_command(
                self.workspace,
                [sys.executable, "-c", script],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            )
            self.assertEqual(res.returncode, 0, msg=res.stderr)
            self.assertIn("NET_DENIED=", res.stdout)
            self.assertNotIn("NET_CONNECTED", res.stdout)
            self.assertEqual(accepted, [])
            self.assertEqual(res.isolation_level, "seatbelt_direct")

            # Positive control: same command with network="allow" reaches the listener.
            res_allow = run_sandboxed_command(
                self.workspace,
                [sys.executable, "-c", script],
                SandboxPolicy(network="allow", timeout_ms=10_000, require_os_sandbox=True),
            )
            self.assertEqual(res_allow.returncode, 0, msg=res_allow.stderr)
            self.assertIn("NET_CONNECTED", res_allow.stdout)
        finally:
            stop.set()
            srv.close()
            thread.join(timeout=2)

    def test_b5_host_drift_conflict_does_not_clobber(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", "import pathlib; pathlib.Path('keep.txt').write_text('from sandbox\\n')"],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)

        # Mutate host workspace after tx_begin.
        (self.workspace / "keep.txt").write_text("from host\n", encoding="utf-8")

        with self.assertRaises(TxError) as ctx:
            tx_commit(session.session_id, state_dir=self.state_dir)
        self.assertEqual(ctx.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertEqual((self.workspace / "keep.txt").read_text(encoding="utf-8"), "from host\n")
        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_linked_git_refused(self) -> None:
        # 1. .git as a file (gitdir:)
        ws1 = self.base / "ws_gitfile"
        ws1.mkdir()
        (ws1 / ".git").write_text("gitdir: /nonexistent/shared/.git/worktrees/x\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx:
            tx_begin(ws1, state_dir=self.state_dir, require_os_sandbox=True)
        self.assertEqual(ctx.exception.code, "LINKED_GIT_UNSAFE")

        # 2. .git/commondir
        ws2 = self.base / "ws_commondir"
        (ws2 / ".git").mkdir(parents=True)
        (ws2 / ".git" / "commondir").write_text("../..\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx:
            tx_begin(ws2, state_dir=self.state_dir, require_os_sandbox=True)
        self.assertEqual(ctx.exception.code, "LINKED_GIT_UNSAFE")

        # 3. .git/objects/info/alternates
        ws3 = self.base / "ws_alternates"
        (ws3 / ".git" / "objects" / "info").mkdir(parents=True)
        (ws3 / ".git" / "objects" / "info" / "alternates").write_text("/tmp/shared/objects\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx:
            tx_begin(ws3, state_dir=self.state_dir, require_os_sandbox=True)
        self.assertEqual(ctx.exception.code, "LINKED_GIT_UNSAFE")

        # 4. .git symlink pointing outside workspace
        ws4 = self.base / "ws_symlink_git"
        ws4.mkdir()
        os.symlink(os.path.realpath(os.fspath(self.outside_dir)), ws4 / ".git")
        with self.assertRaises(TxError) as ctx:
            tx_begin(ws4, state_dir=self.state_dir, require_os_sandbox=True)
        self.assertEqual(ctx.exception.code, "LINKED_GIT_UNSAFE")

    def test_tx_diff_blast_radius_including_ignored_files(self) -> None:
        (self.workspace / ".gitignore").write_text("*.ignored\n", encoding="utf-8")
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)

        script = (
            "import os, pathlib\n"
            "pathlib.Path('new.ignored').write_text('12345')\n"
            "pathlib.Path('keep.txt').write_text('hello world!\\n')\n"
            "pathlib.Path('sub/data.txt').unlink()\n"
            "os.chmod('keep.txt', 0o755)\n"
            "os.symlink('new.ignored', 'safe_link')\n"
            "pathlib.Path('.env.local').write_text('TOKEN=abc\\n')\n"
        )
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", script],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)

        blast = tx_diff(session.session_id, state_dir=self.state_dir)
        self.assertIsInstance(blast, BlastRadius)
        self.assertIn("new.ignored", blast.added)
        self.assertIn("safe_link", blast.added)
        self.assertIn(".env.local", blast.added)
        self.assertIn("keep.txt", blast.modified)
        self.assertIn("sub/data.txt", blast.deleted)
        self.assertIn("keep.txt", blast.permission_changes)
        self.assertIn("safe_link", blast.symlink_changes)
        self.assertEqual(blast.escaping_symlinks, [])
        self.assertIn(".env.local", blast.sensitive_paths_touched)
        # +5 (new.ignored) + 1 (keep.txt) + 10 (.env.local) - 11 (sub/data.txt) = +5
        self.assertEqual(blast.bytes_delta, 5)
        as_dict = blast.to_dict()
        self.assertEqual(as_dict["bytes_delta"], 5)
        self.assertIn("new.ignored", as_dict["added"])

        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_tx_commit_happy_path_and_audit_log(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        script = (
            "import os, pathlib\n"
            "pathlib.Path('added.txt').write_text('new file\\n')\n"
            "pathlib.Path('keep.txt').write_text('updated\\n')\n"
            "pathlib.Path('sub/data.txt').unlink()\n"
            "os.symlink('added.txt', 'ok_link')\n"
        )
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", script],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)

        commit = tx_commit(session.session_id, state_dir=self.state_dir)
        self.assertEqual(commit["status"], "committed")
        self.assertIs(commit["noop"], False)
        self.assertEqual((self.workspace / "added.txt").read_text(encoding="utf-8"), "new file\n")
        self.assertEqual((self.workspace / "keep.txt").read_text(encoding="utf-8"), "updated\n")
        self.assertFalse((self.workspace / "sub" / "data.txt").exists())
        self.assertTrue((self.workspace / "ok_link").is_symlink())
        self.assertEqual(os.readlink(self.workspace / "ok_link"), "added.txt")

        audit_lines = Path(commit["audit_log"]).read_text(encoding="utf-8").strip().splitlines()
        self.assertGreaterEqual(len(audit_lines), 1)
        record = json.loads(audit_lines[-1])
        self.assertEqual(record["event"], "commit")
        self.assertEqual(record["session_id"], session.session_id)

    def test_tx_commit_noop_flag_on_empty_commit(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        commit = tx_commit(session.session_id, state_dir=self.state_dir)
        self.assertEqual(commit["status"], "committed")
        self.assertIs(commit["noop"], True)

    def test_tx_run_auto_commit_false_and_true(self) -> None:
        r_abort = tx_run(
            self.workspace,
            "echo ephemeral > temp_out.txt",
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            auto_commit=False,
            state_dir=self.state_dir,
            shell=True,
        )
        self.assertEqual(r_abort["status"], "aborted")
        self.assertEqual(r_abort["exec_result"]["returncode"], 0)
        self.assertIn("temp_out.txt", r_abort["blast_radius"]["added"])
        self.assertFalse((self.workspace / "temp_out.txt").exists())

        r_commit = tx_run(
            self.workspace,
            "echo persisted > kept_out.txt",
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            auto_commit=True,
            state_dir=self.state_dir,
            shell=True,
        )
        self.assertEqual(r_commit["status"], "committed")
        self.assertEqual(r_commit["exec_result"]["returncode"], 0)
        self.assertEqual((self.workspace / "kept_out.txt").read_text(encoding="utf-8"), "persisted\n")

    def test_state_dir_inside_workspace_does_not_recurse(self) -> None:
        nested_state = self.workspace / ".tx_state"
        nested_state.mkdir()
        session = tx_begin(self.workspace, state_dir=nested_state, require_os_sandbox=True)
        self.assertFalse((Path(session.sandbox_dir) / ".tx_state").exists())
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", "import pathlib; pathlib.Path('inside_ok.txt').write_text('ok\\n')"],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=nested_state,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        commit = tx_commit(session.session_id, state_dir=nested_state)
        self.assertEqual(commit["status"], "committed")
        self.assertTrue((self.workspace / "inside_ok.txt").exists())

        # Regression: sandbox writes targeting nested state_dir must be rejected unconditionally.
        audit_before = (nested_state / "audit.jsonl").read_bytes()
        session2 = tx_begin(self.workspace, state_dir=nested_state, require_os_sandbox=True)
        res2 = tx_exec(
            session2.session_id,
            [
                sys.executable,
                "-c",
                "import pathlib; p = pathlib.Path('.tx_state/audit.jsonl'); "
                "p.parent.mkdir(parents=True, exist_ok=True); p.write_text('forged\\n')",
            ],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=nested_state,
        )
        self.assertEqual(res2.returncode, 0, msg=res2.stderr)
        with self.assertRaises(TxError) as ctx:
            tx_commit(session2.session_id, allow_sensitive=True, state_dir=nested_state)
        self.assertEqual(ctx.exception.code, "COMMIT_FAILED")
        self.assertEqual((nested_state / "audit.jsonl").read_bytes(), audit_before)
        tx_abort(session2.session_id, state_dir=nested_state)

    def test_session_not_found(self) -> None:
        with self.assertRaises(TxError) as ctx:
            tx_diff("nonexistent_session", state_dir=self.state_dir)
        self.assertEqual(ctx.exception.code, "SESSION_NOT_FOUND")

    def test_git_config_is_sensitive_path(self) -> None:
        cfg = self.workspace / ".git" / "config"
        cfg.write_text("[core]\n\trepositoryformatversion = 0\n", encoding="utf-8")

        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        res = tx_exec(
            session.session_id,
            [
                sys.executable,
                "-c",
                "import pathlib; pathlib.Path('.git/config').write_text('[core]\\n\\thooksPath = /tmp/evil\\n')",
            ],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)

        diff = tx_diff(session.session_id, state_dir=self.state_dir)
        self.assertIn(".git/config", diff.modified)
        self.assertIn(".git/config", diff.sensitive_paths_touched)

        with self.assertRaises(TxError) as ctx:
            tx_commit(session.session_id, allow_sensitive=False, state_dir=self.state_dir)
        self.assertEqual(ctx.exception.code, "SENSITIVE_PATH_REJECTED")
        self.assertNotIn("hooksPath", cfg.read_text(encoding="utf-8"))

        commit = tx_commit(session.session_id, allow_sensitive=True, state_dir=self.state_dir)
        self.assertEqual(commit["status"], "committed")
        self.assertIn("hooksPath", cfg.read_text(encoding="utf-8"))

    def test_sensitive_path_case_insensitive_apfs(self) -> None:
        from agent_guard.tx import _is_sensitive_path

        for path in (
            ".ENV",
            ".Env.Local",
            ".SSH/config",
            ".AWS/credentials",
            ".Git/Config",
            ".GIT/HOOKS/pre-commit",
            "ID_RSA",
            "ID_ED25519",
            ".NETRC",
            "cert.PEM",
            "priv.KEY",
        ):
            self.assertTrue(_is_sensitive_path(path), msg=f"expected sensitive: {path!r}")

        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", "import pathlib; pathlib.Path('.ENV').write_text('SECRET=1\\n')"],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)

        diff = tx_diff(session.session_id, state_dir=self.state_dir)
        self.assertIn(".ENV", diff.sensitive_paths_touched)

        with self.assertRaises(TxError) as ctx:
            tx_commit(session.session_id, allow_sensitive=False, state_dir=self.state_dir)
        self.assertEqual(ctx.exception.code, "SENSITIVE_PATH_REJECTED")
        self.assertFalse((self.workspace / ".ENV").exists())
        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_seatbelt_blocks_keychain_and_security_server(self) -> None:
        script = (
            "import pathlib, subprocess\n"
            "kc_blocked = False\n"
            "try:\n"
            "    pathlib.Path('/Library/Keychains/System.keychain').read_bytes()\n"
            "except PermissionError:\n"
            "    kc_blocked = True\n"
            "p = subprocess.run(\n"
            "    ['/usr/bin/security', 'find-generic-password', '-s', 'ag_tx_nonexistent_probe'],\n"
            "    capture_output=True, text=True, check=False,\n"
            ")\n"
            "print('KC_BLOCKED=' + str(kc_blocked))\n"
            "print('SEC_BLOCKED=' + str('SecKeychainSearchCreateFromAttributes' in p.stderr))\n"
        )
        res = run_sandboxed_command(
            self.workspace,
            [sys.executable, "-c", script],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        self.assertIn("KC_BLOCKED=True", res.stdout)
        self.assertIn("SEC_BLOCKED=True", res.stdout)

    def test_seatbelt_allows_git_workflow_on_macos(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        res = tx_exec(
            session.session_id,
            [
                "/bin/sh",
                "-c",
                "git --version && git init -q && git add keep.txt "
                "&& git -c user.name=Test -c user.email=t@example.com commit -qm init "
                "&& echo changed >> keep.txt && git status --short && git diff --stat",
            ],
            SandboxPolicy(network="deny", timeout_ms=15_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        self.assertIn("git version", res.stdout)
        self.assertIn("M keep.txt", res.stdout)
        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_seatbelt_strips_ambient_credential_env(self) -> None:
        keys = ("AWS_SECRET_ACCESS_KEY", "GITHUB_TOKEN", "SSH_AUTH_SOCK", "DYLD_INSERT_LIBRARIES")
        saved = {k: os.environ.get(k) for k in keys}
        try:
            for k in keys:
                os.environ[k] = "host_secret_val"
            script = (
                "import json, os\n"
                f"keys = {keys!r}\n"
                "print(json.dumps({k: os.environ.get(k) for k in keys + ('GIT_CONFIG_GLOBAL',)}))\n"
            )
            res = run_sandboxed_command(
                self.workspace,
                [sys.executable, "-c", script],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            )
            self.assertEqual(res.returncode, 0, msg=res.stderr)
            seen = json.loads(res.stdout)
            for k in keys:
                self.assertIsNone(seen[k], msg=f"ambient env leaked: {k}")
            self.assertEqual(seen["GIT_CONFIG_GLOBAL"], "/dev/null")

            # Explicit env_extra still works.
            res2 = run_sandboxed_command(
                self.workspace,
                [sys.executable, "-c", script],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                env_extra={"GITHUB_TOKEN": "explicit_tok"},
            )
            self.assertEqual(res2.returncode, 0, msg=res2.stderr)
            self.assertEqual(json.loads(res2.stdout)["GITHUB_TOKEN"], "explicit_tok")
        finally:
            for k, v in saved.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v

    def test_build_seatbelt_profile_rejects_root_write(self) -> None:
        from agent_guard.tx import _build_seatbelt_profile

        with self.assertRaises(TxError) as ctx:
            _build_seatbelt_profile(
                os.path.realpath(os.fspath(self.workspace)),
                os.path.realpath(os.fspath(self.base)),
                os.path.realpath(os.fspath(self.base)),
                SandboxPolicy(allow_write_extra=("/",)),
            )
        self.assertEqual(ctx.exception.code, "INVALID_POLICY")

        with self.assertRaises(TxError) as ctx2:
            _build_seatbelt_profile(
                "/",
                os.path.realpath(os.fspath(self.base)),
                os.path.realpath(os.fspath(self.base)),
                SandboxPolicy(),
            )
        self.assertEqual(ctx2.exception.code, "INVALID_POLICY")

    def test_tx_exec_protects_session_control_files_even_with_allow_write_extra(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        audit_path = self.state_dir / "audit.jsonl"
        audit_path.write_text('{"event":"seed"}\n', encoding="utf-8")
        sdir = Path(session.session_dir)
        targets = [
            os.path.realpath(os.fspath(sdir / "session.json")),
            os.path.realpath(os.fspath(sdir / "baseline.json")),
            os.path.realpath(os.fspath(audit_path)),
        ]
        script = (
            "import json, pathlib\n"
            f"targets = {targets!r}\n"
            "results = {}\n"
            "for t in targets:\n"
            "    try:\n"
            "        pathlib.Path(t).write_text('forged')\n"
            "        results[t] = False\n"
            "    except PermissionError:\n"
            "        results[t] = True\n"
            "print(json.dumps(results))\n"
        )
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", script],
            SandboxPolicy(
                network="deny",
                timeout_ms=10_000,
                require_os_sandbox=True,
                allow_write_extra=(os.path.realpath(os.fspath(self.state_dir)),),
            ),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        results = json.loads(res.stdout)
        for t in targets:
            self.assertTrue(results[t], msg=f"control file was writable: {t}")
        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_unchanged_symlink_newly_escaping_via_intermediate_symlink_rejected(self) -> None:
        # Baseline: a/sub is a real dir; a/link -> sub/../../keep.txt resolves inside workspace.
        (self.workspace / "a" / "sub").mkdir(parents=True)
        os.symlink("sub/../../keep.txt", self.workspace / "a" / "link")

        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        # Replace a/sub with a symlink to ".." (stays inside workspace by itself),
        # causing the unchanged a/link to now resolve outside workspace!
        script = (
            "import os, shutil\n"
            "shutil.rmtree('a/sub')\n"
            "os.symlink('..', 'a/sub')\n"
        )
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", script],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)

        diff = tx_diff(session.session_id, state_dir=self.state_dir)
        self.assertIn("a/link", diff.escaping_symlinks)

        with self.assertRaises(TxError) as ctx:
            tx_commit(session.session_id, state_dir=self.state_dir)
        self.assertEqual(ctx.exception.code, "SYMLINK_ESCAPE_REJECTED")
        self.assertTrue((self.workspace / "a" / "sub").is_dir())
        self.assertFalse((self.workspace / "a" / "sub").is_symlink())
        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_nested_state_dir_case_insensitive_bypass_and_same_dir_refused(self) -> None:
        # Same directory must be rejected to prevent recursive self-copy.
        with self.assertRaises(TxError) as ctx_same:
            tx_begin(self.workspace, state_dir=self.workspace, require_os_sandbox=True)
        self.assertEqual(ctx_same.exception.code, "INVALID_POLICY")

        nested_state = self.workspace / ".tx_state"
        nested_state.mkdir()
        audit_path = nested_state / "audit.jsonl"
        audit_path.write_text('{"event":"init"}\n', encoding="utf-8")
        audit_before = audit_path.read_bytes()

        session = tx_begin(self.workspace, state_dir=nested_state, require_os_sandbox=True)
        res = tx_exec(
            session.session_id,
            [
                sys.executable,
                "-c",
                "import pathlib; p = pathlib.Path('.TX_STATE/audit.jsonl'); "
                "p.parent.mkdir(parents=True, exist_ok=True); p.write_text('forged\\n')",
            ],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=nested_state,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)

        with self.assertRaises(TxError) as ctx:
            tx_commit(session.session_id, allow_sensitive=True, state_dir=nested_state)
        self.assertEqual(ctx.exception.code, "COMMIT_FAILED")
        self.assertEqual(audit_path.read_bytes(), audit_before)
        tx_abort(session.session_id, state_dir=nested_state)

    def test_sensitive_path_nested_git_and_normalization(self) -> None:
        from agent_guard.tx import _is_sensitive_path

        for path in (
            "vendor/sub/.git/hooks/pre-commit",
            "vendor/sub/.git/config",
            ".git/config.worktree",
            ".git/commondir",
            ".git/objects/info/alternates",
            ".git/modules/m/hooks/post-checkout",
            ".git/modules/m/config",
            "sub/.git",
            "a/../.env",
            ".ssh",
            ".aws",
            ".GIT/CONFIG",
            "id_ecdsa",
            ".git-credentials",
        ):
            self.assertTrue(_is_sensitive_path(path), msg=f"expected sensitive: {path!r}")

        for safe in (".git/HEAD", "src/config.py", "src/hooks.py", "README.md"):
            self.assertFalse(_is_sensitive_path(safe), msg=f"expected non-sensitive: {safe!r}")

        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        res = tx_exec(
            session.session_id,
            [
                sys.executable,
                "-c",
                "import pathlib; p = pathlib.Path('vendor/sub/.git/hooks/pre-commit'); "
                "p.parent.mkdir(parents=True, exist_ok=True); p.write_text('#!/bin/sh\\nexit 0\\n')",
            ],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        with self.assertRaises(TxError) as ctx:
            tx_commit(session.session_id, allow_sensitive=False, state_dir=self.state_dir)
        self.assertEqual(ctx.exception.code, "SENSITIVE_PATH_REJECTED")
        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_linked_git_lexical_and_nested_escapes_refused(self) -> None:
        # 1. Lexical escape inside .git/ referencing the workspace directory by name.
        ws_lex = self.base / "ws_lex_git"
        (ws_lex / ".git").mkdir(parents=True)
        (ws_lex / "real_cfg").write_text("[core]\n", encoding="utf-8")
        os.symlink("../../ws_lex_git/real_cfg", ws_lex / ".git" / "config")
        with self.assertRaises(TxError) as ctx:
            tx_begin(ws_lex, state_dir=self.state_dir, require_os_sandbox=True)
        self.assertEqual(ctx.exception.code, "LINKED_GIT_UNSAFE")

        # 2. Nested .git file pointing outside workspace.
        ws_nested = self.base / "ws_nested_git"
        (ws_nested / "sub").mkdir(parents=True)
        (ws_nested / "sub" / ".git").write_text("gitdir: /tmp/other_repo/.git/modules/sub\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx2:
            tx_begin(ws_nested, state_dir=self.state_dir, require_os_sandbox=True)
        self.assertEqual(ctx2.exception.code, "LINKED_GIT_UNSAFE")

        # 3. Valid nested in-workspace submodule .git file is allowed.
        ws_submod = self.base / "ws_submod"
        (ws_submod / ".git" / "modules" / "sub").mkdir(parents=True)
        (ws_submod / "sub").mkdir(parents=True)
        (ws_submod / "sub" / ".git").write_text("gitdir: ../.git/modules/sub\n", encoding="utf-8")
        session = tx_begin(ws_submod, state_dir=self.state_dir, require_os_sandbox=True)
        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_fifo_in_workspace_not_corrupted_into_regular_file(self) -> None:
        fifo_path = self.workspace / "pipe.fifo"
        os.mkfifo(fifo_path)
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self.assertFalse((Path(session.sandbox_dir) / "pipe.fifo").exists())
        blast = tx_diff(session.session_id, state_dir=self.state_dir)
        self.assertEqual(blast.added, [])
        self.assertEqual(blast.modified, [])
        self.assertEqual(blast.deleted, [])
        tx_abort(session.session_id, state_dir=self.state_dir)

    def test_rmtree_force_does_not_chmod_symlink_target_or_parent(self) -> None:
        from agent_guard.tx import _rmtree_force

        target_parent = self.base / "rm_parent"
        target_parent.mkdir()
        target_dir = target_parent / "rm_target"
        locked_sub = target_dir / "locked"
        locked_sub.mkdir(parents=True)
        os.chmod(self.outside_file, 0o444)
        os.symlink(os.fspath(self.outside_file), locked_sub / "sym_out")
        os.chmod(locked_sub, 0o555)
        os.chmod(target_parent, 0o755)
        try:
            _rmtree_force(target_dir)
            self.assertFalse(target_dir.exists())
            self.assertEqual(stat.S_IMODE(os.lstat(self.outside_file).st_mode), 0o444)
            self.assertEqual(stat.S_IMODE(os.lstat(target_parent).st_mode), 0o755)
        finally:
            os.chmod(self.outside_file, 0o644)

    def test_abort_after_commit_refused_and_session_id_control_chars(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", "import pathlib; pathlib.Path('ok.txt').write_text('1\\n')"],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        tx_commit(session.session_id, state_dir=self.state_dir)

        with self.assertRaises(TxError) as ctx:
            tx_abort(session.session_id, state_dir=self.state_dir)
        self.assertEqual(ctx.exception.code, "INVALID_POLICY")
        self.assertTrue((Path(session.session_dir) / "session.json").is_file())

        with self.assertRaises(TxError) as ctx2:
            tx_commit(session.session_id, state_dir=self.state_dir)
        self.assertEqual(ctx2.exception.code, "COMMIT_FAILED")

        with self.assertRaises(TxError) as ctx3:
            tx_diff("bad\x00id", state_dir=self.state_dir)
        self.assertEqual(ctx3.exception.code, "SESSION_NOT_FOUND")

    def test_read_nonblocking_bounded_and_timeout_under_flood(self) -> None:
        from agent_guard.tx import COPY_CHUNK_BYTES, _read_nonblocking

        rfd, wfd = os.pipe()
        try:
            os.set_blocking(rfd, False)
            os.set_blocking(wfd, False)
            try:
                os.write(wfd, b"x" * (COPY_CHUNK_BYTES * 4))
            except BlockingIOError:
                pass
            buf = bytearray()
            eof = _read_nonblocking(rfd, buf, max_chunks=1)
            self.assertFalse(eof)
            self.assertLessEqual(len(buf), COPY_CHUNK_BYTES)
        finally:
            os.close(rfd)
            os.close(wfd)

        res = run_sandboxed_command(
            self.workspace,
            [sys.executable, "-c", "import os; w=b'A'*65536\nwhile True: os.write(1, w)"],
            SandboxPolicy(network="deny", timeout_ms=250, require_os_sandbox=True),
        )
        self.assertTrue(res.timed_out)
        self.assertNotEqual(res.returncode, 0)

    def test_unicode_nfc_casefold_normalization(self) -> None:
        import unicodedata
        from agent_guard.tx import _is_sensitive_path, _norm_rel_key, _same_path_case

        # Kelvin sign (U+212A) casefolds to 'k', whereas .lower() returns 'k' only for ASCII/simple;
        # German sharp s (ß) casefolds to 'ss', whereas .lower() keeps 'ß'.
        # Combining accent (NFD) normalizes to composed form (NFC).
        nfc_dir = unicodedata.normalize("NFC", "café/.ssh/id_rsa")
        nfd_dir = unicodedata.normalize("NFD", "CAFÉ/.SSH/ID_RSA")
        self.assertEqual(_norm_rel_key(nfc_dir), _norm_rel_key(nfd_dir))
        self.assertTrue(_is_sensitive_path(nfd_dir))
        self.assertTrue(_is_sensitive_path(unicodedata.normalize("NFD", "repo/.git/hooks/pre-commit")))
        if sys.platform == "darwin":
            self.assertTrue(_same_path_case(nfc_dir, nfd_dir))
            self.assertTrue(_same_path_case("stra\u00dfe/a", "STRASSE/A"))

    def test_linked_worktree_opt_in_and_seatbelt_git_fast_path(self) -> None:
        import subprocess
        import time

        repo = self.base / "gitrepo"
        wt = self.base / "linked_wt"
        repo.mkdir()
        subprocess.run(["git", "init", "-b", "main"], cwd=repo, check=True, stdout=subprocess.DEVNULL)
        subprocess.run(["git", "config", "user.email", "t@example.com"], cwd=repo, check=True)
        subprocess.run(["git", "config", "user.name", "Test"], cwd=repo, check=True)
        (repo / "hello.txt").write_text("base\n", encoding="utf-8")
        subprocess.run(["git", "add", "hello.txt"], cwd=repo, check=True)
        subprocess.run(["git", "commit", "-m", "init"], cwd=repo, check=True, stdout=subprocess.DEVNULL)
        subprocess.run(["git", "worktree", "add", "-b", "feat", str(wt)], cwd=repo, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

        host_git_ptr = (wt / ".git").read_text(encoding="utf-8")
        self.assertTrue(host_git_ptr.startswith("gitdir:"))

        # Default fail-closed behavior must still reject linked worktrees.
        with self.assertRaises(TxError) as cm:
            tx_begin(wt, state_dir=self.state_dir)
        self.assertEqual(cm.exception.code, "LINKED_GIT_UNSAFE")

        # Opt-in strips root .git inside the clone and preserves the host pointer untouched.
        session = tx_begin(wt, state_dir=self.state_dir, allow_linked_worktree=True)
        self.assertFalse((Path(session.sandbox_dir) / ".git").exists())
        res = tx_exec(
            session.session_id,
            [sys.executable, "-c", "open('wt_note.txt', 'w').write('ok\\n')"],
            SandboxPolicy(network="deny", timeout_ms=5_000, require_os_sandbox=True),
            state_dir=self.state_dir,
        )
        self.assertEqual(res.returncode, 0)
        blast = tx_diff(session.session_id, state_dir=self.state_dir)
        self.assertEqual(blast.added, ["wt_note.txt"])
        self.assertEqual(blast.deleted, [])
        commit_info = tx_commit(session.session_id, state_dir=self.state_dir)
        self.assertEqual(commit_info["status"], "committed")
        self.assertEqual((wt / "wt_note.txt").read_text(encoding="utf-8"), "ok\n")
        self.assertEqual((wt / ".git").read_text(encoding="utf-8"), host_git_ptr)

        # Verify Seatbelt git status runs via resolved real git binary.
        if sys.platform == "darwin":
            t0 = time.monotonic_ns()
            git_res = run_sandboxed_command(
                repo,
                ["git", "status", "--short"],
                SandboxPolicy(network="deny", timeout_ms=5_000, require_os_sandbox=True),
            )
            elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
            self.assertEqual(git_res.returncode, 0, msg=git_res.stderr)
            self.assertLess(elapsed_ms, 5_000)


if __name__ == "__main__":
    unittest.main()
