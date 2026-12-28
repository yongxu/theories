"""Focused unit and regression tests for tx_commit undo rollback, git PATH fast path, and commit policies."""

from __future__ import annotations

import errno
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from agent_guard import tx as ag_tx  # noqa: E402
from agent_guard.cli import main as cli_main  # noqa: E402
from agent_guard.tx import (  # noqa: E402
    BlastRadius,
    SandboxPolicy,
    TxError,
    tx_abort,
    tx_begin,
    tx_commit,
    tx_diff,
    tx_exec,
    tx_run,
)


def _read_audit_events(state_dir: Path) -> list[dict]:
    audit = state_dir / "audit.jsonl"
    if not audit.is_file():
        return []
    return [json.loads(line) for line in audit.read_text(encoding="utf-8").splitlines() if line.strip()]


class TestTxRollbackAndPolicy(unittest.TestCase):
    def test_mid_commit_fault_rolls_back_cleanly(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_rb_basic_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            (ws / "a_first.txt").write_text("ORIG_A\n", encoding="utf-8")
            os.chmod(ws / "a_first.txt", 0o640)
            (ws / "b_second.txt").write_text("ORIG_B\n", encoding="utf-8")
            os.chmod(ws / "b_second.txt", 0o600)

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            res = tx_exec(
                sess.session_id,
                [
                    sys.executable,
                    "-B",
                    "-c",
                    "open('a_first.txt','w').write('NEW_A\\n'); open('b_second.txt','w').write('NEW_B\\n')",
                ],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            self.assertEqual(res.returncode, 0)

            real_writer = ag_tx._write_file_atomic_from_sandbox
            calls = 0

            def _fault_on_second(src: str, dst: str, mode: int) -> None:
                nonlocal calls
                calls += 1
                if calls == 2:
                    raise OSError(errno.EIO, "injected mid-commit failure")
                real_writer(src, dst, mode)

            with patch.object(ag_tx, "_write_file_atomic_from_sandbox", side_effect=_fault_on_second):
                with self.assertRaises(TxError) as ctx:
                    tx_commit(sess.session_id, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "COMMIT_FAILED")
            self.assertEqual(calls, 2)
            self.assertEqual((ws / "a_first.txt").read_text(encoding="utf-8"), "ORIG_A\n")
            self.assertEqual(stat.S_IMODE(os.lstat(ws / "a_first.txt").st_mode), 0o640)
            self.assertEqual((ws / "b_second.txt").read_text(encoding="utf-8"), "ORIG_B\n")
            self.assertEqual(stat.S_IMODE(os.lstat(ws / "b_second.txt").st_mode), 0o600)

            # Session stays open and rollback dir was cleaned up, so tx_abort succeeds.
            self.assertFalse((Path(sess.session_dir) / "rollback").exists())
            abort_info = tx_abort(sess.session_id, state_dir=state_dir)
            self.assertEqual(abort_info["status"], "aborted")
            events = [ev["event"] for ev in _read_audit_events(state_dir)]
            self.assertIn("commit_rolled_back", events)
            self.assertIn("abort", events)

    def test_mid_commit_rollback_restores_deleted_added_symlink_and_readonly(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_rb_complex_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            (ws / "dead_dir").mkdir()
            (ws / "dead_dir" / "gone.txt").write_text("KEEP_GONE\n", encoding="utf-8")
            os.chmod(ws / "dead_dir" / "gone.txt", 0o640)
            (ws / "ro.txt").write_text("ORIG_RO\n", encoding="utf-8")
            os.chmod(ws / "ro.txt", 0o444)
            (ws / "target.txt").write_text("TARGET\n", encoding="utf-8")
            os.symlink("target.txt", ws / "lnk")
            (ws / "zzz_fail.txt").write_text("ORIG_Z\n", encoding="utf-8")

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            script = (
                "import os, shutil\n"
                "shutil.rmtree('dead_dir')\n"
                "os.makedirs('new_sub/inner', exist_ok=True)\n"
                "open('new_sub/inner/added.txt','w').write('TEMP\\n')\n"
                "os.chmod('ro.txt', 0o644)\n"
                "open('ro.txt','w').write('MOD_RO\\n')\n"
                "os.unlink('lnk')\n"
                "os.symlink('ro.txt', 'lnk')\n"
                "open('zzz_fail.txt','w').write('NEW_Z\\n')\n"
            )
            res = tx_exec(
                sess.session_id,
                [sys.executable, "-B", "-c", script],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            self.assertEqual(res.returncode, 0, res.stderr)

            real_writer = ag_tx._write_file_atomic_from_sandbox

            def _fault_on_z(src: str, dst: str, mode: int) -> None:
                if os.path.basename(dst) == "zzz_fail.txt":
                    raise OSError(errno.EIO, "injected failure on zzz_fail.txt")
                real_writer(src, dst, mode)

            with patch.object(ag_tx, "_write_file_atomic_from_sandbox", side_effect=_fault_on_z):
                with self.assertRaises(TxError) as ctx:
                    tx_commit(sess.session_id, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "COMMIT_FAILED")

            self.assertEqual((ws / "dead_dir" / "gone.txt").read_text(encoding="utf-8"), "KEEP_GONE\n")
            self.assertEqual(stat.S_IMODE(os.lstat(ws / "dead_dir" / "gone.txt").st_mode), 0o640)
            self.assertFalse((ws / "new_sub").exists())
            self.assertEqual((ws / "ro.txt").read_text(encoding="utf-8"), "ORIG_RO\n")
            self.assertEqual(stat.S_IMODE(os.lstat(ws / "ro.txt").st_mode), 0o444)
            self.assertTrue(os.path.islink(ws / "lnk"))
            self.assertEqual(os.readlink(ws / "lnk"), "target.txt")
            self.assertEqual((ws / "zzz_fail.txt").read_text(encoding="utf-8"), "ORIG_Z\n")

            tx_abort(sess.session_id, state_dir=state_dir)

    def test_mid_commit_rollback_on_chmod_only_fault(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_rb_chmod_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            (ws / "a.txt").write_text("ORIG_A\n", encoding="utf-8")
            (ws / "b.sh").write_text("#!/bin/sh\necho ok\n", encoding="utf-8")
            os.chmod(ws / "b.sh", 0o644)

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            res = tx_exec(
                sess.session_id,
                [
                    sys.executable,
                    "-B",
                    "-c",
                    "import os; open('a.txt','w').write('NEW_A\\n'); os.chmod('b.sh', 0o755)",
                ],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            self.assertEqual(res.returncode, 0)

            with patch.object(ag_tx, "_chmod_nofollow", side_effect=OSError(errno.EPERM, "injected chmod failure")):
                with self.assertRaises(TxError) as ctx:
                    tx_commit(sess.session_id, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "COMMIT_FAILED")
            self.assertEqual((ws / "a.txt").read_text(encoding="utf-8"), "ORIG_A\n")
            self.assertEqual(stat.S_IMODE(os.lstat(ws / "b.sh").st_mode), 0o644)
            tx_abort(sess.session_id, state_dir=state_dir)

    def test_unconditional_macos_real_git_path_fast_path_for_nested_subprocess(self) -> None:
        real_git_dir = ag_tx._resolve_real_git_bin_dir()
        if sys.platform != "darwin" or not real_git_dir:
            self.skipTest("macOS real git bin dir unavailable")

        with tempfile.TemporaryDirectory(prefix="ag_git_fast_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            subprocess.run(["git", "-C", os.fspath(ws), "init", "-q"], check=True)
            subprocess.run(["git", "-C", os.fspath(ws), "config", "user.email", "t@example.com"], check=True)
            subprocess.run(["git", "-C", os.fspath(ws), "config", "user.name", "t"], check=True)
            (ws / "README.md").write_text("# hi\n", encoding="utf-8")
            subprocess.run(["git", "-C", os.fspath(ws), "add", "."], check=True)
            subprocess.run(["git", "-C", os.fspath(ws), "commit", "-q", "-m", "init-msg"], check=True)

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            try:
                res = tx_exec(
                    sess.session_id,
                    [
                        sys.executable,
                        "-B",
                        "-c",
                        (
                            "import os, subprocess; "
                            "print(os.environ.get('PATH','').split(os.pathsep)[0]); "
                            "print(subprocess.check_output(['git','log','-n','1','--format=%s'], text=True).strip())"
                        ),
                    ],
                    SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                    state_dir=state_dir,
                )
                self.assertEqual(res.returncode, 0, res.stderr)
                lines = res.stdout.strip().splitlines()
                self.assertEqual(lines[0], real_git_dir)
                self.assertEqual(lines[1], "init-msg")
                self.assertLess(res.duration_ms, 1000)

                # Explicit env_extra PATH must still override the fast path.
                res_override = tx_exec(
                    sess.session_id,
                    [sys.executable, "-B", "-c", "import os; print(os.environ['PATH'])"],
                    SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                    env_extra={"PATH": "/usr/bin:/bin"},
                    state_dir=state_dir,
                )
                self.assertEqual(res_override.returncode, 0)
                self.assertEqual(res_override.stdout.strip(), "/usr/bin:/bin")
            finally:
                tx_abort(sess.session_id, state_dir=state_dir)

    def test_protected_paths_permission_changes_and_commit_gate(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_policy_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            (ws / "scripts").mkdir(parents=True)
            (ws / "cfg").mkdir(parents=True)
            (ws / "scripts" / "deploy.sh").write_text("#!/bin/sh\necho safe\n", encoding="utf-8")
            os.chmod(ws / "scripts" / "deploy.sh", 0o755)
            (ws / "cfg" / "prod.toml").write_text("k = 1\n", encoding="utf-8")
            (ws / "Cargo.toml").write_text("name = 'svc'\n", encoding="utf-8")

            # 1. Exact protected path (plus APFS case variant) & glob & directory prefix
            for pattern, cmd in (
                ("Cargo.toml", "open('Cargo.toml','w').write('bad')"),
                ("cargo.toml", "open('Cargo.toml','w').write('bad')"),
                ("scripts/*.sh", "open('scripts/deploy.sh','w').write('bad')"),
                ("cfg", "open('cfg/prod.toml','w').write('bad')"),
            ):
                with self.assertRaises(TxError) as ctx:
                    tx_run(
                        ws,
                        [sys.executable, "-B", "-c", cmd],
                        SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                        auto_commit=True,
                        protected_paths=[pattern],
                        state_dir=state_dir,
                    )
                self.assertEqual(ctx.exception.code, "PROTECTED_PATH_REJECTED", f"pattern={pattern}")

            self.assertEqual((ws / "Cargo.toml").read_text(encoding="utf-8"), "name = 'svc'\n")
            self.assertEqual((ws / "scripts" / "deploy.sh").read_text(encoding="utf-8"), "#!/bin/sh\necho safe\n")
            self.assertEqual((ws / "cfg" / "prod.toml").read_text(encoding="utf-8"), "k = 1\n")

            # 2. allow_permission_changes=False rejects chmod
            with self.assertRaises(TxError) as ctx2:
                tx_run(
                    ws,
                    [sys.executable, "-B", "-c", "import os; os.chmod('scripts/deploy.sh', 0o777)"],
                    SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                    auto_commit=True,
                    allow_permission_changes=False,
                    state_dir=state_dir,
                )
            self.assertEqual(ctx2.exception.code, "PERMISSION_CHANGE_REJECTED")
            self.assertEqual(stat.S_IMODE(os.lstat(ws / "scripts" / "deploy.sh").st_mode), 0o755)

            # 3. commit_gate rejects arbitrary policy violations before touching host
            def _deny_gate(blast: BlastRadius) -> None:
                if "Cargo.toml" in blast.modified:
                    raise RuntimeError("manual review required for Cargo.toml")

            with self.assertRaises(TxError) as ctx3:
                tx_run(
                    ws,
                    [sys.executable, "-B", "-c", "open('Cargo.toml','w').write('bad')"],
                    SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                    auto_commit=True,
                    commit_gate=_deny_gate,
                    state_dir=state_dir,
                )
            self.assertEqual(ctx3.exception.code, "COMMIT_GATE_REJECTED")
            self.assertEqual((ws / "Cargo.toml").read_text(encoding="utf-8"), "name = 'svc'\n")

    def test_cli_protected_path_and_deny_permission_changes_flags(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_cli_pol_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            (ws / "Cargo.toml").write_text("orig\n", encoding="utf-8")
            (ws / "run.sh").write_text("#!/bin/sh\n", encoding="utf-8")
            os.chmod(ws / "run.sh", 0o755)

            rc_run = cli_main(
                [
                    "tx",
                    "run",
                    "--workspace",
                    os.fspath(ws),
                    "--state-dir",
                    os.fspath(state_dir),
                    "--auto-commit=true",
                    "--protected-path",
                    "Cargo.toml",
                    "--json",
                    "--",
                    sys.executable,
                    "-B",
                    "-c",
                    "open('Cargo.toml','w').write('bad\\n')",
                ]
            )
            self.assertEqual(rc_run, 1)
            self.assertEqual((ws / "Cargo.toml").read_text(encoding="utf-8"), "orig\n")

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            tx_exec(
                sess.session_id,
                [sys.executable, "-B", "-c", "import os; os.chmod('run.sh', 0o777)"],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            rc_commit = cli_main(
                [
                    "tx",
                    "commit",
                    "--session",
                    sess.session_id,
                    "--state-dir",
                    os.fspath(state_dir),
                    "--deny-permission-changes",
                    "--json",
                ]
            )
            self.assertEqual(rc_commit, 1)
            self.assertEqual(stat.S_IMODE(os.lstat(ws / "run.sh").st_mode), 0o755)
            tx_abort(sess.session_id, state_dir=state_dir)

    def test_mid_commit_rollback_file_replaced_by_nested_dir(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_rb_f2d_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            (ws / "slot").write_text("ORIG_FILE\n", encoding="utf-8")
            os.chmod(ws / "slot", 0o640)
            (ws / "zzz_fail.txt").write_text("ORIG_Z\n", encoding="utf-8")

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            script = (
                "import os\n"
                "os.unlink('slot')\n"
                "os.makedirs('slot/sub', exist_ok=True)\n"
                "open('slot/sub/leaf.txt', 'w').write('NESTED\\n')\n"
                "open('zzz_fail.txt', 'w').write('NEW_Z\\n')\n"
            )
            res = tx_exec(
                sess.session_id,
                [sys.executable, "-B", "-c", script],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            self.assertEqual(res.returncode, 0, res.stderr)

            real_writer = ag_tx._write_file_atomic_from_sandbox

            def _fault_on_z(src: str, dst: str, mode: int) -> None:
                if os.path.basename(dst) == "zzz_fail.txt":
                    raise OSError(errno.EIO, "injected failure on zzz_fail.txt")
                real_writer(src, dst, mode)

            with patch.object(ag_tx, "_write_file_atomic_from_sandbox", side_effect=_fault_on_z):
                with self.assertRaises(TxError) as ctx:
                    tx_commit(sess.session_id, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "COMMIT_FAILED")

            slot_path = ws / "slot"
            self.assertTrue(slot_path.is_file() and not slot_path.is_symlink())
            self.assertEqual(slot_path.read_text(encoding="utf-8"), "ORIG_FILE\n")
            self.assertEqual(stat.S_IMODE(os.lstat(slot_path).st_mode), 0o640)
            self.assertEqual((ws / "zzz_fail.txt").read_text(encoding="utf-8"), "ORIG_Z\n")

            abort_info = tx_abort(sess.session_id, state_dir=state_dir)
            self.assertEqual(abort_info["status"], "aborted")

    def test_mid_commit_rollback_nested_dir_replaced_by_file(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_rb_d2f_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            (ws / "slot" / "sub").mkdir(parents=True)
            (ws / "slot" / "sub" / "leaf.txt").write_text("ORIG_LEAF\n", encoding="utf-8")
            os.chmod(ws / "slot" / "sub" / "leaf.txt", 0o640)
            (ws / "zzz_fail.txt").write_text("ORIG_Z\n", encoding="utf-8")

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=True)
            script = (
                "import shutil\n"
                "shutil.rmtree('slot')\n"
                "open('slot', 'w').write('FILE_REPLACEMENT\\n')\n"
                "open('zzz_fail.txt', 'w').write('NEW_Z\\n')\n"
            )
            res = tx_exec(
                sess.session_id,
                [sys.executable, "-B", "-c", script],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                state_dir=state_dir,
            )
            self.assertEqual(res.returncode, 0, res.stderr)

            real_writer = ag_tx._write_file_atomic_from_sandbox

            def _fault_on_z(src: str, dst: str, mode: int) -> None:
                if os.path.basename(dst) == "zzz_fail.txt":
                    raise OSError(errno.EIO, "injected failure on zzz_fail.txt")
                real_writer(src, dst, mode)

            with patch.object(ag_tx, "_write_file_atomic_from_sandbox", side_effect=_fault_on_z):
                with self.assertRaises(TxError) as ctx:
                    tx_commit(sess.session_id, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "COMMIT_FAILED")

            leaf_path = ws / "slot" / "sub" / "leaf.txt"
            self.assertTrue(leaf_path.is_file() and not leaf_path.is_symlink())
            self.assertEqual(leaf_path.read_text(encoding="utf-8"), "ORIG_LEAF\n")
            self.assertEqual(stat.S_IMODE(os.lstat(leaf_path).st_mode), 0o640)
            self.assertEqual((ws / "zzz_fail.txt").read_text(encoding="utf-8"), "ORIG_Z\n")

            abort_info = tx_abort(sess.session_id, state_dir=state_dir)
            self.assertEqual(abort_info["status"], "aborted")

    def test_env_template_filenames_exempt_from_sensitive_guard(self) -> None:
        from agent_guard.executors import _is_sensitive_path as exec_is_sensitive
        from agent_guard.tx import _is_sensitive_path as tx_is_sensitive

        for safe in (".env.example", "backend/.env.example", ".ENV.SAMPLE", "sub/.env.template"):
            self.assertFalse(tx_is_sensitive(safe), msg=f"tx should allow template: {safe!r}")
            self.assertFalse(exec_is_sensitive(safe), msg=f"exec should allow template: {safe!r}")

        for sensitive in (
            ".env",
            ".env.local",
            ".env.production",
            ".env.development",
            ".env.example.local",
            "sub/.env.secret",
        ):
            self.assertTrue(tx_is_sensitive(sensitive), msg=f"tx should block sensitive: {sensitive!r}")
            self.assertTrue(exec_is_sensitive(sensitive), msg=f"exec should block sensitive: {sensitive!r}")

        with tempfile.TemporaryDirectory(prefix="ag_env_tpl_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            (ws / "backend").mkdir(parents=True)

            out = tx_run(
                ws,
                [
                    sys.executable,
                    "-B",
                    "-c",
                    "open('backend/.env.example', 'w').write('API_KEY=your-key-here\\n')",
                ],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                auto_commit=True,
                state_dir=state_dir,
            )
            self.assertEqual(out["status"], "committed")
            self.assertEqual(
                (ws / "backend" / ".env.example").read_text(encoding="utf-8"),
                "API_KEY=your-key-here\n",
            )

            with self.assertRaises(TxError) as ctx:
                tx_run(
                    ws,
                    [
                        sys.executable,
                        "-B",
                        "-c",
                        "open('backend/.env.local', 'w').write('API_KEY=real-secret\\n')",
                    ],
                    SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                    auto_commit=True,
                    state_dir=state_dir,
                )
            self.assertEqual(ctx.exception.code, "SENSITIVE_PATH_REJECTED")
            self.assertFalse((ws / "backend" / ".env.local").exists())

    def test_snapshot_unreadable_chmod400_cleanup_and_nested_state_dir(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_unreadable_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = ws / ".ag_state"
            sub = ws / "locked" / "inner"
            sub.mkdir(parents=True)
            (sub / "data.txt").write_text("hi\n", encoding="utf-8")

            # (a1) chmod 400 dir with child dir cleans up cleanly via _rmtree_force
            locked_dir = ws / "locked"
            os.chmod(locked_dir, 0o400)
            try:
                with self.assertRaises(TxError) as ctx:
                    tx_begin(ws, state_dir=base / "ext_state", require_os_sandbox=False)
                self.assertEqual(ctx.exception.code, "SNAPSHOT_UNREADABLE")
            finally:
                ag_tx._rmtree_force(locked_dir)
            self.assertFalse(locked_dir.exists())

            # (a2) nested state_dir with an unreadable sibling session does not block new tx_begin
            (state_dir / "old_session" / "bad").mkdir(parents=True)
            bad_state = state_dir / "old_session" / "bad"
            os.chmod(bad_state, 0o000)
            try:
                sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
                tx_abort(sess.session_id, state_dir=state_dir)
            finally:
                os.chmod(bad_state, 0o700)

    def test_special_file_rejected_in_diff_and_commit(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_special_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            (ws / "a.txt").write_text("ok\n", encoding="utf-8")

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            os.mkfifo(Path(sess.sandbox_dir) / "pipe_in_sandbox")
            with self.assertRaises(TxError) as ctx_diff:
                tx_diff(sess.session_id, state_dir=state_dir)
            self.assertEqual(ctx_diff.exception.code, "SPECIAL_FILE_REJECTED")
            with self.assertRaises(TxError) as ctx_commit:
                tx_commit(sess.session_id, state_dir=state_dir)
            self.assertEqual(ctx_commit.exception.code, "SPECIAL_FILE_REJECTED")
            tx_abort(sess.session_id, state_dir=state_dir)

            sess2 = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            os.mkfifo(ws / "new_host_pipe")
            with self.assertRaises(TxError) as ctx_host:
                tx_commit(sess2.session_id, state_dir=state_dir)
            self.assertEqual(ctx_host.exception.code, "SPECIAL_FILE_REJECTED")
            tx_abort(sess2.session_id, state_dir=state_dir)

    def test_external_symlink_walk_preserves_safe_delete_and_blocks_sensitive(self) -> None:
        ext_ssh = "/" + "Users/" + "someone/.ssh/id_rsa"
        ext_home_env = "/" + "home/" + "member/.env"
        with tempfile.TemporaryDirectory(prefix="ag_ext_sym_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            (ws / ".venv" / "bin").mkdir(parents=True)
            (ws / ".env").write_text("K=V\n", encoding="utf-8")
            os.symlink("/opt/homebrew/bin/python3", ws / ".venv" / "bin" / "python3")

            self.assertFalse(
                ag_tx._symlink_resolves_to_sensitive(str(ws), ".venv/bin/python3", "/opt/homebrew/bin/python3")
            )
            self.assertTrue(ag_tx._symlink_resolves_to_sensitive(str(ws), "link_ws_env", str(ws / ".env")))
            self.assertTrue(ag_tx._symlink_resolves_to_sensitive(str(ws), "link_ssh", ext_ssh))
            self.assertTrue(ag_tx._symlink_resolves_to_sensitive(str(ws), "link_home_env", ext_home_env))

            # Deleting existing non-sensitive external symlink succeeds.
            sess_ok = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            os.unlink(Path(sess_ok.sandbox_dir) / ".venv" / "bin" / "python3")
            out = tx_commit(sess_ok.session_id, state_dir=state_dir)
            self.assertEqual(out["status"], "committed")
            self.assertFalse((ws / ".venv" / "bin" / "python3").exists())

            # Deleting existing external sensitive symlink stays blocked.
            os.symlink(ext_ssh, ws / "old_ssh_link")
            sess_blk = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            os.unlink(Path(sess_blk.sandbox_dir) / "old_ssh_link")
            with self.assertRaises(TxError) as ctx_blk:
                tx_commit(sess_blk.session_id, state_dir=state_dir)
            self.assertEqual(ctx_blk.exception.code, "SENSITIVE_PATH_REJECTED")
            tx_abort(sess_blk.session_id, state_dir=state_dir)

            # Deleting existing absolute symlink pointing back into workspace .env stays blocked.
            os.unlink(ws / "old_ssh_link")
            os.symlink(str(ws / ".env"), ws / "old_env_link")
            sess_env = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            os.unlink(Path(sess_env.sandbox_dir) / "old_env_link")
            with self.assertRaises(TxError) as ctx_env:
                tx_commit(sess_env.session_id, state_dir=state_dir)
            self.assertEqual(ctx_env.exception.code, "SENSITIVE_PATH_REJECTED")
            tx_abort(sess_env.session_id, state_dir=state_dir)

    def test_dirfd_atomic_write_verifies_sha256_single_link_and_closes_fd(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_dirfd_") as td:
            base = Path(os.path.realpath(td))
            root = base / "root"
            root.mkdir()
            src = base / "src.txt"
            src.write_bytes(b"hello dirfd\n")
            dst = root / "nested" / "out.txt"

            # SHA-256 mismatch aborts without creating destination file.
            with self.assertRaises(TxError) as ctx_sha:
                ag_tx._write_file_atomic_direct(
                    str(src),
                    str(dst),
                    0o644,
                    expected_sha256="0" * 64,
                    parent_root=str(root),
                )
            self.assertEqual(ctx_sha.exception.code, "COMMIT_FAILED")
            self.assertFalse(dst.exists())

            # Hardlinked template fails when require_single_link=True.
            hard = base / "src_hard.txt"
            os.link(src, hard)
            with self.assertRaises(TxError) as ctx_link:
                ag_tx._write_file_atomic_direct(
                    str(hard),
                    str(dst),
                    0o644,
                    parent_root=str(root),
                    require_single_link=True,
                )
            self.assertEqual(ctx_link.exception.code, "COMMIT_FAILED")
            self.assertFalse(dst.exists())

            # Valid single-link copy with matching SHA-256 succeeds.
            os.unlink(hard)
            import hashlib

            good_sha = hashlib.sha256(b"hello dirfd\n").hexdigest()
            ag_tx._write_file_atomic_direct(
                str(src),
                str(dst),
                0o644,
                expected_sha256=good_sha,
                parent_root=str(root),
                require_single_link=True,
            )
            self.assertEqual(dst.read_bytes(), b"hello dirfd\n")

            # os.mkdir failure in _open_parent_dir_fd_nofollow closes cur_fd.
            closed_fds: list[int] = []
            real_close = ag_tx._close_fd_quiet

            def _track_close(fd: int) -> None:
                closed_fds.append(fd)
                real_close(fd)

            with (
                patch.object(ag_tx.os, "mkdir", side_effect=OSError(errno.EACCES, "denied")),
                patch.object(ag_tx, "_close_fd_quiet", side_effect=_track_close),
            ):
                with self.assertRaises(OSError):
                    ag_tx._open_parent_dir_fd_nofollow(str(root / "no_perm" / "f.txt"), root_dir=str(root))
            self.assertTrue(closed_fds, "expected cur_fd to be closed on os.mkdir failure")

    def test_normalize_command_allows_empty_args_like_macos_sed(self) -> None:
        self.assertEqual(
            ag_tx._normalize_command(["sed", "-i", "", "s/old/new/", "note.txt"], shell=False),
            ["sed", "-i", "", "s/old/new/", "note.txt"],
        )
        for bad in ([], [""], ["", "arg"], ["echo", "a\x00b"]):
            with self.assertRaises(TxError) as ctx:
                ag_tx._normalize_command(bad, shell=False)
            self.assertEqual(ctx.exception.code, "INVALID_POLICY")
        for bad_shell in ("echo a\x00b", ["echo", "a\x00b"]):
            with self.assertRaises(TxError) as ctx:
                ag_tx._normalize_command(bad_shell, shell=True)
            self.assertEqual(ctx.exception.code, "INVALID_POLICY")

        if sys.platform != "darwin":
            return
        with tempfile.TemporaryDirectory(prefix="ag_sed_empty_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            (ws / "note.txt").write_text("status = old\n", encoding="utf-8")
            out = tx_run(
                ws,
                ["sed", "-i", "", "s/old/new/", "note.txt"],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                auto_commit=True,
                state_dir=state_dir,
            )
            self.assertEqual(out["status"], "committed")
            self.assertEqual((ws / "note.txt").read_text(encoding="utf-8"), "status = new\n")

    def test_git_nested_state_dir_with_unreadable_dir_skipped_safely(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_git_state_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            ws.mkdir()
            subprocess.run(["git", "-C", os.fspath(ws), "init", "-q"], check=True)
            state_dir = ws / ".git" / "ag_state"
            bad_dir = state_dir / "stale_session" / "locked"
            bad_dir.mkdir(parents=True)
            os.chmod(bad_dir, 0o000)
            try:
                sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
                tx_abort(sess.session_id, state_dir=state_dir)

                # Unrelated escaping symlink inside .git/hooks must still be rejected.
                outside = base / "outside_hook"
                outside.write_text("#!/bin/sh\n", encoding="utf-8")
                os.symlink(outside, ws / ".git" / "hooks" / "pre-commit")
                with self.assertRaises(TxError) as ctx:
                    tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
                self.assertEqual(ctx.exception.code, "LINKED_GIT_UNSAFE")
            finally:
                os.chmod(bad_dir, 0o700)

    def test_commit_gate_host_edit_race_rejected_and_preserved(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_gate_race_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            (ws / "target.txt").write_text("ORIG\n", encoding="utf-8")
            (ws / "other.txt").write_text("OTHER\n", encoding="utf-8")

            # 1. Target modified during commit_gate in touched mode -> rejected & edit preserved.
            sess1 = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            (Path(sess1.sandbox_dir) / "target.txt").write_text("SANDBOX\n", encoding="utf-8")

            def _edit_target_in_gate(_blast: BlastRadius) -> None:
                (ws / "target.txt").write_text("HOST_EDIT\n", encoding="utf-8")

            with self.assertRaises(TxError) as ctx1:
                tx_commit(sess1.session_id, drift_mode="touched", commit_gate=_edit_target_in_gate, state_dir=state_dir)
            self.assertEqual(ctx1.exception.code, "HOST_DRIFT_CONFLICT")
            self.assertEqual((ws / "target.txt").read_text(encoding="utf-8"), "HOST_EDIT\n")
            tx_abort(sess1.session_id, state_dir=state_dir)

            # 2. Non-target modified during commit_gate in whole mode -> rejected.
            (ws / "target.txt").write_text("ORIG\n", encoding="utf-8")
            sess2 = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            (Path(sess2.sandbox_dir) / "target.txt").write_text("SANDBOX2\n", encoding="utf-8")

            def _edit_other_in_gate(_blast: BlastRadius) -> None:
                (ws / "other.txt").write_text("OTHER_EDIT\n", encoding="utf-8")

            with self.assertRaises(TxError) as ctx2:
                tx_commit(sess2.session_id, drift_mode="whole", commit_gate=_edit_other_in_gate, state_dir=state_dir)
            self.assertEqual(ctx2.exception.code, "HOST_DRIFT_CONFLICT")
            self.assertEqual((ws / "target.txt").read_text(encoding="utf-8"), "ORIG\n")
            tx_abort(sess2.session_id, state_dir=state_dir)

            # 3. Host creates unexpected file at an added target path during commit_gate -> rejected.
            (ws / "other.txt").write_text("OTHER\n", encoding="utf-8")
            sess3 = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            (Path(sess3.sandbox_dir) / "new.txt").write_text("SANDBOX_NEW\n", encoding="utf-8")

            def _create_new_in_gate(_blast: BlastRadius) -> None:
                (ws / "new.txt").write_text("HOST_NEW\n", encoding="utf-8")

            with self.assertRaises(TxError) as ctx3:
                tx_commit(sess3.session_id, drift_mode="touched", commit_gate=_create_new_in_gate, state_dir=state_dir)
            self.assertEqual(ctx3.exception.code, "HOST_DRIFT_CONFLICT")
            self.assertEqual((ws / "new.txt").read_text(encoding="utf-8"), "HOST_NEW\n")
            tx_abort(sess3.session_id, state_dir=state_dir)

            # 4. Mid-apply race on second file rolls back first file without clobbering concurrent host edit.
            os.unlink(ws / "new.txt")
            (ws / "a.txt").write_text("ORIG_A\n", encoding="utf-8")
            (ws / "b.txt").write_text("ORIG_B\n", encoding="utf-8")
            sess4 = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            (Path(sess4.sandbox_dir) / "a.txt").write_text("SBX_A\n", encoding="utf-8")
            (Path(sess4.sandbox_dir) / "b.txt").write_text("SBX_B\n", encoding="utf-8")

            real_writer = ag_tx._write_file_atomic_from_sandbox

            def _race_after_a(src: str, dst: str, mode: int) -> None:
                real_writer(src, dst, mode)
                if os.path.basename(dst) == "a.txt":
                    (ws / "b.txt").write_text("CONCURRENT_B\n", encoding="utf-8")

            with patch.object(ag_tx, "_write_file_atomic_from_sandbox", side_effect=_race_after_a):
                with self.assertRaises(TxError) as ctx4:
                    tx_commit(sess4.session_id, drift_mode="whole", state_dir=state_dir)
            self.assertEqual(ctx4.exception.code, "HOST_DRIFT_CONFLICT")
            self.assertEqual((ws / "a.txt").read_text(encoding="utf-8"), "ORIG_A\n")
            self.assertEqual((ws / "b.txt").read_text(encoding="utf-8"), "CONCURRENT_B\n")
            tx_abort(sess4.session_id, state_dir=state_dir)

    def test_dirfd_helpers_reject_symlink_parent_for_delete_chmod_rmdir_and_symlink(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_dirfd_ops_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            outside = base / "outside"
            ws.mkdir()
            outside.mkdir()
            victim = outside / "victim.txt"
            victim.write_text("SAFE\n", encoding="utf-8")
            os.chmod(victim, 0o600)
            victim_dir = outside / "empty_dir"
            victim_dir.mkdir()
            os.symlink(outside, ws / "sym_parent")

            with self.assertRaises(OSError):
                ag_tx._unlink_nofollow(str(ws / "sym_parent" / "victim.txt"), root_dir=str(ws))
            self.assertEqual(victim.read_text(encoding="utf-8"), "SAFE\n")

            with self.assertRaises(OSError):
                ag_tx._chmod_nofollow(str(ws / "sym_parent" / "victim.txt"), 0o666, root_dir=str(ws))
            self.assertEqual(stat.S_IMODE(os.lstat(victim).st_mode), 0o600)

            with self.assertRaises(OSError):
                ag_tx._rmdir_nofollow(str(ws / "sym_parent" / "empty_dir"), root_dir=str(ws))
            self.assertTrue(victim_dir.exists())

            with self.assertRaises(OSError):
                ag_tx._replace_symlink_atomic(str(ws / "sym_parent" / "new_link"), "victim.txt", root_dir=str(ws))
            self.assertFalse((outside / "new_link").exists())

            # Real directory operations via dir_fd succeed and do not leak fds.
            real_sub = ws / "sub"
            ag_tx._mkdir_nofollow(str(real_sub), 0o750, root_dir=str(ws))
            self.assertTrue(real_sub.is_dir())
            f = real_sub / "item.txt"
            f.write_text("ok\n", encoding="utf-8")
            os.chmod(f, 0o644)
            ag_tx._chmod_nofollow(str(f), 0o600, root_dir=str(ws))
            self.assertEqual(stat.S_IMODE(os.lstat(f).st_mode), 0o600)
            self.assertTrue(ag_tx._unlink_nofollow(str(f), root_dir=str(ws)))
            self.assertFalse(f.exists())
            self.assertTrue(ag_tx._rmdir_nofollow(str(real_sub), root_dir=str(ws)))
            self.assertFalse(real_sub.exists())

    def test_case_only_rename_commits_cleanly_on_apfs(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_case_mv_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            (ws / "Dir").mkdir(parents=True)
            (ws / "Foo.txt").write_text("HELLO\n", encoding="utf-8")
            (ws / "Dir" / "Item.txt").write_text("WORLD\n", encoding="utf-8")

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            sbx = Path(sess.sandbox_dir)
            os.rename(sbx / "Foo.txt", sbx / "foo_tmp.txt")
            os.rename(sbx / "foo_tmp.txt", sbx / "foo.txt")
            os.rename(sbx / "Dir", sbx / "dir_tmp")
            os.rename(sbx / "dir_tmp", sbx / "dir")

            gate_called = False

            def _noop_gate(_blast: BlastRadius) -> None:
                nonlocal gate_called
                gate_called = True

            out = tx_commit(sess.session_id, commit_gate=_noop_gate, state_dir=state_dir)
            self.assertEqual(out["status"], "committed")
            self.assertTrue(gate_called)
            self.assertEqual((ws / "foo.txt").read_text(encoding="utf-8"), "HELLO\n")
            self.assertEqual((ws / "dir" / "Item.txt").read_text(encoding="utf-8"), "WORLD\n")
            self.assertIn("foo.txt", os.listdir(ws))
            self.assertIn("dir", os.listdir(ws))

    def test_rollback_preserves_concurrent_edit_and_dir_and_restores_others(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_rb_m2m3_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            ws.mkdir()
            (ws / "a_concurrent.txt").write_text("ORIG_A\n", encoding="utf-8")
            (ws / "b_restore.txt").write_text("ORIG_B\n", encoding="utf-8")
            (ws / "zzz_fail.txt").write_text("ORIG_Z\n", encoding="utf-8")

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            sbx = Path(sess.sandbox_dir)
            (sbx / "a_concurrent.txt").write_text("SBX_A\n", encoding="utf-8")
            (sbx / "b_restore.txt").write_text("SBX_B\n", encoding="utf-8")
            (sbx / "new_item").write_text("SBX_NEW\n", encoding="utf-8")
            (sbx / "zzz_fail.txt").write_text("SBX_Z\n", encoding="utf-8")

            real_writer = ag_tx._write_file_atomic_from_sandbox

            def _fault_with_concurrent_edits(src: str, dst: str, mode: int) -> None:
                if os.path.basename(dst) == "zzz_fail.txt":
                    # Concurrent edit on already-mutated file AND dir replacing added file.
                    (ws / "a_concurrent.txt").write_text("HOST_CONCURRENT_A\n", encoding="utf-8")
                    os.unlink(ws / "new_item")
                    (ws / "new_item").mkdir()
                    (ws / "new_item" / "keep.txt").write_text("HOST_DIR_KEEP\n", encoding="utf-8")
                    raise OSError(errno.EIO, "injected fault on zzz_fail.txt")
                real_writer(src, dst, mode)

            with patch.object(ag_tx, "_write_file_atomic_from_sandbox", side_effect=_fault_with_concurrent_edits):
                with self.assertRaises(TxError) as ctx:
                    tx_commit(sess.session_id, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "COMMIT_ROLLBACK_FAILED")

            # Concurrent edits and unexpected dir MUST be preserved intact.
            self.assertEqual((ws / "a_concurrent.txt").read_text(encoding="utf-8"), "HOST_CONCURRENT_A\n")
            self.assertEqual((ws / "new_item" / "keep.txt").read_text(encoding="utf-8"), "HOST_DIR_KEEP\n")
            # Unrelated mutated file MUST still be restored.
            self.assertEqual((ws / "b_restore.txt").read_text(encoding="utf-8"), "ORIG_B\n")
            self.assertEqual((ws / "zzz_fail.txt").read_text(encoding="utf-8"), "ORIG_Z\n")

            # Backup dir preserved and tx_abort refuses to delete it.
            rollback_dir = Path(sess.session_dir) / "rollback"
            self.assertTrue(rollback_dir.is_dir())
            with self.assertRaises(TxError) as abort_ctx:
                tx_abort(sess.session_id, state_dir=state_dir)
            self.assertEqual(abort_ctx.exception.code, "INVALID_POLICY")
            self.assertTrue(rollback_dir.is_dir())

    def test_is_rel_excluded_does_not_fold_backslash_and_backup_rejects_symlink_parent(self) -> None:
        self.assertTrue(ag_tx._is_rel_excluded(".git/ag_state/sub", ".git/ag_state"))
        self.assertFalse(ag_tx._is_rel_excluded(".git/ag_state\\evil", ".git/ag_state"))

        with tempfile.TemporaryDirectory(prefix="ag_bak_sym_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            outside = base / "outside"
            rb = base / "rb"
            ws.mkdir()
            outside.mkdir()
            os.symlink(outside, ws / "sym_parent")
            with self.assertRaises(TxError) as ctx:
                ag_tx._backup_host_for_rollback(str(ws), rb, ["sym_parent/file.txt"], expected_host={})
            self.assertEqual(ctx.exception.code, "SYMLINK_ESCAPE_REJECTED")

    def test_rollback_pruned_dir_preserves_concurrent_file_symlink_and_case_variant(self) -> None:
        # Trace A: concurrent host file or symlink created at pruned dir `d` after `d/a.txt` deletion.
        for label, use_symlink in (("file", False), ("symlink", True)):
            with self.subTest(blocker=label), tempfile.TemporaryDirectory(prefix="ag_pruned_a_") as td:
                base = Path(os.path.realpath(td))
                ws = base / "ws"
                state_dir = base / "state"
                (ws / "d").mkdir(parents=True)
                (ws / "d" / "a.txt").write_text("ORIG_DA\n", encoding="utf-8")
                (ws / "zzz_fail.txt").write_text("ORIG_Z\n", encoding="utf-8")
                ext = base / "ext.txt"
                ext.write_text("EXT\n", encoding="utf-8")

                sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
                sbx = Path(sess.sandbox_dir)
                os.unlink(sbx / "d" / "a.txt")
                (sbx / "zzz_fail.txt").write_text("SBX_Z\n", encoding="utf-8")

                def _inject_blocker(_src: str, dst: str, _mode: int) -> None:
                    if os.path.basename(dst) == "zzz_fail.txt":
                        if use_symlink:
                            os.symlink(ext, ws / "d")
                        else:
                            (ws / "d").write_text("HOST_BLOCKER\n", encoding="utf-8")
                        raise OSError(errno.EIO, "injected fault on zzz_fail.txt")

                with patch.object(ag_tx, "_write_file_atomic_from_sandbox", side_effect=_inject_blocker):
                    with self.assertRaises(TxError) as ctx:
                        tx_commit(sess.session_id, state_dir=state_dir)
                self.assertEqual(ctx.exception.code, "COMMIT_ROLLBACK_FAILED")
                if use_symlink:
                    self.assertTrue(os.path.islink(ws / "d"))
                    self.assertEqual(os.readlink(ws / "d"), str(ext))
                else:
                    self.assertEqual((ws / "d").read_text(encoding="utf-8"), "HOST_BLOCKER\n")
                self.assertTrue((Path(sess.session_dir) / "rollback" / "journal.json").is_file())

        # Trace B (APFS): concurrent host-edited file `Foo` replacing pruned host dir `foo/`.
        with tempfile.TemporaryDirectory(prefix="ag_pruned_b_") as td:
            base = Path(os.path.realpath(td))
            ws = base / "ws"
            state_dir = base / "state"
            (ws / "foo").mkdir(parents=True)
            (ws / "foo" / "sub.txt").write_text("ORIG_SUB\n", encoding="utf-8")
            (ws / "zzz_fail.txt").write_text("ORIG_Z\n", encoding="utf-8")

            sess = tx_begin(ws, state_dir=state_dir, require_os_sandbox=False)
            sbx = Path(sess.sandbox_dir)
            os.unlink(sbx / "foo" / "sub.txt")
            os.rmdir(sbx / "foo")
            (sbx / "Foo").write_text("SBX_FOO\n", encoding="utf-8")
            (sbx / "zzz_fail.txt").write_text("SBX_Z\n", encoding="utf-8")

            real_writer = ag_tx._write_file_atomic_from_sandbox

            def _concurrent_edit_case_variant(src: str, dst: str, mode: int) -> None:
                if os.path.basename(dst) == "zzz_fail.txt":
                    (ws / "Foo").write_text("HOST_EDITED_FOO\n", encoding="utf-8")
                    raise OSError(errno.EIO, "injected fault on zzz_fail.txt")
                real_writer(src, dst, mode)

            with patch.object(ag_tx, "_write_file_atomic_from_sandbox", side_effect=_concurrent_edit_case_variant):
                with self.assertRaises(TxError) as ctx:
                    tx_commit(sess.session_id, state_dir=state_dir)
            self.assertEqual(ctx.exception.code, "COMMIT_ROLLBACK_FAILED")
            self.assertEqual((ws / "Foo").read_text(encoding="utf-8"), "HOST_EDITED_FOO\n")

            # m1: existing rollback/journal.json prevents overwrite in _backup_host_for_rollback
            # and prevents deletion in tx_abort even if session state were still "open".
            rb_dir = Path(sess.session_dir) / "rollback"
            self.assertTrue((rb_dir / "journal.json").is_file())
            with self.assertRaises(TxError) as bak_ctx:
                ag_tx._backup_host_for_rollback(str(ws), rb_dir, [], expected_host={})
            self.assertEqual(bak_ctx.exception.code, "COMMIT_ROLLBACK_FAILED")
            meta_path = Path(sess.session_dir) / "session.json"
            meta = json.loads(meta_path.read_text(encoding="utf-8"))
            meta["state"] = "open"
            meta_path.write_text(json.dumps(meta), encoding="utf-8")
            with self.assertRaises(TxError) as abort_ctx:
                tx_abort(sess.session_id, state_dir=state_dir)
            self.assertEqual(abort_ctx.exception.code, "INVALID_POLICY")
            self.assertTrue((rb_dir / "journal.json").is_file())


if __name__ == "__main__":
    unittest.main()
