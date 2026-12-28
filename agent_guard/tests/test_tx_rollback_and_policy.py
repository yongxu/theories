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


if __name__ == "__main__":
    unittest.main()
