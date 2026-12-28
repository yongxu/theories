"""Focused tests for scoped drift mode (whole vs touched), CLI flags, and tx+cap E2E."""

from __future__ import annotations

import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

from agent_guard import SandboxPolicy, TxError, tx_abort, tx_begin, tx_commit, tx_exec, tx_run
from agent_guard.cli import EXIT_USAGE, main as cli_main
from agent_guard.ocap import CapBroker, CapServer, CapabilitySpec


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


class TestTxScopedDrift(unittest.TestCase):
    def setUp(self) -> None:
        self.base = Path(tempfile.mkdtemp(prefix="ag_tx_scoped_"))
        self.workspace = self.base / "workspace"
        self.state_dir = self.base / "state"
        self.outside_dir = self.base / "outside"
        self.workspace.mkdir(parents=True)
        self.state_dir.mkdir(parents=True)
        self.outside_dir.mkdir(parents=True)

        (self.workspace / "app.py").write_text("VALUE = 1\n", encoding="utf-8")
        (self.workspace / "other.py").write_text("OTHER = 1\n", encoding="utf-8")
        (self.workspace / "sub").mkdir()
        (self.workspace / "sub" / "a.txt").write_text("alpha\n", encoding="utf-8")
        (self.workspace / "sub" / "b.txt").write_text("beta\n", encoding="utf-8")
        (self.workspace / "target_dir").mkdir()
        (self.workspace / "target_dir" / "target.txt").write_text("orig\n", encoding="utf-8")
        (self.outside_dir / "secret.txt").write_text("host-secret\n", encoding="utf-8")

    def tearDown(self) -> None:
        shutil.rmtree(self.base, ignore_errors=True)

    def _exec_py(self, session_id: str, code: str, *, state_dir: Path | None = None) -> None:
        res = tx_exec(
            session_id,
            [sys.executable, "-c", code],
            SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
            state_dir=self.state_dir if state_dir is None else state_dir,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)

    def test_invalid_drift_mode_rejected(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        try:
            for bad in ("TOUCHED", "partial", "", None, True):
                with self.assertRaises(TxError) as ctx:
                    tx_commit(session.session_id, drift_mode=bad, state_dir=self.state_dir)  # type: ignore[arg-type]
                self.assertEqual(ctx.exception.code, "INVALID_POLICY")
        finally:
            tx_abort(session.session_id, state_dir=self.state_dir)

        with self.assertRaises(TxError) as ctx2:
            tx_run(
                self.workspace,
                [sys.executable, "-c", "pass"],
                SandboxPolicy(network="deny", timeout_ms=10_000, require_os_sandbox=True),
                auto_commit=False,
                drift_mode="invalid",
                state_dir=self.state_dir,
            )
        self.assertEqual(ctx2.exception.code, "INVALID_POLICY")
        # Must fail before creating a session directory.
        sessions_dir = self.state_dir / "sessions"
        self.assertTrue(not sessions_dir.exists() or list(sessions_dir.iterdir()) == [])

    def test_unrelated_host_edit_rejected_in_whole_allowed_in_touched(self) -> None:
        session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(
            session.session_id,
            "import pathlib; pathlib.Path('app.py').write_text('VALUE = 2\\n'); "
            "pathlib.Path('sub/a.txt').write_text('alpha-sandbox\\n')",
        )

        # Host edits completely disjoint files (including sibling in same dir & prefix-similar name).
        (self.workspace / "other.py").write_text("OTHER = 999\n", encoding="utf-8")
        (self.workspace / "app_extra.py").write_text("EXTRA = True\n", encoding="utf-8")
        (self.workspace / "sub" / "b.txt").write_text("beta-host\n", encoding="utf-8")
        (self.workspace / "host_new.txt").write_text("keep-me\n", encoding="utf-8")

        # Default (whole) mode MUST reject.
        with self.assertRaises(TxError) as ctx_default:
            tx_commit(session.session_id, state_dir=self.state_dir)
        self.assertEqual(ctx_default.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertIn("Host workspace changed since tx_begin", ctx_default.exception.message)
        self.assertIn(
            "; re-base from updated host or retry with drift_mode='touched' for unrelated drift",
            ctx_default.exception.message,
        )
        self.assertEqual((self.workspace / "app.py").read_text(encoding="utf-8"), "VALUE = 1\n")

        # Explicit whole mode MUST reject.
        with self.assertRaises(TxError) as ctx_whole:
            tx_commit(session.session_id, drift_mode="whole", state_dir=self.state_dir)
        self.assertEqual(ctx_whole.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertIn("Host workspace changed since tx_begin", ctx_whole.exception.message)
        self.assertIn(
            "; re-base from updated host or retry with drift_mode='touched' for unrelated drift",
            ctx_whole.exception.message,
        )

        # Touched mode allows strictly disjoint commit and preserves every host edit.
        info = tx_commit(session.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(info["status"], "committed")
        self.assertIs(info["noop"], False)
        self.assertEqual(info["drift_mode"], "touched")
        self.assertEqual(
            info["ignored_unrelated_drift"],
            ["app_extra.py", "host_new.txt", "other.py", "sub/b.txt"],
        )
        self.assertEqual((self.workspace / "app.py").read_text(encoding="utf-8"), "VALUE = 2\n")
        self.assertEqual((self.workspace / "sub" / "a.txt").read_text(encoding="utf-8"), "alpha-sandbox\n")
        self.assertEqual((self.workspace / "other.py").read_text(encoding="utf-8"), "OTHER = 999\n")
        self.assertEqual((self.workspace / "app_extra.py").read_text(encoding="utf-8"), "EXTRA = True\n")
        self.assertEqual((self.workspace / "sub" / "b.txt").read_text(encoding="utf-8"), "beta-host\n")
        self.assertEqual((self.workspace / "host_new.txt").read_text(encoding="utf-8"), "keep-me\n")

        audit_rec = json.loads(Path(info["audit_log"]).read_text(encoding="utf-8").strip().splitlines()[-1])
        self.assertEqual(audit_rec["drift_mode"], "touched")
        self.assertEqual(
            audit_rec["ignored_unrelated_drift"],
            ["app_extra.py", "host_new.txt", "other.py", "sub/b.txt"],
        )

    def test_same_file_and_apfs_case_variant_collision_rejected(self) -> None:
        # 1. Direct same-file edit.
        s1 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s1.session_id, "import pathlib; pathlib.Path('app.py').write_text('SANDBOX\\n')")
        (self.workspace / "app.py").write_text("HOST\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx1:
            tx_commit(s1.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx1.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertIn("Host workspace drifted on conflicting path(s)", ctx1.exception.message)
        self.assertIn("; re-base from updated host file", ctx1.exception.message)
        self.assertEqual((self.workspace / "app.py").read_text(encoding="utf-8"), "HOST\n")
        tx_abort(s1.session_id, state_dir=self.state_dir)

        # 2. APFS case-variant collision (host mutates APP.PY / SUB/A.TXT while sandbox edits app.py / sub/a.txt).
        s2 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(
            s2.session_id,
            "import pathlib; pathlib.Path('sub/a.txt').write_text('from-sandbox\\n')",
        )
        # Write via case-folded path (on APFS this hits the same file; also verifies _norm_rel_key).
        (self.workspace / "SUB" / "A.TXT").write_text("from-host-upper\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx2:
            tx_commit(s2.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx2.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertEqual((self.workspace / "sub" / "a.txt").read_text(encoding="utf-8"), "from-host-upper\n")
        tx_abort(s2.session_id, state_dir=self.state_dir)

        # 3. Disjoint file creation with different casing when sandbox touches new file of same case-folded name.
        s3 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s3.session_id, "import pathlib; pathlib.Path('Report.md').write_text('sb\\n')")
        (self.workspace / "report.md").write_text("host\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx3:
            tx_commit(s3.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx3.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertEqual((self.workspace / "report.md").read_text(encoding="utf-8"), "host\n")
        tx_abort(s3.session_id, state_dir=self.state_dir)

    def test_parent_dir_and_file_replacement_rejected(self) -> None:
        # Case A: host replaces parent dir 'sub' with a regular file while sandbox modifies 'sub/a.txt'.
        s1 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s1.session_id, "import pathlib; pathlib.Path('sub/a.txt').write_text('sb\\n')")
        shutil.rmtree(self.workspace / "sub")
        (self.workspace / "sub").write_text("host-file-replaced-dir\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx1:
            tx_commit(s1.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx1.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertIn("Host workspace drifted on conflicting path(s)", ctx1.exception.message)
        self.assertIn("; re-base from updated host file", ctx1.exception.message)
        self.assertTrue((self.workspace / "sub").is_file())
        self.assertEqual((self.workspace / "sub").read_text(encoding="utf-8"), "host-file-replaced-dir\n")
        tx_abort(s1.session_id, state_dir=self.state_dir)

        # Reset workspace dir 'sub' for Case B.
        (self.workspace / "sub").unlink()
        (self.workspace / "sub").mkdir()
        (self.workspace / "sub" / "a.txt").write_text("alpha\n", encoding="utf-8")

        # Case B: sandbox replaces dir 'sub' with a file while host adds 'sub/host_child.txt'.
        s2 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(
            s2.session_id,
            "import pathlib, shutil; shutil.rmtree('sub'); pathlib.Path('sub').write_text('sb-file\\n')",
        )
        (self.workspace / "sub" / "host_child.txt").write_text("host-child\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx2:
            tx_commit(s2.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx2.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertTrue((self.workspace / "sub").is_dir())
        self.assertEqual((self.workspace / "sub" / "host_child.txt").read_text(encoding="utf-8"), "host-child\n")
        tx_abort(s2.session_id, state_dir=self.state_dir)

        # Case C: host creates file 'newdir' while sandbox creates 'newdir/item.txt'.
        s3 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(
            s3.session_id,
            "import pathlib; p = pathlib.Path('newdir/item.txt'); p.parent.mkdir(); p.write_text('sb\\n')",
        )
        (self.workspace / "newdir").write_text("host-blocking-file\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx3:
            tx_commit(s3.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx3.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertTrue((self.workspace / "newdir").is_file())
        tx_abort(s3.session_id, state_dir=self.state_dir)

        # Case D: APFS case-variant parent-dir replacement (empty dir 'emptyD' -> file 'EMPTYD').
        (self.workspace / "newdir").unlink()
        (self.workspace / "emptyD").mkdir()
        s4 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s4.session_id, "import pathlib; pathlib.Path('emptyD/x.txt').write_text('sb\\n')")
        (self.workspace / "emptyD").rmdir()
        (self.workspace / "EMPTYD").write_text("host-file\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx4:
            tx_commit(s4.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx4.exception.code, "HOST_DRIFT_CONFLICT")
        tx_abort(s4.session_id, state_dir=self.state_dir)

    def test_symlink_ancestor_and_target_drift_rejected(self) -> None:
        # 1. Host replaces ancestor directory 'target_dir' with a symlink while sandbox adds link -> target_dir/target.txt.
        s1 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s1.session_id, "import os; os.symlink('target_dir/target.txt', 'link_to_target')")
        shutil.rmtree(self.workspace / "target_dir")
        os.symlink("sub", self.workspace / "target_dir")
        with self.assertRaises(TxError) as ctx1:
            tx_commit(s1.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx1.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertIn("Host workspace drifted on conflicting path(s)", ctx1.exception.message)
        self.assertIn("; re-base from updated host file", ctx1.exception.message)
        self.assertFalse((self.workspace / "link_to_target").exists())
        tx_abort(s1.session_id, state_dir=self.state_dir)

        # Restore target_dir.
        (self.workspace / "target_dir").unlink()
        (self.workspace / "target_dir").mkdir()
        (self.workspace / "target_dir" / "target.txt").write_text("orig\n", encoding="utf-8")

        # 2. Host modifies the direct target of a touched symlink.
        s2 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s2.session_id, "import os; os.symlink('target_dir/target.txt', 'link_direct')")
        (self.workspace / "target_dir" / "target.txt").write_text("host-edited\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx2:
            tx_commit(s2.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx2.exception.code, "HOST_DRIFT_CONFLICT")
        tx_abort(s2.session_id, state_dir=self.state_dir)

        # 3. Host replaces parent dir 'sub' with a symlink while sandbox edits 'sub/a.txt'.
        s3 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s3.session_id, "import pathlib; pathlib.Path('sub/a.txt').write_text('sb\\n')")
        shutil.rmtree(self.workspace / "sub")
        os.symlink("target_dir", self.workspace / "sub")
        with self.assertRaises(TxError) as ctx3:
            tx_commit(s3.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx3.exception.code, "HOST_DRIFT_CONFLICT")
        self.assertTrue((self.workspace / "sub").is_symlink())
        tx_abort(s3.session_id, state_dir=self.state_dir)

        # Restore sub.
        (self.workspace / "sub").unlink()
        (self.workspace / "sub").mkdir()
        (self.workspace / "sub" / "a.txt").write_text("alpha\n", encoding="utf-8")
        (self.workspace / "sub" / "b.txt").write_text("beta\n", encoding="utf-8")

        # 4. Intermediate symlink target drift: link -> mid_link/target.txt where mid_link -> target_dir.
        os.symlink("target_dir", self.workspace / "mid_link")
        s4 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s4.session_id, "import os; os.symlink('mid_link/target.txt', 'deep_link')")
        (self.workspace / "target_dir" / "target.txt").write_text("host-deep-drift\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx4:
            tx_commit(s4.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx4.exception.code, "HOST_DRIFT_CONFLICT")
        tx_abort(s4.session_id, state_dir=self.state_dir)

        # 5. Sibling inside symlink target's directory stays disjoint and is allowed.
        s5 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s5.session_id, "import os; os.symlink('target_dir/target.txt', 'safe_link')")
        (self.workspace / "target_dir" / "unrelated_sibling.txt").write_text("host-sib\n", encoding="utf-8")
        info = tx_commit(s5.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(info["status"], "committed")
        self.assertEqual(info["ignored_unrelated_drift"], ["target_dir/unrelated_sibling.txt"])
        self.assertTrue((self.workspace / "safe_link").is_symlink())
        self.assertEqual(
            (self.workspace / "target_dir" / "unrelated_sibling.txt").read_text(encoding="utf-8"),
            "host-sib\n",
        )

    def test_existing_guards_still_fire_in_touched_mode(self) -> None:
        nested_state = self.workspace / ".tx_state"
        nested_state.mkdir()

        # 1. nested state_dir write rejected even with unrelated host drift.
        s1 = tx_begin(self.workspace, state_dir=nested_state, require_os_sandbox=True)
        self._exec_py(
            s1.session_id,
            "import pathlib; p = pathlib.Path('.tx_state/evil'); p.parent.mkdir(exist_ok=True); p.write_text('x')",
            state_dir=nested_state,
        )
        (self.workspace / "host_note.txt").write_text("keep\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx1:
            tx_commit(s1.session_id, allow_sensitive=True, drift_mode="touched", state_dir=nested_state)
        self.assertEqual(ctx1.exception.code, "COMMIT_FAILED")
        tx_abort(s1.session_id, state_dir=nested_state)

        # 2. escaping symlink rejected in touched mode.
        s2 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        outside_real = os.path.realpath(os.fspath(self.outside_dir))
        self._exec_py(s2.session_id, f"import os; os.symlink({outside_real!r}, 'esc_link')")
        (self.workspace / "host_note2.txt").write_text("keep2\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx2:
            tx_commit(s2.session_id, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx2.exception.code, "SYMLINK_ESCAPE_REJECTED")
        tx_abort(s2.session_id, state_dir=self.state_dir)

        # 3. sensitive path rejected in touched mode; host's own .env does NOT trigger rejection.
        s3 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s3.session_id, "import pathlib; pathlib.Path('.env').write_text('SECRET=1\\n')")
        (self.workspace / "host_note3.txt").write_text("keep3\n", encoding="utf-8")
        with self.assertRaises(TxError) as ctx3:
            tx_commit(s3.session_id, allow_sensitive=False, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(ctx3.exception.code, "SENSITIVE_PATH_REJECTED")
        tx_abort(s3.session_id, state_dir=self.state_dir)

        s4 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
        self._exec_py(s4.session_id, "import pathlib; pathlib.Path('app.py').write_text('VALUE = 7\\n')")
        (self.workspace / ".env").write_text("HOST_ENV=ok\n", encoding="utf-8")
        info4 = tx_commit(s4.session_id, allow_sensitive=False, drift_mode="touched", state_dir=self.state_dir)
        self.assertEqual(info4["status"], "committed")
        self.assertIn(".env", info4["ignored_unrelated_drift"])
        self.assertEqual((self.workspace / ".env").read_text(encoding="utf-8"), "HOST_ENV=ok\n")

    def test_cli_drift_mode_flags_and_cap_serve_lazy_executor(self) -> None:
        # tx run with --drift-mode touched commits cleanly with unrelated host drift.
        proc_run = _run_cli(
            "tx", "run",
            "--workspace", str(self.workspace),
            "--state-dir", str(self.state_dir),
            "--auto-commit=true",
            "--drift-mode", "touched",
            "--json",
            "--",
            sys.executable, "-c", "import pathlib; pathlib.Path('app.py').write_text('VALUE = 3\\n')",
        )
        self.assertEqual(proc_run.returncode, 0, msg=proc_run.stdout + proc_run.stderr)
        data_run = json.loads(proc_run.stdout)
        self.assertEqual(data_run["status"], "committed")
        self.assertEqual(data_run["commit"]["drift_mode"], "touched")
        self.assertEqual((self.workspace / "app.py").read_text(encoding="utf-8"), "VALUE = 3\n")

        # tx commit CLI --drift-mode touched vs whole.
        begin = _run_cli(
            "tx", "begin", "--workspace", str(self.workspace), "--state-dir", str(self.state_dir), "--json"
        )
        self.assertEqual(begin.returncode, 0, msg=begin.stderr)
        sid = json.loads(begin.stdout)["session_id"]
        exec_p = _run_cli(
            "tx", "exec", "--session", sid, "--state-dir", str(self.state_dir), "--json",
            "--", sys.executable, "-c", "import pathlib; pathlib.Path('app.py').write_text('VALUE = 4\\n')",
        )
        self.assertEqual(exec_p.returncode, 0, msg=exec_p.stderr)
        (self.workspace / "other.py").write_text("OTHER = 42\n", encoding="utf-8")

        commit_whole = _run_cli(
            "tx", "commit", "--session", sid, "--state-dir", str(self.state_dir), "--drift-mode", "whole", "--json"
        )
        self.assertEqual(commit_whole.returncode, 1)
        self.assertEqual(json.loads(commit_whole.stdout)["error"]["code"], "HOST_DRIFT_CONFLICT")

        commit_touched = _run_cli(
            "tx", "commit", "--session", sid, "--state-dir", str(self.state_dir), "--drift-mode", "touched", "--json"
        )
        self.assertEqual(commit_touched.returncode, 0, msg=commit_touched.stdout + commit_touched.stderr)
        cdata = json.loads(commit_touched.stdout)
        self.assertEqual(cdata["drift_mode"], "touched")
        self.assertEqual(cdata["ignored_unrelated_drift"], ["other.py"])
        self.assertEqual((self.workspace / "app.py").read_text(encoding="utf-8"), "VALUE = 4\n")
        self.assertEqual((self.workspace / "other.py").read_text(encoding="utf-8"), "OTHER = 42\n")

        # cap serve --executor safe-local / --audit-log degrades cleanly with EXIT_USAGE if executors.py absent.
        sock_path = self.base / "no_exec.sock"
        buf = io.StringIO()
        with (
            mock.patch.dict(sys.modules, {"agent_guard.executors": None}),
            contextlib.redirect_stdout(buf),
        ):
            rc = cli_main([
                "cap", "serve",
                "--socket", str(sock_path),
                "--executor", "safe-local",
                "--json",
            ])
        self.assertEqual(rc, EXIT_USAGE)
        err = json.loads(buf.getvalue())
        self.assertEqual(err["error"]["code"], "USAGE_ERROR")
        self.assertIn("executors", err["error"]["message"])

        # Verify lazy import & exact signature via fake agent_guard.executors module in-process.
        called: dict[str, Any] = {}

        def _fake_build(
            mode: str = "safe-local",
            audit_log: str | None = None,
            live_git_push: bool = False,
            use_seatbelt: bool = True,
            max_write_bytes: int = 1_048_576,
        ) -> Any:
            called["kwargs"] = {
                "mode": mode,
                "audit_log": audit_log,
                "live_git_push": live_git_push,
                "use_seatbelt": use_seatbelt,
            }
            return lambda effect, req: {"ok": True, "effect": effect, "req": req}

        fake_mod = type(sys)("agent_guard.executors")
        fake_mod.build_safe_executor = _fake_build  # type: ignore[attr-defined]
        audit_file = self.base / "cap_audit.jsonl"

        class _StopAfterStart(RuntimeError):
            pass

        with (
            mock.patch.dict(sys.modules, {"agent_guard.executors": fake_mod}),
            mock.patch("agent_guard.cli.CapServer.start", side_effect=_StopAfterStart()),
        ):
            with self.assertRaises(_StopAfterStart):
                cli_main([
                    "cap", "serve",
                    "--socket", str(sock_path),
                    "--executor", "safe-local",
                    "--audit-log", str(audit_file),
                    "--json",
                ])
        self.assertEqual(
            called["kwargs"],
            {
                "mode": "safe-local",
                "audit_log": str(audit_file),
                "live_git_push": False,
                "use_seatbelt": True,
            },
        )

        # Verify --audit-log alone triggers lazy import with mode="none".
        called.clear()
        with (
            mock.patch.dict(sys.modules, {"agent_guard.executors": fake_mod}),
            mock.patch("agent_guard.cli.CapServer.start", side_effect=_StopAfterStart()),
        ):
            with self.assertRaises(_StopAfterStart):
                cli_main([
                    "cap", "serve",
                    "--socket", str(sock_path),
                    "--audit-log", str(audit_file),
                    "--json",
                ])
        self.assertEqual(called["kwargs"]["mode"], "none")
        self.assertEqual(called["kwargs"]["audit_log"], str(audit_file))

        # Verify default dry-run does NOT import agent_guard.executors.
        with mock.patch.dict(sys.modules, {"agent_guard.executors": None}):
            with mock.patch("agent_guard.cli.CapServer.start", side_effect=_StopAfterStart()):
                with self.assertRaises(_StopAfterStart):
                    cli_main(["cap", "serve", "--socket", str(sock_path), "--json"])

    def test_tx_and_cap_unix_socket_end_to_end(self) -> None:
        """Real tx transaction (touched drift mode) paired with live CapServer Unix socket."""
        sock_dir = Path(tempfile.mkdtemp(prefix="ag_tx_cap_"))
        try:
            sock_path = sock_dir / "cap.sock"
            applied_writes: list[str] = []

            def _scoped_executor(effect: str, req: dict[str, Any]) -> dict[str, Any]:
                if effect == "fs.write":
                    target = Path(req["path"])
                    target.write_text(req["content"], encoding="utf-8")
                    applied_writes.append(os.fspath(target))
                    return {"written": os.fspath(target)}
                raise AssertionError(f"Unexpected effect: {effect}")

            broker = CapBroker()
            root_tok = broker.mint(
                CapabilitySpec(
                    effect="fs.write",
                    allowed_roots=(os.path.realpath(os.fspath(self.workspace)),),
                    max_uses=2,
                    ttl_seconds=120,
                )
            )

            with CapServer(broker, sock_path, executor=_scoped_executor):
                # 1. Start tx session covering the workspace.
                session = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)

                # 2. Sandbox edits app.py inside Seatbelt + APFS COW clone.
                self._exec_py(
                    session.session_id,
                    "import pathlib; pathlib.Path('app.py').write_text('VALUE = 100\\n')",
                )

                # 3. Meanwhile, host applies a disjoint write through the real CapServer Unix socket.
                host_note = self.workspace / "other.py"
                inv_ok = _run_cli(
                    "cap", "invoke",
                    "--socket", str(sock_path),
                    "--token", root_tok.token,
                    "--request", json.dumps({"path": str(host_note), "content": "OTHER = 77\n"}),
                    "--json",
                )
                self.assertEqual(inv_ok.returncode, 0, msg=inv_ok.stdout + inv_ok.stderr)
                self.assertEqual(json.loads(inv_ok.stdout)["remaining_uses"], 1)
                self.assertEqual(applied_writes, [os.fspath(host_note)])

                # 4. Default 'whole' commit rejects due to the cap-mediated host edit.
                with self.assertRaises(TxError) as ctx_whole:
                    tx_commit(session.session_id, state_dir=self.state_dir)
                self.assertEqual(ctx_whole.exception.code, "HOST_DRIFT_CONFLICT")

                # 5. 'touched' commit succeeds and preserves both the sandbox edit and the cap edit.
                info = tx_commit(session.session_id, drift_mode="touched", state_dir=self.state_dir)
                self.assertEqual(info["status"], "committed")
                self.assertEqual(info["ignored_unrelated_drift"], ["other.py"])
                self.assertEqual((self.workspace / "app.py").read_text(encoding="utf-8"), "VALUE = 100\n")
                self.assertEqual((self.workspace / "other.py").read_text(encoding="utf-8"), "OTHER = 77\n")

                # 6. Now start a second tx session; sandbox AND cap touch the same file -> HOST_DRIFT_CONFLICT.
                s2 = tx_begin(self.workspace, state_dir=self.state_dir, require_os_sandbox=True)
                self._exec_py(
                    s2.session_id,
                    "import pathlib; pathlib.Path('app.py').write_text('VALUE = 200\\n')",
                )
                inv_conflict = _run_cli(
                    "cap", "invoke",
                    "--socket", str(sock_path),
                    "--token", root_tok.token,
                    "--request", json.dumps({"path": str(self.workspace / "app.py"), "content": "VALUE = 999\n"}),
                    "--json",
                )
                self.assertEqual(inv_conflict.returncode, 0, msg=inv_conflict.stdout + inv_conflict.stderr)
                self.assertEqual(json.loads(inv_conflict.stdout)["remaining_uses"], 0)

                with self.assertRaises(TxError) as ctx_conflict:
                    tx_commit(s2.session_id, drift_mode="touched", state_dir=self.state_dir)
                self.assertEqual(ctx_conflict.exception.code, "HOST_DRIFT_CONFLICT")
                self.assertEqual((self.workspace / "app.py").read_text(encoding="utf-8"), "VALUE = 999\n")
                tx_abort(s2.session_id, state_dir=self.state_dir)
        finally:
            shutil.rmtree(sock_dir, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
