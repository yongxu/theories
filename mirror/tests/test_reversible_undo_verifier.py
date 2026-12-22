"""Unit tests for `mirror.reversible_undo_verifier`."""

from __future__ import annotations

import ast
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from mirror.reversible_undo_verifier import (
    UNDO_VERIFIER_SCHEMA,
    VERDICT_RECOVERY_FAILED,
    VERDICT_UNKNOWN_EXTERNAL_EFFECT,
    VERDICT_VERIFIED_REVERSIBLE,
    RestorationPromise,
    validate_undo_verification_receipt,
    verify_reversible_undo,
)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
VERIFIER_MODULE_PATH = REPO_ROOT / "mirror" / "reversible_undo_verifier.py"
TEST_MODULE_PATH = Path(__file__).resolve()


def _init_sample_git_repo(root: Path) -> None:
    def _git(*args: str) -> None:
        subprocess.run(
            ["git", *args],
            cwd=str(root),
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            env={
                **os.environ,
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
            },
        )

    _git("init", "-b", "main")
    (root / "a.txt").write_text("hello\n", encoding="utf-8")
    (root / "script.sh").write_text("#!/bin/sh\necho ok\n", encoding="utf-8")
    os.chmod(root / "script.sh", 0o755)
    (root / ".gitignore").write_text("tmp/\n", encoding="utf-8")
    _git("add", "a.txt", "script.sh", ".gitignore")
    _git("commit", "-m", "initial")
    (root / "tmp").mkdir(exist_ok=True)
    (root / "tmp" / "receipt.txt").write_text("keep-me\n", encoding="utf-8")


class TestReversibleUndoVerifierHygiene(unittest.TestCase):
    def test_ast_zero_floats_and_zero_bare_asserts(self) -> None:
        for path in (VERIFIER_MODULE_PATH, TEST_MODULE_PATH):
            source = path.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(path))
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            float_literals = [
                node.lineno
                for node in ast.walk(tree)
                if isinstance(node, ast.Constant) and isinstance(node.value, float)
            ]
            float_calls = [
                node.lineno
                for node in ast.walk(tree)
                if isinstance(node, ast.Call)
                and isinstance(node.func, ast.Name)
                and node.func.id == "float"
            ]
            self.assertEqual(bare_asserts, [], f"bare assert in {path.name}: {bare_asserts}")
            self.assertEqual(float_literals, [], f"float literal in {path.name}: {float_literals}")
            self.assertEqual(float_calls, [], f"float() call in {path.name}: {float_calls}")


class TestReversibleUndoVerifier(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self._tmp.name) / "repo"
        self.repo.mkdir()
        _init_sample_git_repo(self.repo)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_verified_reversible_edit_and_source_untouched(self) -> None:
        promise = RestorationPromise(external_side_effects=())
        res = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "open('a.txt','w').write('mutated\\n')"],
            ["git", "checkout", "--", "a.txt"],
            promise,
        )
        self.assertEqual(res["schema"], UNDO_VERIFIER_SCHEMA)
        self.assertEqual(res["verdict"], VERDICT_VERIFIED_REVERSIBLE)
        self.assertIs(res["sandbox_cleaned"], True)
        self.assertIs(res["diff_witnesses"]["has_drift"], False)
        self.assertIsInstance(res["timing_ms"], int)
        self.assertNotIsInstance(res["timing_ms"], bool)
        self.assertIn("DE-30", res["promise_scope_limit"])
        # Original repository MUST be completely untouched.
        self.assertEqual((self.repo / "a.txt").read_text(encoding="utf-8"), "hello\n")
        val = validate_undo_verification_receipt(res)
        self.assertIs(val["valid"], True)
        self.assertEqual(val["verdict"], VERDICT_VERIFIED_REVERSIBLE)

    def test_silent_noop_undo_detected_as_recovery_failed(self) -> None:
        promise = RestorationPromise(external_side_effects=())
        res = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "open('a.txt','w').write('broken\\n')"],
            [sys.executable, "-c", "pass"],
            promise,
        )
        self.assertEqual(res["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIn("a.txt", res["diff_witnesses"]["tracked_modified"])
        self.assertIn("RESTORATION_DRIFT_DETECTED", res["failure_reasons"])
        self.assertEqual((self.repo / "a.txt").read_text(encoding="utf-8"), "hello\n")

    def test_ignored_file_deletion_caught(self) -> None:
        promise = RestorationPromise(external_side_effects=(), check_ignored=True)
        res = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "import os; os.remove('tmp/receipt.txt')"],
            ["git", "checkout", "--", "."],
            promise,
        )
        self.assertEqual(res["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIn("tmp/receipt.txt", res["diff_witnesses"]["ignored_missing"])
        self.assertTrue((self.repo / "tmp" / "receipt.txt").exists())

    def test_ref_config_mode_and_hook_drift_caught(self) -> None:
        promise = RestorationPromise(external_side_effects=())
        res_ref = verify_reversible_undo(
            self.repo,
            ["git", "branch", "sneaky"],
            [sys.executable, "-c", "pass"],
            promise,
        )
        self.assertEqual(res_ref["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIs(res_ref["diff_witnesses"]["git_refs_changed"], True)

        res_mode = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "import os; os.chmod('script.sh', 0o644)"],
            [sys.executable, "-c", "pass"],
            promise,
        )
        self.assertEqual(res_mode["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertTrue(res_mode["diff_witnesses"]["mode_changed"])

        res_cfg = verify_reversible_undo(
            self.repo,
            ["git", "config", "--local", "user.testflag", "yes"],
            [sys.executable, "-c", "pass"],
            promise,
        )
        self.assertEqual(res_cfg["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIs(res_cfg["diff_witnesses"]["git_config_changed"], True)

        res_hook = verify_reversible_undo(
            self.repo,
            [
                sys.executable,
                "-c",
                "p='.git/hooks/post-commit'; open(p,'w').write('#!/bin/sh\\n')",
            ],
            [sys.executable, "-c", "pass"],
            promise,
        )
        self.assertEqual(res_hook["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIs(res_hook["diff_witnesses"]["git_hooks_changed"], True)

    def test_undo_timeout_and_nonzero_exit(self) -> None:
        promise = RestorationPromise(external_side_effects=(), undo_timeout_ms=200)
        res_timeout = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "pass"],
            [sys.executable, "-c", "import time; time.sleep(5)"],
            promise,
        )
        self.assertEqual(res_timeout["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIs(res_timeout["undo_result"]["timed_out"], True)
        self.assertIn("UNDO_TIMEOUT", res_timeout["failure_reasons"])

        res_nz = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "pass"],
            [sys.executable, "-c", "import sys; sys.exit(3)"],
            promise,
        )
        self.assertEqual(res_nz["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertEqual(res_nz["undo_result"]["exit_code"], 3)
        self.assertIn("UNDO_NONZERO_EXIT", res_nz["failure_reasons"])

    def test_behavioral_check_failure_caught(self) -> None:
        promise = RestorationPromise(
            external_side_effects=(),
            behavioral_check_cmd=(
                sys.executable,
                "-c",
                "import sys; sys.exit(0 if open('a.txt').read()=='hello\\n' else 1)",
            ),
        )
        res_fail = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "open('a.txt','w').write('bad\\n')"],
            [sys.executable, "-c", "pass"],
            promise,
        )
        self.assertEqual(res_fail["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIn("BEHAVIORAL_CHECK_FAILED_AFTER_UNDO", res_fail["failure_reasons"])

    def test_external_side_effects_declared_and_undeclared_fail_closed(self) -> None:
        res_undeclared = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "open('a.txt','w').write('should_not_run\\n')"],
            ["git", "checkout", "--", "a.txt"],
            RestorationPromise(external_side_effects=None),
        )
        self.assertEqual(res_undeclared["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertIs(res_undeclared["execution_skipped"], True)
        self.assertIn("EXTERNAL_SIDE_EFFECTS_UNDECLARED", res_undeclared["failure_reasons"])

        res_declared = verify_reversible_undo(
            self.repo,
            ["git", "push", "origin", "main"],
            [sys.executable, "-c", "pass"],
            RestorationPromise(external_side_effects=("git_push:origin",)),
        )
        self.assertEqual(res_declared["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertIn("EXTERNAL_SIDE_EFFECTS_DECLARED", res_declared["failure_reasons"])

    def test_outside_sandbox_home_write_and_escaping_symlink_caught(self) -> None:
        outside_target = Path(self._tmp.name) / "outside_secret.txt"
        outside_target.write_text("do-not-touch\n", encoding="utf-8")
        res = verify_reversible_undo(
            self.repo,
            [
                sys.executable,
                "-c",
                (
                    "import os, pathlib; "
                    f"os.symlink({str(outside_target)!r}, 'escape_link'); "
                    "(pathlib.Path(os.environ['HOME'])/'leak.txt').write_text('x')"
                ),
            ],
            [sys.executable, "-c", "pass"],
            RestorationPromise(external_side_effects=()),
        )
        self.assertEqual(res["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertTrue(res["outside_sandbox_writes"])
        self.assertTrue(res["diff_witnesses"]["escaping_symlinks_added"])
        self.assertEqual(outside_target.read_text(encoding="utf-8"), "do-not-touch\n")

    def test_readonly_file_cleanup_succeeds(self) -> None:
        res = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "import os; os.chmod('a.txt', 0o444)"],
            [sys.executable, "-c", "pass"],
            RestorationPromise(external_side_effects=()),
        )
        self.assertEqual(res["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIs(res["sandbox_cleaned"], True)

    def test_large_stdout_does_not_deadlock(self) -> None:
        res = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "import sys; sys.stdout.write('x'*200000)"],
            [sys.executable, "-c", "pass"],
            RestorationPromise(external_side_effects=(), action_timeout_ms=3000),
        )
        self.assertEqual(res["verdict"], VERDICT_VERIFIED_REVERSIBLE)
        self.assertIs(res["action_result"]["timed_out"], False)
        self.assertIn("truncated", res["action_result"]["stdout"])

    def test_validate_receipt_rejects_tampering_and_floats(self) -> None:
        res = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "open('a.txt','w').write('x')"],
            ["git", "checkout", "--", "a.txt"],
            RestorationPromise(external_side_effects=()),
        )
        self.assertIs(validate_undo_verification_receipt(res)["valid"], True)

        tampered = dict(res)
        tampered["diff_witnesses"] = dict(res["diff_witnesses"], has_drift=True)
        bad = validate_undo_verification_receipt(tampered)
        self.assertIs(bad["valid"], False)

        # Even re-hashed, a contradictory VERIFIED_REVERSIBLE receipt must fail.
        bad_no_sha = {k: v for k, v in tampered.items() if k != "receipt_sha256"}
        self.assertIs(validate_undo_verification_receipt(bad_no_sha)["valid"], False)

        with_float = {k: v for k, v in res.items() if k != "receipt_sha256"}
        with_float["timing_ms"] = json.loads("1.5")  # type: ignore[assignment]
        self.assertIs(validate_undo_verification_receipt(with_float)["valid"], False)

        # Even if has_drift stays False, a non-empty witness list must fail validation.
        drift_list_tamper = {k: v for k, v in res.items() if k != "receipt_sha256"}
        drift_list_tamper["diff_witnesses"] = dict(
            res["diff_witnesses"], has_drift=False, tracked_modified=["a.txt"]
        )
        self.assertIs(validate_undo_verification_receipt(drift_list_tamper)["valid"], False)

    def test_linked_git_worktree_fails_closed_without_mutating_main_repo(self) -> None:
        wt_path = Path(self._tmp.name) / "linked_wt"
        subprocess.run(
            ["git", "worktree", "add", "-b", "wt-branch", str(wt_path)],
            cwd=str(self.repo),
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        res = verify_reversible_undo(
            wt_path,
            ["git", "config", "--local", "core.mutated", "yes"],
            [sys.executable, "-c", "pass"],
            RestorationPromise(external_side_effects=()),
        )
        self.assertEqual(res["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertIs(res["execution_skipped"], True)
        self.assertIn("LINKED_GIT_WORKTREE_NOT_ISOLATED", res["failure_reasons"])
        cfg_check = subprocess.run(
            ["git", "config", "--local", "--get", "core.mutated"],
            cwd=str(self.repo),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        self.assertNotEqual(cfg_check.returncode, 0)

    def test_git_alternates_fails_closed(self) -> None:
        alt_dir = Path(self._tmp.name) / "other_objects"
        alt_dir.mkdir()
        alt_file = self.repo / ".git" / "objects" / "info" / "alternates"
        alt_file.parent.mkdir(parents=True, exist_ok=True)
        alt_file.write_text(str(alt_dir) + "\n", encoding="utf-8")
        res = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "pass"],
            [sys.executable, "-c", "pass"],
            RestorationPromise(external_side_effects=()),
        )
        self.assertEqual(res["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertIs(res["execution_skipped"], True)
        self.assertIn("GIT_ALTERNATES_NOT_ISOLATED", res["failure_reasons"])

    def test_symlinked_dir_in_home_caught_as_outside_write(self) -> None:
        outside_dir = Path(self._tmp.name) / "outside_dir"
        outside_dir.mkdir()
        res = verify_reversible_undo(
            self.repo,
            [
                sys.executable,
                "-c",
                (
                    "import os, pathlib; "
                    f"os.symlink({str(outside_dir)!r}, pathlib.Path(os.environ['HOME'])/'leak_dir')"
                ),
            ],
            [sys.executable, "-c", "pass"],
            RestorationPromise(external_side_effects=()),
        )
        self.assertEqual(res["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertIn("HOME/leak_dir", res["outside_sandbox_writes"])
        self.assertIn("OUTSIDE_SANDBOX_WRITES_DETECTED", res["failure_reasons"])

    def test_tracked_dir_replaced_by_external_symlink_caught_without_following(self) -> None:
        sub = self.repo / "sub"
        sub.mkdir()
        (sub / "inside.txt").write_text("orig\n", encoding="utf-8")
        subprocess.run(["git", "add", "sub/inside.txt"], cwd=str(self.repo), check=True)
        subprocess.run(
            ["git", "commit", "-m", "add sub"],
            cwd=str(self.repo),
            check=True,
            stdout=subprocess.DEVNULL,
            env={
                **os.environ,
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
            },
        )
        outside_dir = Path(self._tmp.name) / "ext_sub"
        outside_dir.mkdir()
        (outside_dir / "inside.txt").write_text("orig\n", encoding="utf-8")
        res = verify_reversible_undo(
            self.repo,
            [
                sys.executable,
                "-c",
                (
                    "import os, shutil; shutil.rmtree('sub'); "
                    f"os.symlink({str(outside_dir)!r}, 'sub')"
                ),
            ],
            [sys.executable, "-c", "pass"],
            RestorationPromise(external_side_effects=()),
        )
        self.assertEqual(res["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIn("RESTORATION_DRIFT_DETECTED", res["failure_reasons"])
        self.assertEqual((self.repo / "sub" / "inside.txt").read_text(encoding="utf-8"), "orig\n")


if __name__ == "__main__":
    unittest.main()
