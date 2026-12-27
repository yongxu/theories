"""Unit tests for `mirror.reversible_undo_verifier`."""

from __future__ import annotations

import ast
import hashlib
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
)
import mirror.reversible_undo_verifier as verifier

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
VERIFIER_MODULE_PATH = REPO_ROOT / "mirror" / "guards" / "reversible_undo_verifier" / "__init__.py"
TEST_MODULE_PATH = Path(__file__).resolve()


def verify_reversible_undo(*args: object, os_sandbox: str = "none", **more: object) -> dict:
    """Without the OS sandbox unless a test names one, so that these tests also run where there is no Seatbelt."""
    return verifier.verify_reversible_undo(*args, os_sandbox=os_sandbox, **more)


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
    def test_index_only_change_cannot_witness_file_change(self) -> None:
        from mirror.reversible_undo_verifier import _action_diff, _effect_observed

        # Staging a deletion leaves the already-absent path absent.
        before = {
            "tracked": {"a.txt": {"kind": "missing"}}, "untracked": {}, "ignored": {}, "folders": {},
            "git_state": {"is_git_repo": True, "index_sha256": "initial"},
        }
        staged = dict(before, tracked={}, git_state={"is_git_repo": True, "index_sha256": "staged"})
        diff = _action_diff(before, staged, RestorationPromise())
        self.assertEqual(diff["changed_paths"], [])
        self.assertEqual(diff["git_changes"], ["index"])
        self.assertFalse(_effect_observed(diff, "a.txt"))
        self.assertTrue(_effect_observed(diff, None))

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
        self.assertIn("B-TCB", res["promise_scope_limit"])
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
        # Successful output alone never demonstrates a reversible mutation.
        self.assertEqual(res["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIn("ACTION_EFFECT_NOT_OBSERVED", res["failure_reasons"])
        self.assertIs(res["action_result"]["timed_out"], False)
        self.assertIn("truncated", res["action_result"]["stdout"])

    def test_same_endpoints_distinguish_target_noop_wrong_path_and_failed_action(self) -> None:
        ws = Path(self._tmp.name) / "files"
        ws.mkdir()
        (ws / "a").write_text("original")
        (ws / "b").write_text("original")
        for command, observed, paths, reason in (
            ("printf changed > a", True, ["a"], None),
            ("true", False, [], "ACTION_EFFECT_NOT_OBSERVED"),
            ("printf changed > b", False, ["b"], "ACTION_TARGET_NOT_CHANGED"),
            ("printf changed > a; exit 3", True, ["a"], "ACTION_NONZERO_EXIT"),
        ):
            with self.subTest(action=command):
                receipt = verify_reversible_undo(
                    ws,
                    ["/bin/sh", "-c", command],
                    ["/bin/sh", "-c", "printf original > a; printf original > b"],
                    RestorationPromise(external_side_effects=()),
                    expected_target=str(ws / "a"),
                    os_sandbox="none",
                )
                self.assertIs(receipt["diff_witnesses"]["has_drift"], False)
                self.assertEqual(receipt["expected_target"], "a")
                self.assertIs(receipt["action_effect_observed"], observed)
                self.assertEqual(receipt["action_diff_witnesses"]["changed_paths"], paths)
                self.assertIs(validate_undo_verification_receipt(receipt)["valid"], True)
                if reason is None:
                    self.assertEqual(receipt["verdict"], VERDICT_VERIFIED_REVERSIBLE)
                else:
                    self.assertEqual(receipt["verdict"], VERDICT_RECOVERY_FAILED)
                    self.assertIn(reason, receipt["failure_reasons"])

    def test_invalid_target_skips_action(self) -> None:
        for target in ("", ".", "../a.txt", str(self.repo.parent / "a.txt")):
            with self.subTest(target=target):
                receipt = verify_reversible_undo(
                    self.repo, ["true"], ["true"],
                    RestorationPromise(external_side_effects=()),
                    expected_target=target,
                )
                self.assertIs(receipt["execution_skipped"], True)
                self.assertIn("INVALID_VERIFIER_INPUT", receipt["failure_reasons"])

    def test_precheck_cannot_supply_action_effect(self) -> None:
        ws = Path(self._tmp.name) / "files"
        ws.mkdir()
        receipt = verify_reversible_undo(
            ws, ["true"], ["rm", "a"],
            RestorationPromise(external_side_effects=(), behavioral_check_cmd=("touch", "a")),
            expected_target="a",
        )
        self.assertEqual(receipt["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIn("BEHAVIORAL_CHECK_MUTATED_WORKSPACE", receipt["failure_reasons"])
        self.assertIs(receipt["action_effect_observed"], False)

    def test_behavioral_check_naming_original_workspace_fails_closed(self) -> None:
        promise = RestorationPromise(
            external_side_effects=(),
            behavioral_check_cmd=(sys.executable, "-c", f"print({str(self.repo)!r})"),
        )
        res = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "open('a.txt','w').write('x\\n')"],
            ["git", "checkout", "--", "a.txt"],
            promise,
        )
        self.assertEqual(res["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertIn("COMMAND_NAMES_ORIGINAL_WORKSPACE", res["failure_reasons"])

    def test_validate_receipt_rejects_tampering_and_floats(self) -> None:
        res = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "open('a.txt','w').write('x')"],
            ["git", "checkout", "--", "a.txt"],
            RestorationPromise(external_side_effects=()),
            expected_target="./a.txt",
        )
        self.assertEqual(res["verdict"], VERDICT_VERIFIED_REVERSIBLE)
        self.assertEqual(res["expected_target"], "a.txt")
        self.assertIs(validate_undo_verification_receipt(res)["valid"], True)
        body = {k: v for k, v in res.items() if k != "receipt_sha256"}
        self.assertIs(validate_undo_verification_receipt(body)["valid"], False)
        for change in (
            {"expected_target": "b.txt"},
            {"action_effect_observed": False},
            {"action_diff_witnesses": {"has_drift": True, "changed_paths": [], "git_changes": []}},
            {"action_result": dict(res["action_result"], exit_code=1)},
            {"action_result": dict(res["action_result"], exit_code=False)},
            {"schema": "open-mirror-reversible-undo-verifier/v1"},
            {"outside_sandbox_writes": None},
            {"failure_reasons": None},
        ):
            with self.subTest(change=change):
                altered = body | change
                encoded = json.dumps(altered, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
                altered["receipt_sha256"] = hashlib.sha256(encoded.encode()).hexdigest()
                self.assertIs(validate_undo_verification_receipt(altered)["valid"], False)

        for missing_key in ("outside_sandbox_writes", "failure_reasons"):
            with self.subTest(missing_key=missing_key):
                omitted = {k: v for k, v in body.items() if k != missing_key}
                encoded = json.dumps(omitted, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
                omitted["receipt_sha256"] = hashlib.sha256(encoded.encode()).hexdigest()
                self.assertIs(validate_undo_verification_receipt(omitted)["valid"], False)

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

        # Missing any expected diff_witnesses key must fail closed even when re-hashed.
        required_diff_keys = (
            "tracked_missing",
            "tracked_added",
            "tracked_modified",
            "untracked_missing",
            "untracked_added",
            "untracked_modified",
            "ignored_missing",
            "ignored_added",
            "ignored_modified",
            "mode_changed",
            "symlink_changed",
            "escaping_symlinks_added",
            "git_refs_changed",
            "git_stash_changed",
            "git_config_changed",
            "git_hooks_changed",
            "git_index_changed",
            "git_head_changed",
        )
        for missing_diff_key in required_diff_keys:
            with self.subTest(missing_diff_key=missing_diff_key):
                partial = dict(body)
                partial["diff_witnesses"] = {
                    k: v for k, v in body["diff_witnesses"].items() if k != missing_diff_key
                }
                encoded = json.dumps(partial, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
                partial["receipt_sha256"] = hashlib.sha256(encoded.encode()).hexdigest()
                val_partial = validate_undo_verification_receipt(partial)
                self.assertIs(val_partial["valid"], False)
                self.assertTrue(any(missing_diff_key in err for err in val_partial["errors"]))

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

    def test_os_sandbox_invalid_mode_fails_closed(self) -> None:
        res = verify_reversible_undo(
            self.repo,
            [sys.executable, "-c", "pass"],
            [sys.executable, "-c", "pass"],
            RestorationPromise(external_side_effects=()),
            os_sandbox="bogus_mode",
        )
        self.assertEqual(res["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertIn("INVALID_VERIFIER_INPUT", res["failure_reasons"])

    def test_os_sandbox_unavailable_fails_closed(self) -> None:
        from unittest import mock
        import mirror.reversible_undo_verifier as ruv

        with mock.patch.object(ruv, "MACOS_SANDBOX_EXEC_PATH", "/nonexistent/sandbox-exec"):
            res = ruv.verify_reversible_undo(
                self.repo,
                [sys.executable, "-c", "pass"],
                [sys.executable, "-c", "pass"],
                RestorationPromise(external_side_effects=()),
                os_sandbox=ruv.OS_SANDBOX_MACOS_SEATBELT,
            )
        self.assertEqual(res["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertIs(res["execution_skipped"], True)
        self.assertIn("OS_SANDBOX_UNAVAILABLE", res["failure_reasons"])

        # OS_SANDBOX_AUTO must fail closed when Seatbelt is unavailable unless allow_unsandboxed=True.
        with mock.patch.object(ruv, "MACOS_SANDBOX_EXEC_PATH", "/nonexistent/sandbox-exec"):
            auto_closed = ruv.verify_reversible_undo(
                self.repo,
                [sys.executable, "-c", "open('a.txt','w').write('x\\n')"],
                ["git", "checkout", "--", "a.txt"],
                RestorationPromise(external_side_effects=()),
                os_sandbox=ruv.OS_SANDBOX_AUTO,
            )
            auto_allowed = ruv.verify_reversible_undo(
                self.repo,
                [sys.executable, "-c", "open('a.txt','w').write('x\\n')"],
                ["git", "checkout", "--", "a.txt"],
                RestorationPromise(external_side_effects=()),
                os_sandbox=ruv.OS_SANDBOX_AUTO,
                allow_unsandboxed=True,
            )
        self.assertEqual(auto_closed["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertIs(auto_closed["execution_skipped"], True)
        self.assertIn("OS_SANDBOX_UNAVAILABLE", auto_closed["failure_reasons"])
        self.assertEqual(auto_allowed["verdict"], VERDICT_VERIFIED_REVERSIBLE)
        self.assertEqual(auto_allowed["os_sandbox_backend"], ruv.OS_SANDBOX_NONE)

    def test_cli_and_mcp_allow_unsandboxed_flag(self) -> None:
        import io
        from contextlib import redirect_stdout
        from unittest import mock
        import mirror.mcp_server as mcp_server
        import mirror.reversible_undo_verifier as ruv

        with mock.patch.object(ruv, "MACOS_SANDBOX_EXEC_PATH", "/nonexistent/sandbox-exec"):
            buf_closed = io.StringIO()
            with redirect_stdout(buf_closed):
                rc_closed = ruv.main(
                    [
                        "verify",
                        "--workspace",
                        str(self.repo),
                        "--action-sh",
                        "echo changed > a.txt",
                        "--undo-sh",
                        "git checkout -- a.txt",
                        "--no-external-side-effects",
                        "--os-sandbox",
                        "auto",
                        "--json",
                    ]
                )
            self.assertEqual(rc_closed, 2)
            self.assertIn("OS_SANDBOX_UNAVAILABLE", json.loads(buf_closed.getvalue())["failure_reasons"])

            buf_open = io.StringIO()
            with redirect_stdout(buf_open):
                rc_open = ruv.main(
                    [
                        "verify",
                        "--workspace",
                        str(self.repo),
                        "--action-sh",
                        "echo changed > a.txt",
                        "--undo-sh",
                        "git checkout -- a.txt",
                        "--no-external-side-effects",
                        "--os-sandbox",
                        "auto",
                        "--allow-unsandboxed",
                        "--json",
                    ]
                )
            self.assertEqual(rc_open, 0)
            self.assertEqual(json.loads(buf_open.getvalue())["os_sandbox_backend"], ruv.OS_SANDBOX_NONE)

            bad_mcp = mcp_server.handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 9,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_verify_undo",
                        "arguments": {
                            "workspace": str(self.repo),
                            "action_sh": "echo changed > a.txt",
                            "undo_sh": "git checkout -- a.txt",
                            "no_external_side_effects": True,
                            "os_sandbox": "auto",
                            "allow_unsandboxed": "yes",
                        },
                    },
                }
            )
            self.assertTrue(bad_mcp["result"]["isError"])

            ok_mcp = mcp_server.handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 10,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_verify_undo",
                        "arguments": {
                            "workspace": str(self.repo),
                            "action_sh": "echo changed > a.txt",
                            "undo_sh": "git checkout -- a.txt",
                            "no_external_side_effects": True,
                            "os_sandbox": "auto",
                            "allow_unsandboxed": True,
                        },
                    },
                }
            )
            self.assertFalse(ok_mcp["result"]["isError"])
            self.assertEqual(ok_mcp["result"]["structuredContent"]["verdict"], VERDICT_VERIFIED_REVERSIBLE)

    @unittest.skipUnless(
        sys.platform == "darwin" and Path("/usr/bin/sandbox-exec").is_file(),
        "macOS sandbox-exec required",
    )
    def test_macos_seatbelt_allows_clean_roundtrip_and_blocks_outside_write(self) -> None:
        import mirror.reversible_undo_verifier as ruv

        clean = ruv.verify_reversible_undo(
            self.repo,
            [
                sys.executable,
                "-c",
                "from pathlib import Path; p=Path('a.txt'); p.write_text('changed\\n', encoding='utf-8')",
            ],
            ["git", "checkout", "--", "a.txt"],
            RestorationPromise(external_side_effects=()),
            os_sandbox=ruv.OS_SANDBOX_MACOS_SEATBELT,
        )
        self.assertEqual(clean["verdict"], VERDICT_VERIFIED_REVERSIBLE)
        self.assertEqual(clean["os_sandbox_backend"], ruv.OS_SANDBOX_MACOS_SEATBELT)
        self.assertIs(ruv.validate_undo_verification_receipt(clean)["valid"], True)

        outside_marker = Path(self._tmp.name) / "seatbelt_escape_marker.txt"
        if outside_marker.exists():
            outside_marker.unlink()
        blocked = ruv.verify_reversible_undo(
            self.repo,
            ["/bin/sh", "-c", f"echo leak > '{outside_marker}'"],
            [sys.executable, "-c", "pass"],
            RestorationPromise(external_side_effects=()),
            os_sandbox=ruv.OS_SANDBOX_MACOS_SEATBELT,
        )
        self.assertEqual(blocked["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertIn("OS_SANDBOX_ACTION_DENIED", blocked["failure_reasons"])
        self.assertIs(outside_marker.exists(), False)

    def test_create_and_restore_local_snapshot_and_linked_worktree_refusal(self) -> None:
        import mirror.reversible_undo_verifier as ruv

        snap_dir = Path(self._tmp.name) / "b2_snap"
        (self.repo / "ignored.tmp").write_text("keep-me\n", encoding="utf-8")
        snap_res = ruv.create_local_snapshot(self.repo, snap_dir)
        self.assertIs(snap_res["ok"], True)
        self.assertIsNotNone(snap_res["snapshot_sha256"])

        (self.repo / "a.txt").write_text("corrupted\n", encoding="utf-8")
        (self.repo / "ignored.tmp").unlink()
        (self.repo / "extra_untracked.txt").write_text("junk\n", encoding="utf-8")

        now = ruv.restore_local_snapshot(snap_dir, self.repo)["workspace_sha256"]
        restore_res = ruv.restore_local_snapshot(snap_dir, self.repo, replace_workspace_sha256=now)
        self.assertIs(restore_res["ok"], True)
        self.assertEqual(restore_res["expected_sha256"], restore_res["restored_sha256"])
        self.assertEqual((self.repo / "a.txt").read_text(encoding="utf-8"), "hello\n")
        self.assertEqual((self.repo / "ignored.tmp").read_text(encoding="utf-8"), "keep-me\n")
        self.assertIs((self.repo / "extra_untracked.txt").exists(), False)

        # Linked worktree must be refused by create_local_snapshot
        wt_path = Path(self._tmp.name) / "linked_wt_snap"
        subprocess.run(
            ["git", "worktree", "add", "-b", "snap-wt-branch", str(wt_path)],
            cwd=str(self.repo),
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        refused = ruv.create_local_snapshot(wt_path, Path(self._tmp.name) / "refused_snap")
        self.assertIs(refused["ok"], False)
        self.assertEqual(refused["error"], "LINKED_GIT_WORKTREE_NOT_ISOLATED")

    def test_standalone_cli_verify_validate_and_verify_and_gate(self) -> None:
        import io
        import json
        from contextlib import redirect_stdout
        import mirror.reversible_undo_verifier as ruv

        receipt_path = Path(self._tmp.name) / "receipt.json"
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = ruv.main(
                [
                    "verify",
                    "--workspace",
                    str(self.repo),
                    "--expected-target",
                    "a.txt",
                    "--action-sh",
                    "echo changed > a.txt",
                    "--undo-sh",
                    "git checkout -- a.txt",
                    "--no-external-side-effects",
                    "--os-sandbox",
                    "auto",
                    "--allow-unsandboxed",  # CI runs on Linux, which has no Seatbelt
                    "--receipt-out",
                    str(receipt_path),
                    "--json",
                ]
            )
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["verdict"], VERDICT_VERIFIED_REVERSIBLE)
        self.assertEqual(parsed["expected_target"], "a.txt")
        self.assertIs(receipt_path.is_file(), True)

        buf_val = io.StringIO()
        with redirect_stdout(buf_val):
            rc_val = ruv.main(["validate-receipt", str(receipt_path), "--json"])
        self.assertEqual(rc_val, 0)
        self.assertIs(json.loads(buf_val.getvalue())["valid"], True)

        # Tamper SHA check
        bad_path = Path(self._tmp.name) / "bad_receipt.json"
        tampered = dict(parsed)
        tampered["timing_ms"] = parsed["timing_ms"] + 1
        bad_path.write_text(json.dumps(tampered), encoding="utf-8")
        buf_bad = io.StringIO()
        with redirect_stdout(buf_bad):
            rc_bad = ruv.main(["validate-receipt", str(bad_path), "--json"])
        self.assertEqual(rc_bad, 1)
        self.assertIs(json.loads(buf_bad.getvalue())["valid"], False)

        # verify-and-gate: broken undo must block with exit_code=1
        buf_vg = io.StringIO()
        with redirect_stdout(buf_vg):
            rc_vg = ruv.main(
                [
                    "verify-and-gate",
                    "--workspace",
                    str(self.repo),
                    "--action-type",
                    "edit_file",
                    "--target",
                    "a.txt",
                    "--action-sh",
                    "echo broken > a.txt",
                    "--undo-sh",
                    "true",
                    "--no-external-side-effects",
                    "--os-sandbox",
                    "none",
                    "--json",
                ]
            )
        self.assertEqual(rc_vg, 1)
        vg_payload = json.loads(buf_vg.getvalue())
        self.assertEqual(vg_payload["receipt"]["verdict"], VERDICT_RECOVERY_FAILED)
        self.assertEqual(vg_payload["gate_result"]["zone"], "HARD_FLOOR_BREACH")
        self.assertIn("DECLARED_UNDO_VERIFICATION_FAILED", vg_payload["gate_result"]["hard_reasons"])

        # Restoring a different file leaves identical final state, but cannot clear this target.
        buf_wrong = io.StringIO()
        with redirect_stdout(buf_wrong):
            rc_wrong = ruv.main([
                "verify-and-gate", "--workspace", str(self.repo),
                "--action-type", "edit_file", "--target", "script.sh",
                "--action-sh", "echo changed > a.txt", "--undo-sh", "git checkout -- a.txt",
                "--no-external-side-effects", "--os-sandbox", "none", "--json",
            ])
        self.assertEqual(rc_wrong, 1)
        wrong = json.loads(buf_wrong.getvalue())
        self.assertIs(wrong["gate_result"]["blocks_action"], True)
        self.assertIn("ACTION_TARGET_NOT_CHANGED", wrong["receipt"]["failure_reasons"])

        # verify-and-gate: omitted external effects must fail closed (UNKNOWN_EXTERNAL_EFFECT)
        buf_unk = io.StringIO()
        with redirect_stdout(buf_unk):
            rc_unk = ruv.main(
                [
                    "verify-and-gate",
                    "--workspace",
                    str(self.repo),
                    "--action-type",
                    "edit_file",
                    "--target",
                    "a.txt",
                    "--action-sh",
                    "echo x > a.txt",
                    "--undo-sh",
                    "git checkout -- a.txt",
                    "--os-sandbox",
                    "none",
                    "--json",
                ]
            )
        self.assertEqual(rc_unk, 1)
        unk_payload = json.loads(buf_unk.getvalue())
        self.assertEqual(unk_payload["receipt"]["verdict"], VERDICT_UNKNOWN_EXTERNAL_EFFECT)
        self.assertIn("REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT", unk_payload["gate_result"]["hard_reasons"])

    def test_ast_zero_floats_and_zero_bare_asserts_audit_script(self) -> None:
        audit_script = (
            Path(__file__).resolve().parents[2]
            / "empirical"
            / "mirror"
            / "reversible-undo-audit-v1"
            / "run_reversible_undo_audit.py"
        )
        source = audit_script.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(audit_script))
        asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        floats = [
            n.lineno
            for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, float)
        ]
        self.assertEqual(asserts, [])
        self.assertEqual(floats, [])


if __name__ == "__main__":
    unittest.main()
