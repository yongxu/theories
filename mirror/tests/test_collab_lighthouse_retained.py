"""Focused unit tests for `RETAINED_FORMAL_MODULE_ERASED` in `mirror.collab_lighthouse`.

Runs cleanly under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest`:
- Pure Python 3.11+ stdlib only.
- ZERO floating-point literals or float math (AST-verified).
- ZERO bare `assert` statements (AST-verified).
"""

from __future__ import annotations

import ast
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from mirror import collab_lighthouse as cl

_MOD_A = "Dao.Alignment.Theory.Alpha"
_MOD_A_PATH = "formal/Dao/Alignment/Theory/Alpha.lean"
_MOD_B = "Dao.Core.Structure.Beta"
_MOD_B_PATH = "formal/Dao/Core/Structure/Beta.lean"

_LAYERS_WITH_TWO = (
    "[policy]\n"
    "retained_audited_modules = [\n"
    f'  "{_MOD_A}",\n'
    f'  "{_MOD_B}",\n'
    "]\n"
)
_LAYERS_WITH_ONE = (
    "[policy]\n"
    "retained_audited_modules = [\n"
    f'  "{_MOD_B}",\n'
    "]\n"
)


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args],
        cwd=str(repo),
        capture_output=True,
        text=True,
        check=True,
    )


def _write(repo: Path, rel: str, content: str) -> Path:
    path = repo / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    return path


def _commit_all(repo: Path, msg: str) -> str:
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", msg)
    return _git(repo, "rev-parse", "HEAD").stdout.strip()


def _init_repo_with_retained(root: Path) -> str:
    _git(root, "init")
    _git(root, "config", "user.email", "test@example.local")
    _git(root, "config", "user.name", "Test User")
    _write(root, "formal/layers.toml", _LAYERS_WITH_TWO)
    _write(root, _MOD_A_PATH, "-- Alpha retained module\n-- line 2\n-- line 3\n-- line 4\n")
    _write(root, _MOD_B_PATH, "-- Beta retained module\n")
    return _commit_all(root, "base with retained list")


def _retained_kinds(report: dict) -> list[str]:
    return [
        b["kind"]
        for b in report["hard_floor_breaches"]
        if b.get("code") == "RETAINED_FORMAL_MODULE_ERASED"
    ]


class TestRetainedFormalModulesGuard(unittest.TestCase):
    def test_ast_zero_floats_and_zero_bare_asserts(self) -> None:
        source = Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(source, filename=__file__)
        for node in ast.walk(tree):
            self.assertFalse(isinstance(node, ast.Assert))
            if isinstance(node, ast.Constant):
                self.assertFalse(isinstance(node.value, float))

    def test_clean_edit_stays_silent(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo_with_retained(repo)
            _write(repo, _MOD_A_PATH, "-- Alpha retained module\n-- line 2\n-- polished\n-- line 4\n")
            head = _commit_all(repo, "polish alpha")
            report = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(report["exit_code"], 0)
            self.assertEqual(report["zone"], cl.ZONE_FREE_INTERIOR_SILENT)
            self.assertEqual(_retained_kinds(report), [])

    def test_delete_module_triggers_breach(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo_with_retained(repo)
            (repo / _MOD_A_PATH).unlink()
            head = _commit_all(repo, "delete alpha")
            report = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(report["exit_code"], 1)
            self.assertEqual(report["zone"], cl.ZONE_HARD_FLOOR_BREACH)
            self.assertEqual(_retained_kinds(report), ["RETAINED_MODULE_DELETED"])

    def test_rename_module_away_triggers_breach(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo_with_retained(repo)
            _git(repo, "mv", _MOD_A_PATH, "formal/Dao/Alignment/Theory/AlphaMoved.lean")
            head = _commit_all(repo, "rename alpha away")
            report = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(report["exit_code"], 1)
            self.assertEqual(_retained_kinds(report), ["RETAINED_MODULE_RENAMED_AWAY"])

    def test_simultaneous_delete_and_list_removal_triggers_both(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo_with_retained(repo)
            (repo / _MOD_A_PATH).unlink()
            _write(root := repo, "formal/layers.toml", _LAYERS_WITH_ONE)
            head = _commit_all(root, "delete alpha and remove from layers.toml")
            report = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(report["exit_code"], 1)
            self.assertEqual(
                sorted(_retained_kinds(report)),
                ["RETAINED_ENTRY_REMOVED", "RETAINED_MODULE_DELETED"],
            )

    def test_entry_removal_alone_triggers_breach(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo_with_retained(repo)
            _write(repo, "formal/layers.toml", _LAYERS_WITH_ONE)
            head = _commit_all(repo, "drop alpha entry")
            report = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(report["exit_code"], 1)
            self.assertEqual(_retained_kinds(report), ["RETAINED_ENTRY_REMOVED"])

    def test_staged_and_working_tree_modes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_repo_with_retained(repo)
            (repo / _MOD_A_PATH).unlink()
            wt_report = cl.evaluate_git_history(repo=repo, working_tree=True)
            self.assertEqual(wt_report["exit_code"], 1)
            self.assertEqual(_retained_kinds(wt_report), ["RETAINED_MODULE_DELETED"])

            _git(repo, "add", "-u")
            staged_report = cl.evaluate_git_history(repo=repo, staged=True)
            self.assertEqual(staged_report["exit_code"], 1)
            self.assertEqual(_retained_kinds(staged_report), ["RETAINED_MODULE_DELETED"])

    def test_deleting_or_breaking_layers_toml_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo_with_retained(repo)
            (repo / "formal/layers.toml").unlink()
            head_del = _commit_all(repo, "delete layers.toml")
            report_del = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head_del}")
            self.assertEqual(report_del["exit_code"], 1)
            self.assertEqual(_retained_kinds(report_del), ["RETAINED_LIST_BROKEN"])

        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo_with_retained(repo)
            _write(repo, "formal/layers.toml", "[policy\nbroken toml\n")
            head_bad = _commit_all(repo, "corrupt layers.toml")
            report_bad = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head_bad}")
            self.assertEqual(report_bad["exit_code"], 1)
            self.assertEqual(_retained_kinds(report_bad), ["RETAINED_LIST_BROKEN"])

        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo_with_retained(repo)
            _write(repo, "formal/layers.toml", "[policy]\n")
            head_drop_key = _commit_all(repo, "remove retained_audited_modules key")
            report_key = cl.evaluate_git_history(
                repo=repo, rev_range=f"{base}..{head_drop_key}"
            )
            self.assertEqual(report_key["exit_code"], 1)
            self.assertEqual(_retained_kinds(report_key), ["RETAINED_LIST_BROKEN"])

    def test_symlink_replacement_of_layers_toml_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            base = _init_repo_with_retained(repo)
            _write(repo, "other.toml", _LAYERS_WITH_TWO)
            layers_fp = repo / "formal/layers.toml"
            layers_fp.unlink()
            os.symlink("../../other.toml", layers_fp)
            head = _commit_all(repo, "replace layers.toml with symlink")
            report = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(report["exit_code"], 1)
            self.assertEqual(_retained_kinds(report), ["RETAINED_LIST_BROKEN"])

    def test_base_without_key_is_silent_noop(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _git(repo, "init")
            _git(repo, "config", "user.email", "test@example.local")
            _git(repo, "config", "user.name", "Test User")
            _write(repo, "formal/layers.toml", "[policy]\n")
            _write(repo, _MOD_A_PATH, "-- legacy module\n")
            base = _commit_all(repo, "legacy base")
            (repo / _MOD_A_PATH).unlink()
            head = _commit_all(repo, "legacy delete")
            report = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(_retained_kinds(report), [])
            self.assertEqual(report["exit_code"], 0)


if __name__ == "__main__":
    unittest.main()
