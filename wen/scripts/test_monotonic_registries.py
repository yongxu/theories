#!/usr/bin/env python3
"""Fast unit tests for wen/scripts/check_monotonic_registries.py using temp git repos."""
from __future__ import annotations

import ast
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT_PATH = Path(__file__).resolve().parent / "check_monotonic_registries.py"


def _load_module():
    spec = importlib.util.spec_from_file_location("check_monotonic_registries", SCRIPT_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"failed to load {SCRIPT_PATH}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["check_monotonic_registries"] = mod
    spec.loader.exec_module(mod)
    return mod


cmr = _load_module()


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _write_json(path: Path, data: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def _init_fixture_repo(repo: Path) -> str:
    _git(repo, "init", "-b", "main")
    _git(repo, "config", "user.name", "Test")
    _git(repo, "config", "user.email", "test@example.invalid")

    for rel in (
        "formal/Dao/Core/Alpha.lean",
        "formal/Dao/Core/Beta.lean",
        "formal/Dao/Alignment/Quarantined/Old.lean",
    ):
        p = repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text("theorem ok : True := trivial\n", encoding="utf-8")

    _write_json(
        repo / "wen/atlas/dynamics_catalog.json",
        {
            "schema_version": "wen-atlas-dynamics-v1",
            "total_leaf_modules": 3,
            "modules": [
                "Dao.Alignment.Quarantined.Old",
                "Dao.Core.Alpha",
                "Dao.Core.Beta",
            ],
        },
    )
    _write_json(
        repo / "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json",
        {
            "schema": "open-mirror-nanoda-module-receipts/v3",
            "modules": [
                {"module": "Dao.Core.Alpha", "status": "VERIFIED"},
                {"module": "Dao.Core.Beta", "status": "VERIFIED"},
            ],
        },
    )
    _write_json(
        repo / "history/archaeology/data/lean_retired.json",
        {
            "section": "lean_retired",
            "items": [
                {
                    "id": "RET-THM",
                    "former_path": "formal/Dao/Core/Alpha.lean#someBundledTheorem",
                }
            ],
        },
    )
    (repo / "README.md").write_text("hello\n", encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "base")
    return _git(repo, "rev-parse", "HEAD")


class TestCodeHygiene(unittest.TestCase):
    def test_no_bare_assert_or_float(self) -> None:
        src = SCRIPT_PATH.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(SCRIPT_PATH))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, "bare assert forbidden")
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, "float literal forbidden")


class TestMonotonicRegistries(unittest.TestCase):
    def test_silent_drop_fails_working_tree_and_diff_range(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_fixture_repo(repo)

            # Drop Dao.Core.Alpha (theorem-only retirement entry must NOT exempt whole module!).
            _write_json(
                repo / "wen/atlas/dynamics_catalog.json",
                {
                    "schema_version": "wen-atlas-dynamics-v1",
                    "total_leaf_modules": 2,
                    "modules": [
                        "Dao.Alignment.Quarantined.Old",
                        "Dao.Core.Beta",
                    ],
                },
            )
            _write_json(
                repo / "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json",
                {
                    "schema": "open-mirror-nanoda-module-receipts/v3",
                    "modules": [
                        {"module": "Dao.Core.Beta", "status": "VERIFIED"},
                    ],
                },
            )

            wt_res = cmr.check_monotonic_registries(repo)
            self.assertFalse(wt_res["ok"])
            self.assertEqual(
                wt_res["registries"]["dynamics_catalog"]["silent_drops"],
                ["Dao.Core.Alpha"],
            )
            self.assertEqual(
                wt_res["registries"]["strict_module_receipts"]["silent_drops"],
                ["Dao.Core.Alpha"],
            )

            _git(repo, "add", "-A")
            _git(repo, "commit", "-m", "silent drop")
            head = _git(repo, "rev-parse", "HEAD")

            diff_res = cmr.check_monotonic_registries(repo, diff_range=f"{base}..{head}")
            self.assertFalse(diff_res["ok"])
            self.assertIn("dynamics_catalog_silent_drop:Dao.Core.Alpha", diff_res["errors"])
            self.assertIn("strict_module_receipts_silent_drop:Dao.Core.Alpha", diff_res["errors"])

    def test_deleted_file_or_retired_or_quarantined_passes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_fixture_repo(repo)

            # Delete Alpha.lean, retire Beta.lean in lean_retired.json, drop Quarantined.Old.
            (repo / "formal/Dao/Core/Alpha.lean").unlink()
            _write_json(
                repo / "history/archaeology/data/lean_retired.json",
                {
                    "section": "lean_retired",
                    "items": [
                        {"id": "RET-BETA", "former_path": "formal/Dao/Core/Beta.lean"},
                    ],
                },
            )
            _write_json(
                repo / "wen/atlas/dynamics_catalog.json",
                {
                    "schema_version": "wen-atlas-dynamics-v1",
                    "total_leaf_modules": 0,
                    "modules": [],
                },
            )
            _write_json(
                repo / "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json",
                {
                    "schema": "open-mirror-nanoda-module-receipts/v3",
                    "modules": [],
                },
            )

            _git(repo, "add", "-A")
            _git(repo, "commit", "-m", "allowed drops")
            head = _git(repo, "rev-parse", "HEAD")

            res = cmr.check_monotonic_registries(repo, diff_range=f"{base}..{head}")
            self.assertTrue(res["ok"], res["errors"])
            reasons = {
                item["module"]: item["reason"]
                for item in res["registries"]["dynamics_catalog"]["allowed_drops"]
            }
            self.assertEqual(reasons["Dao.Core.Alpha"], "lean_file_deleted")
            self.assertEqual(reasons["Dao.Core.Beta"], "retired_in_ledger")
            self.assertEqual(reasons["Dao.Alignment.Quarantined.Old"], "quarantined")

    def test_total_leaf_modules_mismatch_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_fixture_repo(repo)

            _write_json(
                repo / "wen/atlas/dynamics_catalog.json",
                {
                    "schema_version": "wen-atlas-dynamics-v1",
                    "total_leaf_modules": 99,
                    "modules": [
                        "Dao.Alignment.Quarantined.Old",
                        "Dao.Core.Alpha",
                        "Dao.Core.Beta",
                    ],
                },
            )
            res = cmr.check_monotonic_registries(repo)
            self.assertFalse(res["ok"])
            self.assertTrue(
                any(e.startswith("dynamics_catalog_total_leaf_mismatch:") for e in res["errors"])
            )

            # Bool must not pass as int.
            _write_json(
                repo / "wen/atlas/dynamics_catalog.json",
                {
                    "schema_version": "wen-atlas-dynamics-v1",
                    "total_leaf_modules": True,
                    "modules": ["Dao.Core.Alpha"],
                },
            )
            res_bool = cmr.check_monotonic_registries(repo)
            self.assertFalse(res_bool["ok"])
            self.assertTrue(
                any(e.startswith("dynamics_catalog_total_leaf_mismatch:") for e in res_bool["errors"])
            )

    def test_non_touch_diff_passes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_fixture_repo(repo)
            (repo / "README.md").write_text("updated\n", encoding="utf-8")
            _git(repo, "add", "README.md")
            _git(repo, "commit", "-m", "readme only")
            head = _git(repo, "rev-parse", "HEAD")

            res = cmr.check_monotonic_registries(repo, diff_range=f"{base}..{head}")
            self.assertTrue(res["ok"], res["errors"])
            self.assertEqual(res["errors"], [])

            rc = cmr.main(["--repo-root", str(repo), "--diff-range", f"{base}..{head}", "--json"])
            self.assertEqual(rc, 0)


if __name__ == "__main__":
    unittest.main()
