"""Focused unit tests for `[policy].retained_audited_modules` in `check_architecture.py`.

Safe under `python3 -B -O -m unittest`: zero bare `assert` statements, zero floats.
"""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import tempfile
import tomllib
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parents[1]
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_architecture as ca  # noqa: E402


EXPECTED_RETAINED = (
    "Dao.Alignment.Bridges.Mechanistic",
    "Dao.Alignment.Theory.CompoundingLockIn",
    "Dao.Alignment.Theory.GenesisSeamBridge",
    "Dao.Alignment.Theory.LocalPairing",
    "Dao.Alignment.Theory.OpenProbeWall",
    "Dao.Alignment.Theory.PlatformReturn",
    "Dao.Alignment.Theory.PlatformReturnDynamics",
    "Dao.Alignment.Theory.StockUnitBridge",
    "Dao.Alignment.Theory.TrayFeedback",
    "Dao.Core.Structure.ChoiceAfterExtension",
    "Dao.Core.Structure.MacroUnit",
)


class TestRetainedAuditedModules(unittest.TestCase):
    def test_ast_zero_floats_and_zero_bare_asserts(self) -> None:
        source = Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(source, filename=__file__)
        for node in ast.walk(tree):
            self.assertFalse(isinstance(node, ast.Assert))
            if isinstance(node, ast.Constant):
                self.assertFalse(isinstance(node.value, float))

    def test_real_repo_retained_list_and_policy_parity(self) -> None:
        layers_path = REPO_ROOT / "formal" / "layers.toml"
        with layers_path.open("rb") as fh:
            layers = tomllib.load(fh)
        retained = layers.get("policy", {}).get("retained_audited_modules")
        self.assertEqual(retained, list(EXPECTED_RETAINED))

        disk_rank_mods = {
            mod: f"formal/{mod.replace('.', '/')}.lean"
            for mod in EXPECTED_RETAINED
        }
        errors: list[str] = []
        ca.check_retained_audited_modules(
            REPO_ROOT / "formal", layers, disk_rank_mods, errors
        )
        self.assertEqual(errors, [])

        # Confirm PolicySpec parity with Axioms.lean is untouched by the new key.
        expected_policy = ca.render_policy_spec(layers)
        parity_errors: list[str] = []
        ca.check_policy_spec(
            REPO_ROOT / "formal" / "Dao" / "Test" / "Axioms.lean",
            expected_policy,
            parity_errors,
        )
        self.assertEqual(parity_errors, [])

    def test_missing_file_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            formal_dir = Path(tmp) / "formal"
            formal_dir.mkdir(parents=True)
            layers = {"policy": {"retained_audited_modules": ["Dao.Alignment.Theory.Foo"]}}
            errors: list[str] = []
            ca.check_retained_audited_modules(formal_dir, layers, {}, errors)
            self.assertTrue(any("missing on disk" in e for e in errors), errors)
            self.assertTrue(any("not an active rank module" in e for e in errors), errors)

    def test_quarantined_entry_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            formal_dir = Path(tmp) / "formal"
            mod_file = formal_dir / "Dao" / "Alignment" / "Theory" / "Foo.lean"
            mod_file.parent.mkdir(parents=True)
            mod_file.write_text("-- stub\n", encoding="utf-8")
            layers = {
                "policy": {
                    "retained_audited_modules": ["Dao.Alignment.Theory.Foo"],
                    "quarantined_modules": ["Dao.Alignment.Theory.Foo"],
                }
            }
            errors: list[str] = []
            ca.check_retained_audited_modules(
                formal_dir,
                layers,
                {"Dao.Alignment.Theory.Foo": "formal/Dao/Alignment/Theory/Foo.lean"},
                errors,
            )
            self.assertTrue(any("quarantined_modules" in e for e in errors), errors)

    def test_duplicate_and_invalid_entries_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            formal_dir = Path(tmp) / "formal"
            mod_file = formal_dir / "Dao" / "Core" / "Structure" / "Bar.lean"
            mod_file.parent.mkdir(parents=True)
            mod_file.write_text("-- stub\n", encoding="utf-8")
            layers = {
                "policy": {
                    "retained_audited_modules": [
                        "Dao.Core.Structure.Bar",
                        "Dao.Core.Structure.Bar",
                        "Other.Namespace.Baz",
                        "Dao..Bad",
                        "Dao/Slash",
                    ]
                }
            }
            errors: list[str] = []
            ca.check_retained_audited_modules(
                formal_dir,
                layers,
                {"Dao.Core.Structure.Bar": "formal/Dao/Core/Structure/Bar.lean"},
                errors,
            )
            self.assertTrue(any("duplicate entry 'Dao.Core.Structure.Bar'" in e for e in errors), errors)
            self.assertTrue(any("Other.Namespace.Baz" in e for e in errors), errors)
            self.assertTrue(any("Dao..Bad" in e for e in errors), errors)
            self.assertTrue(any("Dao/Slash" in e for e in errors), errors)

    def test_non_list_policy_value_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            layers = {"policy": {"retained_audited_modules": "Dao.Core.Structure.Bar"}}
            errors: list[str] = []
            ca.check_retained_audited_modules(Path(tmp), layers, {}, errors)
            self.assertTrue(any("must be a list of strings" in e for e in errors), errors)

    def test_absent_key_is_noop(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            errors: list[str] = []
            ca.check_retained_audited_modules(Path(tmp), {"policy": {}}, {}, errors)
            self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
