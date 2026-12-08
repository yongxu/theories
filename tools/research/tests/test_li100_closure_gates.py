"""Permanent anti-regression gates for LI100 (`理 ⊢` 100% formal closure).

Pure Python stdlib, `-B -O`-safe (zero bare `assert`, zero literal home paths).
"""
from __future__ import annotations

import ast
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[3]
CORE_RECEIPT = ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json"
MANIFEST_PATH = ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json"
LIVING_LENSES_JSON = ROOT / "theories/becoming/results/data/living-lenses.json"
CONNECTIVITY_SCRIPT = ROOT / "_process/research/2026-10-05-generative-foundation-review/root-foundation/THEOREM-CONNECTIVITY.py"
CONNECTIVITY_JSON = ROOT / "_process/research/2026-10-05-generative-foundation-review/root-foundation/THEOREM-CONNECTIVITY.json"
DECIDABILITY_SCRIPT = ROOT / "_process/research/2026-10-05-generative-foundation-review/root-foundation/DECIDABILITY-INVENTORY.py"
FREEZE_SCRIPT = ROOT / "tools/research/check_foundation_freeze.py"
HOME_NEEDLE = "/" + "Users" + "/"


def _load_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


class Li100ClosureGatesTests(unittest.TestCase):
    def test_connectivity_zero_unclassified_stale_and_bad_instances(self) -> None:
        tc = _load_json(CONNECTIVITY_JSON)
        bv = _load_json(CORE_RECEIPT)
        self.assertEqual(tc.get("apart_roots_unclassified"), [])
        self.assertEqual(tc.get("register_entries_not_apart_roots"), [])
        rec_inst = tc.get("recorded_instances") or {}
        self.assertEqual(rec_inst.get("register entries naming what the run lacks"), [])
        self.assertTrue(tc.get("sources_match_commit"))
        self.assertEqual(tc.get("core_receipt_at_commit"), bv.get("utc"))
        if os.environ.get("EXACT_LEAN") != "0":
            proc = subprocess.run(
                [sys.executable, "-B", "-O", str(CONNECTIVITY_SCRIPT), "--check"],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_decidability_inventory_zero_unmapped(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(DECIDABILITY_SCRIPT), "--check"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("unmapped_yet=0", proc.stdout)
        self.assertIn("unmapped_defs=0", proc.stdout)

    def test_living_lenses_zero_duplicate_primitives(self) -> None:
        snap = _load_json(LIVING_LENSES_JSON)
        dups = snap.get("duplicate_primitives") or {}
        expected = {"FiberSplit": 0, "ParamIndep": 0, "FinitePrefix": 0}
        self.assertEqual(dups.get("baseline"), expected)
        self.assertEqual(dups.get("observed"), expected)
        self.assertEqual(snap.get("unmapped_yet_modules"), [])

    def test_periphery_manifest_zero_bridges_legacy(self) -> None:
        manifest = _load_json(MANIFEST_PATH)
        legacy = [
            m.get("module")
            for m in manifest.get("modules", [])
            if m.get("layer") == "bridges-legacy"
        ]
        self.assertEqual(legacy, [])

    def test_core_receipt_zero_market_names_and_unnamed_instances(self) -> None:
        bv = _load_json(CORE_RECEIPT)
        self.assertEqual(bv.get("status"), "passed")
        self.assertIs(bv.get("core_compiles_from_prelude"), True)
        self.assertEqual(bv.get("market_names"), {})
        unnamed = {
            mod: info.get("unnamed_instance_lines", [])
            for mod, info in (bv.get("not_audited_by_name") or {}).items()
            if info.get("unnamed_instance_lines")
        }
        self.assertEqual(unnamed, {})

    def test_foundation_freeze_strict_post_surgery_ok(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(FREEZE_SCRIPT), "--strict-post-surgery"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertTrue(payload.get("ok"))
        self.assertEqual((payload.get("tier_a_core") or {}).get("nonempty_authored_axioms_count"), 0)

    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        py_path = Path(__file__).resolve()
        src = py_path.read_text(encoding="utf-8")
        self.assertNotIn(HOME_NEEDLE, src, py_path.name)
        tree = ast.parse(src, filename=str(py_path))
        bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(bare_asserts, [], py_path.name)


if __name__ == "__main__":
    unittest.main()
