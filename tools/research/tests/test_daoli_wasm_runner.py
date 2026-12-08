"""Plan/filtering tests for `daoli-wasm/tests/run_all.mjs` incremental runner."""

from __future__ import annotations

import json
import subprocess
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
RUNNER = REPO_ROOT / "daoli-wasm" / "tests" / "run_all.mjs"


class DaoliWasmRunnerTests(unittest.TestCase):
    def _plan(self, *args: str) -> dict:
        proc = subprocess.run(
            ["node", str(RUNNER), "--plan", *args],
            cwd=str(REPO_ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        self.assertEqual(proc.returncode, 0, msg=f"stderr={proc.stderr}\nstdout={proc.stdout}")
        return json.loads(proc.stdout)

    def test_default_plan_includes_all_stages_and_wasms(self) -> None:
        plan = self._plan()
        self.assertEqual(plan["mode"], "full")
        self.assertEqual(len(plan["wasm_targets"]), 6)
        self.assertEqual(len(plan["cargo_test_crates"]), 14)
        for s in ("1", "2", "2b", "3", "4", "19", "21", "21b"):
            self.assertIn(s, plan["selected_stages"])

    def test_only_cgg_selects_only_cgg_crates_and_stages(self) -> None:
        plan = self._plan("--only", "cgg")
        self.assertEqual(plan["cargo_test_crates"], ["daoli-cgg", "daoli-cgg-wasm"])
        self.assertEqual(plan["wasm_targets"], ["daoli_cgg_wasm"])
        self.assertEqual(plan["selected_stages"], ["1", "2", "2b", "21", "21b", "22"])

    def test_inner_tier_skips_slow_lean_and_hygiene_stages(self) -> None:
        plan = self._plan("--tier", "inner")
        for skipped in ("4", "6", "11", "13", "15", "16", "19"):
            self.assertNotIn(skipped, plan["selected_stages"])
            self.assertIn(skipped, plan["skipped_stages"])
        for kept in ("1", "2", "2b", "3", "8", "12", "14", "21", "21b"):
            self.assertIn(kept, plan["selected_stages"])

    def test_changed_files_cgg_only_vs_smt_transitive_vs_unrelated(self) -> None:
        cgg_plan = self._plan("--changed-files", "daoli-wasm/cgg/daoli-cgg/src/lib.rs")
        self.assertEqual(cgg_plan["cargo_test_crates"], ["daoli-cgg", "daoli-cgg-wasm"])
        self.assertEqual(cgg_plan["wasm_targets"], ["daoli_cgg_wasm"])
        self.assertEqual(cgg_plan["selected_stages"], ["1", "2", "2b", "21", "21b", "22"])

        smt_plan = self._plan("--changed-files", "daoli-wasm/crates/daoli-smt/src/lib.rs")
        self.assertEqual(
            smt_plan["cargo_test_crates"],
            ["daoli-smt", "daoli-smt-wasm", "daoli-cgg", "daoli-cgg-wasm"],
        )
        self.assertEqual(smt_plan["wasm_targets"], ["daoli_smt_wasm", "daoli_cgg_wasm"])
        self.assertEqual(smt_plan["selected_stages"], ["1", "2", "2b", "14", "15", "21", "21b", "22"])

        docs_plan = self._plan("--changed-files", "papers/README.md")
        self.assertEqual(docs_plan["selected_stages"], [])
        self.assertEqual(docs_plan["wasm_targets"], [])
        self.assertEqual(docs_plan["cargo_test_crates"], [])


if __name__ == "__main__":
    unittest.main()
