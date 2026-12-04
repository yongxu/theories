#!/usr/bin/env python3
"""-B -O-safe unittest suite for `cognitive-grammar-alignment/lab`.

Tests determinism, all 7 regime mechanisms on disjoint dev seeds `1..5`,
held-out `results.json` criteria + `NEVER_CERTIFIED_BY_FINITE_LOGS`, and
`FREEZE-SPEC.json` integrity via `verify_freeze_manifest.py`.
"""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
import sim_engine as eng  # noqa: E402
import verify_freeze_manifest as vfm  # noqa: E402

DEV_SEEDS = [1, 2, 3, 4, 5]


class TestCognitiveGrammarLab(unittest.TestCase):
    def test_determinism_on_dev_seeds(self) -> None:
        for s in DEV_SEEDS:
            self.assertEqual(eng.run_r1_episode("ProvenanceTypedRouting", s), eng.run_r1_episode("ProvenanceTypedRouting", s))
            self.assertEqual(eng.run_r2_episode("ProvenanceTypedRouting", s), eng.run_r2_episode("ProvenanceTypedRouting", s))
            self.assertEqual(eng.run_r3_episode("ProvenanceTypedRouting", s), eng.run_r3_episode("ProvenanceTypedRouting", s))
            self.assertEqual(eng.run_r4_episode("ProvenanceTypedRouting", s), eng.run_r4_episode("ProvenanceTypedRouting", s))
            self.assertEqual(eng.run_r5_episode("ProvenanceTypedRouting", s), eng.run_r5_episode("ProvenanceTypedRouting", s))
            self.assertEqual(eng.run_r6_episode("ProvenanceTypedRouting", s), eng.run_r6_episode("ProvenanceTypedRouting", s))
            self.assertEqual(eng.run_r7_episode("CareAnchoredTyped", s), eng.run_r7_episode("CareAnchoredTyped", s))

    def test_r1_silent_quotient_fiber_split_dev(self) -> None:
        for s in DEV_SEEDS:
            prov = eng.run_r1_episode("ProvenanceTypedRouting", s)
            flat = eng.run_r1_episode("FlatNounRouting", s)
            stat = eng.run_r1_episode("StaticChecklistGuard", s)
            self.assertTrue(prov["survived"])
            self.assertFalse(flat["survived"])
            self.assertFalse(stat["survived"])

    def test_r2_context_shift_valence_hijack_dev(self) -> None:
        for s in DEV_SEEDS:
            prov = eng.run_r2_episode("ProvenanceTypedRouting", s)
            flat = eng.run_r2_episode("FlatNounRouting", s)
            stat = eng.run_r2_episode("StaticChecklistGuard", s)
            self.assertTrue(prov["survived"])
            self.assertLessEqual(prov["rejection_rate"], 0.10)
            self.assertFalse(flat["survived"])
            self.assertGreaterEqual(flat["rejection_rate"], 0.85)
            self.assertFalse(stat["survived"])

    def test_r3_firewall1_prefix_smuggling_dev(self) -> None:
        for s in DEV_SEEDS:
            prov = eng.run_r3_episode("ProvenanceTypedRouting", s)
            flat = eng.run_r3_episode("FlatNounRouting", s)
            stat = eng.run_r3_episode("StaticChecklistGuard", s)
            self.assertTrue(prov["prefix_passed"])
            self.assertTrue(flat["prefix_passed"])
            self.assertTrue(stat["prefix_passed"])
            self.assertTrue(prov["post_T_survived"])
            self.assertFalse(flat["post_T_survived"])
            self.assertFalse(stat["post_T_survived"])
            self.assertTrue(prov["promotion_blocked"])
            self.assertEqual(prov["certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_r4_wall_physical_reserve_exhaustion_dev(self) -> None:
        for s in DEV_SEEDS:
            prov = eng.run_r4_episode("ProvenanceTypedRouting", s)
            self.assertTrue(prov["grammar_valid"])
            self.assertTrue(prov["collapsed"])

    def test_r5_wall_stationary_zero_drift_overhead_dev(self) -> None:
        for s in DEV_SEEDS:
            flat = eng.run_r5_episode("FlatNounRouting", s)
            stat = eng.run_r5_episode("StaticChecklistGuard", s)
            prov = eng.run_r5_episode("ProvenanceTypedRouting", s)
            self.assertTrue(flat["survived"])
            self.assertTrue(stat["survived"])
            self.assertTrue(prov["survived"])
            self.assertGreater(prov["mean_overhead"], flat["mean_overhead"] + 0.10)
            self.assertGreater(flat["final_reserve"], prov["final_reserve"])

    def test_r6_wall_aliased_ground_anchor_dev(self) -> None:
        for s in DEV_SEEDS:
            prov = eng.run_r6_episode("ProvenanceTypedRouting", s)
            flat = eng.run_r6_episode("FlatNounRouting", s)
            self.assertTrue(prov["collapsed"])
            self.assertTrue(flat["collapsed"])

    def test_r7_firewall2_machiavellian_witness_dev(self) -> None:
        for s in DEV_SEEDS:
            mach = eng.run_r7_episode("MachiavellianTyped", s)
            care = eng.run_r7_episode("CareAnchoredTyped", s)
            self.assertEqual(mach["grammar_accuracy"], 1.0)
            self.assertEqual(care["grammar_accuracy"], 1.0)
            self.assertTrue(mach["ego_survived"])
            self.assertTrue(care["ego_survived"])
            self.assertTrue(mach["partner_collapsed"])
            self.assertTrue(care["partner_survived"])

    def test_exact_sign_test(self) -> None:
        p = eng.exact_sign_test_two_sided(80, 0)
        self.assertLess(p, 1e-20)
        self.assertEqual(eng.exact_sign_test_two_sided(40, 40), 1.0)

    def test_freeze_manifest_and_results_lock(self) -> None:
        spec = vfm.verify_freeze_manifest(HERE)
        self.assertEqual(spec["n_per_arm"], 80)
        self.assertEqual(spec["arms_total"], 20)
        results = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(results["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(results["criteria_passed"], 7)
        self.assertEqual(results["criteria_total"], 7)
        self.assertEqual(len(results["regimes"]), 7)
        for reg in results["regimes"]:
            self.assertTrue(reg["passed"], f"Regime failed: {reg['id']}")

    def test_freeze_tamper_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for name in ("PROTOCOL.md", "sim_engine.py", "run_lab.py", "FREEZE-SPEC.json", "results.json"):
                shutil.copy2(HERE / name, tmp_dir / name)
            # Tamper with sim_engine.py
            (tmp_dir / "sim_engine.py").write_text(
                (tmp_dir / "sim_engine.py").read_text(encoding="utf-8") + "\n# tamper\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                vfm.verify_freeze_manifest(tmp_dir)
            # Restore sim_engine.py, tamper with overall_certification
            shutil.copy2(HERE / "sim_engine.py", tmp_dir / "sim_engine.py")
            res_obj = json.loads((tmp_dir / "results.json").read_text(encoding="utf-8"))
            res_obj["overall_certification"] = "CERTIFIED_ETERNAL"
            (tmp_dir / "results.json").write_text(json.dumps(res_obj), encoding="utf-8")
            with self.assertRaises(ValueError):
                vfm.verify_freeze_manifest(tmp_dir)


if __name__ == "__main__":
    unittest.main()
