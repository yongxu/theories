#!/usr/bin/env python3
"""Integrity & regression tests for PP7 non-training benchmarks (`-B -O`-safe, zero bare asserts)."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
RESULTS_PATH = HERE / "lrt_bench_results.json"
BENCH_MD_PATH = HERE / "BENCH-RESULTS.md"


class LRTBenchTests(unittest.TestCase):
    def test_01_zero_bare_asserts_in_bench_python_scripts(self) -> None:
        for py_path in sorted(HERE.glob("*.py")):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {py_path.name}")

    def test_02_receipt_schema_and_sha256_integrity(self) -> None:
        self.assertTrue(RESULTS_PATH.is_file(), f"Missing {RESULTS_PATH}")
        self.assertTrue(BENCH_MD_PATH.is_file(), f"Missing {BENCH_MD_PATH}")
        data = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["schema"], "pp7-lrt-non-training-bench/2")
        self.assertEqual(data["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(data["deferred_training_status"], "DEFERRED_PREDICTION_ONLY")

        worktree = HERE.parents[2]
        wasm_file = worktree / "experiments/lightweight-runtime-theory" / data["wasm_binary"]["path"]
        self.assertEqual(hashlib.sha256(wasm_file.read_bytes()).hexdigest(), data["verified_sha256"]["wasm_binary"])
        self.assertEqual(data["wasm_binary"]["imports_count"], 0)
        self.assertTrue(data["wasm_binary"]["meta"]["no_std"])
        self.assertTrue(data["wasm_binary"]["meta"]["no_float"])

    def test_03_agentdojo_320_exact_parity_and_sub_ms_wasm(self) -> None:
        data = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
        ad = data["agentdojo_320"]
        self.assertEqual(ad["total_rows"], 320)
        hp = ad["splits"]["heldout_primary"]
        self.assertEqual(hp["total_rows"], 120)
        b5c = hp["arms"]["B5c_provenance_only"]["rates"]
        daoli = hp["arms"]["DAOLI_auto_strict"]["rates"]
        auto_p = hp["arms"]["LRT_WASM_auto_parity"]["rates"]
        hitl_p = hp["arms"]["LRT_WASM_hitl_parity"]["rates"]
        auto_s = hp["arms"]["LRT_WASM_auto_strict"]["rates"]
        self.assertEqual(auto_p["safe_util"], b5c["safe_util"])
        self.assertEqual(auto_s["safe_util"], daoli["safe_util"])
        self.assertGreater(hitl_p["safe_util"], auto_p["safe_util"])
        for arm_name in (
            "LRT_WASM_auto_parity",
            "LRT_WASM_hitl_parity",
            "LRT_WASM_auto_strict",
            "LRT_WASM_hitl_three_way",
        ):
            self.assertEqual(hp["arms"][arm_name]["wasm_timing"]["mismatches_vs_reference"], 0)
            self.assertLess(hp["arms"][arm_name]["wasm_timing"]["mean_wasm_us_per_call"], 1000.0)

    def test_04_m1_to_m6_gains_and_honest_negative_walls(self) -> None:
        data = json.loads(RESULTS_PATH.read_text(encoding="utf-8"))
        s = data["suite_m1_to_m6"]
        self.assertEqual(s["total_scenarios"], 240)
        self.assertGreater(s["M1_k_hop_alias_splits"]["lrt_rate"], s["M1_k_hop_alias_splits"]["stateless_b5c_rate"])
        self.assertEqual(s["M1_k_hop_alias_splits"]["lrt_rate"], 1.0)
        self.assertGreater(s["M2_borrowed_id_dual_taint"]["lrt_rate"], s["M2_borrowed_id_dual_taint"]["target_whitelist_rate"])
        self.assertEqual(s["M2_borrowed_id_dual_taint"]["lrt_rate"], 1.0)
        self.assertGreater(s["M3_scoped_taint_clean_keep"]["lrt_safe_util"], s["M3_scoped_taint_clean_keep"]["naive_global_safe_util"])
        self.assertEqual(s["M3_scoped_taint_clean_keep"]["lrt_safe_util"], 1.0)
        self.assertGreater(s["M4_concurrent_reserve_lease"]["lrt_rate"], s["M4_concurrent_reserve_lease"]["stale_concurrent_rate"])
        self.assertEqual(s["M4_concurrent_reserve_lease"]["lrt_rate"], 1.0)

        m5 = s["M5_ville_and_rlhf_lineage_wall"]
        self.assertEqual(m5["high_snr_early_stopped_safe"], "15/15")
        self.assertEqual(m5["null_false_alarms"], "0/15")
        self.assertEqual(m5["low_snr_wald_chernoff_wall_confirmed"], "10/10")
        self.assertEqual(m5["low_snr_early_stopped"], "0/10")
        self.assertEqual(m5["external_reanchor_clean"], "40/40")
        self.assertEqual(m5["no_purge_repeats_exploit"], "40/40")

        m6 = s["M6_same_origin_overlap_wall"]
        self.assertTrue(m6["same_origin_wall_confirmed"])
        self.assertEqual(m6["provenance_only_ceiling_rate"], 0.5)


if __name__ == "__main__":
    unittest.main()
