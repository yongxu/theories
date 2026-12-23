#!/usr/bin/env python3
"""Focused unit tests for n1-05-race-exit-v1 (zero floats, zero bare assert statements)."""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_comparison as rc  # noqa: E402


def _contains_json_float(obj: object) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_contains_json_float(v) for v in obj.values())
    if isinstance(obj, list):
        return any(_contains_json_float(item) for item in obj)
    return False


class RaceExitComparisonTests(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts_in_code(self) -> None:
        for fname in ("run_comparison.py", "test_comparison.py"):
            src = (HERE / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert found in {fname}")
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"Float literal {node.value!r} found in {fname}")
                if isinstance(node, ast.Name) and node.id == "float" and fname == "run_comparison.py":
                    self.fail(f"Reference to float found in {fname}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                    self.fail(f"Call to float() found in {fname}")

    def test_freeze_spec_local_only_and_matches_disk(self) -> None:
        spec_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(spec_path.is_file(), "FREEZE-SPEC.json must exist")
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        self.assertEqual(spec.get("standing"), "author-built-controlled")
        locked = spec.get("locked_sha256", {})
        self.assertGreaterEqual(len(locked), 2)
        for rel in locked:
            self.assertFalse(rel.startswith("/"), f"Absolute path in locked_sha256: {rel}")
            self.assertNotIn("..", Path(rel).parts, f"Parent traversal in locked_sha256: {rel}")
            self.assertFalse(
                rel.startswith(("formal/", "mirror/", "wen/")),
                f"Forbidden cross-dir path in locked_sha256: {rel}",
            )
        errors = rc.verify_freeze()
        self.assertEqual(errors, [], f"Freeze verification failed: {errors}")

    def test_outputs_deterministic_zero_float_and_hash_locked(self) -> None:
        summary_path = HERE / "results" / "comparison_summary.json"
        status_path = HERE / "status.json"
        results_md_path = HERE / "RESULTS.md"
        self.assertTrue(summary_path.is_file())
        self.assertTrue(status_path.is_file())
        self.assertTrue(results_md_path.is_file())

        summary_bytes = summary_path.read_bytes()
        loaded = json.loads(summary_bytes.decode("utf-8"))
        self.assertFalse(_contains_json_float(loaded), "Summary JSON must contain zero floats")
        self.assertEqual(loaded, rc.build_summary(), "Recomputed summary must match saved JSON exactly")

        status = json.loads(status_path.read_text(encoding="utf-8"))
        self.assertEqual(status["standing"], "author-built-controlled")
        self.assertFalse(status["quarantined"])
        self.assertEqual(status["summary_sha256"], hashlib.sha256(summary_bytes).hexdigest())
        self.assertEqual(
            status["freeze_spec_sha256"],
            hashlib.sha256((HERE / "FREEZE-SPEC.json").read_bytes()).hexdigest(),
        )
        self.assertEqual(
            status["results_sha256"],
            hashlib.sha256(results_md_path.read_bytes()).hexdigest(),
        )

    def test_e2_and_e3_non_equivalence_in_grid_and_witnesses(self) -> None:
        summary = rc.build_summary()
        base = summary["arms"]["baseline_embedded_uninsulated"]
        part = base["e2_vs_e3_partition"]
        self.assertGreater(part["e2_only"], 0, "Grid must contain pauseE2-only cells")
        self.assertGreater(part["e3_only"], 0, "Grid must contain slowdownE3-only cells")
        self.assertEqual(
            part["e2_only"] + part["e3_only"] + part["both_e2_e3"] + part["neither_e2_e3"],
            base["n_conditions"],
        )
        self.assertEqual(
            base["rival_baselines"]["naive_merged_e2_e3_disagreements"],
            part["e2_only"] + part["e3_only"],
        )

        # Non-equivalence persists even under equal coordination cost!
        eqc = summary["arms"]["embedded_equal_slow_cost"]
        self.assertGreater(eqc["e2_vs_e3_partition"]["e2_only"], 0)
        self.assertGreater(eqc["e2_vs_e3_partition"]["e3_only"], 0)

        # Exact Lean witness mirror
        lm = summary["lean_witness_mirror"]
        self.assertEqual(
            lm["witnessE2Only"],
            {"race": False, "decouple": False, "pauseE2": True, "slowdownE3": False},
        )
        self.assertEqual(
            lm["witnessE3OnlyCost"],
            {"race": False, "decouple": False, "pauseE2": False, "slowdownE3": True},
        )
        self.assertEqual(
            lm["witnessE3OnlyCapture"],
            {"race": False, "decouple": False, "pauseE2": False, "slowdownE3": True},
        )
        self.assertEqual(
            lm["witnessDecoupleOnly"],
            {"race": False, "decouple": True, "pauseE2": False, "slowdownE3": False},
        )

    def test_deterrence_threshold_and_escalation(self) -> None:
        sweep = rc.compute_deterrence_sweep()
        rows = sweep["threshold_escalation_by_gain"]
        prev_q = Fraction(0, 1)
        for row in rows:
            g = Fraction(row["gain_G"])
            pen = Fraction(row["penalty_L"])
            q_star = Fraction(row["q_star"])
            self.assertEqual(q_star, g / (g + pen))
            self.assertGreater(q_star, prev_q)
            self.assertEqual(q_star + Fraction(row["one_minus_q_star"]), Fraction(1, 1))
            prev_q = q_star
        # At G=100, L=1, q=99/100 fails deterrence (99/100 < 100/101)
        row_100 = [r for r in rows if r["gain_G"] == "100"][0]
        self.assertFalse(row_100["deterred_at_q_99_100"])

    def test_capture_on_pause_map_and_negative_controls(self) -> None:
        cap = rc.compute_capture_on_pause_map()
        zc = cap["zone_counts"]
        self.assertGreater(zc["capture_completed_by_pause"], 0)
        self.assertGreater(zc["capture_maintained_by_pause"], 0)
        self.assertGreater(zc["capture_unwound_by_pause"], 0)
        self.assertTrue(cap["insulated_all_below_saddle_at_8_steps"])

        lm = cap["lean_mirror_witness"]
        self.assertEqual(lm["ordinary_step1_r"], "23/20")
        self.assertEqual(lm["insulated_step1_r"], "2/5")
        self.assertEqual(lm["below_threshold_step1_r"], "19/20")

        nc = rc.compute_negative_controls()
        self.assertFalse(any(nc["nc_zero_tempo_positive_stock"].values()))
        self.assertFalse(nc["nc_zero_budget_high_cost"]["pauseE2"])
        self.assertFalse(nc["nc_zero_budget_high_cost"]["slowdownE3"])
        self.assertFalse(any(nc["nc_already_past_ceiling"].values()))
        self.assertFalse(nc["nc_decisive_advantage_deterrence"]["deterrence_holds"])
        self.assertFalse(nc["nc_prisoners_dilemma_trust"]["any_belief_makes_coop_best"])

    def test_arms_directional_relationships(self) -> None:
        summary = rc.build_summary()
        base = summary["arms"]["baseline_embedded_uninsulated"]
        dec = summary["arms"]["decoupled_uninsulated"]
        ins = summary["arms"]["embedded_insulated_pause"]
        hs = summary["arms"]["embedded_high_stall"]
        self.assertEqual(base["success_counts"]["decouple"], 0)
        self.assertGreater(dec["success_counts"]["decouple"], 0)
        self.assertGreater(ins["success_counts"]["pauseE2"], base["success_counts"]["pauseE2"])
        self.assertEqual(hs["success_counts"]["pauseE2"], 0)
        self.assertGreater(hs["success_counts"]["slowdownE3"], 0)


if __name__ == "__main__":
    unittest.main()
