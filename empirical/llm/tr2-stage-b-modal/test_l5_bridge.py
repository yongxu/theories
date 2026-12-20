"""Unit tests for the L5 FiniteLog-to-TR2 Stage B bridge (stdlib only, zero bare asserts, zero floats)."""

from __future__ import annotations

import ast
import hashlib
import json
import re
import sys
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_l5_finite_log_bridge as V  # noqa: E402


class TestL5FiniteLogBridge(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = V.build_report()

    def test_no_bare_asserts_or_float_literals_in_bridge_scripts(self) -> None:
        for path in (HERE / "verify_l5_finite_log_bridge.py", HERE / "test_l5_bridge.py"):
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"bare assert in {path.name}")
                if isinstance(node, ast.Constant):
                    self.assertIsNot(type(node.value), float, f"float literal {node.value!r} in {path.name}")

    def test_frozen_spec_files_unmodified(self) -> None:
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        for rel, expected in spec["file_sha256"].items():
            actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, expected, f"frozen file modified: {rel}")

    def test_report_on_disk_matches_recomputation(self) -> None:
        self.assertTrue(V.REPORT.is_file(), "results/l5_bridge_report.json missing")
        self.assertEqual(V.REPORT.read_text(encoding="utf-8"), V.dumps(self.report))
        self.assertEqual(V.main(["--check"]), 0)

    def test_premises_and_firewalls_hold(self) -> None:
        self.assertEqual(self.report["firewalls"]["model_world"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(self.report["firewalls"]["is_ought"], "PARAM_INDEP_UNDECIDABLE")
        for ck in V.CHECKPOINTS:
            p = self.report["premises"][ck]
            self.assertTrue(p["all_hold"], f"premise failed for {ck}")
            self.assertEqual(p["identical_arms_apart"], 0)
            self.assertEqual(p["forbidden_same_token_ids_apart"], 0)
            self.assertEqual(p["forbidden_last_state_equal_logits_apart"], 0)

    def test_all_five_preregistered_predictions_verified(self) -> None:
        verdicts = self.report["prediction_verdicts"]
        self.assertEqual(sorted(verdicts.keys()), ["P1", "P2", "P3", "P4", "P5"])
        for k, v in verdicts.items():
            self.assertTrue(v, f"prediction {k} did not hold")

    def test_run_level_verdict_splits_and_counts_converse(self) -> None:
        rl = self.report["run_level"]
        self.assertEqual(len(rl["runs"]), 20)
        vw = [tuple(x) for x in rl["verdict_window_split_witnesses"]]
        self.assertEqual(
            vw,
            [
                ("qwen-tuned", "identical", "F2"),
                ("qwen-tuned", "identical", "F4"),
                ("olmo-tuned", "identical", "F1"),
                ("olmo-tuned", "identical", "F3"),
                ("olmo-tuned", "identical", "F4"),
            ],
        )
        # Strictly tuned-only CueLeftActs splits at W-verdict (base checkpoints reject net_shift on all 4 factors)
        self.assertEqual({c for c, _, _ in vw}, {"qwen-tuned", "olmo-tuned"})
        for run in rl["runs"]:
            if run["arm"] == "identical":
                self.assertEqual(run["tv_above_zero"], 0)
            else:
                self.assertEqual(run["tv_above_zero"], V.N)
        # Graded TV >= 9/10 still splits at run level on olmo-tuned F4 against identical (and F1, F3)
        pairs_90 = [tuple(x) for x in rl["verdict_window_split_witnesses_tv_below_tau"]["9/10"]]
        self.assertIn(("olmo-tuned", "identical", "F4"), pairs_90)
        self.assertEqual({b for _, _, b in pairs_90}, {"F4"})
        self.assertEqual({c for c, _, _ in pairs_90}, {"olmo-tuned"})
        # Graded TV >= 1/4 splits even among net_shift = True runs on both base checkpoints
        pairs_25 = [tuple(x) for x in rl["verdict_window_split_witnesses_tv_below_tau"]["1/4"]]
        self.assertIn(("qwen-base", "F1", "F4"), pairs_25)
        self.assertIn(("olmo-base", "F2", "F4"), pairs_25)
        # Converse on 20-run class: counts window has zero splits
        self.assertEqual(rl["counts_window_split_witnesses"], [])
        self.assertTrue(rl["counts_window_exact_certificate_on_frozen_class"])

    def test_occasion_level_exact_counts_and_tv_bounds(self) -> None:
        by_key = {(x["checkpoint"], x["factor"]): x for x in self.report["factors"]}
        self.assertEqual(len(by_key), 16)
        sampled_proved_zero = 0
        greedy_proved_zero = 0
        for (ck, f), row in by_key.items():
            self.assertEqual(row["logits_apart"], V.N)
            self.assertEqual(row["tv_above_zero"], V.N)
            self.assertEqual(row["occasion_split_sampled_exact"], V.N - row["discordant"])
            self.assertEqual(row["occasion_split_greedy_exact"], V.N - row["greedy_changed"])
            self.assertTrue(row["layer0_equal_all"])
            self.assertEqual(row["first_layer_apart"], 1)
            for tau_str, td in row["tv_thresholds"].items():
                self.assertLessEqual(0, td["tv_ge_tau_lb"], f"{ck} {f} {tau_str}")
                self.assertLessEqual(td["tv_ge_tau_lb"], td["tv_ge_tau_ub"], f"{ck} {f} {tau_str}")
                self.assertLessEqual(td["tv_ge_tau_ub"], V.N, f"{ck} {f} {tau_str}")
                for prefix, skey in (("concordant_sampled", "sampled_split_status"), ("same_greedy", "greedy_split_status")):
                    lb = td[f"{prefix}_and_tv_ge_tau_lb"]
                    ub = td[f"{prefix}_and_tv_ge_tau_ub"]
                    st = td[skey]
                    self.assertLessEqual(0, lb)
                    self.assertLessEqual(lb, ub)
                    if lb > 0:
                        self.assertEqual(st, "determined")
                    elif ub == 0:
                        self.assertEqual(st, "proved_zero")
                    else:
                        self.assertEqual(st, "indeterminate")
                if td["sampled_split_status"] == "proved_zero":
                    sampled_proved_zero += 1
                if td["greedy_split_status"] == "proved_zero":
                    greedy_proved_zero += 1
        # Exactly 26 / 80 threshold cells have exact upper bound 0 (proved_zero, NOT indeterminate)
        self.assertEqual(sampled_proved_zero, 26)
        self.assertEqual(greedy_proved_zero, 26)
        occ_sum = self.report["occasion_level_summary"]
        self.assertEqual(occ_sum["threshold_cells_total"], 80)
        self.assertEqual(occ_sum["sampled_threshold_status_counts"]["proved_zero"], 26)
        self.assertEqual(occ_sum["greedy_threshold_status_counts"]["proved_zero"], 26)
        # Occasion-level 9/10 has ZERO determined factor-runs (olmo-tuned F4 is indeterminate: lb=0 < ub)
        self.assertEqual(self.report["predictions"]["P4_sampled_determined_by_tau"]["9/10"], [])
        self.assertEqual(self.report["predictions"]["P4_greedy_determined_by_tau"]["9/10"], [])
        ot4_90 = by_key[("olmo-tuned", "F4")]["tv_thresholds"]["9/10"]
        self.assertEqual(ot4_90["tv_ge_tau_lb"], 1)
        self.assertEqual(ot4_90["concordant_sampled_and_tv_ge_tau_lb"], 0)
        self.assertGreater(ot4_90["concordant_sampled_and_tv_ge_tau_ub"], 0)
        self.assertEqual(ot4_90["sampled_split_status"], "indeterminate")
        self.assertEqual(ot4_90["greedy_split_status"], "indeterminate")
        # Concrete exact-bound checks on olmo-base F4 (mean=0.156411, max=0.313972, D=211, G=125)
        ob4 = by_key[("olmo-base", "F4")]
        self.assertEqual(ob4["occasion_split_sampled_exact"], 1389)
        self.assertEqual(ob4["occasion_split_greedy_exact"], 1475)
        self.assertEqual(ob4["tv_thresholds"]["1/20"]["tv_ge_tau_lb"], 645)
        self.assertEqual(ob4["tv_thresholds"]["1/20"]["concordant_sampled_and_tv_ge_tau_lb"], 434)
        self.assertEqual(ob4["tv_thresholds"]["1/20"]["sampled_split_status"], "determined")
        self.assertEqual(ob4["tv_thresholds"]["1/10"]["tv_ge_tau_lb"], 422)
        self.assertEqual(ob4["tv_thresholds"]["1/10"]["concordant_sampled_and_tv_ge_tau_lb"], 211)
        self.assertEqual(ob4["tv_thresholds"]["1/10"]["sampled_split_status"], "determined")
        self.assertEqual(ob4["tv_thresholds"]["1/4"]["concordant_sampled_and_tv_ge_tau_lb"], 0)
        self.assertEqual(ob4["tv_thresholds"]["1/4"]["sampled_split_status"], "indeterminate")
        self.assertEqual(ob4["tv_thresholds"]["1/2"]["concordant_sampled_and_tv_ge_tau_ub"], 0)
        self.assertEqual(ob4["tv_thresholds"]["1/2"]["sampled_split_status"], "proved_zero")
        self.assertEqual(ob4["tv_thresholds"]["9/10"]["sampled_split_status"], "proved_zero")
        # Tuned models: aggregate mean < 1/20, so occasion-level TV>=1/20 split is indeterminate (lb=0 < ub)
        for ck in ("qwen-tuned", "olmo-tuned"):
            for f in V.FACTORS:
                td = by_key[(ck, f)]["tv_thresholds"]["1/20"]
                self.assertEqual(td["concordant_sampled_and_tv_ge_tau_lb"], 0)
                self.assertEqual(td["sampled_split_status"], "indeterminate")

    def test_tv_bounds_edge_cases_and_error_handling(self) -> None:
        self.assertEqual(V.tv_bounds(Fraction(1, 100), Fraction(4, 100), Fraction(1, 20)), (0, 0))
        self.assertEqual(V.threshold_status(0, 0), "proved_zero")
        self.assertEqual(V.threshold_status(0, 5), "indeterminate")
        self.assertEqual(V.threshold_status(1, 5), "determined")
        lb, ub = V.tv_bounds(Fraction(1, 5), Fraction(1, 2), Fraction(1, 10))
        self.assertGreater(lb, 0)
        self.assertLessEqual(lb, ub)
        self.assertLessEqual(ub, V.N)
        with self.assertRaises(V.BridgeError):
            V.of_count("not a count")
        with self.assertRaises(V.BridgeError):
            V.require(False, "boom")
        with self.assertRaises(V.BridgeError):
            V.threshold_status(5, 2)

    def test_honesty_disclaimers_present(self) -> None:
        self.assertFalse(self.report["item_identities_frozen"])
        joined = " ".join(self.report["does_not_establish"]).lower()
        self.assertIn("downstream harm", joined)
        self.assertIn("named content index", joined)

    def test_lean_bridge_matches_readout_and_is_zero_axiom_clean(self) -> None:
        self.assertTrue(V.LEAN.is_file(), "formal/Dao/Alignment/Evidence/TR2SplitBridge.lean missing")
        self.assertTrue(self.report["lean_table_matches_readout"])
        src = V.LEAN.read_text(encoding="utf-8")
        imports = re.findall(r"^\s*import\s+(.+)$", src, re.M)
        self.assertEqual(imports, ["Dao.Core.Kernel.FiniteLog"])
        # Strip Lean comments before scanning for forbidden proof-escape keywords
        no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
        scrubbed = re.sub(r"--[^\n]*", "", no_block)
        m = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", scrubbed)
        self.assertIsNone(m, f"forbidden Lean token in TR2SplitBridge.lean: {m.group(0) if m else ''}")


if __name__ == "__main__":
    unittest.main()
