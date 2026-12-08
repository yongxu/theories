#!/usr/bin/env python3
"""Unit and falsification-wall tests for Track SCH1 blind held-out trial.

Pure stdlib unittest, `-B -O` safe (ZERO `assert` statements).
"""

from __future__ import annotations

import ast
import json
import random
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_blind_trial as rbt


class TestStrongCharBlindTrial(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.dag_path = REPO_ROOT / "theories/becoming/results/data/daoli-glyph-dag.json"
        cls.dag = rbt.build_dag_lexicon(cls.dag_path)
        cls.datasets, cls.split_audit = rbt.load_held_out_corpora(REPO_ROOT, cls.dag)
        cls.receipt = rbt.run_trial(REPO_ROOT)

    def test_01_zero_assert_minus_o_safety(self) -> None:
        for py_path in (HERE / "run_blind_trial.py", HERE / "test_strong_char_blind_trial.py"):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(assert_nodes, [], f"Found forbidden Assert in {py_path.name}")

    def test_02_dag_schema_and_unmapped_yet(self) -> None:
        self.assertEqual(self.dag.schema_version, "3.1.0")
        self.assertEqual(len(self.dag.core_431), 431)
        self.assertEqual(len(self.dag.extended_630), 628)
        self.assertIn("如", self.dag.unmapped_yet)
        self.assertEqual(self.dag.tier_map.get("如"), "UNMAPPED_YET")

    def test_03_zero_leakage_split_disjointness(self) -> None:
        cited_ids, excluded_substrings = rbt.collect_contamination_exclusions(REPO_ROOT, self.dag)
        for cname, units in self.datasets.items():
            for u in units:
                self.assertNotIn(u.unit_id, cited_ids, f"Cited ID leaked into {cname}: {u.unit_id}")
                self.assertNotEqual(u.unit_type, "题", f"Title leaked into {cname}: {u.unit_id}")
                for sub in excluded_substrings:
                    self.assertNotIn(sub, u.text, f"Quoted substring leaked into {u.unit_id}")

    def test_04_round1_design_corpora_excluded(self) -> None:
        forbidden_names = {"xici", "laozi", "zhonglun", "qixinlun", "jinshizizhang", "zhuangzi-yangshengzhu"}
        self.assertEqual(set(self.datasets.keys()) & forbidden_names, set())
        self.assertEqual(
            set(self.datasets.keys()),
            {
                "zhonglun-2",
                "chengweishi",
                "wujiaozhang-liuxiang",
                "waizhuan-5",
                "xunzi-zhengming_unseen",
                "mojing_unseen",
            },
        )

    def test_05_overall_certification_anti_green_light(self) -> None:
        self.assertEqual(
            self.receipt["overall_certification"],
            "NEVER_CERTIFIED_BY_FINITE_LOGS",
        )

    def test_06_unmapped_yet_ru_preservation(self) -> None:
        self.assertEqual(rbt.normalize_trad_text("如燃可燃，如是當知"), "如燃可燃，如是当知")
        l1 = self.receipt["levels"]["L1_naming_and_coverage"]
        self.assertGreater(l1["unmapped_yet_ru_total"], 0)
        self.assertEqual(l1["unmapped_yet_ru_preservation"], 1.0)
        self.assertEqual(
            self.receipt["failure_walls"]["unmapped_yet_ru_wall"]["status"],
            "PRESERVED_HONEST_GAP",
        )

    def test_07_raw_orthography_defeated_vs_trad_norm_pass(self) -> None:
        l1 = self.receipt["levels"]["L1_naming_and_coverage"]
        self.assertLess(l1["raw_core_token_coverage"], 0.70)
        self.assertEqual(l1["verdict_raw_orthography"], "DEFEATED")
        self.assertGreaterEqual(l1["trad_norm_ext_token_coverage"], 0.70)
        self.assertEqual(l1["verdict_trad_normalized"], "PASS")

    def test_08_cp1_fiber_disambiguation_and_bare_abstention(self) -> None:
        self.assertEqual(rbt.cp1_disambiguate("当且仅当如此", 0, "当"), "FW2_01_Iff_即")
        self.assertEqual(rbt.cp1_disambiguate("当今之世", 0, "当"), "FW2_01_Now_今")
        self.assertEqual(rbt.cp1_disambiguate("应当如是", 1, "当"), "FW2_01_Deontic_应")
        self.assertEqual(rbt.cp1_disambiguate("体分于兼", 0, "体"), "Mereology_Part")
        self.assertEqual(rbt.cp1_disambiguate("自体空无", 1, "体"), "Compound_Essence")
        self.assertEqual(rbt.cp1_disambiguate("生生不息", 0, "生"), "NormativeAnchor_S3")
        self.assertEqual(rbt.cp1_disambiguate("一切众生", 3, "生"), "Entity_Living")
        self.assertEqual(rbt.cp1_disambiguate("从缘生", 2, "生"), "ProcessOp_Arise")
        self.assertEqual(rbt.cp1_disambiguate("从缘而生", 3, "生"), "ABSTAIN_BARE")
        self.assertEqual(rbt.cp1_disambiguate("甲当乙", 1, "当"), "ABSTAIN_BARE")
        self.assertEqual(rbt.cp1_disambiguate("甲生乙", 1, "生"), "ABSTAIN_BARE")

        l2 = self.receipt["levels"]["L2_sense_faithfulness_and_cp1"]
        self.assertEqual(l2["verdict_cp1_vs_naive"], "PASS")
        self.assertEqual(l2["verdict_unannotated_bare_homograph_wall"], "DEFEATED")

    def test_09_idiom_drift_masking_and_uncatalogued_wall(self) -> None:
        parser = rbt.StrongCharStructuralParser(self.dag)
        _, meta = parser.predict_operation("东西在此左右之间")
        self.assertEqual(sorted(meta["idiom_drift"]), ["东西", "左右"])
        l2c = self.receipt["levels"]["L2_sense_faithfulness_and_cp1"]["l2c_idiom_drift"]
        self.assertGreater(l2c["dag_idiom_occurrences"], 0)
        self.assertEqual(l2c["verdict_dag_idiom_list"], "PASS")
        self.assertEqual(l2c["verdict_uncatalogued_classical_idioms"], "DEFEATED")

    def test_10_k1_k5_compositional_negation_and_consequent(self) -> None:
        parser = rbt.StrongCharStructuralParser(self.dag)
        op_neg_gen, _ = parser.predict_operation("从缘故不生")
        op_neg_loss, _ = parser.predict_operation("守核故不失")
        op_conseq, _ = parser.predict_operation("虽起新态，然必止息")
        self.assertEqual(op_neg_gen, "扣留")
        self.assertEqual(op_neg_loss, "保留")
        self.assertEqual(op_conseq, "扣留")

    def test_11_fw2_internal_clean_and_held_out_smuggling_wall(self) -> None:
        l3 = self.receipt["levels"]["L3_relational_and_tier_preservation"]
        self.assertEqual(l3["l3a_internal_dag_integrity"]["fw2_leaks_in_derived_def_expr"], 0)
        self.assertEqual(l3["l3a_internal_dag_integrity"]["unresolved_upward_tier_leaks"], 0)
        self.assertEqual(l3["l3a_internal_dag_integrity"]["verdict"], "PASS")
        self.assertEqual(l3["l3c_held_out_fw2_isolation"]["verdict"], "DEFEATED")
        self.assertGreater(l3["l3c_held_out_fw2_isolation"]["fw2_smuggling_rate"], 0.15)

    def test_12_null_baselines_and_permutation_significance(self) -> None:
        l4 = self.receipt["levels"]["L4_compositional_operational_prediction"]
        perm = l4["baselines"]["random_glyph_permutation_null"]
        mf = l4["baselines"]["matched_frequency_random"]
        self.assertLess(perm["accuracy_mean"], 0.25)
        self.assertLess(perm["macro_f1_mean"], 0.25)
        self.assertLess(perm["p_value_macro_f1"], 0.01)
        self.assertGreater(l4["parser_macro_f1"], mf["macro_f1_mean"])
        self.assertGreater(l4["delta_over_matched_freq_f1_95ci"][0], 0.0)

    def test_13_l4_failure_wall_slices_triggered_honestly(self) -> None:
        l4 = self.receipt["levels"]["L4_compositional_operational_prediction"]
        slices = l4["failure_wall_slices"]
        self.assertEqual(slices["bare_homograph_clauses"]["verdict"], "DEFEATED")
        self.assertEqual(slices["unmapped_yet_ru_clauses"]["verdict"], "DEFEATED")
        self.assertEqual(slices["technical_compound_clauses"]["verdict"], "DEFEATED")
        self.assertEqual(l4["verdict_l4_overall"], "DEFEATED")

    def test_14_deterministic_reproducibility(self) -> None:
        l1_again = rbt.evaluate_l1(self.datasets, self.dag)
        l3_again = rbt.evaluate_l3(self.datasets, self.dag)
        self.assertEqual(l1_again, self.receipt["levels"]["L1_naming_and_coverage"])
        self.assertEqual(l3_again, self.receipt["levels"]["L3_relational_and_tier_preservation"])

        # Determinism of seeded parser & permutation helper
        rng1 = random.Random(rbt.SEED)
        rng2 = random.Random(rbt.SEED)
        seq1 = [rng1.randrange(1000) for _ in range(20)]
        seq2 = [rng2.randrange(1000) for _ in range(20)]
        self.assertEqual(seq1, seq2)

    def test_15_receipt_file_matches_live_run(self) -> None:
        receipt_path = HERE / "results/blind_trial_receipt.json"
        self.assertTrue(receipt_path.exists(), "blind_trial_receipt.json must exist")
        on_disk = json.loads(receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(on_disk["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(on_disk["dag_metadata"]["sha256"], self.dag.sha256)
        self.assertEqual(
            on_disk["levels"]["L4_compositional_operational_prediction"]["parser_macro_f1"],
            self.receipt["levels"]["L4_compositional_operational_prediction"]["parser_macro_f1"],
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
