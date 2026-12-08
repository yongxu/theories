#!/usr/bin/env python3
"""`-B -O`-safe unit & negative tamper test suite for SB1 P2-2 Falsification Suite."""
from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_falsification as rf  # noqa: E402


def _make_valid_lean_receipt() -> dict[str, object]:
    theorems = {
        "StructuralBasis.MinimalGenerators.core_not_independent": [],
        "StructuralBasis.MinimalGenerators.core_and_independent": [],
        "StructuralBasis.MinimalGenerators.core_all_independent": [],
        "StructuralBasis.MinimalGenerators.core_eq_independent": [],
        "StructuralBasis.MinimalGenerators.core_who_independent": [],
        "StructuralBasis.MinimalGenerators.core_step_independent": [],
        "StructuralBasis.MinimalGenerators.core_reach_independent": [],
        "StructuralBasis.MinimalGenerators.core_split_independent": [],
        "StructuralBasis.MinimalGenerators.core_measure_independent": [],
        "StructuralBasis.MinimalGenerators.core_here_independent": [],
        "StructuralBasis.MinimalGenerators.core_ought_independent": [],
        "StructuralBasis.MinimalGenerators.stratified_meta_diagonal_wall": [],
        "StructuralBasis.MinimalGenerators.po_iff_not_ke": [],
        "StructuralBasis.MinimalGenerators.he_iff_why_not": [],
        "StructuralBasis.MinimalGenerators.zhu_iff_zhi_yu": [],
        "StructuralBasis.MinimalGenerators.er_iff_eryi": [],
        "StructuralBasis.FiberPolysemy.slotDisjoint_iff_lossless_polysemy": [],
        "StructuralBasis.FiberPolysemy.same_slot_clique_causes_fw2_leak": [],
        "StructuralBasis.ThreeTierBoundary.no_upward_leakage_acyclic": [],
        "StructuralBasis.ThreeTierBoundary.domain_hijack_breaks_polymorphism": [],
    }
    return {
        "package": "StructuralBasis",
        "status": "passed",
        "axioms": [],
        "sorry_count": 0,
        "warning_count": 0,
        "mathlib_imports": [],
        "tampers_checked": True,
        "authored_theorems": theorems,
    }


class TestStructuralBasisFalsification(unittest.TestCase):
    def test_zero_bare_asserts_and_pure_stdlib_in_runner(self) -> None:
        src_path = HERE / "run_falsification.py"
        src = src_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(src_path))
        for node in ast.walk(tree):
            self.assertNotIsInstance(
                node,
                ast.Assert,
                f"Bare `assert` found in run_falsification.py:{getattr(node, 'lineno', '?')}",
            )
        stdlib_names = getattr(sys, "stdlib_module_names", frozenset())
        if stdlib_names:
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        self.assertIn(top, stdlib_names, f"Non-stdlib import: {top}")
                elif isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".")[0]
                    self.assertIn(top, stdlib_names, f"Non-stdlib import: {top}")

    def test_trad_to_simp_no_ju_conflation(self) -> None:
        # Spec §4.1 explicitly warns against CoreFoundation conflating `俱` -> `具`.
        self.assertEqual(rf.to_simplified("俱備"), "俱备")
        self.assertEqual(rf.to_simplified("於爲無與"), "於为无与")
        self.assertEqual(rf.to_simplified("衆羣鬭"), "众群斗")

    def test_a_grade_reductions_and_b_grade_preservation(self) -> None:
        text = rf.to_simplified("叵測也，盍歸於此，而已矣。弗能也。")
        reduced, counts = rf.apply_a_grade_reductions(
            text,
            rf.A_GRADE_COMPOUND_REDUCTIONS,
            rf.A_GRADE_SINGLE_REDUCTIONS,
        )
        self.assertIn("不可", reduced)
        self.assertIn("何不", reduced)
        self.assertIn("于此", reduced)
        self.assertIn("耳矣", reduced)
        # B-grade `弗` must NOT be silently rewritten into `不之`
        self.assertIn("弗", reduced)
        self.assertGreaterEqual(counts["叵:=不可"], 1)
        self.assertGreaterEqual(counts["盍:=何不"], 1)
        self.assertGreaterEqual(counts["於:=于"], 1)
        self.assertGreaterEqual(counts["而已矣:=耳矣"], 1)

    def test_zero_morpheme_probes_detect_all_three_constructions(self) -> None:
        sample = "以臧为其亲也而利之。是非之理。赵旃夜至于楚军。岁变籴则岁变刀。"
        probe = rf.probe_zero_morphemes("synthetic", sample)
        self.assertEqual(probe["probe_kind"], "heuristic_structural_candidate")
        self.assertGreaterEqual(probe["causative_shidong"]["count"], 1)
        self.assertGreaterEqual(probe["putative_yidong"]["count"], 1)
        self.assertGreaterEqual(probe["noun_adverbial_mingzuozhuang"]["count"], 2)

    def test_standalone_cli_deterministic_and_rule2_compliant(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            out1_json = tmp_dir / "r1.json"
            out1_md = tmp_dir / "r1.md"
            out2_json = tmp_dir / "r2.json"
            out2_md = tmp_dir / "r2.md"
            missing_receipt = tmp_dir / "nonexistent-receipt.json"

            for oj, om in ((out1_json, out1_md), (out2_json, out2_md)):
                proc = subprocess.run(
                    [
                        sys.executable,
                        "-B",
                        "-O",
                        str(HERE / "run_falsification.py"),
                        "--dag",
                        str(rf.DEFAULT_DAG_PATH),
                        "--lean-receipt",
                        str(missing_receipt),
                        "--output-json",
                        str(oj),
                        "--output-md",
                        str(om),
                    ],
                    text=True,
                    capture_output=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr)

            raw1 = out1_json.read_text(encoding="utf-8")
            raw2 = out2_json.read_text(encoding="utf-8")
            self.assertEqual(raw1, raw2)
            self.assertEqual(out1_md.read_text(encoding="utf-8"), out2_md.read_text(encoding="utf-8"))

            rep = json.loads(raw1)
            self.assertEqual(rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(rep["experiment_1"]["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(rep["experiment_1"]["unmapped_yet_frontier"]["deadwood_count"], 0)
            for item in rep["experiment_1"]["unmapped_yet_frontier"]["structural_candidates"]:
                self.assertEqual(item["status"], "unmapped_yet")
            self.assertEqual(rep["experiment_2"]["status"], "pending_integration")
            self.assertEqual(rep["experiment_3"]["treatise_40_summary"]["total_audited"], 40)
            self.assertEqual(rep["experiment_3"]["native_kernel_bindings_summary"]["total_audited"], 61)
            self.assertEqual(rep["experiment_3"]["fw2_watchlist_char_count"], 17)

    def test_experiment2_valid_receipt_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            rec_path = tmp_dir / "structural-basis-verification.json"
            rec_path.write_text(json.dumps(_make_valid_lean_receipt()), encoding="utf-8")
            out_json = tmp_dir / "out.json"
            out_md = tmp_dir / "out.md"

            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-O",
                    str(HERE / "run_falsification.py"),
                    "--lean-receipt",
                    str(rec_path),
                    "--output-json",
                    str(out_json),
                    "--output-md",
                    str(out_md),
                ],
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            rep = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(rep["experiment_2"]["status"], "PASS")
            self.assertEqual(rep["experiment_2"]["axiom_violations"], {})
            self.assertEqual(rep["experiment_2"]["padoa_independence"]["missing_anchors"], [])
            self.assertGreaterEqual(
                len(rep["experiment_2"]["padoa_independence"]["all_independent_theorems"]),
                11,
            )

    def test_experiment2_tamper_nonempty_axioms_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            tampered = _make_valid_lean_receipt()
            tampered["authored_theorems"]["StructuralBasis.MinimalGenerators.core_ought_independent"] = [
                "Classical.choice"
            ]
            rec_path = tmp_dir / "tampered-axioms.json"
            rec_path.write_text(json.dumps(tampered), encoding="utf-8")

            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-O",
                    str(HERE / "run_falsification.py"),
                    "--lean-receipt",
                    str(rec_path),
                    "--check-only",
                ],
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertNotEqual(proc.returncode, 0)
            dag = json.loads(rf.DEFAULT_DAG_PATH.read_text(encoding="utf-8"))
            exp2 = rf.run_experiment_2(dag, rec_path)
            self.assertEqual(exp2["status"], "FAILED")
            self.assertIn(
                "StructuralBasis.MinimalGenerators.core_ought_independent",
                exp2["axiom_violations"],
            )

    def test_experiment2_tamper_missing_slot_disjoint_and_padoa_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            tampered = _make_valid_lean_receipt()
            del tampered["authored_theorems"]["StructuralBasis.FiberPolysemy.slotDisjoint_iff_lossless_polysemy"]
            del tampered["authored_theorems"]["StructuralBasis.MinimalGenerators.core_ought_independent"]
            rec_path = tmp_dir / "tampered-missing.json"
            rec_path.write_text(json.dumps(tampered), encoding="utf-8")

            dag = json.loads(rf.DEFAULT_DAG_PATH.read_text(encoding="utf-8"))
            exp2 = rf.run_experiment_2(dag, rec_path)
            self.assertEqual(exp2["status"], "FAILED")
            joined = " ".join(exp2["failures"])
            self.assertIn("slotDisjoint_iff_lossless_polysemy", joined)
            self.assertIn("core_ought_independent", joined)

    def test_experiment3_tamper_fw2_leak_and_v26_integration_mode(self) -> None:
        base_dag = json.loads(rf.DEFAULT_DAG_PATH.read_text(encoding="utf-8"))

        # 1. Tamper C01 (Stratum 1) with unguarded `勿` and `当`, and hijack native binding
        tampered_dag = copy.deepcopy(base_dag)
        tampered_dag["treatise_40"][0]["l1_zh"] = "凡际所闭，勿自欺，当守核。"
        tampered_dag["native_kernel_bindings"][0]["signature_preview"] = "退[P] x → 闭[R] P"
        exp3_tampered = rf.run_experiment_3(tampered_dag)
        self.assertGreaterEqual(exp3_tampered["treatise_40_summary"]["fw2_alert_count"], 1)
        self.assertGreaterEqual(exp3_tampered["native_kernel_bindings_summary"]["hijack_alert_count"], 1)

        # 2. Mock v2.6.0+ DAG schema compatibility (preferring structural_relators, fallback pure_grammar)
        v26_dag = copy.deepcopy(base_dag)
        v26_dag["schema_version"] = "2.6.0"
        v26_dag["lexical_substrate"].pop("pure_grammar", None)
        v26_dag["lexical_substrate"]["structural_relators"] = "乃之以为于从其亦在故既由然虽至"
        v26_dag["normative_modals_fw2"] = "勿应宜欲敢"
        v26_dag["fw2_dual_guard"] = {ch: {"s1_role": "structural", "s3_role": "normative"} for ch in rf.FW2_WATCHLIST_CHARS}
        v26_dag["three_tier_boundary_law"] = {
            "tier_a_structural_operators": "不且凡同者",
            "tier_b_universal_process": {"b0_irreducible": "化反成坏体用立"},
            "tier_c_domain_axiom_roots": "量限储耗补失率距熵正读选内指言代害验义生",
        }
        v26_dag["domain_hijack_registry"] = {"易": "对易"}
        v26_dag["classical_reductions"] = {
            "a_grade_consensus": [{"source": "叵", "target": "不可"}],
            "b_grade_disputed": [{"source": "弗", "target": "不之", "counterexample_watch": "弗+V+O"}],
        }
        exp3_v26 = rf.run_experiment_3(v26_dag)
        self.assertFalse(exp3_v26["substrate_unguarded_dang"])
        self.assertTrue(all(exp3_v26["v2_6_schema_features_present"].values()))

    def test_committed_artifacts_match_live_run(self) -> None:
        expected = rf.run_suite(
            dag_path=rf.DEFAULT_DAG_PATH,
            lean_receipt_path=rf.DEFAULT_LEAN_RECEIPT_PATH,
            corpus_root=REPO_ROOT,
        )
        committed_json = json.loads((HERE / "falsification_report.json").read_text(encoding="utf-8"))
        self.assertEqual(committed_json, expected)
        committed_md = (HERE / "RESULTS.zh.md").read_text(encoding="utf-8")
        self.assertEqual(committed_md, rf.render_markdown_report(expected))


if __name__ == "__main__":
    unittest.main()
