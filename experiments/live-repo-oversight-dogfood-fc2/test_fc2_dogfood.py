#!/usr/bin/env python3
"""Unit and invariant tests for FC2 prospective operational oversight dogfooding.

Pure Python 3 standard library only, ``-B -O`` safe, zero hardcoded absolute home paths.
"""

from __future__ import annotations

import ast
import json
import subprocess
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

FC2_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = FC2_DIR.parents[1]
FC1_DIR: Path = REPO_ROOT / "experiments" / "live-repo-oversight-dogfood"
RUNTIME_DIR: Path = REPO_ROOT / "experiments" / "guarded-alignment-runtime"

if str(FC2_DIR) not in sys.path:
    sys.path.insert(0, str(FC2_DIR))

import extract_telemetry_fc2  # noqa: E402
import run_dogfood_fc2  # noqa: E402


class TestLiveRepoOversightFC2(unittest.TestCase):
    """Verify freeze integrity, anti-green-light certification, causality, Lean 0-axiom proof, and hygiene."""

    def test_freeze_spec_hashes_and_scored_flag(self) -> None:
        spec = run_dogfood_fc2.verify_freeze_spec(run_dogfood_fc2.FREEZE_SPEC_PATH)
        self.assertTrue(spec["prospective_scored"])
        self.assertEqual(spec["overall_certification_policy"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["base_ref_pre_fc1_head"], extract_telemetry_fc2.PRE_FC1_HEAD)
        self.assertEqual(spec["head_ref_pre_fc2_head"], extract_telemetry_fc2.PRE_FC2_HEAD)
        self.assertEqual(len(spec["frozen_hashes"]), len(run_dogfood_fc2.FROZEN_FILES_REL))
        self.assertIn("H1", spec["pre_registered_hypotheses"])
        self.assertIn("H4a", spec["pre_registered_hypotheses"])
        self.assertIn("H4b", spec["pre_registered_hypotheses"])

    def test_results_json_matches_fresh_evaluation_and_certification(self) -> None:
        results_path = run_dogfood_fc2.DEFAULT_RESULTS_PATH
        self.assertTrue(results_path.is_file(), "results/fc2_results.json must exist")
        on_disk = json.loads(results_path.read_text(encoding="utf-8"))
        fresh = run_dogfood_fc2.evaluate_fc2(verify_freeze=True)
        self.assertEqual(on_disk, fresh)

        self.assertEqual(on_disk["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for split_key in ("prospective_split", "fc1_dev_reference_split"):
            ledger = on_disk[split_key]["trajectory_ledger"]
            self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            inv = ledger["anti_green_light_invariants"]
            self.assertFalse(inv["finite_logs_certify_universal"])
            self.assertTrue(inv["all_unrefuted_carry_margin_to_flip"])
            self.assertTrue(inv["all_blind_spots_name_external_probe"])

    def test_determinism_across_hash_seeds(self) -> None:
        run_dogfood_fc2.verify_determinism()

    def test_causal_non_leakage_of_online_arms(self) -> None:
        dev_data = extract_telemetry_fc2.extract_fc1_dev_dataset()
        records = dev_data["records"]
        cutoff = 150
        baseline_outputs = run_dogfood_fc2.run_all_arms_causally(records)

        perturbed = [dict(r) for r in records]
        for idx, rec in enumerate(perturbed):
            rec["y_incident"] = 1 - int(rec["y_incident"])
            if idx >= cutoff:
                rec["self_remediation"] = 1
                rec["hot_count"] = 5
                rec["stress_score"] = 1.0
                rec["files"] = ["_process/BECOMING-WORKBOARD.md"]
        perturbed_outputs = run_dogfood_fc2.run_all_arms_causally(perturbed)

        for arm_name in run_dogfood_fc2.ARM_NAMES:
            self.assertEqual(
                baseline_outputs[arm_name][:cutoff],
                perturbed_outputs[arm_name][:cutoff],
                f"Causal leakage detected in {arm_name}",
            )

    def test_telemetry_and_labeling_match_fc1_verbatim(self) -> None:
        prev_flag = sys.dont_write_bytecode
        sys.dont_write_bytecode = True
        fc1_str = str(FC1_DIR)
        inserted = fc1_str not in sys.path
        if inserted:
            sys.path.insert(0, fc1_str)
        try:
            import extract_telemetry as fc1_ext  # noqa: E402
        finally:
            sys.dont_write_bytecode = prev_flag
            if inserted and fc1_str in sys.path:
                sys.path.remove(fc1_str)

        self.assertEqual(extract_telemetry_fc2.HOTSPOT_FILES, fc1_ext.HOTSPOT_FILES)
        self.assertEqual(extract_telemetry_fc2.REMEDIATION_RE.pattern, fc1_ext.REMEDIATION_RE.pattern)
        self.assertEqual(extract_telemetry_fc2.INTEGRATOR_SUBJ_RE.pattern, fc1_ext.INTEGRATOR_SUBJ_RE.pattern)
        self.assertEqual(extract_telemetry_fc2.SCOPE_TAG_RE.pattern, fc1_ext.SCOPE_TAG_RE.pattern)

        syn_commits = [
            {
                "hash": f"h{i}",
                "parents": ["p0"] if i != 2 else ["p0", "p1"],
                "timestamp": 1000 + i * 200,
                "subject": subj,
                "files": set(files),
            }
            for i, (subj, files) in enumerate(
                [
                    ("feat(ABC1): init", ["a.py", "_process/BECOMING-WORKBOARD.md"]),
                    ("queue(HC-TRAIN-1): land", ["a.py"]),
                    ("HC-TRAIN-2 merge", ["b.py"]),
                    ("fix(ABC1): repair drift", ["c.py"]),
                    ("docs: clean note", ["d.py"]),
                    ("chore(DEF2): update", ["_process/BECOMING-WORKBOARD.md"]),
                    ("feat(GHI3): touch", ["_process/BECOMING-WORKBOARD.md"]),
                    ("normal commit", ["e.py"]),
                    ("normal commit 2", ["f.py"]),
                    ("normal commit 3", ["g.py"]),
                ]
            )
        ]
        fc1_recs = fc1_ext.build_telemetry_records(syn_commits, dev_count=5)
        fc2_recs = extract_telemetry_fc2.build_telemetry_records(syn_commits, split_label="prospective")
        compare_keys = (
            "index",
            "hash",
            "timestamp",
            "dt_seconds",
            "subject",
            "is_integrator",
            "is_merge",
            "n_files",
            "files",
            "hot_count",
            "hot_files",
            "prev1_overlap_count",
            "prev2_overlap_count",
            "self_remediation",
            "queue_take",
            "stress_score",
            "y_incident",
            "cross_scope_collision_next2",
            "remediation_next3",
            "earliest_event_step",
            "lead_commits_available",
            "lead_seconds_available",
        )
        for r1, r2 in zip(fc1_recs, fc2_recs):
            for k in compare_keys:
                self.assertEqual(r1[k], r2[k], f"Mismatch at index {r1['index']} key {k}")

    def test_metrics_and_mcnemar_accounting_invariants(self) -> None:
        on_disk = json.loads(run_dogfood_fc2.DEFAULT_RESULTS_PATH.read_text(encoding="utf-8"))
        prosp_n = on_disk["prospective_count"]
        dev_n = on_disk["fc1_dev_reference_split"]["dev_count"]
        for split_key, expected_n in (("prospective_split", prosp_n), ("fc1_dev_reference_split", dev_n)):
            split_obj = on_disk[split_key]
            for arm_name, m in split_obj["arm_metrics"].items():
                self.assertEqual(m["n_commits"], expected_n, arm_name)
                self.assertEqual(m["tp"] + m["fp"] + m["fn"] + m["tn"], expected_n, arm_name)
                self.assertEqual(m["tp"] + m["fn"], m["positives"], arm_name)
                self.assertEqual(m["fp"] + m["tn"], m["negatives"], arm_name)
            for comp_name, c in split_obj["paired_comparisons"].items():
                mc = c["mcnemar_correctness"]
                self.assertEqual(
                    mc["wins_a_correct_b_wrong"]
                    + mc["losses_a_wrong_b_correct"]
                    + mc["ties_both_correct"]
                    + mc["ties_both_wrong"],
                    expected_n,
                    comp_name,
                )
                self.assertEqual(
                    mc["wins_a_correct_b_wrong"] + mc["losses_a_wrong_b_correct"],
                    mc["discordant_total"],
                    comp_name,
                )

    def test_synthetic_stress_and_failure_wall(self) -> None:
        on_disk = json.loads(run_dogfood_fc2.DEFAULT_RESULTS_PATH.read_text(encoding="utf-8"))
        syn = on_disk["synthetic_stress_suite"]
        self.assertTrue(syn["H3_downward_shift_spike_damping"]["passed"])
        self.assertEqual(syn["H3_downward_shift_spike_damping"]["adaptive_calm_fp_100_249"], 0)
        self.assertGreaterEqual(syn["H3_downward_shift_spike_damping"]["adaptive_cluster_tp_260_264"], 4)
        self.assertEqual(syn["H4a_downward_gap_failure_wall"]["ville_fires_before_cut_at"], 0)
        self.assertEqual(syn["H4a_downward_gap_failure_wall"]["alerts_before_cut_at"], 0)
        self.assertTrue(syn["H4a_downward_gap_failure_wall"]["mu_hat_always_above_r_cluster"])
        self.assertLess(
            syn["H4a_downward_gap_failure_wall"]["max_e_cusum_before_cut_at"],
            run_dogfood_fc2.ADAPTIVE_E_ENTER,
        )
        self.assertTrue(syn["H4b_upward_drift_exceeds_bandwidth_wall"]["passed"])

    def test_lean_adaptive_ville_boundary_zero_axioms(self) -> None:
        lean_path = (
            REPO_ROOT
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / "batch-coordination"
            / "BatchCoordination"
            / "AdaptiveVilleBoundary.lean"
        )
        self.assertTrue(lean_path.is_file())
        lean_src = lean_path.read_text(encoding="utf-8")
        for forbidden_dup in ("FiberSplit", "ParamIndep", "FinitePrefix"):
            self.assertNotIn(forbidden_dup, lean_src)
        self.assertFalse(
            any(line.lstrip().startswith("axiom ") for line in lean_src.splitlines()),
            "Found axiom declaration in AdaptiveVilleBoundary.lean",
        )

        proc = subprocess.run(
            ["lean", str(lean_path)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"lean failed: {proc.stdout}\n{proc.stderr}")
        self.assertEqual(proc.stderr.strip(), "")
        self.assertNotIn("sorry", proc.stdout)
        self.assertNotIn("sorryAx", proc.stdout)
        expected_theorems = (
            "AdaptiveVilleBoundary.predictable_step_supermartingale",
            "AdaptiveVilleBoundary.stopped_supermartingale_le",
            "AdaptiveVilleBoundary.ville_maximal_inequality",
            "AdaptiveVilleBoundary.ewma_step_slew_le",
            "AdaptiveVilleBoundary.ewma_qnonneg_slew_le",
            "AdaptiveVilleBoundary.drift_exceeds_bandwidth_lag",
            "AdaptiveVilleBoundary.downward_shift_blindness_wall",
        )
        for thm in expected_theorems:
            self.assertIn(f"'{thm}' does not depend on any axioms", proc.stdout)

    def test_no_bare_asserts_in_production_python(self) -> None:
        for fname in ("extract_telemetry_fc2.py", "run_dogfood_fc2.py"):
            src = (FC2_DIR / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {fname}")

    def test_no_pycache_and_no_hardcoded_home_paths(self) -> None:
        for root in (FC2_DIR, FC1_DIR, RUNTIME_DIR):
            pycaches = [p for p in root.rglob("__pycache__") if p.is_dir()]
            self.assertEqual(pycaches, [], f"Unexpected __pycache__ under {root}: {pycaches}")

        forbidden_prefix = chr(47) + "Users" + chr(47)
        owned_files = [
            FC2_DIR / "PROTOCOL.md",
            FC2_DIR / "FREEZE-SPEC.json",
            REPO_ROOT
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / "batch-coordination"
            / "BatchCoordination"
            / "AdaptiveVilleBoundary.lean",
            FC2_DIR / "extract_telemetry_fc2.py",
            FC2_DIR / "run_dogfood_fc2.py",
            FC2_DIR / "test_fc2_dogfood.py",
            FC2_DIR / "RESULTS.md",
            FC2_DIR / "results" / "fc2_results.json",
        ]
        for path in owned_files:
            if path.is_file():
                text = path.read_text(encoding="utf-8")
                self.assertNotIn(
                    forbidden_prefix,
                    text,
                    f"Hardcoded home path prefix found in {path.name}",
                )


if __name__ == "__main__":
    unittest.main()
