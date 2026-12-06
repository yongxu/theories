"""Unit & hygiene tests for EX1-PUB External Review Packets and Rule-9 Tier-1 Rewire Plan."""
from __future__ import annotations

import ast
import json
import sys
import unittest
from pathlib import Path

KIT_DIR = Path(__file__).resolve().parent
REPO_ROOT = KIT_DIR.parents[1]
if str(KIT_DIR) not in sys.path:
    sys.path.insert(0, str(KIT_DIR))

import tier1_rewire_plan as trp  # noqa: E402

PACKETS_DIR = REPO_ROOT / "drafts/2026-12-06-external-review-packets"


class TestTier1RewireAndExternalPackets(unittest.TestCase):
    def test_exact_seven_caller_packages_rewired_zero_remaining(self) -> None:
        plan = trp.build_plan(REPO_ROOT, run_simulation=True)
        self.assertEqual(plan["status"], "shells_retired")
        self.assertTrue(all(sh["shell_retired_in_m5"] and not sh["shell_file_exists"] for sh in plan["shells"]))
        self.assertEqual(plan["secondary_references"]["manifest_shells"], [])
        s = plan["summary"]
        self.assertEqual(s["compat_shells_targeted"], 2)
        self.assertEqual(s["remaining_caller_packages_count"], 0)
        self.assertEqual(s["remaining_caller_packages"], [])
        self.assertEqual(s["remaining_lean_files"], 0)
        self.assertEqual(s["remaining_import_lines"], 0)
        self.assertEqual(s["canonical_verified_packages_count"], 7)
        self.assertEqual(
            s["canonical_verified_packages"],
            [
                "CryptoClosure",
                "DaoliL2",
                "EndogenousDiscovery",
                "PolyTimeOversight",
                "ProbabilityClosure",
                "QuantitativeTransfer",
                "SurvivalDistinguishability",
            ],
        )
        self.assertEqual(s["observational_fidelity_remaining_files"], 0)
        self.assertEqual(s["finite_prob_krylov_remaining_files"], 0)
        self.assertEqual(s["observational_fidelity_canonical_files"], 8)
        self.assertEqual(s["finite_prob_krylov_canonical_files"], 3)
        self.assertEqual(s["canonical_verified_files"], 11)
        self.assertEqual(plan["tempdir_simulation"]["status"], "skipped_shells_retired_in_m5")
        self.assertEqual(plan["tempdir_simulation"]["leftover_legacy_shell_imports"], 0)
        self.assertTrue(plan["tempdir_simulation"]["simulated_checker_allowlist_updated"])
        self.assertTrue(plan["tempdir_simulation"]["repo_working_tree_untouched"])

    def test_checker_and_tamper_dependencies_detected(self) -> None:
        plan = trp.build_plan(REPO_ROOT, run_simulation=False)
        refs = {
            (r["repo_rel_path"], r["needle"]): r
            for r in plan["secondary_references"]["checker_and_tamper_references"]
        }
        ed_key = (
            "experiments/integrated-correction/general-framework/generative-basis/lean/"
            "endogenous-discovery/check_endogenous_discovery.py",
            '"ProbabilityCore.FiniteProbKrylov"',
        )
        pc_tamp_key = (
            "experiments/integrated-correction/general-framework/generative-basis/lean/"
            "probability-closure/test_probability_closure_tampers.py",
            r"AUDIT_IMPORT\tObservationalChannels.ObservationalFidelity",
        )
        self.assertIn(ed_key, refs)
        self.assertEqual(refs[ed_key]["action"], "rewire_fulfilled")
        self.assertIn(pc_tamp_key, refs)
        self.assertEqual(refs[pc_tamp_key]["action"], "rewired_audit_tamper_post_m5")

    def test_saved_json_matches_fresh_build_deterministically(self) -> None:
        json_path = REPO_ROOT / trp.DEFAULT_JSON_REL
        self.assertTrue(json_path.is_file(), "tier1_rewire_plan.json must exist")
        saved = json.loads(json_path.read_text(encoding="utf-8"))
        fresh = trp.build_plan(REPO_ROOT, run_simulation=True)
        self.assertEqual(saved, fresh)

    def test_external_review_packets_rule7_and_hooks(self) -> None:
        expected_files = (
            "README.md",
            "README.zh.md",
            "PACKET-I-CROSS-SCALE-UNIFICATION.md",
            "PACKET-II-SHALLOW-QUANTUM-ADVANTAGE.md",
            "PACKET-III-ALIGNMENT-GUARD-AND-DEFEATS.md",
        )
        for name in expected_files:
            fp = PACKETS_DIR / name
            self.assertTrue(fp.is_file(), f"Missing packet file {name}")
            txt = fp.read_text(encoding="utf-8")
            self.assertIn("awaiting_human_run", txt, f"{name} must preserve awaiting_human_run")
            forbidden_prefix = "/" + "Users/"
            self.assertNotIn(forbidden_prefix, txt, f"{name} contains forbidden home path literal")

        p1 = (PACKETS_DIR / "PACKET-I-CROSS-SCALE-UNIFICATION.md").read_text(encoding="utf-8")
        self.assertIn("GeometricCapacity", p1)
        self.assertIn("status: verified_on_main", p1)
        self.assertIn("fiberSplit_iff_exists_kl_witness", p1)
        self.assertIn("endogenous_splitting_synthesizes_feasible_coord", p1)

        p2 = (PACKETS_DIR / "PACKET-II-SHALLOW-QUANTUM-ADVANTAGE.md").read_text(encoding="utf-8")
        self.assertIn("NoisyCSSMerminPeres", p2)
        self.assertIn("status: verified_on_main", p2)
        self.assertIn("bgk_classical_win_count_le", p2)
        self.assertIn("collapsed_rphp_success_le", p2)

        p3 = (PACKETS_DIR / "PACKET-III-ALIGNMENT-GUARD-AND-DEFEATS.md").read_text(encoding="utf-8")
        self.assertIn("W_SUBTHRESHOLD_SNR", p3)
        self.assertIn("H2_post_shift_retention_and_emergence", p3)
        self.assertIn("simple_ewma_baseline", p3)
        self.assertIn("archived_modal_gpu_EX1_to_EX9", p3)

    def test_zero_bare_asserts_zero_users_paths_zero_pycache(self) -> None:
        prod_py = KIT_DIR / "tier1_rewire_plan.py"
        tree = ast.parse(prod_py.read_text(encoding="utf-8"), filename=str(prod_py))
        bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(bare_asserts, [], f"Bare assert found in production code: {bare_asserts}")

        forbidden_prefix = "/" + "Users/"
        for base in (KIT_DIR, PACKETS_DIR):
            pycache_dirs = list(base.rglob("__pycache__"))
            self.assertEqual(pycache_dirs, [], f"Unexpected __pycache__ dirs: {pycache_dirs}")
            for p in base.rglob("*"):
                if p.is_file():
                    self.assertNotIn(forbidden_prefix, p.read_text(encoding="utf-8", errors="ignore"), f"Home path leak in {p}")


if __name__ == "__main__":
    unittest.main()
