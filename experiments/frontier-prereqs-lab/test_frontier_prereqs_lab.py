#!/usr/bin/env python3
"""Comprehensive unittest suite for experiments/frontier-prereqs-lab/ (-B -O -W error safe)."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import haar_polar_rg_holonomy_lab as q_lab  # noqa: E402
import pnp_seam_and_wall1b2_lab as p_lab  # noqa: E402
import run_lab  # noqa: E402


class FrontierPrereqsLabTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.freeze_spec, cls.freeze_sha = run_lab.verify_freeze_spec()
        cls.results = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))

    def test_static_hygiene_zero_bare_asserts_zero_home_paths(self) -> None:
        forbidden_home = "/" + "Users" + "/"
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertIn("sys.dont_write_bytecode = True", src, py_path.name)
            self.assertNotIn(forbidden_home, src, py_path.name)
            tree = ast.parse(src, filename=py_path.name)
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert found in {py_path.name}: {bare_asserts}")
        for md_path in sorted(HERE.glob("*.md")):
            txt = md_path.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_home, txt, md_path.name)

    def test_freeze_manifest_and_results_epistemic_locks(self) -> None:
        self.assertEqual(self.freeze_spec["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(self.results["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(self.results["freeze_spec_sha256"], self.freeze_sha)
        self.assertTrue(self.results["hypotheses"]["all_supported"], self.results["hypotheses"])
        for hyp_name, status in self.results["hypotheses"]["statuses"].items():
            self.assertEqual(status, "SUPPORTED", hyp_name)
        self.assertIn("Rule 2", p_lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertIn("Rule 2", q_lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertIn("Rule 2", run_lab.NEVER_CERTIFIED_BY_FINITE_LOGS)

    def test_part1_fourier_cf_gains_and_wall1b2_failures(self) -> None:
        # Independent ground truth vs low-rank regular Fourier CF-CAPP
        circ_lr = p_lab.make_low_rank_regular_depth2(16, s1=5, rank=2, weight_bound=1, seed=5001)
        gt_lr = p_lab.exact_gray_ground_truth(circ_lr)
        est_lr = p_lab.fourier_cf_capp_depth2(circ_lr, max_k=19)
        self.assertEqual(est_lr["status"], "SUB_2N_GAIN")
        self.assertAlmostEqual(est_lr["est_prob"], gt_lr["exact_prob"], places=5)

        # Orthogonal Sylvester-Hadamard gain vs Wall 1B-2 failure
        cases = {r["case"]: r for r in self.results["part_a_complexity"]["part1_fourier_vs_wall1b2"]["cases"]}
        self.assertEqual(cases["gain_low_rank_regular"]["multidim_mean_err"], 0.0)
        self.assertGreater(cases["gain_low_rank_regular"]["multidim_mean_speedup"], 2.0)
        self.assertLessEqual(cases["gain_sylvester_orthogonal_s4"]["orthogonal_cf_dp_mean_err"], 0.05)
        self.assertLessEqual(cases["gain_sylvester_orthogonal_s8"]["orthogonal_cf_dp_mean_err"], 0.05)
        self.assertGreater(cases["fail_non_regular_superinc"]["orthogonal_cf_dp_mean_err"], 0.05)
        self.assertIn("WALL_1B2_FOURIER_GRID_EXCEEDS_2N", cases["fail_wall_1b2_dense_expander_s8"]["multidim_statuses"])
        self.assertGreater(cases["fail_wall_1b2_dense_expander_s8"]["orthogonal_cf_dp_mean_err"], 0.05)
        self.assertGreater(cases["fail_wall_1b2_dense_expander_s12"]["orthogonal_cf_dp_mean_err"], 0.05)

    def test_part2_depth3_is_collapse_s2_ge_3(self) -> None:
        for s2 in (3, 4, 5):
            circ = p_lab.make_sparse_wire_depth3_circuit(16, s1=17, fanin=2, s2=s2, weight_bound=4, seed=5001 + s2)
            gt = p_lab.exact_gray_ground_truth(circ)
            ex = p_lab.depth3_is_collapse_capp(circ, mode="exact")
            qh = p_lab.depth3_is_collapse_capp(circ, mode="quantile_hoeffding", bins_b=4)
            self.assertEqual(ex["sat_count"], gt["sat_count"])
            self.assertLessEqual(qh["lo_count"], gt["sat_count"])
            self.assertLessEqual(gt["sat_count"], qh["hi_count"])

        d3_cases = {r["case"]: r for r in self.results["part_a_complexity"]["part2_depth3_is_collapse"]["cases"]}
        for key in ("sparse_d3_n18_s1_19_s2_3", "sparse_d3_n18_s1_19_s2_4", "sparse_d3_n18_s1_19_s2_5"):
            self.assertEqual(d3_cases[key]["exact_max_err"], 0.0)
            self.assertGreater(d3_cases[key]["exact_mean_speedup"], 1.25)
        self.assertIn("WALL_1B2_EXCEEDS_2N", d3_cases["wall1b2_dense_d3_n16_s1_8_s2_3"]["statuses"])

    def test_part3_spn_bijection_wall1c_vs_pkt_deobfuscation(self) -> None:
        # Exact SPN Feistel bijection round-trip check on m=8
        seen = set()
        for j in range(1 << 8):
            y = p_lab._spn_feistel_bijection(8, j)
            self.assertEqual(p_lab._spn_feistel_inverse(8, y), j)
            seen.add(y)
        self.assertEqual(len(seen), 256)

        m12 = {
            (r["family"], r["fault_mode"]): r
            for r in self.results["part_a_complexity"]["part3_joint_pnp2_pnp3"]["cook_levin_rows"]
            if r["m"] == 12
        }
        self.assertEqual(m12[("A_structured_tc0", "none")]["bb_violations"], 0)
        self.assertGreater(m12[("A_structured_tc0", "row_defect")]["bb_violations"], 0)
        self.assertEqual(m12[("C_spn_incompressible_wall1c", "row_defect")]["pkt_status"], "WALL_1C_INCOMPRESSIBLE")
        self.assertEqual(m12[("D_spn_low_pkt_witness", "row_defect")]["bilinear_status"], "WALL_1C_FULL_RANK_BLOCKED")
        self.assertEqual(m12[("D_spn_low_pkt_witness", "row_defect")]["pkt_status"], "PKT_DEOBFUSCATED_FAST")
        self.assertGreater(m12[("D_spn_low_pkt_witness", "row_defect")]["pkt_speedup_vs_bb"], 5.0)

        ledger = self.results["part_a_complexity"]["part3_joint_pnp2_pnp3"]["kraft_soi_gap2"]
        self.assertTrue(ledger["kraft_bound_satisfied"])
        self.assertLessEqual(ledger["kraft_z_marginal"], 1.0)
        self.assertLess(ledger["pkt_restored_soi_defect_bits"], ledger["det_kt_soi_defect_bits"])

    def test_part_b_haar_polar_rg_and_krw5_holonomy(self) -> None:
        part_b = self.results["part_b_physics_oplax_rg"]
        haar = part_b["haar_orthogonality"]
        self.assertLess(haar["u1_quadrature_max_err"], 1e-11)
        self.assertLess(haar["su2_radial_quadrature_max_err"], 1e-11)
        self.assertLess(haar["su2_mc_2000_mean_err"], haar["su2_mc_200_mean_err"])
        self.assertGreater(haar["non_haar_biased_orthogonality_violation"], 0.5)

        rg = part_b["block_spin_rg"]
        self.assertTrue(rg["stable_rg_regime"]["all_steps_positive"])
        self.assertFalse(rg["excessive_defect_countermodel"]["all_steps_positive"])

        polar = part_b["af_uhf_modular_polar"]
        self.assertLess(polar["polar_decomp_max_err"], 1e-12)
        self.assertLess(polar["s0_involution_max_err"], 1e-12)
        self.assertLess(polar["kms_identity_max_err"], 1e-12)
        self.assertLess(polar["inductive_limit_compat_max_err"], 1e-12)
        self.assertLess(polar["connes_cocycle_max_err"], 1e-12)
        self.assertLess(polar["connes_intertwining_max_err"], 1e-12)
        self.assertEqual(polar["non_faithful_control_min_eig"], 0.0)

        hol = part_b["krw5_dynamic_plaquette_holonomy"]
        self.assertEqual(hol["parity3_plaquettes"], 6)
        self.assertEqual(hol["xor2_plaquettes"], 1)
        self.assertLess(hol["zero_holonomy_coherent"]["max_log_hol"], 1e-12)
        self.assertTrue(hol["bounded_oplax_rg_walk"]["within_oplax_envelope"])
        self.assertGreater(hol["krw5_door1_adversarial_twist"]["peak_log_hol"], 0.5)
        self.assertGreaterEqual(hol["krw5_door1_adversarial_twist"]["broken_twist_events"], 1)

    def test_reproducibility_matches_committed_results(self) -> None:
        fresh = run_lab.run_suite("heldout", tuple(self.freeze_spec["heldout_seeds"]), freeze_sha=self.freeze_sha)
        self.assertEqual(fresh["hypotheses"], self.results["hypotheses"])
        self.assertEqual(fresh["part_a_complexity"], self.results["part_a_complexity"])
        self.assertEqual(fresh["part_b_physics_oplax_rg"], self.results["part_b_physics_oplax_rg"])


if __name__ == "__main__":
    unittest.main()
