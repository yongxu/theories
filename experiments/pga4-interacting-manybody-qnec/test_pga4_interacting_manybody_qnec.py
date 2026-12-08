#!/usr/bin/env python3
"""Unit tests for PGA4 Track 1: Interacting Many-Body Emergent Metric, QNEC, Schwinger & Z2 LGT."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import interacting_manybody_qnec_lab as lab  # noqa: E402


class TestPGA4InteractingManyBodyQNEC(unittest.TestCase):
    def test_preregistration_present_and_boundary_locked(self) -> None:
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        prereg = json.loads(lab.PREREG_PATH.read_text(encoding="utf-8"))
        self.assertTrue(prereg["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(len(prereg["predictions"]), 7)

    def test_live_xxz_ed_vs_dmrg_and_mi(self) -> None:
        lib = lab.load_c_kernel()
        for delta in (0.0, 0.5, 1.0, 2.0):
            e_ed, s_ed, mi_ed = lab.xxz_ed_sz0(lib, 8, delta)
            dw, flat = lab.build_xxz_mpo(8, delta)
            e_d, _, _, ent_d, mi_d = lab.run_mps_dmrg_and_mi(lib, 8, 24, 5, dw, flat, [i % 2 for i in range(8)])
            self.assertLess(abs(e_ed - e_d), 1e-10)
            self.assertLess(abs(s_ed - ent_d[3]), 1e-10)
            max_mi_diff = max(abs(mi_ed[i][j] - mi_d[i][j]) for i in range(8) for j in range(8))
            self.assertLess(max_mi_diff, 1e-9)

    def test_live_schwinger_ed_vs_dmrg_l8(self) -> None:
        lib = lab.load_c_kernel()
        ed = lab.schwinger_q0_ed_single(lib, 8, 1.0, 0.05, 0.5)
        dw, flat = lab.build_schwinger_mpo(8, 1.0, 0.05, 0.5, penalty_Q=10.0)
        e_d, _, _, _, _ = lab.run_mps_dmrg_and_mi(lib, 8, 24, 5, dw, flat, [1 if i % 2 == 0 else 0 for i in range(8)])
        self.assertLess(abs(ed["E0"] - e_d), 1e-10)

    def test_live_z2_2x3_torus_center_split_identity(self) -> None:
        lib = lab.load_c_kernel()
        z2 = lab.run_z2_2x3_torus(lib, [0.0, 0.2, 0.8], 1.0)
        self.assertLess(z2["0.0"]["E3_minus_E0"], 1e-10)
        self.assertGreater(z2["0.0"]["E4_minus_E0"], 3.5)
        for key in ("0.0", "0.2", "0.8"):
            self.assertLess(z2[key]["split_residual"], 1e-10)
        self.assertLess(z2["0.8"]["S_distill"], 0.2 * z2["0.2"]["S_distill"])

    def test_committed_results_receipt_and_score_consistency(self) -> None:
        if not lab.RESULTS_JSON_PATH.is_file():
            self.skipTest("RESULTS.json not generated yet")
        data = json.loads(lab.RESULTS_JSON_PATH.read_text(encoding="utf-8"))
        prereg_sha = hashlib.sha256(lab.PREREG_PATH.read_bytes()).hexdigest()
        self.assertEqual(data["preregistration_sha256"], prereg_sha)
        self.assertTrue(data["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        re_eval = lab.evaluate_predictions(data, data["parameters"])
        self.assertEqual(data["evaluation"], re_eval)
        self.assertEqual(
            re_eval["supported_count"] + re_eval["defeated_count"],
            7,
        )
        # Verify XXZ L=10 ED vs DMRG cross-check and L=32/64 continuity
        for v in data["xxz"]["L10_ed_crosscheck"].values():
            self.assertLess(v["energy_diff"], 1e-8)
            self.assertLess(v["S_mid_diff"], 1e-8)
        self.assertLess(data["xxz"]["L64_delta05_chi48"]["continuity_max_err"], 1e-3)


if __name__ == "__main__":
    unittest.main(verbosity=2)
