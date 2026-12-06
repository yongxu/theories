"""-B -O-safe unittest regression suite for Row PNP3 (Williams TC^0 FastCAPP & GAP_1/GAP_2).

Zero bare assert statements; zero hardcoded home paths; zero Lean/Lake invocations.
"""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import gap2_nqp_and_fixed_poly_lab as p2  # noqa: E402
import targeted_cook_levin_capp_lab as p3  # noqa: E402
import tc0_real_kernel_capp_lab as p1  # noqa: E402


class WilliamsTC0Gap12LabTests(unittest.TestCase):
    def test_maj12_real_and_bilinear_break_gf2_wall(self) -> None:
        maj = p1.maj_real_and_bilinear_probe(widths=(8, 12))
        w12 = [r for r in maj["widths"] if r["n"] == 12][0]
        self.assertAlmostEqual(w12["exact_prob"], 2510 / 4096.0, places=5)
        self.assertLess(w12["poly8_capp_err"], 0.002)
        self.assertLess(w12["newman8_l1_err"], 0.001)
        self.assertEqual(w12["exact_bilinear_prob"], w12["exact_prob"])
        self.assertGreater(w12["exact_bilinear_speedup"], 50.0)

        d8 = [r for r in maj["maj12_degree_sweep"] if r["deg"] == 8][0]
        self.assertLess(d8["newman_capp_abs_err"], 1e-4)
        self.assertLess(d8["real_poly_capp_abs_err"], 0.002)

    def test_tc0_phase_transition_weight_and_wire_walls(self) -> None:
        atlas = p1.tc0_phase_transition_atlas()
        ws = atlas["weight_sweep"]
        self.assertEqual(ws[0]["weight_bound"], 1)
        self.assertLess(ws[0]["exact_real_rank"], 40)
        self.assertEqual(ws[-1]["weight_bound"], 64)
        self.assertEqual(ws[-1]["exact_real_rank"], 64)

        wires = atlas["wire_sweep"]
        self.assertEqual(wires[0]["gate_fanin"], 3)
        self.assertLess(wires[0]["exact_real_rank"], 10)
        self.assertGreater(wires[-1]["exact_real_rank"], 90)

        spn = [c for c in atlas["controls_n12"] if "Nonlinear_SPN_Carry" in c["name"]][0]
        self.assertEqual(spn["exact_real_rank"], spn["dim"])

    def test_gap2_nqp_crossover_and_p_eq_np_padding_wall(self) -> None:
        out = p2.run_all()
        nexp_poly, nexp_subexp = out["nexp_crossovers"]
        self.assertEqual(nexp_poly["n_star_pow2"], 32)
        self.assertEqual(nexp_subexp["n_star_pow2"], 2097152)

        nqp_ok = [r for r in out["nqp_murray_williams_regimes"] if r["capp_delta"] == 0.8][0]
        self.assertEqual(nqp_ok["min_log2_n_star"], 8)
        nqp_stall = [r for r in out["nqp_murray_williams_regimes"] if r["capp_delta"] == 1.0][0]
        self.assertIsNone(nqp_stall["min_log2_n_star"])

        fw = out["fixed_poly_vs_arbitrary_wall"]
        self.assertTrue(all(not r["contradiction"] for r in fw["padded_p_eq_np_table"]))
        for row in fw["fixed_exponent_win_win"]:
            self.assertGreater(row["contradicts_for_k_prime_ge"], row["sim_exp"])

    def test_targeted_cook_levin_whitebox_vs_spn_wall(self) -> None:
        out = p3.run_all()
        runs = out["targeted_cook_levin_runs"]
        a12_ok = [r for r in runs if r["m"] == 12 and r["family"] == "A_structured_tc0" and r["fault_mode"] == "none"][0]
        self.assertEqual(a12_ok["violations"], 0)
        self.assertTrue(a12_ok["used_bilinear_compress"])
        self.assertGreater(a12_ok["speedup_vs_blackbox"], 50.0)
        self.assertEqual(a12_ok["witness_exact_rank"], 2)

        c12_bad = [r for r in runs if r["m"] == 12 and r["family"] == "C_spn_obfuscated" and r["fault_mode"] == "row_defect"][0]
        self.assertEqual(c12_bad["violations"], 124)
        self.assertFalse(c12_bad["used_bilinear_compress"])
        self.assertEqual(c12_bad["witness_exact_rank"], c12_bad["witness_dim"])

    def test_point_defect_soundness_control(self) -> None:
        bb = p3.blackbox_capp_cook_levin("A_structured_tc0", 8, "point_defect")
        wb = p3.whitebox_targeted_capp_cook_levin("A_structured_tc0", 8, "point_defect")
        self.assertEqual(bb["violations"], wb["violations"])
        self.assertGreater(wb["violations"], 0)
        self.assertFalse(wb["used_bilinear_compress"])

    def test_saved_json_receipts_and_static_hygiene(self) -> None:
        res_dir = LAB_DIR / "results"
        for fname in ("tc0_real_kernel_capp.json", "gap2_nqp_fixed_poly.json", "targeted_cook_levin_capp.json"):
            data = json.loads((res_dir / fname).read_text(encoding="utf-8"))
            self.assertIsInstance(data, dict)
        for py in LAB_DIR.glob("*.py"):
            txt = py.read_text(encoding="utf-8")
            self.assertNotIn("/Users" + "/", txt)
            for idx, line in enumerate(txt.splitlines(), 1):
                stripped = line.lstrip()
                if stripped.startswith("assert "):
                    self.fail(f"Bare assert in {py.name}:{idx}")


if __name__ == "__main__":
    unittest.main()
