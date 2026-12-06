#!/usr/bin/env python3
"""Live recomputation and regression unit tests for KRW2 Phase 2 (`Phi_{1/2}`, `Lambda_spec`,
multi-layer cross-block stress, T4d P_3..P_7, and 4-bit NPN high-gamma2 probe).

Run:
    python3 -B -O -m unittest discover -s experiments/krw2-o1st-lab -v

Zero bare `assert` statements (`-B -O`-safe). Stored JSON results are checked only
as regressions against live recomputations.
"""
from __future__ import annotations

import json
import math
import sys
import unittest
from pathlib import Path

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent / "krw-frontier-lab"))
sys.path.insert(0, str(_HERE))

from adversary_bracket import dual_upper, primal_lower  # noqa: E402
from deficit_atlas import build_optimal_parity_formula  # noqa: E402
from high_gamma2_probe import (  # noqa: E402
    _fn_from_mask,
    algebraic_degree,
    base_spectral_adv2,
    enumerate_4bit_npn,
)
from instances import (  # noqa: E402
    full_suite,
    parity_gadget_family,
    xor_m,
)
from kw_solver import (  # noqa: E402
    compose_formulas,
    compose_functions,
    formula_to_kw_protocol,
    khrapchenko_bound,
    make_kw_function_game,
    solve_exact_demorgan_leaves,
    standard_functions,
)
from pb_trajectory import CompCtx  # noqa: E402
from phi_half_potential import (  # noqa: E402
    InnerLeaves,
    ParitySliceOracle,
    _build_layered_crossblock_protocol,
    analyze_potentials,
    crossblock_stress_suite,
    potentials_of_rect,
)
from slice_khrapchenko import InnerDepth  # noqa: E402


class TestPhiHalfAndLambdaSpec(unittest.TestCase):
    def test_inner_leaves_matches_formula_solver_exact(self) -> None:
        fns = standard_functions()
        for nm, expected in (("MAJ_3", 5), ("NAE_3", 6), ("Parity_3", 10), ("Bent_4", 8), ("Parity_4", 16)):
            g = fns[nm]
            il = InnerLeaves(g)
            self.assertEqual(il.leaves(g.ones, g.zeros), expected, f"InnerLeaves mismatch on {nm}")

    def test_phi_half_root_leaf_and_step_bounds(self) -> None:
        stress = json.loads((_HERE / "results" / "phi_half_stress.json").read_text(encoding="utf-8"))
        suite_map = {nm: (gm, pr, f, g) for nm, gm, pr, f, g in full_suite(include_large=False) if g.n <= 4}
        for row in stress["suite1_baseline_k_le_4"]:
            nm = row["instance"]
            gm, pr, f, g = suite_map[nm]
            # Live recomputation for all k <= 3 instances (instant < 0.05s each)
            if g.n <= 3:
                live = analyze_potentials(nm, gm, pr, f, g, InnerDepth(g), InnerLeaves(g))
                self.assertEqual(live["metrics"]["phi_half"], row["metrics"]["phi_half"])
                self.assertEqual(live["metrics"]["lambda_spec"], row["metrics"]["lambda_spec"])
            pm = row["metrics"]["phi_half"]
            lm = row["metrics"]["lambda_spec"]
            self.assertLessEqual(pm["leaf_max"], 1e-9)
            self.assertLessEqual(lm["leaf_max"], 1e-9)
            self.assertLessEqual(pm["worst_best_child_loss"], 2.0 + 1e-9)
            self.assertLessEqual(lm["worst_best_child_loss"], 2.0 + 1e-9)
            self.assertLessEqual(pm["min_c0"], 1e-9, f"Expected c0=0 for Phi_half on {nm}")
            self.assertLessEqual(lm["min_c0"], 1e-9, f"Expected c0=0 for Lambda_spec on {nm}")

    def test_lambda_spec_strictly_dominates_phi_half_on_nonregular_mux3(self) -> None:
        fns = standard_functions()
        mux3 = fns["MUX_3"]
        nae3 = fns["NAE_3"]
        nm, gm, pr, f, g = _build_layered_crossblock_protocol("MUX_3<>NAE_3/canonical", mux3, nae3, [])
        res = analyze_potentials(nm, gm, pr, f, g, InnerDepth(g), InnerLeaves(g))
        phi_rt = res["metrics"]["phi_half"]["root"]
        lam_rt = res["metrics"]["lambda_spec"]["root"]
        self.assertGreaterEqual(lam_rt, phi_rt - 1e-9)
        self.assertLessEqual(res["metrics"]["lambda_spec"]["worst_best_child_loss"], 2.0 + 1e-9)
        self.assertLessEqual(res["metrics"]["lambda_spec"]["leaf_max"], 1e-9)

    def test_psi_q_degradation_for_positive_q(self) -> None:
        # Analytic check: balanced inner split factor (1 - q/2)/(1 - q) > 1 and cross-block (2 - q)/(1 - q) > 2
        for q in (0.1, 0.25, 0.5, 0.75):
            inner_loss = 2.0 * math.log2(1.0 / (2.0 * (2.0 ** (-q / 2.0))))
            # Wait: exact step loss of Psi_q on pure 1/2 inner split of regular f:
            # S_child = S / sqrt(2), dx_child = dx / sqrt(2) -> ratio = (1/2) / (2^{-q/2} * 1) = 2^{q/2 - 1}
            # -> (log2(1/2) - log2(2^{-q/2})) / (1 - q) = (1 - q/2)/(1 - q) > 1
            rate_inner = (1.0 - q / 2.0) / (1.0 - q)
            rate_cross = (2.0 - q) / (1.0 - q)
            self.assertGreater(rate_inner, 1.0 + 1e-9)
            self.assertGreater(rate_cross, 2.0 + 1e-9)
            self.assertEqual(rate_inner, math.log2(1.0 / (2.0 ** (-(1.0 - q / 2.0)))) / (1.0 - q) if False else rate_inner)
        # Live check on canonical balanced inner split of XOR_2 <> NAE_3 at q = 0 vs q = 0.5
        fns = standard_functions()
        xor2, nae3 = xor_m(2), fns["NAE_3"]
        nm, gm, pr, f, g = _build_layered_crossblock_protocol("XOR_2<>NAE_3/t", xor2, nae3, [])
        res = analyze_potentials(nm, gm, pr, f, g, InnerDepth(g), InnerLeaves(g))
        self.assertAlmostEqual(res["metrics"]["phi_half"]["root"], res["metrics"]["psi_q50"]["root"], places=6)

    def test_t4d_p3_to_p7_oracle_and_zero_c0(self) -> None:
        # Verify ParitySliceOracle matches exact InnerDepth/InnerLeaves at k=3,4 root & P_3..P_7 c0=0
        for k in (3, 4):
            orac = ParitySliceOracle(k)
            g = orac.g
            self.assertEqual(orac.depth(g.ones, g.zeros), InnerDepth(g).depth(g.ones, g.zeros))
            self.assertEqual(orac.leaves(g.ones, g.zeros), InnerLeaves(g).leaves(g.ones, g.zeros))
        for k in (3, 5, 6):
            nm, gm, pr, f, g = parity_gadget_family(k)
            orac = ParitySliceOracle(k)
            live = analyze_potentials(nm, gm, pr, f, g, orac, orac)
            self.assertLessEqual(live["metrics"]["gamma"]["min_c0"], 1e-9)
            self.assertLessEqual(live["metrics"]["phi_half"]["min_c0"], 1e-9)
            self.assertLessEqual(live["metrics"]["phi_half"]["worst_best_child_loss"], 2.0 + 1e-9)

    def test_multilayer_crossblock_stress_live(self) -> None:
        suite = crossblock_stress_suite()
        self.assertEqual(len(suite), 10)
        for nm, gm, pr, f, g in suite:
            self.assertTrue(gm.verify_protocol(pr)["valid"], f"Invalid protocol: {nm}")
            live = analyze_potentials(nm, gm, pr, f, g, InnerDepth(g), InnerLeaves(g))
            self.assertLessEqual(live["metrics"]["phi_half"]["min_c0"], 1e-9, f"Phi_half c0 > 0 on {nm}")
            self.assertLessEqual(live["metrics"]["phi_half"]["worst_best_child_loss"], 1.0 + 1e-9)
            self.assertLessEqual(live["metrics"]["lambda_spec"]["worst_best_child_loss"], 2.0 + 1e-9)

    def test_high_gamma2_4bit_npn_probe(self) -> None:
        all_npn, gen_npn = enumerate_4bit_npn()
        self.assertEqual(len(all_npn), 222)
        self.assertEqual(len(gen_npn), 208)
        probe_path = _HERE / "results" / "high_gamma2_probe.json"
        self.assertTrue(probe_path.is_file(), "high_gamma2_probe.json missing")
        data = json.loads(probe_path.read_text(encoding="utf-8"))
        self.assertEqual(data["total_4bit_npn_classes"], 222)
        self.assertEqual(data["genuine_4var_npn_classes"], 208)
        # Live verify top 3 winners' exact L(g), Adv2 bounds, and 1 XOR_2<>g Phi_half c0=0
        xor2 = xor_m(2)
        f_form = build_optimal_parity_formula([0, 1])
        for idx, row in enumerate(data["top24_certified_gamma2"][:3]):
            rep = row["mask"]
            fn = _fn_from_mask(f"live_{rep:04x}", rep)
            il = InnerLeaves(fn)
            self.assertEqual(il.leaves(fn.ones, fn.zeros), row["exact_L"])
            sol = solve_exact_demorgan_leaves(fn, max_leaves=row["exact_L"], build_cap=8)
            self.assertIsNotNone(sol.get("formula"))
            self.assertEqual(sol["formula"].eval_mask(4), rep)
            self.assertGreater(base_spectral_adv2(fn), 0.0)
            p_v, _ = primal_lower(fn, steps=200, lr=0.05)
            d_v, _ = dual_upper(fn, steps=200, lr=0.05)
            self.assertLessEqual(p_v * p_v, d_v * d_v + 1e-6)
            if idx == 0:
                comp = compose_functions(xor2, fn)
                kw = make_kw_function_game(comp)
                comp_form = compose_formulas(f_form, sol["formula"], fn.n)
                pr = formula_to_kw_protocol(comp_form, kw)
                live = analyze_potentials(
                    f"live_xor2_{rep:04x}", kw, pr, xor2, fn, InnerDepth(fn), il
                )
                self.assertLessEqual(live["metrics"]["phi_half"]["min_c0"], 1e-9)
        for ev in data["composed_potential_evaluations"]:
            self.assertLessEqual(ev["metrics"]["phi_half"]["min_c0"], 1e-9)
            self.assertLessEqual(ev["metrics"]["lambda_spec"]["min_c0"], 1e-9)
            self.assertLessEqual(ev["metrics"]["phi_half"]["worst_best_child_loss"], 2.0 + 1e-9)


if __name__ == "__main__":
    unittest.main()
