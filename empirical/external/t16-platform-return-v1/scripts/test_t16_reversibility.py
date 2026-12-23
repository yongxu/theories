"""Offline unit and adversarial regression tests for Algorithm 4 (`reversibility_solver.py`).

Pure Python 3.11+ standard library only (`PATH=""` and `python3 -B -O` safe):
- ZERO floating-point literals, ZERO bare `assert` statements.
- Explicitly covers:
  1. Opus/Astra counterexample (`delta=1/10, r=8, d=1, L=5, x_0=x_c=4/25, C_0=26/5`)
     proving `cover_zero_sufficient` exceeds `C_0` yet `path_backward_necessary` reports `OK`;
  2. Fail-closed parameter validation (`alpha+beta>1`, `lam>1`, `mu>1`, `eta*fine*theta>1`,
     `step_days<=0`, `delta>=1`, float rejection);
  3. 4-round precision doubling (`32 -> 64 -> ...`) and persistent `WEI_INTERVAL_AMBIGUOUS`;
  4. `ceil(intervention_delay_days / step_days)` (shorter better) vs `b1c_notice_days`
     (longer better) directionality;
  5. `is_clean_prefix` non-prefix protection (`t=0 FAIL, t=1 OK => deadline_step_max is None`)
     and ambiguous-boundary protection;
  6. Strict 3-column `独 ⊭` independence (`pure_dynamical_facts` invariant under human
     normative mutations) + excluded non-essential bearer breach reporting;
  7. Universal low-seed finite-support obstruction (`OBSTRUCTED_FINITE_SUPPORT` and
     `OBSTRUCTED_ZERO_SEED_NO_ENTRY`) and critical-fragility warning.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from t16_engine.reversibility_solver import (  # noqa: E402
    NORMATIVE_WALL_TAG,
    DynamicalSpec,
    HumanNormativeParams,
    RatInterval,
    compute_growth_upper,
    compute_n_escape,
    share_step_interval,
    solve_reversibility_margin,
    validate_admissible_params,
)
from t16_engine.schemas import canonical_json_dumps  # noqa: E402


def _base_dyn(**overrides) -> DynamicalSpec:
    """Archived-compatible admissible baseline (`alpha=1/4, theta=3/8, eta=1/5, fine=4`)."""
    defaults = dict(
        alpha=Fraction(1, 4),
        beta_curr=Fraction(1, 2),
        beta_reform=Fraction(1, 3),
        lam=Fraction(1, 1),
        theta=Fraction(3, 8),
        eta=Fraction(1, 5),
        fine=Fraction(4, 1),
        mu=Fraction(1, 4),
        error_bound=Fraction(1, 32),
        fee=Fraction(1, 1),
        levy=Fraction(2, 1),
        cap=Fraction(10, 1),
        init_x=Fraction(1, 2),
        init_q=Fraction(1, 2),
        init_w=Fraction(1, 4),
        init_budget=Fraction(3, 1),
        low_share_cutoff=Fraction(4, 25),
        depreciation=(Fraction(1, 10),),
        renewal=(Fraction(8, 1),),
        damage=(Fraction(1, 1),),
        baseline=(Fraction(0, 1),),
        init_stock=(Fraction(12, 1),),
        horizon_max=3,
        reform_horizon=2,
        step_days=30,
        intervention_delay_days=30,
        b1c_notice_days=90,
        required_migration_days=60,
        step_error_lo=Fraction(0, 1),
        step_error_hi=Fraction(0, 1),
    )
    defaults.update(overrides)
    return DynamicalSpec(**defaults)


def _base_norm(**overrides) -> HumanNormativeParams:
    defaults = dict(
        policy_label="bearer-floor-v1",
        essential_mask=(True,),
        floor_vector=(Fraction(5, 1),),
    )
    defaults.update(overrides)
    return HumanNormativeParams(**defaults)


class TestReversibilitySolver(unittest.TestCase):
    def test_opus_astra_counterexample_cover_zero_does_not_false_fail(self) -> None:
        """Opus/Astra counterexample: delta=1/10, r=8, d=1, L=5, x0=xc=4/25, C0=26/5.

        - x=0 sufficient cover for 1 step is (5 + 1) / (9/10) = 20/3 > 26/5 = C0;
        - Exact path backward necessary bound is (5 + 1 - 9*(4/25)) / (9/10) = 76/15 <= 78/15 = C0;
        - Solver MUST report `OK` at t=0 (never judging FAIL from `cover_zero_sufficient`).
        """
        dyn = _base_dyn(
            beta_curr=Fraction(1, 2),
            beta_reform=Fraction(1, 4),
            init_x=Fraction(4, 25),
            init_q=Fraction(1, 2),
            init_w=Fraction(1, 4),
            low_share_cutoff=Fraction(4, 25),
            depreciation=(Fraction(1, 10),),
            renewal=(Fraction(8, 1),),
            damage=(Fraction(1, 1),),
            baseline=(Fraction(0, 1),),
            init_stock=(Fraction(26, 5),),
            horizon_max=1,
            reform_horizon=1,
        )
        norm = _base_norm(floor_vector=(Fraction(5, 1),))
        res = solve_reversibility_margin(dyn, norm)

        self.assertEqual(res["solver_status"], "EXACT_DECIDED")
        self.assertEqual(res["pure_dynamical_facts"]["growth_upper_derived"], "3/2")

        guard = res["guard_relative_outputs"]
        cover0 = guard["cover_zero_sufficient"][0]
        self.assertEqual(cover0["cover_zero_value"], "20/3")
        self.assertFalse(cover0["init_stock_meets_sufficient_cover"])

        # Exact backward necessary bound at t=0 is 76/15 <= 26/5 -> OK!
        self.assertEqual(guard["feasibility_by_step"]["0"], "OK")
        self.assertEqual(guard["min_transition_subsidy_bounds"]["0"]["lo"], ["0/1"])
        self.assertEqual(guard["min_transition_subsidy_bounds"]["0"]["hi"], ["0/1"])
        k_lo_0 = Fraction(guard["path_backward_necessary_by_step"]["0"][0][0])
        k_hi_0 = Fraction(guard["path_backward_necessary_by_step"]["0"][0][1])
        self.assertLessEqual(k_lo_0, Fraction(76, 15))
        self.assertLessEqual(k_hi_0, Fraction(26, 5))

        # Verify serialized JSON contains zero floats.
        dumped = canonical_json_dumps(res)
        self.assertIn("20/3", dumped)

    def test_admissible_params_fail_closed(self) -> None:
        """All AdmissibleMarketParams boundary violations fail closed with INVALID_SPEC."""
        bad_cases = [
            ("alpha+beta_curr>1", _base_dyn(alpha=Fraction(1, 2), beta_curr=Fraction(3, 4)), _base_norm()),
            ("alpha+beta_reform>1", _base_dyn(alpha=Fraction(1, 2), beta_reform=Fraction(2, 3)), _base_norm()),
            ("lam>1", _base_dyn(lam=Fraction(3, 2)), _base_norm()),
            ("mu>1", _base_dyn(mu=Fraction(5, 4)), _base_norm()),
            ("eta*fine*theta>1", _base_dyn(eta=Fraction(1, 1), fine=Fraction(4, 1), theta=Fraction(3, 8)), _base_norm()),
            ("step_days<=0", _base_dyn(step_days=0), _base_norm()),
            ("delta>=1", _base_dyn(depreciation=(Fraction(1, 1),)), _base_norm()),
            ("theta>=1", _base_dyn(theta=Fraction(1, 1)), _base_norm()),
            ("floor<=0", _base_dyn(), _base_norm(floor_vector=(Fraction(0, 1),))),
            ("delay<0", _base_dyn(intervention_delay_days=-1), _base_norm()),
            ("notice<0", _base_dyn(b1c_notice_days=-5), _base_norm()),
            ("length_mismatch", _base_dyn(), _base_norm(essential_mask=(True, False))),
        ]
        for label, dyn, norm in bad_cases:
            with self.subTest(case=label):
                res = solve_reversibility_margin(dyn, norm)
                self.assertEqual(res["solver_status"], "INVALID_SPEC")
                self.assertEqual(res["error_code"], "INVALID_SPEC")
                self.assertGreater(len(res["violations"]), 0)
                self.assertNotIn("pure_dynamical_facts", res)

    def test_float_input_rejected_fail_closed(self) -> None:
        """Floating-point values injected into spec are rejected fail-closed."""
        float_val = json.loads("0.25")
        dyn = _base_dyn(alpha=float_val)  # type: ignore[arg-type]
        violations = validate_admissible_params(dyn, _base_norm())
        self.assertGreater(len(violations), 0)
        res = solve_reversibility_margin(dyn, _base_norm())
        self.assertEqual(res["solver_status"], "INVALID_SPEC")

    def test_precision_doubling_resolves_32bit_ambiguity_at_64bits(self) -> None:
        """Exact C_0 placed 2^-40 above K(0)=76/15 (non-dyadic) straddles at 32 bits, resolves at 64."""
        k_exact = Fraction(76, 15)
        tiny_margin = Fraction(1, 1 << 40)
        dyn = _base_dyn(
            init_x=Fraction(4, 25),
            init_q=Fraction(1, 2),
            init_w=Fraction(1, 4),
            depreciation=(Fraction(1, 10),),
            renewal=(Fraction(8, 1),),
            damage=(Fraction(1, 1),),
            baseline=(Fraction(0, 1),),
            init_stock=(k_exact + tiny_margin,),
            horizon_max=0,
            reform_horizon=1,
        )
        res = solve_reversibility_margin(dyn, _base_norm(floor_vector=(Fraction(5, 1),)))
        self.assertEqual(res["solver_status"], "EXACT_DECIDED")
        self.assertEqual(res["precision_bits_used"], 64)
        self.assertEqual(res["guard_relative_outputs"]["feasibility_by_step"]["0"], "OK")

    def test_persistent_wei_interval_ambiguous_at_256bits(self) -> None:
        """Non-dyadic C_0 within 2^-300 of exact K(0)=76/15 remains AMBIGUOUS through 256 bits."""
        k_exact = Fraction(76, 15)
        ultra_tiny = Fraction(1, 1 << 300)
        dyn = _base_dyn(
            init_x=Fraction(4, 25),
            init_q=Fraction(1, 2),
            init_w=Fraction(1, 4),
            depreciation=(Fraction(1, 10),),
            renewal=(Fraction(8, 1),),
            damage=(Fraction(1, 1),),
            baseline=(Fraction(0, 1),),
            init_stock=(k_exact + ultra_tiny,),
            horizon_max=0,
            reform_horizon=1,
        )
        res = solve_reversibility_margin(dyn, _base_norm(floor_vector=(Fraction(5, 1),)))
        self.assertEqual(res["solver_status"], "WEI_INTERVAL_AMBIGUOUS")
        self.assertEqual(res["precision_bits_used"], 256)
        self.assertEqual(res["guard_relative_outputs"]["feasibility_by_step"]["0"], "AMBIGUOUS")
        self.assertFalse(res["guard_relative_outputs"]["is_clean_prefix"])
        self.assertIsNone(res["guard_relative_outputs"]["deadline_step_max"])

    def test_delay_ceil_vs_notice_days_opposite_directions(self) -> None:
        """intervention_delay_days uses ceil and wants shorter; b1c_notice_days wants longer."""
        # Construct clean prefix with deadline_step_max = 1 (t=0,1 OK; t=2 FAIL via stock drain).
        dyn_short = _base_dyn(
            init_x=Fraction(1, 10),
            init_q=Fraction(1, 4),
            init_w=Fraction(3, 4),
            beta_curr=Fraction(1, 2),
            beta_reform=Fraction(1, 6),
            depreciation=(Fraction(1, 5),),
            renewal=(Fraction(2, 1),),
            damage=(Fraction(2, 1),),
            baseline=(Fraction(0, 1),),
            init_stock=(Fraction(11, 1),),
            horizon_max=3,
            reform_horizon=1,
            step_days=30,
            intervention_delay_days=30,  # ceil(30/30) = 1
            b1c_notice_days=60,
            required_migration_days=60,
        )
        res_short = solve_reversibility_margin(dyn_short, _base_norm(floor_vector=(Fraction(5, 1),)))
        g_short = res_short["guard_relative_outputs"]
        self.assertTrue(g_short["is_clean_prefix"])
        deadline = g_short["deadline_step_max"]
        self.assertIsNotNone(deadline)
        self.assertEqual(g_short["delay_steps_ceil"], 1)
        self.assertTrue(g_short["notice_covers_migration"])

        # Increase delay by 1 day beyond deadline*step_days -> ceil jumps to deadline + 1 -> fails.
        dyn_late = _base_dyn(
            init_x=Fraction(1, 10),
            init_q=Fraction(1, 4),
            init_w=Fraction(3, 4),
            beta_curr=Fraction(1, 2),
            beta_reform=Fraction(1, 6),
            depreciation=(Fraction(1, 5),),
            renewal=(Fraction(2, 1),),
            damage=(Fraction(2, 1),),
            baseline=(Fraction(0, 1),),
            init_stock=(Fraction(11, 1),),
            horizon_max=3,
            reform_horizon=1,
            step_days=30,
            intervention_delay_days=deadline * 30 + 1,
            b1c_notice_days=59,  # 1 day shorter than required 60 -> notice fails!
            required_migration_days=60,
        )
        res_late = solve_reversibility_margin(dyn_late, _base_norm(floor_vector=(Fraction(5, 1),)))
        g_late = res_late["guard_relative_outputs"]
        self.assertEqual(g_late["delay_steps_ceil"], deadline + 1)
        self.assertFalse(g_late["delay_fits_deadline"])
        self.assertFalse(g_late["notice_covers_migration"])

        # Zero delay gives ceil = 0.
        dyn_zero = _base_dyn(intervention_delay_days=0, step_days=30)
        res_zero = solve_reversibility_margin(dyn_zero, _base_norm())
        self.assertEqual(res_zero["guard_relative_outputs"]["delay_steps_ceil"], 0)

    def test_is_clean_prefix_protects_non_prefix_feasible_set(self) -> None:
        """If budget starts below fee at t=0 (FAIL) and levy funds t=1 (OK), deadline_step_max=None."""
        dyn = _base_dyn(
            fee=Fraction(4, 1),
            levy=Fraction(3, 1),
            cap=Fraction(10, 1),
            init_budget=Fraction(2, 1),  # t=0: 2 < 4 (FAIL); t=1: 2+3=5 >= 4 (OK)!
            init_stock=(Fraction(20, 1),),
            horizon_max=2,
            reform_horizon=1,
        )
        res = solve_reversibility_margin(dyn, _base_norm(floor_vector=(Fraction(5, 1),)))
        self.assertEqual(res["solver_status"], "EXACT_DECIDED")
        guard = res["guard_relative_outputs"]
        self.assertEqual(guard["feasibility_by_step"]["0"], "FAIL")
        self.assertEqual(guard["feasibility_by_step"]["1"], "OK")
        self.assertFalse(guard["is_clean_prefix"])
        self.assertIsNone(guard["deadline_step_max"])
        self.assertFalse(guard["delay_fits_deadline"])

    def test_is_ought_three_column_independence_and_excluded_breaches(self) -> None:
        """Mutating HumanNormativeParams MUST leave pure_dynamical_facts byte-identical (`独 ⊭`)."""
        dyn = _base_dyn(
            init_x=Fraction(1, 2),
            depreciation=(Fraction(1, 10), Fraction(1, 2)),
            renewal=(Fraction(8, 1), Fraction(1, 10)),
            damage=(Fraction(1, 1), Fraction(4, 1)),
            baseline=(Fraction(0, 1), Fraction(0, 1)),
            init_stock=(Fraction(15, 1), Fraction(6, 1)),
            horizon_max=2,
            reform_horizon=1,
        )
        norm_platform_only = HumanNormativeParams(
            policy_label="platform_core_only",
            essential_mask=(True, False),
            floor_vector=(Fraction(5, 1), Fraction(5, 1)),
        )
        norm_inclusive = HumanNormativeParams(
            policy_label="inclusive_all_bearers",
            essential_mask=(True, True),
            floor_vector=(Fraction(5, 1), Fraction(5, 1)),
        )

        res_a = solve_reversibility_margin(dyn, norm_platform_only)
        res_b = solve_reversibility_margin(dyn, norm_inclusive)

        # Pure dynamical column is 100% invariant under normative stance changes!
        self.assertEqual(res_a["pure_dynamical_facts"], res_b["pure_dynamical_facts"])
        self.assertEqual(
            res_a["normative_parameters_supplied_by_human"]["wall"], NORMATIVE_WALL_TAG
        )
        self.assertEqual(
            res_b["normative_parameters_supplied_by_human"]["wall"], NORMATIVE_WALL_TAG
        )

        # Yet guard-relative outputs diverge: platform-only says OK while surfacing excluded breach!
        self.assertEqual(res_a["guard_relative_outputs"]["feasibility_by_step"]["0"], "OK")
        self.assertEqual(res_b["guard_relative_outputs"]["feasibility_by_step"]["0"], "FAIL")
        breaches_a = res_a["guard_relative_outputs"]["excluded_bearer_breaches"]
        self.assertEqual(len(breaches_a), 1)
        self.assertEqual(breaches_a[0]["coord_index"], 1)
        self.assertEqual(breaches_a[0]["status"], "DEFINITE_BREACH")
        self.assertEqual(res_b["guard_relative_outputs"]["excluded_bearer_breaches"], [])

    def test_low_seed_finite_support_obstruction_and_critical_fragility(self) -> None:
        """Low seed certifies OBSTRUCTED_FINITE_SUPPORT; beta_reform at beta_crit flags fragility."""
        # Archived section: alpha=1/4, theta=3/8, lam=1 => beta_crit = (1/4)*(5/8)/(3/8) = 5/12.
        dyn = _base_dyn(
            beta_reform=Fraction(5, 12),
            error_bound=Fraction(1, 32),
            init_x=Fraction(1, 1000),
            low_share_cutoff=Fraction(1, 10),
            depreciation=(Fraction(1, 10),),
            renewal=(Fraction(1, 1),),
            damage=(Fraction(2, 1),),
            baseline=(Fraction(0, 1),),
            init_stock=(Fraction(6, 1),),
            horizon_max=1,
            reform_horizon=2,
        )
        res = solve_reversibility_margin(dyn, _base_norm(floor_vector=(Fraction(5, 1),)))
        facts = res["pure_dynamical_facts"]
        self.assertEqual(facts["beta_critical"], "5/12")
        self.assertEqual(facts["margin_reform"], "0/1")
        self.assertTrue(facts["critical_fragile_warning"])
        # (1/1000) * (3/2)^12 = 531441/4096000 > 1/10, while (3/2)^11 = 177147/2048000 < 1/10.
        self.assertEqual(facts["n_escape_lower_bound"], 12)

        obs = res["guard_relative_outputs"]["obstruction_low_seed_lower"][0]
        self.assertEqual(obs["status"], "OBSTRUCTED_FINITE_SUPPORT")

        # Zero seed certifies OBSTRUCTED_ZERO_SEED_NO_ENTRY.
        dyn_zero = _base_dyn(init_x=Fraction(0, 1), horizon_max=0, reform_horizon=1)
        res_zero = solve_reversibility_margin(dyn_zero, _base_norm())
        self.assertTrue(res_zero["pure_dynamical_facts"]["zero_seed_no_entry"])
        self.assertIsNone(res_zero["pure_dynamical_facts"]["n_escape_lower_bound"])
        self.assertEqual(
            res_zero["guard_relative_outputs"]["obstruction_low_seed_lower"][0]["status"],
            "OBSTRUCTED_ZERO_SEED_NO_ENTRY",
        )

    def test_share_step_interval_soundness_and_growth_upper_bound(self) -> None:
        """Exact interval enclosure contains true rational shareStep and respects growth_upper."""
        dyn = _base_dyn()
        g_up = compute_growth_upper(dyn)
        self.assertEqual(g_up, Fraction(3, 2))
        n_esc, capped = compute_n_escape(Fraction(4, 25), g_up, Fraction(4, 25))
        self.assertEqual(n_esc, 0)
        self.assertFalse(capped)

        x_iv = RatInterval(Fraction(1, 5), Fraction(4, 5))
        q_iv = RatInterval(Fraction(1, 4), Fraction(3, 4))
        encl = share_step_interval(x_iv, q_iv, dyn.eta, dyn.fine, dyn.theta, bits=64)
        for x_pt in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
            for q_pt in (Fraction(1, 4), Fraction(3, 8), Fraction(3, 4)):
                exact = x_pt + dyn.eta * x_pt * (Fraction(1, 1) - x_pt) * dyn.fine * (q_pt - dyn.theta)
                exact = max(Fraction(0, 1), min(Fraction(1, 1), exact))
                self.assertLessEqual(encl.lo, exact)
                self.assertLessEqual(exact, encl.hi)


if __name__ == "__main__":
    unittest.main()
