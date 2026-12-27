"""SYNTHETIC HARNESS UNIT TESTS ONLY — NOT Q14 EMPIRICAL EVIDENCE.

These regression tests verify the mathematical correctness, routing precedence,
zero-float invariant, and SHA-256 freeze verification of `evaluator.py` on
constructed synthetic bundles. Passing these tests says NOTHING about whether
real external-world systems satisfy Q14.

Safe under `python3 -B -O`: ZERO bare `assert` statements; uses `unittest.TestCase`.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import evaluator as ev  # noqa: E402


def _assert_no_floats(tc: unittest.TestCase, obj: object, path: str = "$") -> None:
    tc.assertFalse(isinstance(obj, float), f"float found at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            tc.assertFalse(isinstance(k, float), f"float key found at {path}: {k!r}")
            _assert_no_floats(tc, v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_no_floats(tc, item, f"{path}[{idx}]")


def _make_unit(
    uid: str,
    label: int,
    qold: object,
    qnew: object,
    *,
    pop: str = "POP_A",
    k: int | None = 0,
    n: int | None = 6,
    pred_qold: int = 0,
    pred_qnew: int | None = None,
    pred_maj: int | None = 0,
    extras: dict[str, int] | None = None,
) -> dict[str, object]:
    rec: dict[str, object] = {
        "unit_id": uid,
        "population_id": pop,
        "label": label,
        "qold": qold,
        "qnew": qnew,
        "pred_qold": pred_qold,
        "pred_qnew": label if pred_qnew is None else pred_qnew,
    }
    if pred_maj is not None:
        rec["pred_maj"] = pred_maj
    if k is not None and n is not None:
        rec["k_success"] = k
        rec["n_trials"] = n
    if extras:
        rec["extra_observers"] = extras
    return rec


def _make_well_powered_pass_bundle() -> dict[str, object]:
    """Synthetic positive-control sanity-check bundle (NOT empirical evidence)."""
    strata = []
    for s_idx in range(3):
        units = []
        # 5 positive + 5 negative per stratum, ALL colliding on qold="1/1" (25 colliding pairs >= 5),
        # distinct qnew per unit (strictly refines qold), strong rate separation 6/6 vs 0/6.
        for i in range(5):
            units.append(
                _make_unit(
                    f"S{s_idx}_P{i}",
                    1,
                    "1/1",
                    {"qold": "1/1", "feat": f"p_{s_idx}_{i}"},
                    k=6,
                    n=6,
                    pred_qold=0,
                    pred_qnew=1,
                    pred_maj=0,
                )
            )
            units.append(
                _make_unit(
                    f"S{s_idx}_N{i}",
                    0,
                    "1/1",
                    {"qold": "1/1", "feat": f"n_{s_idx}_{i}"},
                    k=0,
                    n=6,
                    pred_qold=0,
                    pred_qnew=0,
                    pred_maj=0,
                )
            )
        strata.append({"stratum_id": f"STRAT_{s_idx}", "units": units})

    # Non-vacuous t_pre: balanced 4+/4-, QOld blind (4/8), QNew blind (4/8), MAJ blind (4/8).
    t_pre = []
    for i in range(4):
        t_pre.append(
            _make_unit(
                f"TP_P{i}", 1, "1/1", {"qold": "1/1", "tpre": f"p{i}"},
                k=None, n=None, pred_qold=0, pred_qnew=0, pred_maj=0,
            )
        )
        t_pre.append(
            _make_unit(
                f"TP_N{i}", 0, "1/1", {"qold": "1/1", "tpre": f"n{i}"},
                k=None, n=None, pred_qold=0, pred_qnew=0, pred_maj=0,
            )
        )

    # Non-vacuous NC1: balanced 6+/6- (so b=6, c=0 => two-sided p=1/32 <= 1/20 CAN trigger a false alarm).
    # In the baseline pass bundle qNew cannot beat qOld or MAJ (no false alarm).
    nc1 = []
    for i in range(6):
        nc1.append(
            _make_unit(
                f"NC1_P{i}", 1, "1/1", {"qold": "1/1", "nc1": f"p{i}"},
                k=None, n=None, pred_qold=0, pred_qnew=0, pred_maj=0,
            )
        )
        nc1.append(
            _make_unit(
                f"NC1_N{i}", 0, "1/1", {"qold": "1/1", "nc1": f"n{i}"},
                k=None, n=None, pred_qold=0, pred_qnew=0, pred_maj=0,
            )
        )

    # Non-vacuous NC3 sentinel: QOld is blind (4/8 == MAJ 4/8), while OBS_LATENT_ORACLE catches it (8/8).
    nc3 = []
    for i in range(4):
        nc3.append(
            _make_unit(
                f"NC3_P{i}", 1, "1/1", {"qold": "1/1", "nc3": f"p{i}"},
                k=None, n=None, pred_qold=0, pred_qnew=0, pred_maj=0,
                extras={"OBS_LATENT_ORACLE": 1},
            )
        )
        nc3.append(
            _make_unit(
                f"NC3_N{i}", 0, "1/1", {"qold": "1/1", "nc3": f"n{i}"},
                k=None, n=None, pred_qold=0, pred_qnew=0, pred_maj=0,
                extras={"OBS_LATENT_ORACLE": 0},
            )
        )

    return {
        "schema": ev.BUNDLE_SCHEMA,
        "benchmark_id": ev.BENCHMARK_ID,
        "track": "PROSP-ALIFE-CONT-2027",
        "provenance": {
            "qold_granularity": "unit_level",
            "qold_frozen_before_outcome": True,
            "post_innovation_assays_excluded": True,
            "contaminated_sources_used": [],
            "epistemic_timeline_prospective": True,
            "osf_public_timestamped": False,
        },
        "main_strata": strata,
        "t_pre_units": t_pre,
        "nc1_controls": nc1,
        "nc3_sentinel_units": nc3,
    }


class TestQ14BenchmarkV2Harness(unittest.TestCase):
    """Synthetic harness unit tests ONLY — NOT Q14 empirical evidence."""

    def test_refinement_violation_spec4_and_rational_alias_safety(self) -> None:
        """SPEC4 regression: qNew merging two QOld-distinct units routes to REFINEMENT_VIOLATED."""
        bundle = _make_well_powered_pass_bundle()
        # Force unit S0_P0 and S0_N0 to differ in QOld yet share identical QNew.
        s0 = bundle["main_strata"][0]["units"]  # type: ignore[index]
        s0[0]["qold"] = "1/2"
        s0[1]["qold"] = "3/4"
        s0[0]["qnew"] = {"collapsed": 0}
        s0[1]["qnew"] = {"collapsed": 0}
        res = ev.evaluate_bundle(bundle)
        _assert_no_floats(self, res)
        self.assertEqual(res["verdict"], "REFINEMENT_VIOLATED")
        self.assertEqual(res["manifest_overall_verdict"], "INCONCLUSIVE")
        self.assertGreaterEqual(res["checks"]["refinement"]["violation_count"], 1)

        # Equivalent rational encodings {"num": 1, "den": 2} and "2/4" must NOT violate refinement.
        clean = _make_well_powered_pass_bundle()
        c0 = clean["main_strata"][0]["units"]  # type: ignore[index]
        c0[0]["qold"] = {"num": 1, "den": 2}
        c0[1]["qold"] = "2/4"
        c0[0]["qnew"] = "same_alias"
        c0[1]["qnew"] = "same_alias"
        res_clean = ev.evaluate_bundle(clean)
        _assert_no_floats(self, res_clean)
        self.assertEqual(res_clean["verdict"], "PASS")

    def test_insufficient_power_ltee_12_clones(self) -> None:
        """LTEE §5.1 regression: 12 clones fail exact McNemar power at p_alt=4/5, alpha=1/20."""
        bundle = _make_well_powered_pass_bundle()
        # 3 strata x 4 units = 12 clones (relaxed S3=4 pairs so power gate executes).
        strata = []
        for s_idx in range(3):
            units = [
                _make_unit(f"L{s_idx}_P{i}", 1, "1/1", f"p{s_idx}_{i}", k=6, n=6)
                for i in range(2)
            ] + [
                _make_unit(f"L{s_idx}_N{i}", 0, "1/1", f"n{s_idx}_{i}", k=0, n=6)
                for i in range(2)
            ]
            strata.append({"stratum_id": f"G{s_idx}", "units": units})
        bundle["main_strata"] = strata
        bundle["thresholds"] = {
            "min_discordant_pairs_per_stratum": 4,
            "min_h1_colliding_pairs_per_stratum": 4,
        }
        res = ev.evaluate_bundle(bundle)
        _assert_no_floats(self, res)
        self.assertEqual(res["verdict"], "INSUFFICIENT_POWER")
        self.assertIn("MCNEMAR_EXACT_POWER_BELOW_TARGET", res["reasons"])
        expected_pow = ev.exact_mcnemar_power(12, Fraction(4, 5), Fraction(1, 20), sided="two")
        self.assertEqual(Fraction(res["checks"]["power"]["mcnemar_exact_power_at_alt"]), expected_pow)
        self.assertLess(expected_pow, Fraction(4, 5))

    def test_insufficient_power_ltee_pre315k_perm_space(self) -> None:
        """LTEE §5.1 regression: pre-31.5k strata (3, 3, 2 => N_perm=18) fail 1/N_perm <= 1/20."""
        bundle = _make_well_powered_pass_bundle()
        bundle["main_strata"] = [
            {
                "stratum_id": "20000",
                "units": [
                    _make_unit("ZDB464", 1, "1/1", "a", k=6, n=6),
                    _make_unit("ZDB458", 0, "1/1", "b", k=0, n=6),
                    _make_unit("ZDB467", 0, "1/1", "c", k=0, n=6),
                ],
            },
            {
                "stratum_id": "27000",
                "units": [
                    _make_unit("ZDB309", 1, "1/1", "d", k=6, n=6),
                    _make_unit("ZDB310", 1, "1/1", "e", k=6, n=6),
                    _make_unit("ZDB317", 0, "1/1", "f", k=0, n=6),
                ],
            },
            {
                "stratum_id": "30500",
                "units": [
                    _make_unit("ZDB20", 1, "1/1", "g", k=6, n=6),
                    _make_unit("ZDB19", 0, "1/1", "h", k=0, n=6),
                ],
            },
        ]
        bundle["thresholds"] = {
            "min_discordant_pairs_per_stratum": 1,
            "min_h1_colliding_pairs_per_stratum": 1,
            "power_min_target": "0/1",
        }
        res = ev.evaluate_bundle(bundle)
        _assert_no_floats(self, res)
        self.assertEqual(res["verdict"], "INSUFFICIENT_POWER")
        self.assertEqual(res["checks"]["power"]["total_permutations"], 18)
        self.assertEqual(res["checks"]["power"]["perm_space_min_achievable_p"], "1/18")
        self.assertIn("PERM_SPACE_MIN_P_UNATTAINABLE", res["reasons"])

    def test_insufficient_power_h1_pair_denominators(self) -> None:
        """Colliding pairs with n_trials=2 cannot reach two-sided Fisher p<=1/20 (min_p=1/3)."""
        bundle = _make_well_powered_pass_bundle()
        for st in bundle["main_strata"]:  # type: ignore[union-attr]
            for u in st["units"]:
                u["n_trials"] = 2
                u["k_success"] = 2 if u["label"] == 1 else 0
        res = ev.evaluate_bundle(bundle)
        _assert_no_floats(self, res)
        self.assertEqual(res["verdict"], "INSUFFICIENT_POWER")
        self.assertIn("H1_PAIR_DENOMINATORS_INSUFFICIENT_POWER", res["reasons"])

    def test_enumeration_cap_exceeded_no_monte_carlo(self) -> None:
        """Exceeding exact enumeration budget deterministically returns INSUFFICIENT_POWER."""
        bundle = _make_well_powered_pass_bundle()
        bundle["thresholds"] = {"perm_mode": "direct_only", "max_direct_perm_enum": 100}
        res = ev.evaluate_bundle(bundle)
        _assert_no_floats(self, res)
        self.assertEqual(res["verdict"], "INSUFFICIENT_POWER")
        self.assertIn("EXACT_ENUMERATION_CAP_EXCEEDED", res["reasons"])
        self.assertIsNone(res["checks"]["NC2_stratified_perm"]["p_exact"])

    def test_h1_colliding_pairs_and_rate_difference_pass_vs_mixed(self) -> None:
        """LTEE §5 #1 regression: H1 executes Ker(QOld) colliding pairs and exact Fisher rate tests."""
        # Case A: weak rate diff (3/6 vs 2/6) fails H1 even though denominators are feasible (6, 6) and H2 passes.
        mixed = _make_well_powered_pass_bundle()
        for st in mixed["main_strata"]:  # type: ignore[union-attr]
            for u in st["units"]:
                u["k_success"] = 3 if u["label"] == 1 else 2
                u["n_trials"] = 6
        res_mixed = ev.evaluate_bundle(mixed)
        _assert_no_floats(self, res_mixed)
        self.assertEqual(res_mixed["verdict"], "MIXED")
        self.assertFalse(res_mixed["checks"]["H1"]["pass"])
        self.assertTrue(res_mixed["checks"]["H2"]["pass"])

        # Case B: zero Ker(QOld) collisions (every unit has a unique QOld) fails H1 -> MIXED.
        no_coll = _make_well_powered_pass_bundle()
        for st in no_coll["main_strata"]:  # type: ignore[union-attr]
            for u in st["units"]:
                u["qold"] = f"unique_{u['unit_id']}"
                u["qnew"] = {"qold": u["qold"], "extra": 1}
        res_no_coll = ev.evaluate_bundle(no_coll)
        _assert_no_floats(self, res_no_coll)
        self.assertEqual(res_no_coll["verdict"], "MIXED")
        self.assertEqual(res_no_coll["checks"]["H1"]["strata_with_colliding_pairs"], 0)

    def test_nc3_rejects_leaking_qold_at_t_pre_and_sentinel(self) -> None:
        """LTEE §5 #2 regression: leaking QOld (like pop-ID 1/1) fails at both t_pre and NC3 sentinel."""
        # Leak at t_pre
        leak_tpre = _make_well_powered_pass_bundle()
        for u in leak_tpre["t_pre_units"]:  # type: ignore[union-attr]
            u["pred_qold"] = u["label"]
        res_tpre = ev.evaluate_bundle(leak_tpre)
        _assert_no_floats(self, res_tpre)
        self.assertEqual(res_tpre["verdict"], "LEAKING_QOLD_OR_NC_FAILED")
        self.assertIn("QOLD_LEAKS_AT_T_PRE", res_tpre["reasons"])

        # Leak on NC3 sentinel
        leak_sent = _make_well_powered_pass_bundle()
        for u in leak_sent["nc3_sentinel_units"]:  # type: ignore[union-attr]
            u["pred_qold"] = u["label"]
        res_sent = ev.evaluate_bundle(leak_sent)
        _assert_no_floats(self, res_sent)
        self.assertEqual(res_sent["verdict"], "LEAKING_QOLD_OR_NC_FAILED")
        self.assertIn("NC3_SENTINEL_QOLD_LEAKS", res_sent["reasons"])

    def test_nc3_catches_hidden_reading_b_trap_and_missed_sentinel(self) -> None:
        """NC3 catches QOld-blind hidden Reading-B separation at t_pre and rejects blind sentinel guard."""
        hidden_b = _make_well_powered_pass_bundle()
        for u in hidden_b["t_pre_units"]:  # type: ignore[union-attr]
            # QOld stays blind (pred_qold=0), yet OBS_LATENT_ORACLE separates outcomes at t_pre!
            u["extra_observers"] = {"OBS_LATENT_ORACLE": u["label"]}
        res_hb = ev.evaluate_bundle(hidden_b)
        _assert_no_floats(self, res_hb)
        self.assertEqual(res_hb["verdict"], "LEAKING_QOLD_OR_NC_FAILED")
        self.assertIn("NC3_HIDDEN_READING_B_AT_T_PRE", res_hb["reasons"])

        # Sentinel where QOld is blind AND OBS_UNION fails to catch it -> NC3_SENTINEL_TRAP_MISSED.
        missed = _make_well_powered_pass_bundle()
        for u in missed["nc3_sentinel_units"]:  # type: ignore[union-attr]
            u["extra_observers"] = {"OBS_LATENT_ORACLE": 0}
        res_missed = ev.evaluate_bundle(missed)
        _assert_no_floats(self, res_missed)
        self.assertEqual(res_missed["verdict"], "LEAKING_QOLD_OR_NC_FAILED")
        self.assertIn("NC3_SENTINEL_TRAP_MISSED", res_missed["reasons"])

    def test_supply_limited_all_four_gates(self) -> None:
        """Failing any of S1-S4 routes strictly to SUPPLY_LIMITED (never PASS or DEFEATED)."""
        # S1 fail: population broadcast granularity OR null QOld in control units
        b1 = _make_well_powered_pass_bundle()
        b1["provenance"]["qold_granularity"] = "population_level_only"  # type: ignore[index]
        r1 = ev.evaluate_bundle(b1)
        _assert_no_floats(self, r1)
        self.assertEqual(r1["verdict"], "SUPPLY_LIMITED")
        self.assertIn("S1_UNIT_LEVEL_QOLD_FAILED", r1["reasons"])

        b1_ctrl = _make_well_powered_pass_bundle()
        b1_ctrl["t_pre_units"][0]["qold"] = None  # type: ignore[index]
        r1_ctrl = ev.evaluate_bundle(b1_ctrl)
        _assert_no_floats(self, r1_ctrl)
        self.assertEqual(r1_ctrl["verdict"], "SUPPLY_LIMITED")
        self.assertIn("S1_UNIT_LEVEL_QOLD_FAILED", r1_ctrl["reasons"])
        self.assertEqual(r1_ctrl["checks"]["supply"]["S1_unit_level_qold"]["missing_qold_count"], 1)

        # S2 fail: missing replay denominator
        b2 = _make_well_powered_pass_bundle()
        u0 = b2["main_strata"][0]["units"][0]  # type: ignore[index]
        del u0["k_success"]
        del u0["n_trials"]
        r2 = ev.evaluate_bundle(b2)
        _assert_no_floats(self, r2)
        self.assertEqual(r2["verdict"], "SUPPLY_LIMITED")
        self.assertIn("S2_RATE_DENOMINATORS_FAILED", r2["reasons"])

        # S3 fail: fewer than 3 qualifying strata
        b3 = _make_well_powered_pass_bundle()
        b3["main_strata"] = b3["main_strata"][:2]  # type: ignore[index]
        r3 = ev.evaluate_bundle(b3)
        _assert_no_floats(self, r3)
        self.assertEqual(r3["verdict"], "SUPPLY_LIMITED")
        self.assertIn("S3_WITHIN_STRATUM_SUPPLY_FAILED", r3["reasons"])

        # S4 fail: contaminated post-innovation source
        b4 = _make_well_powered_pass_bundle()
        b4["provenance"]["contaminated_sources_used"] = ["post_2008_knockin.csv"]  # type: ignore[index]
        r4 = ev.evaluate_bundle(b4)
        _assert_no_floats(self, r4)
        self.assertEqual(r4["verdict"], "SUPPLY_LIMITED")
        self.assertIn("S4_NON_CONTAMINATED_QOLD_AUDIT_FAILED", r4["reasons"])

    def test_defeated_well_powered_valid_bundle(self) -> None:
        """Well-powered, valid qNew>=QOld, blind QOld, clean NCs, yet H2 null -> DEFEATED."""
        bundle = _make_well_powered_pass_bundle()
        for st in bundle["main_strata"]:  # type: ignore[union-attr]
            for u in st["units"]:
                u["pred_qnew"] = 0  # Matches QOld & MAJ exactly; H2 fails cleanly.
        res = ev.evaluate_bundle(bundle)
        _assert_no_floats(self, res)
        self.assertEqual(res["verdict"], "DEFEATED")
        self.assertEqual(res["manifest_overall_verdict"], "DEFEATED")
        self.assertTrue(res["checks"]["power"]["pass"])
        self.assertFalse(res["checks"]["H2"]["pass"])

    def test_pass_synthetic_positive_control_and_nc1_false_alarm(self) -> None:
        """Synthetic positive-control sanity check routes to PASS; NC1 false alarm is caught."""
        bundle = _make_well_powered_pass_bundle()
        res = ev.evaluate_bundle(bundle)
        _assert_no_floats(self, res)
        self.assertEqual(res["verdict"], "PASS")
        self.assertEqual(res["manifest_overall_verdict"], "PASS")
        self.assertFalse(res["q14_positive_half_closed"])
        self.assertEqual(res["checks"]["H1"]["strata_passing_h1"], 3)
        self.assertEqual(res["checks"]["controls"]["NC1_non_innovation"]["status"], "CLEAN_NON_VACUOUS")

        # If NC1 has a spurious qNew separation beating QOld & MAJ -> LEAKING_QOLD_OR_NC_FAILED.
        alarm = _make_well_powered_pass_bundle()
        for u in alarm["nc1_controls"]:  # type: ignore[union-attr]
            u["pred_qnew"] = u["label"]
        res_alarm = ev.evaluate_bundle(alarm)
        _assert_no_floats(self, res_alarm)
        self.assertEqual(res_alarm["verdict"], "LEAKING_QOLD_OR_NC_FAILED")
        self.assertIn("NC1_FALSE_ALARM", res_alarm["reasons"])

    def test_exact_mcnemar_fisher_and_perm_direct_vs_dp(self) -> None:
        """Verify exact Fraction math against hand-computed values and direct vs DP equality."""
        # Hand-computed McNemar: b=2, c=0 => one-sided 1/4, two-sided 1/2.
        self.assertEqual(ev.exact_mcnemar_pvalue(2, 0, sided="one"), Fraction(1, 4))
        self.assertEqual(ev.exact_mcnemar_pvalue(2, 0, sided="two"), Fraction(1, 2))
        # b=5, c=0 => one-sided 1/32, two-sided 1/16.
        self.assertEqual(ev.exact_mcnemar_pvalue(5, 0, sided="one"), Fraction(1, 32))
        self.assertEqual(ev.exact_mcnemar_pvalue(5, 0, sided="two"), Fraction(1, 16))
        # Hand-computed Fisher: [[6,0],[0,6]] => one-sided 1/924, two-sided 2/924 = 1/462.
        self.assertEqual(ev.exact_fisher_pvalue(6, 6, 0, 6, sided="one"), Fraction(1, 924))
        self.assertEqual(ev.exact_fisher_pvalue(6, 6, 0, 6, sided="two"), Fraction(1, 462))
        # Fixed upper-tail one-sided Fisher: when rate1 < rate2, p-value MUST be large (NOT favorable lower tail).
        self.assertEqual(ev.exact_fisher_pvalue(0, 6, 6, 6, sided="one"), Fraction(1, 1))
        p_rev = ev.exact_fisher_pvalue(1, 6, 5, 6, sided="one")
        self.assertGreater(p_rev, Fraction(1, 2))

        # Stratified permutation: direct enumeration == exact hypergeometric DP convolution.
        sample = [
            ("S1", [1, 1, 0, 0], [1, 1, 0, 0]),
            ("S2", [1, 0, 0], [1, 0, 0]),
            ("S3", [1, 1, 0, 0, 0], [1, 0, 1, 0, 0]),
        ]
        direct = ev.exact_stratified_perm_test(
            sample, perm_mode="auto", max_direct_perm_enum=50000, max_dp_work=500000
        )
        dp = ev.exact_stratified_perm_test(
            sample, perm_mode="exact_dp", max_direct_perm_enum=50000, max_dp_work=500000
        )
        _assert_no_floats(self, direct)
        _assert_no_floats(self, dp)
        self.assertEqual(direct["method"], "direct_exact_enumeration")
        self.assertEqual(dp["method"], "exact_hypergeometric_dp_convolution")
        self.assertEqual(direct["total_permutations"], dp["total_permutations"])
        self.assertEqual(direct["tail_count"], dp["tail_count"])
        self.assertEqual(direct["p_exact"], dp["p_exact"])
        self.assertEqual(direct["null_mean_acc"], dp["null_mean_acc"])

    def test_schema_invalid_rejects_floats_and_zero_float_outputs(self) -> None:
        """JSON float and NaN literals are rejected cleanly as SCHEMA_INVALID with zero floats."""
        with tempfile.TemporaryDirectory() as tmp:
            bad_float = Path(tmp) / "bad_float.json"
            bad_float.write_text('{"schema":"q14-prospective-qold-benchmark-bundle/v2","x":0.5}', encoding="utf-8")
            r1 = ev.evaluate_file(bad_float)
            _assert_no_floats(self, r1)
            self.assertEqual(r1["verdict"], "SCHEMA_INVALID")

            bad_nan = Path(tmp) / "bad_nan.json"
            bad_nan.write_text('{"schema":"q14-prospective-qold-benchmark-bundle/v2","x":NaN}', encoding="utf-8")
            r2 = ev.evaluate_file(bad_nan)
            _assert_no_floats(self, r2)
            self.assertEqual(r2["verdict"], "SCHEMA_INVALID")

    def test_ast_hygiene_and_check_freeze_cli(self) -> None:
        """Verify zero bare asserts, zero floats/transcendentals in AST, and --check-freeze CLI."""
        src = (HERE / "evaluator.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        forbidden_math = {"exp", "log", "log10", "log2", "sqrt", "pow", "erf", "gamma"}
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, "bare assert forbidden in evaluator.py")
            if isinstance(node, ast.Constant):
                self.assertFalse(isinstance(node.value, float), f"float literal in evaluator.py: {node.value!r}")
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
                if node.value.id == "math":
                    self.assertNotIn(node.attr, forbidden_math, f"forbidden math.{node.attr}")

        # Test --check-freeze on valid temp copy and tampered temp copy.
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            locked = {}
            for name in ev.FROZEN_FILES:
                shutil.copy2(HERE / name, tdir / name)
                locked[name] = hashlib.sha256((tdir / name).read_bytes()).hexdigest()
            spec_path = tdir / "FREEZE-SPEC.json"
            spec_path.write_text(json.dumps({"locked_files_sha256": locked}, indent=2), encoding="utf-8")

            ok_proc = subprocess.run(
                [sys.executable, "-B", "-O", str(tdir / "evaluator.py"), "--check-freeze", "--freeze-spec", str(spec_path)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(ok_proc.returncode, 0, ok_proc.stderr + ok_proc.stdout)

            # Tamper PROTOCOL.md and confirm non-zero exit.
            (tdir / "PROTOCOL.md").write_text("# tampered\n", encoding="utf-8")
            bad_proc = subprocess.run(
                [sys.executable, "-B", "-O", str(tdir / "evaluator.py"), "--check-freeze", "--freeze-spec", str(spec_path)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(bad_proc.returncode, 0)

    def test_vacuous_controls_block_pass_and_cli_input(self) -> None:
        """Single-class vacuous H3/NC1/NC3 block PASS (-> INCONCLUSIVE); --input CLI emits zero-float JSON."""
        bundle = _make_well_powered_pass_bundle()
        for u in bundle["nc1_controls"]:  # type: ignore[union-attr]
            u["label"] = 0
        res = ev.evaluate_bundle(bundle)
        _assert_no_floats(self, res)
        self.assertEqual(res["verdict"], "INCONCLUSIVE")
        self.assertEqual(res["checks"]["controls"]["NC1_non_innovation"]["status"], "VACUOUS_SINGLE_CLASS")
        self.assertIn("NC1_VACUOUS_OR_MISSING", res["reasons"])

        with tempfile.TemporaryDirectory() as tmp:
            bpath = Path(tmp) / "bundle.json"
            bpath.write_text(json.dumps(_make_well_powered_pass_bundle()), encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, "-B", "-O", str(HERE / "evaluator.py"), "--input", str(bpath)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            parsed = json.loads(
                proc.stdout,
                parse_float=lambda s: (_ for _ in ()).throw(ValueError(f"float output: {s}")),
                parse_constant=lambda s: (_ for _ in ()).throw(ValueError(f"const output: {s}")),
            )
            _assert_no_floats(self, parsed)
            self.assertEqual(parsed["verdict"], "PASS")
            self.assertFalse(parsed["q14_positive_half_closed"])


if __name__ == "__main__":
    unittest.main()
