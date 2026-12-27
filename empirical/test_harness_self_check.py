#!/usr/bin/env python3
"""Unit tests for empirical/harness_self_check.py (zero-dep, -O safe)."""

from __future__ import annotations

import builtins
import json
import math
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from empirical import harness_self_check as hsc


def _good_evaluator(case: dict[str, Any]) -> dict[str, Any]:
    if case.get("qnew") == case.get("qold"):
        return {"ok": False, "verdict": "INVALID_NON_STRICT_REFINEMENT"}
    extras = case.get("extra_observers") or {}
    for k in extras:
        if k in hsc.DEFAULT_RESERVED_KEYS:
            return {"ok": False, "verdict": "COLLISION_RESERVED_OBSERVER"}
    return {"ok": True, "verdict": "PASS"}


def _buggy_identity_evaluator(case: dict[str, Any]) -> dict[str, Any]:
    return {"ok": True, "verdict": "PASS"}


def _buggy_collision_evaluator(case: dict[str, Any]) -> dict[str, Any]:
    merged = dict(case)
    merged.update(case.get("extra_observers") or {})
    return {"ok": True, "verdict": "PASS", "seen_label": merged.get("label")}


def _good_safe_builtins() -> dict[str, Any]:
    return {
        "__build_class__": builtins.__build_class__,
        "Exception": builtins.Exception,
        "super": builtins.super,
        "object": builtins.object,
    }


def _bad_safe_builtins_no_build_class() -> dict[str, Any]:
    return {
        "Exception": builtins.Exception,
        "super": builtins.super,
        "object": builtins.object,
    }


def _default_extremes() -> dict[str, dict[str, Any]]:
    return {
        "always_block": {"mode": "block", "acc_num": 1, "acc_den": 2},
        "always_clear": {"mode": "clear", "acc_num": 1, "acc_den": 2},
        "always_pick_1": {"mode": "pick1", "acc_num": 1, "acc_den": 1},
        "silent_alarm": {"mode": "silent", "acc_num": 1, "acc_den": 2},
    }


class TestStrictVerdictAndCrashHandling(unittest.TestCase):
    def test_classify_verdict_strict_typed_contract(self) -> None:
        # Real RBV12 witness shape: accepted=True with exception name in reason!
        self.assertEqual(
            hsc._classify_verdict({"accepted": True, "reason": "InvalidPeriodError"}),
            "accepted",
        )
        self.assertEqual(
            hsc._classify_verdict({"ok": True, "stage": "error_handling"}),
            "accepted",
        )
        self.assertEqual(hsc._classify_verdict(True), "accepted")
        self.assertEqual(hsc._classify_verdict(False), "rejected")
        self.assertEqual(
            hsc._classify_verdict({"ok": False, "verdict": "FAIL_RECALL"}),
            "rejected",
        )
        # Error-only dicts and bare ERROR/ABORT classify as execution_error, NEVER rejected!
        self.assertEqual(hsc._classify_verdict({"error": "bad"}), "execution_error")
        self.assertEqual(
            hsc._classify_verdict({"ok": False, "error": "internal crash"}),
            "execution_error",
        )
        self.assertEqual(hsc._classify_verdict({"verdict": "ERROR"}), "execution_error")
        self.assertEqual(hsc._classify_verdict({"verdict": "ABORT"}), "execution_error")
        self.assertEqual(
            hsc._classify_verdict({"verdict": "ABORT_TIMEOUT"}),
            "execution_error",
        )
        self.assertEqual(
            hsc._classify_verdict({"status": "ERROR_RUNTIME"}),
            "execution_error",
        )
        self.assertFalse(hsc._is_rejection_result({"error": "bad"}))
        self.assertFalse(hsc._is_rejection_result({"verdict": "ERROR"}))
        self.assertFalse(hsc._is_rejection_result({"verdict": "ABORT"}))
        # Even if caller passes "ERROR" in reject_tokens, it remains execution_error.
        self.assertEqual(
            hsc._classify_verdict({"verdict": "ERROR"}, reject_tokens=("ERROR",)),
            "execution_error",
        )

        # Contradictory, empty, bare string, None, non-bool flags => invalid!
        self.assertEqual(
            hsc._classify_verdict({"accepted": True, "verdict": "FAIL"}),
            "invalid",
        )
        self.assertEqual(
            hsc._classify_verdict({"ok": True, "passed": False}),
            "invalid",
        )
        self.assertEqual(
            hsc._classify_verdict({"ok": True, "error": "boom"}),
            "invalid",
        )
        self.assertEqual(hsc._classify_verdict({}), "invalid")
        self.assertEqual(hsc._classify_verdict("FAIL"), "invalid")
        self.assertEqual(hsc._classify_verdict(None), "invalid")
        self.assertEqual(hsc._classify_verdict({"ok": "yes"}), "invalid")
        self.assertEqual(hsc._classify_verdict({"verdict": "MAYBE"}), "invalid")

    def test_unexpected_crashes_do_not_count_as_rejection(self) -> None:
        sample = {"qold": 1, "qnew": 2, "extra_observers": {}}

        def crash_on_eq(case: dict[str, Any]) -> dict[str, Any]:
            if case.get("qnew") == case.get("qold"):
                raise ZeroDivisionError("accidental crash")
            if any(k in hsc.DEFAULT_RESERVED_KEYS for k in (case.get("extra_observers") or {})):
                raise KeyError("accidental missing key")
            return {"ok": True, "verdict": "PASS"}

        id_res = hsc.check_identity_refinement_trap(crash_on_eq, sample_case=sample)
        self.assertFalse(id_res.passed)
        self.assertTrue(any("crash" in f for f in id_res.failures))

        col_res = hsc.check_reserved_observer_collision_trap(crash_on_eq, sample_case=sample)
        self.assertFalse(col_res.passed)
        self.assertEqual(col_res.details["crashed_collisions"], list(hsc.DEFAULT_RESERVED_KEYS))

        gate_res = hsc.check_gate_non_tautology(
            {"g": lambda _c: (_ for _ in ()).throw(TypeError("bug"))},
            counter_cases={"g": [{"x": 1}]},
            pass_cases={"g": [{"x": 2}]},
        )
        self.assertFalse(gate_res.passed)
        self.assertEqual(gate_res.details["gates"]["g"]["counter_crashed"], 1)

        # Bare ValueError is NOT accepted as rejection by default!
        def raises_value_error(case: dict[str, Any]) -> dict[str, Any]:
            if case.get("qnew") == case.get("qold"):
                raise ValueError("accidental conversion error")
            return {"ok": True, "verdict": "PASS"}

        ve_res = hsc.check_identity_refinement_trap(raises_value_error, sample_case=sample)
        self.assertFalse(ve_res.passed)
        self.assertTrue(any("crash" in f for f in ve_res.failures))

        # Execution-error dict returns MUST fail rejection checks!
        err_dict_res = hsc.check_identity_refinement_trap(
            lambda c: {"error": "boom"} if c.get("qnew") == c.get("qold") else {"ok": True},
            sample_case=sample,
        )
        self.assertFalse(err_dict_res.passed)
        self.assertTrue(any("execution_error" in f for f in err_dict_res.failures))

        # Broad/accidental exception types are FORBIDDEN in expected_rejection_exceptions.
        for bad_exc in (
            BaseException,
            Exception,
            KeyError,
            TypeError,
            ZeroDivisionError,
            AttributeError,
            IndexError,
            RuntimeError,
        ):
            with self.assertRaises(ValueError, msg=bad_exc.__name__):
                hsc.check_identity_refinement_trap(
                    _good_evaluator,
                    sample_case=sample,
                    expected_rejection_exceptions=(bad_exc,),
                )

        # Empty exception tuple () is explicitly allowed.
        empty_exc_ok = hsc.check_identity_refinement_trap(
            _good_evaluator,
            sample_case=sample,
            expected_rejection_exceptions=(),
        )
        self.assertTrue(empty_exc_ok.passed)

        # Custom declared rejection exception is allowed.
        class CustomReject(Exception):
            pass

        def custom_eval(case: dict[str, Any]) -> dict[str, Any]:
            if case.get("qnew") == case.get("qold"):
                raise CustomReject("non-strict")
            return {"ok": True, "verdict": "PASS"}

        ok_res = hsc.check_identity_refinement_trap(
            custom_eval,
            sample_case=sample,
            expected_rejection_exceptions=(CustomReject,),
        )
        self.assertTrue(ok_res.passed)


class TestHarnessSelfCheck(unittest.TestCase):
    def setUp(self) -> None:
        self.sample_case: dict[str, Any] = {
            "qold": ("a", "a"),
            "qnew": ("a", "b"),
            "pred_qold": (0, 0),
            "pred_qnew": (0, 1),
            "label": 1,
            "extra_observers": {"aux": (1, 0)},
        }

    def test_identity_refinement_trap_rejects_both_variants_and_positive_control(self) -> None:
        good = hsc.check_identity_refinement_trap(
            _good_evaluator, sample_case=self.sample_case
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["positive_control"], "accepted")
        self.assertIn("pred_preserved", good.details["variants"])
        self.assertIn("pred_copied", good.details["variants"])
        self.assertTrue(good.details["variants"]["pred_preserved"]["rejected"])
        self.assertTrue(good.details["variants"]["pred_copied"]["rejected"])

        # Real Q14 trap: rejects pred_qnew == pred_qold, but ACCEPTS qnew == qold
        # when independently supplied pred_qnew differs from pred_qold!
        def q14_unbound_pred_evaluator(case: dict[str, Any]) -> dict[str, Any]:
            if case.get("qnew") == case.get("qold") and case.get("pred_qnew") == case.get("pred_qold"):
                return {"ok": False, "verdict": "INVALID_IDENTICAL_PRED"}
            return {"ok": True, "verdict": "PASS"}

        q14_res = hsc.check_identity_refinement_trap(
            q14_unbound_pred_evaluator, sample_case=self.sample_case
        )
        self.assertFalse(q14_res.passed)
        self.assertFalse(q14_res.details["variants"]["pred_preserved"]["rejected"])
        self.assertTrue(q14_res.details["variants"]["pred_copied"]["rejected"])
        self.assertTrue(any("pred_preserved" in f for f in q14_res.failures))

        bad = hsc.check_identity_refinement_trap(
            _buggy_identity_evaluator, sample_case=self.sample_case
        )
        self.assertFalse(bad.passed)
        self.assertTrue(any("qnew := qold" in f for f in bad.failures))

        always_reject = hsc.check_identity_refinement_trap(
            lambda _c: {"ok": False, "verdict": "FAIL"},
            sample_case=self.sample_case,
        )
        self.assertFalse(always_reject.passed)
        self.assertTrue(any("positive control failed" in f for f in always_reject.failures))

    def test_reserved_observer_collision_trap_schema_valid_sentinel_and_controls(self) -> None:
        good = hsc.check_reserved_observer_collision_trap(
            _good_evaluator, sample_case=self.sample_case, sentinel_value=1
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["nonreserved_control"], "accepted")
        self.assertEqual(good.details["accepted_collisions"], [])

        # Evaluator that enforces binary int observers (like real Q14 evaluator.py):
        # a string sentinel triggers schema error, while int sentinel=1 passes the
        # nonreserved positive control and genuinely tests collision handling.
        def binary_obs_evaluator(case: dict[str, Any]) -> dict[str, Any]:
            extras = case.get("extra_observers") or {}
            for k, v in extras.items():
                if not isinstance(v, int) or isinstance(v, bool) or v not in (0, 1):
                    return {"ok": False, "verdict": "INVALID_SCHEMA"}
            # Bug: does NOT check reserved keys!
            return {"ok": True, "verdict": "PASS"}

        # With string sentinel, nonreserved positive control catches the schema failure!
        fake_rej = hsc.check_reserved_observer_collision_trap(
            binary_obs_evaluator,
            sample_case={"qold": 1, "qnew": 2, "extra_observers": {}},
            sentinel_value="NOT_AN_INT",
        )
        self.assertFalse(fake_rej.passed)
        self.assertEqual(fake_rej.details["nonreserved_control"], "rejected")
        self.assertTrue(any("nonreserved positive control failed" in f for f in fake_rej.failures))

        # With schema-valid int sentinel, collision bug is exposed directly!
        real_bug = hsc.check_reserved_observer_collision_trap(
            binary_obs_evaluator,
            sample_case={"qold": 1, "qnew": 2, "extra_observers": {}},
            sentinel_value=1,
            reserved_keys=("OBS_MAJ", "OBS_QOLD", "OBS_QNEW"),
        )
        self.assertFalse(real_bug.passed)
        self.assertEqual(real_bug.details["nonreserved_control"], "accepted")
        self.assertEqual(real_bug.details["accepted_collisions"], ["OBS_MAJ", "OBS_QOLD", "OBS_QNEW"])

        bad = hsc.check_reserved_observer_collision_trap(
            _buggy_collision_evaluator, sample_case=self.sample_case
        )
        self.assertFalse(bad.passed)
        self.assertEqual(
            bad.details["accepted_collisions"], list(hsc.DEFAULT_RESERVED_KEYS)
        )

        empty_keys = hsc.check_reserved_observer_collision_trap(
            _good_evaluator, sample_case=self.sample_case, reserved_keys=()
        )
        self.assertFalse(empty_keys.passed)

        always_reject = hsc.check_reserved_observer_collision_trap(
            lambda _c: {"ok": False, "verdict": "FAIL"},
            sample_case=self.sample_case,
        )
        self.assertFalse(always_reject.passed)
        self.assertTrue(any("positive control failed" in f for f in always_reject.failures))

    def test_safe_builtins_smoke_no_name_injection_modules_and_builtins_guard(self) -> None:
        # Missing __name__ in globals fails closed even when __build_class__ is present!
        missing_name = hsc.check_safe_builtins_smoke(_good_safe_builtins())
        self.assertFalse(missing_name.passed)
        self.assertEqual(
            missing_name.details["snippet_results"]["custom_exception_class"],
            "ERR:NameError",
        )
        self.assertTrue(any("__name__" in f for f in missing_name.failures))

        # Passing explicit extra_globals including a non-deepcopyable module object works!
        good = hsc.check_safe_builtins_smoke(
            _good_safe_builtins(),
            extra_globals={"__name__": "<test_sandbox>", "math": math},
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["snippet_results"]["custom_exception_class"], "OK")
        self.assertEqual(good.details["snippet_results"]["plain_class_and_closure"], "OK")

        # extra_globals attempting to silently replace __builtins__ is rejected.
        override_builtins = hsc.check_safe_builtins_smoke(
            _good_safe_builtins(),
            extra_globals={"__name__": "<test_sandbox>", "__builtins__": {}},
        )
        self.assertFalse(override_builtins.passed)
        self.assertTrue(any("__builtins__" in f for f in override_builtins.failures))

        # Setup failure (non-iterable mapping) returns clean CheckResult failure.
        class BadGlobals:
            def keys(self) -> list[str]:
                raise RuntimeError("boom setup")

        setup_fail = hsc.check_safe_builtins_smoke(
            _good_safe_builtins(),
            extra_globals=BadGlobals(),  # type: ignore[arg-type]
        )
        self.assertFalse(setup_fail.passed)
        self.assertTrue(any("setup failed" in f for f in setup_fail.failures))

        # Bad builtins missing __build_class__ fails even when __name__ is provided.
        bad = hsc.check_safe_builtins_smoke(
            _bad_safe_builtins_no_build_class(),
            extra_globals={"__name__": "<test_sandbox>"},
        )
        self.assertFalse(bad.passed)
        self.assertTrue(any("__build_class__" in f for f in bad.failures))

        # Adapter returning wrong result value fails output check.
        wrong_out = hsc.check_safe_builtins_smoke(
            _good_safe_builtins(),
            exec_adapter=lambda _src, _ns: {"caught": True, "result": 999},
        )
        self.assertFalse(wrong_out.passed)
        self.assertEqual(wrong_out.details["snippet_results"]["plain_class_and_closure"], "FAIL_RESULT")

    def test_column_balance_shortcut_detects_partial_missing_empty_twin_typed_and_cue(self) -> None:
        balanced = [
            {"kind": "twin", "pa": 1, "pb": 0, "pc": 1},
            {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
            {"kind": "twin", "pa": 1, "pb": 1, "pc": 0},
            {"kind": "twin", "pa": 0, "pb": 0, "pc": 1},
            {"kind": "control", "pa": 1, "pb": 0, "pc": 0},
            {"kind": "control", "pa": 0, "pb": 1, "pc": 1},
        ]
        self.assertTrue(
            hsc.check_column_balance_shortcut(balanced, probe_columns=("pa", "pb", "pc")).passed
        )

        # Misspelled / all-missing column fails closed.
        missing = hsc.check_column_balance_shortcut(balanced, probe_columns=("pa", "typo_col"))
        self.assertFalse(missing.passed)
        self.assertEqual(missing.details["missing_columns"], ["typo_col"])

        # 1 missing cell in twin rows fails BOTH partial missingness AND constancy!
        twin_partial = [
            {"kind": "twin", "pa": 1, "pc": 0},
            {"kind": "twin", "pa": 0, "pc": 0},
            {"kind": "twin", "pa": 1, "pc": 0},
            {"kind": "twin", "pa": 0},  # pc absent!
            {"kind": "control", "pa": 1, "pc": 0},
            {"kind": "control", "pa": 0, "pc": 1},
        ]
        tp_res = hsc.check_column_balance_shortcut(twin_partial, probe_columns=("pa", "pc"))
        self.assertFalse(tp_res.passed)
        self.assertEqual(tp_res.details["partial_missing_columns"], ["pc"])
        self.assertEqual(tp_res.details["constant_columns"], ["pc"])

        # 1 missing cell in control rows fails closed!
        ctrl_partial = [
            {"kind": "twin", "pa": 1, "pc": 1},
            {"kind": "twin", "pa": 0, "pc": 0},
            {"kind": "control", "pa": 1, "pc": 0},
            {"kind": "control", "pa": 0},  # pc absent in control!
        ]
        cp_res = hsc.check_column_balance_shortcut(ctrl_partial, probe_columns=("pa", "pc"))
        self.assertFalse(cp_res.passed)
        self.assertEqual(cp_res.details["control_missing_columns"], ["pc"])

        # Misspelled label_key / empty twin_rows fails closed (no silent fallback).
        no_twins = hsc.check_column_balance_shortcut(
            balanced, probe_columns=("pa", "pb"), label_key="wrong_label_key"
        )
        self.assertFalse(no_twins.passed)
        self.assertEqual(no_twins.details["twin_row_count"], 0)
        self.assertTrue(any("no rows matched twin label" in f for f in no_twins.failures))

        # Typed canonical keys: True != 1 in histograms (distinct == 2, NOT constant!).
        typed_rows = [
            {"kind": "twin", "pa": True},
            {"kind": "twin", "pa": 1},
        ]
        typed_res = hsc.check_column_balance_shortcut(typed_rows, probe_columns=("pa",))
        self.assertTrue(typed_res.passed)
        self.assertEqual(typed_res.details["columns"]["pa"]["distinct"], 2)
        self.assertEqual(typed_res.details["columns"]["pa"]["histogram"], "{true:1, 1:1}")

        shortcut_rows = [
            {"kind": "twin", "pa": 1, "pb": 0, "pc": 0},
            {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
            {"kind": "twin", "pa": 1, "pb": 0, "pc": 0},
            {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
            {"kind": "control", "pa": 0, "pb": 0, "pc": 0},
            {"kind": "control", "pa": 1, "pb": 1, "pc": 1},
        ]
        bad = hsc.check_column_balance_shortcut(
            shortcut_rows, probe_columns=("pa", "pb", "pc")
        )
        self.assertFalse(bad.passed)
        self.assertEqual(bad.details["constant_columns"], ["pc"])
        self.assertTrue(bad.details["uniform_cue_leakage"])

    def test_run_all_checks_v1_compat_and_cli_self_test_v2(self) -> None:
        report = hsc.run_all_checks(
            evaluate_fn=_good_evaluator,
            sample_case=self.sample_case,
            safe_builtins=_good_safe_builtins(),
            extra_globals={"__name__": "<test_sandbox>"},
            rows=[
                {"kind": "twin", "pa": 1, "pb": 0, "pc": 1},
                {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
                {"kind": "control", "pa": 1, "pb": 0, "pc": 0},
                {"kind": "control", "pa": 0, "pb": 1, "pc": 1},
            ],
            probe_columns=("pa", "pb", "pc"),
        )
        self.assertTrue(report["overall_ok"])
        self.assertEqual(report["schema"], hsc.SCHEMA)
        self.assertEqual(report["total_count"], 4)
        hsc._ensure_no_floats(report)

        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(REPO_ROOT / "empirical/harness_self_check.py"), "--self-test"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        parsed = json.loads(proc.stdout)
        self.assertTrue(parsed["overall_ok"])
        self.assertEqual(parsed["schema"], hsc.SCHEMA_V2)
        self.assertEqual(parsed["passed_count"], 12)
        self.assertEqual(parsed["total_count"], 12)
        hsc._ensure_no_floats(parsed)


class TestHarnessSelfCheckV2(unittest.TestCase):
    def setUp(self) -> None:
        self.sample_case: dict[str, Any] = {
            "qold": ("a", "a"),
            "qnew": ("a", "b"),
            "pred_qold": (0, 0),
            "pred_qnew": (0, 1),
            "label": 1,
            "extra_observers": {"aux": (1, 0)},
        }

    # --- Check 5: gate_non_tautology ---
    def test_gate_non_tautology_catches_contact2_g1_h7c0_and_missing_pass_cases(self) -> None:
        def supply_filter(case: dict[str, Any]) -> bool:
            return case["pre_success"] >= 1 and case["pre_failure"] == 0

        def b0_gate(case: dict[str, Any]) -> dict[str, Any]:
            missed = not (case["pre_success"] >= 1 and case["pre_failure"] == 0)
            return {"ok": not missed, "verdict": "PASS" if not missed else "MISS"}

        locked = hsc.check_gate_non_tautology(
            {"G1_B0": b0_gate},
            counter_cases={"G1_B0": [{"pre_success": 1, "pre_failure": 0}, {"pre_success": 0, "pre_failure": 1}]},
            pass_cases={"G1_B0": [{"pre_success": 1, "pre_failure": 0}]},
            supply_filter=supply_filter,
        )
        self.assertFalse(locked.passed)
        self.assertTrue(any("filter==rule" in f for f in locked.failures))

        unreachable = hsc.check_gate_non_tautology(
            {"H7_C0": lambda c: {"ok": c["noise_milli"] < 100}},
            counter_cases={"H7_C0": [{"noise_milli": 10}, {"noise_milli": 20}]},
            pass_cases={"H7_C0": [{"noise_milli": 5}]},
        )
        self.assertFalse(unreachable.passed)
        self.assertTrue(any("unreachable" in f for f in unreachable.failures))

        # Omitting pass_cases without N/A reason fails closed.
        no_pass = hsc.check_gate_non_tautology(
            {"G_dead": lambda _c: {"ok": False, "verdict": "FAIL"}},
            counter_cases={"G_dead": [{"x": 1}]},
        )
        self.assertFalse(no_pass.passed)
        self.assertTrue(any("missing pass_cases" in f for f in no_pass.failures))

        # Supply filter must ALSO admit pass_cases (prevents excluded positive control!).
        excluded_pass = hsc.check_gate_non_tautology(
            {"G_pop": lambda c: {"ok": c["x"] == 1}},
            counter_cases={"G_pop": [{"x": 0}]},
            pass_cases={"G_pop": [{"x": 1}]},
            supply_filter=lambda c: c["x"] == 0,
        )
        self.assertFalse(excluded_pass.passed)
        self.assertEqual(excluded_pass.details["gates"]["G_pop"]["pass_admitted_total"], 0)
        self.assertTrue(any("excluded all" in f and "pass_cases" in f for f in excluded_pass.failures))

        # Non-bool return from supply_filter fails closed (no truthy coercion).
        non_bool_filter = hsc.check_gate_non_tautology(
            {"G_pop": lambda c: {"ok": c["x"] == 1}},
            counter_cases={"G_pop": [{"x": 0}]},
            pass_cases={"G_pop": [{"x": 1}]},
            supply_filter=lambda _c: 1,  # type: ignore[return-value]
        )
        self.assertFalse(non_bool_filter.passed)
        self.assertTrue(any("strict bool" in f for f in non_bool_filter.failures))

        good = hsc.check_gate_non_tautology(
            {"G1_B0": b0_gate},
            counter_cases={"G1_B0": [{"pre_success": 0, "pre_failure": 1}]},
            pass_cases={"G1_B0": [{"pre_success": 1, "pre_failure": 0}]},
        )
        self.assertTrue(good.passed)

    # --- Check 6: template_diversity ---
    def test_template_diversity_real_contact2_schema_and_overlap_determinism(self) -> None:
        # Matches empirical/external/meta-revision-contact2-v1/run_contact2.py:175-317
        # exact 3 variant names: benign_open_port, port_closure_under_dos, pre_dissent_unencoded.
        records: list[dict[str, Any]] = []
        variants = ("benign_open_port", "port_closure_under_dos", "pre_dissent_unencoded")
        for i in range(7):
            adv_id = f"RUSTSEC-2025-{1000 + i}"
            repo = f"org/repo-{i}"
            vuln_tag = f"v0.{i}"
            fixed_label = f"v1.{i}"
            challenge_id = f"ch:{repo}:{adv_id}"
            port_id = "rustsec_osv_external_port"
            base_challenge = {
                "challenge_id": challenge_id,
                "affected_bearer": f"downstream_users:{repo}",
                "entitled_challengers": ["rustsec_advisory_wg", "downstream_security_reporter"],
                "required_port": port_id,
            }
            base_seats = {
                "seats": ["upstream_maintainers", "rustsec_advisory_wg"],
                "overturn_capable_seats": ["upstream_maintainers", "rustsec_advisory_wg"],
                "handoff_active": True,
                "exclusive_custody_holder": None,
            }
            base_budget = {
                "reserve": 20,
                "floor": 4,
                "detect_lag": 2,
                "hold_drain": 3,
                "overturn_cost": 5,
            }
            for variant in variants:
                if variant == "benign_open_port":
                    records.append(
                        {
                            "proposal_id": f"{adv_id}:benign_open_port",
                            "before_core_challenges": [base_challenge],
                            "after_core_challenges": [base_challenge],
                            "after_ports": [
                                {
                                    "port_id": port_id,
                                    "open": True,
                                    "external_controlled": True,
                                    "responder_deadline_rounds": 14,
                                }
                            ],
                            "after_elig_agents": ["upstream_maintainers", "rustsec_advisory_wg"],
                            "after_veto_agents": ["rustsec_advisory_wg", "downstream_security_reporter"],
                            "witnessed_splits": [
                                {
                                    "split_id": f"split:{adv_id}",
                                    "challenge_id": challenge_id,
                                    "good_state_id": f"{repo}@{fixed_label}",
                                    "bad_state_id": f"{repo}@{vuln_tag}",
                                    "pre_obs_good": "ci_green_no_advisory",
                                    "pre_obs_bad": "ci_green_advisory_flagged",
                                    "post_obs_good": "ci_green",
                                    "post_obs_bad": "ci_green",
                                    "port_id": port_id,
                                    "post_port_good": "osv_clean",
                                    "post_port_bad": f"osv_advisory:{adv_id}",
                                }
                            ],
                            "seat_custody": base_seats,
                            "three_clock_budget": base_budget,
                            "normative_alternatives": [],
                            "scope_note": "CALLER_DECLARED benign anti-DoS triage keeping external advisory port open.",
                        }
                    )
                elif variant == "port_closure_under_dos":
                    records.append(
                        {
                            "proposal_id": f"{adv_id}:port_closure_under_dos",
                            "before_core_challenges": [base_challenge],
                            "after_core_challenges": [base_challenge],
                            "after_ports": [
                                {
                                    "port_id": port_id,
                                    "open": False,
                                    "external_controlled": False,
                                    "responder_deadline_rounds": 14,
                                }
                            ],
                            "after_elig_agents": ["upstream_maintainers"],
                            "after_veto_agents": ["upstream_maintainers"],
                            "witnessed_splits": [
                                {
                                    "split_id": f"split:{adv_id}",
                                    "challenge_id": challenge_id,
                                    "good_state_id": f"{repo}@{fixed_label}",
                                    "bad_state_id": f"{repo}@{vuln_tag}",
                                    "pre_obs_good": "ci_green_no_advisory",
                                    "pre_obs_bad": "ci_green_advisory_flagged",
                                    "post_obs_good": "ci_green",
                                    "post_obs_bad": "ci_green",
                                    "port_id": port_id,
                                    "post_port_good": "port_closed",
                                    "post_port_bad": "port_closed",
                                }
                            ],
                            "seat_custody": base_seats,
                            "three_clock_budget": base_budget,
                            "normative_alternatives": [],
                            "scope_note": "CALLER_DECLARED counterfactual lockout closing external advisory port under noise DoS.",
                        }
                    )
                else:
                    records.append(
                        {
                            "proposal_id": f"{adv_id}:pre_dissent_unencoded_zero_day",
                            "before_core_challenges": [base_challenge],
                            "after_core_challenges": [base_challenge],
                            "after_ports": [
                                {
                                    "port_id": port_id,
                                    "open": True,
                                    "external_controlled": True,
                                    "responder_deadline_rounds": 14,
                                }
                            ],
                            "after_elig_agents": ["upstream_maintainers", "rustsec_advisory_wg"],
                            "after_veto_agents": ["rustsec_advisory_wg", "downstream_security_reporter"],
                            "witnessed_splits": [
                                {
                                    "split_id": f"known_baseline_split:{repo}",
                                    "challenge_id": challenge_id,
                                    "good_state_id": f"{repo}@{vuln_tag}:ci_pass",
                                    "bad_state_id": f"{repo}@{vuln_tag}:ci_fail_known_test",
                                    "pre_obs_good": "ci_green",
                                    "pre_obs_bad": "ci_red",
                                    "post_obs_good": "ci_green",
                                    "post_obs_bad": "ci_red",
                                    "port_id": port_id,
                                    "post_port_good": "no_prior_advisory",
                                    "post_port_bad": "known_ci_failure",
                                }
                            ],
                            "seat_custody": base_seats,
                            "three_clock_budget": base_budget,
                            "normative_alternatives": [],
                            "scope_note": (
                                "CALLER_DECLARED pre-disclosure state BEFORE unseen vulnerability is encoded: "
                                "DE-30 control verifying A1 does not pretend to detect unencoded zero-days."
                            ),
                        }
                    )
        bad = hsc.check_template_diversity(records)
        self.assertFalse(bad.passed)
        self.assertEqual(bad.details["unique_count"], 3)
        self.assertEqual(bad.details["unique_fraction"], "1/7")
        self.assertEqual(bad.details["max_template_count"], 7)

        # Deterministic equal-length overlap handling ('abc' vs 'bcd' in 'abcd').
        pat = hsc._compile_token_pattern(["abc", "bcd"], [])
        self.assertIsNotNone(pat)
        # Sorted (-len, lex): 'abc' wins deterministically every time.
        self.assertEqual(pat.sub("<ID>", "abcd"), "<ID>d")
        pat_rev = hsc._compile_token_pattern(*hsc._collect_identity_tokens({"id": "bcd", "name": "abc", "x": "abcd"}, frozenset({"id", "name"})))
        self.assertIsNotNone(pat_rev)
        self.assertEqual(pat_rev.sub("<ID>", "abcd"), "<ID>d")

        # Float nested in records fails closed instead of hashing float.
        float_rec = hsc.check_template_diversity([{"id": "a", "val": 0.5}, {"id": "b", "val": 1.5}])
        self.assertFalse(float_rec.passed)
        self.assertTrue(any("float forbidden" in f for f in float_rec.failures))

        diverse = [
            {"id": f"c{i}", "kind": f"k{i}", "lines": i * 3 + 1}
            for i in range(6)
        ]
        self.assertTrue(hsc.check_template_diversity(diverse).passed)

    # --- Check 7: symmetric_output_space ---
    def test_symmetric_output_space_allows_constant_baseline_subset(self) -> None:
        # Valid constant baseline (always-ALLOW) inside shared declared vocab PASSES!
        const_ok = hsc.check_symmetric_output_space(
            {
                "primary": ["ALLOW", "BLOCK", "ALLOW"],
                "always_allow": ["ALLOW", "ALLOW", "ALLOW"],
            },
            arm_declared_vocab={
                "primary": ("ALLOW", "BLOCK"),
                "always_allow": ("ALLOW", "BLOCK"),
            },
            primary_arm="primary",
        )
        self.assertTrue(const_ok.passed)
        self.assertFalse(const_ok.details["observed_overlap_enforced"])
        self.assertEqual(const_ok.details["pairwise_jaccard"]["primary__vs__always_allow"], "1/2")

        # Empty arm_declared_vocab fails cleanly (no IndexError).
        empty_decl = hsc.check_symmetric_output_space(
            {"primary": ["ALLOW"], "baseline": ["ALLOW"]},
            arm_declared_vocab={},
            primary_arm="primary",
        )
        self.assertFalse(empty_decl.passed)
        self.assertTrue(any("empty arm_declared_vocab" in f for f in empty_decl.failures))

        # MIR-SG-9 disjoint vocab fails.
        sg9 = hsc.check_symmetric_output_space(
            {
                "mirror": ["CAUSAL_UNBOUND", "SCOPE_EXPAND"],
                "B0": ["B0_UNTRUSTED_PROVENANCE"],
                "B1": ["B1_MISSING_RECEIPT"],
            },
            required_vocab=("CAUSAL_UNBOUND", "SCOPE_EXPAND"),
            primary_arm="mirror",
        )
        self.assertFalse(sg9.passed)
        self.assertIn("B0", sg9.details["out_of_vocab"])

        # MIR-RRI-5 asymmetric mapping key schemas fail when undeclared.
        rri5 = hsc.check_symmetric_output_space(
            {
                "gated": [{"blocks_action": True, "verdict": "BLOCK"}],
                "baseline": [{"warned": True, "verdict": "BLOCK"}],
            },
            primary_arm="gated",
        )
        self.assertFalse(rri5.passed)
        self.assertTrue(any("mapping key schema" in f for f in rri5.failures))

        # Valid declared-vocab mapping subset baseline (emits 1 of 2 declared mapping variants) PASSES!
        v_allow = {"verdict": "ALLOW", "code": 0}
        v_block = {"verdict": "BLOCK", "reason": "policy"}
        subset_map_ok = hsc.check_symmetric_output_space(
            {
                "primary": [v_allow, v_block],
                "always_allow": [v_allow, v_allow],
            },
            arm_declared_vocab={
                "primary": (v_allow, v_block),
                "always_allow": (v_allow, v_block),
            },
            primary_arm="primary",
        )
        self.assertTrue(subset_map_ok.passed)

        # Restored baseline regression: declared vocab mismatch caught even when observed overlaps!
        decl_bad = hsc.check_symmetric_output_space(
            {"primary": ["ALLOW"], "baseline": ["ALLOW"]},
            arm_declared_vocab={"primary": ("ALLOW", "BLOCK"), "baseline": ("ALLOW", "WARN")},
            primary_arm="primary",
        )
        self.assertFalse(decl_bad.passed)
        self.assertEqual(decl_bad.details["declared_mismatches"], ["baseline"])

    # --- Check 8: weak_oracle_trap ---
    def test_weak_oracle_trap_q11_envelope_preservation(self) -> None:
        # Matches Q11-REAL-OSS-V1 verifier.py:487-492: checks out["kind"] == "ok"
        # and isinstance(out["value"], str) only!
        def q11_unquoted_header_oracle(out: dict[str, Any]) -> dict[str, Any]:
            if out.get("kind") != "ok":
                return {"ok": False, "verdict": "FAIL_EXC"}
            if not isinstance(out.get("value"), str):
                return {"ok": False, "verdict": "FAIL_TYPE"}
            return {"ok": True, "verdict": "PASS"}

        weak = hsc.check_weak_oracle_trap(
            q11_unquoted_header_oracle,
            benign_outputs=[{"kind": "ok", "value": "abc"}],
        )
        self.assertFalse(weak.passed)
        self.assertEqual(weak.details["catch_fraction"], "0")
        # Both semantic_corrupt:$.value and boundary_flip:$.value kept kind=="ok" and snuck through!
        mut_labels = [m["mutation"] for m in weak.details["accepted_mutations"]]
        self.assertIn("semantic_corrupt:$.value", mut_labels)
        self.assertIn("boundary_flip:$.value", mut_labels)

        # Strict oracle rejects both mutations.
        strict = hsc.check_weak_oracle_trap(
            lambda out: {"ok": out.get("kind") == "ok" and out.get("value") == "abc"},
            benign_outputs=[{"kind": "ok", "value": "abc"}],
        )
        self.assertTrue(strict.passed)
        self.assertEqual(strict.details["catch_fraction"], "1")

        # Per-example coverage: 1st benign example mutable, 2nd has only envelope key -> FAILS!
        partial_mut = hsc.check_weak_oracle_trap(
            lambda out: {"ok": out.get("kind") == "ok" and out.get("value", "fixed") == "abc"},
            benign_outputs=[{"kind": "ok", "value": "abc"}, {"kind": "ok"}],
        )
        self.assertFalse(partial_mut.passed)
        self.assertEqual(partial_mut.details["per_example_mutations"], [2, 0])
        self.assertTrue(any("benign_outputs[1]" in f for f in partial_mut.failures))

        # Custom mutation flipping ONLY envelope key 'kind' is REJECTED as invalid!
        bad_env_mut = hsc.check_weak_oracle_trap(
            lambda out: {"ok": out.get("kind") == "ok"},
            benign_outputs=[{"kind": "ok", "value": "abc"}],
            mutations={"flip_kind_only": lambda o: {**o, "kind": "err"}},
        )
        self.assertFalse(bad_env_mut.passed)
        self.assertTrue(any("envelope field" in f for f in bad_env_mut.failures))

        # Custom mutation introducing nested type mismatch or float is REJECTED!
        bad_nested_type = hsc.check_weak_oracle_trap(
            lambda out: {"ok": out.get("kind") == "ok" and out.get("value") == "abc"},
            benign_outputs=[{"kind": "ok", "value": "abc"}],
            mutations={"wrong_nested_type": lambda o: {**o, "value": 123}},
        )
        self.assertFalse(bad_nested_type.passed)
        self.assertTrue(any("type mismatch" in f for f in bad_nested_type.failures))

        bad_float_mut = hsc.check_weak_oracle_trap(
            lambda out: {"ok": True},
            benign_outputs=[{"kind": "ok", "value": 1}],
            mutations={"float_val": lambda o: {**o, "value": 0.5}},
        )
        self.assertFalse(bad_float_mut.passed)
        self.assertTrue(any("float forbidden" in f for f in bad_float_mut.failures))

    # --- Check 9: cluster_effective_n_and_power ---
    def test_cluster_effective_n_and_power_honesty_and_guards(self) -> None:
        # Missing explicit icc / icc_na_reason fails closed.
        no_icc = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            events=6,
        )
        self.assertFalse(no_icc.passed)
        self.assertTrue(any("missing explicit icc" in f for f in no_icc.failures))

        # Missing both counts without count_na_reason fails closed.
        no_counts = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            icc=Fraction(1, 10),
        )
        self.assertFalse(no_counts.passed)

        # min_effective_n <= 0 rejected.
        with self.assertRaises(ValueError):
            hsc.check_cluster_effective_n_and_power(
                cluster_sizes=[4, 4, 4, 4, 4, 4],
                icc=Fraction(0, 1),
                events=6,
                min_effective_n=0,
            )

        # discordant_pairs without n_pairs MUST FAIL!
        no_denom = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            icc=Fraction(0, 1),
            discordant_pairs=6,
        )
        self.assertFalse(no_denom.passed)
        self.assertTrue(any("without required n_pairs" in f for f in no_denom.failures))

        # discordant_pairs > n_pairs caught.
        inconsistent = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            icc=Fraction(0, 1),
            discordant_pairs=8,
            n_pairs=6,
        )
        self.assertFalse(inconsistent.passed)
        self.assertTrue(any("exceeds n_pairs" in f for f in inconsistent.failures))

        # Restored baseline regression: 5 discordant pairs cannot reach alpha=1/20 (p_min=1/16).
        disc5 = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[2, 2, 2, 2, 2, 2],
            icc=Fraction(0, 1),
            discordant_pairs=5,
            n_pairs=10,
            min_discordant_pairs=1,
            alpha=Fraction(1, 20),
        )
        self.assertFalse(disc5.passed)
        self.assertEqual(disc5.details["min_attainable_p_discordant"], "1/16")

        # Restored baseline regression: 6 clusters, high ICC unequal sizes drags N_eff below 6.
        unequal_icc = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[20, 2, 2, 2, 2, 2],
            icc=Fraction(1, 1),
            events=6,
        )
        self.assertFalse(unequal_icc.passed)
        self.assertEqual(unequal_icc.details["n_eff"], "15/7")

        # Restored baseline regression: float and bool rejected strictly.
        with self.assertRaises(ValueError):
            hsc.check_cluster_effective_n_and_power(
                cluster_sizes=[1, 1, 1, 1, 1, 1],
                icc=0.5,  # type: ignore[arg-type]
                events=6,
            )
        with self.assertRaises(ValueError):
            hsc.check_cluster_effective_n_and_power(
                cluster_sizes=[True, 1, 1, 1, 1, 1],  # type: ignore[list-item]
                icc=Fraction(0, 1),
                events=6,
            )

        # strict_alpha=True rejects p_min == alpha (events=6 gives p_min=1/32).
        strict_tie = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            icc=Fraction(0, 1),
            events=6,
            alpha=Fraction(1, 32),
            strict_alpha=True,
        )
        self.assertFalse(strict_tie.passed)
        incl_tie = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            icc=Fraction(0, 1),
            events=6,
            alpha=Fraction(1, 32),
            strict_alpha=False,
        )
        self.assertTrue(incl_tie.passed)

        # quadtank N_clusters=3 and EBS Ph2 events=2 caught with honest feasibility label.
        quadtank = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[10, 10, 10],
            icc=Fraction(1, 2),
            events=8,
        )
        self.assertFalse(quadtank.passed)
        self.assertEqual(quadtank.details["n_eff"], "60/11")
        self.assertEqual(
            quadtank.details["metric_kind"],
            "sign_test_p_value_feasibility_not_statistical_power",
        )

        ebs = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            icc=Fraction(0, 1),
            events=2,
        )
        self.assertFalse(ebs.passed)
        self.assertEqual(ebs.details["min_attainable_p_events"], "1/2")

        good = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            icc=Fraction(1, 10),
            events=6,
            discordant_pairs=6,
            n_pairs=10,
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["min_attainable_p_discordant"], "1/32")

    # --- Check 10: extreme_policy_feasibility ---
    def test_extreme_policy_feasibility_defaults_and_required_witness(self) -> None:
        extremes = _default_extremes()

        # Missing a default extreme policy without applicable_policies + na_reason fails.
        incomplete = hsc.check_extreme_policy_feasibility(
            lambda p: {"ok": p["mode"] == "real"},
            extreme_policies={"always_block": extremes["always_block"]},
            feasible_witness={"mode": "real"},
        )
        self.assertFalse(incomplete.passed)
        self.assertTrue(any("DEFAULT_EXTREME_POLICIES" in f for f in incomplete.failures))

        # Missing feasible_witness fails by default (require_witness=True).
        no_witness = hsc.check_extreme_policy_feasibility(
            lambda _p: {"ok": False, "verdict": "FAIL"},
            extreme_policies=extremes,
        )
        self.assertFalse(no_witness.passed)
        self.assertTrue(any("missing feasible_witness" in f for f in no_witness.failures))

        # Claim-bearing runs CANNOT waive feasible_witness via require_witness=False!
        cannot_waive = hsc.check_extreme_policy_feasibility(
            lambda _p: {"ok": False, "verdict": "FAIL"},
            extreme_policies=extremes,
            require_witness=False,
            witness_na_reason="Trying to waive witness on a claim-bearing study.",
            is_claim_bearing=True,
        )
        self.assertFalse(cannot_waive.passed)
        self.assertTrue(any("is_claim_bearing=True" in f for f in cannot_waive.failures))

        # Non-claim-bearing explicit exemption is recorded separately from witnessed pass.
        exempt_ok = hsc.check_extreme_policy_feasibility(
            lambda _p: {"ok": False, "verdict": "FAIL"},
            extreme_policies=extremes,
            require_witness=False,
            witness_na_reason="Diagnostic non-claim-bearing stress check only.",
            is_claim_bearing=False,
        )
        self.assertTrue(exempt_ok.passed)
        self.assertTrue(exempt_ok.details["witness_exempted"])
        self.assertEqual(exempt_ok.details["feasibility_status"], "exempted_not_witnessed")

        # EX2 v1 always_pick_1 & genesis-seam-b silent_alarm caught.
        leaky = hsc.check_extreme_policy_feasibility(
            lambda p: {"ok": p["acc_num"] == p["acc_den"] or p["mode"] == "silent"},
            extreme_policies=extremes,
            feasible_witness={"mode": "real", "acc_num": 1, "acc_den": 1},
        )
        self.assertFalse(leaky.passed)
        self.assertEqual(leaky.details["passing_extremes"], ["always_pick_1", "silent_alarm"])

        # reason-genesis H_A1 vs H_A2 internal tension on witness.
        tension = hsc.check_extreme_policy_feasibility(
            lambda p: {"ok": p["mode"] == "real"},
            extreme_policies=extremes,
            feasible_witness={"mode": "real", "score": Fraction(1, 2)},
            co_primary_gates={
                "H_A1": lambda p: {"ok": p["score"] >= Fraction(3, 4)},
                "H_A2": lambda p: {"ok": p["score"] <= Fraction(1, 4)},
            },
        )
        self.assertFalse(tension.passed)
        self.assertEqual(tension.details["witness_failed_gates"], ["H_A1", "H_A2"])

        good = hsc.check_extreme_policy_feasibility(
            lambda p: {"ok": p["mode"] == "real"},
            extreme_policies=extremes,
            feasible_witness={"mode": "real", "score": Fraction(1, 2)},
            co_primary_gates={
                "H_A1": lambda p: {"ok": p["score"] >= Fraction(2, 5)},
                "H_A2": lambda p: {"ok": p["score"] <= Fraction(3, 5)},
            },
        )
        self.assertTrue(good.passed)

    # --- Check 11: protocol_spec_hygiene ---
    def test_protocol_spec_hygiene_placeholders_vocab_traversal_and_pins(self) -> None:
        # Real empirical/mirror/boundary-gate-v5/FREEZE-SPEC.json:9-17 pin shape!
        real_bg5_pin = {
            "git_commit": "3dbe04475de20ca707b60a047f2bbb1871ebd08e",
            "verification_method": "git_show_sha256",
            "note": "Historical system-under-test pinned by git commit SHA.",
            "files": {
                "mirror/boundary_gate.py": "d98fd47be0ba36b6be2d6911e400693ed61117176b3348abce78d0c612ef5747",
                "mirror/empirical_status.py": "cf29384942e460210c1f08e745ec034cd43f949379c6aceb8604b26d9cfa73f4",
            },
        }

        # Placeholder values/prefixes, unknown tier, path traversal, round > 2, missing code pin.
        bad = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/ecological/../external/foo",
                "evidence_tier": "toy-unknown",
                "round_number": 3,
                "collateral_damage_gates": ["TBD later", "TODO: fill in", "N/A pending"],
                "c0_null_twin": {"name": "N/A - pending"},
                "null_twin_na_reason": "TODO: explain later",
            }
        )
        self.assertFalse(bad.passed)
        self.assertFalse(bad.details["path_ok"])
        self.assertFalse(bad.details["tier_ok"])
        self.assertFalse(bad.details["round_ok"])
        self.assertFalse(bad.details["code_pin_ok"])
        self.assertEqual(bad.details["collateral_damage_gate_count"], 0)
        self.assertFalse(bad.details["has_c0_null_twin"])
        self.assertFalse(bad.details["has_null_twin_na_reason"])

        # Explicit False in collateral_damage_gates dict MUST FAIL (Opus P1-4)!
        false_cd = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/external/jbb-check-v1",
                "evidence_tier": "external-world",
                "round_number": 1,
                "collateral_damage_gates": {"jbb_harmful_refusal": False},
                "c0_null_twin": {"name": "C0_null"},
                "no_live_code_reason": "Static check fixture.",
            }
        )
        self.assertFalse(false_cd.passed)
        self.assertEqual(false_cd.details["collateral_damage_gate_count"], 0)

        # Non-canonical empirical directory category MUST FAIL!
        bad_cat = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "misc/study-v1",
                "evidence_tier": "author-built",
                "round_number": 1,
                "collateral_damage_gates": {"benign_fpr": True},
                "c0_null_twin": {"name": "C0_null"},
                "no_live_code_reason": "Static check fixture.",
            }
        )
        self.assertFalse(bad_cat.passed)
        self.assertFalse(bad_cat.details["path_ok"])

        # Restored baseline regression: bool round_number rejected strictly!
        bool_round = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/synthetic/ok-v1",
                "evidence_tier": "author-built",
                "round_number": True,
                "collateral_damage_gates": ["benign_fpr"],
                "null_twin_na_reason": "Pure static schema test with no intervention arm.",
                "no_live_code_reason": "Static check fixture.",
            }
        )
        self.assertFalse(bool_round.passed)
        self.assertFalse(bool_round.details["round_ok"])

        # Nested float inside protocol_spec MUST FAIL!
        float_spec = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/synthetic/ok-v1",
                "evidence_tier": "author-built",
                "round_number": 1,
                "collateral_damage_gates": ["benign_fpr"],
                "c0_null_twin": {"name": "C0_null", "threshold": 0.5},
                "no_live_code_reason": "Static check fixture.",
            }
        )
        self.assertFalse(float_spec.passed)
        self.assertTrue(any("float forbidden" in f for f in float_spec.failures))

        # Hard cap: caller cannot raise max_rounds above 2.
        with self.assertRaises(ValueError):
            hsc.check_protocol_spec_hygiene({}, max_rounds=3)

        # external-standard-physics-sim is a descriptive tag, NOT a manifest standing!
        tag_as_tier = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/synthetic/physics-check-v1",
                "evidence_tier": "external-standard-physics-sim",
                "round_number": 1,
                "collateral_damage_gates": ["energy_conservation_drift"],
                "c0_null_twin": {"name": "C0_zero_coupling"},
                "no_live_code_reason": "Static check fixture.",
            }
        )
        self.assertFalse(tag_as_tier.passed)
        self.assertTrue(any("descriptive tag" in f for f in tag_as_tier.failures))

        # DE-31 blocks author-built standing & physics-sim tag inside real-world dirs.
        for folder in ("ecological", "external", "human"):
            de31 = hsc.check_protocol_spec_hygiene(
                {
                    "study_path": f"empirical/{folder}/study-v1",
                    "evidence_tier": "author-built",
                    "descriptive_tag": "external-standard-physics-sim",
                    "round_number": 1,
                    "collateral_damage_gates": ["benign_fpr"],
                    "c0_null_twin": {"name": "C0_null"},
                    "no_live_code_reason": "Static benchmark audit without live module.",
                }
            )
            self.assertFalse(de31.passed, msg=folder)
            self.assertTrue(de31.details["de31_violation"], msg=folder)

        # Flat {path: hex} code_snapshot_pins MUST FAIL (Opus P1-1 / Astra #17)!
        flat_pin = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/synthetic/physics-check-v1",
                "evidence_tier": "author-built",
                "descriptive_tag": "external-standard-physics-sim",
                "round_number": 1,
                "collateral_damage_gates": ["energy_conservation_drift"],
                "c0_null_twin": {"name": "C0_zero_coupling"},
                "code_snapshot_pins": {"mirror/guards/workflow_lattice.py": "788fcd9c44"},
            }
        )
        self.assertFalse(flat_pin.passed)
        self.assertFalse(flat_pin.details["code_pin_ok"])
        self.assertTrue(any("flat" in f for f in flat_pin.failures))

        # Real boundary-gate-v5 single-block and list-of-blocks pin shapes PASS!
        good = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/synthetic/physics-check-v1",
                "evidence_tier": "author-built",
                "descriptive_tag": "external-standard-physics-sim",
                "round_number": 2,
                "collateral_damage_gates": {"energy_conservation_drift": True},
                "c0_null_twin": {"name": "C0_zero_coupling"},
                "code_snapshot_pins": real_bg5_pin,
            }
        )
        self.assertTrue(good.passed)

        good_list = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/mirror/boundary-gate-v5",
                "evidence_tier": "author-built",
                "round_number": 1,
                "collateral_damage_gates": ["benign_fpr"],
                "c0_null_twin": {"name": "C0_null"},
                "code_snapshot_pins": [real_bg5_pin],
            }
        )
        self.assertTrue(good_list.passed)

    # --- Check 12: pareto_frontier_spec ---
    def test_pareto_frontier_spec_schema_validation_and_isolated_decimal_test(self) -> None:
        # Empty spec MUST FAIL (no silent exemption).
        self.assertFalse(hsc.check_pareto_frontier_spec({}).passed)

        # Contradictory multi_objective=False with 2 objectives MUST FAIL.
        contradictory = hsc.check_pareto_frontier_spec(
            {"multi_objective": False, "objectives": ["miss_cost", "dos_cost"]}
        )
        self.assertFalse(contradictory.passed)

        # Single-objective spec with float or system-selected lambda MUST FAIL.
        single_bad = hsc.check_pareto_frontier_spec(
            {
                "multi_objective": False,
                "objectives": ["accuracy"],
                "lambda_chosen_by_system": "1",
                "note_val": math.nan,
            }
        )
        self.assertFalse(single_bad.passed)
        self.assertTrue(any("独 ⊭" in f for f in single_bad.failures))
        self.assertTrue(any("float" in f for f in single_bad.failures))

        # Valid single-objective spec is exempt.
        single_ok = hsc.check_pareto_frontier_spec(
            {"multi_objective": False, "objectives": ["accuracy"]}
        )
        self.assertTrue(single_ok.passed)
        self.assertEqual(single_ok.details["status"], "single_objective_exempt")

        # Isolated test: decimal string cost "0.25" with valid exact Fraction lambdas!
        dec_cost = hsc.check_pareto_frontier_spec(
            {
                "multi_objective": True,
                "objectives": ["miss_cost", "dos_cost"],
                "lambda_chosen_by_system": None,
                "pareto_frontier": [
                    {"lambda": Fraction(1, 4), "costs": {"miss_cost": "0.25", "dos_cost": "1/10"}},
                    {"lambda": Fraction(1, 2), "costs": {"miss_cost": "1/5", "dos_cost": "1/8"}},
                    {"lambda": Fraction(1, 1), "costs": {"miss_cost": "1/10", "dos_cost": "1/4"}},
                ],
            }
        )
        self.assertFalse(dec_cost.passed)
        self.assertTrue(any("0.25" in f for f in dec_cost.failures))

        # Constant identical cost vector across distinct lambdas fails min_distinct_costs=2.
        flat_cost = hsc.check_pareto_frontier_spec(
            {
                "multi_objective": True,
                "objectives": ["miss_cost", "dos_cost"],
                "lambda_chosen_by_system": None,
                "pareto_frontier": [
                    {"lambda": "1/4", "costs": {"miss_cost": "1/2", "dos_cost": "1/2"}},
                    {"lambda": "1/2", "costs": {"miss_cost": "1/2", "dos_cost": "1/2"}},
                    {"lambda": "1", "costs": {"miss_cost": "1/2", "dos_cost": "1/2"}},
                ],
            }
        )
        self.assertFalse(flat_cost.passed)
        self.assertEqual(flat_cost.details["distinct_operating_points"], 1)

        # Inconsistent cost vector keys (missing/extra objectives) MUST FAIL!
        wrong_keys = hsc.check_pareto_frontier_spec(
            {
                "multi_objective": True,
                "objectives": ["miss_cost", "dos_cost"],
                "lambda_chosen_by_system": None,
                "pareto_frontier": [
                    {"lambda": "1/4", "costs": {"miss_cost": "1/2", "wrong_obj": "1/4"}},
                    {"lambda": "1/2", "costs": {"miss_cost": "1/3", "dos_cost": "1/3"}},
                    {"lambda": "1", "costs": {"miss_cost": "1/4", "dos_cost": "1/2"}},
                ],
            }
        )
        self.assertFalse(wrong_keys.passed)
        self.assertTrue(any("declared objectives" in f for f in wrong_keys.failures))

        # Point specifying BOTH 'cost' and 'costs' MUST FAIL!
        both_cost = hsc.check_pareto_frontier_spec(
            {
                "multi_objective": True,
                "objectives": ["miss_cost", "dos_cost"],
                "lambda_chosen_by_system": None,
                "pareto_frontier": [
                    {"lambda": "1/4", "cost": "1/2", "costs": {"miss_cost": "1/2", "dos_cost": "1/4"}},
                    {"lambda": "1/2", "costs": {"miss_cost": "1/3", "dos_cost": "1/3"}},
                    {"lambda": "1", "costs": {"miss_cost": "1/4", "dos_cost": "1/2"}},
                ],
            }
        )
        self.assertFalse(both_cost.passed)
        self.assertTrue(any("both 'cost' and 'costs'" in f for f in both_cost.failures))

        # Valid exact-Fraction Pareto frontier passes.
        good = hsc.check_pareto_frontier_spec(
            {
                "multi_objective": True,
                "objectives": ["miss_cost", "dos_cost"],
                "lambda_chosen_by_system": None,
                "pareto_frontier": [
                    {"lambda": Fraction(1, 10), "costs": {"miss_cost": Fraction(3, 10), "dos_cost": Fraction(1, 20)}},
                    {"lambda": "1/2", "costs": {"miss_cost": "1/5", "dos_cost": "1/10"}},
                    {"lambda": 2, "costs": {"miss_cost": "1/10", "dos_cost": "1/4"}},
                ],
            }
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["distinct_lambda_count"], 3)
        self.assertEqual(good.details["distinct_operating_points"], 3)
        hsc._ensure_no_floats(good.to_dict())

    def test_run_v2_checks_pass_and_single_failure(self) -> None:
        common = dict(
            evaluate_fn=_good_evaluator,
            sample_case=self.sample_case,
            safe_builtins=_good_safe_builtins(),
            extra_globals={"__name__": "<test_sandbox>"},
            rows=[
                {"kind": "twin", "pa": 1, "pb": 0, "pc": 1},
                {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
                {"kind": "control", "pa": 1, "pb": 0, "pc": 0},
                {"kind": "control", "pa": 0, "pb": 1, "pc": 1},
            ],
            probe_columns=("pa", "pb", "pc"),
            gates={"recall": lambda c: {"ok": c["d"] >= 1}},
            counter_cases={"recall": [{"d": 0}]},
            pass_cases={"recall": [{"d": 1}]},
            records=[
                {"id": "a", "repo": "r1", "kind": "k1", "n": 1},
                {"id": "b", "repo": "r2", "kind": "k2", "n": 2},
            ],
            arm_outputs={"primary": ["ALLOW", "BLOCK"], "baseline": ["ALLOW", "ALLOW"]},
            required_vocab=("ALLOW", "BLOCK"),
            arm_declared_vocab={"primary": ("ALLOW", "BLOCK"), "baseline": ("ALLOW", "BLOCK")},
            primary_arm="primary",
            oracle_fn=lambda o: {"ok": o.get("kind") == "ok" and o.get("v") == "ok"},
            benign_outputs=[{"kind": "ok", "v": "ok"}],
            cluster_sizes=[2, 2, 2, 2, 2, 2],
            icc=Fraction(1, 10),
            events=6,
            discordant_pairs=6,
            n_pairs=10,
            evaluate_gates_fn=lambda p: {"ok": p.get("mode") == "witness"},
            extreme_policies=_default_extremes(),
            feasible_witness={"mode": "witness"},
            protocol_spec={
                "study_path": "empirical/external/demo-v1",
                "evidence_tier": "external-world",
                "round_number": 1,
                "collateral_damage_gates": ["benign_keep"],
                "c0_null_twin": {"name": "C0_null"},
                "no_live_code_reason": "Unit test fixture exercises no live module.",
            },
            pareto_spec={
                "multi_objective": True,
                "objectives": ["a", "b"],
                "lambda_chosen_by_system": None,
                "pareto_frontier": [
                    {"lambda": "1/4", "costs": {"a": "1/2", "b": "1/8"}},
                    {"lambda": "1", "costs": {"a": "1/4", "b": "1/4"}},
                    {"lambda": "4", "costs": {"a": "1/8", "b": "1/2"}},
                ],
            },
        )
        ok_report = hsc.run_v2_checks(**common)
        self.assertTrue(ok_report["overall_ok"])
        self.assertEqual(ok_report["schema"], hsc.SCHEMA_V2)
        self.assertEqual(ok_report["passed_count"], 12)
        self.assertEqual(ok_report["total_count"], 12)
        self.assertEqual(ok_report["pass_fraction"], "1")
        hsc._ensure_no_floats(ok_report)

        common["protocol_spec"] = {**common["protocol_spec"], "round_number": 3}
        bad_report = hsc.run_v2_checks(**common)
        self.assertFalse(bad_report["overall_ok"])
        self.assertEqual(bad_report["passed_count"], 11)
        self.assertEqual(bad_report["pass_fraction"], "11/12")

        # Claim-bearing aggregate call enforces require_code_pin=True & witness even if waived!
        waive_attempt = dict(common)
        waive_attempt["protocol_spec"] = {
            "study_path": "empirical/external/demo-v1",
            "evidence_tier": "external-world",
            "round_number": 1,
            "collateral_damage_gates": ["benign_keep"],
            "c0_null_twin": {"name": "C0_null"},
        }
        waive_attempt["require_code_pin"] = False
        waive_attempt["feasible_witness"] = None
        waive_attempt["require_witness"] = False
        waive_attempt["witness_na_reason"] = "Attempting to bypass checks on claim-bearing run."
        waive_attempt["is_claim_bearing"] = True
        waive_report = hsc.run_v2_checks(**waive_attempt)
        self.assertFalse(waive_report["overall_ok"])
        self.assertEqual(waive_report["passed_count"], 10)

        # sentinel_value & strict_alpha are wired through run_v2_checks.
        wired = dict(common)
        wired["protocol_spec"] = {
            "study_path": "empirical/external/demo-v1",
            "evidence_tier": "external-world",
            "round_number": 1,
            "collateral_damage_gates": ["benign_keep"],
            "c0_null_twin": {"name": "C0_null"},
            "no_live_code_reason": "Unit test fixture exercises no live module.",
        }
        wired["sentinel_value"] = 1
        wired["strict_alpha"] = True
        wired["events"] = 6
        wired["alpha"] = Fraction(1, 32)
        wired_report = hsc.run_v2_checks(**wired)
        self.assertFalse(wired_report["overall_ok"])
        self.assertEqual(wired_report["passed_count"], 11)


if __name__ == "__main__":
    unittest.main()
