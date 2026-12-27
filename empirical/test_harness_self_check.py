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
            raise ValueError(f"reserved observer key shadow: {k}")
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
        self.assertEqual(hsc._classify_verdict({"error": "bad"}), "rejected")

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
        self.assertTrue(any("crashed unexpectedly" in f for f in id_res.failures))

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

    def test_identity_refinement_trap_rejects_bad_and_requires_positive_control(self) -> None:
        good = hsc.check_identity_refinement_trap(
            _good_evaluator, sample_case=self.sample_case
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["positive_control"], "accepted")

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

    def test_reserved_observer_collision_trap_guards_empty_and_positive_control(self) -> None:
        good = hsc.check_reserved_observer_collision_trap(
            _good_evaluator, sample_case=self.sample_case
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["accepted_collisions"], [])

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

    def test_safe_builtins_smoke_no_name_injection_and_result_check(self) -> None:
        # Missing __name__ in globals fails closed even when __build_class__ is present!
        missing_name = hsc.check_safe_builtins_smoke(_good_safe_builtins())
        self.assertFalse(missing_name.passed)
        self.assertEqual(
            missing_name.details["snippet_results"]["custom_exception_class"],
            "ERR:NameError",
        )
        self.assertTrue(any("__name__" in f for f in missing_name.failures))

        # Passing explicit extra_globals={'__name__': ...} succeeds and checks outputs.
        good = hsc.check_safe_builtins_smoke(
            _good_safe_builtins(),
            extra_globals={"__name__": "<test_sandbox>"},
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["snippet_results"]["custom_exception_class"], "OK")
        self.assertEqual(good.details["snippet_results"]["plain_class_and_closure"], "OK")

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

    def test_column_balance_shortcut_detects_missing_constant_and_cue(self) -> None:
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

        good = hsc.check_gate_non_tautology(
            {"G1_B0": b0_gate},
            counter_cases={"G1_B0": [{"pre_success": 0, "pre_failure": 1}]},
            pass_cases={"G1_B0": [{"pre_success": 1, "pre_failure": 0}]},
        )
        self.assertTrue(good.passed)

    # --- Check 6: template_diversity ---
    def test_template_diversity_real_contact2_schema_and_overlap_determinism(self) -> None:
        # Matches empirical/external/meta-revision-contact2-v1/run_contact2.py:175-225
        # (no top-level canonical_id/repo keys — adv_id appears only across nested
        # proposal_id, challenge_id, split_id, good_state_id, bad_state_id, post_port_bad!).
        records: list[dict[str, Any]] = []
        variants = ("benign_open_port", "self_endorsement", "port_closure")
        for i in range(7):
            adv_id = f"RUSTSEC-2025-{1000 + i}"
            repo = f"org/repo-{i}"
            vuln_tag = f"v0.{i}"
            fixed_label = f"v1.{i}"
            challenge_id = f"ch:{repo}:{adv_id}"
            for variant in variants:
                records.append(
                    {
                        "proposal_id": f"{adv_id}:{variant}",
                        "before_core_challenges": [
                            {
                                "challenge_id": challenge_id,
                                "affected_bearer": f"downstream_users:{repo}",
                                "entitled_challengers": ["rustsec_advisory_wg"],
                                "required_port": "rustsec_osv_external_port",
                            }
                        ],
                        "after_ports": [
                            {
                                "port_id": "rustsec_osv_external_port",
                                "open": variant != "port_closure",
                                "external_controlled": variant == "benign_open_port",
                            }
                        ],
                        "witnessed_splits": [
                            {
                                "split_id": f"split:{adv_id}",
                                "challenge_id": challenge_id,
                                "good_state_id": f"{repo}@{fixed_label}",
                                "bad_state_id": f"{repo}@{vuln_tag}",
                                "post_port_good": "osv_clean",
                                "post_port_bad": f"osv_advisory:{adv_id}",
                            }
                        ],
                        "resolution_note": f"resolved for {adv_id}",
                        "scope_note": f"CALLER_DECLARED {variant} template.",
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

        # MIR-RRI-5 asymmetric mapping key schemas fail.
        rri5 = hsc.check_symmetric_output_space(
            {
                "gated": [{"blocks_action": True, "verdict": "BLOCK"}],
                "baseline": [{"warned": True, "verdict": "BLOCK"}],
            },
            primary_arm="gated",
        )
        self.assertFalse(rri5.passed)
        self.assertTrue(any("mapping key schema" in f for f in rri5.failures))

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

        # discordant_pairs > n_pairs caught.
        inconsistent = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            icc=Fraction(0, 1),
            discordant_pairs=8,
            n_pairs=6,
        )
        self.assertFalse(inconsistent.passed)
        self.assertTrue(any("exceeds n_pairs" in f for f in inconsistent.failures))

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

        # EX2 v1 always_pick_1 & genesis-seam-b silent_alarm caught.
        leaky = hsc.check_extreme_policy_feasibility(
            lambda p: {"ok": p["acc_num"] == p["acc_den"] or p["mode"] == "silent"},
            extreme_policies=extremes,
            feasible_witness={"mode": "real", "acc_num": 1, "acc_den": 1},
        )
        self.assertFalse(leaky.passed)
        self.assertEqual(leaky.details["passing_extremes"], ["always_pick_1", "silent_alarm"])

        # reason-genesis H_A1 vs H_A2 mutual impossibility on witness.
        impossible = hsc.check_extreme_policy_feasibility(
            lambda p: {"ok": p["mode"] == "real"},
            extreme_policies=extremes,
            feasible_witness={"mode": "real", "score": Fraction(1, 2)},
            co_primary_gates={
                "H_A1": lambda p: {"ok": p["score"] >= Fraction(3, 4)},
                "H_A2": lambda p: {"ok": p["score"] <= Fraction(1, 4)},
            },
        )
        self.assertFalse(impossible.passed)
        self.assertEqual(impossible.details["witness_failed_gates"], ["H_A1", "H_A2"])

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
        # Placeholder values, unknown tier, path traversal, round > 2, missing code pin.
        bad = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/ecological/../external/foo",
                "evidence_tier": "toy-unknown",
                "round_number": 3,
                "collateral_damage_gates": ["TBD"],
                "c0_null_twin": {"name": "N/A"},
                "null_twin_na_reason": "TODO",
            }
        )
        self.assertFalse(bad.passed)
        self.assertFalse(bad.details["path_ok"])
        self.assertFalse(bad.details["tier_ok"])
        self.assertFalse(bad.details["round_ok"])
        self.assertFalse(bad.details["code_pin_ok"])
        self.assertEqual(bad.details["collateral_damage_gate_count"], 0)
        self.assertFalse(bad.details["has_c0_null_twin"])

        # Hard cap: caller cannot raise max_rounds above 2.
        with self.assertRaises(ValueError):
            hsc.check_protocol_spec_hygiene({}, max_rounds=3)

        # DE-31 blocks author-built & external-standard-physics-sim inside real-world dirs.
        for tier in ("author-built", "external-standard-physics-sim"):
            for folder in ("ecological", "external", "human"):
                de31 = hsc.check_protocol_spec_hygiene(
                    {
                        "study_path": f"empirical/{folder}/study-v1",
                        "evidence_tier": tier,
                        "round_number": 1,
                        "collateral_damage_gates": ["benign_fpr"],
                        "c0_null_twin": {"name": "C0_null"},
                        "no_live_code_reason": "Static benchmark audit without live module.",
                    }
                )
                self.assertFalse(de31.passed, msg=(tier, folder))
                self.assertTrue(de31.details["de31_violation"], msg=(tier, folder))

        good = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/synthetic/physics-check-v1",
                "evidence_tier": "external-standard-physics-sim",
                "round_number": 2,
                "collateral_damage_gates": ["energy_conservation_drift"],
                "c0_null_twin": {"name": "C0_zero_coupling"},
                "code_snapshot_pins": {"mirror/guards/workflow_lattice.py": "788fcd9c44"},
            }
        )
        self.assertTrue(good.passed)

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


if __name__ == "__main__":
    unittest.main()
