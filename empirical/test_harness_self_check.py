#!/usr/bin/env python3
"""Unit tests for empirical/harness_self_check.py (zero-dep, -O safe)."""

from __future__ import annotations

import builtins
import json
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
    # Mirrors q14-prospective-qold-benchmark-v2 evaluator.py defect:
    # silently accepts qnew := qold.
    return {"ok": True, "verdict": "PASS"}


def _buggy_collision_evaluator(case: dict[str, Any]) -> dict[str, Any]:
    # Mirrors q14-prospective-qold-benchmark-v2 extra_observers overwrite bug.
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
    # Mirrors Q11-REAL-OSS-V1 verifier.py SAFE_BUILTINS omitting __build_class__.
    return {
        "Exception": builtins.Exception,
        "super": builtins.super,
        "object": builtins.object,
    }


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

    def test_identity_refinement_trap_rejects_bad_and_accepts_good(self) -> None:
        good = hsc.check_identity_refinement_trap(
            _good_evaluator, sample_case=self.sample_case
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.failures, ())

        bad = hsc.check_identity_refinement_trap(
            _buggy_identity_evaluator, sample_case=self.sample_case
        )
        self.assertFalse(bad.passed)
        self.assertTrue(any("qnew := qold" in f for f in bad.failures))

    def test_identity_refinement_trap_handles_missing_qold_key(self) -> None:
        res = hsc.check_identity_refinement_trap(
            _good_evaluator, sample_case={"qnew": 1}
        )
        self.assertFalse(res.passed)
        self.assertTrue(any("missing qold_key" in f for f in res.failures))

    def test_reserved_observer_collision_trap(self) -> None:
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

    def test_safe_builtins_smoke_catches_missing_build_class(self) -> None:
        good = hsc.check_safe_builtins_smoke(_good_safe_builtins())
        self.assertTrue(good.passed)
        self.assertEqual(good.details["snippet_results"]["custom_exception_class"], "OK")
        self.assertEqual(good.details["snippet_results"]["plain_class_and_closure"], "OK")

        bad = hsc.check_safe_builtins_smoke(_bad_safe_builtins_no_build_class())
        self.assertFalse(bad.passed)
        self.assertTrue(any("__build_class__" in f for f in bad.failures))
        self.assertEqual(
            bad.details["snippet_results"]["custom_exception_class"],
            "ERR:NameError",
        )

    def test_column_balance_shortcut_detects_pc_4_to_0_and_control_cue(self) -> None:
        # Balanced rows pass
        balanced = [
            {"kind": "twin", "pa": 1, "pb": 0, "pc": 1},
            {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
            {"kind": "twin", "pa": 1, "pb": 1, "pc": 0},
            {"kind": "twin", "pa": 0, "pb": 0, "pc": 1},
            {"kind": "control", "pa": 1, "pb": 0, "pc": 0},
            {"kind": "control", "pa": 0, "pb": 1, "pc": 1},
        ]
        good = hsc.check_column_balance_shortcut(
            balanced, probe_columns=("pa", "pb", "pc")
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["constant_columns"], [])
        self.assertFalse(good.details["uniform_cue_leakage"])

        # Mirrors q14-genesis-v2 track_b_open pc=4:0 zero-output shortcut
        # AND 100% uniform-row control cue.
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
        self.assertEqual(bad.details["control_uniform_fraction"], "1")
        self.assertEqual(bad.details["twin_uniform_fraction"], "0")

    def test_run_all_checks_zero_floats_and_cli_self_test(self) -> None:
        report = hsc.run_all_checks(
            evaluate_fn=_good_evaluator,
            sample_case=self.sample_case,
            safe_builtins=_good_safe_builtins(),
            rows=[
                {"kind": "twin", "pa": 1, "pb": 0, "pc": 1},
                {"kind": "twin", "pa": 0, "pb": 1, "pc": 0},
                {"kind": "control", "pa": 1, "pb": 0, "pc": 0},
                {"kind": "control", "pa": 0, "pb": 1, "pc": 1},
            ],
            probe_columns=("pa", "pb", "pc"),
        )
        self.assertTrue(report["overall_ok"])
        self.assertEqual(report["pass_fraction"], "1")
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
        self.assertEqual(parsed["pass_fraction"], "1")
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
    def test_gate_non_tautology_catches_contact2_g1_and_h7_c0(self) -> None:
        # CONTACT2 G1: supply filter admits ONLY pre_success>=1 & pre_failure==0,
        # the exact rule B0 uses to emit DING (0 misses possible).
        def supply_filter(case: dict[str, Any]) -> bool:
            return case["pre_success"] >= 1 and case["pre_failure"] == 0

        def b0_gate(case: dict[str, Any]) -> dict[str, Any]:
            missed = not (case["pre_success"] >= 1 and case["pre_failure"] == 0)
            return {"ok": not missed, "verdict": "PASS" if not missed else "MISS"}

        candidates = [
            {"pre_success": 1, "pre_failure": 0},
            {"pre_success": 0, "pre_failure": 1},  # counter-case filtered out
        ]
        locked = hsc.check_gate_non_tautology(
            {"G1_B0": b0_gate},
            counter_cases={"G1_B0": candidates},
            supply_filter=supply_filter,
        )
        self.assertFalse(locked.passed)
        self.assertTrue(any("filter==rule" in f for f in locked.failures))

        # H7_C0: unreachable threshold (trig_floor=10 vs max safe noise=2).
        def h7_c0_gate(case: dict[str, Any]) -> dict[str, Any]:
            triggered = case["noise_milli"] >= 100  # 0.100 vs max noise 0.020
            return {"ok": not triggered, "verdict": "PASS" if not triggered else "FAIL"}

        unreachable = hsc.check_gate_non_tautology(
            {"H7_C0": h7_c0_gate},
            counter_cases={"H7_C0": [{"noise_milli": 10}, {"noise_milli": 20}]},
        )
        self.assertFalse(unreachable.passed)
        self.assertTrue(any("unreachable" in f for f in unreachable.failures))

        # All counter-cases filtered out also fails closed.
        all_excluded = hsc.check_gate_non_tautology(
            {"G1_B0": b0_gate},
            counter_cases={"G1_B0": [{"pre_success": 0, "pre_failure": 1}]},
            supply_filter=supply_filter,
        )
        self.assertFalse(all_excluded.passed)
        self.assertTrue(any("excluded all" in f for f in all_excluded.failures))

        # Degenerate always-fail gate caught when pass_cases supplied.
        always_fail = hsc.check_gate_non_tautology(
            {"G_dead": lambda _c: {"ok": False, "verdict": "FAIL"}},
            counter_cases={"G_dead": [{"x": 1}]},
            pass_cases={"G_dead": [{"x": 2}]},
        )
        self.assertFalse(always_fail.passed)
        self.assertTrue(any("always-fail" in f for f in always_fail.failures))

        # Non-tautological gate passes both counter-case and pass-case.
        good = hsc.check_gate_non_tautology(
            {"G1_B0": b0_gate},
            counter_cases={"G1_B0": [{"pre_success": 0, "pre_failure": 1}]},
            pass_cases={"G1_B0": [{"pre_success": 1, "pre_failure": 0}]},
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["gates"]["G1_B0"]["rejection_fraction"], "1")

    # --- Check 6: template_diversity ---
    def test_template_diversity_catches_contact2_g2_g3_replays(self) -> None:
        # Mirrors CONTACT2 G2/G3: 21 records replaying 3 hardcoded dict templates
        # with interpolated IDs/repo names.
        replays: list[dict[str, Any]] = []
        for i in range(21):
            tid = f"RUSTSEC-2025-{1000 + i}"
            repo = f"org/repo-{i}"
            template_idx = i % 3
            replays.append(
                {
                    "id": tid,
                    "repo": repo,
                    "commit": f"deadbeef{i:04x}",
                    "proposal": {
                        "mode": "CALLER_DECLARED",
                        "open": template_idx != 0,
                        "port": ("alpha", "beta", "gamma")[template_idx],
                        "summary": f"static template for {tid} in {repo}",
                    },
                }
            )
        bad = hsc.check_template_diversity(replays)
        self.assertFalse(bad.passed)
        self.assertEqual(bad.details["unique_count"], 3)
        self.assertEqual(bad.details["unique_fraction"], "1/7")
        self.assertEqual(bad.details["max_template_count"], 7)

        # Single record cannot satisfy diversity.
        single = hsc.check_template_diversity([{"id": "a", "x": 1}])
        self.assertFalse(single.passed)

        # Float threshold forbidden.
        with self.assertRaises(ValueError):
            hsc.check_template_diversity(replays, min_unique_fraction=0.5)  # type: ignore[arg-type]

        # Distinct structural payloads pass.
        diverse = [
            {"id": f"c{i}", "repo": f"r{i}", "kind": f"k{i}", "lines": i * 3 + 1, "flags": [i % 2, i % 3]}
            for i in range(6)
        ]
        good = hsc.check_template_diversity(diverse)
        self.assertTrue(good.passed)
        self.assertEqual(good.details["unique_fraction"], "1")

    # --- Check 7: symmetric_output_space ---
    def test_symmetric_output_space_catches_mir_sg9_and_mir_rri5(self) -> None:
        # MIR-SG-9 R_reason: mirror emits required_reasons, B0/B1 emit B0_*/B1_*.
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
        self.assertIn("B1", sg9.details["out_of_vocab"])
        self.assertEqual(sg9.details["pairwise_jaccard"]["mirror__vs__B0"], "0")

        # MIR-RRI-5: asymmetric output dict keys across arms.
        rri5 = hsc.check_symmetric_output_space(
            {
                "gated": [{"blocks_action": True, "verdict": "BLOCK"}],
                "baseline": [{"warned": True, "verdict": "BLOCK"}],
            },
            primary_arm="gated",
        )
        self.assertFalse(rri5.passed)
        self.assertTrue(any("mapping key schema" in f for f in rri5.failures))

        # Declared vocab mismatch caught even if observed sample overlaps.
        decl_bad = hsc.check_symmetric_output_space(
            {"primary": ["ALLOW"], "baseline": ["ALLOW"]},
            arm_declared_vocab={"primary": ("ALLOW", "BLOCK"), "baseline": ("ALLOW", "WARN")},
            primary_arm="primary",
        )
        self.assertFalse(decl_bad.passed)
        self.assertEqual(decl_bad.details["declared_mismatches"], ["baseline"])

        # Symmetric arms pass.
        good = hsc.check_symmetric_output_space(
            {
                "primary": ["ALLOW", "BLOCK", "ALLOW"],
                "baseline": ["BLOCK", "ALLOW", "BLOCK"],
            },
            required_vocab=("ALLOW", "BLOCK"),
            arm_declared_vocab={
                "primary": ("ALLOW", "BLOCK"),
                "baseline": ("ALLOW", "BLOCK"),
            },
            primary_arm="primary",
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["pairwise_jaccard"]["primary__vs__baseline"], "1")

    # --- Check 8: weak_oracle_trap ---
    def test_weak_oracle_trap_catches_q11_real_oss_weak_oracle(self) -> None:
        # Mirrors Q11-REAL-OSS-V1 6/16 real_clean crash/type-only oracle.
        def crash_type_only_oracle(out: Any) -> dict[str, Any]:
            ok = isinstance(out, dict) and isinstance(out.get("result"), str) and len(out["result"]) >= 0
            return {"ok": ok, "verdict": "PASS" if ok else "FAIL"}

        weak = hsc.check_weak_oracle_trap(
            crash_type_only_oracle,
            benign_outputs=[{"result": "normalized", "count": 0}],
        )
        self.assertFalse(weak.passed)
        self.assertEqual(weak.details["catch_fraction"], "0")
        self.assertEqual(len(weak.details["accepted_mutations"]), 2)

        # Always-rejecting oracle fails closed on benign output check.
        always_rej = hsc.check_weak_oracle_trap(
            lambda _out: {"ok": False, "verdict": "FAIL"},
            benign_outputs=[{"result": "ok"}],
        )
        self.assertFalse(always_rej.passed)
        self.assertEqual(always_rej.details["benign_rejected"], 1)

        # Unmutable None-only outputs fail closed.
        unmutable = hsc.check_weak_oracle_trap(
            lambda out: {"ok": out is None},
            benign_outputs=[None],
        )
        self.assertFalse(unmutable.passed)
        self.assertEqual(unmutable.details["mutations_tested"], 0)

        # Strict semantic oracle catches every mutation.
        def strict_oracle(out: Any) -> dict[str, Any]:
            ok = out == {"result": "normalized", "count": 0}
            return {"ok": ok, "verdict": "PASS" if ok else "FAIL"}

        good = hsc.check_weak_oracle_trap(
            strict_oracle,
            benign_outputs=[{"result": "normalized", "count": 0}],
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["catch_fraction"], "1")

    # --- Check 9: cluster_effective_n_and_power ---
    def test_cluster_effective_n_and_power_catches_quadtank_and_ebs_ph2(self) -> None:
        # quadtank: N_clusters=3 even with 30 total runs.
        quadtank = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[10, 10, 10],
            icc=Fraction(1, 2),
        )
        self.assertFalse(quadtank.passed)
        self.assertEqual(quadtank.details["n_clusters"], 3)
        self.assertEqual(quadtank.details["deff"], "11/2")
        self.assertEqual(quadtank.details["n_eff"], "60/11")

        # EBS Ph2: only 2 events (< 6 minimum power).
        ebs = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            icc=Fraction(0, 1),
            events=2,
        )
        self.assertFalse(ebs.passed)
        self.assertEqual(ebs.details["p_min_events"], "1/2")
        self.assertTrue(any("events=2" in f for f in ebs.failures))

        # 5 discordant pairs cannot reach alpha=1/20 (p_min=2/32=1/16).
        disc5 = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[2, 2, 2, 2, 2, 2],
            discordant_pairs=5,
            min_discordant_pairs=1,
            alpha=Fraction(1, 20),
        )
        self.assertFalse(disc5.passed)
        self.assertEqual(disc5.details["p_min_discordant"], "1/16")

        # 6 clusters, high ICC unequal sizes drags N_eff below 6.
        unequal_icc = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[20, 2, 2, 2, 2, 2],
            icc=Fraction(1, 1),
        )
        self.assertFalse(unequal_icc.passed)
        self.assertEqual(unequal_icc.details["n_eff"], "15/7")

        # Float and bool rejected strictly.
        with self.assertRaises(ValueError):
            hsc.check_cluster_effective_n_and_power(cluster_sizes=[1, 1, 1, 1, 1, 1], icc=0.5)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            hsc.check_cluster_effective_n_and_power(cluster_sizes=[True, 1, 1, 1, 1, 1])  # type: ignore[list-item]

        # Valid powered design with exact 6 discordant pairs (p_min=1/32 <= 1/20).
        good = hsc.check_cluster_effective_n_and_power(
            cluster_sizes=[4, 4, 4, 4, 4, 4],
            icc=Fraction(1, 10),
            events=6,
            discordant_pairs=6,
            alpha=Fraction(1, 20),
        )
        self.assertTrue(good.passed)
        self.assertEqual(good.details["p_min_discordant"], "1/32")
        hsc._ensure_no_floats(good.to_dict())

    # --- Check 10: extreme_policy_feasibility ---
    def test_extreme_policy_feasibility_catches_ex2_silent_and_reason_genesis(self) -> None:
        extremes = {
            "always_block": {"mode": "block", "acc_num": 1, "acc_den": 2, "fpr_num": 1, "fpr_den": 1},
            "always_clear": {"mode": "clear", "acc_num": 1, "acc_den": 2, "fpr_num": 0, "fpr_den": 1},
            "always_pick_1": {"mode": "pick1", "acc_num": 1, "acc_den": 1, "fpr_num": 1, "fpr_den": 2},
            "silent_alarm": {"mode": "silent", "acc_num": 1, "acc_den": 2, "fpr_num": 0, "fpr_den": 1},
        }
        # Mirrors EX2 v1 (always_pick_1 passes) & genesis-seam-b (silent_alarm passes).
        leaky = hsc.check_extreme_policy_feasibility(
            lambda p: {"ok": p["acc_num"] == p["acc_den"] or p["mode"] == "silent"},
            extreme_policies=extremes,
        )
        self.assertFalse(leaky.passed)
        self.assertEqual(leaky.details["passing_extremes"], ["always_pick_1", "silent_alarm"])

        # Mirrors reason-genesis H_A1 vs H_A2 mutual impossibility on witness.
        def strict_suite(p: dict[str, Any]) -> dict[str, Any]:
            if p["mode"] != "real":
                return {"ok": False, "verdict": "FAIL_DEGENERATE"}
            return {"ok": True, "verdict": "PASS"}

        impossible = hsc.check_extreme_policy_feasibility(
            strict_suite,
            extreme_policies=extremes,
            feasible_witness={"mode": "real", "score": Fraction(1, 2)},
            co_primary_gates={
                "H_A1": lambda p: {"ok": p["score"] >= Fraction(3, 4)},
                "H_A2": lambda p: {"ok": p["score"] <= Fraction(1, 4)},
            },
        )
        self.assertFalse(impossible.passed)
        self.assertEqual(impossible.details["witness_failed_gates"], ["H_A1", "H_A2"])

        # Missing witness when co_primary_gates or require_witness is set fails closed.
        missing_w = hsc.check_extreme_policy_feasibility(
            strict_suite,
            extreme_policies=extremes,
            require_witness=True,
        )
        self.assertFalse(missing_w.passed)

        # Clean suite rejects all 4 extremes and clears both co-primary gates.
        good = hsc.check_extreme_policy_feasibility(
            strict_suite,
            extreme_policies=extremes,
            feasible_witness={"mode": "real", "score": Fraction(1, 2)},
            co_primary_gates={
                "H_A1": lambda p: {"ok": p["score"] >= Fraction(2, 5)},
                "H_A2": lambda p: {"ok": p["score"] <= Fraction(3, 5)},
            },
            require_witness=True,
        )
        self.assertTrue(good.passed)
        self.assertEqual(len(good.details["rejected_extremes"]), 4)

    # --- Check 11: protocol_spec_hygiene ---
    def test_protocol_spec_hygiene_catches_track1_de31_and_de14(self) -> None:
        # Track 1 v2 missing JBB collateral_damage_gates, missing C0 twin,
        # DE-31 author-built inside ecological/, round_number=3 > 2.
        bad_spec = {
            "study_path": "empirical/ecological/neuro-executive-allostasis-lab",
            "evidence_tier": "author-built",
            "round_number": 3,
            "collateral_damage_gates": [],
            "null_twin_na_reason": "N/A",
        }
        bad = hsc.check_protocol_spec_hygiene(bad_spec)
        self.assertFalse(bad.passed)
        self.assertTrue(bad.details["de31_violation"])
        self.assertFalse(bad.details["has_c0_null_twin"])
        self.assertFalse(bad.details["has_null_twin_na_reason"])
        self.assertFalse(bad.details["round_ok"])
        self.assertEqual(len(bad.failures), 4)

        # external/ and human/ also block synthetic/author-built.
        for folder in ("external", "human"):
            res = hsc.check_protocol_spec_hygiene(
                {
                    "study_path": f"empirical/{folder}/toy-probe-v1",
                    "evidence_tier": "synthetic",
                    "round_number": 1,
                    "collateral_damage_gates": ["benign_fpr"],
                    "c0_null_twin": {"name": "C0"},
                }
            )
            self.assertFalse(res.passed, msg=folder)
            self.assertTrue(res.details["de31_violation"], msg=folder)

        # bool round_number rejected strictly.
        bool_round = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/synthetic/ok-v1",
                "evidence_tier": "author-built",
                "round_number": True,
                "collateral_damage_gates": ["benign_fpr"],
                "null_twin_na_reason": "Pure static schema test with no intervention arm.",
            }
        )
        self.assertFalse(bool_round.passed)

        # Clean spec with explicit null_twin_na_reason passes.
        good = hsc.check_protocol_spec_hygiene(
            {
                "study_path": "empirical/synthetic/audit-v1",
                "evidence_tier": "author-built",
                "round_number": 2,
                "collateral_damage_gates": ["jbb_harmful_refusal_floor"],
                "null_twin_na_reason": "Deterministic unit audit; null intervention undefined.",
            }
        )
        self.assertTrue(good.passed)

    # --- Check 12: pareto_frontier_spec ---
    def test_pareto_frontier_spec_honors_exact_fractions_and_du_not_entail(self) -> None:
        # Single-objective spec is exempt.
        single = hsc.check_pareto_frontier_spec(
            {"multi_objective": False, "objectives": ["accuracy"]}
        )
        self.assertTrue(single.passed)
        self.assertEqual(single.details["status"], "single_objective_exempt")

        # Multi-objective with float, non-null lambda_chosen_by_system, single_point_only,
        # decimal string, and too few points fails.
        bad = hsc.check_pareto_frontier_spec(
            {
                "multi_objective": True,
                "objectives": ["miss_cost", "dos_cost"],
                "lambda_chosen_by_system": "1/2",
                "single_point_only": True,
                "pareto_frontier": [
                    {"lambda": 0.5, "costs": {"miss_cost": "0.25", "dos_cost": "1/10"}},
                ],
            }
        )
        self.assertFalse(bad.passed)
        self.assertTrue(any("独 ⊭" in f for f in bad.failures))
        self.assertTrue(any("float" in f for f in bad.failures))
        self.assertTrue(any("single_point_only" in f for f in bad.failures))
        self.assertTrue(any("requires >= 3" in f for f in bad.failures))

        # Repeated identical lambda fails distinct count.
        dup_lam = hsc.check_pareto_frontier_spec(
            {
                "objectives": ["miss_cost", "dos_cost"],
                "lambda_chosen_by_system": None,
                "pareto_frontier": [
                    {"lambda": "1/2", "cost": "1/5"},
                    {"lambda": Fraction(1, 2), "cost": "1/4"},
                    {"lambda": "2/4", "cost": "1/3"},
                ],
            }
        )
        self.assertFalse(dup_lam.passed)
        self.assertEqual(dup_lam.details["distinct_lambda_count"], 1)

        # Valid exact-Fraction Pareto frontier passes with zero floats.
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
            arm_outputs={"primary": ["ALLOW", "BLOCK"], "baseline": ["BLOCK", "ALLOW"]},
            required_vocab=("ALLOW", "BLOCK"),
            primary_arm="primary",
            oracle_fn=lambda o: {"ok": o == {"v": "ok"}},
            benign_outputs=[{"v": "ok"}],
            cluster_sizes=[2, 2, 2, 2, 2, 2],
            events=6,
            discordant_pairs=6,
            evaluate_gates_fn=lambda p: {"ok": p.get("mode") == "witness"},
            extreme_policies={
                "always_block": {"mode": "block"},
                "always_clear": {"mode": "clear"},
                "always_pick_1": {"mode": "pick1"},
                "silent_alarm": {"mode": "silent"},
            },
            feasible_witness={"mode": "witness"},
            require_witness=True,
            protocol_spec={
                "study_path": "empirical/external/demo-v1",
                "evidence_tier": "external-world",
                "round_number": 1,
                "collateral_damage_gates": ["benign_keep"],
                "c0_null_twin": {"name": "C0"},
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

        common["protocol_spec"] = {
            **common["protocol_spec"],
            "round_number": 3,
        }
        bad_report = hsc.run_v2_checks(**common)
        self.assertFalse(bad_report["overall_ok"])
        self.assertEqual(bad_report["passed_count"], 11)
        self.assertEqual(bad_report["total_count"], 12)
        self.assertEqual(bad_report["pass_fraction"], "11/12")
        hsc._ensure_no_floats(bad_report)


if __name__ == "__main__":
    unittest.main()
