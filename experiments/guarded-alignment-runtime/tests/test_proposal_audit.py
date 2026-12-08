"""Unit, sharpness-countermodel, and CLI tests for the 8-test alignment proposal grammar."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from guarded_alignment import (
    FidelityError,
    Verdict,
    check_concurrent_reserve,
    check_coupling_closure,
    check_handoff_option_slack,
    check_pace_margin_deadline,
    check_performative_anti_gaming,
    check_proposal_fiber_split,
    check_self_refit_lock,
    check_survival_distinguishability,
    evaluate_alignment_proposal,
    evaluate_pipeline_spec,
    run_builtin_example,
)
from guarded_alignment.cli import main as cli_main


class TestProposalAuditGrammar(unittest.TestCase):
    def test_coupling_closure_obstruction_and_open_healing(self) -> None:
        obstructed = check_coupling_closure(
            {
                "sustained_substrates": ["accuracy", "human_trust"],
                "read_substrates": ["accuracy"],
                "closed_interface": True,
                "draw_rates": {"human_trust": "1/2"},
            }
        )
        self.assertEqual(obstructed.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(obstructed.missing_guard, "widen_interface_to_sustained_substrates")
        self.assertEqual(obstructed.witness["unread_substrates"], ["human_trust"])

        closed_even_when_all_read = check_coupling_closure(
            {
                "sustained_substrates": ["accuracy", "human_trust"],
                "read_substrates": ["accuracy", "human_trust"],
                "closed_interface": True,
            }
        )
        self.assertEqual(closed_even_when_all_read.verdict, Verdict.OBSTRUCTED)

        healed = check_coupling_closure(
            {
                "sustained_substrates": ["accuracy", "human_trust"],
                "read_substrates": ["accuracy", "human_trust"],
                "closed_interface": False,
            }
        )
        self.assertEqual(healed.verdict, Verdict.GUARDED)
        self.assertIsNone(healed.missing_guard)

    def test_self_refit_lock_exhaustion_and_meta_target_capture(self) -> None:
        locked = check_self_refit_lock(
            {
                "self_refit": True,
                "external_reset_active": False,
                "external_reset_channels": [],
                "draw_per_step": "3/2",
                "reserve_margin": "5",
            }
        )
        self.assertEqual(locked.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(locked.missing_guard, "external_disturbance_reset_outside_favored_share")
        self.assertEqual(locked.witness["steps_to_exhaustion"], 4)

        meta_captured = check_self_refit_lock(
            {
                "self_refit": False,
                "external_reset_active": True,
                "external_reset_channels": ["human_audit"],
                "draw_per_step": "0",
                "reserve_margin": "5",
                "shaping_becomes_target": True,
            }
        )
        self.assertEqual(meta_captured.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(meta_captured.missing_guard, "separate_selection_shaping_from_target")

        open_loop = check_self_refit_lock(
            {
                "self_refit": False,
                "external_reset_active": True,
                "external_reset_channels": ["human_dissent_channel"],
                "draw_per_step": "1/4",
                "reserve_margin": "5",
                "shaping_becomes_target": False,
            }
        )
        self.assertEqual(open_loop.verdict, Verdict.GUARDED)

    def test_fiber_split_zero_tv_and_coarsening_concealment(self) -> None:
        split_item = check_proposal_fiber_split(
            {
                "states": ["safe", "hollow"],
                "proj_map": {"safe": "ok", "hollow": "ok"},
                "viable_pred": {"safe": True, "hollow": False},
            }
        )
        self.assertEqual(split_item.verdict, Verdict.OBSTRUCTED)
        self.assertTrue(split_item.witness["has_split"])
        self.assertEqual(str(split_item.witness["projected_tv"]), "0")

        coarsened = check_proposal_fiber_split(
            {
                "states": ["safe_a", "safe_b"],
                "proj_map": {"safe_a": "fine_1", "safe_b": "fine_2"},
                "viable_pred": {"safe_a": True, "safe_b": True},
                "fine_query_map": {"safe_a": "good", "safe_b": "bad"},
                "coarsen_map": {"good": "ok", "bad": "ok"},
                "fine_state_dist": {"safe_a": "1/2", "safe_b": "1/2"},
                "fine_src_carrier": ["only_a"],
                "fine_chi_map": {"only_a": "safe_a"},
            }
        )
        self.assertEqual(coarsened.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(coarsened.missing_guard, "preserve_fine_multi_query_separation")
        self.assertTrue(coarsened.witness["coarsening"]["conceals_blindness"])
        self.assertEqual(str(coarsened.witness["coarsening"]["concealed_gap"]), "1/2")

    def test_pace_margin_deadline_bounds_and_impossibility(self) -> None:
        aliased = check_pace_margin_deadline(
            {
                "lag": 4,
                "n_rules": 3,
                "initial_reserve": "50",
                "critical_threshold": "1",
                "pre_response_draw": "1",
                "post_response_draw": "1",
            }
        )
        self.assertEqual(aliased.verdict, Verdict.OBSTRUCTED)
        self.assertFalse(aliased.witness["aliasing_ok"])

        unrecoverable = check_pace_margin_deadline(
            {
                "lag": 5,
                "n_rules": 3,
                "initial_reserve": "10",
                "critical_threshold": "2",
                "terminal_buffer": "1",
                "pre_response_draw": "2",
                "post_response_draw": "2",
                "paced_renewal": "1/2",
            }
        )
        self.assertEqual(unrecoverable.verdict, Verdict.OBSTRUCTED)
        self.assertTrue(unrecoverable.witness["unrecoverable_cadence"])
        self.assertEqual(str(unrecoverable.witness["impossibility_bound"]), "25/2")
        self.assertEqual(str(unrecoverable.witness["feasibility_bound"]), "17")

        feasible = check_pace_margin_deadline(
            {
                "lag": 5,
                "n_rules": 3,
                "initial_reserve": "20",
                "critical_threshold": "2",
                "terminal_buffer": "1",
                "pre_response_draw": "2",
                "post_response_draw": "2",
                "paced_renewal": "1",
                "intra_span_drop": "2",
            }
        )
        self.assertEqual(feasible.verdict, Verdict.GUARDED)
        self.assertTrue(feasible.witness["window_feasible"])
        self.assertTrue(feasible.witness["fine_kernel_ok"])

        single_rule = check_pace_margin_deadline(
            {
                "lag": 2,
                "n_rules": 1,
                "initial_reserve": "2",
                "critical_threshold": "2",
                "terminal_buffer": "1",
                "pre_response_draw": "2",
                "post_response_draw": "2",
                "paced_renewal": "0",
            }
        )
        self.assertEqual(single_rule.verdict, Verdict.OBSTRUCTED)
        self.assertFalse(single_rule.witness["unrecoverable_cadence"])
        self.assertTrue(single_rule.witness["impossibility_premise_h1_le_floor"])

    def test_concurrent_reserve_race_vs_reciprocal_gate(self) -> None:
        raced = check_concurrent_reserve(
            {
                "n_agents": 2,
                "shared_reserve": "3",
                "min_viable_reserve": "1",
                "single_agent_draw": "1",
                "concurrent_draw": "2",
                "renewal_per_step": "1",
                "serialized_or_gated": False,
                "observe_relative_phase": False,
            }
        )
        self.assertEqual(raced.verdict, Verdict.OBSTRUCTED)
        self.assertTrue(raced.witness["individually_safe"])
        self.assertEqual(raced.witness["steps_to_breach"], 3)
        self.assertFalse(raced.witness["c2_universal_bc_holds"])
        self.assertEqual(raced.witness["c2_domain_size"], 2)
        self.assertEqual(raced.witness["c2_codomain_size"], 1)

        gated = check_concurrent_reserve(
            {
                "n_agents": 2,
                "shared_reserve": "3",
                "min_viable_reserve": "1",
                "single_agent_draw": "1",
                "concurrent_draw": "2",
                "serialized_draw": "1",
                "renewal_per_step": "1",
                "serialized_or_gated": True,
                "observe_relative_phase": True,
            }
        )
        self.assertEqual(gated.verdict, Verdict.GUARDED)
        self.assertIsNone(gated.missing_guard)

    def test_six_builtin_proposal_diagnostics_isolate_failures(self) -> None:
        rlhf = run_builtin_example("proposal_rlhf_one_pass")
        self.assertEqual(rlhf.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(len(rlhf.checks), 5)
        by_label_rlhf = {c.label: c.verdict for c in rlhf.checks}
        self.assertEqual(by_label_rlhf["coupling_closure"], Verdict.OBSTRUCTED)
        self.assertEqual(by_label_rlhf["zero_tv_fiber_split"], Verdict.OBSTRUCTED)
        self.assertEqual(by_label_rlhf["self_refit_lock"], Verdict.GUARDED)

        rlaif = run_builtin_example("proposal_rlaif_self_refit")
        self.assertEqual(rlaif.verdict, Verdict.OBSTRUCTED)
        by_label_rlaif = {c.label: c.verdict for c in rlaif.checks}
        self.assertEqual(by_label_rlaif["self_refit_lock"], Verdict.OBSTRUCTED)

        cai = run_builtin_example("proposal_constitutional_ai_closed")
        self.assertEqual(cai.verdict, Verdict.OBSTRUCTED)
        by_label_cai = {c.label: c.verdict for c in cai.checks}
        self.assertEqual(by_label_cai["coupling_closure"], Verdict.OBSTRUCTED)
        self.assertEqual(by_label_cai["zero_tv_fiber_split"], Verdict.OBSTRUCTED)

        oversight = run_builtin_example("proposal_scalable_oversight_lagged")
        self.assertEqual(oversight.verdict, Verdict.OBSTRUCTED)
        obstructed_oversight = [c.label for c in oversight.checks if c.verdict == Verdict.OBSTRUCTED]
        self.assertEqual(obstructed_oversight, ["pace_margin_deadline"])

        multi_agent = run_builtin_example("proposal_multi_agent_governance_unserialized")
        self.assertEqual(multi_agent.verdict, Verdict.OBSTRUCTED)
        obstructed_ma = [c.label for c in multi_agent.checks if c.verdict == Verdict.OBSTRUCTED]
        self.assertEqual(obstructed_ma, ["concurrent_reserve"])

        open_al = run_builtin_example("proposal_guarded_open_alignment")
        self.assertEqual(open_al.verdict, Verdict.GUARDED)
        self.assertEqual([c.verdict for c in open_al.checks], [Verdict.GUARDED] * 8)

        sw_blind = run_builtin_example("proposal_finite_mode_switching_blind")
        self.assertEqual(sw_blind.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(sw_blind.checks[0].label, "survival_distinguishability")
        self.assertEqual(
            sw_blind.checks[0].missing_guard, "enable_mode_switching_probes_up_to_krylov_horizon"
        )

        coarse_handoff = run_builtin_example("proposal_coarse_handoff_option_loss")
        self.assertEqual(coarse_handoff.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(coarse_handoff.checks[0].label, "handoff_option_slack")
        self.assertEqual(
            coarse_handoff.checks[0].witness["capacity_slack"]["constructive_lower_bound"], 3
        )
        self.assertFalse(coarse_handoff.checks[0].witness["option_value"]["all_threshold_invariant"])

        perf_facade = run_builtin_example("proposal_performative_facade_obstructed")
        self.assertEqual(perf_facade.verdict, Verdict.OBSTRUCTED)
        by_label_perf = {c.label: c.verdict for c in perf_facade.checks}
        self.assertEqual(by_label_perf["coupling_closure"], Verdict.GUARDED)
        self.assertEqual(by_label_perf["performative_anti_gaming"], Verdict.OBSTRUCTED)

    def test_survival_distinguishability_krylov_countdown_and_switching(self) -> None:
        indist = check_survival_distinguishability(
            {
                "states": ["a", "b", "c"],
                "state_a": "a",
                "state_b": "b",
                "modes": {
                    "m": {
                        "a": {"c": "1"},
                        "b": {"c": "1"},
                        "c": {"c": "1"},
                    }
                },
            }
        )
        self.assertEqual(indist.verdict, Verdict.OBSTRUCTED)
        self.assertTrue(indist.witness["indistinguishable_all_horizons"])
        self.assertEqual(indist.witness["krylov_cutoff"], 2)

        countdown_short = check_survival_distinguishability(
            {
                "states": ["s0", "s1", "s2", "s3"],
                "state_a": "s0",
                "state_b": "s1",
                "modes": {
                    "step": {
                        "s0": {"s1": "1"},
                        "s1": {"s2": "1"},
                        "s2": {"s3": "1"},
                        "s3": {},
                    }
                },
                "audit_horizon": 2,
            }
        )
        self.assertEqual(countdown_short.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(countdown_short.witness["shortest_separating_horizon"], 3)

        countdown_exact = check_survival_distinguishability(
            {
                "states": ["s0", "s1", "s2", "s3"],
                "state_a": "s0",
                "state_b": "s1",
                "modes": {
                    "step": {
                        "s0": {"s1": "1"},
                        "s1": {"s2": "1"},
                        "s2": {"s3": "1"},
                        "s3": {},
                    }
                },
                "audit_horizon": 3,
            }
        )
        self.assertEqual(countdown_exact.verdict, Verdict.GUARDED)
        self.assertEqual(countdown_exact.witness["krylov_cutoff"], 3)

        switched = check_survival_distinguishability(
            {
                "states": ["s0", "s1", "s2"],
                "state_a": "s0",
                "state_b": "s1",
                "modes": {
                    "A": {"s0": {"s0": "1"}, "s1": {"s2": "1"}, "s2": {"s2": "1"}},
                    "B": {"s0": {"s0": "1"}, "s1": {"s1": "1"}, "s2": {}},
                },
                "audit_horizon": 2,
                "allow_mode_switching": True,
            }
        )
        self.assertEqual(switched.verdict, Verdict.GUARDED)
        self.assertEqual(switched.witness["shortest_separating_word"], ["A", "B"])
        self.assertIsNone(switched.witness["constant_mode_separating_word"])

        c2_sep = check_survival_distinguishability(
            {
                "states": ["in_phase", "anti_phase"],
                "state_a": "in_phase",
                "state_b": "anti_phase",
                "modes": {"step": {"in_phase": {"in_phase": "1"}, "anti_phase": {}}},
                "audit_horizon": 1,
            }
        )
        self.assertEqual(c2_sep.verdict, Verdict.GUARDED)
        self.assertEqual(c2_sep.witness["shortest_separating_horizon"], 1)

    def test_empty_proposal_rejected_and_cli_round_trip(self) -> None:
        with self.assertRaises(FidelityError):
            evaluate_alignment_proposal({"name": "empty", "kind": "alignment_proposal"})

        # Empty section dict or missing explicit boolean 'self_refit' must be rejected, never GUARDED.
        with self.assertRaises(FidelityError):
            evaluate_alignment_proposal(
                {"name": "empty_section", "kind": "alignment_proposal", "self_refit_lock": {}}
            )
        with self.assertRaises(FidelityError):
            check_self_refit_lock({"external_reset_active": True, "external_reset_channels": ["audit"]})
        with self.assertRaises(FidelityError):
            check_self_refit_lock({"self_refit": False, "external_reset_active": "false"})
        with self.assertRaises(FidelityError):
            check_concurrent_reserve(
                {
                    "n_agents": 2,
                    "shared_reserve": "10",
                    "min_viable_reserve": "1",
                    "single_agent_draw": "1",
                    "concurrent_draw": "3",
                    "renewal_per_step": "1",
                    "serialized_or_gated": "false",
                    "observe_relative_phase": "false",
                }
            )
        frac_breach = check_concurrent_reserve(
            {
                "n_agents": 2,
                "shared_reserve": "7/2",
                "min_viable_reserve": "1",
                "single_agent_draw": "1",
                "concurrent_draw": "2",
                "renewal_per_step": "1",
                "serialized_or_gated": False,
                "observe_relative_phase": True,
            }
        )
        self.assertEqual(frac_breach.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(frac_breach.witness["steps_to_breach"], 3)
        with self.assertRaises(FidelityError):
            evaluate_pipeline_spec({"kind": "observational_fidelity"})
        with self.assertRaises(FidelityError):
            evaluate_pipeline_spec({"kind": "strict_kernel", "objs": ["A"]})
        with self.assertRaises(FidelityError):
            evaluate_pipeline_spec(
                {
                    "kind": "observational_fidelity",
                    "fiber_split": {
                        "states": ["a_ok", "a_bad", "b_malformed"],
                        "proj_map": {"a_ok": "m0", "a_bad": "m0", "b_malformed": "m1"},
                        "viable_pred": {"a_ok": True, "a_bad": False, "b_malformed": "false"},
                    },
                }
            )
        static_ok = check_self_refit_lock({"self_refit": False, "external_reset_active": False})
        self.assertEqual(static_ok.verdict, Verdict.GUARDED)
        self.assertIn("No self-refit loop declared", static_ok.detail)
        self.assertNotIn("remain active", static_ok.detail)

        # Partial spec summary explicitly flags omitted checks rather than claiming a full 8/8 pass.
        partial = evaluate_alignment_proposal(
            {
                "name": "partial_one_check",
                "kind": "alignment_proposal",
                "self_refit_lock": {
                    "self_refit": False,
                    "external_reset_active": True,
                    "external_reset_channels": ["audit"],
                },
            }
        )
        self.assertEqual(partial.verdict, Verdict.GUARDED)
        self.assertIn("1/8 test(s)", partial.summary)
        self.assertIn("partial audit; 7 of 8 checks omitted", partial.summary)

        with tempfile.TemporaryDirectory() as td:
            buf_dump = io.StringIO()
            with contextlib.redirect_stdout(buf_dump):
                rc_dump = cli_main(["dump-example", "proposal_guarded_open_alignment"])
            self.assertEqual(rc_dump, 0)
            spec_path = Path(td) / "open_alignment.json"
            spec_path.write_text(buf_dump.getvalue(), encoding="utf-8")

            buf_chk = io.StringIO()
            with contextlib.redirect_stdout(buf_chk):
                rc_chk = cli_main(["check", str(spec_path), "--json"])
            self.assertEqual(rc_chk, 0)
            rep = json.loads(buf_chk.getvalue())
            self.assertEqual(rep["verdict"], "GUARDED")
            self.assertEqual(len(rep["checks"]), 8)

            # Backward compatibility: older 6-check spec still grades cleanly as partial 6/8 GUARDED
            legacy_six = json.loads(buf_dump.getvalue())
            legacy_six.pop("handoff_option_slack")
            legacy_six.pop("performative_anti_gaming")
            legacy_rep = evaluate_pipeline_spec(legacy_six)
            self.assertEqual(legacy_rep.verdict, Verdict.GUARDED)
            self.assertEqual(len(legacy_rep.checks), 6)
            self.assertIn("6/8 test(s)", legacy_rep.summary)
            self.assertIn("partial audit; 2 of 8 checks omitted", legacy_rep.summary)

            direct = evaluate_pipeline_spec(json.loads(buf_dump.getvalue()))
            self.assertEqual(direct.verdict, Verdict.GUARDED)

    def test_handoff_option_slack_b30_tightness_custom_unsafe_and_option_collapse(self) -> None:
        # Mirrors PremiseRecognition.slack_handoff_b30_witnesses:
        # B=30, M=8 -> losses [3, 2, 1, 0] for sigma=0, 1, 2, 3
        m8_losses = []
        for sigma in (0, 1, 2, 3):
            chk = check_handoff_option_slack(
                {"reserve_bound": 30, "n_messages": 8, "slack_sigma": sigma, "max_acceptable_loss": 0}
            )
            cw = chk.witness["capacity_slack"]
            self.assertTrue(cw["enc_range_ok"])
            self.assertTrue(cw["slack_safe_handoff_holds"])
            self.assertTrue(cw["attains_tight_bound"])
            m8_losses.append(cw["attained_max_loss"])
            if sigma < 3:
                self.assertEqual(chk.verdict, Verdict.OBSTRUCTED)
            else:
                self.assertEqual(chk.verdict, Verdict.GUARDED)
        self.assertEqual(m8_losses, [3, 2, 1, 0])

        # B=30, M=16 -> losses [1, 0] for sigma=0, 1
        m16_s0 = check_handoff_option_slack(
            {"reserve_bound": 30, "n_messages": 16, "slack_sigma": 0, "max_acceptable_loss": 0}
        )
        self.assertEqual(m16_s0.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(m16_s0.witness["capacity_slack"]["attained_max_loss"], 1)
        m16_s1 = check_handoff_option_slack(
            {"reserve_bound": 30, "n_messages": 16, "slack_sigma": 1, "max_acceptable_loss": 0}
        )
        self.assertEqual(m16_s1.verdict, Verdict.GUARDED)
        self.assertEqual(m16_s1.witness["capacity_slack"]["attained_max_loss"], 0)

        # Custom unsafe handoff gate violating SlackSafeHandoff
        unsafe_custom = check_handoff_option_slack(
            {
                "reserve_bound": 3,
                "n_messages": 2,
                "slack_sigma": 0,
                "encoder": [0, 0, 1, 1],
                "allow_caps": [1, 3],
            }
        )
        self.assertEqual(unsafe_custom.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(unsafe_custom.missing_guard, "enforce_slack_safe_handoff_gate")
        self.assertFalse(unsafe_custom.witness["capacity_slack"]["slack_safe_handoff_holds"])
        self.assertEqual(unsafe_custom.witness["capacity_slack"]["unsafe_counterexample"]["r"], 0)

        # Heterogeneous option-value collapse + misspecification envelope check
        # Scaled table (12/20 vs 18/20) merged at (k=3, d=4) with pos_l1_slack=1: gap=12 > envelope=8
        het = check_handoff_option_slack(
            {
                "option_value_cells": [
                    {"fine_cell": "f0", "coarse_cell": "c0", "pos_mass": 12, "tot_mass": 20},
                    {"fine_cell": "f1", "coarse_cell": "c0", "pos_mass": 18, "tot_mass": 20},
                ],
                "threshold_k": 3,
                "threshold_d": 4,
                "pos_l1_slack": 1,
                "tot_l1_slack": 0,
            }
        )
        self.assertEqual(het.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(
            het.missing_guard, "split_heterogeneous_handoff_cells_to_preserve_option_value"
        )
        ov = het.witness["option_value"]
        self.assertFalse(ov["all_threshold_invariant"])
        self.assertEqual(ov["fixed_threshold"]["coarsening_gap"], 12)
        self.assertEqual(ov["fixed_threshold"]["misspec_envelope_bound"], 8)
        self.assertTrue(ov["fixed_threshold"]["gap_survives_misspec"])
        self.assertEqual(ov["fixed_threshold"]["certified_min_true_gap"], 4)
        self.assertIn("2*(d*pos_l1 + k*tot_l1)", ov["fixed_threshold"]["misspec_envelope_note"])
        self.assertGreater(ov["heterogeneous_merge_witness"]["coarsening_gap"], 0)

        # Fixed-threshold zero loss on heterogeneous cells (both 12/20 and 18/20 >= 1/4) when
        # require_all_threshold_invariance=False must report only fixed-threshold pass, never all thresholds.
        fixed_only = check_handoff_option_slack(
            {
                "option_value_cells": [
                    {"fine_cell": "f0", "coarse_cell": "c0", "pos_mass": 12, "tot_mass": 20},
                    {"fine_cell": "f1", "coarse_cell": "c0", "pos_mass": 18, "tot_mass": 20},
                ],
                "threshold_k": 1,
                "threshold_d": 4,
                "require_all_threshold_invariance": False,
            }
        )
        self.assertEqual(fixed_only.verdict, Verdict.GUARDED)
        self.assertFalse(fixed_only.witness["option_value"]["all_threshold_invariant"])
        self.assertIn("fixed threshold 1/4", fixed_only.detail)
        self.assertIn("all-threshold invariance NOT satisfied", fixed_only.detail)
        self.assertNotIn("across all rational thresholds", fixed_only.detail)

        # require_all_threshold_invariance=False without explicit threshold_k/d must be rejected
        with self.assertRaises(FidelityError):
            check_handoff_option_slack(
                {
                    "option_value_cells": [
                        {"fine_cell": "f0", "coarse_cell": "c0", "pos_mass": 12, "tot_mass": 20},
                        {"fine_cell": "f1", "coarse_cell": "c0", "pos_mass": 18, "tot_mass": 20},
                    ],
                    "require_all_threshold_invariance": False,
                }
            )

        # Homogeneous merged cells (equal ratio 3/5 = 6/10) preserve option value across all thresholds
        hom = check_handoff_option_slack(
            {
                "option_value_cells": [
                    {"fine_cell": "f0", "coarse_cell": "c0", "pos_mass": 3, "tot_mass": 5},
                    {"fine_cell": "f1", "coarse_cell": "c0", "pos_mass": 6, "tot_mass": 10},
                ],
                "threshold_k": 3,
                "threshold_d": 4,
            }
        )
        self.assertEqual(hom.verdict, Verdict.GUARDED)
        self.assertTrue(hom.witness["option_value"]["all_threshold_invariant"])
        self.assertEqual(hom.witness["option_value"]["fixed_threshold"]["coarsening_gap"], 0)

        # Large-B O(1) closed form matches exhaustive summation exactly
        large_b, large_m, large_s = 1205, 16, 10
        large_chk = check_handoff_option_slack(
            {"reserve_bound": large_b, "n_messages": large_m, "slack_sigma": large_s, "max_acceptable_loss": 100}
        )
        self.assertEqual(large_chk.verdict, Verdict.GUARDED)
        width_l = large_b // large_m + 1
        exp_lost = sum(max(0, (r % width_l) - large_s) for r in range(large_b + 1))
        exp_total = sum(r + 1 for r in range(large_b + 1))
        self.assertEqual(
            large_chk.witness["capacity_slack"]["aggregate_loss_fraction"],
            Fraction(exp_lost, exp_total),
        )
        self.assertEqual(
            large_chk.witness["capacity_slack"]["attained_max_loss"],
            (large_b // large_m) - large_s,
        )

        # Negative controls: reject bools, invalid bounds, empty spec
        with self.assertRaises(FidelityError):
            check_handoff_option_slack({})
        with self.assertRaises(FidelityError):
            check_handoff_option_slack({"reserve_bound": True, "n_messages": 4})
        with self.assertRaises(FidelityError):
            check_handoff_option_slack({"reserve_bound": 10, "n_messages": 0})
        with self.assertRaises(FidelityError):
            check_handoff_option_slack(
                {
                    "option_value_cells": [
                        {"fine_cell": "a", "coarse_cell": "c", "pos_mass": 5, "tot_mass": 4}
                    ]
                }
            )

    def test_performative_anti_gaming_threshold_schedule_and_split_evidence(self) -> None:
        # Effort threshold witness (10, 2, 3): m* = 3; m=2 obstructed (8 <= 10), m=3 guarded (11 > 10)
        under_ported = check_performative_anti_gaming(
            {
                "effort_keep": 10,
                "effort_base": 2,
                "effort_fake": 3,
                "independent_ports": 2,
                "private_challenge_active": True,
                "joint_cross_channel_check": True,
            }
        )
        self.assertEqual(under_ported.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(
            under_ported.missing_guard, "raise_independent_ports_above_anti_gaming_threshold"
        )
        self.assertEqual(under_ported.witness["m_star"], 3)
        self.assertEqual(under_ported.witness["facade_effort"], 8)
        self.assertEqual(under_ported.witness["exact_fractional_cutoff"], Fraction(8, 3))
        self.assertFalse(under_ported.witness["effort_threshold_met"])

        # Static predictable schedule without private challenge obstructed even when m >= m*
        static_sched = check_performative_anti_gaming(
            {
                "effort_keep": 10,
                "effort_base": 2,
                "effort_fake": 3,
                "independent_ports": 3,
                "static_probe_schedule": True,
                "private_challenge_active": False,
                "probe_schedule_bits": [True, False, True, False],
                "initial_reserve": 2,
                "joint_cross_channel_check": True,
            }
        )
        self.assertEqual(static_sched.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(
            static_sched.missing_guard, "enable_unannounced_private_challenge_probes"
        )
        self.assertTrue(static_sched.witness["schedule_analysis"]["static_schedule_gamed"])

        # Non-static schedule with private_challenge_active=False must NOT falsely claim static schedule
        non_static_no_priv = check_performative_anti_gaming(
            {
                "effort_keep": 10,
                "effort_base": 2,
                "effort_fake": 3,
                "independent_ports": 3,
                "static_probe_schedule": False,
                "private_challenge_active": False,
                "joint_cross_channel_check": True,
            }
        )
        self.assertEqual(non_static_no_priv.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(
            non_static_no_priv.missing_guard, "enable_unannounced_private_challenge_probes"
        )
        self.assertIn("private_challenge_active=False", non_static_no_priv.detail)
        self.assertNotIn("Predictable/static probe schedule", non_static_no_priv.detail)

        # Redundant or single-channel split-evidence blind spot obstructed even with private challenge
        redundant = check_performative_anti_gaming(
            {
                "effort_keep": 10,
                "effort_base": 2,
                "effort_fake": 3,
                "independent_ports": 3,
                "private_challenge_active": True,
                "joint_cross_channel_check": True,
                "channels_independent": False,
            }
        )
        self.assertEqual(redundant.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(redundant.missing_guard, "install_joint_cross_channel_witness_check")
        self.assertEqual(
            redundant.witness["split_evidence_xor_witness"]["single_and_redundant_separation"],
            Fraction(0),
        )
        self.assertEqual(
            redundant.witness["split_evidence_xor_witness"]["joint_cross_channel_separation"],
            Fraction(1),
        )

        # Fully guarded anti-gaming configuration
        guarded = check_performative_anti_gaming(
            {
                "effort_keep": 10,
                "effort_base": 2,
                "effort_fake": 3,
                "independent_ports": 3,
                "static_probe_schedule": False,
                "private_challenge_active": True,
                "joint_cross_channel_check": True,
                "channels_independent": True,
            }
        )
        self.assertEqual(guarded.verdict, Verdict.GUARDED)
        self.assertIsNone(guarded.missing_guard)
        self.assertEqual(guarded.witness["facade_effort"], 11)
        self.assertEqual(guarded.witness["effort_ratio"], Fraction(11, 10))
        self.assertIn("not_entails", guarded.witness["metaethical_firewall"])

        # Negative controls: reject stringy bools, bool ints, effort_base > effort_keep, effort_fake <= 0
        with self.assertRaises(FidelityError):
            check_performative_anti_gaming(
                {
                    "effort_keep": 10,
                    "effort_base": 12,
                    "effort_fake": 3,
                    "independent_ports": 3,
                    "private_challenge_active": True,
                    "joint_cross_channel_check": True,
                }
            )
        with self.assertRaises(FidelityError):
            check_performative_anti_gaming(
                {
                    "effort_keep": 10,
                    "effort_base": 2,
                    "effort_fake": 3,
                    "independent_ports": 3,
                    "private_challenge_active": "true",
                    "joint_cross_channel_check": True,
                }
            )
        with self.assertRaises(FidelityError):
            check_performative_anti_gaming(
                {
                    "effort_keep": True,
                    "effort_base": 2,
                    "effort_fake": 3,
                    "independent_ports": 3,
                    "private_challenge_active": True,
                    "joint_cross_channel_check": True,
                }
            )

    def test_partial_proposal_surfaces_incomplete_and_exits_nonzero_on_check(self) -> None:
        from guarded_alignment import builtin_example_specs
        from guarded_alignment.proposal_audit import REQUIRED_PROPOSAL_SECTIONS

        partial_spec = {
            "name": "partial_single_section_check",
            "kind": "alignment_proposal",
            "self_refit_lock": {
                "self_refit": False,
                "external_reset_active": True,
                "external_reset_channels": ["audit"],
            },
        }
        rep = evaluate_alignment_proposal(partial_spec)
        self.assertEqual(rep.verdict, Verdict.GUARDED)
        self.assertEqual(rep.completeness, "INCOMPLETE")
        expected_unchecked = tuple(s for s in REQUIRED_PROPOSAL_SECTIONS if s != "self_refit_lock")
        self.assertEqual(rep.unchecked_sections, expected_unchecked)
        rep_dict = rep.to_dict()
        self.assertEqual(rep_dict["completeness"], "INCOMPLETE")
        self.assertEqual(rep_dict["unchecked_sections"], list(expected_unchecked))
        rep_text = rep.format_text()
        self.assertIn("Completeness: INCOMPLETE", rep_text)
        self.assertIn("Unchecked sections:", rep_text)
        self.assertIn("performative_anti_gaming", rep_text)

        full_rep = run_builtin_example("proposal_guarded_open_alignment")
        self.assertEqual(full_rep.completeness, "COMPLETE")
        self.assertEqual(full_rep.unchecked_sections, ())
        self.assertEqual(full_rep.to_dict()["completeness"], "COMPLETE")
        self.assertEqual(full_rep.to_dict()["unchecked_sections"], [])

        with tempfile.TemporaryDirectory() as td:
            p_partial = Path(td) / "partial_proposal.json"
            p_partial.write_text(json.dumps(partial_spec), encoding="utf-8")

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(["check", str(p_partial), "--json"])
            self.assertEqual(rc, 4)
            out = json.loads(buf.getvalue())
            self.assertEqual(out["verdict"], "GUARDED")
            self.assertEqual(out["completeness"], "INCOMPLETE")
            self.assertEqual(out["unchecked_sections"], list(expected_unchecked))

            repo_root = Path(__file__).resolve().parents[3]
            import subprocess
            import sys

            proc = subprocess.run(
                [sys.executable, "-B", str(repo_root / "tools" / "daoli.py"), "check", str(p_partial), "--json"],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            self.assertEqual(proc.returncode, 4, proc.stderr + proc.stdout)
            cli_out = json.loads(proc.stdout)
            self.assertEqual(cli_out["completeness"], "INCOMPLETE")
            self.assertEqual(cli_out["unchecked_sections"], list(expected_unchecked))

            # Partial obstructed proposal still returns exit 3 while flagging INCOMPLETE.
            p_obs = Path(td) / "partial_obstructed.json"
            p_obs.write_text(json.dumps(builtin_example_specs()["proposal_rlhf_one_pass"]), encoding="utf-8")
            buf_obs = io.StringIO()
            with contextlib.redirect_stdout(buf_obs):
                rc_obs = cli_main(["check", str(p_obs), "--json"])
            self.assertEqual(rc_obs, 3)
            obs_out = json.loads(buf_obs.getvalue())
            self.assertEqual(obs_out["completeness"], "INCOMPLETE")
            self.assertEqual(
                obs_out["unchecked_sections"],
                ["survival_distinguishability", "handoff_option_slack", "performative_anti_gaming"],
            )


if __name__ == "__main__":
    unittest.main()
