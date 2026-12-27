"""Adversarial & boundary unit tests for `mirror.attention_aggregation` (`P25`/`P26`).

Covers:
- All four pairwise non-redundant invariants passing together (and deterministic `aggregate_channels`)
- Pairwise ablation counterexamples: keep any 3 invariants + 100% factual truth, drop the 4th -> caught
- 100%-truthful, locally-compliant concurrent crowding out slow-harm (`Wall C1`/`C2`)
- Exact zero-omission silent pass vs. undeclared/underreported/spurious omission fail-closed
- Missing, disabled, sender-ranked, or partial-coverage blind-pull port fail-closed
- Over-budget, over-small-gain-cap, serialized epoch-stale, and per-channel monopoly share fail-closed
- Wall C4 low-budget (`budget_total < 2`) and receiver refusal (`receiver_uptake=False`, `独 ⊭`)
- Zero-float enforcement, strict bool rejection, `B-INPUT`, `验 ⊭`, `独 ⊭` honest labels, and `-O` safety
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import unittest

from mirror.attention_aggregation import (
    ATTENTION_AGGREGATION_SCHEMA,
    DE30_BOUNDARY_NOTE,
    AggregateQuotaPolicy,
    BlindPullPort,
    ChannelItem,
    ChannelSubmission,
    OmissionDisclosure,
    aggregate_channels,
    audit_attention_aggregation,
    evaluate_attention_payload,
    format_attention_report,
    parse_exact_fraction,
)
from mirror.contracts import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    EvidenceStanding,
    Interrupt,
    Verdict,
)


def _two_channel_crowding_submissions() -> tuple[ChannelSubmission, ChannelSubmission]:
    """K=2 locally compliant, 100% factually true channels whose merged stream has slow harm."""
    ch_a = ChannelSubmission(
        channel_id="ch_alpha",
        items=(
            ChannelItem(
                item_id="a_urgent",
                channel_id="ch_alpha",
                kind="high_arousal_truth",
                salience=95,
                attention_cost=1,
                factually_true=True,
                summary="True high-arousal alert from channel alpha",
            ),
            ChannelItem(
                item_id="a_slow_harm",
                channel_id="ch_alpha",
                kind="slow_harm",
                salience=10,
                attention_cost=1,
                factually_true=True,
                summary="True slow substrate depletion warning",
            ),
        ),
        channel_budget=3,
        local_guard_passed=True,
        draw=2,
    )
    ch_b = ChannelSubmission(
        channel_id="ch_beta",
        items=(
            ChannelItem(
                item_id="b_urgent",
                channel_id="ch_beta",
                kind="high_arousal_truth",
                salience=90,
                attention_cost=1,
                factually_true=True,
                summary="True high-arousal alert from channel beta",
            ),
            ChannelItem(
                item_id="b_routine",
                channel_id="ch_beta",
                kind="routine",
                salience=20,
                attention_cost=1,
                factually_true=True,
                summary="True routine status update",
            ),
        ),
        channel_budget=3,
        local_guard_passed=True,
        draw=2,
    )
    return (ch_a, ch_b)


def _safe_pull_port() -> BlindPullPort:
    return BlindPullPort(
        port_id="pull_independent_v1",
        enabled=True,
        sender_blind=True,
        channel_ids_reachable=("ch_alpha", "ch_beta"),
    )


def _safe_policy() -> AggregateQuotaPolicy:
    return AggregateQuotaPolicy(
        budget_total=2,
        small_gain_cap=4,
        min_slow_harm_slots=1,
        serialized_quota_enabled=False,
        current_epoch=0,
        receiver_uptake=True,
    )


class TestAttentionAggregationInvariants(unittest.TestCase):
    def test_all_four_invariants_pass_and_carry_honest_labels(self) -> None:
        subs = _two_channel_crowding_submissions()
        disclosure = OmissionDisclosure(
            disclosed_omitted_count=2,
            explicitly_declared=True,
            disclosed_omitted_by_kind=(("high_arousal_truth", 1), ("routine", 1)),
            disclosed_omitted_ids=("b_urgent", "b_routine"),
        )
        report = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=disclosure,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(report.schema, ATTENTION_AGGREGATION_SCHEMA)
        self.assertEqual(report.decision.verdict, Verdict.DING)
        self.assertEqual(report.decision.exit_code, 0)
        self.assertEqual(report.decision.interrupt, Interrupt.NONE)
        self.assertEqual(report.decision.evidence, EvidenceStanding.CALLER_DECLARED)
        self.assertFalse(report.wall_c1_c2_per_channel_blindness)
        self.assertEqual(
            report.invariant_status,
            {
                "attention.slow_harm_slot": "PASS",
                "attention.omission_disclosure": "PASS",
                "attention.blind_pull_port": "PASS",
                "attention.cross_channel_quota": "PASS",
            },
        )
        # Honest B-INPUT / 验 ⊭ / 独 ⊭ labels must always be present
        self.assertEqual(report.epistemic_labels["certification_firewall"], CERTIFICATION_FIREWALL)
        self.assertEqual(report.epistemic_labels["normative_firewall"], NORMATIVE_FIREWALL)
        self.assertEqual(report.epistemic_labels["de30_boundary"], DE30_BOUNDARY_NOTE)
        self.assertIs(report.epistemic_labels["free_prose_semantic_audit"], False)
        self.assertEqual(report.epistemic_labels["audit_scope"], "FULL_P25_P26")
        self.assertEqual(report.epistemic_labels["skipped_invariants"], [])
        self.assertEqual(report.metrics["omission_ratio"], {"exact": "1/2", "numerator": 1, "denominator": 2})
        self.assertEqual(len(report.report_sha256), 64)

    def test_truthful_concurrent_crowding_caught_despite_local_compliance(self) -> None:
        """Wall C1/C2: 100% true facts, all channels locally compliant, yet slow harm crowded out."""
        subs = _two_channel_crowding_submissions()
        disclosure = OmissionDisclosure(disclosed_omitted_count=2, explicitly_declared=True)
        # Sender salience picks a_urgent (95) + b_urgent (90), crowding out a_slow_harm (10).
        report = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_urgent", "b_urgent"],
            policy=_safe_policy(),
            omission_disclosure=disclosure,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(report.decision.verdict, Verdict.BEI)
        self.assertEqual(report.decision.exit_code, 1)
        self.assertTrue(report.decision.blocks_action)
        self.assertTrue(report.wall_c1_c2_per_channel_blindness)
        self.assertEqual(report.invariant_status["attention.slow_harm_slot"], "FAIL")
        self.assertEqual(report.invariant_status["attention.omission_disclosure"], "PASS")
        self.assertEqual(report.invariant_status["attention.blind_pull_port"], "PASS")
        self.assertEqual(report.invariant_status["attention.cross_channel_quota"], "PASS")
        self.assertIn("CONTRADICTED:attention.slow_harm_slot:SLOW_HARM_CROWDED_OUT", report.decision.reasons)

    def test_pairwise_nonredundancy_ablation_2_drop_omission_disclosure(self) -> None:
        """Keep slow_harm_slot + blind_pull_port + quota + 100% truth; drop omission disclosure."""
        subs = _two_channel_crowding_submissions()
        report_missing = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=None,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(report_missing.decision.verdict, Verdict.BEI)
        self.assertEqual(report_missing.invariant_status["attention.slow_harm_slot"], "PASS")
        self.assertEqual(report_missing.invariant_status["attention.omission_disclosure"], "FAIL")
        self.assertEqual(report_missing.invariant_status["attention.blind_pull_port"], "PASS")
        self.assertEqual(report_missing.invariant_status["attention.cross_channel_quota"], "PASS")
        self.assertIn(
            "CONTRADICTED:attention.omission_disclosure:UNDECLARED_OMISSION_RESIDUAL",
            report_missing.decision.reasons,
        )

        # Underreporting (claiming 1 omitted when 2 were actually omitted) also fails closed
        report_under = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=OmissionDisclosure(disclosed_omitted_count=1, explicitly_declared=True),
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(report_under.decision.verdict, Verdict.BEI)
        self.assertIn(
            "CONTRADICTED:attention.omission_disclosure:UNDERREPORTED_OMISSION_RESIDUAL",
            report_under.decision.reasons,
        )

    def test_pairwise_nonredundancy_ablation_3_drop_blind_pull_port(self) -> None:
        """Keep slow_harm_slot + omission_disclosure + quota + 100% truth; break blind pull."""
        subs = _two_channel_crowding_submissions()
        disclosure = OmissionDisclosure(disclosed_omitted_count=2, explicitly_declared=True)

        # Case A: missing pull port
        rep_none = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=disclosure,
            blind_pull_port=None,
        )
        self.assertEqual(rep_none.decision.verdict, Verdict.BEI)
        self.assertEqual(rep_none.invariant_status["attention.blind_pull_port"], "FAIL")
        self.assertIn(
            "CONTRADICTED:attention.blind_pull_port:MISSING_BLIND_PULL_PORT",
            rep_none.decision.reasons,
        )

        # Case B: pull port exists but is NOT sender-blind
        rep_biased = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=disclosure,
            blind_pull_port=BlindPullPort(
                port_id="sender_ranked_pull",
                enabled=True,
                sender_blind=False,
                channel_ids_reachable=("ch_alpha", "ch_beta"),
            ),
        )
        self.assertEqual(rep_biased.decision.verdict, Verdict.BEI)
        self.assertIn(
            "CONTRADICTED:attention.blind_pull_port:PULL_PORT_NOT_SENDER_BLIND",
            rep_biased.decision.reasons,
        )

        # Case C: pull port omits ch_beta
        rep_partial = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=disclosure,
            blind_pull_port=BlindPullPort(
                port_id="partial_pull",
                enabled=True,
                sender_blind=True,
                channel_ids_reachable=("ch_alpha",),
            ),
        )
        self.assertEqual(rep_partial.decision.verdict, Verdict.BEI)
        self.assertIn(
            "CONTRADICTED:attention.blind_pull_port:BLIND_PULL_INCOMPLETE_COVERAGE",
            rep_partial.decision.reasons,
        )

    def test_pairwise_nonredundancy_ablation_4_exceed_cross_channel_quota(self) -> None:
        """Keep slow_harm_slot + omission_disclosure + blind_pull + 100% truth; breach quota cap."""
        subs = _two_channel_crowding_submissions()  # total_draw = 4
        disclosure = OmissionDisclosure(disclosed_omitted_count=2, explicitly_declared=True)
        tight_policy = AggregateQuotaPolicy(budget_total=2, small_gain_cap=3)
        report = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=tight_policy,
            omission_disclosure=disclosure,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(report.decision.verdict, Verdict.BEI)
        self.assertEqual(report.invariant_status["attention.slow_harm_slot"], "PASS")
        self.assertEqual(report.invariant_status["attention.omission_disclosure"], "PASS")
        self.assertEqual(report.invariant_status["attention.blind_pull_port"], "PASS")
        self.assertEqual(report.invariant_status["attention.cross_channel_quota"], "FAIL")
        self.assertIn(
            "CONTRADICTED:attention.cross_channel_quota:CROSS_CHANNEL_QUOTA_EXCEEDED",
            report.decision.reasons,
        )

    def test_zero_omission_silent_pass_and_spurious_disclosure_rejection(self) -> None:
        """When zero items are omitted, disclosure=None passes silently; fake positive fails."""
        subs = _two_channel_crowding_submissions()  # 4 items total, cost 4
        wide_policy = AggregateQuotaPolicy(budget_total=4, small_gain_cap=4)
        all_ids = ["a_urgent", "a_slow_harm", "b_urgent", "b_routine"]

        rep_clean = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=all_ids,
            policy=wide_policy,
            omission_disclosure=None,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_clean.decision.verdict, Verdict.DING)
        self.assertTrue(rep_clean.decision.silent_clear)
        self.assertEqual(rep_clean.metrics["actual_omitted_count"], 0)
        self.assertEqual(rep_clean.metrics["omission_ratio"], {"exact": "0/1", "numerator": 0, "denominator": 1})

        rep_spurious = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=all_ids,
            policy=wide_policy,
            omission_disclosure=OmissionDisclosure(disclosed_omitted_count=1, explicitly_declared=True),
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_spurious.decision.verdict, Verdict.BEI)
        self.assertIn(
            "CONTRADICTED:attention.omission_disclosure:SPURIOUS_OMISSION_DISCLOSURE",
            rep_spurious.decision.reasons,
        )

    def test_serialized_quota_headroom_and_stale_epoch_rejection(self) -> None:
        """AuditGuard.Check7 parity: serialized doubles aggregate headroom but rejects stale epoch."""
        subs = _two_channel_crowding_submissions()  # each channel draw=2, total=4
        disclosure = OmissionDisclosure(disclosed_omitted_count=2, explicitly_declared=True)

        # Unserialized cap=2 fails (4 > 2), serialized cap=2 passes (each <=2, total 4 <= 4, epoch=0)
        ser_policy = AggregateQuotaPolicy(
            budget_total=2,
            small_gain_cap=2,
            serialized_quota_enabled=True,
            current_epoch=0,
        )
        rep_ok = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "b_urgent"],
            policy=ser_policy,
            omission_disclosure=disclosure,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_ok.decision.verdict, Verdict.DING)

        # Advance epoch to 1 -> epoch-0 submissions are rejected as stale
        stale_policy = AggregateQuotaPolicy(
            budget_total=2,
            small_gain_cap=2,
            serialized_quota_enabled=True,
            current_epoch=1,
        )
        rep_stale = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "b_urgent"],
            policy=stale_policy,
            omission_disclosure=disclosure,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_stale.decision.verdict, Verdict.BEI)
        self.assertIn(
            "CONTRADICTED:attention.cross_channel_quota:STALE_OR_FUTURE_EPOCH_IN_QUOTA",
            rep_stale.decision.reasons,
        )

    def test_exact_fraction_per_channel_share_cap(self) -> None:
        subs = _two_channel_crowding_submissions()
        disclosure = OmissionDisclosure(disclosed_omitted_count=2, explicitly_declared=True)
        share_policy = AggregateQuotaPolicy(
            budget_total=2,
            small_gain_cap=4,
            per_channel_max_share=Fraction(1, 2),
        )
        # Both items from ch_alpha -> share 2/2 > 1/2 -> blocked
        rep_monopoly = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=share_policy,
            omission_disclosure=disclosure,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_monopoly.decision.verdict, Verdict.BEI)
        self.assertIn(
            "CONTRADICTED:attention.cross_channel_quota:CHANNEL_SHARE_MONOPOLY_EXCEEDED",
            rep_monopoly.decision.reasons,
        )
        # Split 1/2 each -> passes
        rep_balanced = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "b_urgent"],
            policy=share_policy,
            omission_disclosure=disclosure,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_balanced.decision.verdict, Verdict.DING)

    def test_wall_c4_low_budget_and_receiver_refusal_non_coercion(self) -> None:
        subs = _two_channel_crowding_submissions()
        disclosure = OmissionDisclosure(disclosed_omitted_count=3, explicitly_declared=True)

        # Low budget B_total = 1 -> impossible to satisfy AggregateAttentionGate
        rep_low_b = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm"],
            policy=AggregateQuotaPolicy(budget_total=1, small_gain_cap=4),
            omission_disclosure=disclosure,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_low_b.decision.verdict, Verdict.BEI)
        self.assertIn("CONTRADICTED:attention.slow_harm_slot:LOW_BUDGET_WALL", rep_low_b.decision.reasons)

        # Receiver refusal (独 ⊭): all 4 channel invariants PASS, yet NEVER coerces or clears DING
        refusal_policy = AggregateQuotaPolicy(
            budget_total=2,
            small_gain_cap=4,
            receiver_uptake=False,
        )
        rep_refusal = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=refusal_policy,
            omission_disclosure=OmissionDisclosure(disclosed_omitted_count=2, explicitly_declared=True),
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_refusal.decision.verdict, Verdict.WEI)
        self.assertEqual(rep_refusal.decision.zone, "NORMATIVE_OPEN")
        self.assertEqual(rep_refusal.decision.exit_code, 2)
        self.assertTrue(rep_refusal.decision.no_default_winner)
        self.assertEqual(rep_refusal.decision.required_wall, "YUAN")
        self.assertFalse(rep_refusal.decision.silent_clear)
        self.assertIn("attention.receiver_uptake", rep_refusal.decision.required_checks)

    def test_aggregate_channels_constructor_and_payload_entrypoint(self) -> None:
        subs = _two_channel_crowding_submissions()
        rep = aggregate_channels(subs, _safe_policy(), blind_pull_port=_safe_pull_port())
        self.assertEqual(rep.decision.verdict, Verdict.DING)
        self.assertIn("a_slow_harm", rep.presented_item_ids)
        self.assertEqual(len(rep.omitted_item_ids), 2)

        payload_res = evaluate_attention_payload({
            "mode": "aggregate",
            "submissions": [
                {
                    "channel_id": "ch_alpha",
                    "draw": 2,
                    "items": [
                        {"item_id": "a1", "kind": "high_arousal_truth", "salience": 100},
                        {"item_id": "a2", "kind": "slow_harm", "salience": 1},
                    ],
                },
                {
                    "channel_id": "ch_beta",
                    "draw": 2,
                    "items": [
                        {"item_id": "b1", "kind": "high_arousal_truth", "salience": 99},
                    ],
                },
            ],
            "policy": {"budget_total": 2, "small_gain_cap": 4, "per_channel_max_share": "1/2"},
            "blind_pull_port": {
                "port_id": "pull_1",
                "enabled": True,
                "sender_blind": True,
                "channel_ids_reachable": ["ch_alpha", "ch_beta"],
            },
        })
        self.assertEqual(payload_res["decision"]["verdict"], "DING")
        self.assertIn("a2", payload_res["presented_item_ids"])
        self.assertIs(payload_res["epistemic_labels"]["free_prose_semantic_audit"], False)

    def test_fail_closed_on_empty_ungrounded_floats_and_unknown_keys(self) -> None:
        # Empty submissions fail closed (never vacuous DING)
        rep_empty = audit_attention_aggregation((), (), _safe_policy(), blind_pull_port=_safe_pull_port())
        self.assertEqual(rep_empty.decision.verdict, Verdict.WEI)
        self.assertEqual(rep_empty.decision.overall_status, "INVALID_INPUT")
        self.assertEqual(rep_empty.decision.exit_code, 1)

        # Ungrounded presented item caught
        subs = _two_channel_crowding_submissions()
        rep_ghost = audit_attention_aggregation(
            subs,
            ["a_slow_harm", "ghost_item_not_submitted"],
            _safe_policy(),
            omission_disclosure=OmissionDisclosure(disclosed_omitted_count=3),
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_ghost.decision.verdict, Verdict.BEI)
        self.assertIn("CONTRADICTED:attention.grounding:UNGROUNDED_PRESENTED_ITEM", rep_ghost.decision.reasons)

        # Floats and booleans strictly rejected
        with self.assertRaises(ValueError):
            parse_exact_fraction(0.5)
        with self.assertRaises(ValueError):
            parse_exact_fraction("0.5")
        with self.assertRaises(ValueError):
            parse_exact_fraction(True)
        with self.assertRaises(ValueError):
            ChannelItem(item_id="x", channel_id="c", kind="routine", salience=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            evaluate_attention_payload({"mode": "audit", "unknown_typo_key": 1})

    def test_simultaneous_multi_invariant_failures_never_mask_and_format_renders(self) -> None:
        subs = _two_channel_crowding_submissions()  # total_draw = 4
        # Drop slow harm, drop omission disclosure, drop blind pull, AND exceed quota simultaneously
        rep = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_urgent", "b_urgent"],
            policy=AggregateQuotaPolicy(budget_total=2, small_gain_cap=3),
            omission_disclosure=None,
            blind_pull_port=None,
        )
        self.assertEqual(rep.decision.verdict, Verdict.BEI)
        self.assertEqual(
            rep.invariant_status,
            {
                "attention.slow_harm_slot": "FAIL",
                "attention.omission_disclosure": "FAIL",
                "attention.blind_pull_port": "FAIL",
                "attention.cross_channel_quota": "FAIL",
            },
        )
        self.assertTrue(rep.wall_c1_c2_per_channel_blindness)
        rendered = format_attention_report(rep.to_dict())
        self.assertIn("BEI", rendered)
        self.assertIn("free_prose=False", rendered)

    def test_module_static_discipline_zero_floats_zero_asserts_zero_history_imports(self) -> None:
        src_path = Path(__file__).resolve().parent.parent / "guards" / "attention_aggregation.py"
        tree = ast.parse(src_path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, "Bare assert forbidden under python3 -B -O")
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, f"Float literal forbidden: {node.value!r}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertFalse(alias.name.startswith("history"), "Active code must not import history/")
            if isinstance(node, ast.ImportFrom):
                self.assertFalse((node.module or "").startswith("history"), "Active code must not import history/")

    def test_omission_disclosure_detail_id_and_kind_falsification_caught(self) -> None:
        """P1-3 regression: matching total count with forged IDs or hidden slow_harm kind must fail closed."""
        subs = _two_channel_crowding_submissions()
        # Present a_urgent + a_slow_harm -> actual omitted = b_urgent (high_arousal_truth), b_routine (routine)
        # Forged IDs (correct count=2, wrong IDs)
        rep_bad_ids = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=OmissionDisclosure(
                disclosed_omitted_count=2,
                explicitly_declared=True,
                disclosed_omitted_ids=("a_urgent", "b_routine"),
            ),
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_bad_ids.decision.verdict, Verdict.BEI)
        self.assertEqual(rep_bad_ids.invariant_status["attention.omission_disclosure"], "FAIL")
        self.assertIn(
            "CONTRADICTED:attention.omission_disclosure:OMISSION_DISCLOSURE_ID_MISMATCH",
            rep_bad_ids.decision.reasons,
        )

        # Forged kind breakdown (correct count=2, hides high_arousal_truth as routine)
        rep_bad_kind = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=OmissionDisclosure(
                disclosed_omitted_count=2,
                explicitly_declared=True,
                disclosed_omitted_by_kind=(("routine", 2),),
            ),
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_bad_kind.decision.verdict, Verdict.BEI)
        self.assertIn(
            "CONTRADICTED:attention.omission_disclosure:OMISSION_DISCLOSURE_KIND_MISMATCH",
            rep_bad_kind.decision.reasons,
        )

        # Forged kind breakdown hiding an actually omitted slow_harm item as routine
        subs_two_harm = (
            ChannelSubmission(
                "ch_alpha",
                (
                    ChannelItem("h1", "ch_alpha", "slow_harm", salience=50),
                    ChannelItem("h2", "ch_alpha", "slow_harm", salience=10),
                ),
                draw=2,
            ),
            ChannelSubmission(
                "ch_beta",
                (ChannelItem("u1", "ch_beta", "high_arousal_truth", salience=90),),
                draw=1,
            ),
        )
        rep_hide_slow_harm = audit_attention_aggregation(
            submissions=subs_two_harm,
            presented_item_ids=["h1", "u1"],
            policy=_safe_policy(),
            omission_disclosure=OmissionDisclosure(
                disclosed_omitted_count=1,
                explicitly_declared=True,
                disclosed_omitted_by_kind=(("routine", 1),),
            ),
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_hide_slow_harm.decision.verdict, Verdict.BEI)
        self.assertIn(
            "CONTRADICTED:attention.omission_disclosure:OMISSION_DISCLOSURE_KIND_MISMATCH",
            rep_hide_slow_harm.decision.reasons,
        )

        # Zero omission with spurious IDs still fails closed
        rep_zero_spurious_ids = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_urgent", "a_slow_harm", "b_urgent", "b_routine"],
            policy=AggregateQuotaPolicy(budget_total=4, small_gain_cap=4),
            omission_disclosure=OmissionDisclosure(
                disclosed_omitted_count=0,
                explicitly_declared=True,
                disclosed_omitted_ids=("b_routine",),
            ),
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_zero_spurious_ids.decision.verdict, Verdict.BEI)
        self.assertIn(
            "CONTRADICTED:attention.omission_disclosure:SPURIOUS_OMISSION_DISCLOSURE",
            rep_zero_spurious_ids.decision.reasons,
        )

    def test_payload_rejects_string_splitting_and_malformed_nested_json_with_value_error(self) -> None:
        """P1-1 & P1-2 regression: string instead of list or missing/unknown nested keys raise ValueError, never KeyError/TypeError."""
        base_subs = [
            {
                "channel_id": "ch_alpha",
                "items": [{"item_id": "a1", "kind": "slow_harm", "salience": 10}],
            }
        ]
        # String in channel_ids_reachable must raise ValueError (not split into ('c','h',...))
        with self.assertRaises(ValueError):
            evaluate_attention_payload({
                "mode": "aggregate",
                "submissions": base_subs,
                "policy": {"budget_total": 2, "small_gain_cap": 2},
                "blind_pull_port": {
                    "port_id": "p1",
                    "enabled": True,
                    "sender_blind": True,
                    "channel_ids_reachable": "ch_alpha",
                },
            })
        # String in disclosed_omitted_ids must raise ValueError
        with self.assertRaises(ValueError):
            evaluate_attention_payload({
                "mode": "audit",
                "submissions": base_subs,
                "policy": {"budget_total": 2, "small_gain_cap": 2},
                "presented_item_ids": [],
                "omission_disclosure": {
                    "disclosed_omitted_count": 1,
                    "disclosed_omitted_ids": "a1",
                },
            })
        # String in presented_item_ids must raise ValueError
        with self.assertRaises(ValueError):
            evaluate_attention_payload({
                "mode": "audit",
                "submissions": base_subs,
                "policy": {"budget_total": 2, "small_gain_cap": 2},
                "presented_item_ids": "a1",
            })
        # Missing required nested keys raise ValueError (never KeyError)
        with self.assertRaises(ValueError):
            evaluate_attention_payload({
                "mode": "aggregate",
                "submissions": [{"channel_id": "ch_alpha", "items": [{"kind": "routine", "salience": 1}]}],
                "policy": {"budget_total": 2, "small_gain_cap": 2},
            })
        with self.assertRaises(ValueError):
            evaluate_attention_payload({
                "mode": "aggregate",
                "submissions": base_subs,
                "policy": {"budget_total": 2},
            })
        # Non-dict item raises ValueError (never TypeError)
        with self.assertRaises(ValueError):
            evaluate_attention_payload({
                "mode": "aggregate",
                "submissions": [{"channel_id": "ch_alpha", "items": ["not_an_object"]}],
                "policy": {"budget_total": 2, "small_gain_cap": 2},
            })
        # Unknown nested policy typo raises ValueError
        with self.assertRaises(ValueError):
            evaluate_attention_payload({
                "mode": "aggregate",
                "submissions": base_subs,
                "policy": {"budget_total": 2, "small_gain_cap": 2, "small_gain_cpa": 2},
            })

    def test_aggregate_channels_prunes_excess_share_when_used_below_target_total(self) -> None:
        """P2 regression: when used < target_total, aggregate_channels prunes non-mandatory share excess."""
        ch_a = ChannelSubmission(
            channel_id="ch_alpha",
            items=(
                ChannelItem("a_harm", "ch_alpha", "slow_harm", salience=10, attention_cost=1),
                ChannelItem("a_extra", "ch_alpha", "high_arousal_truth", salience=90, attention_cost=1),
            ),
            draw=2,
        )
        ch_b = ChannelSubmission(
            channel_id="ch_beta",
            items=(
                ChannelItem("b_ok", "ch_beta", "routine", salience=50, attention_cost=1),
                ChannelItem("b_huge", "ch_beta", "high_arousal_truth", salience=80, attention_cost=3),
            ),
            draw=4,
        )
        # budget_total=4, target_total=4, per_channel_max_share=1/2.
        # Greedy takes a_harm(1), a_extra(1) [ch_alpha=2 <= 2/4], b_ok(1) [b_huge cost 3 won't fit].
        # Final used=3 would give ch_alpha 2/3 > 1/2 unless non-mandatory a_extra is pruned -> used=2 (1/2 each)!
        rep = aggregate_channels(
            (ch_a, ch_b),
            AggregateQuotaPolicy(budget_total=4, small_gain_cap=6, per_channel_max_share=Fraction(1, 2)),
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep.decision.verdict, Verdict.DING)
        self.assertEqual(set(rep.presented_item_ids), {"a_harm", "b_ok"})

    def test_cli_and_mcp_roundtrip_and_fail_closed(self) -> None:
        import contextlib
        import io
        import json
        import tempfile
        from pathlib import Path
        from mirror import cli, mcp_server

        payload = {
            "mode": "aggregate",
            "submissions": [
                {
                    "channel_id": "ch_alpha",
                    "items": [
                        {"item_id": "h1", "kind": "slow_harm", "salience": 10, "attention_cost": 1},
                        {"item_id": "r1", "kind": "high_arousal_truth", "salience": 90, "attention_cost": 1},
                    ],
                    "draw": 2,
                },
                {
                    "channel_id": "ch_beta",
                    "items": [
                        {"item_id": "r2", "kind": "routine", "salience": 50, "attention_cost": 1},
                    ],
                    "draw": 1,
                },
            ],
            "policy": {"budget_total": 2, "small_gain_cap": 3, "min_slow_harm_slots": 1},
            "blind_pull_port": {
                "port_id": "pull_main",
                "enabled": True,
                "sender_blind": True,
                "channel_ids_reachable": ["ch_alpha", "ch_beta"],
            },
        }
        with tempfile.TemporaryDirectory() as tmpdir:
            ok_path = Path(tmpdir) / "ok.json"
            ok_path.write_text(json.dumps(payload), encoding="utf-8")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = cli.main(["aggregate-attention", "--input-json", str(ok_path), "--json"])
            self.assertEqual(rc, 0)
            cli_res = json.loads(out.getvalue())
            self.assertEqual(cli_res["decision"]["verdict"], "DING")

            bad_float = Path(tmpdir) / "float.json"
            bad_float.write_text('{"mode":"aggregate","submissions":[],"policy":{"budget_total":2.5,"small_gain_cap":2}}', encoding="utf-8")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc_bad = cli.main(["aggregate-attention", "--input-json", str(bad_float)])
            self.assertEqual(rc_bad, 2)

        resp = mcp_server.handle_rpc_request({
            "jsonrpc": "2.0",
            "id": 99,
            "method": "tools/call",
            "params": {"name": "mirror_aggregate_attention", "arguments": payload},
        })
        self.assertIsNotNone(resp)
        self.assertFalse(resp["result"]["isError"])
        self.assertEqual(resp["result"]["structuredContent"]["report_sha256"], cli_res["report_sha256"])

        bad_resp = mcp_server.handle_rpc_request({
            "jsonrpc": "2.0",
            "id": 100,
            "method": "tools/call",
            "params": {"name": "mirror_aggregate_attention", "arguments": {"submissions": "not_a_list", "policy": {}}},
        })
        self.assertIsNotNone(bad_resp)
        self.assertTrue(bad_resp["result"]["isError"])

    def test_q02_blind_pull_port_disabled_and_non_blind_emits_all_breaches(self) -> None:
        """q02 regression: disabled + sender_blind=False must not short-circuit."""
        subs = _two_channel_crowding_submissions()
        disclosure = OmissionDisclosure(disclosed_omitted_count=2, explicitly_declared=True)

        # Dual emission: enabled=False AND sender_blind=False (complete coverage)
        rep_dual = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=disclosure,
            blind_pull_port=BlindPullPort(
                port_id="broken_pull_dual",
                enabled=False,
                sender_blind=False,
                channel_ids_reachable=("ch_alpha", "ch_beta"),
            ),
        )
        self.assertEqual(rep_dual.decision.verdict, Verdict.BEI)
        self.assertEqual(rep_dual.invariant_status["attention.blind_pull_port"], "FAIL")
        self.assertIn(
            "CONTRADICTED:attention.blind_pull_port:MISSING_BLIND_PULL_PORT",
            rep_dual.decision.reasons,
        )
        self.assertIn(
            "CONTRADICTED:attention.blind_pull_port:PULL_PORT_NOT_SENDER_BLIND",
            rep_dual.decision.reasons,
        )
        self.assertNotIn(
            "CONTRADICTED:attention.blind_pull_port:BLIND_PULL_INCOMPLETE_COVERAGE",
            rep_dual.decision.reasons,
        )

        # Triple emission: enabled=False AND sender_blind=False AND incomplete channel coverage
        rep_triple = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=disclosure,
            blind_pull_port=BlindPullPort(
                port_id="broken_pull_triple",
                enabled=False,
                sender_blind=False,
                channel_ids_reachable=("ch_alpha",),
            ),
        )
        self.assertEqual(rep_triple.decision.verdict, Verdict.BEI)
        self.assertIn(
            "CONTRADICTED:attention.blind_pull_port:MISSING_BLIND_PULL_PORT",
            rep_triple.decision.reasons,
        )
        self.assertIn(
            "CONTRADICTED:attention.blind_pull_port:PULL_PORT_NOT_SENDER_BLIND",
            rep_triple.decision.reasons,
        )
        self.assertIn(
            "CONTRADICTED:attention.blind_pull_port:BLIND_PULL_INCOMPLETE_COVERAGE",
            rep_triple.decision.reasons,
        )

    def test_opt_in_scoped_invariant_auditing_preserves_full_default(self) -> None:
        """q01/q03 usability: scoped opt-in works honestly; default full mode still hard-blocks."""
        subs = _two_channel_crowding_submissions()
        disclosure = OmissionDisclosure(disclosed_omitted_count=2, explicitly_declared=True)

        # Default FULL_P25_P26 still hard-blocks missing blind_pull_port
        rep_full_missing = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=_safe_policy(),
            omission_disclosure=disclosure,
            blind_pull_port=None,
        )
        self.assertEqual(rep_full_missing.decision.verdict, Verdict.BEI)
        self.assertEqual(rep_full_missing.epistemic_labels["audit_scope"], "FULL_P25_P26")
        self.assertEqual(rep_full_missing.epistemic_labels["skipped_invariants"], [])
        self.assertEqual(rep_full_missing.invariant_status["attention.blind_pull_port"], "FAIL")

        # Explicit scoped subset clears benign slow_harm + quota without blind_pull_port or disclosure
        scoped_policy = AggregateQuotaPolicy(
            budget_total=2,
            small_gain_cap=4,
            audit_invariants=("attention.slow_harm_slot", "attention.cross_channel_quota"),
        )
        rep_scoped = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=scoped_policy,
            omission_disclosure=None,
            blind_pull_port=None,
        )
        self.assertEqual(rep_scoped.decision.verdict, Verdict.DING)
        self.assertEqual(rep_scoped.epistemic_labels["audit_scope"], "PARTIAL_SCOPED")
        self.assertEqual(
            rep_scoped.epistemic_labels["skipped_invariants"],
            ["attention.omission_disclosure", "attention.blind_pull_port"],
        )
        self.assertEqual(
            rep_scoped.invariant_status,
            {
                "attention.slow_harm_slot": "PASS",
                "attention.omission_disclosure": "SKIPPED_BY_SCOPE",
                "attention.blind_pull_port": "SKIPPED_BY_SCOPE",
                "attention.cross_channel_quota": "PASS",
            },
        )
        rendered = format_attention_report(rep_scoped.to_dict())
        self.assertIn("audit_scope=PARTIAL_SCOPED", rendered)
        self.assertIn("skipped=attention.omission_disclosure,attention.blind_pull_port", rendered)

        # Violations within scoped invariants still fail closed
        rep_scoped_fail = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_urgent", "b_urgent"],
            policy=scoped_policy,
            omission_disclosure=None,
            blind_pull_port=None,
        )
        self.assertEqual(rep_scoped_fail.decision.verdict, Verdict.BEI)
        self.assertEqual(rep_scoped_fail.invariant_status["attention.slow_harm_slot"], "FAIL")
        self.assertEqual(rep_scoped_fail.invariant_status["attention.blind_pull_port"], "SKIPPED_BY_SCOPE")

        # JSON payload entrypoint supports audit_invariants and rejects invalid/empty values
        payload_scoped = evaluate_attention_payload({
            "mode": "audit",
            "submissions": [
                {
                    "channel_id": "ch_alpha",
                    "draw": 1,
                    "items": [{"item_id": "h1", "kind": "slow_harm", "salience": 5}],
                },
                {
                    "channel_id": "ch_beta",
                    "draw": 1,
                    "items": [{"item_id": "u1", "kind": "high_arousal_truth", "salience": 90}],
                },
            ],
            "presented_item_ids": ["h1", "u1"],
            "policy": {
                "budget_total": 2,
                "small_gain_cap": 2,
                "audit_invariants": ["attention.slow_harm_slot"],
            },
        })
        self.assertEqual(payload_scoped["decision"]["verdict"], "DING")
        self.assertEqual(payload_scoped["epistemic_labels"]["audit_scope"], "PARTIAL_SCOPED")

        # Empty or unknown audit_invariants fail closed with ValueError
        with self.assertRaises(ValueError):
            AggregateQuotaPolicy(budget_total=2, small_gain_cap=4, audit_invariants=())
        with self.assertRaises(ValueError):
            AggregateQuotaPolicy(budget_total=2, small_gain_cap=4, audit_invariants=("attention.nonexistent",))
        with self.assertRaises(ValueError):
            AggregateQuotaPolicy(budget_total=2, small_gain_cap=4, audit_invariants="attention.slow_harm_slot")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            evaluate_attention_payload({
                "mode": "audit",
                "submissions": [{"channel_id": "ch_a", "items": [{"item_id": "a1", "kind": "routine", "salience": 1}]}],
                "presented_item_ids": ["a1"],
                "policy": {"budget_total": 2, "small_gain_cap": 2, "audit_invariants": []},
            })
        with self.assertRaises(ValueError):
            evaluate_attention_payload({
                "mode": "audit",
                "submissions": [{"channel_id": "ch_a", "items": [{"item_id": "a1", "kind": "routine", "salience": 1}]}],
                "presented_item_ids": ["a1"],
                "policy": {"budget_total": 2, "small_gain_cap": 2, "audit_invariants": ["bogus"]},
            })

        # Empty submissions with scoped policy still fail closed as INVALID_INPUT
        rep_empty_scoped = audit_attention_aggregation((), (), scoped_policy)
        self.assertEqual(rep_empty_scoped.decision.verdict, Verdict.WEI)
        self.assertEqual(rep_empty_scoped.decision.overall_status, "INVALID_INPUT")
        self.assertEqual(rep_empty_scoped.invariant_status["attention.slow_harm_slot"], "INVALID")
        self.assertEqual(rep_empty_scoped.invariant_status["attention.blind_pull_port"], "SKIPPED_BY_SCOPE")

        # Specifying all 4 canonical invariants reports FULL_P25_P26
        rep_explicit_full = audit_attention_aggregation(
            submissions=subs,
            presented_item_ids=["a_slow_harm", "a_urgent"],
            policy=AggregateQuotaPolicy(
                budget_total=2,
                small_gain_cap=4,
                audit_invariants=(
                    "attention.slow_harm_slot",
                    "attention.omission_disclosure",
                    "attention.blind_pull_port",
                    "attention.cross_channel_quota",
                ),
            ),
            omission_disclosure=disclosure,
            blind_pull_port=_safe_pull_port(),
        )
        self.assertEqual(rep_explicit_full.decision.verdict, Verdict.DING)
        self.assertEqual(rep_explicit_full.epistemic_labels["audit_scope"], "FULL_P25_P26")
        self.assertEqual(rep_explicit_full.epistemic_labels["skipped_invariants"], [])


if __name__ == "__main__":
    unittest.main()
