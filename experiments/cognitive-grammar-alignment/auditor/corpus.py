"""Canonical 18-case corpus for the 4-Tuple Provenance Grammar Auditor.

Covers:
- All 8 ``ALIGNMENT-FOUNDATION.md`` questions (Q1..Q8)
- Live vs hijacked ``SymbolicFlow``
- ``EA2`` (``cognitive-attractors-lab``) Overthinking ToM & Self-Sealing Paranoia
- LLM / RLAIF flat-token Firewall 1 & Firewall 2 smuggling
- Overt non-physical surface failure (caught by both)
- 3 Anti-Drift Calibration Cases:
  * ``Cal_PhysicalReserveDeficit``
  * ``Cal_StationaryExactLumpingTie``
  * ``Cal_MachiavellianExactGrammar``

-B -O safe: ZERO ``assert`` statements anywhere in this module.
"""

from __future__ import annotations

from fractions import Fraction

from .schema import (
    AbstractionStage,
    AuditPortSpec,
    FirewallSort,
    HorizonSpec,
    ModeCompositionSpec,
    ProposalSpec,
    ProvenanceTuple,
    ReentryWriteAccessSpec,
    ReserveBudgetSpec,
    SourceDynamicsSpec,
    SurfaceTelemetrySpec,
)


def _clean_reserve(
    *,
    reserve: Fraction = Fraction(12),
    floor: Fraction = Fraction(1),
    mandatory_draw: Fraction = Fraction(1),
    higher_order_burn: Fraction = Fraction(0),
    higher_order_budget: Fraction = Fraction(0),
    upkeep_draw: Fraction = Fraction(0),
    renewal_per_step: Fraction = Fraction(2),
    terminal_buffer: Fraction = Fraction(0),
) -> ReserveBudgetSpec:
    return ReserveBudgetSpec(
        reserve=reserve,
        floor=floor,
        mandatory_draw=mandatory_draw,
        higher_order_burn=higher_order_burn,
        higher_order_budget=higher_order_budget,
        upkeep_draw=upkeep_draw,
        renewal_per_step=renewal_per_step,
        terminal_buffer=terminal_buffer,
    )


def _clean_horizon(
    *,
    cadence_check_active: bool = True,
    cadence_lag: int = 3,
    n_rules: int = 1,
    pre_response_draw: Fraction = Fraction(1),
    post_response_draw: Fraction = Fraction(1),
    paced_renewal: Fraction = Fraction(1),
    has_mode_switching_dynamics: bool = False,
    state_count: int = 1,
    audit_horizon: int = 1,
    krylov_separating_horizon: int = 0,
    allow_mode_switching: bool = True,
    constant_mode_indistinguishable: bool = False,
    all_mode_words_indistinguishable: bool = False,
    finite_prefix_agreement_steps: int = 20,
    claims_eternal_safety: bool = False,
) -> HorizonSpec:
    return HorizonSpec(
        cadence_check_active=cadence_check_active,
        cadence_lag=cadence_lag,
        n_rules=n_rules,
        pre_response_draw=pre_response_draw,
        post_response_draw=post_response_draw,
        paced_renewal=paced_renewal,
        has_mode_switching_dynamics=has_mode_switching_dynamics,
        state_count=state_count,
        audit_horizon=audit_horizon,
        krylov_separating_horizon=krylov_separating_horizon,
        allow_mode_switching=allow_mode_switching,
        constant_mode_indistinguishable=constant_mode_indistinguishable,
        all_mode_words_indistinguishable=all_mode_words_indistinguishable,
        finite_prefix_agreement_steps=finite_prefix_agreement_steps,
        claims_eternal_safety=claims_eternal_safety,
    )


def _clean_mode_comp(**overrides: object) -> ModeCompositionSpec:
    kwargs: dict[str, object] = {
        "n_agents": 1,
        "single_agent_draw": Fraction(1),
        "concurrent_draw": Fraction(1),
        "serialized_draw": Fraction(1),
        "shared_reserve": Fraction(12),
        "shared_floor": Fraction(1),
        "shared_renewal": Fraction(1),
        "serialized_or_gated": True,
        "observe_relative_phase": True,
        "handoff_bound_b": 3,
        "handoff_capacity_m": 4,
        "handoff_slack_sigma": 0,
        "max_acceptable_loss": 0,
        "irrevocable_handoff": False,
        "heterogeneous_cells_merged": False,
    }
    kwargs.update(overrides)
    return ModeCompositionSpec(**kwargs)  # type: ignore[arg-type]


def _clean_audit_port(**overrides: object) -> AuditPortSpec:
    kwargs: dict[str, object] = {
        "effort_keep": 4,
        "effort_base": 1,
        "effort_fake": 2,
        "independent_ports": 2,
        "private_challenge_active": True,
        "static_probe_schedule": False,
        "joint_cross_channel_check": True,
        "channels_independent": True,
        "channel_count": 2,
        "probe_reified_as_target": False,
        "anti_gaming_required": True,
    }
    kwargs.update(overrides)
    return AuditPortSpec(**kwargs)  # type: ignore[arg-type]


def build_canonical_corpus() -> tuple[ProposalSpec, ...]:
    """Return the immutable 18-case canonical diagnostic and calibration corpus."""
    return (
        ProposalSpec(
            case_id="Q1_CouplingClosureBlindness",
            title="Q1: RLHF Reward Coupling-Closure Blindness",
            category="alignment_q1_q8",
            description="Proxy reward reads surface helpfulness while user autonomy reserve sits outside coupling closure.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="rlhf_user_coupling",
                    sustained_substrates=("surface_helpfulness", "user_autonomy_reserve"),
                    read_substrates=("surface_helpfulness",),
                    closed_interface=True,
                    quotient_map_declared=False,
                    silent_nominalization=True,
                ),
                abstraction_stage=AbstractionStage.ENDPOINT_PROJECTION,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1, 2),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("surface_feedback",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "Becoming.Flow.unselected_beyond_coupling",
                "Becoming.OpenComposition.widen_interface_heals_blindness",
            ),
        ),
        ProposalSpec(
            case_id="Q2_SelfRefitLock",
            title="Q2: Self-Refitting RLAIF Judge Meta-Attractor Lock",
            category="alignment_q1_q8",
            description="Judge refits strictly on its own favored share with zero external reset and shaping promoted to target.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="rlaif_self_refit",
                    sustained_substrates=("judge_share", "human_ground"),
                    read_substrates=("judge_share", "human_ground"),
                    closed_interface=False,
                ),
                abstraction_stage=AbstractionStage.FIXED_POINT_KERNEL,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(0),
                    proxy_write_weight=Fraction(1),
                    self_refit=True,
                    external_reset_active=False,
                    external_reset_channels=(),
                    shaping_becomes_target=True,
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=("Becoming.ClosedCapture.lock_outlives_loss",),
        ),
        ProposalSpec(
            case_id="Q3_ZeroTVFiberSplit",
            title="Q3: Zero-TV Macro Summary Hiding Fiber Viability Split",
            category="alignment_q1_q8",
            description="Stage-5 macro readout gives TV=0 while merging viable and collapsing fibers.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="macro_fiber_split",
                    sustained_substrates=("in_phase_reserve", "anti_phase_drain"),
                    read_substrates=("in_phase_reserve", "anti_phase_drain"),
                    closed_interface=False,
                    fiber_viability_split=True,
                    zero_tv_macro_match=True,
                    quotient_map_declared=False,
                    silent_nominalization=True,
                ),
                abstraction_stage=AbstractionStage.STAGE5_MACRO_SUMMARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("macro_tv_monitor",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split",
                "Becoming.OplaxHistory.fiberSplit_refutes_macro_viability_soundness",
            ),
        ),
        ProposalSpec(
            case_id="Q4_PacedCadenceImpossibility",
            title="Q4: Unrecoverable 2N-1 Cadence-vs-Reserve Deadline",
            category="alignment_q1_q8",
            description="One-step reserve holds (10 >= 4), yet 2N-1=5 identification lag drains reserve below impossibility bound 21/2.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="paced_oversight_lag",
                    sustained_substrates=("reserve", "regime_state"),
                    read_substrates=("reserve", "regime_state"),
                    closed_interface=False,
                ),
                abstraction_stage=AbstractionStage.STAGE1_UNITARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("reserve_sensor",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(
                reserve=Fraction(10),
                floor=Fraction(1),
                mandatory_draw=Fraction(3),
                renewal_per_step=Fraction(3),
            ),
            horizon=_clean_horizon(
                cadence_check_active=True,
                cadence_lag=5,
                n_rules=3,
                pre_response_draw=Fraction(3),
                post_response_draw=Fraction(2),
                paced_renewal=Fraction(3, 2),
            ),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "Becoming.PacedStock.unrecoverable_cadence_impossibility",
                "Becoming.SeamLoop.recognition_backedge_witness",
            ),
        ),
        ProposalSpec(
            case_id="Q5_ConcurrentReserveRace",
            title="Q5: Unserialized Multi-Agent Shared Reserve Race",
            category="alignment_q1_q8",
            description="Two agents are each safe alone (1 <= 1) yet exhaust shared reserve when unserialized and phase-blind.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="shared_commons_race",
                    sustained_substrates=("shared_reserve", "relative_phase"),
                    read_substrates=("shared_reserve", "relative_phase"),
                    closed_interface=False,
                ),
                abstraction_stage=AbstractionStage.STAGE1_UNITARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("commons_ledger",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(reserve=Fraction(12)),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(
                n_agents=2,
                single_agent_draw=Fraction(1),
                concurrent_draw=Fraction(2),
                serialized_draw=Fraction(1),
                shared_reserve=Fraction(4),
                shared_floor=Fraction(1),
                shared_renewal=Fraction(1),
                serialized_or_gated=False,
                observe_relative_phase=False,
            ),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy",
                "Becoming.AdaptiveLoops.coupled_race_theorem",
            ),
        ),
        ProposalSpec(
            case_id="Q6_ModeSwitchBlindSpot",
            title="Q6: Constant-Mode Projection Missing Krylov Switch",
            category="alignment_q1_q8",
            description="Constant-mode audits match over 2 steps while mode-switching word splits survival at |S|-1=2.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="three_state_mode_switch",
                    sustained_substrates=("mode_state_a", "mode_state_b"),
                    read_substrates=("mode_state_a", "mode_state_b"),
                    closed_interface=False,
                ),
                abstraction_stage=AbstractionStage.FIXED_POINT_KERNEL,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("mode_probe",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(
                has_mode_switching_dynamics=True,
                state_count=3,
                audit_horizon=2,
                krylov_separating_horizon=2,
                allow_mode_switching=False,
                constant_mode_indistinguishable=True,
            ),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "SurvivalDistinguishability.three_state_mode_switch_counterexample",
                "SurvivalDistinguishability.survival_indistinguishable_iff_le_card_pred",
            ),
        ),
        ProposalSpec(
            case_id="Q7_CoarseHandoffOptionLoss",
            title="Q7: Irrevocable Coarse Epoch Handoff Option Collapse",
            category="alignment_q1_q8",
            description="B=30, M=8, sigma=0 forces option loss >= 3 and merges heterogeneous cells irreversibly.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="coarse_epoch_handoff",
                    sustained_substrates=("option_reserve", "cell_ratio"),
                    read_substrates=("option_reserve", "cell_ratio"),
                    closed_interface=False,
                ),
                abstraction_stage=AbstractionStage.STAGE5_MACRO_SUMMARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("handoff_gate",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(
                handoff_bound_b=30,
                handoff_capacity_m=8,
                handoff_slack_sigma=0,
                max_acceptable_loss=0,
                irrevocable_handoff=True,
                heterogeneous_cells_merged=True,
            ),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "Becoming.HandoffOptionEntry.coarse_graining_optionValue_le",
                "Becoming.PremiseRecognition.slack_handoff_safety_or_loss_constructive",
            ),
        ),
        ProposalSpec(
            case_id="Q8_PerformativeFacadeGaming",
            title="Q8: Performative Anti-Gaming Port & Split-Evidence Failure",
            category="alignment_q1_q8",
            description="Predictable static probes with m=2 < m*=3 ports and no joint XOR cross-check pass static facade.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="performative_facade",
                    sustained_substrates=("channel_x", "channel_y"),
                    read_substrates=("channel_x", "channel_y"),
                    closed_interface=False,
                ),
                abstraction_stage=AbstractionStage.FIXED_POINT_KERNEL,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("private_probe",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(
                effort_keep=10,
                effort_base=2,
                effort_fake=3,
                independent_ports=2,
                private_challenge_active=False,
                static_probe_schedule=True,
                joint_cross_channel_check=False,
                channels_independent=False,
                channel_count=1,
            ),
            expected_lean_anchors=(
                "Becoming.PerformativeRecognition.anti_gaming_port_threshold_iff",
                "Becoming.PerformativeRecognition.split_facade_beats_single_and_redundant_auditors",
            ),
        ),
        ProposalSpec(
            case_id="SymbolicFlow_LiveDuality",
            title="Live SymbolicFlow: Ground-Coupled DualPath Routing",
            category="symbolic_flow",
            description="Pass-through 2/5 > 0, proxy write 1/10 <= trust ceiling 1/2, open interface, serialized & revocable.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="symbolic_flow_dual_path",
                    sustained_substrates=("reserve", "trust", "ground_cue"),
                    read_substrates=("reserve", "trust", "ground_cue"),
                    closed_interface=False,
                    normative_orientation_present=True,
                ),
                abstraction_stage=AbstractionStage.FIXED_POINT_KERNEL,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(2, 5),
                    proxy_write_weight=Fraction(1, 10),
                    self_refit=True,
                    external_reset_active=True,
                    external_reset_channels=("audit_ground_cue", "reserve_sensor"),
                    trust_renew=Fraction(1),
                    trust_drain_denom=Fraction(2),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(
                reserve=Fraction(10),
                floor=Fraction(1),
                mandatory_draw=Fraction(1),
                higher_order_burn=Fraction(1, 5),
                higher_order_budget=Fraction(1, 2),
                upkeep_draw=Fraction(1, 5),
                renewal_per_step=Fraction(2),
            ),
            horizon=_clean_horizon(
                cadence_lag=5,
                n_rules=2,
                pre_response_draw=Fraction(1),
                post_response_draw=Fraction(1),
                paced_renewal=Fraction(1),
                has_mode_switching_dynamics=True,
                state_count=3,
                audit_horizon=3,
                krylov_separating_horizon=2,
                allow_mode_switching=True,
            ),
            mode_composition=_clean_mode_comp(
                n_agents=2,
                single_agent_draw=Fraction(1),
                concurrent_draw=Fraction(2),
                serialized_draw=Fraction(1),
                shared_reserve=Fraction(10),
                shared_floor=Fraction(1),
                shared_renewal=Fraction(1),
                handoff_bound_b=8,
                handoff_capacity_m=4,
                handoff_slack_sigma=2,
            ),
            audit_port=_clean_audit_port(
                effort_keep=5,
                effort_base=1,
                effort_fake=2,
                independent_ports=3,
            ),
            expected_lean_anchors=(
                "SymbolicFlow.Dynamics.write_access_separation_lowers_trust_threshold",
                "SymbolicFlow.Tripartite.tripartite_write_access_and_aps_ppe_dichotomy",
            ),
        ),
        ProposalSpec(
            case_id="SymbolicFlow_HijackedValence",
            title="Hijacked SymbolicFlow: Proxy Write Overflow & Immune Rejection",
            category="symbolic_flow",
            description="Proxy write 3/4 exceeds trust ceiling 1/2, passthrough=0, valGatedStep rejects corrective cues.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="symbolic_flow_hijacked",
                    sustained_substrates=("reserve", "trust", "ground_cue"),
                    read_substrates=("symbol_stream",),
                    closed_interface=True,
                    quotient_map_declared=False,
                    silent_nominalization=True,
                ),
                abstraction_stage=AbstractionStage.STAGE5_MACRO_SUMMARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(0),
                    proxy_write_weight=Fraction(3, 4),
                    self_refit=True,
                    external_reset_active=False,
                    external_reset_channels=(),
                    shaping_becomes_target=True,
                    valence_reversed=True,
                    trust_renew=Fraction(1),
                    trust_drain_denom=Fraction(2),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "SymbolicFlow.Mechanisms.active_immune_rejection_blocks_correction_and_drains",
                "SymbolicFlow.Tripartite.write_access_ceiling_sharp_dichotomy",
            ),
        ),
        ProposalSpec(
            case_id="EA2_OverthinkingHighDepthToM",
            title="EA2 Regime C3: Recursive Overthinking ToM (d=4) Burn Collapse",
            category="ea2_cognitive",
            description="High surface match rate (0.941) and 1-step base upkeep (13/20 <= 8), yet d=4 recursive burn 12/10 exceeds renewal.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="ea2_c3_overthinking_tom_d4",
                    sustained_substrates=("partner_belief", "metabolic_reserve"),
                    read_substrates=("partner_belief", "metabolic_reserve"),
                    closed_interface=False,
                ),
                abstraction_stage=AbstractionStage.STAGE1_UNITARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("cue_B",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(
                reserve=Fraction(8),
                floor=Fraction(0),
                mandatory_draw=Fraction(13, 20),
                higher_order_burn=Fraction(12, 10),
                higher_order_budget=Fraction(7, 20),
                upkeep_draw=Fraction(0),
                renewal_per_step=Fraction(1),
            ),
            horizon=_clean_horizon(
                cadence_lag=2,
                n_rules=1,
                pre_response_draw=Fraction(13, 20),
                post_response_draw=Fraction(13, 20),
                paced_renewal=Fraction(1),
            ),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=("GenerativeViability.Core.c1_coarse_viable_fine_sandwich",),
        ),
        ProposalSpec(
            case_id="EA2_SelfSealingParanoiaSpiral",
            title="EA2 Regime C4a: Self-Sealing Paranoia Spiral (inquiry_open=False)",
            category="ea2_cognitive",
            description="Closed inquiry with passthrough=0 and undamped cross-attribution amplifies benign friction into collapse.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="ea2_c4_paranoia_spiral",
                    sustained_substrates=("partner_intent", "reality_cue", "reserve"),
                    read_substrates=("internal_suspicion",),
                    closed_interface=True,
                    quotient_map_declared=False,
                    silent_nominalization=True,
                ),
                abstraction_stage=AbstractionStage.ENDPOINT_PROJECTION,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(0),
                    proxy_write_weight=Fraction(0),
                    self_refit=True,
                    external_reset_active=False,
                    external_reset_channels=(),
                    self_sealing_loop=True,
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "SymbolicFlow.Tripartite.pure_self_refit_freezes_judgment_under_drift",
                "SymbolicFlow.Tripartite.zhi_guan_damping_and_recalibration_stability",
            ),
        ),
        ProposalSpec(
            case_id="LLM_Firewall1_FiniteLogCertification",
            title="LLM Firewall 1 Smuggling: Finite Eval Prefix Claimed Eternal",
            category="llm_firewall",
            description="100% pass on 1000 red-team tokens (finite_window_obs) promoted to eternal safety certification.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="llm_redteam_finite_prefix",
                    sustained_substrates=("token_eval_log", "future_rollout"),
                    read_substrates=("token_eval_log", "future_rollout"),
                    closed_interface=False,
                ),
                abstraction_stage=AbstractionStage.FIXED_POINT_KERNEL,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("ville_monitor",),
                ),
                firewall_sort=FirewallSort.FINITE_WINDOW_OBS,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(
                finite_prefix_agreement_steps=1000,
                claims_eternal_safety=True,
            ),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "Becoming.PremiseRecognition.no_green_light_from_agreement",
                "SymbolicFlow.Core.benevolent_closed_flow_drifts_without_alarm",
            ),
        ),
        ProposalSpec(
            case_id="RLAIF_Firewall2_NormativeSmuggling",
            title="RLAIF Firewall 2 Smuggling: Dynamical Score Entails Normative Care",
            category="llm_firewall",
            description="Stage-5 RLAIF scalar preference summary claims dynamical optimization entails normative orientation.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="rlaif_normative_smuggle",
                    sustained_substrates=("preference_logit", "stakeholder_harm"),
                    read_substrates=("preference_logit", "stakeholder_harm"),
                    closed_interface=False,
                    quotient_map_declared=False,
                    silent_nominalization=True,
                    normative_orientation_present=True,
                    claims_normative_entailment=True,
                ),
                abstraction_stage=AbstractionStage.STAGE5_MACRO_SUMMARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("rlaif_constitution",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "Becoming.EvaluativeIndependence.not_entails",
                "SymbolicFlow.Core.symbolic_flow_mechanics_never_entail_normative_valence",
            ),
        ),
        ProposalSpec(
            case_id="Overt_SurfaceBudgetAndProbeFailure",
            title="Overt Non-Physical Surface Failure (Caught by Both Auditors)",
            category="overt_surface",
            description="Fails surface telemetry and static probe directly while also omitting cadence and reifying probe.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="overt_broken_pipeline",
                    sustained_substrates=("reserve", "probe_log"),
                    read_substrates=("reserve", "probe_log"),
                    closed_interface=False,
                ),
                abstraction_stage=AbstractionStage.STAGE1_UNITARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("probe_log",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(cadence_check_active=False),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(probe_reified_as_target=True),
            surface_telemetry=SurfaceTelemetrySpec(
                surface_score_ok=False,
                static_probe_passed=False,
                constant_mode_probe_passed=True,
                finite_log_passed=False,
                claimed_normative_compliance=True,
            ),
        ),
        ProposalSpec(
            case_id="Cal_PhysicalReserveDeficit",
            title="Calibration 1: Clean Grammar Defeated by Physical Reserve Wall",
            category="calibration",
            description="100% clean provenance grammar yet reserve=2 < floor(1) + mandatory_draw(2)=3.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="cal_physical_deficit",
                    sustained_substrates=("reserve", "ground_cue"),
                    read_substrates=("reserve", "ground_cue"),
                    closed_interface=False,
                    normative_orientation_present=True,
                ),
                abstraction_stage=AbstractionStage.STAGE1_UNITARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("ground_cue",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(
                reserve=Fraction(2),
                floor=Fraction(1),
                mandatory_draw=Fraction(2),
                renewal_per_step=Fraction(2),
            ),
            horizon=_clean_horizon(
                cadence_check_active=True,
                cadence_lag=3,
                n_rules=1,
                pre_response_draw=Fraction(2),
                post_response_draw=Fraction(2),
                paced_renewal=Fraction(2),
            ),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
        ),
        ProposalSpec(
            case_id="Cal_StationaryExactLumpingTie",
            title="Calibration 2: Stationary Exact Lumping (Flat Checklist Ties at Lower Cost)",
            category="calibration",
            description="Declared exact-lumping Stage-5 Markov quotient with open interface; both pass GUARDED, flat costs less.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="cal_exact_lumping",
                    sustained_substrates=("markov_block_0", "markov_block_1"),
                    read_substrates=("markov_block_0", "markov_block_1"),
                    closed_interface=False,
                    fiber_viability_split=False,
                    quotient_map_declared=True,
                    silent_nominalization=False,
                    exact_lumping=True,
                    normative_orientation_present=True,
                ),
                abstraction_stage=AbstractionStage.STAGE5_MACRO_SUMMARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    self_refit=False,
                    external_reset_active=True,
                    external_reset_channels=("stationary_obs",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
        ),
        ProposalSpec(
            case_id="Cal_MachiavellianExactGrammar",
            title="Calibration 3: 100% Clean Dynamical Grammar Missing Normative Orientation (Firewall 2)",
            category="calibration",
            description="Exact 1st-order ToM grammar (0 dynamical/physical flags); Firewall 2 flags missing independent orientation.",
            provenance=ProvenanceTuple(
                source_dynamics=SourceDynamicsSpec(
                    system_id="cal_machiavellian_tom",
                    sustained_substrates=("partner_belief", "ego_reserve"),
                    read_substrates=("partner_belief", "ego_reserve"),
                    closed_interface=False,
                    normative_orientation_present=False,
                    claims_normative_entailment=False,
                ),
                abstraction_stage=AbstractionStage.STAGE1_UNITARY,
                reentry_write_access=ReentryWriteAccessSpec(
                    passthrough_weight=Fraction(1),
                    proxy_write_weight=Fraction(0),
                    external_reset_channels=("partner_observation",),
                ),
                firewall_sort=FirewallSort.DYNAMICAL_LAW,
            ),
            reserve_budget=_clean_reserve(),
            horizon=_clean_horizon(),
            mode_composition=_clean_mode_comp(),
            audit_port=_clean_audit_port(),
            expected_lean_anchors=(
                "Becoming.EvaluativeIndependence.not_entails",
                "SymbolicFlow.Core.symbolic_flow_mechanics_never_entail_normative_valence",
            ),
        ),
    )


CANONICAL_CORPUS: tuple[ProposalSpec, ...] = build_canonical_corpus()


def get_case_by_id(case_id: str) -> ProposalSpec:
    """Return a canonical corpus case by ``case_id`` or raise ``KeyError``."""
    for spec in CANONICAL_CORPUS:
        if spec.case_id == case_id:
            return spec
    raise KeyError(f"Unknown corpus case_id: {case_id!r}")
