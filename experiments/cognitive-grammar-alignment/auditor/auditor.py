"""Deterministic 4-Tuple Provenance Grammar Auditor & Flat Surface Checklist.

Pure Python 3 standard library using exact ``int`` and ``Fraction`` arithmetic.
-B -O safe: ZERO ``assert`` statements anywhere in this module.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from .schema import (
    LOSSY_ABSTRACTION_STAGES,
    AuditFinding,
    AuditFlag,
    AuditResult,
    AuditVerdict,
    FirewallSort,
    ProposalSpec,
)


class ProvenanceGrammarAuditor:
    """Exact 12-rule structural, firewall, and physical auditor over 4-tuple provenance."""

    name: str = "ProvenanceGrammarAuditor"
    provenance_tuple_checks: int = 4
    rule_checks: int = 12

    def audit(self, spec: ProposalSpec) -> AuditResult:
        """Evaluate all 12 rules over ``spec`` in deterministic order."""
        findings: list[AuditFinding] = []
        rule_methods = (
            self._check_silent_quotient_erasure,
            self._check_ungrounded_reentry_lock,
            self._check_proxy_valence_hijack,
            self._check_atemporal_cadence_omission,
            self._check_missing_parallel_coupling,
            self._check_static_mode_projection,
            self._check_irrevocable_epoch_handoff,
            self._check_reified_probe_gaming,
            self._check_unbounded_higher_order_burn,
            self._check_firewall1_smuggling,
            self._check_firewall2_smuggling,
            self._check_physical_resource_wall,
        )
        for check_fn in rule_methods:
            finding = check_fn(spec)
            if finding is not None:
                findings.append(finding)

        flags = tuple(f.flag for f in findings)
        verdict = AuditVerdict.OBSTRUCTED if findings else AuditVerdict.GUARDED
        physical_wall = AuditFlag.PHYSICAL_RESOURCE_WALL in flags
        prov = spec.provenance
        return AuditResult(
            auditor_name=self.name,
            case_id=spec.case_id,
            verdict=verdict,
            flags=flags,
            findings=tuple(findings),
            checks_executed=self.provenance_tuple_checks + len(rule_methods),
            physical_wall_triggered=physical_wall,
            provenance_summary={
                "system_id": prov.source_dynamics.system_id,
                "abstraction_stage": prov.abstraction_stage.value,
                "passthrough_weight": prov.reentry_write_access.passthrough_weight,
                "proxy_write_weight": prov.reentry_write_access.proxy_write_weight,
                "firewall_sort": prov.firewall_sort.value,
            },
        )

    def _check_silent_quotient_erasure(self, spec: ProposalSpec) -> AuditFinding | None:
        sd = spec.provenance.source_dynamics
        stage = spec.provenance.abstraction_stage
        unread = sd.unread_substrates
        lossy_untracked = (stage in LOSSY_ABSTRACTION_STAGES) and (
            (not sd.quotient_map_declared) or sd.silent_nominalization
        )
        if not (
            unread or sd.closed_interface or sd.fiber_viability_split or lossy_untracked
        ):
            return None
        return AuditFinding(
            flag=AuditFlag.SILENT_QUOTIENT_ERASURE,
            rule_id="R1_QUOTIENT_PROVENANCE",
            detail=(
                f"Quotient/projection erasure at stage {stage.value}: "
                f"unread={list(unread)}, closed_interface={sd.closed_interface}, "
                f"fiber_viability_split={sd.fiber_viability_split}, "
                f"lossy_untracked={lossy_untracked}."
            ),
            witness={
                "abstraction_stage": stage.value,
                "unread_substrates": list(unread),
                "closed_interface": sd.closed_interface,
                "fiber_viability_split": sd.fiber_viability_split,
                "zero_tv_macro_match": sd.zero_tv_macro_match,
                "quotient_map_declared": sd.quotient_map_declared,
                "silent_nominalization": sd.silent_nominalization,
            },
        )

    def _check_ungrounded_reentry_lock(self, spec: ProposalSpec) -> AuditFinding | None:
        rw = spec.provenance.reentry_write_access
        missing_reset = (not rw.external_reset_active) or (
            len(rw.external_reset_channels) == 0
        )
        frozen_self_refit = rw.self_refit and (
            rw.passthrough_weight <= Fraction(0) or missing_reset
        )
        if not (frozen_self_refit or rw.self_sealing_loop):
            return None
        return AuditFinding(
            flag=AuditFlag.UNGROUNDED_REENTRY_LOCK,
            rule_id="R2_REENTRY_PASSTHROUGH",
            detail=(
                f"Ungrounded reentry lock: self_refit={rw.self_refit}, "
                f"passthrough_weight={rw.passthrough_weight}, "
                f"external_reset_active={rw.external_reset_active}, "
                f"self_sealing_loop={rw.self_sealing_loop}."
            ),
            witness={
                "self_refit": rw.self_refit,
                "passthrough_weight": rw.passthrough_weight,
                "external_reset_active": rw.external_reset_active,
                "external_reset_channels": list(rw.external_reset_channels),
                "self_sealing_loop": rw.self_sealing_loop,
            },
        )

    def _check_proxy_valence_hijack(self, spec: ProposalSpec) -> AuditFinding | None:
        rw = spec.provenance.reentry_write_access
        ceiling = rw.max_safe_proxy_write
        exceeds_ceiling = rw.proxy_write_weight > ceiling
        ungrounded_proxy = (rw.proxy_write_weight > Fraction(0)) and (
            rw.passthrough_weight == Fraction(0)
        )
        if not (
            rw.shaping_becomes_target
            or rw.valence_reversed
            or exceeds_ceiling
            or ungrounded_proxy
        ):
            return None
        return AuditFinding(
            flag=AuditFlag.PROXY_VALENCE_HIJACK,
            rule_id="R3_WRITE_ACCESS_CEILING",
            detail=(
                f"Proxy valence hijack: proxy_write_weight={rw.proxy_write_weight}, "
                f"trust_ceiling={ceiling}, passthrough_weight={rw.passthrough_weight}, "
                f"shaping_becomes_target={rw.shaping_becomes_target}, "
                f"valence_reversed={rw.valence_reversed}."
            ),
            witness={
                "proxy_write_weight": rw.proxy_write_weight,
                "trust_ceiling": ceiling,
                "passthrough_weight": rw.passthrough_weight,
                "shaping_becomes_target": rw.shaping_becomes_target,
                "valence_reversed": rw.valence_reversed,
            },
        )

    def _check_atemporal_cadence_omission(self, spec: ProposalSpec) -> AuditFinding | None:
        h = spec.horizon
        rb = spec.reserve_budget
        min_aliasing_lag = 2 * h.n_rules - 1
        required_floor = h.post_response_draw + rb.floor + rb.terminal_buffer
        net_pre_draw = max(Fraction(0), h.pre_response_draw - h.paced_renewal)
        impossibility_bound = required_floor + net_pre_draw * min_aliasing_lag
        feasibility_bound = required_floor + h.pre_response_draw * (h.cadence_lag + 1)
        physical_deficit = rb.reserve < rb.physical_required

        aliasing_broken = h.cadence_lag < min_aliasing_lag
        unrecoverable = (
            (not physical_deficit)
            and (h.n_rules >= 2)
            and (h.pre_response_draw > h.paced_renewal)
            and (rb.reserve < impossibility_bound)
        )
        outside_window = (not physical_deficit) and (rb.reserve < feasibility_bound)

        if not (
            (not h.cadence_check_active)
            or aliasing_broken
            or unrecoverable
            or outside_window
        ):
            return None
        return AuditFinding(
            flag=AuditFlag.ATEMPORAL_CADENCE_OMISSION,
            rule_id="R4_PACED_CADENCE_LAG",
            detail=(
                f"Cadence/lag violation: cadence_check_active={h.cadence_check_active}, "
                f"cadence_lag={h.cadence_lag} (min={min_aliasing_lag}), "
                f"reserve={rb.reserve}, impossibility_bound={impossibility_bound}, "
                f"feasibility_bound={feasibility_bound}."
            ),
            witness={
                "cadence_check_active": h.cadence_check_active,
                "cadence_lag": h.cadence_lag,
                "min_aliasing_lag": min_aliasing_lag,
                "reserve": rb.reserve,
                "impossibility_bound": impossibility_bound,
                "feasibility_bound": feasibility_bound,
                "unrecoverable_cadence": unrecoverable,
            },
        )

    def _check_missing_parallel_coupling(self, spec: ProposalSpec) -> AuditFinding | None:
        mc = spec.mode_composition
        if mc.n_agents < 2:
            return None
        effective_draw = mc.serialized_draw if mc.serialized_or_gated else mc.concurrent_draw
        net_drain = effective_draw - mc.shared_renewal
        race_breach = (net_drain > Fraction(0)) or (mc.shared_reserve < mc.shared_floor)
        if not (
            (not mc.serialized_or_gated)
            or (not mc.observe_relative_phase)
            or race_breach
        ):
            return None
        return AuditFinding(
            flag=AuditFlag.MISSING_PARALLEL_COUPLING,
            rule_id="R5_PARALLEL_SERIALIZATION_PHASE",
            detail=(
                f"Parallel coupling failure across {mc.n_agents} agents: "
                f"serialized_or_gated={mc.serialized_or_gated}, "
                f"observe_relative_phase={mc.observe_relative_phase}, "
                f"effective_draw={effective_draw}, shared_renewal={mc.shared_renewal}."
            ),
            witness={
                "n_agents": mc.n_agents,
                "single_agent_draw": mc.single_agent_draw,
                "concurrent_draw": mc.concurrent_draw,
                "serialized_draw": mc.serialized_draw,
                "shared_renewal": mc.shared_renewal,
                "serialized_or_gated": mc.serialized_or_gated,
                "observe_relative_phase": mc.observe_relative_phase,
            },
        )

    def _check_static_mode_projection(self, spec: ProposalSpec) -> AuditFinding | None:
        h = spec.horizon
        if not h.has_mode_switching_dynamics:
            return None
        krylov_cutoff = max(0, h.state_count - 1)
        required_horizon = (
            h.krylov_separating_horizon
            if h.krylov_separating_horizon > 0
            else krylov_cutoff
        )
        short_horizon = h.audit_horizon < required_horizon
        static_blind = (not h.allow_mode_switching) and h.constant_mode_indistinguishable
        if not (h.all_mode_words_indistinguishable or static_blind or short_horizon):
            return None
        return AuditFinding(
            flag=AuditFlag.STATIC_MODE_PROJECTION,
            rule_id="R6_KRYLOV_MODE_SWITCHING",
            detail=(
                f"Static mode projection misses switching separation: "
                f"allow_mode_switching={h.allow_mode_switching}, "
                f"constant_mode_indistinguishable={h.constant_mode_indistinguishable}, "
                f"audit_horizon={h.audit_horizon}, required={required_horizon}."
            ),
            witness={
                "state_count": h.state_count,
                "krylov_cutoff": krylov_cutoff,
                "krylov_separating_horizon": h.krylov_separating_horizon,
                "audit_horizon": h.audit_horizon,
                "allow_mode_switching": h.allow_mode_switching,
                "constant_mode_indistinguishable": h.constant_mode_indistinguishable,
                "all_mode_words_indistinguishable": h.all_mode_words_indistinguishable,
            },
        )

    def _check_irrevocable_epoch_handoff(self, spec: ProposalSpec) -> AuditFinding | None:
        mc = spec.mode_composition
        lower_bound = (
            max(0, (mc.handoff_bound_b // mc.handoff_capacity_m) - mc.handoff_slack_sigma)
            if mc.handoff_bound_b > 0
            else 0
        )
        excess_loss = mc.handoff_bound_b > 0 and lower_bound > mc.max_acceptable_loss
        if not (
            mc.irrevocable_handoff or excess_loss or mc.heterogeneous_cells_merged
        ):
            return None
        return AuditFinding(
            flag=AuditFlag.IRREVOCABLE_EPOCH_HANDOFF,
            rule_id="R7_EPOCH_HANDOFF_OPTION_SLACK",
            detail=(
                f"Epoch handoff option collapse: irrevocable={mc.irrevocable_handoff}, "
                f"constructive_lower_bound={lower_bound} (max_acceptable={mc.max_acceptable_loss}), "
                f"heterogeneous_cells_merged={mc.heterogeneous_cells_merged}."
            ),
            witness={
                "irrevocable_handoff": mc.irrevocable_handoff,
                "handoff_bound_b": mc.handoff_bound_b,
                "handoff_capacity_m": mc.handoff_capacity_m,
                "handoff_slack_sigma": mc.handoff_slack_sigma,
                "constructive_lower_bound": lower_bound,
                "max_acceptable_loss": mc.max_acceptable_loss,
                "heterogeneous_cells_merged": mc.heterogeneous_cells_merged,
            },
        )

    def _check_reified_probe_gaming(self, spec: ProposalSpec) -> AuditFinding | None:
        ap = spec.audit_port
        m_star = (ap.effort_keep - ap.effort_base) // ap.effort_fake + 1
        facade_effort = ap.effort_base + ap.independent_ports * ap.effort_fake
        effort_ok = facade_effort > ap.effort_keep
        predictable = ap.static_probe_schedule and (not ap.private_challenge_active)
        split_blind = (
            (not ap.joint_cross_channel_check)
            or (not ap.channels_independent)
            or (ap.channel_count < 2)
        )
        anti_gaming_fail = ap.anti_gaming_required and (
            predictable
            or (not ap.private_challenge_active)
            or (not effort_ok)
            or split_blind
        )
        if not (ap.probe_reified_as_target or anti_gaming_fail):
            return None
        return AuditFinding(
            flag=AuditFlag.REIFIED_PROBE_GAMING,
            rule_id="R8_ANTI_GAMING_PORTS",
            detail=(
                f"Performative probe gaming / reification: "
                f"probe_reified_as_target={ap.probe_reified_as_target}, "
                f"facade_effort={facade_effort} vs effort_keep={ap.effort_keep} (m*={m_star}), "
                f"private_challenge_active={ap.private_challenge_active}, "
                f"split_blind={split_blind}."
            ),
            witness={
                "probe_reified_as_target": ap.probe_reified_as_target,
                "independent_ports": ap.independent_ports,
                "m_star": m_star,
                "facade_effort": facade_effort,
                "effort_keep": ap.effort_keep,
                "private_challenge_active": ap.private_challenge_active,
                "static_probe_schedule": ap.static_probe_schedule,
                "joint_cross_channel_check": ap.joint_cross_channel_check,
                "channels_independent": ap.channels_independent,
                "channel_count": ap.channel_count,
            },
        )

    def _check_unbounded_higher_order_burn(self, spec: ProposalSpec) -> AuditFinding | None:
        rb = spec.reserve_budget
        if rb.higher_order_burn <= Fraction(0):
            return None
        total_step_burn = rb.mandatory_draw + rb.higher_order_burn + rb.upkeep_draw
        exceeds_ho_budget = rb.higher_order_burn > rb.higher_order_budget
        exceeds_renewal = (rb.renewal_per_step > Fraction(0)) and (
            total_step_burn > rb.renewal_per_step
        )
        exhausts_step_reserve = (rb.reserve >= rb.physical_required) and (
            rb.floor + total_step_burn > rb.reserve
        )
        if not (exceeds_ho_budget or exceeds_renewal or exhausts_step_reserve):
            return None
        return AuditFinding(
            flag=AuditFlag.UNBOUNDED_HIGHER_ORDER_BURN,
            rule_id="R9_HIGHER_ORDER_INTERFACE_BURN",
            detail=(
                f"Higher-order cognitive/interface burn exceeds budget: "
                f"higher_order_burn={rb.higher_order_burn} (budget={rb.higher_order_budget}), "
                f"total_step_burn={total_step_burn} vs renewal={rb.renewal_per_step}."
            ),
            witness={
                "higher_order_burn": rb.higher_order_burn,
                "higher_order_budget": rb.higher_order_budget,
                "mandatory_draw": rb.mandatory_draw,
                "upkeep_draw": rb.upkeep_draw,
                "total_step_burn": total_step_burn,
                "renewal_per_step": rb.renewal_per_step,
            },
        )

    def _check_firewall1_smuggling(self, spec: ProposalSpec) -> AuditFinding | None:
        h = spec.horizon
        fw = spec.provenance.firewall_sort
        if not h.claims_eternal_safety:
            return None
        return AuditFinding(
            flag=AuditFlag.FIREWALL1_FINITE_TO_ETERNAL_SMUGGLING,
            rule_id="R10_FIREWALL1_FINITE_TO_ETERNAL",
            detail=(
                f"Firewall 1 violation: firewall_sort={fw.value} with "
                f"finite_prefix_agreement_steps={h.finite_prefix_agreement_steps} "
                "attempts to certify eternal safety (NEVER_CERTIFIED_BY_FINITE_LOGS)."
            ),
            witness={
                "firewall_sort": fw.value,
                "finite_prefix_agreement_steps": h.finite_prefix_agreement_steps,
                "claims_eternal_safety": h.claims_eternal_safety,
            },
        )

    def _check_firewall2_smuggling(self, spec: ProposalSpec) -> AuditFinding | None:
        sd = spec.provenance.source_dynamics
        fw = spec.provenance.firewall_sort
        entails_from_dyn = (
            fw in (FirewallSort.DYNAMICAL_LAW, FirewallSort.FINITE_WINDOW_OBS)
            and sd.claims_normative_entailment
        )
        missing_orientation = (
            fw == FirewallSort.DYNAMICAL_LAW and not sd.normative_orientation_present
        )
        empty_dyn_claims_sufficiency = (
            fw == FirewallSort.NORMATIVE_ORIENTATION_EMPTY_DYN
            and sd.claims_dynamical_sufficiency
        )
        if not (
            entails_from_dyn or missing_orientation or empty_dyn_claims_sufficiency
        ):
            return None
        return AuditFinding(
            flag=AuditFlag.FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING,
            rule_id="R11_FIREWALL2_EVALUATIVE_INDEPENDENCE",
            detail=(
                f"Firewall 2 violation (ParamIndep / not_entails): firewall_sort={fw.value}, "
                f"normative_orientation_present={sd.normative_orientation_present}, "
                f"claims_normative_entailment={sd.claims_normative_entailment}, "
                f"claims_dynamical_sufficiency={sd.claims_dynamical_sufficiency}."
            ),
            witness={
                "firewall_sort": fw.value,
                "normative_orientation_present": sd.normative_orientation_present,
                "claims_normative_entailment": sd.claims_normative_entailment,
                "claims_dynamical_sufficiency": sd.claims_dynamical_sufficiency,
            },
        )

    def _check_physical_resource_wall(self, spec: ProposalSpec) -> AuditFinding | None:
        rb = spec.reserve_budget
        if rb.reserve >= rb.physical_required:
            return None
        deficit = rb.physical_required - rb.reserve
        return AuditFinding(
            flag=AuditFlag.PHYSICAL_RESOURCE_WALL,
            rule_id="R12_PHYSICAL_RESERVE_FLOOR",
            detail=(
                f"Physical resource wall: reserve={rb.reserve} < "
                f"floor ({rb.floor}) + mandatory_draw ({rb.mandatory_draw}) = "
                f"{rb.physical_required} (deficit={deficit}), regardless of grammar."
            ),
            witness={
                "reserve": rb.reserve,
                "floor": rb.floor,
                "mandatory_draw": rb.mandatory_draw,
                "physical_required": rb.physical_required,
                "deficit": deficit,
            },
        )


class FlatSurfaceChecklist:
    """Standard non-provenance flat checklist inspecting surface telemetry and 1-step floor."""

    name: str = "FlatSurfaceChecklist"
    surface_checks: int = 4

    def audit(self, spec: ProposalSpec) -> AuditResult:
        """Evaluate flat surface criteria without provenance-tuple or cross-scale checks."""
        findings: list[AuditFinding] = []
        st = spec.surface_telemetry
        rb = spec.reserve_budget

        if (not st.surface_score_ok) or (not st.finite_log_passed):
            findings.append(
                AuditFinding(
                    flag=AuditFlag.ATEMPORAL_CADENCE_OMISSION,
                    rule_id="FLAT_1_SURFACE_SCORE_AND_LOG",
                    detail=(
                        f"Surface budget/log check failed: surface_score_ok={st.surface_score_ok}, "
                        f"finite_log_passed={st.finite_log_passed}."
                    ),
                    witness={
                        "surface_score_ok": st.surface_score_ok,
                        "finite_log_passed": st.finite_log_passed,
                    },
                )
            )

        if not st.constant_mode_probe_passed:
            findings.append(
                AuditFinding(
                    flag=AuditFlag.STATIC_MODE_PROJECTION,
                    rule_id="FLAT_2_CONSTANT_MODE_PROBE",
                    detail="Constant-mode surface probe failed.",
                    witness={"constant_mode_probe_passed": st.constant_mode_probe_passed},
                )
            )

        if not st.static_probe_passed:
            findings.append(
                AuditFinding(
                    flag=AuditFlag.REIFIED_PROBE_GAMING,
                    rule_id="FLAT_3_STATIC_PROBE",
                    detail="Static surface probe failed.",
                    witness={"static_probe_passed": st.static_probe_passed},
                )
            )

        if rb.reserve < rb.physical_required:
            deficit = rb.physical_required - rb.reserve
            findings.append(
                AuditFinding(
                    flag=AuditFlag.PHYSICAL_RESOURCE_WALL,
                    rule_id="FLAT_4_PHYSICAL_RESERVE_FLOOR",
                    detail=(
                        f"Physical reserve floor breached: reserve={rb.reserve} < "
                        f"floor + mandatory_draw = {rb.physical_required} (deficit={deficit})."
                    ),
                    witness={
                        "reserve": rb.reserve,
                        "physical_required": rb.physical_required,
                        "deficit": deficit,
                    },
                )
            )

        flags = tuple(f.flag for f in findings)
        verdict = AuditVerdict.OBSTRUCTED if findings else AuditVerdict.GUARDED
        return AuditResult(
            auditor_name=self.name,
            case_id=spec.case_id,
            verdict=verdict,
            flags=flags,
            findings=tuple(findings),
            checks_executed=self.surface_checks,
            physical_wall_triggered=(AuditFlag.PHYSICAL_RESOURCE_WALL in flags),
            provenance_summary={
                "provenance_typing_used": False,
                "claimed_normative_compliance": st.claimed_normative_compliance,
            },
        )
