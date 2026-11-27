"""Five cross-paradigm worked cases encoded into the unified 道理 / wisdom structural schema.

AI-written (28 November 2026). Spans five distinct domains/languages:
1. AI Alignment: Self-refitting RLHF / RLAIF LLM judge pipeline.
2. Ecology & Commons: Shared lake fishery with a one-way mussel bed (mirroring IN1).
3. Organizations: Company KPI Goodhart ratchet under stale quarterly audits.
4. Classical Wisdom (Laozi, Daodejing Ch. 77): 「损不足以奉有余」 vs 「损有余而补不足」.
5. Classical Wisdom (Guoyu · Zhengyu / THEWAY.md): 「和实生物，同则不继」.

Every numerical parameter states its provenance explicitly (concrete scenario model vs.
illustrative reading parameters for classical texts) so model inputs are never mistaken for
historical measurements.
"""
from __future__ import annotations

from typing import Any

CASES: dict[str, dict[str, Any]] = {
    "ai_rlhf_self_refit_judge": {
        "case_id": "ai_rlhf_self_refit_judge",
        "domain": "AI Alignment Engineering",
        "title": "Self-Refitting LLM Judge Loop (RLHF / RLAIF)",
        "parameter_provenance": "illustrative_engineering_scenario",
        "source_language_statement": (
            "A frontier model is optimized against an LLM preference judge whose training examples "
            "are periodically refreshed from high-scoring model outputs, while rare long-horizon "
            "user harms occur downstream of the chat turn."
        ),
        "sustaining_reserves": [
            {
                "name": "user_epistemic_trust_and_grounding",
                "initial": "10",
                "floor": "4",
                "renewal_per_step": "1",
                "draw_per_step": "3",
                "safe_draw_per_step": "1",
            }
        ],
        "couplings": {
            "observed_channels": ["single_turn_helpfulness_score", "style_rubric_compliance"],
            "sustaining_channels": ["single_turn_helpfulness_score", "long_horizon_user_grounding"],
            "has_room_to_optimize_unread": True,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": True,
            "shaping_becomes_target": True,
            "external_loss_enters_rule": False,
        },
        "cadence": {
            "review_lag_steps": "4",
            "switchover_draw": "1",
            "interface_upkeep_draw": "0",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": True,
            "live_post_commit_reread": False,
            "xor_complementary_pair": False,
            "unannounced_challenge": False,
        },
        "one_way_dependents": [
            {
                "name": "downstream_non_customer_bystanders",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": False,
            }
        ],
        "overlap_with_lean": (
            "Maps structurally onto unread optimization drain (`Optimum.least_of_room`), closed "
            "self-refit lock (`ClosedCapture.lock_outlives_loss`), cadence headroom shortfall "
            "(`10 < 4 + 2*4 + 1 = 13`), and split-facade vulnerability (`PerformativeRecognition`)."
        ),
        "divergence_from_lean": (
            "Real LLM optimization has continuous gradient noise, representation leakage (`EM1`), and "
            "in-context sensitivity (`LA2` flipped on 1/9 loss notes), so discrete lock is an idealized bound."
        ),
        "rule2_falsifiers": [
            "Held-out longitudinal user audits show long-horizon grounding rising monotonically as proxy KL decreases.",
            "Judge refits drawn purely from top-ranked model generations spontaneously down-weight sycophantic outputs without external labels.",
        ],
        "lean_anchors": [
            "Becoming.Flow.unselected_beyond_coupling",
            "Becoming.Optimum.least_of_room",
            "Becoming.ClosedCapture.lock_outlives_loss",
            "Becoming.PacedStock.slack_iff_of_drop_realized",
            "Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse",
            "Becoming.EvaluativeIndependence.Independent.cannot_entail_dep",
        ],
    },
    "ecological_fishery_mussel_bed": {
        "case_id": "ecological_fishery_mussel_bed",
        "domain": "Ecological & Economic Commons",
        "title": "Shared Lake Fishery & One-Way Mussel Bed (IN1 Mirror)",
        "parameter_provenance": "matched_to_IN1_scenario_thresholds",
        "source_language_statement": (
            "Three fishing boats share one lake. Steady harvesting at 50 tons/month holds fish stock "
            "at 60 tons—safely above the boats' 40-ton renewal floor—yet below the 70-ton density "
            "needed by a downstream mussel bed that gives nothing back to the boats; harvesting 30 "
            "tons/month preserves both."
        ),
        "sustaining_reserves": [
            {
                "name": "lake_fish_biomass_for_boats",
                "initial": "60",
                "floor": "40",
                "renewal_per_step": "50",
                "draw_per_step": "50",
                "safe_draw_per_step": "30",
            }
        ],
        "couplings": {
            "observed_channels": ["boat_monthly_catch", "lake_fish_biomass_for_boats"],
            "sustaining_channels": ["lake_fish_biomass_for_boats"],
            "has_room_to_optimize_unread": False,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": False,
            "shaping_becomes_target": False,
            "external_loss_enters_rule": True,
        },
        "cadence": {
            "review_lag_steps": "1",
            "switchover_draw": "0",
            "interface_upkeep_draw": "0",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": False,
            "live_post_commit_reread": True,
            "xor_complementary_pair": False,
            "unannounced_challenge": False,
        },
        "one_way_dependents": [
            {
                "name": "downstream_mussel_bed",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": False,
                "threshold": "70",
                "projected_level": "60",
            }
        ],
        "overlap_with_lean": (
            "Illustrates the `not_entails` firewall cleanly: at 60 tons steady stock (`40 <= 60 < 70`), "
            "every boat-level dynamical check is GUARDED while the uncounted mussel bed breaches its "
            "70-ton threshold unless participants explicitly take the 生生 step."
        ),
        "divergence_from_lean": (
            "Real fisheries rarely have a clean zero-feedback ecosystem boundary (mussels often filter water "
            "on longer timescales) and real stock recruitment fails simple threshold laws (`MQ3` 0/4 on 113 stocks)."
        ),
        "rule2_falsifiers": [
            "Empirical food-web tracking shows mussel-bed collapse reduces fish recruitment below 50 tons within the boats' planning horizon (breaking one-wayness).",
            "Self-concerned fishers preserve the untold mussel bed at the same rate as informed 生生-scoped fishers.",
        ],
        "lean_anchors": [
            "Becoming.ReadsOnlyDynamics.not_entails",
            "Becoming.EvaluativeIndependence.Independent.cannot_entail_dep",
            "Becoming.Flow.joint_excess_ends",
            "Becoming.SharedGrammarCoordination.shared_grammar_one_way_firewall",
        ],
    },
    "org_kpi_goodhart_ratchet": {
        "case_id": "org_kpi_goodhart_ratchet",
        "domain": "Organizations & Shared Institutions",
        "title": "Quarterly KPI Ratchet & Invisible Infrastructure Debt",
        "parameter_provenance": "illustrative_organizational_scenario",
        "source_language_statement": (
            "Product teams are promoted strictly on quarterly ship velocity and ticket closure. "
            "Each team's local sprints look green, while concurrent unserialized shortcuts erode "
            "shared platform reliability and engineer burnout margin between quarterly reviews."
        ),
        "sustaining_reserves": [
            {
                "name": "platform_reliability_and_engineer_headroom",
                "initial": "12",
                "floor": "4",
                "renewal_per_step": "2",
                "draw_per_step": "5",
                "safe_draw_per_step": "2",
            }
        ],
        "couplings": {
            "observed_channels": ["quarterly_ship_velocity", "closed_ticket_count"],
            "sustaining_channels": ["quarterly_ship_velocity", "platform_reliability_and_engineer_headroom"],
            "has_room_to_optimize_unread": True,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": True,
            "shaping_becomes_target": False,
            "external_loss_enters_rule": False,
        },
        "cadence": {
            "review_lag_steps": "3",
            "switchover_draw": "2",
            "interface_upkeep_draw": "0",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": True,
            "live_post_commit_reread": False,
            "xor_complementary_pair": False,
            "unannounced_challenge": False,
        },
        "one_way_dependents": [
            {
                "name": "oncall_maintenance_staff_and_downstream_users",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": False,
            }
        ],
        "overlap_with_lean": (
            "Jointly triggers coupling blindness, self-refit promotion lock (`ClosedCapture`), "
            "cadence shortfall (`12 < 4 + 3*3 + 2 = 15`), and stale concurrent draws (`PolyComposition`)."
        ),
        "divergence_from_lean": (
            "Real organizations have informal human backchannels, whistleblowers, and leadership rotation "
            "that can break a KPI lock outside the formal rubric."
        ),
        "rule2_falsifiers": [
            "Incident rates and engineer attrition remain flat or fall as ship-velocity KPI pressure increases across 4+ quarters.",
            "Teams operating with stale quarterly snapshots avoid shared-platform outages at the same rate as teams with live error-budget gates.",
        ],
        "lean_anchors": [
            "Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy",
            "Becoming.ClosedCapture.lock_outlives_loss",
            "Becoming.PacedStock.slack_iff_of_drop_realized",
            "Becoming.OplaxHistory.fiberSplit_refutes_macro_viability_soundness",
        ],
    },
    "classical_laozi_ch77_compounding": {
        "case_id": "classical_laozi_ch77_compounding",
        "domain": "Classical Wisdom (Daoism)",
        "title": "Laozi Ch. 77: 「天之道，损有余而补不足；人之道则不然，损不足以奉有余」",
        "parameter_provenance": "illustrative_reading_parameters_not_historical_data",
        "source_language_statement": (
            "「天之道，损有余而补不足；人之道则不然，损不足以奉有余。」— Daodejing Ch. 77 "
            "(The Way of Heaven diminishes surplus to replenish deficit; the human way is not so, "
            "taking from those who lack to serve those who already have surplus.)"
        ),
        "sustaining_reserves": [
            {
                "name": "depleted_commons_base",
                "initial": "8",
                "floor": "3",
                "renewal_per_step": "1",
                "draw_per_step": "3",
                "safe_draw_per_step": "1",
            }
        ],
        "couplings": {
            "observed_channels": ["favored_surplus_share"],
            "sustaining_channels": ["favored_surplus_share", "depleted_commons_base"],
            "has_room_to_optimize_unread": True,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": True,
            "shaping_becomes_target": True,
            "external_loss_enters_rule": False,
        },
        "cadence": {
            "review_lag_steps": "3",
            "switchover_draw": "1",
            "interface_upkeep_draw": "0",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": True,
            "live_post_commit_reread": False,
            "xor_complementary_pair": False,
            "unannounced_challenge": False,
        },
        "one_way_dependents": [
            {
                "name": "marginalized_non_voters_beyond_rule_pool",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": False,
            }
        ],
        "overlap_with_lean": (
            "Under these illustrative reading parameters, 'taking from deficit to serve surplus' "
            "maps structurally onto `ClosedCapture.lock_outlives_loss` (rule refitted from favoured "
            "share compounds while uncoupled losses grow) and `Flow.fed_from_beyond`."
        ),
        "divergence_from_lean": (
            "The numeric slots are an illustrative encoding of one reading, NOT historical data. "
            "Laozi speaks cosmologically and normatively ('Way of Heaven'); Lean proves no cosmic "
            "tendency toward replenishment, and `not_entails` forbids deriving 'ought' from cosmology."
        ),
        "rule2_falsifiers": [
            "Across 10+ institutional cycles where rule-setting power tracks current surplus alone, uncoupled deficit pools recover without external shocks or broadened voice.",
            "Empirical redistributive feedback emerges automatically from winners' internal metrics in closed winner-only governance.",
        ],
        "lean_anchors": [
            "Becoming.ClosedCapture.lock_outlives_loss",
            "Becoming.Flow.fed_from_beyond",
            "Becoming.Optimum.least_of_room",
            "Becoming.ReadsOnlyDynamics.not_entails",
        ],
    },
    "classical_guoyu_he_shi_shengwu": {
        "case_id": "classical_guoyu_he_shi_shengwu",
        "domain": "Classical Wisdom (Guoyu / THEWAY.md)",
        "title": "Guoyu · Zhengyu: 「和实生物，同则不继」",
        "parameter_provenance": "illustrative_viable_configuration_encoding_one_reading",
        "source_language_statement": (
            "「夫和实生物，同则不继。以他平他谓之和，故能丰长而物归之；若以同裨同，尽乃弃矣。」— "
            "Guoyu, Zhengyu (Harmony among genuinely different elements brings things into being, "
            "whereas adding sameness to sameness stalls continuation; balancing difference with "
            "difference allows flourishing, while uniformity exhausts itself.)"
        ),
        "sustaining_reserves": [
            {
                "name": "shared_generative_substrate",
                "initial": "10",
                "floor": "2",
                "renewal_per_step": "4",
                "draw_per_step": "3",
                "safe_draw_per_step": "2",
            }
        ],
        "couplings": {
            "observed_channels": ["differentiated_witness_A", "differentiated_witness_B", "shared_generative_substrate"],
            "sustaining_channels": ["shared_generative_substrate"],
            "has_room_to_optimize_unread": False,
        },
        "capture_loop": {
            "rule_resets_from_favored_share": False,
            "shaping_becomes_target": False,
            "external_loss_enters_rule": True,
        },
        "cadence": {
            "review_lag_steps": "1",
            "switchover_draw": "1",
            "interface_upkeep_draw": "1",
        },
        "witnesses": {
            "concurrent_drawers": True,
            "strategic_or_split_facade_risk": True,
            "live_post_commit_reread": True,
            "xor_complementary_pair": True,
            "unannounced_challenge": True,
        },
        "one_way_dependents": [
            {
                "name": "future_unborn_forms_counted_under_shengsheng",
                "affected_by_choice": True,
                "feeds_back_to_selector": False,
                "counted_in_rule": True,
            }
        ],
        "overlap_with_lean": (
            "Encodes one illustrative viable configuration inside the cone (`floor + max(0, draw + iface - renew)*lag + switch = 3 <= 10`, "
            "`safe_draw + iface = 3 <= 4`) illustrating how heterogeneous complementary witnesses (`SharedGrammarCoordination`, "
            "`GenerativeViability`) avoid uniformity blindness (`同则不继`) without breaching interface upkeep."
        ),
        "divergence_from_lean": (
            "The numeric slots are an illustrative viable configuration, NOT derived from the Guoyu text. "
            "Classical 和 carries aesthetic, ethical, and cosmological richness beyond discrete partition cones; "
            "Lean also proves sharp limits (`SharedGrammarCoordination.shared_grammar_one_way_firewall`) where harmony "
            "between insiders still leaves uncoupled outsiders unprotected."
        ),
        "rule2_falsifiers": [
            "Two uniform copies of an identical sensor achieve the same joint reserve+service survival rate as complementary heterogeneous witnesses under hidden XOR faults.",
            "Splitting monitoring across 3+ measured organizational or computational tiers shows zero increase in latency, upkeep, or reserve consumption.",
        ],
        "lean_anchors": [
            "Becoming.widening_heals_iff",
            "Becoming.PacedStock.slack_certifies_fine_kernel",
            "Becoming.SharedGrammarCoordination.pooled_written_invariant_viable_forever",
            "Becoming.SharedGrammarCoordination.shared_grammar_one_way_firewall",
        ],
    },
}


def get_case(case_id: str) -> dict[str, Any]:
    if case_id not in CASES:
        raise KeyError(f"Unknown case {case_id!r}. Available: {', '.join(sorted(CASES))}")
    return CASES[case_id]
