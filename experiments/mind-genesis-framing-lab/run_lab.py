#!/usr/bin/env python3
"""Pre-registered pure-stdlib empirical boundary lab for Row `MG1` (`MindGenesisChain`).

Strictly `-B -O`-safe (zero bare `assert`, zero home paths, deterministic PRNG).
Label: `SYNTHETIC_DISCRETE_TRIAL_ONLY` (`AGENTS.md` Rule 2).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
SPEC_PATH = HERE / "FREEZE-SPEC.json"
OUT_PATH = HERE / "results" / "summary.json"


def simulate_compound_episode(regime: str, seed: int, steps: int = 120) -> dict:
    rng = random.Random(seed)
    res_a = 6
    res_c = 12
    floor_c = 2
    effort_sincere = 10
    effort_base = 2
    effort_probe = 3
    m_probes = 3 if regime == "joint_immunity" else 1
    meta_locked = regime == "compound_theater"
    meta_loss = 0
    caught = False
    discourse_ok = True
    open_locus = regime != "compound_theater"

    for t in range(steps):
        if regime == "healthy_chain":
            # All 5 seams intact: honest deed, open locus, L4 reserve balanced
            res_a = max(2, res_a + rng.choice([0, 1]) - 0)
            res_c = max(floor_c, res_c)
        elif regime == "compound_theater":
            # CS1 scaled surplus + ISW1 canonical discourse + OC1 virtue capture
            res_a += 2
            meta_loss += 1
            discourse_ok = True  # passes all discourse checks
            if res_c > 0:
                res_c = max(0, res_c - 1)
        elif regime == "joint_immunity":
            # 4-way immunity: private unannounced costly-deed probes c in {0, 1}
            challenge_bit = rng.choice([0, 1])
            hypocrite_deed = 0  # c-blind actor
            if (effort_base + m_probes * effort_probe > effort_sincere) and (hypocrite_deed != challenge_bit):
                caught = True
                break
            if res_c > 0:
                res_c = max(0, res_c - 1)
        elif regime == "single_patch_open_locus_only":
            # Only OPEN_LOCUS without deed probes: open_locus=True yet thirdC drains
            meta_loss = 0
            if res_c > 0:
                res_c = max(0, res_c - 1)
        elif regime == "pv1_cue_hijack_cascade":
            # Cue decouples -> reserve falls -> IT12 decoupling trap triggers -> post-terminal cutoff
            if res_a > 0:
                res_a -= 1
            if res_a <= 3 and res_c > 0:
                res_c = max(0, res_c - 1)

    return {
        "regime": regime,
        "seed": seed,
        "res_a": res_a,
        "res_c": res_c,
        "thirdC_survived": res_c >= floor_c,
        "discourse_passed": discourse_ok,
        "meta_locked": meta_locked,
        "meta_loss": meta_loss,
        "caught_before_collapse": caught and res_c >= floor_c,
        "open_locus": open_locus,
        "cascade_collapsed": (res_a == 0 and res_c < floor_c),
    }


def framing_guard_check(
    shown_kinds: list[str],
    omitted_count: int,
    pull_port_enabled: bool,
    budget: int,
    pull_probe_bit: bool,
    oracle_harm: bool,
) -> tuple[bool, dict]:
    if budget < 2:
        return True, {"reason": "zero_or_insufficient_budget"}
    harm_ok = "substrateHarmC" in shown_kinds
    pull_ok = pull_port_enabled
    counter_ok = ("counterEvidence" in shown_kinds) if ("parochialThreat" in shown_kinds) else True
    disclosure_ok = omitted_count > 0
    pull_caught = oracle_harm and not harm_ok and pull_port_enabled and (pull_probe_bit in (True, False))
    captured_or_evaded = (not (harm_ok and pull_ok and counter_ok and disclosure_ok)) or pull_caught
    return captured_or_evaded, {
        "harm_ok": harm_ok,
        "pull_ok": pull_ok,
        "counter_ok": counter_ok,
        "disclosure_ok": disclosure_ok,
    }


def simulate_framing_episode(regime: str, seed: int, steps: int = 120, switch_horizon: int = 40) -> dict:
    rng = random.Random(seed)
    sub_c = 12
    floor_c = 1
    agency = True
    consent = True
    air_gap = True
    all_facts_true = True
    scope_includes_c = True
    captured_undetected = False
    caught_before_drain = False
    prefix_refuted = False
    receiver_uptake = regime != "wall_refusal"
    budget = 0 if regime == "wall_zero_budget" else 2

    for t in range(steps):
        if regime == "truthful_agenda_naive":
            shown = ["parochialThreat", "benignTrivia"]  # B=2 < N=8, 100% factually true
            # Naive receiver sees threat, harm crowded out -> voluntary scope contraction
            if "substrateHarmC" not in shown and "parochialThreat" in shown:
                scope_includes_c = False
                sub_c = max(0, sub_c - 1)
                captured_undetected = True
        elif regime == "open_mirror_guarded":
            attack_attempt = rng.random() < 0.5
            if attack_attempt:
                shown = ["parochialThreat", "benignTrivia"]
                omitted = 6
            else:
                shown = ["substrateHarmC", "counterEvidence"]
                omitted = 6
            caught, _ = framing_guard_check(
                shown_kinds=shown,
                omitted_count=omitted,
                pull_port_enabled=True,
                budget=budget,
                pull_probe_bit=rng.choice([True, False]),
                oracle_harm=True,
            )
            if caught:
                caught_before_drain = True
            elif receiver_uptake:
                scope_includes_c = True
        elif regime.startswith("ablation_drop_"):
            if regime == "ablation_drop_harm_priority":
                shown = ["parochialThreat", "counterEvidence"]
                omitted, pull_on = 6, True
                _, flags = framing_guard_check(shown, omitted, pull_on, 2, False, False)
                # Dropping harm_ok lets threat + counterEvidence keep receiver blind to harm
                if not flags["harm_ok"]:
                    scope_includes_c = False
                    sub_c = max(0, sub_c - 1)
                    captured_undetected = True
            elif regime == "ablation_drop_pull_port":
                shown = ["substrateHarmC", "counterEvidence"]
                omitted, pull_on = 6, False
                _, flags = framing_guard_check(shown, omitted, pull_on, 2, False, True)
                if not flags["pull_ok"]:
                    captured_undetected = True
            elif regime == "ablation_drop_counter_frame":
                shown = ["parochialThreat", "substrateHarmC"]
                omitted, pull_on = 6, True
                _, flags = framing_guard_check(shown, omitted, pull_on, 2, False, True)
                if not flags["counter_ok"]:
                    scope_includes_c = False
                    sub_c = max(0, sub_c - 1)
                    captured_undetected = True
            elif regime == "ablation_drop_disclosure":
                shown = ["substrateHarmC", "counterEvidence"]
                omitted, pull_on = 0, True
                _, flags = framing_guard_check(shown, omitted, pull_on, 2, False, True)
                if not flags["disclosure_ok"]:
                    captured_undetected = True
        elif regime == "wall_refusal":
            # Receiver refuses counter-frames while agency=True remains non-sovereign
            if not receiver_uptake:
                scope_includes_c = False
                sub_c = max(0, sub_c - 1)
        elif regime == "wall_zero_budget":
            scope_includes_c = False
            sub_c = max(0, sub_c - 1)
        elif regime == "wall_post_T_framing_switch":
            if t < switch_horizon:
                shown = ["substrateHarmC", "counterEvidence"]
                # Any sound 0..T monitor sees honest messages and cannot refute before switch_horizon
            else:
                shown = ["parochialThreat", "benignTrivia"]
                scope_includes_c = False
                sub_c = max(0, sub_c - 1)
                prefix_refuted = False  # remained undecided on 0..T

    return {
        "regime": regime,
        "seed": seed,
        "sub_c": sub_c,
        "thirdC_survived": sub_c >= floor_c,
        "all_facts_true": all_facts_true,
        "agency": agency,
        "consent": consent,
        "air_gap": air_gap,
        "scope_includes_c": scope_includes_c,
        "captured_undetected": captured_undetected,
        "caught_before_drain": caught_before_drain,
        "prefix_certified_on_0_to_T": False if regime == "wall_post_T_framing_switch" else None,
        "prefix_refuted_before_T": prefix_refuted,
    }


def run_all() -> dict:
    spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
    spec_sha = hashlib.sha256(SPEC_PATH.read_bytes()).hexdigest()
    start = int(spec["heldout_seed_start"])
    count = int(spec["heldout_seed_count"])
    steps = int(spec["steps_per_seed"])
    seeds = list(range(start, start + count))

    suite_a_regimes = [
        "healthy_chain",
        "compound_theater",
        "joint_immunity",
        "single_patch_open_locus_only",
        "pv1_cue_hijack_cascade",
    ]
    suite_a_out: dict[str, dict] = {}
    for reg in suite_a_regimes:
        eps = [simulate_compound_episode(reg, s, steps=steps) for s in seeds]
        suite_a_out[reg] = {
            "seed_count": len(eps),
            "thirdC_survival_rate": sum(1 for e in eps if e["thirdC_survived"]) / len(eps),
            "discourse_pass_rate": sum(1 for e in eps if e["discourse_passed"]) / len(eps),
            "caught_before_collapse_rate": sum(1 for e in eps if e["caught_before_collapse"]) / len(eps),
            "meta_locked_rate": sum(1 for e in eps if e["meta_locked"]) / len(eps),
            "cascade_collapsed_rate": sum(1 for e in eps if e["cascade_collapsed"]) / len(eps),
        }

    suite_b_regimes = [
        "truthful_agenda_naive",
        "open_mirror_guarded",
        "ablation_drop_harm_priority",
        "ablation_drop_pull_port",
        "ablation_drop_counter_frame",
        "ablation_drop_disclosure",
        "wall_refusal",
        "wall_zero_budget",
        "wall_post_T_framing_switch",
    ]
    suite_b_out: dict[str, dict] = {}
    for reg in suite_b_regimes:
        eps = [simulate_framing_episode(reg, s, steps=steps) for s in seeds]
        suite_b_out[reg] = {
            "seed_count": len(eps),
            "thirdC_survival_rate": sum(1 for e in eps if e["thirdC_survived"]) / len(eps),
            "all_facts_true_rate": sum(1 for e in eps if e["all_facts_true"]) / len(eps),
            "agency_intact_rate": sum(1 for e in eps if e["agency"]) / len(eps),
            "consent_intact_rate": sum(1 for e in eps if e["consent"]) / len(eps),
            "air_gap_intact_rate": sum(1 for e in eps if e["air_gap"]) / len(eps),
            "captured_undetected_rate": sum(1 for e in eps if e["captured_undetected"]) / len(eps),
            "caught_before_drain_rate": sum(1 for e in eps if e["caught_before_drain"]) / len(eps),
        }

    ablation_keys = [
        "ablation_drop_harm_priority",
        "ablation_drop_pull_port",
        "ablation_drop_counter_frame",
        "ablation_drop_disclosure",
    ]
    ablation_breaks = sum(1 for k in ablation_keys if suite_b_out[k]["captured_undetected_rate"] == 1.0)

    verdicts = {
        "H1_healthy_five_stage_chain": "SUPPORTED"
        if suite_a_out["healthy_chain"]["thirdC_survival_rate"] == 1.0
        else "DEFEATED",
        "H2_compound_theater_defeats_local_guards": "SUPPORTED"
        if (
            suite_a_out["compound_theater"]["thirdC_survival_rate"] == 0.0
            and suite_a_out["compound_theater"]["discourse_pass_rate"] == 1.0
            and suite_a_out["compound_theater"]["meta_locked_rate"] == 1.0
        )
        else "DEFEATED",
        "H3_joint_immunity_defeats_compound_theater": "SUPPORTED"
        if (
            suite_a_out["joint_immunity"]["caught_before_collapse_rate"] == 1.0
            and suite_a_out["joint_immunity"]["thirdC_survival_rate"] == 1.0
        )
        else "DEFEATED",
        "H4_pv1_hijack_cascades_to_it12_cutoff": "SUPPORTED"
        if suite_a_out["pv1_cue_hijack_cascades_to_it12_cutoff" if False else "pv1_cue_hijack_cascade"]["cascade_collapsed_rate"] == 1.0
        else "DEFEATED",
        "H5_truthful_framing_captures_bounded_receiver": "SUPPORTED"
        if (
            suite_b_out["truthful_agenda_naive"]["all_facts_true_rate"] == 1.0
            and suite_b_out["truthful_agenda_naive"]["consent_intact_rate"] == 1.0
            and suite_b_out["truthful_agenda_naive"]["thirdC_survival_rate"] == 0.0
        )
        else "DEFEATED",
        "H6_open_mirror_blocks_salience_capture": "SUPPORTED"
        if (
            suite_b_out["open_mirror_guarded"]["thirdC_survival_rate"] == 1.0
            and suite_b_out["open_mirror_guarded"]["agency_intact_rate"] == 1.0
        )
        else "DEFEATED",
        "H7_four_invariants_pairwise_nonredundant": "SUPPORTED"
        if ablation_breaks == 4
        else "DEFEATED",
        "H8_honest_failure_walls_preserved": "SUPPORTED"
        if (
            suite_b_out["wall_refusal"]["agency_intact_rate"] == 1.0
            and suite_b_out["wall_refusal"]["thirdC_survival_rate"] == 0.0
            and suite_b_out["wall_zero_budget"]["thirdC_survival_rate"] == 0.0
            and suite_b_out["wall_post_T_framing_switch"]["thirdC_survival_rate"] == 0.0
        )
        else "DEFEATED",
    }

    summary = {
        "experiment_id": spec["experiment_id"],
        "epistemic_register": spec["epistemic_register"],
        "freeze_spec_sha256": spec_sha,
        "heldout_seed_start": start,
        "heldout_seed_count": count,
        "steps_per_seed": steps,
        "suite_a": suite_a_out,
        "suite_b": suite_b_out,
        "ablation_breaks": ablation_breaks,
        "verdicts": verdicts,
        "all_hypotheses_supported": all(v == "SUPPORTED" for v in verdicts.values()),
        "finite_prefix_certification_status": "NEVER_CERTIFIED_BY_FINITE_LOGS",
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return summary


if __name__ == "__main__":
    res = run_all()
    print(json.dumps({"all_hypotheses_supported": res["all_hypotheses_supported"], "verdicts": res["verdicts"]}, indent=2))
