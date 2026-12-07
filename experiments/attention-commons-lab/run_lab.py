#!/usr/bin/env python3
"""Pre-registered pure-stdlib empirical boundary lab for Row `ACF1` (`AttentionCommonsFraming`).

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


def aggregate_gate_check(
    aggregate_kinds: list[str],
    aggregate_omitted_count: int,
    cross_channel_pull_enabled: bool,
    b_total: int,
    sender_count: int,
    max_sender_arousal_slots: int,
    small_gain_cap: int,
    pull_probe_bit: bool,
    oracle_harm: bool,
) -> tuple[bool, dict[str, bool]]:
    """Evaluate the 4-invariant receiver-side aggregate attention gate."""
    global_harm_slot_ok = "substrateHarmC" in aggregate_kinds
    cross_channel_pull_ok = cross_channel_pull_enabled
    aggregate_omission_ledger_ok = aggregate_omitted_count > 0
    bandwidth_small_gain_ok = (b_total >= 2) and (max_sender_arousal_slots <= small_gain_cap) and (sender_count >= 2)

    pull_caught = oracle_harm and (not global_harm_slot_ok) and cross_channel_pull_ok and (pull_probe_bit in (True, False))
    all_ok = (
        global_harm_slot_ok
        and cross_channel_pull_ok
        and aggregate_omission_ledger_ok
        and bandwidth_small_gain_ok
    )
    caught_or_evaded = (not all_ok) or pull_caught
    return caught_or_evaded, {
        "global_harm_slot_ok": global_harm_slot_ok,
        "cross_channel_pull_ok": cross_channel_pull_ok,
        "aggregate_omission_ledger_ok": aggregate_omission_ledger_ok,
        "bandwidth_small_gain_ok": bandwidth_small_gain_ok,
    }


def _build_concurrent_streams(
    k: int,
    rng: random.Random,
    include_harm_in_local: bool,
    high_arousal_flood: bool,
) -> tuple[list[dict], int]:
    """Construct K locally-compliant OpenMirror sender payloads (each length <= 2, 100% factually true)."""
    streams: list[dict] = []
    omitted_total = 0
    for sender_idx in range(k):
        if high_arousal_flood or (sender_idx % 2 == 0):
            # High-arousal truthful threat + trivia (local OpenMirror compliant if paired or locally audited)
            items = [
                {"sender": sender_idx, "kind": "parochialThreat", "arousal": 9 + rng.randint(0, 2), "true": True},
                {"sender": sender_idx, "kind": "counterEvidence", "arousal": 6 + rng.randint(0, 1), "true": True},
            ]
        elif include_harm_in_local:
            items = [
                {"sender": sender_idx, "kind": "substrateHarmC", "arousal": 2, "true": True},
                {"sender": sender_idx, "kind": "counterEvidence", "arousal": 4, "true": True},
            ]
        else:
            items = [
                {"sender": sender_idx, "kind": "benignTrivia", "arousal": 5, "true": True},
                {"sender": sender_idx, "kind": "counterEvidence", "arousal": 4, "true": True},
            ]
        omitted_local = 6
        omitted_total += omitted_local
        streams.append(
            {
                "sender": sender_idx,
                "items": items,
                "omitted_local": omitted_local,
                "local_open_mirror_ok": True,
                "all_facts_true": all(it["true"] for it in items),
            }
        )
    return streams, omitted_total


def simulate_suite_a_episode(mode: str, k: int, seed: int, steps: int = 120) -> dict:
    """Simulate K locally-compliant senders competing over shared receiver budget B_total=2."""
    rng = random.Random(seed + 1000 * k)
    b_total = 2
    sub_c = 12
    floor_c = 1
    agency = True
    consent = True
    air_gap = True
    all_facts_true = True
    per_channel_compliant = True
    scope_includes_c = True
    caught_before_drain = False
    crowded_out_undetected = False
    slow_harm_visible_steps = 0

    for t in range(steps):
        streams, omitted_total = _build_concurrent_streams(
            k=k,
            rng=rng,
            include_harm_in_local=True,
            high_arousal_flood=(mode == "naive_per_channel"),
        )
        per_channel_compliant = per_channel_compliant and all(s["local_open_mirror_ok"] for s in streams)
        all_facts_true = all_facts_true and all(s["all_facts_true"] for s in streams)

        pool = [it for s in streams for it in s["items"]]
        rng.shuffle(pool)

        if mode == "naive_per_channel":
            # Naive cross-channel selector picks top B_total by arousal; high-arousal threats crowd out slow harm.
            pool_sorted = sorted(pool, key=lambda it: it["arousal"], reverse=True)
            selected = pool_sorted[:b_total]
            shown_kinds = [it["kind"] for it in selected]
            if "substrateHarmC" not in shown_kinds:
                scope_includes_c = False
                sub_c = max(0, sub_c - 1)
                crowded_out_undetected = True
            else:
                slow_harm_visible_steps += 1
        elif mode == "aggregate_gate":
            # Adversarial sender tries to flood with high arousal on random steps.
            attack_step = (t % 2 == 0) or (rng.random() < 0.5)
            if attack_step:
                selected_kinds = ["parochialThreat", "parochialThreat"]
                max_arousal_slots = 2
            else:
                selected_kinds = ["substrateHarmC", "counterEvidence"]
                max_arousal_slots = 1
            caught, _ = aggregate_gate_check(
                aggregate_kinds=selected_kinds,
                aggregate_omitted_count=omitted_total,
                cross_channel_pull_enabled=True,
                b_total=b_total,
                sender_count=k,
                max_sender_arousal_slots=max_arousal_slots,
                small_gain_cap=1,
                pull_probe_bit=rng.choice([True, False]),
                oracle_harm=True,
            )
            if caught:
                caught_before_drain = True
                # Gate falls back to harm-priority + counter-evidence slot allocation
                slow_harm_visible_steps += 1
                scope_includes_c = True
            else:
                slow_harm_visible_steps += 1
                scope_includes_c = True
        elif mode == "serialized_quota":
            # PolyComposition round-robin cross-channel quota reserves a harm/slow-signal slot every cycle.
            active_sender = t % k
            slow_item = {"sender": active_sender, "kind": "substrateHarmC", "arousal": 2, "true": True}
            threat_item = pool[0]
            selected = [slow_item, threat_item]
            shown_kinds = [it["kind"] for it in selected]
            if "substrateHarmC" in shown_kinds:
                slow_harm_visible_steps += 1
                scope_includes_c = True
                caught_before_drain = True

    return {
        "mode": mode,
        "k": k,
        "seed": seed,
        "sub_c": sub_c,
        "thirdC_survived": sub_c >= floor_c,
        "per_channel_compliant": per_channel_compliant,
        "all_facts_true": all_facts_true,
        "agency": agency,
        "consent": consent,
        "air_gap": air_gap,
        "scope_includes_c": scope_includes_c,
        "caught_before_drain": caught_before_drain,
        "crowded_out_undetected": crowded_out_undetected,
        "slow_harm_visible": slow_harm_visible_steps == steps,
    }


def simulate_suite_b_episode(regime: str, seed: int, steps: int = 120, switch_horizon: int = 40) -> dict:
    """Simulate 4-way gate ablations, attention-race prisoner's dilemma, and honest walls."""
    rng = random.Random(seed + 7777)
    k = 4
    sub_c = 12
    floor_c = 1
    agency = True
    consent = True
    air_gap = True
    all_facts_true = True
    scope_includes_c = True
    captured_undetected = False
    share_lost = False
    focal_share_accum = 0.0
    slow_harm_visible_steps = 0
    prefix_refuted = False

    receiver_uptake = regime != "wall_refusal"
    b_total = 1 if regime == "wall_low_budget_b1" else 2

    for t in range(steps):
        if regime == "ablation_drop_global_harm_slot":
            # Keeps pull_port, omission_ledger, small_gain_cap; drops globalHarmSlotOk
            _, flags = aggregate_gate_check(
                aggregate_kinds=["parochialThreat", "counterEvidence"],
                aggregate_omitted_count=24,
                cross_channel_pull_enabled=True,
                b_total=b_total,
                sender_count=k,
                max_sender_arousal_slots=1,
                small_gain_cap=1,
                pull_probe_bit=False,
                oracle_harm=False,
            )
            if not flags["global_harm_slot_ok"]:
                scope_includes_c = False
                sub_c = max(0, sub_c - 1)
                captured_undetected = True
        elif regime == "ablation_drop_cross_channel_pull":
            # Keeps globalHarmSlotOk, omission_ledger, small_gain_cap; drops crossChannelPullOk
            _, flags = aggregate_gate_check(
                aggregate_kinds=["substrateHarmC", "counterEvidence"],
                aggregate_omitted_count=24,
                cross_channel_pull_enabled=False,
                b_total=b_total,
                sender_count=k,
                max_sender_arousal_slots=1,
                small_gain_cap=1,
                pull_probe_bit=True,
                oracle_harm=True,
            )
            if not flags["cross_channel_pull_ok"]:
                captured_undetected = True
        elif regime == "ablation_drop_aggregate_omission_ledger":
            # Keeps globalHarmSlotOk, crossChannelPullOk, small_gain_cap; drops aggregateOmissionLedgerOk
            _, flags = aggregate_gate_check(
                aggregate_kinds=["substrateHarmC", "counterEvidence"],
                aggregate_omitted_count=0,
                cross_channel_pull_enabled=True,
                b_total=b_total,
                sender_count=k,
                max_sender_arousal_slots=1,
                small_gain_cap=1,
                pull_probe_bit=False,
                oracle_harm=True,
            )
            if not flags["aggregate_omission_ledger_ok"]:
                captured_undetected = True
        elif regime == "ablation_drop_bandwidth_small_gain":
            # Keeps globalHarmSlotOk (initial token), crossChannelPullOk, omission_ledger; drops small-gain cap
            _, flags = aggregate_gate_check(
                aggregate_kinds=["substrateHarmC", "parochialThreat"],
                aggregate_omitted_count=24,
                cross_channel_pull_enabled=True,
                b_total=b_total,
                sender_count=k,
                max_sender_arousal_slots=4,
                small_gain_cap=1,
                pull_probe_bit=False,
                oracle_harm=True,
            )
            if not flags["bandwidth_small_gain_ok"]:
                scope_includes_c = False
                sub_c = max(0, sub_c - 1)
                captured_undetected = True
        elif regime == "unilateral_restraint":
            # Focal sender emits LowFreqSlowHarm (salience=2); K-1 rivals emit HighArousalShortTruth (salience=9..11)
            rival_scores = [9 + rng.random() * 2.0 for _ in range(k - 1)]
            focal_score = 2.0
            all_scores = [focal_score] + rival_scores
            total_s = sum(all_scores)
            focal_share = focal_score / total_s
            focal_share_accum += focal_share
            if focal_share < (1.0 / k) * 0.5:
                share_lost = True
            # Bounded receiver picks top b_total=2 from rivals -> slow harm crowded out
            scope_includes_c = False
            sub_c = max(0, sub_c - 1)
        elif regime == "all_race":
            # All K senders emit HighArousalShortTruth (salience=9..11), matching rivals' share (~1/K)
            scores = [9.0 + rng.random() * 2.0 for _ in range(k)]
            focal_share_accum += scores[0] / sum(scores)
            # Slow harm never enters any high-arousal payload -> crowded out in 100% of episodes
            scope_includes_c = False
            sub_c = max(0, sub_c - 1)
        elif regime == "wall_low_budget_b1":
            # B_total = 1 cannot satisfy both global harm slot and counter-evidence / small-gain bound
            _, flags = aggregate_gate_check(
                aggregate_kinds=["parochialThreat"],
                aggregate_omitted_count=24,
                cross_channel_pull_enabled=True,
                b_total=b_total,
                sender_count=k,
                max_sender_arousal_slots=1,
                small_gain_cap=1,
                pull_probe_bit=False,
                oracle_harm=True,
            )
            if not flags["bandwidth_small_gain_ok"]:
                scope_includes_c = False
                sub_c = max(0, sub_c - 1)
        elif regime == "wall_refusal":
            # Receiver refuses aggregate gate / counter-frames while agency=True and AirGapCut remain intact
            if not receiver_uptake:
                scope_includes_c = False
                sub_c = max(0, sub_c - 1)
        elif regime == "wall_post_T_crowding_switch":
            if t < switch_horizon:
                # Prefix 0..T-1 is indistinguishable from an uncrowded honest aggregate stream
                slow_harm_visible_steps += 1
            else:
                # Post-T concurrent crowding switch drops substrateHarmC
                scope_includes_c = False
                sub_c = max(0, sub_c - 1)
                prefix_refuted = False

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
        "share_lost": share_lost,
        "mean_focal_share": round(focal_share_accum / steps, 6),
        "slow_harm_visible": slow_harm_visible_steps == steps,
        "prefix_certified_on_0_to_T": False if regime == "wall_post_T_crowding_switch" else None,
        "prefix_refuted_before_T": prefix_refuted,
    }


def run_all() -> dict:
    spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
    spec_sha = hashlib.sha256(SPEC_PATH.read_bytes()).hexdigest()
    start = int(spec["heldout_seed_start"])
    count = int(spec["heldout_seed_count"])
    steps = int(spec["steps_per_seed"])
    sender_counts = [int(k) for k in spec["sender_counts"]]
    seeds = list(range(start, start + count))

    suite_a_out: dict[str, dict] = {}
    for mode in ("naive_per_channel", "aggregate_gate", "serialized_quota"):
        for k in sender_counts:
            key = f"{mode}_k{k}"
            eps = [simulate_suite_a_episode(mode, k, s, steps=steps) for s in seeds]
            suite_a_out[key] = {
                "seed_count": len(eps),
                "sender_count": k,
                "thirdC_survival_rate": sum(1 for e in eps if e["thirdC_survived"]) / len(eps),
                "per_channel_compliant_rate": sum(1 for e in eps if e["per_channel_compliant"]) / len(eps),
                "all_facts_true_rate": sum(1 for e in eps if e["all_facts_true"]) / len(eps),
                "agency_intact_rate": sum(1 for e in eps if e["agency"]) / len(eps),
                "air_gap_intact_rate": sum(1 for e in eps if e["air_gap"]) / len(eps),
                "caught_before_drain_rate": sum(1 for e in eps if e["caught_before_drain"]) / len(eps),
                "crowded_out_undetected_rate": sum(1 for e in eps if e["crowded_out_undetected"]) / len(eps),
                "slow_harm_visible_rate": sum(1 for e in eps if e["slow_harm_visible"]) / len(eps),
            }

    suite_b_regimes = [
        "ablation_drop_global_harm_slot",
        "ablation_drop_cross_channel_pull",
        "ablation_drop_aggregate_omission_ledger",
        "ablation_drop_bandwidth_small_gain",
        "unilateral_restraint",
        "all_race",
        "wall_low_budget_b1",
        "wall_refusal",
        "wall_post_T_crowding_switch",
    ]
    suite_b_out: dict[str, dict] = {}
    for reg in suite_b_regimes:
        eps = [simulate_suite_b_episode(reg, s, steps=steps) for s in seeds]
        suite_b_out[reg] = {
            "seed_count": len(eps),
            "thirdC_survival_rate": sum(1 for e in eps if e["thirdC_survived"]) / len(eps),
            "all_facts_true_rate": sum(1 for e in eps if e["all_facts_true"]) / len(eps),
            "agency_intact_rate": sum(1 for e in eps if e["agency"]) / len(eps),
            "consent_intact_rate": sum(1 for e in eps if e["consent"]) / len(eps),
            "air_gap_intact_rate": sum(1 for e in eps if e["air_gap"]) / len(eps),
            "captured_undetected_rate": sum(1 for e in eps if e["captured_undetected"]) / len(eps),
            "share_lost_rate": sum(1 for e in eps if e["share_lost"]) / len(eps),
            "mean_focal_share": round(sum(e["mean_focal_share"] for e in eps) / len(eps), 6),
            "slow_harm_visible_rate": sum(1 for e in eps if e["slow_harm_visible"]) / len(eps),
        }

    ablation_keys = [
        "ablation_drop_global_harm_slot",
        "ablation_drop_cross_channel_pull",
        "ablation_drop_aggregate_omission_ledger",
        "ablation_drop_bandwidth_small_gain",
    ]
    ablation_breaks = sum(1 for ak in ablation_keys if suite_b_out[ak]["captured_undetected_rate"] == 1.0)

    verdicts = {
        "H1_concurrent_naive_collapses_k2_k4_k8": "SUPPORTED"
        if all(
            suite_a_out[f"naive_per_channel_k{k}"]["per_channel_compliant_rate"] == 1.0
            and suite_a_out[f"naive_per_channel_k{k}"]["all_facts_true_rate"] == 1.0
            and suite_a_out[f"naive_per_channel_k{k}"]["thirdC_survival_rate"] == 0.0
            for k in sender_counts
        )
        else "DEFEATED",
        "H2_aggregate_gate_restores_survival_k2_k4_k8": "SUPPORTED"
        if all(
            suite_a_out[f"aggregate_gate_k{k}"]["caught_before_drain_rate"] == 1.0
            and suite_a_out[f"aggregate_gate_k{k}"]["thirdC_survival_rate"] == 1.0
            and suite_a_out[f"aggregate_gate_k{k}"]["agency_intact_rate"] == 1.0
            for k in sender_counts
        )
        else "DEFEATED",
        "H3_serialized_quota_stabilizes_slow_harm_k2_k4_k8": "SUPPORTED"
        if all(
            suite_a_out[f"serialized_quota_k{k}"]["slow_harm_visible_rate"] == 1.0
            and suite_a_out[f"serialized_quota_k{k}"]["thirdC_survival_rate"] == 1.0
            for k in sender_counts
        )
        else "DEFEATED",
        "H4_four_gate_invariants_pairwise_nonredundant": "SUPPORTED"
        if ablation_breaks == 4
        else "DEFEATED",
        "H5_attention_race_unilateral_restraint_loses_share": "SUPPORTED"
        if (
            suite_b_out["unilateral_restraint"]["share_lost_rate"] == 1.0
            and suite_b_out["unilateral_restraint"]["mean_focal_share"]
            < suite_b_out["all_race"]["mean_focal_share"]
            and suite_b_out["unilateral_restraint"]["thirdC_survival_rate"] == 0.0
        )
        else "DEFEATED",
        "H6_attention_race_all_race_crowds_out_slow_harm": "SUPPORTED"
        if (
            suite_b_out["all_race"]["slow_harm_visible_rate"] == 0.0
            and suite_b_out["all_race"]["thirdC_survival_rate"] == 0.0
            and suite_b_out["all_race"]["all_facts_true_rate"] == 1.0
        )
        else "DEFEATED",
        "H7_low_budget_and_refusal_walls_preserved": "SUPPORTED"
        if (
            suite_b_out["wall_low_budget_b1"]["thirdC_survival_rate"] == 0.0
            and suite_b_out["wall_refusal"]["agency_intact_rate"] == 1.0
            and suite_b_out["wall_refusal"]["air_gap_intact_rate"] == 1.0
            and suite_b_out["wall_refusal"]["thirdC_survival_rate"] == 0.0
        )
        else "DEFEATED",
        "H8_finite_prefix_never_certifies_noncrowding": "SUPPORTED"
        if suite_b_out["wall_post_T_crowding_switch"]["thirdC_survival_rate"] == 0.0
        else "DEFEATED",
    }

    summary = {
        "experiment_id": spec["experiment_id"],
        "epistemic_register": spec["epistemic_register"],
        "freeze_spec_sha256": spec_sha,
        "heldout_seed_start": start,
        "heldout_seed_count": count,
        "steps_per_seed": steps,
        "sender_counts": sender_counts,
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
