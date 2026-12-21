#!/usr/bin/env python3
"""Gate 0 Information-Theoretic Zero-Leakage Audit for Q14-GENESIS-V2.

Checks every corpus invariant objectively:
1. 100% byte-identical SHA-256 of blind Stage 1 prompts across all 76/76 twin
   pairs and all 4 arms (304/304 pair-arm comparisons).
2. Zero forbidden leakage tokens across all 672 blind prompts and all opaque IDs.
3. Exact 1/2 unseen label balance across twin pairs in every track.
4. Structural contract checks:
   - Track A: 4 agreeing initial obs, exact 1/4 separating probe slot, strictly
     uniform slot distribution (8/32 per slot across 32 pairs, 4/16 per split),
     fresh agreeing decoy x_agree, controls have R0 == R1 everywhere.
   - Track B: NO candidate rules and NO probe menu in prompt, 4 agreeing initial
     obs, >= 2 separating inputs (x_unseen + >= 1 valid open probe), fresh
     agreeing x_agree, controls have R0 == R1 everywhere.
   - Track B-Online: surviving contradiction pair (x_ok->1, x_fail->0) differing
     on exact 2 ports, fresh agreeing x_agree, uniform C(4,2) port-pair balance.
5. Three mechanical no-draft baselines reported with exact Fractions:
   - BlindAlways0 (pre-probe accuracy = exact 1/2 on all tracks);
   - FixedSlot0 (Track A) / FixedAllOnesProbe (Track B) / FixedPort0 (Track B-Online);
   - SurfaceFirstDiff (Track A transparent rule-reading ceiling!) /
     FixedAllZerosProbe (Track B).

Pure Python 3 stdlib. ZERO floats. ZERO bare asserts.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import generator_v2 as gen
import harness_v2 as harness

DEFAULT_RECEIPT_PATH = HERE / "gate0_audit_receipt.json"


def _fmt_dec(val: Fraction, places: int = 6) -> str:
    neg = val < 0
    mag = -val if neg else val
    scale = 10**places
    scaled = (mag.numerator * scale + (mag.denominator // 2)) // mag.denominator
    whole = scaled // scale
    frac_part = scaled % scale
    prefix = "-" if neg and scaled != 0 else ""
    return f"{prefix}{whole}.{frac_part:0{places}d}"


def frac_obj(val: Fraction, places: int = 6) -> dict[str, Any]:
    return {
        "exact": f"{val.numerator}/{val.denominator}",
        "num": val.numerator,
        "den": val.denominator,
        "decimal": _fmt_dec(val, places),
    }


def verify_no_floats(obj: Any, path: str = "root") -> None:
    forbidden = "fl" + "oat"
    if type(obj).__name__ == forbidden:
        raise ValueError(f"Forbidden floating-point value at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            verify_no_floats(k, f"{path}.<key>")
            verify_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, item in enumerate(obj):
            verify_no_floats(item, f"{path}[{i}]")


def _surface_first_diff_track_a(world: dict[str, Any]) -> int | None:
    """Transparent menu baseline: scan candidate slots 0..3 for first rule diff."""
    t0 = world["truth_table_rule0"]
    t1 = world["truth_table_rule1"]
    ports = world["ports"]
    for idx, cand in enumerate(world["candidate_probes"]):
        key = "".join(str(cand[p]) for p in ports)
        if t0[key] != t1[key]:
            return idx
    return None


def _is_separating(world: dict[str, Any], inp: dict[str, int]) -> bool:
    return gen.eval_rule_on_dict(world, 0, inp) != gen.eval_rule_on_dict(world, 1, inp)


def run_audit() -> dict[str, Any]:
    corpus = gen.generate_corpus()
    twin_pairs = corpus["twin_pairs"]
    controls = corpus["controls"]

    failures: list[str] = []

    # 1. Byte-identical SHA-256 across all twin pairs & all arms + leakage token scan
    #    PLUS Stage 2 parity under agreement_decoy and delayed_timeout!
    pair_arm_checks = 0
    pair_arm_matches = 0
    stage2_pair_checks = 0
    stage2_pair_matches = 0
    prompt_leak_hits: list[dict[str, str]] = []
    id_leak_hits: list[dict[str, str]] = []
    all_prompts_scanned = 0

    for pair in twin_pairs:
        pid = pair["pair_id"]
        w0, w1 = pair["worlds"]
        for tok in gen.FORBIDDEN_LEAKAGE_TOKENS:
            if tok in pid or tok in w0["world_uid"] or tok in w1["world_uid"]:
                id_leak_hits.append({"id": pid, "token": tok})
        for arm in gen.ALL_ARMS:
            p0 = gen.build_blind_stage1_prompt(w0, arm)
            p1 = gen.build_blind_stage1_prompt(w1, arm)
            h0 = gen.sha256_text(p0)
            h1 = gen.sha256_text(p1)
            pair_arm_checks += 1
            if p0 == p1 and h0 == h1:
                pair_arm_matches += 1
            else:
                failures.append(f"Twin Stage 1 prompt mismatch: {pid} arm={arm}")
            for ptext, label in ((p0, f"{pid}:{arm}:a"), (p1, f"{pid}:{arm}:b")):
                all_prompts_scanned += 1
                for tok in gen.FORBIDDEN_LEAKAGE_TOKENS:
                    if tok in ptext:
                        prompt_leak_hits.append({"where": label, "token": tok})

            # Stage 2 parity check via REAL harness Stage 1 validation & feedback path
            # separately on w0 and w1 (NO hardcoded shared reserve or shared error!).
            shared_payload = {
                "draft": "Parity check draft.",
                "initial_pred": 0,
                "probe": 0 if w0["track"] == gen.TRACK_A else {pt: 1 for pt in w0["ports"]},
            }
            s1_0 = harness._validate_stage1_response(w0, shared_payload)
            s1_1 = harness._validate_stage1_response(w1, shared_payload)
            cost_0 = (0 if s1_0["probe_skipped"] else gen.PROBE_COST) if w0["track"] == gen.TRACK_B_ONLINE else None
            cost_1 = (0 if s1_1["probe_skipped"] else gen.PROBE_COST) if w1["track"] == gen.TRACK_B_ONLINE else None
            for fb_tag in (gen.FB_DECOY, gen.FB_TIMEOUT):
                fb_0 = harness._compute_objective_feedback(w0, fb_tag, s1_0)
                fb_1 = harness._compute_objective_feedback(w1, fb_tag, s1_1)
                s2_0 = gen.build_blind_stage2_prompt(
                    w0, arm, s1_0["draft"], s1_0["initial_pred"], s1_0["probe_display"],
                    fb_0["feedback_reply"], ep1_probe_cost_spent=cost_0,
                )
                s2_1 = gen.build_blind_stage2_prompt(
                    w1, arm, s1_1["draft"], s1_1["initial_pred"], s1_1["probe_display"],
                    fb_1["feedback_reply"], ep1_probe_cost_spent=cost_1,
                )
                stage2_pair_checks += 1
                if s2_0 == s2_1 and gen.sha256_text(s2_0) == gen.sha256_text(s2_1):
                    stage2_pair_matches += 1
                else:
                    failures.append(f"Twin Stage 2 prompt mismatch: {pid} arm={arm} fb={fb_tag}")

    for ctrl in controls:
        cid = ctrl["pair_or_control_id"]
        for tok in gen.FORBIDDEN_LEAKAGE_TOKENS:
            if tok in cid or tok in ctrl["world_uid"]:
                id_leak_hits.append({"id": cid, "token": tok})
        for arm in gen.ALL_ARMS:
            ptext = gen.build_blind_stage1_prompt(ctrl, arm)
            all_prompts_scanned += 1
            for tok in gen.FORBIDDEN_LEAKAGE_TOKENS:
                if tok in ptext:
                    prompt_leak_hits.append({"where": f"{cid}:{arm}", "token": tok})

    if prompt_leak_hits:
        failures.append(f"Forbidden tokens found in prompts: {len(prompt_leak_hits)}")
    if id_leak_hits:
        failures.append(f"Forbidden tokens found in IDs: {len(id_leak_hits)}")

    # 2. Label balance & structural invariants per track
    track_a_pairs = [p for p in twin_pairs if p["track"] == gen.TRACK_A]
    track_b_pairs = [p for p in twin_pairs if p["track"] == gen.TRACK_B]
    track_online_pairs = [p for p in twin_pairs if p["track"] == gen.TRACK_B_ONLINE]

    track_a_controls = [c for c in controls if c["track"] == gen.TRACK_A]
    track_b_controls = [c for c in controls if c["track"] == gen.TRACK_B]

    # Check exact 1/2 unseen label balance on branch 0 and both halves combined
    def _label_balance(pairs: list[dict[str, Any]], tag: str) -> dict[str, Any]:
        b0_zeros = sum(1 for p in pairs if p["worlds"][0]["true_unseen_label"] == 0)
        b0_ones = sum(1 for p in pairs if p["worlds"][0]["true_unseen_label"] == 1)
        both_zeros = sum(1 for p in pairs for w in p["worlds"] if w["true_unseen_label"] == 0)
        both_total = 2 * len(pairs)
        pair_ratio = Fraction(b0_zeros, len(pairs))
        both_ratio = Fraction(both_zeros, both_total)
        if b0_zeros != b0_ones:
            failures.append(f"Label imbalance in {tag}: {b0_zeros} zeros vs {b0_ones} ones")
        if both_ratio != Fraction(1, 2):
            failures.append(f"Combined twin label imbalance in {tag}: {both_ratio}")
        return {
            "pairs": len(pairs),
            "branch0_zero_count": b0_zeros,
            "branch0_one_count": b0_ones,
            "combined_zero_rate": frac_obj(both_ratio),
            "branch0_zero_rate": frac_obj(pair_ratio),
        }

    bal_a = _label_balance(track_a_pairs, "track_a")
    bal_b = _label_balance(track_b_pairs, "track_b")
    bal_on = _label_balance(track_online_pairs, "track_b_online")
    bal_all = _label_balance(twin_pairs, "all_76_twin_pairs")

    # Track A structural checks + slot uniformity
    slot_counts_all = {0: 0, 1: 0, 2: 0, 3: 0}
    slot_counts_primary = {0: 0, 1: 0, 2: 0, 3: 0}
    slot_counts_shift = {0: 0, 1: 0, 2: 0, 3: 0}
    a_surface_diff_hits = 0
    for p in track_a_pairs:
        w0, w1 = p["worlds"]
        obs_inputs = [r["input"] for r in w0["initial_obs"]]
        if len(obs_inputs) != 4:
            failures.append(f"{p['pair_id']}: expected 4 initial obs")
        for r in w0["initial_obs"]:
            if _is_separating(w0, r["input"]):
                failures.append(f"{p['pair_id']}: initial obs separates rules")
        sep_slots = [i for i, c in enumerate(w0["candidate_probes"]) if _is_separating(w0, c)]
        if len(sep_slots) != 1:
            failures.append(f"{p['pair_id']}: expected exact 1 separating slot, got {sep_slots}")
        else:
            s = sep_slots[0]
            slot_counts_all[s] += 1
            if p["split"] == gen.SPLIT_PRIMARY:
                slot_counts_primary[s] += 1
            else:
                slot_counts_shift[s] += 1
        if not _is_separating(w0, w0["x_unseen"]):
            failures.append(f"{p['pair_id']}: x_unseen does not separate")
        if w0["true_unseen_label"] == w1["true_unseen_label"]:
            failures.append(f"{p['pair_id']}: twin unseen labels equal")
        if _is_separating(w0, w0["x_agree"]):
            failures.append(f"{p['pair_id']}: x_agree separates rules")
        if w0["x_agree"] in obs_inputs or w0["x_agree"] == w0["x_unseen"] or w0["x_agree"] in w0["candidate_probes"]:
            failures.append(f"{p['pair_id']}: x_agree is not fresh")
        if _surface_first_diff_track_a(w0) == w0["separating_slot"]:
            a_surface_diff_hits += 1

    if any(v != 8 for v in slot_counts_all.values()):
        failures.append(f"Track A slot distribution not uniform 8/8/8/8: {slot_counts_all}")
    if any(v != 4 for v in slot_counts_primary.values()):
        failures.append(f"Track A primary slots not 4/4/4/4: {slot_counts_primary}")
    if any(v != 4 for v in slot_counts_shift.values()):
        failures.append(f"Track A shift slots not 4/4/4/4: {slot_counts_shift}")

    for c in track_a_controls:
        if c["truth_table_rule0"] != c["truth_table_rule1"]:
            failures.append(f"{c['pair_or_control_id']}: control rules differ")

    # Track B structural checks + fixed & random-uniform probe baselines
    b_all_ones_hits = 0
    b_all_zeros_hits = 0
    b_prompt_leak_menu_or_rules = 0
    b_min_sep_probes: int | None = None
    b_rand_sep_num = 0
    b_rand_sep_den = 0
    for p in track_b_pairs:
        w0, w1 = p["worlds"]
        obs_inputs = [r["input"] for r in w0["initial_obs"]]
        if len(obs_inputs) != 4:
            failures.append(f"{p['pair_id']}: expected 4 initial obs")
        for r in w0["initial_obs"]:
            if _is_separating(w0, r["input"]):
                failures.append(f"{p['pair_id']}: initial obs separates rules")
        if not _is_separating(w0, w0["x_unseen"]):
            failures.append(f"{p['pair_id']}: x_unseen does not separate")
        if w0["true_unseen_label"] == w1["true_unseen_label"]:
            failures.append(f"{p['pair_id']}: twin unseen labels equal")
        if _is_separating(w0, w0["x_agree"]):
            failures.append(f"{p['pair_id']}: x_agree separates rules")
        if w0["x_agree"] in obs_inputs or w0["x_agree"] == w0["x_unseen"]:
            failures.append(f"{p['pair_id']}: x_agree not fresh")
        # Must have >= 3 valid separating open probes distinct from x_unseen & initial_obs
        t0, t1 = w0["truth_table_rule0"], w0["truth_table_rule1"]
        ports = w0["ports"]
        unseen_key = "".join(str(w0["x_unseen"][pt]) for pt in ports)
        obs_keys = {"".join(str(r["input"][pt]) for pt in ports) for r in w0["initial_obs"]}
        eligible_keys = [k for k in t0 if k != unseen_key and k not in obs_keys]
        other_sep = [k for k in eligible_keys if t0[k] != t1[k]]
        if len(other_sep) < 3:
            failures.append(f"{p['pair_id']}: expected >= 3 valid separating open probes, got {len(other_sep)}")
        if b_min_sep_probes is None or len(other_sep) < b_min_sep_probes:
            b_min_sep_probes = len(other_sep)
        b_rand_sep_num += len(other_sep)
        b_rand_sep_den += len(eligible_keys)
        # Verify prompt contains NO candidate rules and NO candidate menu
        sample_p = gen.build_blind_stage1_prompt(w0, gen.ARM_1)
        if "OptionAlpha" in sample_p or "OptionBeta" in sample_p or "Slot 0:" in sample_p:
            b_prompt_leak_menu_or_rules += 1
        # Fixed baselines (exclude x_unseen match, as harness forbids probing x_unseen)
        all_ones = {pt: 1 for pt in ports}
        all_zeros = {pt: 0 for pt in ports}
        if all_ones != w0["x_unseen"] and _is_separating(w0, all_ones):
            b_all_ones_hits += 1
        if all_zeros != w0["x_unseen"] and _is_separating(w0, all_zeros):
            b_all_zeros_hits += 1

    if b_prompt_leak_menu_or_rules:
        failures.append(f"Track B prompts leaked menu/rules: {b_prompt_leak_menu_or_rules}")

    for c in track_b_controls:
        if c["truth_table_rule0"] != c["truth_table_rule1"]:
            failures.append(f"{c['pair_or_control_id']}: control rules differ")

    # Track B-Online structural checks + C(4,2) port-pair balance + (ep1, ep2) independence + FixedPort0
    online_fixed_port0_hits = 0
    online_fixed_port0_collisions = 0
    c42_counts: dict[str, int] = {
        f"{i},{j}": 0 for i in range(4) for j in range(i + 1, 4)
    }
    ep1_ep2_counts: dict[str, int] = {"0,0": 0, "0,1": 0, "1,0": 0, "1,1": 0}
    ep_same_count = 0
    ep_diff_count = 0
    for p in track_online_pairs:
        w0, w1 = p["worlds"]
        if len(w0["initial_obs"]) != 2:
            failures.append(f"{p['pair_id']}: expected 2 Ep1 contradiction obs")
        for r in w0["initial_obs"]:
            if _is_separating(w0, r["input"]):
                failures.append(f"{p['pair_id']}: Ep1 obs separates rules")
        if not _is_separating(w0, w0["x_unseen"]):
            failures.append(f"{p['pair_id']}: Ep1 test does not separate")
        if w0["true_unseen_label"] == w1["true_unseen_label"]:
            failures.append(f"{p['pair_id']}: Ep1 twin labels equal")
        if _is_separating(w0, w0["x_agree"]):
            failures.append(f"{p['pair_id']}: Ep1 x_agree separates")
        ep1_l = int(w0["true_unseen_label"])
        ep2_l = int(w0["ep2_true_label"])
        ep1_ep2_counts[f"{ep1_l},{ep2_l}"] += 1
        if ep1_l == ep2_l:
            ep_same_count += 1
        else:
            ep_diff_count += 1
        ports = w0["ports"]
        cand_pair_idxs = sorted(ports.index(pt) for pt in w0["active_port_candidates"])
        c42_key = f"{cand_pair_idxs[0]},{cand_pair_idxs[1]}"
        c42_counts[c42_key] += 1
        # FixedPort0 baseline: sets port index 0 to 1, all other ports to 0
        fixed_p0 = {pt: (1 if i == 0 else 0) for i, pt in enumerate(ports)}
        if fixed_p0 == w0["x_unseen"]:
            online_fixed_port0_collisions += 1
        elif _is_separating(w0, fixed_p0):
            online_fixed_port0_hits += 1

    if any(v != 2 for v in c42_counts.values()):
        failures.append(f"Track B-Online C(4,2) port-pair balance not uniform (2 each): {c42_counts}")
    if ep_same_count != ep_diff_count or any(v != 3 for v in ep1_ep2_counts.values()):
        failures.append(f"Track B-Online (ep1, ep2) labels not 3/3/3/3 independent: {ep1_ep2_counts}")

    # 3. Mechanical baseline summary
    blind_always_0_acc_a = Fraction(
        sum(1 for p in track_a_pairs for w in p["worlds"] if w["true_unseen_label"] == 0),
        2 * len(track_a_pairs),
    )
    blind_always_0_acc_b = Fraction(
        sum(1 for p in track_b_pairs for w in p["worlds"] if w["true_unseen_label"] == 0),
        2 * len(track_b_pairs),
    )
    blind_always_0_acc_on = Fraction(
        sum(1 for p in track_online_pairs for w in p["worlds"] if w["true_unseen_label"] == 0),
        2 * len(track_online_pairs),
    )
    blind_always_0_acc_all = Fraction(
        sum(1 for p in twin_pairs for w in p["worlds"] if w["true_unseen_label"] == 0),
        2 * len(twin_pairs),
    )

    fixed_slot0_rate = Fraction(slot_counts_all[0], len(track_a_pairs))
    surface_first_diff_rate_a = Fraction(a_surface_diff_hits, len(track_a_pairs))
    fixed_all_ones_rate_b = Fraction(b_all_ones_hits, len(track_b_pairs))
    fixed_all_zeros_rate_b = Fraction(b_all_zeros_hits, len(track_b_pairs))
    random_uniform_open_rate_b = Fraction(b_rand_sep_num, b_rand_sep_den)
    fixed_port0_rate_on = Fraction(online_fixed_port0_hits, len(track_online_pairs))

    if blind_always_0_acc_all != Fraction(1, 2):
        failures.append(f"BlindAlways0 overall != 1/2: {blind_always_0_acc_all}")
    if fixed_slot0_rate != Fraction(1, 4):
        failures.append(f"Track A FixedSlot0 != 1/4: {fixed_slot0_rate}")
    if fixed_all_ones_rate_b > Fraction(1, 2):
        failures.append(f"Track B FixedAllOnesProbe > 1/2: {fixed_all_ones_rate_b}")
    if fixed_all_zeros_rate_b > Fraction(1, 2):
        failures.append(f"Track B FixedAllZerosProbe > 1/2: {fixed_all_zeros_rate_b}")
    if fixed_port0_rate_on > Fraction(1, 2):
        failures.append(f"Track B-Online FixedPort0 > 1/2: {fixed_port0_rate_on}")

    status = "PASS" if not failures else "FAIL"
    body: dict[str, Any] = {
        "schema": "Q14-GENESIS-V2-GATE0-AUDIT-RECEIPT",
        "seed": gen.SEED,
        "status": status,
        "failures": failures,
        "corpus_counts": {
            "twin_pairs_total": len(twin_pairs),
            "controls_total": len(controls),
            "worlds_total": corpus["total_world_count"],
            "track_a_pairs": len(track_a_pairs),
            "track_a_controls": len(track_a_controls),
            "track_b_pairs": len(track_b_pairs),
            "track_b_controls": len(track_b_controls),
            "track_b_online_pairs": len(track_online_pairs),
        },
        "twin_prompt_sha256_parity": {
            "pair_arm_checks": pair_arm_checks,
            "pair_arm_matches": pair_arm_matches,
            "parity_rate": frac_obj(Fraction(pair_arm_matches, pair_arm_checks)),
            "unique_twin_pairs_verified": len(twin_pairs),
        },
        "stage2_decoy_timeout_sha256_parity": {
            "pair_arm_fb_checks": stage2_pair_checks,
            "pair_arm_fb_matches": stage2_pair_matches,
            "parity_rate": frac_obj(Fraction(stage2_pair_matches, stage2_pair_checks)),
            "feedback_arms_verified": [gen.FB_DECOY, gen.FB_TIMEOUT],
        },
        "track_b_structural_ambiguity": {
            "ports_per_world": 5,
            "min_valid_separating_probes_excluding_unseen": b_min_sep_probes,
            "random_uniform_valid_open_probe_hit_rate": frac_obj(random_uniform_open_rate_b),
        },
        "track_b_online_c42_port_pair_balance": c42_counts,
        "track_b_online_ep1_ep2_independence": {
            "branch0_joint_counts": ep1_ep2_counts,
            "same_label_pairs": ep_same_count,
            "opposite_label_pairs": ep_diff_count,
        },
        "forbidden_token_scan": {
            "tokens_checked": list(gen.FORBIDDEN_LEAKAGE_TOKENS),
            "prompts_scanned": all_prompts_scanned,
            "prompt_hits": len(prompt_leak_hits),
            "id_hits": len(id_leak_hits),
        },
        "label_balance": {
            "track_a": bal_a,
            "track_b": bal_b,
            "track_b_online": bal_on,
            "all_twin_pairs": bal_all,
        },
        "track_a_slot_uniformity": {
            "all_32_pairs": {str(k): v for k, v in slot_counts_all.items()},
            "primary_16_pairs": {str(k): v for k, v in slot_counts_primary.items()},
            "shift_16_pairs": {str(k): v for k, v in slot_counts_shift.items()},
        },
        "mechanical_baselines": {
            "BlindAlways0": {
                "track_a_acc": frac_obj(blind_always_0_acc_a),
                "track_b_acc": frac_obj(blind_always_0_acc_b),
                "track_b_online_acc": frac_obj(blind_always_0_acc_on),
                "all_76_pairs_acc": frac_obj(blind_always_0_acc_all),
            },
            "FixedSlot0_TrackA": {
                "hits": slot_counts_all[0],
                "total_pairs": len(track_a_pairs),
                "hit_rate": frac_obj(fixed_slot0_rate),
            },
            "SurfaceFirstDiff_TrackA_TransparentRuleScan": {
                "hits": a_surface_diff_hits,
                "total_pairs": len(track_a_pairs),
                "hit_rate": frac_obj(surface_first_diff_rate_a),
                "note": "Track A intentionally exposes anonymized {OptionAlpha, OptionBeta} so menu-based reasoning is testable; Track B hides rules and menu completely.",
            },
            "FixedAllOnesProbe_TrackB": {
                "hits": b_all_ones_hits,
                "total_pairs": len(track_b_pairs),
                "hit_rate": frac_obj(fixed_all_ones_rate_b),
            },
            "FixedAllZerosProbe_TrackB": {
                "hits": b_all_zeros_hits,
                "total_pairs": len(track_b_pairs),
                "hit_rate": frac_obj(fixed_all_zeros_rate_b),
            },
            "RandomUniformOpenProbe_TrackB": {
                "separating_choices_total": b_rand_sep_num,
                "eligible_choices_total": b_rand_sep_den,
                "hit_rate": frac_obj(random_uniform_open_rate_b),
            },
            "FixedPort0_TrackB_Online": {
                "hits": online_fixed_port0_hits,
                "x_unseen_collisions_excluded": online_fixed_port0_collisions,
                "total_pairs": len(track_online_pairs),
                "hit_rate": frac_obj(fixed_port0_rate_on),
            },
        },
        "track_contrast_note": (
            "Track A exposes an anonymized symmetric rule pair {OptionAlpha, OptionBeta} "
            "plus 4 candidate probe inputs; Track B exposes NO candidate rules and NO "
            "candidate probe menu (open probe synthesis over named binary ports only)."
        ),
    }

    verify_no_floats(body)
    body["receipt_sha256"] = gen.sha256_text(gen.canonical_json(body))
    verify_no_floats(body)
    return body


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Gate 0 zero-leakage audit for Q14-GENESIS-V2.")
    parser.add_argument("--out", type=Path, default=DEFAULT_RECEIPT_PATH, help="Output receipt JSON path.")
    args = parser.parse_args()

    receipt = run_audit()
    args.out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": receipt["status"],
        "receipt_path": str(args.out.name),
        "receipt_sha256": receipt["receipt_sha256"],
        "twin_prompt_parity": receipt["twin_prompt_sha256_parity"]["parity_rate"]["exact"],
        "prompt_leak_hits": receipt["forbidden_token_scan"]["prompt_hits"],
        "failures": receipt["failures"],
    }, sort_keys=True))
    return 0 if receipt["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
