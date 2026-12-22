"""Single-run pre-registered evaluator for compositional-disambiguation-v1.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``.
Fail-closed: verifies FREEZE-SPEC.json hashes before scoring any real text.
"""
from __future__ import annotations

import datetime
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
RESULTS_PATH = HERE / "RESULTS.json"

import build_dataset as bd
import freeze as frz
import model as mod


def evaluate_gates(
    all_scores: dict[str, dict[str, dict[str, Any]]],
    int_scores: dict[str, dict[str, dict[str, Any]]],
    int_unseen_scores: dict[str, dict[str, dict[str, Any]]],
    perm_stats: dict[str, dict[str, Any]],
    decomp_ok: bool,
    retelling_ok: bool,
) -> dict[str, Any]:
    """Compute exact Fraction verdicts for H1..H4 and overall outcome."""

    def br(table: dict[str, dict[str, dict[str, Any]]], role: str, arm: str) -> Fraction:
        return table[role][arm]["brier"]

    # H1
    h1_checks: dict[str, dict[str, bool]] = {}
    for role in ("H1", "H2"):
        b0_a = br(all_scores, role, "B0")
        bu_a = br(all_scores, role, "B_unordered")
        bl_a = br(all_scores, role, "B_left")
        br_a = br(all_scores, role, "B_right")
        mb_a = br(all_scores, role, "M_bilat_lex")

        b0_i = br(int_scores, role, "B0")
        bu_i = br(int_scores, role, "B_unordered")
        bl_i = br(int_scores, role, "B_left")
        br_i = br(int_scores, role, "B_right")
        mb_i = br(int_scores, role, "M_bilat_lex")

        h1_checks[role] = {
            "all_vs_B0_ge_20pct": (b0_a - mb_a) * 5 >= b0_a,
            "all_vs_Bunordered_ge_10pct": (bu_a - mb_a) * 10 >= bu_a,
            "all_vs_Bleft_ge_001": (bl_a - mb_a) >= Fraction(1, 100),
            "all_vs_Bright_ge_001": (br_a - mb_a) >= Fraction(1, 100),
            "int_strictly_best": mb_i < min(b0_i, bu_i, bl_i, br_i),
            "int_vs_Bunordered_ge_5pct": (bu_i - mb_i) * 20 >= bu_i,
        }
    h1_pass = all(all(v.values()) for v in h1_checks.values())

    # H2
    h2_checks: dict[str, dict[str, bool]] = {}
    for role in ("H1", "H2"):
        b0_i = br(int_scores, role, "B0")
        ws_i = br(int_scores, role, "W_slot")
        p_val: Fraction = perm_stats[role]["p_value"]
        r_med: Fraction = perm_stats[role]["median_brier"]
        h2_checks[role] = {
            "beats_B0": ws_i < b0_i,
            "perm_p_le_0005": p_val <= Fraction(5, 1000),
            "vs_Rmed_ge_2pct": (r_med - ws_i) * 50 >= r_med,
        }
    h2_pass = all(all(v.values()) for v in h2_checks.values())

    # H3
    h3_checks: dict[str, dict[str, bool]] = {}
    for role in ("H1", "H2"):
        ws_i = br(int_scores, role, "W_slot")
        pf_i = br(int_scores, role, "P_func_A")
        l12_i = br(int_scores, role, "L_12")
        h3_checks[role] = {
            "H3a_beats_PfuncA_ge_1pct": (pf_i - ws_i) * 100 >= pf_i,
            "H3b_within_05pct_of_L12": ws_i * 1000 <= l12_i * 1005,
            "strictly_beats_L12": ws_i < l12_i,
        }
    h3a_pass = all(h3_checks[r]["H3a_beats_PfuncA_ge_1pct"] for r in ("H1", "H2"))
    h3b_pass = all(h3_checks[r]["H3b_within_05pct_of_L12"] for r in ("H1", "H2"))
    h3_pass = h3a_pass and h3b_pass

    # H4
    h4a_pass = decomp_ok and retelling_ok
    h4b_checks: dict[str, bool] = {}
    for role in ("H1", "H2"):
        h4b_checks[role] = (
            br(int_unseen_scores, role, "M_hybrid_slot")
            < br(int_unseen_scores, role, "M_bilat_lex")
        )
    h4b_pass = all(h4b_checks.values())
    h4_pass = h4a_pass and h4b_pass

    verdicts = {
        "H1": "PASS" if h1_pass else "DEFEATED",
        "H2": "PASS" if h2_pass else "DEFEATED",
        "H3": "PASS" if h3_pass else "DEFEATED",
        "H3a": "PASS" if h3a_pass else "DEFEATED",
        "H3b": "PASS" if h3b_pass else "DEFEATED",
        "H4": "PASS" if h4_pass else "DEFEATED",
        "H4a": "PASS" if h4a_pass else "DEFEATED",
        "H4b": "PASS" if h4b_pass else "DEFEATED",
    }

    if h1_pass and h2_pass and h3_pass and h4_pass:
        overall = "PASS"
    elif (not h1_pass) and (not h2_pass) and (not h3_pass):
        overall = "DEFEATED"
    else:
        overall = "MIXED"

    return {
        "overall": overall,
        "verdicts": verdicts,
        "checks": {
            "H1": h1_checks,
            "H2": h2_checks,
            "H3": h3_checks,
            "H4a": {"decomp_ok": decomp_ok, "retelling_ok": retelling_ok},
            "H4b": h4b_checks,
        },
    }


def run_experiment(data: dict[str, Any], deals_count: int = mod.DEALS_COUNT) -> dict[str, Any]:
    """Run the full pre-registered experiment on ``data`` (real or synthetic)."""
    splits = data["splits"]
    train_insts = splits["TRAIN"]
    tune_insts = splits["TUNE"]
    train_seen = data["train_seen_frames"]
    atlas = data["atlas"]
    a_slot_list: list[str] = atlas["a_slot"]
    a_slot_set = set(a_slot_list)
    particles: frozenset[str] = data["particles"]

    prior = mod.PairPrior(train_insts)

    # Build character labelings strictly from atlas & TRAIN
    w_slot_map = atlas["w_slot"]
    w_fam_map = atlas["w_fam"]
    p_func_a_map = mod.build_p_func_a(a_slot_list, particles)
    l12_map = mod.learn_distributional_groups(
        a_slot_list, data["train_char_counts"], data["train_bigram_counts"], num_groups=12
    )
    l7_map = mod.learn_distributional_groups(
        a_slot_list, data["train_char_counts"], data["train_bigram_counts"], num_groups=7
    )

    mappers: dict[str, Any] = {
        "M_bilat_lex": mod.identity_mapper,
        "W_slot": mod.make_char_mapper(w_slot_map),
        "W_fam": mod.make_char_mapper(w_fam_map),
        "P_func_A": mod.make_char_mapper(p_func_a_map),
        "P_func_all": mod.build_p_func_all_mapper(particles),
        "L_12": mod.make_char_mapper(l12_map),
        "L_7": mod.make_char_mapper(l7_map),
    }

    single_key_fns: dict[str, Any] = {
        "B_left": lambda inst: inst[2],
        "B_right": lambda inst: inst[3],
    }

    eval_roles = ("TUNE", "H1", "H2", "H3")
    sliced: dict[str, dict[str, list[mod.Instance]]] = {}
    for sl in ("ALL", "INT", "INT_UNSEEN", "INT_BOTH_ATLAS", "INT_BOTH_ATLAS_NONPART"):
        sliced[sl] = {
            r: mod.slice_instances(splits[r], sl, train_seen, a_slot_set, particles)
            for r in eval_roles
        }

    # Helper to fit & score all standard arms on a given slice (tuned on TUNE[slice])
    def run_slice_suite(sl: str) -> tuple[dict[str, Any], dict[str, dict[str, dict[str, Any]]], dict[str, dict[str, list[int]]]]:
        tune_sl = sliced[sl]["TUNE"]
        chosen_hp: dict[str, Any] = {}
        scores: dict[str, dict[str, dict[str, Any]]] = {r: {} for r in eval_roles}
        preds_store: dict[str, dict[str, list[int]]] = {r: {} for r in eval_roles}

        # B0
        chosen_hp["B0"] = "prior"
        for r in eval_roles:
            ps = [prior.p0_q[inst[0]] for inst in sliced[sl][r]]
            preds_store[r]["B0"] = ps
            scores[r]["B0"] = mod.score_predictions(sliced[sl][r], ps)

        # Symmetric unordered neighbor-bag baseline (identical 24-pt backoff capacity to M_bilat_lex)
        bu_hp, bu_st, _ = mod.tune_unordered_bilateral(train_insts, tune_sl, prior)
        chosen_hp["B_unordered"] = {"alpha_1": bu_hp[0], "alpha_2": bu_hp[1]}
        for r in eval_roles:
            ps = mod.predict_unordered_bilateral(sliced[sl][r], prior, bu_st, bu_hp[0], bu_hp[1])
            preds_store[r]["B_unordered"] = ps
            scores[r]["B_unordered"] = mod.score_predictions(sliced[sl][r], ps)

        # Single-key arms (B_left, B_right)
        for name, kfn in single_key_fns.items():
            best_a, st, _ = mod.tune_single_key(train_insts, tune_sl, prior, kfn)
            chosen_hp[name] = best_a
            for r in eval_roles:
                ps = mod.predict_single_key(sliced[sl][r], prior, st, kfn, best_a)
                preds_store[r][name] = ps
                scores[r][name] = mod.score_predictions(sliced[sl][r], ps)

        # Bilateral arms
        for name, mapper in mappers.items():
            best_hp, st, _ = mod.tune_bilateral(train_insts, tune_sl, prior, mapper)
            chosen_hp[name] = {"alpha_1": best_hp[0], "alpha_2": best_hp[1]}
            for r in eval_roles:
                ps = mod.predict_bilateral(sliced[sl][r], prior, st, best_hp[0], best_hp[1])
                preds_store[r][name] = ps
                scores[r][name] = mod.score_predictions(sliced[sl][r], ps)

        return chosen_hp, scores, preds_store

    hp_all, all_scores, all_preds = run_slice_suite("ALL")
    hp_int, int_scores, int_preds = run_slice_suite("INT")

    # Diagnostic slices evaluated using INT-tuned models (no separate retuning on small slices)
    # Build INT-tuned bilateral models once for diagnostic slices & hybrid bases
    diag_scores: dict[str, dict[str, dict[str, Any]]] = {}
    int_unord_stats = mod.UnorderedBilateralStats(train_insts)
    int_bilat_stats = {
        name: mod.BilateralStats(train_insts, mapper)
        for name, mapper in mappers.items()
    }
    int_single_stats = {
        name: mod._single_key_stats(train_insts, kfn)
        for name, kfn in single_key_fns.items()
    }
    for sl in ("INT_UNSEEN", "INT_BOTH_ATLAS", "INT_BOTH_ATLAS_NONPART"):
        diag_scores[sl] = {r: {} for r in eval_roles}
        for r in eval_roles:
            insts_r = sliced[sl][r]
            if not insts_r:
                continue
            ps_b0 = [prior.p0_q[inst[0]] for inst in insts_r]
            diag_scores[sl][r]["B0"] = mod.score_predictions(insts_r, ps_b0)
            bu_hp_i = hp_int["B_unordered"]
            ps_bu = mod.predict_unordered_bilateral(
                insts_r, prior, int_unord_stats, bu_hp_i["alpha_1"], bu_hp_i["alpha_2"]
            )
            diag_scores[sl][r]["B_unordered"] = mod.score_predictions(insts_r, ps_bu)
            for name, kfn in single_key_fns.items():
                ps = mod.predict_single_key(insts_r, prior, int_single_stats[name], kfn, hp_int[name])
                diag_scores[sl][r][name] = mod.score_predictions(insts_r, ps)
            for name in mappers:
                hp = hp_int[name]
                ps = mod.predict_bilateral(insts_r, prior, int_bilat_stats[name], hp["alpha_1"], hp["alpha_2"])
                diag_scores[sl][r][name] = mod.score_predictions(insts_r, ps)

    # Hybrid backoff arms on INT_UNSEEN (tuned on TUNE[INT_UNSEEN])
    hp_hybrid: dict[str, Any] = {}
    tune_iu = sliced["INT_UNSEEN"]["TUNE"]
    # Also evaluate M_bilat_lex tuned specifically on TUNE[INT_UNSEEN] as a fair companion check
    mb_iu_hp, mb_iu_st, _ = mod.tune_bilateral(train_insts, tune_iu, prior, mod.identity_mapper)
    hp_hybrid["M_bilat_lex_tuned_iu"] = {"alpha_1": mb_iu_hp[0], "alpha_2": mb_iu_hp[1]}
    for r in eval_roles:
        insts_r = sliced["INT_UNSEEN"][r]
        if insts_r:
            ps = mod.predict_bilateral(insts_r, prior, mb_iu_st, mb_iu_hp[0], mb_iu_hp[1])
            diag_scores["INT_UNSEEN"][r]["M_bilat_lex_tuned_iu"] = mod.score_predictions(insts_r, ps)

    for hybrid_name, base_arm in (("M_hybrid_slot", "W_slot"), ("M_hybrid_L12", "L_12")):
        base_hp = hp_int[base_arm]
        base_st = int_bilat_stats[base_arm]
        base_tune_m = mod.predict_bilateral(
            tune_iu, prior, base_st, base_hp["alpha_1"], base_hp["alpha_2"]
        )
        h_hp, h_st, _ = mod.tune_bilateral(
            train_insts, tune_iu, prior, mod.identity_mapper, base_tune_m=base_tune_m
        )
        hp_hybrid[hybrid_name] = {"alpha_1": h_hp[0], "alpha_2": h_hp[1]}
        for r in eval_roles:
            insts_r = sliced["INT_UNSEEN"][r]
            if not insts_r:
                continue
            base_r_m = mod.predict_bilateral(
                insts_r, prior, base_st, base_hp["alpha_1"], base_hp["alpha_2"]
            )
            ps = mod.predict_bilateral(
                insts_r, prior, h_st, h_hp[0], h_hp[1], base_preds_m=base_r_m
            )
            diag_scores["INT_UNSEEN"][r][hybrid_name] = mod.score_predictions(insts_r, ps)

    # 999 frequency-stratified random deals of W_slot on Slice INT
    freq_bins = mod.make_frequency_bins(a_slot_list, data["train_char_counts"])
    deal_briers: dict[str, list[Fraction]] = {r: [] for r in eval_roles}
    tune_int = sliced["INT"]["TUNE"]
    for i in range(deals_count):
        deal_map = mod.random_deal_labels(w_slot_map, freq_bins, mod.DEALS_SEED_BASE + i)
        deal_mapper = mod.make_char_mapper(deal_map)
        d_hp, d_st, _ = mod.tune_bilateral(train_insts, tune_int, prior, deal_mapper)
        for r in eval_roles:
            deal_briers[r].append(
                mod.fast_score_grouped_bilateral(sliced["INT"][r], prior, d_st, d_hp[0], d_hp[1])
            )

    perm_stats: dict[str, dict[str, Any]] = {}
    for r in eval_roles:
        ws_b = int_scores[r]["W_slot"]["brier"]
        ds = sorted(deal_briers[r])
        le_cnt = sum(1 for d in ds if d <= ws_b)
        rank = 1 + le_cnt
        p_val = Fraction(rank, deals_count + 1)
        mid = len(ds) // 2
        median_b = ds[mid] if len(ds) % 2 == 1 else (ds[mid - 1] + ds[mid]) / 2
        rel_vs_med = (median_b - ws_b) / median_b
        perm_stats[r] = {
            "deals_count": deals_count,
            "deals_le_w_slot": le_cnt,
            "rank": rank,
            "p_value": p_val,
            "median_brier": median_b,
            "min_brier": ds[0],
            "max_brier": ds[-1],
            "rel_saving_vs_median": rel_vs_med,
        }

    # Exact Fraction ListenerLoss 3-part decomposition & retellingAdds on ALL slice (H1, H2, H3)
    channel_fns: dict[str, Any] = {
        "M_bilat_lex": lambda inst: (inst[0], inst[2], inst[3]),
        "B_unordered": lambda inst: (inst[0], tuple(sorted((inst[2], inst[3])))),
        "B_left": lambda inst: (inst[0], inst[2]),
        "B_right": lambda inst: (inst[0], inst[3]),
        "W_slot": lambda inst: (inst[0], mappers["W_slot"](inst[2]), mappers["W_slot"](inst[3])),
        "W_fam": lambda inst: (inst[0], mappers["W_fam"](inst[2]), mappers["W_fam"](inst[3])),
        "P_func_A": lambda inst: (inst[0], mappers["P_func_A"](inst[2]), mappers["P_func_A"](inst[3])),
        "L_12": lambda inst: (inst[0], mappers["L_12"](inst[2]), mappers["L_12"](inst[3])),
        "B0": lambda inst: inst[0],
    }

    decomp_results: dict[str, dict[str, Any]] = {}
    retelling_results: dict[str, dict[str, Any]] = {}
    decomp_ok = True
    retelling_ok = True

    for r in ("H1", "H2", "H3"):
        insts_r = sliced["ALL"][r]
        decomp_results[r] = {}
        retelling_results[r] = {}
        for cname, cfn in channel_fns.items():
            dec = mod.decompose_listener_loss(insts_r, cfn, all_preds[r][cname])
            if (
                dec["conservation_residual"] != 0
                or dec["record_sum_residual"] != 0
                or not dec["misread_nonneg"]
            ):
                decomp_ok = False
            decomp_results[r][cname] = dec
            if cname not in ("M_bilat_lex", "B0"):
                ret = mod.verify_retelling_adds(insts_r, cfn, channel_fns["B0"])
                if not ret["exact_zero"]:
                    retelling_ok = False
                retelling_results[r][f"X->{cname}->B0"] = ret

    gates = evaluate_gates(
        all_scores,
        int_scores,
        diag_scores["INT_UNSEEN"],
        perm_stats,
        decomp_ok,
        retelling_ok,
    )

    return {
        "counts": {
            "a_slot": len(a_slot_list),
            "selected_pairs": len(data["selected_pairs"]),
            "atlas_collisions": atlas["collisions"],
            "slices": {
                sl: {r: len(sliced[sl][r]) for r in eval_roles}
                for sl in sliced
            },
            "train_total": len(train_insts),
        },
        "hyperparams": {
            "ALL": hp_all,
            "INT": hp_int,
            "HYBRID_INT_UNSEEN": hp_hybrid,
        },
        "scores": {
            "ALL": all_scores,
            "INT": int_scores,
            "INT_UNSEEN": diag_scores["INT_UNSEEN"],
            "INT_BOTH_ATLAS": diag_scores["INT_BOTH_ATLAS"],
            "INT_BOTH_ATLAS_NONPART": diag_scores["INT_BOTH_ATLAS_NONPART"],
        },
        "permutation_W_slot_INT": perm_stats,
        "listener_loss_ALL": decomp_results,
        "retelling_adds_ALL": retelling_results,
        "evaluation": gates,
    }


def _serialize(obj: Any) -> Any:
    if isinstance(obj, Fraction):
        return mod.frac_dict(obj)
    if isinstance(obj, dict):
        return {str(k): _serialize(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_serialize(v) for v in obj]
    if isinstance(obj, float):
        return round(obj, 8)
    return obj


def main() -> None:
    freeze_spec = frz.verify_freeze()
    freeze_sha = bd.sha256_file(frz.FREEZE_PATH)
    data = bd.load_all_data()
    out = run_experiment(data, deals_count=mod.DEALS_COUNT)
    payload = {
        "experiment_id": "compositional-disambiguation-v1",
        "scored_at_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "freeze_spec_sha256": freeze_sha,
        "base_commit": freeze_spec["base_commit"],
        "epistemic_boundaries": {
            "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "normative_boundary": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
            "readonly_empirical_corpus": True,
        },
        "results": _serialize(out),
    }
    RESULTS_PATH.write_text(
        json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    ev = out["evaluation"]
    print(f"SCORED ONCE. Overall: {ev['overall']} | Verdicts: {ev['verdicts']}")
    print(f"Wrote {RESULTS_PATH}")


if __name__ == "__main__":
    main()
