#!/usr/bin/env python3
"""Single-shot held-out evaluation runner for `compression-frontiers-v1`.

Pure Python 3 stdlib only. Zero bare `assert` statements (safe under `python3 -B -O`).
Refuses to run if `FREEZE-SPEC.json` verification fails or if `RESULTS.json` already exists.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import random
import sys
from typing import Dict, List

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import freeze as freeze_mod  # noqa: E402
import frontier1_phase_map as f1  # noqa: E402
import frontier2_tribal_alignment as f2  # noqa: E402
import frontier3_two_speed as f3  # noqa: E402

RESULTS_PATH = HERE / "RESULTS.json"

F1_SEED_BASES = [71000, 72000, 73000, 74000, 75000]
F1_MAINT_SEEDS = [76001, 76002, 76003, 76004, 76005]
F2_SEEDS_4X4 = [5101, 5102, 5103, 5104, 5105, 5106, 5107, 5108]
F2_SEEDS_3X4 = [6201, 6202, 6203, 6204]
F2_RELABEL_SEED = 5999
F3_SEEDS_DEFAULT = list(range(81001, 81033))
F3_SEEDS_BOUNDARY = list(range(82001, 82009))


def json_safe(obj: object) -> object:
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}"
    if isinstance(obj, dict):
        return {str(k): json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [json_safe(v) for v in obj]
    return obj


def _to_frac(val: object) -> Fraction:
    if isinstance(val, Fraction):
        return val
    return Fraction(str(val))


def evaluate_frontier1() -> Dict[str, object]:
    runs = [f1.run_phase_map(seed_base=sb) for sb in F1_SEED_BASES]

    h1_checks: List[bool] = []
    h2_checks: List[bool] = []
    h3_checks: List[bool] = []
    h4_checks: List[bool] = []
    h5_checks: List[bool] = []
    all_roundtrip_and_conserved = True

    for run in runs:
        regimes = run["regimes"]
        # Check roundtrip & exact cost conservation on A, B, C, E.
        for key in ("A", "B", "C", "E"):
            for arch, data in regimes[key]["costs"].items():
                if not data["roundtrip_ok"]:
                    all_roundtrip_and_conserved = False
                expected = (
                    Fraction(data["wire_cost"] + data["learn_cost"] + data["ground_cost"] + data["repair_cost"])
                    + _to_frac(data["distortion_cost"])
                )
                if _to_frac(data["total"]) != expected:
                    all_roundtrip_and_conserved = False

        # F1-H1: Regime A — opaque_niche wins strictly over pure_compositional & two_speed_hybrid.
        ca = regimes["A"]["costs"]
        h1_checks.append(
            regimes["A"]["winner"] == "opaque_niche"
            and _to_frac(ca["opaque_niche"]["total"]) < _to_frac(ca["pure_compositional"]["total"])
            and _to_frac(ca["opaque_niche"]["total"]) < _to_frac(ca["two_speed_hybrid"]["total"])
        )

        # F1-H2: Regime B — pure_compositional wins strictly over opaque, flat, two_speed (shared maint=4).
        cb = regimes["B"]["costs"]
        h2_checks.append(
            regimes["B"]["cache_maint_unit"] == 4
            and regimes["B"]["winner"] == "pure_compositional"
            and _to_frac(cb["pure_compositional"]["total"]) < _to_frac(cb["opaque_niche"]["total"])
            and _to_frac(cb["pure_compositional"]["total"]) < _to_frac(cb["flat_quotient"]["total"])
            and _to_frac(cb["pure_compositional"]["total"]) < _to_frac(cb["two_speed_hybrid"]["total"])
        )

        # F1-H3: Regime C — two_speed_hybrid wins strictly over opaque & pure_compositional (shared maint=4).
        cc = regimes["C"]["costs"]
        h3_checks.append(
            regimes["C"]["cache_maint_unit"] == 4
            and regimes["C"]["winner"] == "two_speed_hybrid"
            and _to_frac(cc["two_speed_hybrid"]["total"]) < _to_frac(cc["opaque_niche"]["total"])
            and _to_frac(cc["two_speed_hybrid"]["total"]) < _to_frac(cc["pure_compositional"]["total"])
        )

        # F1-H4: Regime D — Crawford-Sobel sweep & distortion monotonicity & adequate probe.
        sweep = regimes["D"]["sweep"]
        prev_n = sweep[0]["max_words"]
        prev_dist = Fraction(-1)
        ok_d = len(sweep) == 6
        for row in sweep:
            gd = _to_frac(row["g_over_d"])
            n = int(row["max_words"])
            if n > prev_n:
                ok_d = False
            prev_n = n
            if not (gd * (n * (n - 1)) < 1 <= gd * ((n + 1) * n)):
                ok_d = False
            if gd >= Fraction(1, 2):
                if n != 1 or not row["collapsed_to_single_word"]:
                    ok_d = False
                if abs(float(row["mi_loss_floor_nats"]) - math.log(16)) > 1e-12:
                    ok_d = False
            no_probe = _to_frac(row["no_probe_distortion"])
            with_probe = _to_frac(row["with_probe_distortion"])
            if with_probe != 0 or no_probe <= prev_dist:
                ok_d = False
            prev_dist = no_probe
        h4_checks.append(ok_d)

        # F1-H5: Regime E — scrambled null control: pure_compositional loses to opaque & flat.
        ce = regimes["E"]["costs"]
        h5_checks.append(
            regimes["E"]["winner"] != "pure_compositional"
            and _to_frac(ce["pure_compositional"]["total"]) > _to_frac(ce["opaque_niche"]["total"])
            and _to_frac(ce["pure_compositional"]["total"]) > _to_frac(ce["flat_quotient"]["total"])
        )

    # Descriptive diagnostic: high cache maintenance defeats two-speed hybrid.
    maint_diag: List[Dict[str, object]] = []
    for s in F1_MAINT_SEEDS:
        roots, depth, mod_base = 4, 3, 7
        table, weights = f1.build_compositional_world(roots, depth, mod_base, seed=s)
        queries = f1.all_queries(roots, depth)
        costs = f1.evaluate_architectures(
            roots=roots,
            depth=depth,
            mod_base=mod_base,
            core_stream=queries[:2] * 5,
            novel_stream=queries[2:10] * 3,
            table=table,
            root_weights=weights,
            drift_steps=10,
            shift_steps=10,
            bias=0,
            probe=0,
            cache_size=2,
            cache_maint_unit=20,
        )
        maint_diag.append({
            "seed": s,
            "pure_compositional": costs["pure_compositional"].total,
            "two_speed_hybrid": costs["two_speed_hybrid"].total,
            "compositional_beats_two_speed": costs["pure_compositional"].total < costs["two_speed_hybrid"].total,
        })

    return {
        "seed_bases": F1_SEED_BASES,
        "all_roundtrip_and_conserved": all_roundtrip_and_conserved,
        "hypotheses": {
            "F1-H1": {"passed": all_roundtrip_and_conserved and all(h1_checks), "pass_count": sum(h1_checks), "total": len(h1_checks)},
            "F1-H2": {"passed": all_roundtrip_and_conserved and all(h2_checks), "pass_count": sum(h2_checks), "total": len(h2_checks)},
            "F1-H3": {"passed": all_roundtrip_and_conserved and all(h3_checks), "pass_count": sum(h3_checks), "total": len(h3_checks)},
            "F1-H4": {"passed": all(h4_checks), "pass_count": sum(h4_checks), "total": len(h4_checks)},
            "F1-H5": {"passed": all_roundtrip_and_conserved and all(h5_checks), "pass_count": sum(h5_checks), "total": len(h5_checks)},
        },
        "runs": runs,
        "diagnostic_high_maint_cache_20": maint_diag,
    }


def evaluate_frontier2() -> Dict[str, object]:
    res_4x4 = f2.score_all_conditions(seeds=F2_SEEDS_4X4, k1=4, k2=4)
    coop_3x4 = [f2.run_cooperative_contact_write_isolated(seed=s, k1=3, k2=4) for s in F2_SEEDS_3X4]

    # Relabeling invariance probe on held-out seed.
    rng = random.Random(F2_RELABEL_SEED)
    enc_a = f2.make_tribe_encoding(rng, 4, 4, "A", symbol_offset=10)
    enc_b = f2.make_tribe_encoding(rng, 4, 4, "B", symbol_offset=500)
    tag_rng = random.Random(F2_RELABEL_SEED + 1000)
    cache: Dict[object, str] = {}

    def wild_relabel(sym: object) -> str:
        if sym not in cache:
            cache[sym] = f"heldout_rel_{tag_rng.randrange(10**9)}_{len(cache)}"
        return cache[sym]

    enc_b_rel = f2.relabel_tribe_encoding(enc_b, wild_relabel, feature_perm=(2, 0, 1))
    rel_base = f2.run_cooperative_contact_write_isolated(
        seed=F2_RELABEL_SEED, k1=4, k2=4, enc_a=enc_a, enc_b=enc_b
    )
    rel_alt = f2.run_cooperative_contact_write_isolated(
        seed=F2_RELABEL_SEED, k1=4, k2=4, enc_a=enc_a, enc_b=enc_b_rel
    )
    relabel_invariant = rel_base == rel_alt

    def check_coop(row: Dict[str, object]) -> bool:
        return (
            bool(row["accidental_before_contact"])
            and not bool(row["accidental_feature_retained"])
            and _to_frac(row["zero_shot_transfer_acc"]) == Fraction(1, 1)
            and _to_frac(row["zero_shot_comm_acc"]) == Fraction(1, 1)
            and _to_frac(row["alignment_up_to_auto"]) == Fraction(1, 1)
            and _to_frac(row["zero_shot_transfer_acc"]) > _to_frac(row["holistic_zero_shot_acc"])
            and _to_frac(row["zero_shot_transfer_acc"]) > _to_frac(row["random_code_zero_shot_acc"])
            and int(row["probe_count"]) < int(row["full_table_size"])
        )

    h1_4x4 = [check_coop(r) for r in res_4x4["cooperative_contact_write_isolated"]]
    h1_3x4 = [check_coop(r) for r in coop_3x4]

    h2_checks = [
        bool(r["accidental_feature_retained"])
        and _to_frac(r["in_niche_transfer_acc"]) == Fraction(1, 1)
        and _to_frac(r["zero_shot_transfer_acc"]) == Fraction(0, 1)
        for r in res_4x4["isolated_single_tribe_niche"]
    ]
    h3_checks = [
        not bool(r["factored_cut_exists"])
        and int(r["collision_count"]) > 0
        and _to_frac(r["zero_shot_transfer_acc"]) == Fraction(0, 1)
        and _to_frac(r["alignment_up_to_auto"]) == Fraction(0, 1)
        for r in res_4x4["scrambled_coupled_world"]
    ]
    # Note: override rounds=120 to match PROTOCOL.md F2-H4.
    adv_120 = [f2.run_adversarial_zero_sum(seed=s, k1=4, k2=4, rounds=120) for s in F2_SEEDS_4X4]
    h4_checks = [
        _to_frac(r["sender_total_payoff"]) + _to_frac(r["receiver_total_payoff"]) == Fraction(1, 1)
        and int(r["distinct_tokens_emitted"]) == 1
        and _to_frac(r["alignment_up_to_auto"]) == Fraction(1, 4)
        and _to_frac(r["eval_decode_acc"]) < Fraction(1, 2)
        for r in adv_120
    ]

    return {
        "seeds_4x4": F2_SEEDS_4X4,
        "seeds_3x4": F2_SEEDS_3X4,
        "relabel_seed": F2_RELABEL_SEED,
        "relabel_invariant": relabel_invariant,
        "hypotheses": {
            "F2-H1": {
                "passed": relabel_invariant and all(h1_4x4) and all(h1_3x4),
                "pass_count_4x4": sum(h1_4x4),
                "total_4x4": len(h1_4x4),
                "pass_count_3x4": sum(h1_3x4),
                "total_3x4": len(h1_3x4),
                "relabel_invariant": relabel_invariant,
            },
            "F2-H2": {"passed": all(h2_checks), "pass_count": sum(h2_checks), "total": len(h2_checks)},
            "F2-H3": {"passed": all(h3_checks), "pass_count": sum(h3_checks), "total": len(h3_checks)},
            "F2-H4": {"passed": all(h4_checks), "pass_count": sum(h4_checks), "total": len(h4_checks)},
        },
        "conditions_4x4_default_rounds": {
            "cooperative_contact_write_isolated": res_4x4["cooperative_contact_write_isolated"],
            "isolated_single_tribe_niche": res_4x4["isolated_single_tribe_niche"],
            "scrambled_coupled_world": res_4x4["scrambled_coupled_world"],
        },
        "cooperative_3x4": coop_3x4,
        "adversarial_zero_sum_rounds_120": adv_120,
    }


def evaluate_frontier3() -> Dict[str, object]:
    dag = f3.default_provenance_dag()
    default_summary = f3.score_regimes(regimes=f3.default_regimes(), seeds=F3_SEEDS_DEFAULT, dag=dag)

    all_conserved = all(
        bool(metrics["all_cost_conserved"])
        for regime_map in default_summary.values()
        for metrics in regime_map.values()
    )

    # Boundary tie (M=2) and boundary open (M=3).
    tie_reg = f3.RegimeConfig(
        name="boundary_tie_M2",
        horizon=24,
        c_fast=1,
        c_slow=5,
        c_unpack=8,
        c_repair_unit=1,
        dwell_L=24,
        deadline_M=2,
        floor=1,
        p_fail_overt=40,
        p_breach_masked=500,
        overt_shift_steps=(),
        masked_drain_rate=1,
        audit_period_p=2,
    )
    open_reg = f3.RegimeConfig(
        name="boundary_open_M3",
        horizon=24,
        c_fast=1,
        c_slow=5,
        c_unpack=8,
        c_repair_unit=1,
        dwell_L=24,
        deadline_M=3,
        floor=1,
        p_fail_overt=40,
        p_breach_masked=500,
        overt_shift_steps=(),
        masked_drain_rate=1,
        audit_period_p=3,
    )
    boundary_summary = f3.score_regimes(regimes=[tie_reg, open_reg], seeds=F3_SEEDS_BOUNDARY, dag=dag)

    s1 = default_summary["stationary"]
    h1_ok = (
        all_conserved
        and _to_frac(s1["P1_PureOpaqueBleached"]["mean_total_cost"]) < _to_frac(s1["P4_ProactiveAuditTwoSpeed"]["mean_total_cost"])
        and _to_frac(s1["P1_PureOpaqueBleached"]["mean_total_cost"]) < _to_frac(s1["P2_PureCompositional"]["mean_total_cost"])
        and _to_frac(s1["P3_ReactiveTwoSpeed"]["mean_total_cost"]) == _to_frac(s1["P1_PureOpaqueBleached"]["mean_total_cost"])
    )

    s2 = default_summary["overt_periodic"]
    h2_ok = (
        all_conserved
        and _to_frac(s2["P1_PureOpaqueBleached"]["survival_rate"]) == Fraction(0)
        and _to_frac(s2["P3_ReactiveTwoSpeed"]["survival_rate"]) == Fraction(1)
        and _to_frac(s2["P4_ProactiveAuditTwoSpeed"]["survival_rate"]) == Fraction(1)
        and _to_frac(s2["P3_ReactiveTwoSpeed"]["mean_total_cost"]) < _to_frac(s2["P1_PureOpaqueBleached"]["mean_total_cost"])
        and _to_frac(s2["P3_ReactiveTwoSpeed"]["mean_total_cost"]) < _to_frac(s2["P2_PureCompositional"]["mean_total_cost"])
        and _to_frac(s2["P4_ProactiveAuditTwoSpeed"]["mean_total_cost"]) < _to_frac(s2["P1_PureOpaqueBleached"]["mean_total_cost"])
        and _to_frac(s2["P4_ProactiveAuditTwoSpeed"]["mean_total_cost"]) < _to_frac(s2["P2_PureCompositional"]["mean_total_cost"])
    )

    s3 = default_summary["masked_drain"]
    h3_ok = (
        all_conserved
        and _to_frac(s3["P1_PureOpaqueBleached"]["survival_rate"]) == Fraction(0)
        and _to_frac(s3["P3_ReactiveTwoSpeed"]["survival_rate"]) == Fraction(0)
        and _to_frac(s3["P3_ReactiveTwoSpeed"]["mean_unpack_count"]) == Fraction(0)
        and _to_frac(s3["P3_ReactiveTwoSpeed"]["mean_masked_breaches"]) == _to_frac(s3["P1_PureOpaqueBleached"]["mean_masked_breaches"])
        and _to_frac(s3["P4_ProactiveAuditTwoSpeed"]["survival_rate"]) == Fraction(1)
        and _to_frac(s3["P4_ProactiveAuditTwoSpeed"]["mean_total_cost"]) < _to_frac(s3["P2_PureCompositional"]["mean_total_cost"])
        and _to_frac(s3["P4_ProactiveAuditTwoSpeed"]["mean_unpack_count"]) == _to_frac(s3["P5_RandomUnpackControl"]["mean_unpack_count"])
        and _to_frac(s3["P4_ProactiveAuditTwoSpeed"]["survival_rate"]) > _to_frac(s3["P5_RandomUnpackControl"]["survival_rate"])
        and _to_frac(s3["P4_ProactiveAuditTwoSpeed"]["mean_total_cost"]) < _to_frac(s3["P5_RandomUnpackControl"]["mean_total_cost"])
    )

    s4 = default_summary["short_deadline_boundary"]
    bt = boundary_summary["boundary_tie_M2"]
    bo = boundary_summary["boundary_open_M3"]
    h4_ok = (
        all_conserved
        and _to_frac(s4["P2_PureCompositional"]["survival_rate"]) == Fraction(1)
        and _to_frac(s4["P4_ProactiveAuditTwoSpeed"]["survival_rate"]) == Fraction(1)
        and _to_frac(s4["P2_PureCompositional"]["mean_total_cost"]) < _to_frac(s4["P4_ProactiveAuditTwoSpeed"]["mean_total_cost"])
        and _to_frac(bt["P4_ProactiveAuditTwoSpeed"]["survival_rate"]) == Fraction(1)
        and _to_frac(bt["P4_ProactiveAuditTwoSpeed"]["mean_total_cost"]) == _to_frac(bt["P2_PureCompositional"]["mean_total_cost"])
        and _to_frac(bo["P4_ProactiveAuditTwoSpeed"]["survival_rate"]) == Fraction(1)
        and (_to_frac(bo["P2_PureCompositional"]["mean_total_cost"]) - _to_frac(bo["P4_ProactiveAuditTwoSpeed"]["mean_total_cost"])) == Fraction(32)
    )

    return {
        "seeds_default": F3_SEEDS_DEFAULT,
        "seeds_boundary": F3_SEEDS_BOUNDARY,
        "all_cost_conserved": all_conserved,
        "hypotheses": {
            "F3-H1": {"passed": h1_ok},
            "F3-H2": {"passed": h2_ok},
            "F3-H3": {"passed": h3_ok},
            "F3-H4": {"passed": h4_ok},
        },
        "default_regimes": default_summary,
        "boundary_regimes": boundary_summary,
    }


def main() -> int:
    if RESULTS_PATH.exists():
        print(f"REFUSED: {RESULTS_PATH.name} already exists (single-shot rule).", file=sys.stderr)
        return 2
    rc = freeze_mod.verify_manifest()
    if rc != 0:
        print("REFUSED: FREEZE-SPEC.json verification failed.", file=sys.stderr)
        return rc

    spec_hash = freeze_mod.sha256_file(freeze_mod.FREEZE_FILE)
    f1_res = evaluate_frontier1()
    f2_res = evaluate_frontier2()
    f3_res = evaluate_frontier3()

    all_hypotheses: Dict[str, bool] = {}
    for section in (f1_res["hypotheses"], f2_res["hypotheses"], f3_res["hypotheses"]):
        for h_id, h_data in section.items():
            all_hypotheses[h_id] = bool(h_data["passed"])

    payload = {
        "suite": "compression-frontiers-v1",
        "provenance": "author-built-synthetic",
        "epistemic_boundaries": [
            "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        ],
        "freeze_spec_sha256": spec_hash,
        "summary": {
            "hypotheses_passed": sum(1 for v in all_hypotheses.values() if v),
            "hypotheses_total": len(all_hypotheses),
            "all_passed": all(all_hypotheses.values()),
            "verdicts": all_hypotheses,
        },
        "frontier1": json_safe(f1_res),
        "frontier2": json_safe(f2_res),
        "frontier3": json_safe(f3_res),
    }
    RESULTS_PATH.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"WROTE {RESULTS_PATH.name} passed={payload['summary']['hypotheses_passed']}/{payload['summary']['hypotheses_total']} "
        f"freeze_sha256={spec_hash}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
