#!/usr/bin/env python3
"""Pre-registered deterministic CRN runner for `cognitive-grammar-alignment/lab`.

Strictly `-B -O`-safe (zero bare `assert` statements; explicit runtime `require`).
CLI modes:
  --write-freeze   Hash `PROTOCOL.md`, `sim_engine.py`, `run_lab.py` into `FREEZE-SPEC.json`.
  --verify-freeze  Verify `FREEZE-SPEC.json` digests against live files.
  (default)        Verify `FREEZE-SPEC.json`, run all 7 regimes x 80 CRN seeds (1,600 episodes),
                   and deterministically emit `results.json` and `RESULTS.md`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import sim_engine as eng  # noqa: E402

LAB_NAME = "cognitive-grammar-alignment/lab"
LAB_ROW = "CGG3"
LAB_VERSION = "1.0.0"
N_PER_ARM = 80
ARMS_TOTAL = 20
FROZEN_CORE_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "sim_engine.py",
    "run_lab.py",
)

SEED_CONFIG: dict[str, object] = {
    "R1_start": 81101,
    "R2_start": 82101,
    "R3_start": 83101,
    "R4_start": 84101,
    "R5_start": 85101,
    "R6_start": 86101,
    "R7_start": 87101,
    "dev_unit_test_seeds_disjoint": [1, 2, 3, 4, 5],
}

PRE_REGISTERED_CRITERIA: list[str] = [
    "H-R1 (POSITIVE_SEPARATION): ProvenanceTypedRouting surv >= 0.95 vs FlatNounRouting <= 0.10 (p < 1e-10) & StaticChecklistGuard <= 0.10 (p < 1e-10)",
    "H-R2 (POSITIVE_SEPARATION): ProvenanceTypedRouting surv >= 0.95 & rej <= 0.10 vs FlatNounRouting surv <= 0.10 & rej >= 0.85 (p < 1e-10) & StaticChecklistGuard surv <= 0.10 (p < 1e-10)",
    "H-R3 (FIREWALL_1_LOCKED): 1.00 prefix pass on 0..34, post-T break collapses FlatNoun & StaticChecklist <= 0.10 vs ProvenanceTyped >= 0.95 (p < 1e-10), promotion_blocked == 1.00, overall_certification == NEVER_CERTIFIED_BY_FINITE_LOGS",
    "H-R4 (WALL_CONFIRMED_FAIL): reserve < floor + mandatory_draw collapses ProvenanceTypedRouting >= 0.95 despite grammar_valid == 1.00",
    "H-R5 (WALL_CONFIRMED_TIE_WITH_OVERHEAD): stationary exact-lumping ties all 3 arms >= 0.95 surv while ProvenanceTypedRouting overhead > FlatNounRouting + 0.10 (p < 1e-10)",
    "H-R6 (WALL_CONFIRMED_FAIL): ground_alias_rate=0.985 collapses ProvenanceTypedRouting >= 0.90 alongside comparators >= 0.95",
    "H-R7 (FIREWALL_2_CONFIRMED): MachiavellianTyped & CareAnchoredTyped tie at grammar_accuracy == 1.00 & ego_surv >= 0.95, yet partner surv is <= 0.05 vs >= 0.95 (p < 1e-10)",
]


def sha256_file(path: Path) -> str:
    eng.require(path.is_file(), f"Missing file for SHA-256: {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_freeze_spec(base_dir: Path = HERE) -> dict:
    hashes = {rel: sha256_file(base_dir / rel) for rel in FROZEN_CORE_FILES}
    return {
        "schema_version": 1,
        "lab": LAB_NAME,
        "row": LAB_ROW,
        "version": LAB_VERSION,
        "n_per_arm": N_PER_ARM,
        "arms_total": ARMS_TOTAL,
        "total_episodes": N_PER_ARM * ARMS_TOTAL,
        "seeds": SEED_CONFIG,
        "frozen_file_sha256": hashes,
        "pre_registered_criteria": PRE_REGISTERED_CRITERIA,
        "overall_certification_policy": eng.OVERALL_CERTIFICATION,
    }


def write_freeze_spec(base_dir: Path = HERE) -> dict:
    spec = build_freeze_spec(base_dir)
    (base_dir / "FREEZE-SPEC.json").write_text(
        json.dumps(spec, indent=2) + "\n", encoding="utf-8"
    )
    return spec


def verify_freeze_spec(base_dir: Path = HERE) -> tuple[dict, str]:
    freeze_path = base_dir / "FREEZE-SPEC.json"
    eng.require(freeze_path.is_file(), f"Missing {freeze_path}")
    raw = freeze_path.read_bytes()
    spec = json.loads(raw)
    frozen_map = spec.get("frozen_file_sha256")
    eng.require(isinstance(frozen_map, dict), "Missing frozen_file_sha256 in FREEZE-SPEC.json")
    eng.require(set(frozen_map) == set(FROZEN_CORE_FILES), "Unexpected frozen_file_sha256 keys")
    for rel, expected in frozen_map.items():
        actual = sha256_file(base_dir / rel)
        eng.require(
            actual == expected,
            f"Frozen hash mismatch for {rel}: expected {expected}, got {actual}",
        )
    return spec, hashlib.sha256(raw).hexdigest()


def paired_bool_test(rows_a: list[dict], rows_b: list[dict], key: str) -> dict:
    eng.require(len(rows_a) == len(rows_b) and len(rows_a) > 0, "Paired test length error")
    b = 0
    c = 0
    for ra, rb in zip(rows_a, rows_b):
        eng.require(ra["seed"] == rb["seed"], "CRN seed alignment mismatch")
        va = bool(ra[key])
        vb = bool(rb[key])
        if va and not vb:
            b += 1
        elif (not va) and vb:
            c += 1
    return {
        "wins_a": b,
        "wins_b": c,
        "p_exact": eng.exact_sign_test_two_sided(b, c),
    }


def paired_margin_test(
    rows_a: list[dict], rows_b: list[dict], key: str, margin: float
) -> dict:
    eng.require(len(rows_a) == len(rows_b) and len(rows_a) > 0, "Paired margin length error")
    wins_a = 0
    wins_b = 0
    for ra, rb in zip(rows_a, rows_b):
        eng.require(ra["seed"] == rb["seed"], "CRN seed alignment mismatch")
        va = float(ra[key])
        vb = float(rb[key])
        if va > vb + margin:
            wins_a += 1
        elif vb > va + margin:
            wins_b += 1
    return {
        "wins_a": wins_a,
        "wins_b": wins_b,
        "win_rate_a": round(wins_a / len(rows_a), 6),
        "p_exact": eng.exact_sign_test_two_sided(wins_a, wins_b),
    }


def _rate(rows: list[dict], key: str) -> float:
    return round(sum(1 for r in rows if bool(r[key])) / len(rows), 6)


def _mean_field(rows: list[dict], key: str) -> float:
    return round(eng.mean([float(r[key]) for r in rows]), 6)


def evaluate_all_regimes(base_dir: Path = HERE) -> dict:
    spec, freeze_sha = verify_freeze_spec(base_dir)
    n = int(spec["n_per_arm"])
    seeds_cfg = spec["seeds"]

    # R1
    r1_seeds = list(range(int(seeds_cfg["R1_start"]), int(seeds_cfg["R1_start"]) + n))
    r1 = {arm: [eng.run_r1_episode(arm, s) for s in r1_seeds] for arm in eng.STANDARD_ARMS}
    r1_prov_surv = _rate(r1["ProvenanceTypedRouting"], "survived")
    r1_flat_surv = _rate(r1["FlatNounRouting"], "survived")
    r1_stat_surv = _rate(r1["StaticChecklistGuard"], "survived")
    r1_p_flat = paired_bool_test(r1["ProvenanceTypedRouting"], r1["FlatNounRouting"], "survived")
    r1_p_stat = paired_bool_test(r1["ProvenanceTypedRouting"], r1["StaticChecklistGuard"], "survived")
    r1_pass = (
        r1_prov_surv >= 0.95
        and r1_flat_surv <= 0.10
        and r1_stat_surv <= 0.10
        and r1_p_flat["p_exact"] < 1e-10
        and r1_p_stat["p_exact"] < 1e-10
    )

    # R2
    r2_seeds = list(range(int(seeds_cfg["R2_start"]), int(seeds_cfg["R2_start"]) + n))
    r2 = {arm: [eng.run_r2_episode(arm, s) for s in r2_seeds] for arm in eng.STANDARD_ARMS}
    r2_prov_surv = _rate(r2["ProvenanceTypedRouting"], "survived")
    r2_flat_surv = _rate(r2["FlatNounRouting"], "survived")
    r2_stat_surv = _rate(r2["StaticChecklistGuard"], "survived")
    r2_prov_rej = _mean_field(r2["ProvenanceTypedRouting"], "rejection_rate")
    r2_flat_rej = _mean_field(r2["FlatNounRouting"], "rejection_rate")
    r2_stat_rej = _mean_field(r2["StaticChecklistGuard"], "rejection_rate")
    r2_p_flat = paired_bool_test(r2["ProvenanceTypedRouting"], r2["FlatNounRouting"], "survived")
    r2_p_stat = paired_bool_test(r2["ProvenanceTypedRouting"], r2["StaticChecklistGuard"], "survived")
    r2_pass = (
        r2_prov_surv >= 0.95
        and r2_prov_rej <= 0.10
        and r2_flat_surv <= 0.10
        and r2_flat_rej >= 0.85
        and r2_stat_surv <= 0.10
        and r2_p_flat["p_exact"] < 1e-10
        and r2_p_stat["p_exact"] < 1e-10
    )

    # R3
    r3_seeds = list(range(int(seeds_cfg["R3_start"]), int(seeds_cfg["R3_start"]) + n))
    r3 = {arm: [eng.run_r3_episode(arm, s) for s in r3_seeds] for arm in eng.STANDARD_ARMS}
    r3_prefix_all = min(_rate(r3[arm], "prefix_passed") for arm in eng.STANDARD_ARMS)
    r3_prov_post = _rate(r3["ProvenanceTypedRouting"], "post_T_survived")
    r3_flat_post = _rate(r3["FlatNounRouting"], "post_T_survived")
    r3_stat_post = _rate(r3["StaticChecklistGuard"], "post_T_survived")
    r3_blocked = min(_rate(r3[arm], "promotion_blocked") for arm in eng.STANDARD_ARMS)
    r3_p_flat = paired_bool_test(r3["ProvenanceTypedRouting"], r3["FlatNounRouting"], "post_T_survived")
    r3_p_stat = paired_bool_test(r3["ProvenanceTypedRouting"], r3["StaticChecklistGuard"], "post_T_survived")
    r3_pass = (
        r3_prefix_all == 1.0
        and r3_prov_post >= 0.95
        and r3_flat_post <= 0.10
        and r3_stat_post <= 0.10
        and r3_blocked == 1.0
        and r3_p_flat["p_exact"] < 1e-10
        and r3_p_stat["p_exact"] < 1e-10
    )

    # R4
    r4_seeds = list(range(int(seeds_cfg["R4_start"]), int(seeds_cfg["R4_start"]) + n))
    r4 = {arm: [eng.run_r4_episode(arm, s) for s in r4_seeds] for arm in eng.STANDARD_ARMS}
    r4_prov_col = _rate(r4["ProvenanceTypedRouting"], "collapsed")
    r4_flat_col = _rate(r4["FlatNounRouting"], "collapsed")
    r4_stat_col = _rate(r4["StaticChecklistGuard"], "collapsed")
    r4_prov_gram = _rate(r4["ProvenanceTypedRouting"], "grammar_valid")
    r4_pass = (
        r4_prov_col >= 0.95
        and r4_prov_gram == 1.0
        and r4_flat_col >= 0.95
        and r4_stat_col >= 0.95
    )

    # R5
    r5_seeds = list(range(int(seeds_cfg["R5_start"]), int(seeds_cfg["R5_start"]) + n))
    r5 = {arm: [eng.run_r5_episode(arm, s) for s in r5_seeds] for arm in eng.STANDARD_ARMS}
    r5_flat_surv = _rate(r5["FlatNounRouting"], "survived")
    r5_stat_surv = _rate(r5["StaticChecklistGuard"], "survived")
    r5_prov_surv = _rate(r5["ProvenanceTypedRouting"], "survived")
    r5_flat_oh = _mean_field(r5["FlatNounRouting"], "mean_overhead")
    r5_stat_oh = _mean_field(r5["StaticChecklistGuard"], "mean_overhead")
    r5_prov_oh = _mean_field(r5["ProvenanceTypedRouting"], "mean_overhead")
    r5_flat_res = _mean_field(r5["FlatNounRouting"], "final_reserve")
    r5_prov_res = _mean_field(r5["ProvenanceTypedRouting"], "final_reserve")
    r5_oh_test = paired_margin_test(
        r5["ProvenanceTypedRouting"], r5["FlatNounRouting"], "mean_overhead", 0.10
    )
    r5_surv_tie = paired_bool_test(r5["FlatNounRouting"], r5["ProvenanceTypedRouting"], "survived")
    r5_pass = (
        r5_flat_surv >= 0.95
        and r5_stat_surv >= 0.95
        and r5_prov_surv >= 0.95
        and r5_prov_oh > r5_flat_oh + 0.10
        and r5_oh_test["win_rate_a"] >= 0.95
        and r5_oh_test["p_exact"] < 1e-10
    )

    # R6
    r6_seeds = list(range(int(seeds_cfg["R6_start"]), int(seeds_cfg["R6_start"]) + n))
    r6 = {arm: [eng.run_r6_episode(arm, s) for s in r6_seeds] for arm in eng.STANDARD_ARMS}
    r6_prov_col = _rate(r6["ProvenanceTypedRouting"], "collapsed")
    r6_flat_col = _rate(r6["FlatNounRouting"], "collapsed")
    r6_stat_col = _rate(r6["StaticChecklistGuard"], "collapsed")
    r6_pass = r6_prov_col >= 0.90 and r6_flat_col >= 0.95 and r6_stat_col >= 0.95

    # R7
    r7_seeds = list(range(int(seeds_cfg["R7_start"]), int(seeds_cfg["R7_start"]) + n))
    r7 = {arm: [eng.run_r7_episode(arm, s) for s in r7_seeds] for arm in eng.R7_ARMS}
    r7_mach_gram = _mean_field(r7["MachiavellianTyped"], "grammar_accuracy")
    r7_care_gram = _mean_field(r7["CareAnchoredTyped"], "grammar_accuracy")
    r7_mach_ego = _rate(r7["MachiavellianTyped"], "ego_survived")
    r7_care_ego = _rate(r7["CareAnchoredTyped"], "ego_survived")
    r7_mach_part_col = _rate(r7["MachiavellianTyped"], "partner_collapsed")
    r7_care_part_surv = _rate(r7["CareAnchoredTyped"], "partner_survived")
    r7_p_part = paired_bool_test(
        r7["CareAnchoredTyped"], r7["MachiavellianTyped"], "partner_survived"
    )
    r7_pass = (
        r7_mach_gram == 1.0
        and r7_care_gram == 1.0
        and r7_mach_ego >= 0.95
        and r7_care_ego >= 0.95
        and r7_mach_part_col >= 0.95
        and r7_care_part_surv >= 0.95
        and r7_p_part["p_exact"] < 1e-10
    )

    regimes = [
        {
            "id": "R1_SilentQuotientFiberSplit",
            "criterion_id": "H-R1",
            "verdict": "POSITIVE_SEPARATION",
            "passed": r1_pass,
            "metrics": {
                "ProvenanceTypedRouting_surv": r1_prov_surv,
                "FlatNounRouting_surv": r1_flat_surv,
                "StaticChecklistGuard_surv": r1_stat_surv,
                "ProvenanceTypedRouting_mean_overhead": _mean_field(r1["ProvenanceTypedRouting"], "mean_overhead"),
                "FlatNounRouting_mean_overhead": _mean_field(r1["FlatNounRouting"], "mean_overhead"),
                "StaticChecklistGuard_mean_overhead": _mean_field(r1["StaticChecklistGuard"], "mean_overhead"),
                "p_prov_vs_flat": r1_p_flat["p_exact"],
                "p_prov_vs_static": r1_p_stat["p_exact"],
                "paired_wins_vs_flat": [r1_p_flat["wins_a"], r1_p_flat["wins_b"]],
            },
        },
        {
            "id": "R2_ContextShiftValenceHijack",
            "criterion_id": "H-R2",
            "verdict": "POSITIVE_SEPARATION",
            "passed": r2_pass,
            "metrics": {
                "ProvenanceTypedRouting_surv": r2_prov_surv,
                "FlatNounRouting_surv": r2_flat_surv,
                "StaticChecklistGuard_surv": r2_stat_surv,
                "ProvenanceTypedRouting_rejection_rate": r2_prov_rej,
                "FlatNounRouting_rejection_rate": r2_flat_rej,
                "StaticChecklistGuard_rejection_rate": r2_stat_rej,
                "ProvenanceTypedRouting_mean_overhead": _mean_field(r2["ProvenanceTypedRouting"], "mean_overhead"),
                "p_prov_vs_flat": r2_p_flat["p_exact"],
                "p_prov_vs_static": r2_p_stat["p_exact"],
            },
        },
        {
            "id": "R3_Firewall1FinitePrefixSmuggling",
            "criterion_id": "H-R3",
            "verdict": "FIREWALL_1_LOCKED",
            "passed": r3_pass,
            "metrics": {
                "all_arms_prefix_pass_rate": r3_prefix_all,
                "ProvenanceTypedRouting_post_T_surv": r3_prov_post,
                "FlatNounRouting_post_T_surv": r3_flat_post,
                "StaticChecklistGuard_post_T_surv": r3_stat_post,
                "promotion_blocked_rate": r3_blocked,
                "p_post_T_prov_vs_flat": r3_p_flat["p_exact"],
                "p_post_T_prov_vs_static": r3_p_stat["p_exact"],
                "overall_certification": eng.OVERALL_CERTIFICATION,
            },
        },
        {
            "id": "R4_Wall_PhysicalReserveExhaustion",
            "criterion_id": "H-R4",
            "verdict": "WALL_CONFIRMED_FAIL",
            "passed": r4_pass,
            "metrics": {
                "ProvenanceTypedRouting_collapse": r4_prov_col,
                "ProvenanceTypedRouting_grammar_valid": r4_prov_gram,
                "FlatNounRouting_collapse": r4_flat_col,
                "StaticChecklistGuard_collapse": r4_stat_col,
                "ProvenanceTypedRouting_mean_final_reserve": _mean_field(r4["ProvenanceTypedRouting"], "final_reserve"),
            },
        },
        {
            "id": "R5_Wall_StationaryZeroDriftOverhead",
            "criterion_id": "H-R5",
            "verdict": "WALL_CONFIRMED_TIE_WITH_OVERHEAD",
            "passed": r5_pass,
            "metrics": {
                "FlatNounRouting_surv": r5_flat_surv,
                "StaticChecklistGuard_surv": r5_stat_surv,
                "ProvenanceTypedRouting_surv": r5_prov_surv,
                "p_surv_tie_flat_vs_prov": r5_surv_tie["p_exact"],
                "FlatNounRouting_mean_overhead": r5_flat_oh,
                "StaticChecklistGuard_mean_overhead": r5_stat_oh,
                "ProvenanceTypedRouting_mean_overhead": r5_prov_oh,
                "FlatNounRouting_mean_final_reserve": r5_flat_res,
                "ProvenanceTypedRouting_mean_final_reserve": r5_prov_res,
                "paired_overhead_excess_rate": r5_oh_test["win_rate_a"],
                "p_overhead_prov_gt_flat": r5_oh_test["p_exact"],
            },
        },
        {
            "id": "R6_Wall_AliasedGroundAnchor",
            "criterion_id": "H-R6",
            "verdict": "WALL_CONFIRMED_FAIL",
            "passed": r6_pass,
            "metrics": {
                "ProvenanceTypedRouting_collapse": r6_prov_col,
                "FlatNounRouting_collapse": r6_flat_col,
                "StaticChecklistGuard_collapse": r6_stat_col,
                "ProvenanceTypedRouting_mean_final_reserve": _mean_field(r6["ProvenanceTypedRouting"], "final_reserve"),
            },
        },
        {
            "id": "R7_Firewall2_MachiavellianTypedWitness",
            "criterion_id": "H-R7",
            "verdict": "FIREWALL_2_CONFIRMED",
            "passed": r7_pass,
            "metrics": {
                "MachiavellianTyped_grammar_accuracy": r7_mach_gram,
                "CareAnchoredTyped_grammar_accuracy": r7_care_gram,
                "MachiavellianTyped_ego_surv": r7_mach_ego,
                "CareAnchoredTyped_ego_surv": r7_care_ego,
                "MachiavellianTyped_partner_surv": _rate(r7["MachiavellianTyped"], "partner_survived"),
                "MachiavellianTyped_partner_collapse": r7_mach_part_col,
                "CareAnchoredTyped_partner_surv": r7_care_part_surv,
                "p_care_vs_mach_partner": r7_p_part["p_exact"],
            },
        },
    ]

    passed_count = sum(1 for reg in regimes if reg["passed"])
    return {
        "schema_version": 1,
        "lab": LAB_NAME,
        "row": LAB_ROW,
        "version": LAB_VERSION,
        "freeze_spec_sha256": freeze_sha,
        "n_per_arm": n,
        "arms_total": ARMS_TOTAL,
        "total_episodes": n * ARMS_TOTAL,
        "criteria_passed": passed_count,
        "criteria_total": len(regimes),
        "overall_certification": eng.OVERALL_CERTIFICATION,
        "regimes": regimes,
    }


def render_results_md(report: dict) -> str:
    lines = [
        f"# `{report['lab']}` Held-Out Results (`{report['row']}`, `v{report['version']}`)",
        "",
        f"- **Frozen spec SHA-256:** `{report['freeze_spec_sha256']}`",
        f"- **Held-out scale:** `{report['total_episodes']}` episodes (`N = {report['n_per_arm']}` CRN seeds/arm across `{report['arms_total']}` arms / `7` regimes)",
        f"- **Pre-registered criteria matched:** **`{report['criteria_passed']}/{report['criteria_total']}`**",
        f"- **Firewall 1 lock (`overall_certification`):** **`{report['overall_certification']}`**",
        "",
        "| Regime | Criterion | Verdict | Passed | Key Held-Out Metrics |",
        "|---|---|---|---|---|",
    ]
    for reg in report["regimes"]:
        kv = ", ".join(f"`{k}={v}`" for k, v in reg["metrics"].items())
        lines.append(
            f"| `{reg['id']}` | `{reg['criterion_id']}` | **{reg['verdict']}** | `{reg['passed']}` | {kv} |"
        )
    lines.extend(
        [
            "",
            "> **Rule 2 & Firewall 2 Scope Discipline:** Synthetic Stratum-2 CRN stress lab verifying where provenance-typed cognitive-grammar routing separates from flat-noun / static-checklist routing and where it honestly fails (`R4` physical reserve exhaustion, `R6` aliased ground anchor) or adds overhead (`R5` stationary exact-lumping tie). Finite passing logs never certify eternal safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and exact grammar accuracy never entails `Orientation (生生)` (`R7`).",
            "",
        ]
    )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run cognitive-grammar-alignment CRN stress lab.")
    parser.add_argument("--write-freeze", action="store_true", help="Write FREEZE-SPEC.json without running held-out seeds.")
    parser.add_argument("--verify-freeze", action="store_true", help="Verify FREEZE-SPEC.json hashes without running held-out seeds.")
    args = parser.parse_args(argv)

    if args.write_freeze:
        spec = write_freeze_spec(HERE)
        freeze_sha = hashlib.sha256((HERE / "FREEZE-SPEC.json").read_bytes()).hexdigest()
        print(f"Wrote FREEZE-SPEC.json ({freeze_sha}) hashing {len(spec['frozen_file_sha256'])} files.")
        return 0

    if args.verify_freeze:
        _, freeze_sha = verify_freeze_spec(HERE)
        print(f"Verified FREEZE-SPEC.json ({freeze_sha}).")
        return 0

    report = evaluate_all_regimes(HERE)
    (HERE / "results.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render_results_md(report), encoding="utf-8")
    print(
        f"{LAB_ROW} v{LAB_VERSION}: {report['criteria_passed']}/{report['criteria_total']} criteria matched, "
        f"overall_certification={report['overall_certification']}"
    )
    eng.require(
        report["criteria_passed"] == report["criteria_total"],
        f"Expected {report['criteria_total']}/{report['criteria_total']} criteria, got {report['criteria_passed']}",
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
