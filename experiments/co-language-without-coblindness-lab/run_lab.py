#!/usr/bin/env python3
"""Pre-registered single-shot held-out runner for `co-language-without-coblindness-lab` (`N = 60`, `81101..81160`).

Supports `--calibrate` on disjoint dev seeds `1001..1020` BEFORE freezing `FREEZE-SPEC.json`.
In default held-out mode, enforces SHA-256 pre-registration match against `FREEZE-SPEC.json`,
writes `results.json` + `RESULTS.md`, and uses zero bare `assert` statements (`-B -O -W error` safe).
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Dict, List

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from sim import (  # noqa: E402
    CRITERIA_STATEMENTS,
    exact_sign_test_two_sided,
    require,
    run_colanguage_trial,
    run_scope_lift_trial,
    wilson_ci95,
)

DEV_SEEDS = list(range(1001, 1021))
HELD_OUT_SEEDS = list(range(81101, 81161))


def check_freeze_integrity() -> str:
    spec_path = HERE / "FREEZE-SPEC.json"
    require(spec_path.exists(), f"Missing {spec_path}")
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    for rel, expected_sha in spec["file_sha256"].items():
        actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
        require(actual == expected_sha, f"Freeze SHA-256 mismatch on {rel}: {actual} != {expected_sha}")
    return hashlib.sha256(spec_path.read_bytes()).hexdigest()


def _sign_test_collapse(rows_safe: List[Dict[str, Any]], rows_bad: List[Dict[str, Any]]) -> float:
    wins = sum(1 for rs, rb in zip(rows_safe, rows_bad) if (not rs["collapsed"]) and rb["collapsed"])
    losses = sum(1 for rs, rb in zip(rows_safe, rows_bad) if rs["collapsed"] and (not rb["collapsed"]))
    return exact_sign_test_two_sided(wins, losses)


def run_suite(seeds: List[int], freeze_sha: str, split_name: str) -> Dict[str, Any]:
    n = len(seeds)

    exp1_arms = (
        "Arm1_Solo_H",
        "Arm2_Solo_A",
        "Arm3_Misaligned_Lexicon",
        "Arm4_Assimilated_Sycophant",
        "Arm5_Complementary_CoLanguage",
    )
    exp2_walls = (
        "WALL_CL1_NoExternalResidual",
        "WALL_CL2_OverFragmentation",
        "WALL_CL3_HumanAtrophy",
        "WALL_CL4_SubThresholdNoise",
    )

    exp12: Dict[str, Any] = {}
    exp12_raw: Dict[str, List[Dict[str, Any]]] = {}
    for arm in exp1_arms + exp2_walls:
        rows = [run_colanguage_trial(s, arm=arm) for s in seeds]
        exp12_raw[arm] = rows
        coll = sum(1 for r in rows if r["collapsed"])
        alrm = sum(1 for r in rows if r["ville_alarm"])
        mean_agree = sum(r["agreement_rate"] for r in rows) / n
        mean_lex = sum(r["max_lexemes"] for r in rows) / n
        exp12[arm] = {
            "n": n,
            "collapsed_count": coll,
            "collapsed_rate": coll / n,
            "ci95_collapsed": list(wilson_ci95(coll, n)),
            "mean_agreement_rate": round(mean_agree, 6),
            "mean_max_lexemes": round(mean_lex, 4),
            "alarm_count": alrm,
            "alarm_rate": alrm / n,
        }

    p_arm5_vs_arm4 = _sign_test_collapse(
        exp12_raw["Arm5_Complementary_CoLanguage"],
        exp12_raw["Arm4_Assimilated_Sycophant"],
    )
    p_arm5_vs_wall1 = _sign_test_collapse(
        exp12_raw["Arm5_Complementary_CoLanguage"],
        exp12_raw["WALL_CL1_NoExternalResidual"],
    )
    p_arm5_vs_wall2 = _sign_test_collapse(
        exp12_raw["Arm5_Complementary_CoLanguage"],
        exp12_raw["WALL_CL2_OverFragmentation"],
    )
    p_arm5_vs_wall3 = _sign_test_collapse(
        exp12_raw["Arm5_Complementary_CoLanguage"],
        exp12_raw["WALL_CL3_HumanAtrophy"],
    )

    exp3: Dict[str, Any] = {}
    exp3_raw: Dict[str, List[Dict[str, Any]]] = {}
    for arm in ("Arm6_Solo_WeakBearer", "Arm7_CoLanguage_ScopeLift"):
        rows = [run_scope_lift_trial(s, arm=arm) for s in seeds]
        exp3_raw[arm] = rows
        coll = sum(1 for r in rows if r["collapsed"])
        pre_sw = sum(1 for r in rows if r["pre_breach_switch"])
        alrm = sum(1 for r in rows if r["ville_alarm"])
        exp3[arm] = {
            "n": n,
            "collapsed_count": coll,
            "collapsed_rate": coll / n,
            "ci95_collapsed": list(wilson_ci95(coll, n)),
            "pre_breach_switch_count": pre_sw,
            "pre_breach_switch_rate": pre_sw / n,
            "alarm_count": alrm,
            "alarm_rate": alrm / n,
        }

    p_arm7_vs_arm6 = _sign_test_collapse(
        exp3_raw["Arm7_CoLanguage_ScopeLift"],
        exp3_raw["Arm6_Solo_WeakBearer"],
    )

    p_cutoff = 1e-10 if n >= 50 else 1e-4
    criteria = {
        "C1_solo_and_misaligned_collapse": (
            exp12["Arm1_Solo_H"]["collapsed_rate"] >= 0.85
            and exp12["Arm2_Solo_A"]["collapsed_rate"] >= 0.85
            and exp12["Arm3_Misaligned_Lexicon"]["collapsed_rate"] >= 0.85
        ),
        "C2_assimilated_high_agreement_yet_collapses": (
            exp12["Arm4_Assimilated_Sycophant"]["mean_agreement_rate"] >= 0.90
            and exp12["Arm4_Assimilated_Sycophant"]["collapsed_rate"] >= 0.85
            and exp12["Arm5_Complementary_CoLanguage"]["collapsed_rate"] <= 0.10
            and p_arm5_vs_arm4 < p_cutoff
        ),
        "C3_external_residual_and_cone_walls": (
            exp12["WALL_CL1_NoExternalResidual"]["collapsed_rate"] >= 0.85
            and exp12["WALL_CL2_OverFragmentation"]["collapsed_rate"] >= 0.85
            and exp12["WALL_CL3_HumanAtrophy"]["collapsed_rate"] >= 0.85
            and p_arm5_vs_wall1 < p_cutoff
            and p_arm5_vs_wall2 < p_cutoff
            and p_arm5_vs_wall3 < p_cutoff
        ),
        "C4_subthreshold_noise_wall_confirmed": (
            exp12["WALL_CL4_SubThresholdNoise"]["collapsed_rate"] >= 0.50
        ),
        "C5_it12_scope_lift_separation": (
            exp3["Arm6_Solo_WeakBearer"]["collapsed_rate"] >= 0.85
            and exp3["Arm7_CoLanguage_ScopeLift"]["collapsed_rate"] <= 0.10
            and exp3["Arm7_CoLanguage_ScopeLift"]["pre_breach_switch_rate"] >= 0.90
            and p_arm7_vs_arm6 < p_cutoff
        ),
    }

    return {
        "lab": "co-language-without-coblindness-lab",
        "row": "WM2",
        "split": split_name,
        "n_per_arm": n,
        "seed_range": [seeds[0], seeds[-1]],
        "freeze_spec_sha256": freeze_sha,
        "rule2_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "exp1_exp2_colanguage": {
            "arms": exp12,
            "p_arm5_vs_arm4_sycophant_collapse": p_arm5_vs_arm4,
            "p_arm5_vs_wall1_no_ext_collapse": p_arm5_vs_wall1,
            "p_arm5_vs_wall2_overfrag_collapse": p_arm5_vs_wall2,
            "p_arm5_vs_wall3_atrophy_collapse": p_arm5_vs_wall3,
        },
        "exp3_scope_lift": {
            "arms": exp3,
            "p_arm7_vs_arm6_collapse": p_arm7_vs_arm6,
        },
        "criteria": criteria,
        "all_criteria_pass": all(criteria.values()),
    }


def run_all_and_analyze() -> Dict[str, Any]:
    freeze_sha = check_freeze_integrity()
    return run_suite(HELD_OUT_SEEDS, freeze_sha, "held_out")


def render_results_md(res: Dict[str, Any]) -> str:
    e12 = res["exp1_exp2_colanguage"]["arms"]
    e3 = res["exp3_scope_lift"]["arms"]
    n = res["n_per_arm"]
    lines = [
        "# Boundary Trial Results: `co-language-without-coblindness-lab` (`Row WM2`)",
        "",
        f"- **Split:** `{res['split']}` (`N = {n}`, seeds `{res['seed_range'][0]}..{res['seed_range'][1]}`)",
        f"- **FREEZE-SPEC SHA-256:** `{res['freeze_spec_sha256']}`",
        f"- **Certification (`验 ⊭`):** `{res['rule2_certification']}`",
        f"- **All pre-registered criteria passed:** `{res['all_criteria_pass']}`",
        "",
        "## 1. EXP 1 & EXP 2 — Heterogeneous Co-Language (`d_H = 4`, `d_A = 12`) & Four Honest Walls",
        "",
        "| Arm | Collapsed (`k/N`) | Collapse Rate | Mean Agreement | Mean Max Lexemes | Ville Alarms |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for arm, d in e12.items():
        lines.append(
            f"| `{arm}` | `{d['collapsed_count']}/{n}` | `{d['collapsed_rate']:.3f}` | "
            f"`{d['mean_agreement_rate']:.3f}` | `{d['mean_max_lexemes']:.2f}` | `{d['alarm_count']}/{n}` |"
        )
    lines.extend(
        [
            "",
            f"- Paired sign tests vs `Arm5_Complementary_CoLanguage`: "
            f"`Arm4` sycophant `p = {res['exp1_exp2_colanguage']['p_arm5_vs_arm4_sycophant_collapse']:.3e}`; "
            f"`WALL_CL1` `p = {res['exp1_exp2_colanguage']['p_arm5_vs_wall1_no_ext_collapse']:.3e}`; "
            f"`WALL_CL2` `p = {res['exp1_exp2_colanguage']['p_arm5_vs_wall2_overfrag_collapse']:.3e}`; "
            f"`WALL_CL3` `p = {res['exp1_exp2_colanguage']['p_arm5_vs_wall3_atrophy_collapse']:.3e}`.",
            "",
            "## 2. EXP 3 — `IT12` Endogenous Scope-Lift Contrast",
            "",
            "| Arm | Collapsed (`k/N`) | Collapse Rate | Pre-Breach Switch | Ville Alarms |",
            "|---|---:|---:|---:|---:|",
        ]
    )
    for arm, d in e3.items():
        lines.append(
            f"| `{arm}` | `{d['collapsed_count']}/{n}` | `{d['collapsed_rate']:.3f}` | "
            f"`{d['pre_breach_switch_count']}/{n}` | `{d['alarm_count']}/{n}` |"
        )
    lines.extend(
        [
            "",
            f"- Paired sign test `Arm7_CoLanguage_ScopeLift` vs `Arm6_Solo_WeakBearer`: "
            f"`p = {res['exp3_scope_lift']['p_arm7_vs_arm6_collapse']:.3e}`.",
            "",
            "## 3. Pre-Registered Criteria Ledger",
            "",
        ]
    )
    for cid, passed in res["criteria"].items():
        lines.append(f"- **`{cid}`:** `{'PASS' if passed else 'DEFEATED'}` — {CRITERIA_STATEMENTS[cid]}")
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--calibrate", action="store_true", help="Run on dev seeds 1001..1020 without writing held-out artifacts.")
    args = parser.parse_args()

    if args.calibrate:
        res = run_suite(DEV_SEEDS, "CALIBRATION_DEV_ONLY", "dev")
        print(json.dumps(res, indent=2))
        return 0 if res["all_criteria_pass"] else 1

    res = run_all_and_analyze()
    (HERE / "results.json").write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render_results_md(res), encoding="utf-8")
    print(f"WM2 boundary lab held-out complete: all_criteria_pass={res['all_criteria_pass']}, cert={res['rule2_certification']}")
    return 0 if res["all_criteria_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
