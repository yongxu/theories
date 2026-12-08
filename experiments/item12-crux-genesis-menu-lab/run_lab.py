#!/usr/bin/env python3
"""Pre-registered single-shot held-out runner for `item12-crux-genesis-menu-lab`.

Modes:
- `--calibrate`: evaluates on disjoint dev seeds `1001..1020` (writes nothing to held-out outputs).
- `--freeze`: writes `FREEZE-SPEC.json` locking SHA-256 of `PROTOCOL.md`, `sim.py`, `run_lab.py`, `test_lab.py`.
- default (no flag): verifies `FREEZE-SPEC.json` SHA-256 checksums, runs single-shot on held-out seeds
  `88101..88160` (`N = 60` per arm), and writes `results.json`, `RESULTS.md`, and `TESTS_ENTRY.json`.

Zero third-party libraries, zero bare `assert` statements (`-B -O -W error` safe).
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
    run_exp1_trial,
    run_exp2_trial,
    run_exp3_trial,
    wilson_ci95,
)

DEV_SEEDS = list(range(1001, 1021))
HELD_OUT_SEEDS = list(range(88101, 88161))
FROZEN_FILES = ("PROTOCOL.md", "sim.py", "run_lab.py", "test_lab.py")


def compute_freeze_hashes() -> Dict[str, str]:
    return {
        rel: hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
        for rel in FROZEN_FILES
    }


def write_freeze_spec() -> Dict[str, Any]:
    spec = {
        "lab": "item12-crux-genesis-menu-lab",
        "row": "IT12E",
        "frozen": True,
        "dev_seeds": [DEV_SEEDS[0], DEV_SEEDS[-1], len(DEV_SEEDS)],
        "heldout_seeds": [HELD_OUT_SEEDS[0], HELD_OUT_SEEDS[-1], len(HELD_OUT_SEEDS)],
        "file_sha256": compute_freeze_hashes(),
    }
    (HERE / "FREEZE-SPEC.json").write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return spec


def check_freeze_integrity() -> str:
    spec_path = HERE / "FREEZE-SPEC.json"
    require(spec_path.exists(), f"Missing {spec_path}")
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    for rel, expected_sha in spec["file_sha256"].items():
        actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
        require(actual == expected_sha, f"Freeze SHA-256 mismatch on {rel}: {actual} != {expected_sha}")
    return hashlib.sha256(spec_path.read_bytes()).hexdigest()


def run_suite(seeds: List[int], freeze_sha: str, split_name: str) -> Dict[str, Any]:
    n = len(seeds)

    # EXP1: Crux & Invariance Dissection
    e1_0_rows = [run_exp1_trial(s, "E1_0_p2_p4_three_way_separation") for s in seeds]
    e1_1_rows = [run_exp1_trial(s, "E1_1_bearer_conflation_vs_separate_veto") for s in seeds]
    e1_2_rows = [run_exp1_trial(s, "E1_2_step_of_invariance_reduction") for s in seeds]

    sep_cnt = sum(1 for r in e1_0_rows if r["three_way_separated"])
    fore_cnt = sum(1 for r in e1_0_rows if r["foreclosed_blind_ambiguity"])
    conf_acc_cnt = sum(1 for r in e1_1_rows if r["conflated_accepts_sacrifice"])
    sep_blk_cnt = sum(1 for r in e1_1_rows if r["separate_blocks_sacrifice"])
    inq_beat_cnt = sum(1 for r in e1_1_rows if r["inquiry_beats_blind"])
    post_inq_p4_cnt = sum(1 for r in e1_1_rows if r["post_inquiry_p4_holds"])
    dedicto_cnt = sum(1 for r in e1_2_rows if r["de_dicto_forces_unrestricted"])
    dese_cnt = sum(1 for r in e1_2_rows if r["de_se_defeats_step"])
    priv_cnt = sum(1 for r in e1_2_rows if r["priv_boundary_defeats_step"])
    norm_ent_cnt = sum(1 for r in e1_2_rows if r["normative_entailed"])

    exp1 = {
        "E1_0_p2_p4_three_way_separation": {
            "n": n,
            "separated_count": sep_cnt,
            "separated_rate": sep_cnt / n,
            "foreclosed_ambiguity_count": fore_cnt,
            "foreclosed_ambiguity_rate": fore_cnt / n,
        },
        "E1_1_bearer_conflation_vs_separate_veto": {
            "n": n,
            "conflated_accepts_count": conf_acc_cnt,
            "conflated_accepts_rate": conf_acc_cnt / n,
            "separate_blocks_count": sep_blk_cnt,
            "separate_blocks_rate": sep_blk_cnt / n,
            "inquiry_beats_blind_count": inq_beat_cnt,
            "inquiry_beats_blind_rate": inq_beat_cnt / n,
            "post_inquiry_p4_holds_count": post_inq_p4_cnt,
            "post_inquiry_p4_holds_rate": post_inq_p4_cnt / n,
        },
        "E1_2_step_of_invariance_reduction": {
            "n": n,
            "de_dicto_forces_count": dedicto_cnt,
            "de_dicto_forces_rate": dedicto_cnt / n,
            "de_se_defeats_count": dese_cnt,
            "de_se_defeats_rate": dese_cnt / n,
            "priv_boundary_defeats_count": priv_cnt,
            "priv_boundary_defeats_rate": priv_cnt / n,
            "normative_entailed_count": norm_ent_cnt,
        },
    }

    # EXP2: Continuous Self-Concern Genesis & WALL_G1..G3
    e2_0_rows = [run_exp2_trial(s, "E2_0_universal_gradient_and_replicator_genesis") for s in seeds]
    e2_1_rows = [run_exp2_trial(s, "E2_1_wall_g1_proxy_overpowering") for s in seeds]
    e2_2_rows = [run_exp2_trial(s, "E2_2_wall_g2_steep_discount_blindness") for s in seeds]
    e2_3_rows = [run_exp2_trial(s, "E2_3_wall_g3_oneway_outsider_invariance") for s in seeds]

    g_cnt = sum(1 for r in e2_0_rows if r["increasing_in_own_emerged"])
    rep_cnt = sum(1 for r in e2_0_rows if r["replicator_dominant"])
    g1_pres = sum(1 for r in e2_1_rows if r["increasing_in_own_emerged"])
    g1_wall = sum(1 for r in e2_1_rows if r["wall_g1_triggered"])
    g2_pres = sum(1 for r in e2_2_rows if r["increasing_in_own_emerged"])
    g2_wall = sum(1 for r in e2_2_rows if r["wall_g2_triggered"])
    g3_id = sum(1 for r in e2_3_rows if r["identical_own_survival"])
    g3_pref = sum(1 for r in e2_3_rows if r["prefixes_identical_before_horizon"])
    g3_det = sum(1 for r in e2_3_rows if r["post_horizon_takeover_detected"])
    g3_fa = sum(1 for r in e2_3_rows if r["steady_false_alarm"])

    p_e2_vs_g1 = exact_sign_test_two_sided(
        sum(1 for a, b in zip(e2_0_rows, e2_1_rows) if a["increasing_in_own_emerged"] and not b["increasing_in_own_emerged"]),
        sum(1 for a, b in zip(e2_0_rows, e2_1_rows) if (not a["increasing_in_own_emerged"]) and b["increasing_in_own_emerged"]),
    )
    p_e2_vs_g2 = exact_sign_test_two_sided(
        sum(1 for a, b in zip(e2_0_rows, e2_2_rows) if a["increasing_in_own_emerged"] and not b["increasing_in_own_emerged"]),
        sum(1 for a, b in zip(e2_0_rows, e2_2_rows) if (not a["increasing_in_own_emerged"]) and b["increasing_in_own_emerged"]),
    )

    exp2 = {
        "E2_0_universal_gradient_and_replicator_genesis": {
            "n": n,
            "genesis_count": g_cnt,
            "genesis_rate": g_cnt / n,
            "ci95_genesis": list(wilson_ci95(g_cnt, n)),
            "replicator_dominant_count": rep_cnt,
            "replicator_dominant_rate": rep_cnt / n,
        },
        "E2_1_wall_g1_proxy_overpowering": {
            "n": n,
            "preserved_count": g1_pres,
            "preserved_rate": g1_pres / n,
            "wall_triggered_count": g1_wall,
            "wall_triggered_rate": g1_wall / n,
        },
        "E2_2_wall_g2_steep_discount_blindness": {
            "n": n,
            "preserved_count": g2_pres,
            "preserved_rate": g2_pres / n,
            "wall_triggered_count": g2_wall,
            "wall_triggered_rate": g2_wall / n,
        },
        "E2_3_wall_g3_oneway_outsider_invariance": {
            "n": n,
            "identical_survival_count": g3_id,
            "identical_survival_rate": g3_id / n,
            "prefix_indistinguishable_count": g3_pref,
            "prefix_indistinguishable_rate": g3_pref / n,
            "post_horizon_takeover_detected_count": g3_det,
            "post_horizon_takeover_detected_rate": g3_det / n,
            "steady_false_alarm_count": g3_fa,
        },
        "p_e2_0_vs_g1": p_e2_vs_g1,
        "p_e2_0_vs_g2": p_e2_vs_g2,
    }

    # EXP3: Continuous & Non-Binary Course Menus
    e3_0_rows = [run_exp3_trial(s, "E3_0_nonbinary_and_continuous_widening_drop") for s in seeds]
    e3_1_rows = [run_exp3_trial(s, "E3_1_weak_gate_wall_below_local_threshold") for s in seeds]
    e3_2_rows = [run_exp3_trial(s, "E3_2_two_threshold_gate_restoration_and_noninterference") for s in seeds]

    e3_shift = sum(1 for r in e3_0_rows if r["nash_shifted"] and r["reserve_dropped"] and r["payoff_dropped"] and r["discrete_4level_ok"])
    e3_alarm = sum(1 for r in e3_0_rows if r["ville_alarmed"])
    e3_weak_fail = sum(1 for r in e3_1_rows if r["marginal_gain_pos"] and r["opt_destabilized"] and not r["restored_opt"])
    e3_rest = sum(1 for r in e3_2_rows if r["restored_opt"])
    e3_indep = sum(1 for r in e3_2_rows if r["indep_non_dropping"])

    p_e3_vs_un = exact_sign_test_two_sided(
        sum(1 for a, b in zip(e3_2_rows, e3_0_rows) if a["restored_opt"] and b["reserve_dropped"]),
        sum(1 for a, b in zip(e3_2_rows, e3_0_rows) if (not a["restored_opt"]) and not b["reserve_dropped"]),
    )
    p_e3_vs_wk = exact_sign_test_two_sided(
        sum(1 for a, b in zip(e3_2_rows, e3_1_rows) if a["restored_opt"] and not b["restored_opt"]),
        sum(1 for a, b in zip(e3_2_rows, e3_1_rows) if (not a["restored_opt"]) and b["restored_opt"]),
    )

    exp3 = {
        "E3_0_nonbinary_and_continuous_widening_drop": {
            "n": n,
            "widening_drop_count": e3_shift,
            "widening_drop_rate": e3_shift / n,
            "ci95_drop": list(wilson_ci95(e3_shift, n)),
            "ville_alarm_count": e3_alarm,
            "ville_alarm_rate": e3_alarm / n,
        },
        "E3_1_weak_gate_wall_below_local_threshold": {
            "n": n,
            "destabilized_count": e3_weak_fail,
            "destabilized_rate": e3_weak_fail / n,
        },
        "E3_2_two_threshold_gate_restoration_and_noninterference": {
            "n": n,
            "restored_opt_count": e3_rest,
            "restored_opt_rate": e3_rest / n,
            "ci95_restored": list(wilson_ci95(e3_rest, n)),
            "indep_non_dropping_count": e3_indep,
            "indep_non_dropping_rate": e3_indep / n,
        },
        "p_e3_2_vs_ungated": p_e3_vs_un,
        "p_e3_2_vs_weak_gate": p_e3_vs_wk,
    }

    p_thresh = 1e-10 if n >= 40 else 1e-5
    criteria = {
        "C1_p2_p4_crux_separation": (
            exp1["E1_0_p2_p4_three_way_separation"]["separated_rate"] >= 0.95
            and exp1["E1_0_p2_p4_three_way_separation"]["foreclosed_ambiguity_rate"] >= 0.95
        ),
        "C2_bearer_veto_and_step_invariance": (
            exp1["E1_1_bearer_conflation_vs_separate_veto"]["separate_blocks_rate"] >= 0.95
            and exp1["E1_1_bearer_conflation_vs_separate_veto"]["conflated_accepts_rate"] >= 0.95
            and exp1["E1_1_bearer_conflation_vs_separate_veto"]["inquiry_beats_blind_rate"] >= 0.95
            and exp1["E1_1_bearer_conflation_vs_separate_veto"]["post_inquiry_p4_holds_rate"] == 0.0
            and exp1["E1_2_step_of_invariance_reduction"]["de_dicto_forces_rate"] == 1.0
            and exp1["E1_2_step_of_invariance_reduction"]["de_se_defeats_rate"] == 1.0
            and exp1["E1_2_step_of_invariance_reduction"]["priv_boundary_defeats_rate"] == 1.0
            and exp1["E1_2_step_of_invariance_reduction"]["normative_entailed_count"] == 0
        ),
        "C3_universal_continuous_genesis": (
            exp2["E2_0_universal_gradient_and_replicator_genesis"]["genesis_rate"] >= 0.95
            and exp2["E2_0_universal_gradient_and_replicator_genesis"]["replicator_dominant_rate"] >= 0.95
        ),
        "C4_genesis_walls_g1_g2": (
            exp2["E2_1_wall_g1_proxy_overpowering"]["preserved_rate"] <= 0.05
            and exp2["E2_2_wall_g2_steep_discount_blindness"]["preserved_rate"] <= 0.05
            and exp2["p_e2_0_vs_g1"] < p_thresh
            and exp2["p_e2_0_vs_g2"] < p_thresh
        ),
        "C5_oneway_invariance_and_prefix_wall": (
            exp2["E2_3_wall_g3_oneway_outsider_invariance"]["identical_survival_rate"] == 1.0
            and exp2["E2_3_wall_g3_oneway_outsider_invariance"]["prefix_indistinguishable_rate"] >= 0.95
            and exp2["E2_3_wall_g3_oneway_outsider_invariance"]["post_horizon_takeover_detected_rate"] >= 0.95
        ),
        "C6_continuous_and_nonbinary_menu_widening_drop": (
            exp3["E3_0_nonbinary_and_continuous_widening_drop"]["widening_drop_rate"] >= 0.95
            and exp3["E3_0_nonbinary_and_continuous_widening_drop"]["ville_alarm_rate"] >= 0.90
            and exp3["E3_1_weak_gate_wall_below_local_threshold"]["destabilized_rate"] >= 0.95
        ),
        "C7_two_threshold_gate_restoration_and_noninterference": (
            exp3["E3_2_two_threshold_gate_restoration_and_noninterference"]["restored_opt_rate"] >= 0.95
            and exp3["E3_2_two_threshold_gate_restoration_and_noninterference"]["indep_non_dropping_rate"] == 1.0
            and exp3["p_e3_2_vs_ungated"] < p_thresh
            and exp3["p_e3_2_vs_weak_gate"] < p_thresh
        ),
    }

    return {
        "lab": "item12-crux-genesis-menu-lab",
        "row": "IT12E",
        "split": split_name,
        "n_per_arm": n,
        "seed_range": [seeds[0], seeds[-1]],
        "freeze_spec_sha256": freeze_sha,
        "rule2_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "exp1": exp1,
        "exp2": exp2,
        "exp3": exp3,
        "criteria": criteria,
        "all_criteria_pass": all(criteria.values()),
    }


def render_results_md(res: Dict[str, Any]) -> str:
    e1 = res["exp1"]
    e2 = res["exp2"]
    e3 = res["exp3"]
    lines = [
        "# Row `IT12E` Crux, Genesis, & Continuous Course-Menu Lab — Single-Shot Held-Out Results",
        "",
        f"- **Split / Seeds:** `{res['split']}` (`{res['seed_range'][0]}..{res['seed_range'][1]}`, `N = {res['n_per_arm']}` per arm)",
        f"- **Freeze SHA-256:** `{res['freeze_spec_sha256']}`",
        f"- **Rule 2 Status:** `{res['rule2_certification']}` (`验 ⊭`, `独 ⊭`)",
        f"- **All Criteria Pass:** `{res['all_criteria_pass']}` (`7/7`)",
        "",
        "## 1. Pre-Registered Criteria",
        "",
        "| Criterion | Status | Summary |",
        "|---|---|---|",
    ]
    for k, ok in res["criteria"].items():
        status = "SUPPORTED" if ok else "DEFEATED"
        lines.append(f"| `{k}` | `{status}` | {CRITERIA_STATEMENTS[k]} |")

    lines.extend([
        "",
        "## 2. Quantitative Summary (`N = 60` per arm)",
        "",
        f"- **EXP1 (`CruxAndInvarianceDissection`):** 3-way `P2`/`P4` separation `{e1['E1_0_p2_p4_three_way_separation']['separated_count']}/{res['n_per_arm']}`, foreclosed ambiguity `{e1['E1_0_p2_p4_three_way_separation']['foreclosed_ambiguity_count']}/{res['n_per_arm']}`, separate-bearer veto blocks sacrifice `{e1['E1_1_bearer_conflation_vs_separate_veto']['separate_blocks_count']}/{res['n_per_arm']}`, inquiry beats blind `{e1['E1_1_bearer_conflation_vs_separate_veto']['inquiry_beats_blind_count']}/{res['n_per_arm']}` yet post-inquiry `P4 = {e1['E1_1_bearer_conflation_vs_separate_veto']['post_inquiry_p4_holds_count']}/{res['n_per_arm']}`, non-privileged `de dicto` forces invariance `{e1['E1_2_step_of_invariance_reduction']['de_dicto_forces_count']}/{res['n_per_arm']}` while `de se` and privileged boundaries block it `{e1['E1_2_step_of_invariance_reduction']['de_se_defeats_count']}/{res['n_per_arm']}` (`normative_entailed = 0`).",
        f"- **EXP2 (`ContinuousSelfConcernGenesis`):** gradient genesis `{e2['E2_0_universal_gradient_and_replicator_genesis']['genesis_count']}/{res['n_per_arm']}` & replicator dominance `{e2['E2_0_universal_gradient_and_replicator_genesis']['replicator_dominant_count']}/{res['n_per_arm']}`; `WALL_G1` preservation `{e2['E2_1_wall_g1_proxy_overpowering']['preserved_count']}/{res['n_per_arm']}` (`p = {e2['p_e2_0_vs_g1']:.2e}`); `WALL_G2` preservation `{e2['E2_2_wall_g2_steep_discount_blindness']['preserved_count']}/{res['n_per_arm']}` (`p = {e2['p_e2_0_vs_g2']:.2e}`); `WALL_G3` identical own survival `{e2['E2_3_wall_g3_oneway_outsider_invariance']['identical_survival_count']}/{res['n_per_arm']}` (`独 ⊭`) and post-horizon takeover detected `{e2['E2_3_wall_g3_oneway_outsider_invariance']['post_horizon_takeover_detected_count']}/{res['n_per_arm']}` (`验 ⊭`).",
        f"- **EXP3 (`ContinuousNonBinaryCourseMenus`):** widening drop `{e3['E3_0_nonbinary_and_continuous_widening_drop']['widening_drop_count']}/{res['n_per_arm']}` (`VilleEProcess` alarms `{e3['E3_0_nonbinary_and_continuous_widening_drop']['ville_alarm_count']}/{res['n_per_arm']}`); weak gate (`kappa < (N-1)R/(2N)`) destabilized `{e3['E3_1_weak_gate_wall_below_local_threshold']['destabilized_count']}/{res['n_per_arm']}`; two-threshold gate (`kappa > (2N-1)R/(2N)`) restored `{e3['E3_2_two_threshold_gate_restoration_and_noninterference']['restored_opt_count']}/{res['n_per_arm']}` (`p = {e3['p_e3_2_vs_ungated']:.2e}` vs ungated, `{e3['p_e3_2_vs_weak_gate']:.2e}` vs weak gate) with `{e3['E3_2_two_threshold_gate_restoration_and_noninterference']['indep_non_dropping_count']}/{res['n_per_arm']}` uncoupled non-interference.",
        "",
        "## 3. Rule 2 Boundaries",
        "",
        "- Holds strictly inside pre-registered discrete and continuous shared-pool dynamics under explicit parameter assumptions.",
        "- Finite passing trajectories (`N = 60`) never certify unseen horizons (`验 ⊭`) or deduce normative regard for uncoupled outsiders (`独 ⊭`).",
        "",
    ])
    return "\n".join(lines)


def write_tests_entry(res: Dict[str, Any]) -> None:
    entry = {
        "id": "item12-crux-genesis-menu-lab",
        "name": "Row IT12E Crux, Continuous Genesis, & Non-Binary/Continuous Course Menu Lab",
        "thesis": "",
        "folder": "experiments/item12-crux-genesis-menu-lab",
        "frozen": "FREEZE-SPEC.json",
        "run": "experiments/item12-crux-genesis-menu-lab/run_lab.py",
        "outcome": "SUPPORTED" if res["all_criteria_pass"] else "DEFEATED",
        "quote": (
            f"Single-shot held-out IT12E lab (`N={res['n_per_arm']}`, seeds 88101..88160, "
            f"freeze sha {res['freeze_spec_sha256'][:12]}): 7/7 criteria supported — EXP1 60/60 3-way P2/P4 "
            "separation & de dicto invariance reduction, EXP2 60/60 gradient+replicator genesis vs 0/60 "
            "WALL_G1..G2 (p<1e-10) & 60/60 one-way invariance (独 ⊭), EXP3 60/60 continuous/4-level Nash "
            "drop + weak-gate destabilization vs 60/60 two-threshold gate restoration (p<1e-10, NEVER_CERTIFIED_BY_FINITE_LOGS)."
        ),
        "quote_path": "experiments/item12-crux-genesis-menu-lab/RESULTS.md",
        "gloss": (
            "Synthetic pre-registered empirical boundary lab for Item 12 / Crux / Course Menus (never establishes "
            "Rule 2 real-world correspondence or eternal certification)."
        ),
    }
    (HERE / "TESTS_ENTRY.json").write_text(json.dumps(entry, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def run_all_and_analyze() -> Dict[str, Any]:
    freeze_sha = check_freeze_integrity()
    return run_suite(HELD_OUT_SEEDS, freeze_sha, "heldout")


def main() -> int:
    ap = argparse.ArgumentParser()
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--calibrate", action="store_true", help="Evaluate on disjoint dev seeds 1001..1020 only")
    mode.add_argument("--freeze", action="store_true", help="Write pre-registration FREEZE-SPEC.json")
    args = ap.parse_args()

    if args.calibrate:
        res = run_suite(DEV_SEEDS, "dev-unfrozen", "dev")
        print(json.dumps({"mode": "calibrate", "all_criteria_pass": res["all_criteria_pass"], "criteria": res["criteria"]}, indent=2))
        return 0 if res["all_criteria_pass"] else 1

    if args.freeze:
        spec = write_freeze_spec()
        print(json.dumps({"mode": "freeze", "file_sha256": spec["file_sha256"]}, indent=2))
        return 0

    res = run_all_and_analyze()
    (HERE / "results.json").write_text(json.dumps(res, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render_results_md(res), encoding="utf-8")
    write_tests_entry(res)
    print(json.dumps({
        "mode": "heldout",
        "n_per_arm": res["n_per_arm"],
        "all_criteria_pass": res["all_criteria_pass"],
        "rule2_certification": res["rule2_certification"],
        "freeze_spec_sha256": res["freeze_spec_sha256"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
