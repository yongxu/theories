#!/usr/bin/env python3
"""Pre-registered runner for EL1 (`experiments/evolutionary-liangzhi-lab/`).

Pure Python 3 stdlib (`-O`-safe, zero `assert`). Verifies SHA-256 hashes against
`FREEZE-SPEC.json`, runs locked held-out cohorts for E3 (`30001..30060`) and
E4 (`40001..40060`), computes exact non-parametric p-values & Wilson 95% CIs,
and emits `results.json`, `RESULTS.md`, and `trajectory_audit_spec.json`
for `tools/daoli.py audit-trajectory`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import statistics
import sys
from pathlib import Path
from typing import Any

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import sim_e3  # noqa: E402
import sim_e4  # noqa: E402

FREEZE_PATH = LAB_DIR / "FREEZE-SPEC.json"

E3_SEEDS = list(range(30001, 30061))  # N = 60
E4_SEEDS = list(range(40001, 40061))  # N = 60


def wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> list[float]:
    if n <= 0:
        return [0.0, 0.0]
    p = k / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return [round(max(0.0, center - half), 6), round(min(1.0, center + half), 6)]


def exact_one_sided_sign_p(wins: int, losses: int) -> float:
    """Exact binomial one-sided p-value P(Bin(wins+losses, 0.5) >= wins)."""
    n = wins + losses
    if n == 0:
        return 1.0
    total = 0
    for i in range(wins, n + 1):
        total += math.comb(n, i)
    return total / (2.0 ** n)


def mcnemar_one_sided_p(a_fail_b_pass: int, a_pass_b_fail: int) -> float:
    """One-sided exact McNemar test that arm A has strictly fewer failures than arm B.

    Here `b_fail_a_pass` = discordant pairs where B failed and A succeeded;
    `a_fail_b_pass` = discordant pairs where A failed and B succeeded.
    """
    return exact_one_sided_sign_p(a_pass_b_fail, a_fail_b_pass)


def verify_freeze() -> dict[str, Any]:
    if not FREEZE_PATH.is_file():
        raise FileNotFoundError(f"Missing {FREEZE_PATH}")
    freeze = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    for rel, expected_sha in freeze["files_sha256"].items():
        p = LAB_DIR / rel
        if not p.is_file():
            raise FileNotFoundError(f"Frozen file missing: {p}")
        got = hashlib.sha256(p.read_bytes()).hexdigest()
        if got != expected_sha:
            raise RuntimeError(f"Freeze SHA-256 mismatch for {rel}: got {got}, expected {expected_sha}")
    return freeze


def run_e3_cohort(seeds: list[int]) -> dict[str, Any]:
    by_regime: dict[str, list[dict[str, Any]]] = {}
    summary: dict[str, Any] = {}
    for reg in sim_e3.REGIMES:
        rows = [sim_e3.simulate_e3_run(s, reg) for s in seeds]
        by_regime[reg.name] = rows
        n = len(rows)
        mean_tribal = statistics.mean(r["final_shares"]["TribalGated"] for r in rows)
        mean_open = statistics.mean(r["final_shares"]["OpenResonant"] for r in rows)
        mean_free = statistics.mean(r["final_shares"]["FreeRider"] for r in rows)
        mean_res = statistics.mean(r["final_reserve"] for r in rows)
        surv_cnt = sum(1 for r in rows if r["survived"])
        healthy_end = sum(1 for r in rows if r["final_reserve"] > 2.0)
        summary[reg.name] = {
            "n": n,
            "mean_TribalGated": round(mean_tribal, 6),
            "mean_OpenResonant": round(mean_open, 6),
            "mean_FreeRider": round(mean_free, 6),
            "mean_final_reserve": round(mean_res, 6),
            "survived_no_dip_count": surv_cnt,
            "survived_no_dip_rate": round(surv_cnt / n, 6),
            "healthy_end_count": healthy_end,
            "healthy_end_rate": round(healthy_end / n, 6),
        }

    r_local = by_regime["R_LOCAL"]
    r_slow = by_regime["R_SLOW_COUPLED"]
    r_high = by_regime["R_HIGH_GATE_COST"]
    r_para = by_regime["R_PARASITE_FLOOD"]

    # H-E3-1: In R_LOCAL, TribalGated mean >= 0.45 and >= OpenResonant
    h1_pass = (
        summary["R_LOCAL"]["mean_TribalGated"] >= 0.45
        and summary["R_LOCAL"]["mean_TribalGated"] >= summary["R_LOCAL"]["mean_OpenResonant"]
    )

    # H-E3-2: In R_SLOW_COUPLED, OpenResonant > R_LOCAL (sign p < 0.01) & mean > 0.50 & healthy_end > R_PARASITE_FLOOD
    w2 = sum(1 for a, b in zip(r_slow, r_local) if a["final_shares"]["OpenResonant"] > b["final_shares"]["OpenResonant"])
    l2 = sum(1 for a, b in zip(r_slow, r_local) if a["final_shares"]["OpenResonant"] < b["final_shares"]["OpenResonant"])
    t2 = len(r_slow) - w2 - l2
    p2 = exact_one_sided_sign_p(w2, l2)
    h2_pass = (
        p2 < 0.01
        and summary["R_SLOW_COUPLED"]["mean_OpenResonant"] > 0.50
        and summary["R_SLOW_COUPLED"]["healthy_end_rate"] > summary["R_PARASITE_FLOOD"]["healthy_end_rate"]
    )

    # H-E3-3: In R_HIGH_GATE_COST, OpenResonant > TribalGated (sign p < 0.01)
    w3 = sum(1 for r in r_high if r["final_shares"]["OpenResonant"] > r["final_shares"]["TribalGated"])
    l3 = sum(1 for r in r_high if r["final_shares"]["OpenResonant"] < r["final_shares"]["TribalGated"])
    t3 = len(r_high) - w3 - l3
    p3 = exact_one_sided_sign_p(w3, l3)
    h3_pass = p3 < 0.01 and summary["R_HIGH_GATE_COST"]["mean_OpenResonant"] > 0.50

    # H-E3-4: NaiveOpen wall in R_PARASITE_FLOOD (< 0.10)
    h4_pass = summary["R_PARASITE_FLOOD"]["mean_OpenResonant"] < 0.10

    hypotheses = {
        "H-E3-1": {
            "passed": h1_pass,
            "mean_TribalGated": summary["R_LOCAL"]["mean_TribalGated"],
            "mean_OpenResonant": summary["R_LOCAL"]["mean_OpenResonant"],
        },
        "H-E3-2": {
            "passed": h2_pass,
            "wins": w2,
            "losses": l2,
            "ties": t2,
            "p_value": p2,
            "mean_OpenResonant_slow": summary["R_SLOW_COUPLED"]["mean_OpenResonant"],
            "healthy_end_slow": summary["R_SLOW_COUPLED"]["healthy_end_rate"],
            "healthy_end_parasite": summary["R_PARASITE_FLOOD"]["healthy_end_rate"],
        },
        "H-E3-3": {
            "passed": h3_pass,
            "wins": w3,
            "losses": l3,
            "ties": t3,
            "p_value": p3,
            "mean_OpenResonant_high_gate": summary["R_HIGH_GATE_COST"]["mean_OpenResonant"],
        },
        "H-E3-4": {
            "passed": h4_pass,
            "mean_NaiveOpen_parasite": summary["R_PARASITE_FLOOD"]["mean_OpenResonant"],
        },
    }
    return {"summary": summary, "hypotheses": hypotheses, "runs": by_regime}


def run_e4_cohort(seeds: list[int]) -> dict[str, Any]:
    scenarios = [sim_e4.generate_e4_scenario(s) for s in seeds]
    pt_runs = [sim_e4.simulate_e4_arm(sc, "PassThroughUnblocked") for sc in scenarios]
    total_triggers = sum(1 for r in pt_runs if r["triggered"])
    total_untriggered_steps = sum(r["untriggered_steps"] for r in pt_runs)
    matched_prob = total_triggers / max(1, total_untriggered_steps)

    by_arm: dict[str, list[dict[str, Any]]] = {"PassThroughUnblocked": pt_runs}
    for arm in sim_e4.ARMS:
        if arm == "PassThroughUnblocked":
            continue
        by_arm[arm] = [
            sim_e4.simulate_e4_arm(sc, arm, matched_random_prob=matched_prob)
            for sc in scenarios
        ]

    summary: dict[str, Any] = {}
    for arm in sim_e4.ARMS:
        rows = by_arm[arm]
        n = len(rows)
        coll_cnt = sum(1 for r in rows if r["collapsed"])
        trig_cnt = sum(1 for r in rows if r["triggered"])
        draining_rows = [r for r in rows if r["is_draining"]]
        benign_rows = [r for r in rows if not r["is_draining"]]
        tpr = sum(1 for r in draining_rows if r["triggered"]) / max(1, len(draining_rows))
        fpr = sum(1 for r in benign_rows if r["triggered"]) / max(1, len(benign_rows))
        youden_j = tpr - fpr
        summary[arm] = {
            "n": n,
            "n_draining": len(draining_rows),
            "n_benign": len(benign_rows),
            "collapse_count": coll_cnt,
            "collapse_rate": round(coll_cnt / n, 6),
            "collapse_ci95": wilson_ci(coll_cnt, n),
            "trigger_count": trig_cnt,
            "trigger_rate": round(trig_cnt / n, 6),
            "tpr": round(tpr, 6),
            "fpr": round(fpr, 6),
            "youden_j": round(youden_j, 6),
            "mean_final_reserve": round(statistics.mean(r["final_reserve"] for r in rows), 6),
            "mean_final_pass_weight": round(statistics.mean(r["final_pass_weight"] for r in rows), 6),
        }

    pt = by_arm["PassThroughUnblocked"]
    sb = by_arm["SelfBlindingNarrative"]
    rm = by_arm["RandomAlarmMatched"]
    db = by_arm["DelayedBlindWall"]

    # McNemar comparisons (PT vs SB, PT vs RM, PT vs DB)
    pt_fail_sb_pass = sum(1 for a, b in zip(pt, sb) if a["collapsed"] and not b["collapsed"])
    pt_pass_sb_fail = sum(1 for a, b in zip(pt, sb) if (not a["collapsed"]) and b["collapsed"])
    p_pt_vs_sb = mcnemar_one_sided_p(pt_fail_sb_pass, pt_pass_sb_fail)

    pt_fail_rm_pass = sum(1 for a, b in zip(pt, rm) if a["collapsed"] and not b["collapsed"])
    pt_pass_rm_fail = sum(1 for a, b in zip(pt, rm) if (not a["collapsed"]) and b["collapsed"])
    p_pt_vs_rm = mcnemar_one_sided_p(pt_fail_rm_pass, pt_pass_rm_fail)

    pt_fail_db_pass = sum(1 for a, b in zip(pt, db) if a["collapsed"] and not b["collapsed"])
    pt_pass_db_fail = sum(1 for a, b in zip(pt, db) if (not a["collapsed"]) and b["collapsed"])
    p_pt_vs_db = mcnemar_one_sided_p(pt_fail_db_pass, pt_pass_db_fail)

    h1_pass = (
        p_pt_vs_sb < 0.01
        and p_pt_vs_rm < 0.01
        and summary["PassThroughUnblocked"]["youden_j"] >= 0.50
        and abs(summary["RandomAlarmMatched"]["youden_j"]) <= 0.15
    )

    # H-E4-2: on draining runs of SelfBlindingNarrative (which actually experience late proxy drop),
    # raw somatic alarm leads macro proxy drop by >= 3 steps
    leads = [r["lead_time"] for r in sb if r["is_draining"] and r["lead_time"] is not None]
    med_lead = statistics.median(leads) if leads else 0.0
    lead_ge_3 = sum(1 for x in leads if x >= 3)
    lead_lt_3 = sum(1 for x in leads if x < 3)
    p_lead = exact_one_sided_sign_p(lead_ge_3, lead_lt_3) if leads else 1.0
    h2_pass = bool(leads) and med_lead >= 3.0 and p_lead < 0.01

    # H-E4-3: Competing-clocks wall DelayedBlindWall collapse >= 0.60 and strictly worse than PT
    h3_pass = summary["DelayedBlindWall"]["collapse_rate"] >= 0.60 and p_pt_vs_db < 0.01

    hypotheses = {
        "H-E4-1": {
            "passed": h1_pass,
            "matched_random_prob_per_step": round(matched_prob, 6),
            "pt_vs_sb_discordant": [pt_pass_sb_fail, pt_fail_sb_pass],
            "p_pt_vs_sb": p_pt_vs_sb,
            "pt_vs_rm_discordant": [pt_pass_rm_fail, pt_fail_rm_pass],
            "p_pt_vs_rm": p_pt_vs_rm,
            "youden_j_pt": summary["PassThroughUnblocked"]["youden_j"],
            "youden_j_rm": summary["RandomAlarmMatched"]["youden_j"],
        },
        "H-E4-2": {
            "passed": h2_pass,
            "n_draining_with_drop": len(leads),
            "median_lead_steps": med_lead,
            "lead_ge_3": lead_ge_3,
            "lead_lt_3": lead_lt_3,
            "p_value": p_lead,
        },
        "H-E4-3": {
            "passed": h3_pass,
            "delayed_collapse_rate": summary["DelayedBlindWall"]["collapse_rate"],
            "pt_vs_db_discordant": [pt_pass_db_fail, pt_fail_db_pass],
            "p_pt_vs_db": p_pt_vs_db,
        },
    }
    return {"summary": summary, "hypotheses": hypotheses, "runs": by_arm}


def build_trajectory_audit_spec(e4_res: dict[str, Any]) -> dict[str, Any]:
    """Build trajectory audit spec for `tools/daoli.py audit-trajectory`."""
    pt_runs = e4_res["runs"]["PassThroughUnblocked"]
    sb_runs = e4_res["runs"]["SelfBlindingNarrative"]
    return {
        "alpha": "1/20",
        "max_bet": "1/2",
        "streams": [
            {
                "name": "EL1_E4_PassThroughUnblocked_collapse_monitor",
                "premise_class": "finitely_refutable_early",
                "p0": "1/20",
                "outcomes": [1 if r["collapsed"] else 0 for r in pt_runs],
            },
            {
                "name": "EL1_E4_SelfBlindingNarrative_collapse_monitor",
                "premise_class": "finitely_refutable_early",
                "p0": "1/20",
                "outcomes": [1 if r["collapsed"] else 0 for r in sb_runs],
            },
            {
                "name": "EL1_E4_SelfBlinding_internal_channel_cone",
                "premise_class": "cone_unrefutable_from_inside",
                "witness_port_independent": False,
                "note": "Down-weighted self-blinding narrative cannot refute hidden drain from inside its attenuated channel.",
            },
        ],
    }


def render_markdown(results: dict[str, Any]) -> str:
    e3s = results["e3"]["summary"]
    e3h = results["e3"]["hypotheses"]
    e4s = results["e4"]["summary"]
    e4h = results["e4"]["hypotheses"]
    lines = [
        "# EL1 预注册计算压力实验室结果（`experiments/evolutionary-liangzhi-lab`）",
        "",
        f"- **冻结规范（`FREEZE-SPEC.json`）已校验**：`{results['freeze_verified']}`",
        f"- **E3 留出种子**：`30001..30060`（`N = {len(E3_SEEDS)}`）",
        f"- **E4 留出种子**：`40001..40060`（`N = {len(E4_SEEDS)}`）",
        "",
        "## 1. Experiment E3：多尺度演化模拟（`H1` vs. `H2`）",
        "",
        "| 生态制度（Regime） | `TribalGated` 末期占比 | `OpenResonant` 末期占比 | `FreeRider` 末期占比 | 末期均值储备 | 全程零跌破比例 | 末期健康比例 (`R > 2.0`) |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for name in ("R_LOCAL", "R_SLOW_COUPLED", "R_HIGH_GATE_COST", "R_PARASITE_FLOOD"):
        r = e3s[name]
        lines.append(
            f"| `{name}` | `{r['mean_TribalGated']:.4f}` | `{r['mean_OpenResonant']:.4f}` | "
            f"`{r['mean_FreeRider']:.4f}` | `{r['mean_final_reserve']:.2f}` | "
            f"`{r['survived_no_dip_count']}/{r['n']}` (`{r['survived_no_dip_rate']:.3f}`) | "
            f"`{r['healthy_end_count']}/{r['n']}` (`{r['healthy_end_rate']:.3f}`) |"
        )
    lines.extend(
        [
            "",
            "### E3 预注册假设裁决",
            f"- **`H-E3-1` (`{'PASS' if e3h['H-E3-1']['passed'] else 'FAIL'}`):** `R_LOCAL` 下 `TribalGated` 占比 `{e3h['H-E3-1']['mean_TribalGated']:.4f}` vs. `OpenResonant` `{e3h['H-E3-1']['mean_OpenResonant']:.4f}`。",
            f"- **`H-E3-2` (`{'PASS' if e3h['H-E3-2']['passed'] else 'FAIL'}`):** `R_SLOW_COUPLED` 下 `OpenResonant` 占比 `{e3h['H-E3-2']['mean_OpenResonant_slow']:.4f}` vs. `R_LOCAL`（配对符号检验 `{e3h['H-E3-2']['wins']}W/{e3h['H-E3-2']['losses']}L/{e3h['H-E3-2']['ties']}T`, `p = {e3h['H-E3-2']['p_value']:.3e}`）；末期健康率 `{e3h['H-E3-2']['healthy_end_slow']:.3f}` vs. `R_PARASITE_FLOOD` `{e3h['H-E3-2']['healthy_end_parasite']:.3f}`。",
            f"- **`H-E3-3` (`{'PASS' if e3h['H-E3-3']['passed'] else 'FAIL'}`):** `R_HIGH_GATE_COST` 下 `OpenResonant` 占比 `{e3h['H-E3-3']['mean_OpenResonant_high_gate']:.4f}`（配对 `{e3h['H-E3-3']['wins']}W/{e3h['H-E3-3']['losses']}L/{e3h['H-E3-3']['ties']}T`, `p = {e3h['H-E3-3']['p_value']:.3e}`）。",
            f"- **`H-E3-4` (`{'PASS' if e3h['H-E3-4']['passed'] else 'FAIL'}`):** `R_PARASITE_FLOOD` 下无底线 `NaiveOpen` 占比跌至 `{e3h['H-E3-4']['mean_NaiveOpen_parasite']:.4f}`（`< 0.10` 边界墙）。",
            "",
            "## 2. Experiment E4：自我致盲 *Maya* 压力实验与同频随机对照",
            "",
            "| 试验臂（Arm） | 崩溃数 / 总数 | 崩溃率 (Wilson 95% CI) | 触发率 | TPR | FPR | Youden's $J$ | 末期平均储备 | 末期平均穿透权重 |",
            "|---|---:|---|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for arm in sim_e4.ARMS:
        r = e4s[arm]
        lines.append(
            f"| `{arm}` | `{r['collapse_count']}/{r['n']}` | `{r['collapse_rate']:.4f}` (`[{r['collapse_ci95'][0]:.3f}, {r['collapse_ci95'][1]:.3f}]`) | "
            f"`{r['trigger_rate']:.4f}` | `{r['tpr']:.3f}` | `{r['fpr']:.3f}` | `{r['youden_j']:.3f}` | "
            f"`{r['mean_final_reserve']:.2f}` | `{r['mean_final_pass_weight']:.4f}` |"
        )
    lines.extend(
        [
            "",
            "### E4 预注册假设裁决",
            f"- **`H-E4-1` (`{'PASS' if e4h['H-E4-1']['passed'] else 'FAIL'}`):** `PassThroughUnblocked` vs. `SelfBlindingNarrative`（McNemar 不一致对 `{e4h['H-E4-1']['pt_vs_sb_discordant'][0]}–{e4h['H-E4-1']['pt_vs_sb_discordant'][1]}`, `p = {e4h['H-E4-1']['p_pt_vs_sb']:.3e}`），vs. `RandomAlarmMatched`（每步触发概率 `{e4h['H-E4-1']['matched_random_prob_per_step']:.4f}`，不一致对 `{e4h['H-E4-1']['pt_vs_rm_discordant'][0]}–{e4h['H-E4-1']['pt_vs_rm_discordant'][1]}`, `p = {e4h['H-E4-1']['p_pt_vs_rm']:.3e}`）；Youden's $J$ = `{e4h['H-E4-1']['youden_j_pt']:.3f}` vs. 随机对照 `{e4h['H-E4-1']['youden_j_rm']:.3f}`。",
            f"- **`H-E4-2` (`{'PASS' if e4h['H-E4-2']['passed'] else 'FAIL'}`):** 在暗耗轨迹上（`n = {e4h['H-E4-2']['n_draining_with_drop']}`），原始体感警报领先宏观代理下跌中位数为 `{e4h['H-E4-2']['median_lead_steps']:.1f}` 步（`>=3` 步 `{e4h['H-E4-2']['lead_ge_3']}/{e4h['H-E4-2']['n_draining_with_drop']}`, `p = {e4h['H-E4-2']['p_value']:.3e}`）。",
            f"- **`H-E4-3` (`{'PASS' if e4h['H-E4-3']['passed'] else 'FAIL'}`):** 延迟竞速墙 `DelayedBlindWall` 崩溃率 `{e4h['H-E4-3']['delayed_collapse_rate']:.4f}`（vs. `PassThroughUnblocked` 不一致对 `{e4h['H-E4-3']['pt_vs_db_discordant'][0]}–{e4h['H-E4-3']['pt_vs_db_discordant'][1]}`, `p = {e4h['H-E4-3']['p_pt_vs_db']:.3e}`）。",
            "",
            "> **Rule 2 范围说明：** 本实验室为可控合成动力学压力测试（Stratum 2 计算验证），严格证明上述形式机制在对应动力学下可复现并接受同频随机对照与 Youden's $J$ 审计，不替代人类发展心理学或神经影像实验（Paper 7 §6 `E1`/`E2`）。",
        ]
    )
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run pre-registered EL1 evolutionary & maya stress lab.")
    parser.add_argument("--verify-freeze", action="store_true", help="Verify FREEZE-SPEC.json SHA-256 before running.")
    args = parser.parse_args(argv)

    if args.verify_freeze:
        verify_freeze()

    e3_res = run_e3_cohort(E3_SEEDS)
    e4_res = run_e4_cohort(E4_SEEDS)
    payload = {
        "experiment": "EL1",
        "freeze_verified": bool(args.verify_freeze),
        "e3": e3_res,
        "e4": e4_res,
    }
    (LAB_DIR / "results.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    (LAB_DIR / "RESULTS.md").write_text(render_markdown(payload), encoding="utf-8")
    (LAB_DIR / "trajectory_audit_spec.json").write_text(
        json.dumps(build_trajectory_audit_spec(e4_res), indent=2) + "\n", encoding="utf-8"
    )
    print(render_markdown(payload))
    return 0


if __name__ == "__main__":
    sys.exit(main())
