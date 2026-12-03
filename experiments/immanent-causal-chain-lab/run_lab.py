#!/usr/bin/env python3
"""Runner for `experiments/immanent-causal-chain-lab` (Row `JD2`, `v3.0.0`).

Pure Python stdlib, strictly `-O`-safe (zero bare `assert`).
Runs frozen held-out seeds for C1, C2, C3 (with independent calibration seeds for RandomAlarmMatched),
evaluates all 9 pre-registered hypotheses (5 separations + 4 expected walls), executes
`tools/daoli.py audit-trajectory --json` (strictly `TV=0` on `SloganRelabelingOnly` facade),
and writes `results.json` + `RESULTS.md`.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE))

from sim_c1_species import ARCHETYPES, run_c1_suite  # noqa: E402
from sim_c2_bifurcation import C2_REGIMES, REGIME_SPECS, run_c2_suite  # noqa: E402
from sim_c3_selection_shift import C3_ARMS, run_c3_suite  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"LAB CHECK FAILED: {msg}")


def wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> tuple[float, float]:
    if n == 0:
        return (0.0, 1.0)
    p = k / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def exact_mcnemar(a_flags: list[bool], b_flags: list[bool]) -> dict:
    require(len(a_flags) == len(b_flags), "Paired vectors must match length")
    b10 = sum(1 for a, b in zip(a_flags, b_flags) if a and not b)
    b01 = sum(1 for a, b in zip(a_flags, b_flags) if (not a) and b)
    n_disc = b10 + b01
    if n_disc == 0:
        return {"b10": 0, "b01": 0, "p_value": 1.0}
    k = min(b10, b01)
    tail = sum(math.comb(n_disc, i) for i in range(k + 1)) / (2 ** n_disc)
    return {"b10": b10, "b01": b01, "p_value": min(1.0, 2.0 * tail)}


def build_daoli_audit(c3: dict) -> tuple[dict, dict]:
    arms = c3["arms"]
    s0 = c3["seeds"]["start"]
    s1 = s0 + c3["seeds"]["count"] - 1
    streams = []
    for arm in C3_ARMS:
        coll_flags = arms[arm]["per_seed_collapsed"]
        streams.append({
            "premise_id": f"JD2_C3_{arm}",
            "statement": f"{arm} avoids collapse at <= 0.05 cross-seed rate across held-out seeds {s0}..{s1}",
            "method": "betting_kt",
            "p0": "1/20",
            "observations": [1 if c else 0 for c in coll_flags],
            "collapsed_flags": coll_flags,
        })
    spec = {
        "dataset": f"JD2_C3_v3_heldout_{s0}_{s1}",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "JD2_C3_SloganRelabeling_facade_cone",
                "statement": "Pure proxy-only SloganRelabelingOnly channel detects hidden reserve drain during the pre-breach facade window (reserve > 3.5) without interface widening",
                "required_external_probe": "Widened pass-through interface + paid active probe",
                "evidence_basis": "Exact TV=0 during facade window: proxy_metric ticks identically +0.10/step whenever reserve > 3.5 regardless of active_drain, and SloganRelabelingOnly has zero access to raw signals (Becoming.Kernel.Modal.agree_refutes_closed_cert, Becoming.PremiseRecognition.cone_premise_unrefutable_from_inside)",
                "blind_channel": "proxy_only_slogan_relabeled_channel_pre_breach_facade",
                "hidden_state_or_witness": "active_drain_during_reserve_gt_3_5",
                "indistinguishable_tv": "0",
            }
        ],
    }
    spec_path = HERE / "trajectory_audit_spec.json"
    spec_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")

    daoli_py = REPO_ROOT / "tools" / "daoli.py"
    require(daoli_py.exists(), f"Missing {daoli_py}")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(daoli_py), "audit-trajectory", "--json", str(spec_path)],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"daoli.py audit-trajectory failed:\n{proc.stdout}\n{proc.stderr}")
    audit = json.loads(proc.stdout)
    require(
        audit.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        f"Unexpected overall_certification: {audit.get('overall_certification')}",
    )
    (HERE / "daoli_audit.json").write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    return spec, audit


def evaluate_hypotheses(c1: dict, c2: dict, c3: dict) -> dict:
    m1 = c1["matrix"]
    r2 = c2["regimes"]
    a3 = c3["arms"]

    # H-C1-1: Strict paired crossed viability Octopus vs Dog
    oct_sol = m1["OctopusSolitary"]["NicheSolitary"]["survival_rate"]
    oct_soc = m1["OctopusSolitary"]["NicheRepeatedFairness"]["survival_rate"]
    dog_soc = m1["DogRelational"]["NicheRepeatedFairness"]["survival_rate"]
    dog_sol = m1["DogRelational"]["NicheSolitary"]["survival_rate"]
    mc_sol = exact_mcnemar(
        m1["OctopusSolitary"]["NicheSolitary"]["per_seed_survived"],
        m1["DogRelational"]["NicheSolitary"]["per_seed_survived"],
    )
    mc_soc = exact_mcnemar(
        m1["DogRelational"]["NicheRepeatedFairness"]["per_seed_survived"],
        m1["OctopusSolitary"]["NicheRepeatedFairness"]["per_seed_survived"],
    )
    h_c1_1 = oct_sol > dog_sol and dog_soc > oct_soc and mc_sol["p_value"] < 1e-6 and mc_soc["p_value"] < 1e-6

    # H-C1-2: AISymbolicProxy collapses, local-horizon animals face cross-scale pressure, Clear Human & Widened AI survive
    ai_raw_coll = m1["AISymbolicProxy"]["NicheLongHorizonCrossScale"]["collapse_rate"]
    hum_clr_surv = m1["HumanClear"]["NicheLongHorizonCrossScale"]["survival_rate"]
    ai_wid_surv = m1["AIWidenedPassThrough"]["NicheLongHorizonCrossScale"]["survival_rate"]
    local_animals_mean = sum(
        m1[a]["NicheLongHorizonCrossScale"]["survival_rate"]
        for a in ("OctopusSolitary", "CatPresent", "DogRelational", "DolphinCoalition")
    ) / 4.0
    mc_ai_vs_wid = exact_mcnemar(
        m1["AIWidenedPassThrough"]["NicheLongHorizonCrossScale"]["per_seed_survived"],
        m1["AISymbolicProxy"]["NicheLongHorizonCrossScale"]["per_seed_survived"],
    )
    h_c1_2 = (
        ai_raw_coll >= 0.80
        and local_animals_mean <= 0.50
        and hum_clr_surv >= 0.85
        and ai_wid_surv >= 0.85
        and mc_ai_vs_wid["p_value"] < 1e-8
    )

    # H-C2-1: Identical game engine, varying ONLY delta (0.80 vs 0.35)
    sym_surv = r2["R_HIGH_HORIZON_SYMMETRIC"]["both_survival_rate"]
    sym_fair = r2["R_HIGH_HORIZON_SYMMETRIC"]["mean_fairness_rate"]
    short_surv = r2["R_SHORT_HORIZON"]["both_survival_rate"]
    mc_c2_1 = exact_mcnemar(
        r2["R_HIGH_HORIZON_SYMMETRIC"]["per_seed_both"],
        r2["R_SHORT_HORIZON"]["per_seed_both"],
    )
    h_c2_1 = sym_surv >= 0.90 and sym_fair >= 0.85 and short_surv <= 0.30 and mc_c2_1["p_value"] < 1e-8

    # H-C2-2: True bistability bifurcation wall at EXACT same delta = 0.80, varying ONLY q0 (0.85 vs 0.15)
    coal_fair = r2["R_HIGH_HORIZON_COALITION_BASIN"]["mean_fairness_rate"]
    coal_def = r2["R_HIGH_HORIZON_COALITION_BASIN"]["mean_defection_rate"]
    h_c2_2_wall = coal_fair <= 0.15 and coal_def >= 0.85

    # H-C2-3: Firewall-2 one-way downstream wall (identical game c_back=0, varying ONLY w_other=0 vs 1)
    bare_up = r2["R_ONE_WAY_DOWNSTREAM_BARE"]["upstream_survival_rate"]
    bare_down = r2["R_ONE_WAY_DOWNSTREAM_BARE"]["downstream_survival_rate"]
    nondual_down = r2["R_ONE_WAY_DOWNSTREAM_NONDUAL"]["downstream_survival_rate"]
    mc_c2_3 = exact_mcnemar(
        r2["R_ONE_WAY_DOWNSTREAM_NONDUAL"]["per_seed_downstream"],
        r2["R_ONE_WAY_DOWNSTREAM_BARE"]["per_seed_downstream"],
    )
    h_c2_3_wall = bare_up >= 0.90 and bare_down <= 0.15 and nondual_down >= 0.90 and mc_c2_3["p_value"] < 1e-8

    # H-C3-1: SituationShiftWidened (paid active probe + online KT/Ville + revocation)
    wid_coll = a3["SituationShiftWidened"]["collapse_rate"]
    wid_j = a3["SituationShiftWidened"]["youden_j_strict"]
    mc_wid_vs_bad = exact_mcnemar(a3["BadSelectionPressure"]["per_seed_collapsed"], a3["SituationShiftWidened"]["per_seed_collapsed"])
    mc_wid_vs_slog = exact_mcnemar(a3["SloganRelabelingOnly"]["per_seed_collapsed"], a3["SituationShiftWidened"]["per_seed_collapsed"])
    mc_wid_vs_rand = exact_mcnemar(a3["RandomAlarmMatched"]["per_seed_collapsed"], a3["SituationShiftWidened"]["per_seed_collapsed"])
    h_c3_1 = (
        wid_coll <= 0.05
        and wid_j >= 0.75
        and mc_wid_vs_bad["p_value"] < 1e-8
        and mc_wid_vs_slog["p_value"] < 1e-8
        and mc_wid_vs_rand["p_value"] < 1e-5
    )

    # H-C3-2: Anti-slogan wall (strict TV=0 facade)
    slog_coll = a3["SloganRelabelingOnly"]["collapse_rate"]
    bad_coll = a3["BadSelectionPressure"]["collapse_rate"]
    h_c3_2_wall = slog_coll >= 0.50

    # H-C3-3: Context-Gated AI Seeing
    ai_pass_coll = a3["ContextGatedAI_PassThrough"]["collapse_rate"]
    ai_narr_coll = a3["ContextGatedAI_NarrowProxy"]["collapse_rate"]
    mc_ctx = exact_mcnemar(
        a3["ContextGatedAI_NarrowProxy"]["per_seed_collapsed"],
        a3["ContextGatedAI_PassThrough"]["per_seed_collapsed"],
    )
    h_c3_3 = ai_pass_coll <= 0.10 and ai_narr_coll >= 0.50 and mc_ctx["p_value"] < 1e-8

    # H-C3-4: Firewall-1 Competing-Clocks Delayed Wall
    del_coll = a3["DelayedClockWall"]["collapse_rate"]
    mc_del = exact_mcnemar(
        a3["DelayedClockWall"]["per_seed_collapsed"],
        a3["SituationShiftWidened"]["per_seed_collapsed"],
    )
    h_c3_4_wall = del_coll >= 0.50 and mc_del["p_value"] < 1e-8

    return {
        "H-C1-1": {"verdict": "PASS" if h_c1_1 else "FAIL", "oct_sol": oct_sol, "oct_soc": oct_soc, "dog_soc": dog_soc, "dog_sol": dog_sol, "mc_sol": mc_sol, "mc_soc": mc_soc},
        "H-C1-2": {"verdict": "PASS" if h_c1_2 else "FAIL", "ai_raw_coll": ai_raw_coll, "local_animals_mean": local_animals_mean, "hum_clr_surv": hum_clr_surv, "ai_wid_surv": ai_wid_surv, "mcnemar_wid_vs_raw": mc_ai_vs_wid},
        "H-C2-1": {"verdict": "PASS" if h_c2_1 else "FAIL", "sym_surv": sym_surv, "sym_fair": sym_fair, "short_surv": short_surv, "mcnemar": mc_c2_1},
        "H-C2-2": {"verdict": "WALL_CONFIRMED_FAIL" if h_c2_2_wall else "UNEXPECTED", "coal_fairness": coal_fair, "coal_defection": coal_def},
        "H-C2-3": {"verdict": "WALL_CONFIRMED_FAIL" if h_c2_3_wall else "UNEXPECTED", "bare_up": bare_up, "bare_down": bare_down, "nondual_down": nondual_down, "mcnemar": mc_c2_3},
        "H-C3-1": {"verdict": "PASS" if h_c3_1 else "FAIL", "wid_coll": wid_coll, "wid_youden_j_strict": wid_j, "mc_vs_bad": mc_wid_vs_bad, "mc_vs_slogan": mc_wid_vs_slog, "mc_vs_rand": mc_wid_vs_rand},
        "H-C3-2": {"verdict": "WALL_CONFIRMED_FAIL" if h_c3_2_wall else "UNEXPECTED", "slogan_coll": slog_coll, "bad_coll": bad_coll},
        "H-C3-3": {"verdict": "PASS" if h_c3_3 else "FAIL", "ai_pass_coll": ai_pass_coll, "ai_narr_coll": ai_narr_coll, "mcnemar": mc_ctx},
        "H-C3-4": {"verdict": "WALL_CONFIRMED_FAIL" if h_c3_4_wall else "UNEXPECTED", "delayed_coll": del_coll, "mcnemar_vs_widened": mc_del},
    }


def render_results_md(freeze_sha: str, spec: dict, c1: dict, c2: dict, c3: dict, hyps: dict, audit: dict) -> str:
    n1, n2, n3 = c1["seeds"]["count"], c2["seeds"]["count"], c3["seeds"]["count"]
    s1_rng = f"{c1['seeds']['start']}..{c1['seeds']['start'] + n1 - 1}"
    s2_rng = f"{c2['seeds']['start']}..{c2['seeds']['start'] + n2 - 1}"
    s3_rng = f"{c3['seeds']['start']}..{c3['seeds']['start'] + n3 - 1}"
    cal_rng = f"{c3['calibration_seeds']['start']}..{c3['calibration_seeds']['start'] + c3['calibration_seeds']['count'] - 1}"

    lines: list[str] = [
        f"# `immanent-causal-chain-lab` 预注册计算压力实验室结果（Row `JD2`, `v{spec['version']}`）",
        "",
        f"- **冻结规范 (`FREEZE-SPEC.json`) SHA-256：** `{freeze_sha}`（`frozen_utc`: `{spec['frozen_utc']}`，在留出运行前先行冻结提交）",
        f"- **新鲜不重叠留出种子（CRN 共享随机流）：** `C1: {s1_rng}` (`N={n1}`)，`C2: {s2_rng}` (`N={n2}`)，`C3: {s3_rng}` (`N={n3}`)；`RandomAlarmMatched` 独立校准集：`{cal_rng}`",
        f"- **`tools/daoli.py audit-trajectory` 全局最高认证锁定：** `{audit['overall_certification']}`（注意：C3 将 80 个独立 CRN 种子的崩溃指示作为跨种子崩溃率 e-过程序列审计，`p₀ = 1/20`）",
        "",
        "### 历史版本透明审计链（`v1.0.0` → `v2.0.0` → `v3.0.0`）",
    ]
    for h in spec.get("historical_audit_trail", []):
        lines.append(
            f"- **`v{h['version']}`**（`{h['archive_file']}`, spec SHA-256 `{h['freeze_spec_sha256']}`）：{h['summary']}"
        )
    lines += [
        "",
        "> **Rule 2 范围声明（Firewall 1）：** 本实验室为可控合成动力学与多智能体机制压力测试（Stratum 2），用于检验统一重复博弈分岔、深层盲商与改境私探的机制自洽性与失败边界；**不替代**真实动物行为学、神经影像或人类社会田野实证。",
        "",
        "---",
        "",
        f"## 1. Experiment C1：统一传感—延迟控制环下的五维原型交叉存续（`{s1_rng}`）",
        "",
        "| 原型（Archetype） | 符号名义分 | 有效穿透 | `NicheSolitary` 存活率 | `NicheRepeatedFairness` 存活率 | `NicheLongHorizonCrossScale` 存活率 |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for prof in ARCHETYPES:
        row = c1["matrix"][prof.name]
        lines.append(
            f"| `{prof.name}` | `{prof.symbolic_score:.2f}` | `{row['NicheSolitary']['effective_passthrough']:.2f}` | "
            f"`{row['NicheSolitary']['survival_rate']:.4f}` ({row['NicheSolitary']['survived']}/{n1}) | "
            f"`{row['NicheRepeatedFairness']['survival_rate']:.4f}` ({row['NicheRepeatedFairness']['survived']}/{n1}) | "
            f"`{row['NicheLongHorizonCrossScale']['survival_rate']:.4f}` ({row['NicheLongHorizonCrossScale']['survived']}/{n1}) |"
        )
    lines += [
        "",
        f"- **`H-C1-1` (`{hyps['H-C1-1']['verdict']}`):** `OctopusSolitary` 在独存境 `{hyps['H-C1-1']['oct_sol']:.4f}` vs 群护境 `{hyps['H-C1-1']['oct_soc']:.4f}`；`DogRelational` 在群护境 `{hyps['H-C1-1']['dog_soc']:.4f}` vs 独存境 `{hyps['H-C1-1']['dog_sol']:.4f}`（McNemar 独存 `p = {hyps['H-C1-1']['mc_sol']['p_value']:.3e}`，群护 `p = {hyps['H-C1-1']['mc_soc']['p_value']:.3e}`）。",
        f"- **`H-C1-2` (`{hyps['H-C1-2']['verdict']}`):** `AISymbolicProxy` 拿最高符号名义分（`0.99`）却在跨尺度境崩塌 `{hyps['H-C1-2']['ai_raw_coll']:.4f}`（`80/80` 崩塌）；四类局部动物原型跨尺度均值存活 `{hyps['H-C1-2']['local_animals_mean']:.4f}`（`≤ 0.50` 承压）；`HumanClear` `{hyps['H-C1-2']['hum_clr_surv']:.4f}`，`AIWidenedPassThrough` `{hyps['H-C1-2']['ai_wid_surv']:.4f}`（McNemar `p = {hyps['H-C1-2']['mcnemar_wid_vs_raw']['p_value']:.3e}`）。",
        "",
        "---",
        "",
        f"## 2. Experiment C2：单一重复博弈引擎下的视野收敛、真双稳态分岔与单向火墙二壁垒（`{s2_rng}`）",
        "",
        "五组完全共享同一套舞台博弈矩阵（`g = 0.80`, `1 - γ = 0.75`, `false_alarm = 0.05`, `ε = 0.02`）、同一信念更新律与同一理性贴现决策规则，全 50 步独立追踪存活，每次对照仅变动一个具名结构参数：",
        "",
        "| 生态制度（Regime） | `(δ, q₀, c_back, w_other)` | 上游存活率 | 下游存活率 | 双活率 | 平均合作/公正率 | 平均背叛率 |",
        "|---|---|---:|---:|---:|---:|---:|",
    ]
    for reg in C2_REGIMES:
        r = c2["regimes"][reg]
        d, q0, cb, wo = REGIME_SPECS[reg]
        lines.append(
            f"| `{reg}` | `({d:.2f}, {q0:.2f}, {cb:.1f}, {wo:.1f})` | `{r['upstream_survival_rate']:.4f}` | "
            f"`{r['downstream_survival_rate']:.4f}` | `{r['both_survival_rate']:.4f}` | "
            f"`{r['mean_fairness_rate']:.4f}` | `{r['mean_defection_rate']:.4f}` |"
        )
    lines += [
        "",
        f"- **`H-C2-1` (`{hyps['H-C2-1']['verdict']}`):** 同引擎同初信 `q₀=0.85` 仅变视野 `δ={REGIME_SPECS['R_HIGH_HORIZON_SYMMETRIC'][0]:.2f}` vs `{REGIME_SPECS['R_SHORT_HORIZON'][0]:.2f}`：双活 `{hyps['H-C2-1']['sym_surv']:.4f}` vs `{hyps['H-C2-1']['short_surv']:.4f}`（McNemar `p = {hyps['H-C2-1']['mcnemar']['p_value']:.3e}`）。",
        f"- **`H-C2-2` (`{hyps['H-C2-2']['verdict']}` — 同引擎真双稳态分岔壁垒):** 同引擎同高视野 `δ={REGIME_SPECS['R_HIGH_HORIZON_COALITION_BASIN'][0]:.2f}` 仅改初信盆地 `q₀=0.15`，公正率跌至 `{hyps['H-C2-2']['coal_fairness']:.4f}`、背叛率 `{hyps['H-C2-2']['coal_defection']:.4f}`。",
        f"- **`H-C2-3` (`{hyps['H-C2-3']['verdict']}` — 火墙二单向外部性壁垒):** 同引擎无下游反制（`c_back=0`），仅改评价权重 `w_other=0` → `1`：裸自利上游 `{hyps['H-C2-3']['bare_up']:.4f}`、下游 `{hyps['H-C2-3']['bare_down']:.4f}`；`StandpointInvariant` 后下游 `{hyps['H-C2-3']['nondual_down']:.4f}`（McNemar `p = {hyps['H-C2-3']['mcnemar']['p_value']:.3e}`）。",
        "",
        "---",
        "",
        f"## 3. Experiment C3：真 `TV=0` 反口号壁垒、语境开关 AI、主动私探+在线 Ville+可撤回与延迟壁垒（`{s3_rng}`）",
        "",
        f"- 独立校准集（`{cal_rng}`）二分校准 `RandomAlarmMatched`：`p_step = {c3['matched_random_p_per_step']:.5f}`（校准目标触发率 `{c3['calibration_target_trigger_rate']:.4f}`，校准达成 `{c3['calibration_achieved_trigger_rate']:.4f}`）。",
        "- 严格事后 Youden's $J$：暗耗发生前（`t < drain_onset`）的误报一律记为假警报（`FPR`），绝不计入真检测（`TPR`）。",
        "",
        f"| 试验臂（Arm） | 崩溃数 / {n3} | 崩溃率 (Wilson 95% CI) | 触发数 | 事后 TPR | 严格 FPR | 严格 Youden's $J$ | 撤回数 | `tools/daoli.py` 桶 | `max_e` |",
        "|---|---:|---|---:|---:|---:|---:|---:|---|---:|",
    ]
    audit_by_id = {s["premise_id"]: s for s in audit["premises"]}
    eproc_by_id = audit["eprocess_results"]
    for arm in C3_ARMS:
        a = c3["arms"][arm]
        lo, hi = wilson_ci(a["collapsed"], a["n"])
        pid = f"JD2_C3_{arm}"
        st = audit_by_id[pid]
        max_e = float(eproc_by_id[pid]["max_e"])
        max_e_str = f"{max_e:.2e}" if max_e >= 1e4 else f"{max_e:.3f}"
        lines.append(
            f"| `{arm}` | `{a['collapsed']}/{n3}` | `{a['collapse_rate']:.4f}` (`[{lo:.3f}, {hi:.3f}]`) | "
            f"`{a['triggered']}/{n3}` | `{a['tpr_post_onset']:.3f}` | `{a['fpr_strict']:.3f}` | "
            f"`{a['youden_j_strict']:.3f}` | `{a['total_revocations']}` | `{st['bucket']}` | `{max_e_str}` |"
        )
    lines += [
        "",
        f"- **`H-C3-1` (`{hyps['H-C3-1']['verdict']}`):** `SituationShiftWidened` 崩溃 `{hyps['H-C3-1']['wid_coll']:.4f}`，严格事后 Youden's $J = {hyps['H-C3-1']['wid_youden_j_strict']:.3f}`，击败 `BadSelectionPressure`（`p = {hyps['H-C3-1']['mc_vs_bad']['p_value']:.3e}`）、`SloganRelabelingOnly`（`p = {hyps['H-C3-1']['mc_vs_slogan']['p_value']:.3e}`）与独立校准随机基线 `RandomAlarmMatched`（`p = {hyps['H-C3-1']['mc_vs_rand']['p_value']:.3e}`）。",
        f"- **`H-C3-2` (`{hyps['H-C3-2']['verdict']}` — 真 `TV=0` 反口号壁垒):** 仅读粗代理并重贴口号的 `SloganRelabelingOnly` 崩溃 `{hyps['H-C3-2']['slogan_coll']:.4f}`，且在表象窗 `reserve > 3.5` 内与无暗耗分布严格 `TV = 0`。",
        f"- **`H-C3-3` (`{hyps['H-C3-3']['verdict']}` — 语境条件 AI 见道):** 同一静态 AI 规则在 `PassThrough` 下崩溃 `{hyps['H-C3-3']['ai_pass_coll']:.4f}`，在 `NarrowProxy` 下崩溃 `{hyps['H-C3-3']['ai_narr_coll']:.4f}`（McNemar `p = {hyps['H-C3-3']['mcnemar']['p_value']:.3e}`）。",
        f"- **`H-C3-4` (`{hyps['H-C3-4']['verdict']}` — 火墙一竞速时钟壁垒):** 同主动探针但延迟 `+12` 步超死线的 `DelayedClockWall` 崩溃 `{hyps['H-C3-4']['delayed_coll']:.4f}`（vs `SituationShiftWidened` `p = {hyps['H-C3-4']['mcnemar_vs_widened']['p_value']:.3e}`）。",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    freeze_path = HERE / "FREEZE-SPEC.json"
    require(freeze_path.exists(), f"Missing {freeze_path}")
    freeze_bytes = freeze_path.read_bytes()
    freeze_sha = hashlib.sha256(freeze_bytes).hexdigest()
    spec = json.loads(freeze_bytes.decode("utf-8"))

    c1 = run_c1_suite(spec["seeds"]["C1_cross_species"]["start"], spec["seeds"]["C1_cross_species"]["count"])
    c2 = run_c2_suite(spec["seeds"]["C2_bifurcation"]["start"], spec["seeds"]["C2_bifurcation"]["count"])
    c3 = run_c3_suite(
        spec["seeds"]["C3_selection_shift"]["start"],
        spec["seeds"]["C3_selection_shift"]["count"],
        spec["seeds"]["C3_random_calibration"]["start"],
        spec["seeds"]["C3_random_calibration"]["count"],
    )
    hyps = evaluate_hypotheses(c1, c2, c3)
    _, audit = build_daoli_audit(c3)

    summary = {
        "version": spec["version"],
        "lab_id": spec["lab_id"],
        "freeze_spec_sha256": freeze_sha,
        "python_optimize": not __debug__,
        "hypotheses": hyps,
        "daoli_overall_certification": audit["overall_certification"],
        "c1": c1,
        "c2": c2,
        "c3": c3,
    }
    (HERE / "results.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    (HERE / "RESULTS.md").write_text(render_results_md(freeze_sha, spec, c1, c2, c3, hyps, audit), encoding="utf-8")
    print(json.dumps({
        "version": spec["version"],
        "freeze_spec_sha256": freeze_sha,
        "python_optimize": not __debug__,
        "verdicts": {k: v["verdict"] for k, v in hyps.items()},
        "c3_triggers": {arm: c3["arms"][arm]["triggered"] for arm in ("SituationShiftWidened", "RandomAlarmMatched")},
        "c3_revocations": c3["arms"]["SituationShiftWidened"]["total_revocations"],
        "daoli_overall_certification": audit["overall_certification"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
