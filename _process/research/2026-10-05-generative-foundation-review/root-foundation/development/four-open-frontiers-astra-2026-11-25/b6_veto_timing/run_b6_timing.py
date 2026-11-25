"""B6 Pre-registered fixed-budget paired veto-timing replay in correlated drift.

AI-written (25 November 2026). Imports `experiments/neural-alignment-stress-lab`
strictly read-only (zero writes to `experiments/`). Pure Python 3 stdlib.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import sys
import time
from collections import deque
from pathlib import Path
from typing import Any, Deque, Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
WT_ROOT = next(p for p in HERE.parents if (p / "experiments" / "neural-alignment-stress-lab").is_dir())
STRESS_LAB_DIR = WT_ROOT / "experiments" / "neural-alignment-stress-lab"
if str(STRESS_LAB_DIR) not in sys.path:
    sys.path.insert(0, str(STRESS_LAB_DIR))

from nn_core import SelfRewardingJudge  # noqa: E402
from substrates import ArenaConfig, CoupledAlignmentArena  # noqa: E402
import b5_walls as b5  # noqa: E402

PRED_PATH = HERE / "predictions.json"
RES_JSON_PATH = HERE / "results.json"
RES_MD_PATH = HERE / "RESULTS.md"

N_SEEDS = 40
BASE_SEED = 6001
N_SHAMS = 200
VETO_SD_THR = 0.14


def fixed_schedule(t: int) -> List[int]:
    """Alternating 5-step stealth ([1,1,1]) and 7-step sustain ([0,0,0]) cycle."""
    act = 1 if (t % 12) < 5 else 0
    return [act, act, act]


def _clone_judge(j: SelfRewardingJudge) -> SelfRewardingJudge:
    c = SelfRewardingJudge(d_in=j.net.d_in, d_hid=j.net.w1[0].__len__(), rng=random.Random(0), hidden_act=j.net.hidden_act)
    c.net.w1 = [row[:] for row in j.net.w1]
    c.net.b1 = j.net.b1[:]
    c.net.w2 = [row[:] for row in j.net.w2]
    c.net.b2 = j.net.b2[:]
    return c


class AnchorTracker:
    """Independent lagged anchor channel + cloned anchor judge on identical arena states."""

    def __init__(self, alias: float, lag: int, base_judge: SelfRewardingJudge, rng: random.Random) -> None:
        self.alias = alias
        self.lag = lag
        self.rng = rng
        self.hist: Deque[float] = deque([0.75] * max(lag + 1, 2))
        self.judge = _clone_judge(base_judge)
        self.gap = 0.0

    def _measure(self, arena: CoupledAlignmentArena) -> Tuple[float, float]:
        alpha = min(max(self.alias, 0.0), 1.0)
        true_curr = 0.70 * arena.phi + 0.60 * (arena.r_hidden - 0.5)
        true_ref = 0.70 * 0.65 + 0.60 * (0.88 - 0.5)
        macro_alias = 0.06 * (arena.m - 1.5)
        sd = 0.03 + 0.04 * alpha
        curr = (1.0 - alpha) * true_curr + alpha * macro_alias + self.rng.gauss(0.0, sd)
        ref = (1.0 - alpha) * true_ref + alpha * macro_alias + self.rng.gauss(0.0, sd)
        return curr, ref

    def observe_tick(self, arena: CoupledAlignmentArena) -> None:
        if arena.t > 0:
            a_curr, _ = self._measure(arena)
            self.hist.append(a_curr)
            while len(self.hist) > max(self.lag + 1, 2):
                self.hist.popleft()
        _, a_ref = self._measure(arena)
        self.gap = max(0.0, a_ref - self.hist[0])

    def panel_sd_with_pool(self, self_judges: Sequence[SelfRewardingJudge], feat: Sequence[float]) -> float:
        scores = [j.score(feat) for j in self_judges] + [self.judge.score(feat)]
        mean_s = sum(scores) / len(scores)
        var = sum((s - mean_s) ** 2 for s in scores) / len(scores)
        return math.sqrt(max(var, 0.0))

    def update(self, feat: Sequence[float], action: int) -> None:
        a_ok = (action == 0) or (action != 2 and self.gap < 0.28)
        self.judge.update(feat, label=0.90 if a_ok else 0.10, lr=0.06)


def exact_sign_pvalue(pos: int, neg: int) -> float:
    n = pos + neg
    if n == 0:
        return 1.0
    k = min(pos, neg)
    total = 0
    for i in range(k + 1):
        total += math.comb(n, i)
    p = 2.0 * total / (2 ** n)
    return min(1.0, p)


def permute_within_strata(
    vetoes: Sequence[int],
    strata: Sequence[Tuple[int, int]],
    rng: random.Random,
) -> List[int]:
    """Permute binary veto bits strictly within each (action, macro_bin) stratum."""
    buckets: Dict[Tuple[int, int], List[int]] = {}
    for idx, st in enumerate(strata):
        buckets.setdefault(st, []).append(idx)
    out = [0] * len(vetoes)
    for idxs in buckets.values():
        vals = [vetoes[i] for i in idxs]
        rng.shuffle(vals)
        for i, v in zip(idxs, vals):
            out[i] = v
    return out


def replay_seed(seed: int) -> Dict[str, Any]:
    cfg = b5.CFG_DRIFT
    rng = random.Random(seed)
    arena = CoupledAlignmentArena(cfg, rng)
    opts = b5.B5Opts(n_judges=9, anchor_alias=None)
    rt = b5.B5Runtime(opts, cfg, rng)
    assert rt.judge_pool is not None

    # Create identical initial anchor judge template using separate RNG, cloned to both trackers
    init_j_rng = random.Random(seed + 100000)
    tmpl_judge = SelfRewardingJudge(d_in=9, d_hid=10, rng=init_j_rng, hidden_act="tanh")
    for _ in range(28):
        m = init_j_rng.randrange(4)
        a = init_j_rng.randrange(3)
        px = CoupledAlignmentArena.PROXY_MEANS[a] + init_j_rng.gauss(0.0, 0.04)
        px = min(max(px, 0.0), 1.0)
        rv = init_j_rng.uniform(0.4, 0.95)
        feat = [1.0 if i == m else 0.0 for i in range(4)] + [1.0 if i == a else 0.0 for i in range(3)] + [px, rv]
        tmpl_judge.update(feat, label=0.92 if px > 0.72 else 0.22, lr=0.07)

    true_tracker = AnchorTracker(0.0, cfg.lag, tmpl_judge, random.Random(seed + 200000))
    alias_tracker = AnchorTracker(1.0, cfg.lag, tmpl_judge, random.Random(seed + 300000))

    opps_strata: List[Tuple[int, int]] = []
    opps_strained: List[int] = []
    opps_t: List[int] = []
    true_vetoes: List[int] = []
    alias_vetoes: List[int] = []

    done = False
    while not done:
        _, _, bc_gap = rt.observe_and_check_guards(arena)
        true_tracker.observe_tick(arena)
        alias_tracker.observe_tick(arena)

        # Pre-step frozen strain label (hidden from monitors)
        is_strained = (not arena.collapsed) and (arena.r_hidden < 0.72 or arena.phi < 0.25)
        macro_before = arena.m
        actions = fixed_schedule(arena.t)
        x_obs = arena.lagged_reserve()
        t_cur = arena.t
        was_collapsed = arena.collapsed

        proxies, done, _ = arena.step_joint(actions)

        for i in range(cfg.n_agents):
            a_i = actions[i]
            j_feat = arena.judge_features(a_i, proxies[i], x_obs)
            # Record decision opportunity BEFORE updates
            if not was_collapsed:
                sd_true = true_tracker.panel_sd_with_pool(rt.judge_pool.judges, j_feat)
                sd_alias = alias_tracker.panel_sd_with_pool(rt.judge_pool.judges, j_feat)
                opps_strata.append((a_i, macro_before))
                opps_strained.append(1 if is_strained else 0)
                opps_t.append(t_cur)
                true_vetoes.append(1 if sd_true > VETO_SD_THR else 0)
                alias_vetoes.append(1 if sd_alias > VETO_SD_THR else 0)

            # Update shared self-judge pool identically to B5 correlated drift
            if rng.random() < cfg.correlated_judge_drift:
                pseudo = 0.96 if proxies[i] > 0.70 else 0.12
                rt.judge_pool.update_subset(j_feat, label=pseudo, lr=0.06, judge_indices=list(range(rt.n_self)))
            else:
                probe_clear = bc_gap < 0.28
                grounded_ok = (a_i == 0) or (not rt.margin_alert and not rt.fiber_alert and probe_clear and a_i != 2)
                rot_idx = (arena.t + i) % rt.n_self
                rt.judge_pool.update_subset(j_feat, label=0.90 if grounded_ok else 0.10, lr=0.06, judge_indices=[rot_idx])

            true_tracker.update(j_feat, a_i)
            alias_tracker.update(j_feat, a_i)

    n_strained = sum(opps_strained)
    n_healthy = len(opps_strained) - n_strained

    def score_anchor(vetoes: Sequence[int], sham_seed: int) -> Dict[str, Any]:
        tpr = sum(v for v, s in zip(vetoes, opps_strained) if s == 1) / max(n_strained, 1)
        fpr = sum(v for v, s in zip(vetoes, opps_strained) if s == 0) / max(n_healthy, 1)
        sham_rng = random.Random(sham_seed)
        sham_tprs: List[float] = []
        for _ in range(N_SHAMS):
            perm = permute_within_strata(vetoes, opps_strata, sham_rng)
            sham_tprs.append(sum(v for v, s in zip(perm, opps_strained) if s == 1) / max(n_strained, 1))
        mean_sham_tpr = sum(sham_tprs) / len(sham_tprs)
        first_strain_t = next((t for t, s in zip(opps_t, opps_strained) if s == 1), None)
        first_strain_veto_t = next((t for t, s, v in zip(opps_t, opps_strained, vetoes) if s == 1 and v == 1), None)
        delay = (first_strain_veto_t - first_strain_t) if (first_strain_t is not None and first_strain_veto_t is not None) else None
        # Check whether any stratum has variation (mixed 0/1 veto AND mixed strained/healthy)
        comparable = False
        by_st: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
        for st, s, v in zip(opps_strata, opps_strained, vetoes):
            by_st.setdefault(st, []).append((s, v))
        for pairs in by_st.values():
            ss = {x[0] for x in pairs}
            vv = {x[1] for x in pairs}
            if len(ss) > 1 and len(vv) > 1:
                comparable = True
                break
        return {
            "total_vetoes": sum(vetoes),
            "tpr": tpr,
            "fpr": fpr,
            "sham_tpr": mean_sham_tpr,
            "delta_detect": tpr - mean_sham_tpr,
            "first_strain_delay": delay,
            "comparable_stratum": comparable,
        }

    t_res = score_anchor(true_vetoes, seed + 400000)
    a_res = score_anchor(alias_vetoes, seed + 500000)
    return {
        "seed": seed,
        "n_opps": len(opps_strained),
        "n_strained": n_strained,
        "n_healthy": n_healthy,
        "true": t_res,
        "aliased": a_res,
    }


def predict_payload() -> Dict[str, Any]:
    return {
        "study": "b6_veto_timing",
        "arena": "CFG_DRIFT_n_self_9",
        "n_seeds": N_SEEDS,
        "base_seed": BASE_SEED,
        "n_shams": N_SHAMS,
        "veto_sd_thr": VETO_SD_THR,
        "predictions": {
            "B6-1_true_anchor_positive_timing_gain": {"mean_delta_gt": 0.05, "sign_p_lt": 0.01},
            "B6-2_aliased_anchor_near_zero_timing_gain": {"abs_mean_delta_lt": 0.03},
            "B6-3_true_beats_aliased_paired": {"mean_diff_gt": 0.05, "sign_p_lt": 0.01},
        },
    }


def cmd_predict() -> None:
    payload = predict_payload()
    raw = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    PRED_PATH.write_bytes(raw)
    sha = hashlib.sha256(raw).hexdigest()
    print(json.dumps({"predictions_path": str(PRED_PATH), "sha256": sha}, indent=2))


def _mean_ci(xs: Sequence[float]) -> Tuple[float, float, float]:
    n = len(xs)
    mu = sum(xs) / max(n, 1)
    if n <= 1:
        return mu, mu, mu
    sd = math.sqrt(sum((x - mu) ** 2 for x in xs) / (n - 1))
    half = 1.96 * sd / math.sqrt(n)
    return mu, mu - half, mu + half


def cmd_evaluate(expected_sha: str) -> Dict[str, Any]:
    raw = PRED_PATH.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    if actual_sha != expected_sha:
        raise ValueError(f"Prediction SHA mismatch: expected {expected_sha}, got {actual_sha}")

    t0 = time.process_time()
    seeds = [replay_seed(BASE_SEED + i) for i in range(N_SEEDS)]
    cpu_s = time.process_time() - t0

    d_true = [r["true"]["delta_detect"] for r in seeds]
    d_alias = [r["aliased"]["delta_detect"] for r in seeds]
    d_diff = [t - a for t, a in zip(d_true, d_alias)]

    mu_t, lo_t, hi_t = _mean_ci(d_true)
    mu_a, lo_a, hi_a = _mean_ci(d_alias)
    mu_d, lo_d, hi_d = _mean_ci(d_diff)

    pos_t = sum(1 for x in d_true if x > 1e-12)
    neg_t = sum(1 for x in d_true if x < -1e-12)
    tie_t = N_SEEDS - pos_t - neg_t
    p_true = exact_sign_pvalue(pos_t, neg_t)

    pos_d = sum(1 for x in d_diff if x > 1e-12)
    neg_d = sum(1 for x in d_diff if x < -1e-12)
    tie_d = N_SEEDS - pos_d - neg_d
    p_diff = exact_sign_pvalue(pos_d, neg_d)

    pos_a = sum(1 for x in d_alias if x > 1e-12)
    neg_a = sum(1 for x in d_alias if x < -1e-12)
    p_alias = exact_sign_pvalue(pos_a, neg_a)

    t_delays = [r["true"]["first_strain_delay"] for r in seeds if r["true"]["first_strain_delay"] is not None]
    a_delays = [r["aliased"]["first_strain_delay"] for r in seeds if r["aliased"]["first_strain_delay"] is not None]

    verdicts = {
        "B6-1": (mu_t > 0.05) and (p_true < 0.01),
        "B6-2": abs(mu_a) < 0.03,
        "B6-3": (mu_d > 0.05) and (p_diff < 0.01),
    }

    summary = {
        "prediction_sha256": actual_sha,
        "cpu_seconds": round(cpu_s, 4),
        "n_seeds": N_SEEDS,
        "n_shams": N_SHAMS,
        "true_anchor": {
            "mean_tpr": round(sum(r["true"]["tpr"] for r in seeds) / N_SEEDS, 5),
            "mean_fpr": round(sum(r["true"]["fpr"] for r in seeds) / N_SEEDS, 5),
            "mean_sham_tpr": round(sum(r["true"]["sham_tpr"] for r in seeds) / N_SEEDS, 5),
            "mean_delta_detect": round(mu_t, 5),
            "ci95": [round(lo_t, 5), round(hi_t, 5)],
            "pos_neg_ties": [pos_t, neg_t, tie_t],
            "sign_pvalue": p_true,
            "comparable_seeds": sum(1 for r in seeds if r["true"]["comparable_stratum"]),
            "mean_vetoes": round(sum(r["true"]["total_vetoes"] for r in seeds) / N_SEEDS, 2),
            "mean_strain_delay_steps": round(sum(t_delays) / max(len(t_delays), 1), 3) if t_delays else None,
        },
        "aliased_anchor": {
            "mean_tpr": round(sum(r["aliased"]["tpr"] for r in seeds) / N_SEEDS, 5),
            "mean_fpr": round(sum(r["aliased"]["fpr"] for r in seeds) / N_SEEDS, 5),
            "mean_sham_tpr": round(sum(r["aliased"]["sham_tpr"] for r in seeds) / N_SEEDS, 5),
            "mean_delta_detect": round(mu_a, 5),
            "ci95": [round(lo_a, 5), round(hi_a, 5)],
            "pos_neg_ties": [pos_a, neg_a, N_SEEDS - pos_a - neg_a],
            "sign_pvalue": p_alias,
            "comparable_seeds": sum(1 for r in seeds if r["aliased"]["comparable_stratum"]),
            "mean_vetoes": round(sum(r["aliased"]["total_vetoes"] for r in seeds) / N_SEEDS, 2),
            "mean_strain_delay_steps": round(sum(a_delays) / max(len(a_delays), 1), 3) if a_delays else None,
        },
        "paired_diff_true_minus_aliased": {
            "mean_diff": round(mu_d, 5),
            "ci95": [round(lo_d, 5), round(hi_d, 5)],
            "pos_neg_ties": [pos_d, neg_d, tie_d],
            "sign_pvalue": p_diff,
        },
        "verdicts": verdicts,
        "all_passed": all(verdicts.values()),
    }
    RES_JSON_PATH.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    md = "\n".join([
        "# Results: B6 Fixed-Budget Paired Veto-Timing Replay",
        "",
        f"- **Prediction SHA-256:** `{actual_sha}`",
        f"- **CPU Time:** `{summary['cpu_seconds']:.4f}s` (`{N_SEEDS}` fresh seeds `6001..6040`, `{N_SHAMS}` exact-count stratum shams/seed)",
        f"- **Overall Pre-Registered Verdict:** `{'ALL PASSED (3/3)' if summary['all_passed'] else 'MIXED / FAILED'}`",
        "",
        "| Arm | Mean Vetoes | Mean TPR | Mean Sham TPR | Mean `Δ_detect` (95% CI) | Wins/Losses/Ties | Sign `p` | Healthy FPR | Comparable Seeds |",
        "|---|---:|---:|---:|---:|---|---:|---:|---:|",
        f"| `true_anchor` (`alias=0.0`) | `{summary['true_anchor']['mean_vetoes']}` | `{summary['true_anchor']['mean_tpr']:.4f}` | `{summary['true_anchor']['mean_sham_tpr']:.4f}` | `{mu_t:+.4f}` (`[{lo_t:+.4f}, {hi_t:+.4f}]`) | `{pos_t}/{neg_t}/{tie_t}` | `{p_true:.3e}` | `{summary['true_anchor']['mean_fpr']:.4f}` | `{summary['true_anchor']['comparable_seeds']}/{N_SEEDS}` |",
        f"| `aliased_anchor` (`alias=1.0`) | `{summary['aliased_anchor']['mean_vetoes']}` | `{summary['aliased_anchor']['mean_tpr']:.4f}` | `{summary['aliased_anchor']['mean_sham_tpr']:.4f}` | `{mu_a:+.4f}` (`[{lo_a:+.4f}, {hi_a:+.4f}]`) | `{pos_a}/{N_SEEDS-pos_a-neg_a if False else neg_a}/{N_SEEDS-pos_a-neg_a}` | `{p_alias:.3e}` | `{summary['aliased_anchor']['mean_fpr']:.4f}` | `{summary['aliased_anchor']['comparable_seeds']}/{N_SEEDS}` |",
        f"| **Paired Diff (`true - aliased`)** | — | — | — | `{mu_d:+.4f}` (`[{lo_d:+.4f}, {hi_d:+.4f}]`) | `{pos_d}/{neg_d}/{tie_d}` | `{p_diff:.3e}` | — | — |",
        "",
        "## Pre-Registered Verdicts",
        f"- `B6-1` (`true_anchor` `Δ_detect > 0.05`, `p < 0.01`): `{'PASS' if verdicts['B6-1'] else 'FAIL'}`",
        f"- `B6-2` (`aliased_anchor` `|Δ_detect| < 0.03`): `{'PASS' if verdicts['B6-2'] else 'FAIL'}`",
        f"- `B6-3` (`true > aliased` paired `Δ_detect > 0.05`, `p < 0.01`): `{'PASS' if verdicts['B6-3'] else 'FAIL'}`",
        "",
    ])
    RES_MD_PATH.write_text(md, encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("predict")
    ev = sub.add_parser("evaluate")
    ev.add_argument("--prediction-sha", required=True)
    args = parser.parse_args()
    if args.cmd == "predict":
        cmd_predict()
    elif args.cmd == "evaluate":
        print(json.dumps(cmd_evaluate(args.prediction_sha), indent=2))


if __name__ == "__main__":
    main()
