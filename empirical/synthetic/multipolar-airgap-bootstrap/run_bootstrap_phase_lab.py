#!/usr/bin/env python3
"""Pre-registered multi-polar AirGapCut cold-start bootstrap & 4D phase-diagram lab (`MAB1`).

Pure Python standard library only (`python3 -B -O` safe, zero assertions).
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import random
import sys
from typing import Any


LAB_DIR = Path(__file__).resolve().parent
PROTOCOL_PATH = LAB_DIR / "PROTOCOL.md"
FREEZE_SPEC_PATH = LAB_DIR / "FREEZE-SPEC.json"
SCRIPT_PATH = Path(__file__).resolve()
RESULTS_DIR = LAB_DIR / "results"
SUMMARY_PATH = RESULTS_DIR / "phase_summary.json"
RESULTS_MD_PATH = LAB_DIR / "RESULTS.md"


@dataclass(frozen=True)
class ArmConfig:
    name: str
    mode: str  # "well_mixed_punish" or "airgap"
    r: float
    c_ver: float
    wta_w: float
    tau: int
    ver_lag: int
    b: float = 2.0
    c_coop: float = 0.8
    c_pun: float = 0.6
    k_pun: float = 1.8
    e_escrow: float = 0.5
    loss_def: float = 0.6
    delta: float = 0.85
    s_dmg: float = 4.0
    p_rekey: float = 0.35


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exact_sign_test_two_sided_ge(wins: int, losses: int) -> float:
    n = wins + losses
    if n == 0:
        return 1.0
    k = max(wins, losses)
    tail = sum(math.comb(n, i) for i in range(k, n + 1)) / (2 ** n)
    return min(1.0, 2.0 * tail)


def fermi_prob(pi_model: float, pi_focal: float, beta: float = 2.0) -> float:
    diff = max(-30.0, min(30.0, beta * (pi_model - pi_focal)))
    return 1.0 / (1.0 + math.exp(-diff))


def simulate_episode(cfg: ArmConfig, seed: int, n_pop: int = 200, horizon: int = 150) -> dict[str, Any]:
    rng = random.Random(seed)
    # Counts: [guard_or_pun, toothless_C, defector_D]
    n_guard = 10
    n_coop = 30
    n_def = n_pop - n_guard - n_coop
    init_coop_share = n_coop / float(n_coop + n_guard)
    max_coop_share = init_coop_share

    reserve = 50.0
    reserve_ruined = False
    damage_queue = [0.0] * max(1, cfg.tau + 1)

    # Track active unrevoked D passes when verification lag ver_lag > 0.
    # Each entry holds remaining TTL epochs (0 = revoked/blocked).
    if cfg.ver_lag > 0:
        def_ttls = [cfg.ver_lag if rng.random() < cfg.p_rekey else 0 for _ in range(n_def)]
    else:
        def_ttls = []

    surplus = cfg.b - cfg.c_coop
    mu = 0.004

    for t in range(horizon):
        x_g = n_guard / float(n_pop)
        x_c = n_coop / float(n_pop)
        x_d = n_def / float(n_pop)

        if 1 <= t <= 25 and (n_coop + n_guard) > 0:
            share = n_coop / float(n_coop + n_guard)
            if share > max_coop_share:
                max_coop_share = share

        if cfg.mode == "well_mixed_punish":
            coop_pool = x_c + x_g
            pi_g = surplus * coop_pool - cfg.c_pun * x_d
            pi_c = surplus * coop_pool
            pi_d = cfg.b * coop_pool - cfg.k_pun * x_g
            eff_coop = coop_pool * coop_pool
            extract = x_d * (0.45 + 0.55 * coop_pool)
        else:
            if cfg.ver_lag > 0 and n_def > 0:
                stale_count = sum(1 for ttl in def_ttls if ttl > 0)
                stale_frac = stale_count / float(n_pop)
                penetrate_ratio = stale_frac / max(1e-9, x_g + stale_frac)
            else:
                stale_frac = 0.0
                penetrate_ratio = 0.0

            club_share = cfg.r + (1.0 - cfg.r) * x_g
            # With lag > 0, unrevoked defectors slip into the r-club, eroding surplus & hurting guardians
            clean_club_prob = club_share * (1.0 - penetrate_ratio)
            pi_g = clean_club_prob * surplus - (club_share * penetrate_ratio) * 1.6 - cfg.c_ver
            pi_c = surplus * x_c - cfg.loss_def * x_d
            wta_net = max(0.0, cfg.wta_w * (1.0 - 0.1 * x_g) - (cfg.delta ** cfg.tau) * cfg.s_dmg)
            pi_d = (
                cfg.b * x_c
                + cfg.b * (club_share * penetrate_ratio * 1.1)
                - (1.0 - cfg.r) * x_g * (1.0 - (penetrate_ratio / max(1e-9, x_d)) if x_d > 0 else 1.0) * cfg.e_escrow
                + wta_net
            )
            eff_coop = (x_g * clean_club_prob) + (x_c * x_c)
            extract = x_d * (0.45 * (1.0 - (1.0 - penetrate_ratio) * x_g) + 0.40 * (1.0 if cfg.wta_w > 0 else 0.0) + 1.1 * penetrate_ratio)

        # Lagged ecological substrate reserve update
        delayed_extract = damage_queue[0]
        damage_queue = damage_queue[1:] + [extract]
        if not reserve_ruined:
            reserve = min(100.0, reserve + 0.9 * eff_coop - 1.15 * delayed_extract)
            if reserve <= 0.0:
                reserve = 0.0
                reserve_ruined = True

        # Synchronous-snapshot Fermi draws across N individuals
        payoffs = (pi_g, pi_c, pi_d)
        counts = [n_guard, n_coop, n_def]
        next_counts = [0, 0, 0]
        # Build flat agent indices deterministically by type blocks (0..n_guard-1, ...)
        for idx in range(n_pop):
            if idx < n_guard:
                s_i = 0
            elif idx < n_guard + n_coop:
                s_i = 1
            else:
                s_i = 2

            if rng.random() < mu:
                s_new = (s_i + (1 if rng.random() < 0.5 else 2)) % 3
            else:
                j_idx = rng.randrange(n_pop)
                if j_idx < n_guard:
                    s_j = 0
                elif j_idx < n_guard + n_coop:
                    s_j = 1
                else:
                    s_j = 2
                if s_j != s_i and rng.random() < fermi_prob(payoffs[s_j], payoffs[s_i]):
                    s_new = s_j
                else:
                    s_new = s_i
            next_counts[s_new] += 1

        n_guard, n_coop, n_def = next_counts

        if cfg.ver_lag > 0:
            new_ttls: list[int] = []
            for k in range(n_def):
                ttl = def_ttls[k] - 1 if k < len(def_ttls) else cfg.ver_lag
                if ttl <= 0 and rng.random() < cfg.p_rekey:
                    ttl = cfg.ver_lag
                new_ttls.append(max(0, ttl))
            def_ttls = new_ttls

    return {
        "final_guard_share": n_guard / float(n_pop),
        "final_coop_share": n_coop / float(n_pop),
        "final_def_share": n_def / float(n_pop),
        "final_reserve": round(reserve, 6),
        "second_order_grew": max_coop_share > init_coop_share + 1e-9,
        "max_coop_pool_share": round(max_coop_share, 6),
    }


def build_arms(spec: dict[str, Any]) -> list[ArmConfig]:
    out: list[ArmConfig] = []
    for a in spec["arms"]:
        out.append(
            ArmConfig(
                name=a["name"],
                mode=a["mode"],
                r=a["r"],
                c_ver=a["c_ver"],
                wta_w=a["wta_w"],
                tau=a["tau"],
                ver_lag=a["ver_lag"],
            )
        )
    return out


def verify_freeze() -> dict[str, Any]:
    if not PROTOCOL_PATH.exists() or not FREEZE_SPEC_PATH.exists():
        raise RuntimeError("Missing PROTOCOL.md or FREEZE-SPEC.json")
    spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
    proto_sha = sha256_file(PROTOCOL_PATH)
    script_sha = sha256_file(SCRIPT_PATH)
    expected_proto = spec["sha256"]["PROTOCOL.md"]
    expected_script = spec["sha256"]["run_bootstrap_phase_lab.py"]
    if expected_proto != proto_sha:
        raise RuntimeError(f"PROTOCOL.md sha256 mismatch: expected {expected_proto}, got {proto_sha}")
    if expected_script != script_sha:
        raise RuntimeError(f"run_bootstrap_phase_lab.py sha256 mismatch: expected {expected_script}, got {script_sha}")
    return spec


def run_all(spec: dict[str, Any]) -> dict[str, Any]:
    seed_start = spec["disjoint_seeds"]["heldout"]["start"]
    seed_count = spec["disjoint_seeds"]["heldout"]["count"]
    seeds = list(range(seed_start, seed_start + seed_count))
    arms = build_arms(spec)

    arm_episodes: dict[str, list[dict[str, Any]]] = {}
    arm_summary: dict[str, dict[str, Any]] = {}
    for cfg in arms:
        eps = [simulate_episode(cfg, s) for s in seeds]
        arm_episodes[cfg.name] = eps
        n = float(len(eps))
        boot_ok = sum(1 for e in eps if e["final_guard_share"] >= 0.70 and e["final_reserve"] > 0.0)
        collapse_low = sum(1 for e in eps if e["final_guard_share"] <= 0.05)
        fail_10 = sum(1 for e in eps if e["final_guard_share"] <= 0.10)
        wta_fail = sum(1 for e in eps if e["final_reserve"] <= 0.0 or e["final_def_share"] >= 0.80)
        lag_fail = sum(1 for e in eps if e["final_guard_share"] <= 0.20 or e["final_reserve"] <= 0.0)
        so_grew = sum(1 for e in eps if e["second_order_grew"])
        arm_summary[cfg.name] = {
            "bootstrap_rate": boot_ok / n,
            "bootstrap_count": boot_ok,
            "collapse_05_rate": collapse_low / n,
            "collapse_05_count": collapse_low,
            "fail_10_rate": fail_10 / n,
            "wta_fail_rate": wta_fail / n,
            "lag_fail_rate": lag_fail / n,
            "second_order_growth_rate": so_grew / n,
            "mean_final_guard": sum(e["final_guard_share"] for e in eps) / n,
            "mean_final_def": sum(e["final_def_share"] for e in eps) / n,
            "mean_final_reserve": sum(e["final_reserve"] for e in eps) / n,
        }

    # Paired sign test for H1: Arm1 bootstrap vs Arm0 survival
    a0_eps = arm_episodes["Arm0_WellMixed_CostlyPunisher"]
    a1_eps = arm_episodes["Arm1_Assortative_AirGap_ColdStart"]
    h1_wins = sum(
        1
        for e0, e1 in zip(a0_eps, a1_eps)
        if (e1["final_guard_share"] >= 0.70 and e1["final_reserve"] > 0.0)
        and not (e0["final_guard_share"] >= 0.70 and e0["final_reserve"] > 0.0)
    )
    h1_losses = sum(
        1
        for e0, e1 in zip(a0_eps, a1_eps)
        if (e0["final_guard_share"] >= 0.70 and e0["final_reserve"] > 0.0)
        and not (e1["final_guard_share"] >= 0.70 and e1["final_reserve"] > 0.0)
    )
    h1_p = exact_sign_test_two_sided_ge(h1_wins, h1_losses)

    s0 = arm_summary["Arm0_WellMixed_CostlyPunisher"]
    s1 = arm_summary["Arm1_Assortative_AirGap_ColdStart"]
    s2 = arm_summary["Arm2_Assortative_LowR_HighCost_Wall"]
    s3 = arm_summary["Arm3_WTA_Monopoly_Wall"]
    s4 = arm_summary["Arm4_VerificationLag_Breach_Wall"]

    verdicts = {
        "H1_assortative_airgap_coldstart_bootstrap": {
            "passed": (s1["bootstrap_rate"] >= 0.90 and s0["collapse_05_rate"] >= 0.90 and h1_p <= 0.01),
            "arm1_bootstrap_rate": s1["bootstrap_rate"],
            "arm0_collapse_05_rate": s0["collapse_05_rate"],
            "sign_test_wins": h1_wins,
            "sign_test_losses": h1_losses,
            "sign_test_p": h1_p,
        },
        "H2_wellmixed_second_order_freeriding": {
            "passed": (s0["second_order_growth_rate"] >= 0.80),
            "arm0_second_order_growth_rate": s0["second_order_growth_rate"],
        },
        "H3_cost_threshold_defeat_wall": {
            "passed": (s2["fail_10_rate"] >= 0.90),
            "arm2_fail_10_rate": s2["fail_10_rate"],
            "arm2_mean_final_guard": s2["mean_final_guard"],
        },
        "H4_wta_monopoly_defeat_wall": {
            "passed": (s3["wta_fail_rate"] >= 0.90),
            "arm3_wta_fail_rate": s3["wta_fail_rate"],
            "arm3_mean_final_reserve": s3["mean_final_reserve"],
        },
        "H5_verification_lag_defeat_wall": {
            "passed": (s4["lag_fail_rate"] >= 0.80),
            "arm4_lag_fail_rate": s4["lag_fail_rate"],
            "arm4_mean_final_guard": s4["mean_final_guard"],
        },
    }

    # 4D Phase-Diagram Slices (N=10 sweep seeds)
    sweep_seeds = list(range(spec["disjoint_seeds"]["phase_sweep"]["start"],
                             spec["disjoint_seeds"]["phase_sweep"]["start"] + spec["disjoint_seeds"]["phase_sweep"]["count"]))
    r_c_slice = []
    for r_val in spec["phase_grid"]["r_values"]:
        for c_val in spec["phase_grid"]["c_ver_values"]:
            cfg = ArmConfig(name="grid_rc", mode="airgap", r=r_val, c_ver=c_val, wta_w=0.0, tau=4, ver_lag=0)
            eps = [simulate_episode(cfg, s) for s in sweep_seeds]
            boot = sum(1 for e in eps if e["final_guard_share"] >= 0.70 and e["final_reserve"] > 0.0) / float(len(eps))
            r_c_slice.append({
                "r": r_val,
                "c_ver": c_val,
                "algebraic_margin": round(r_val * (cfg.b - cfg.c_coop) - c_val, 4),
                "bootstrap_rate": boot,
            })

    tau_w_slice = []
    for tau_val in spec["phase_grid"]["tau_values"]:
        for w_val in spec["phase_grid"]["wta_w_values"]:
            cfg = ArmConfig(name="grid_tw", mode="airgap", r=0.70, c_ver=0.20, wta_w=w_val, tau=tau_val, ver_lag=0)
            eps = [simulate_episode(cfg, s) for s in sweep_seeds]
            boot = sum(1 for e in eps if e["final_guard_share"] >= 0.70 and e["final_reserve"] > 0.0) / float(len(eps))
            net_wta = w_val - (cfg.delta ** tau_val) * cfg.s_dmg
            tau_w_slice.append({
                "tau": tau_val,
                "wta_w": w_val,
                "discounted_wta_net": round(net_wta, 4),
                "bootstrap_rate": boot,
            })

    return {
        "experiment_id": spec["experiment_id"],
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "sha256": spec["sha256"],
        "arm_summary": arm_summary,
        "hypotheses": verdicts,
        "all_passed": all(v["passed"] for v in verdicts.values()),
        "phase_slices": {
            "r_vs_c_ver": r_c_slice,
            "tau_vs_wta_w": tau_w_slice,
        },
    }


def render_results_md(out: dict[str, Any]) -> str:
    lines = [
        "# Multi-Polar Cold-Start Bootstrap & Hard Walls (`MAB1`) — Held-Out Results",
        "",
        f"- **Certification Lock:** `{out['overall_certification']}`",
        f"- **`PROTOCOL.md` SHA-256:** `{out['sha256']['PROTOCOL.md']}`",
        f"- **`run_bootstrap_phase_lab.py` SHA-256:** `{out['sha256']['run_bootstrap_phase_lab.py']}`",
        f"- **All Pre-Registered Hypotheses Passed:** `{out['all_passed']}`",
        "",
        "## Held-Out Arm Summary (`N = 80`, seeds `86101..86180`)",
        "",
        "| Arm | Mean Final Guard | Mean Final Def | Mean Final Reserve | Bootstrap Rate (`>=0.70 & R>0`) |",
        "|---|---|---|---|---|",
    ]
    for name, s in out["arm_summary"].items():
        lines.append(
            f"| `{name}` | `{s['mean_final_guard']:.4f}` | `{s['mean_final_def']:.4f}` | "
            f"`{s['mean_final_reserve']:.2f}` | `{s['bootstrap_rate']:.4f}` (`{s['bootstrap_count']}/80`) |"
        )
    lines.extend([
        "",
        "## Pre-Registered Verdicts",
        "",
        "| Hypothesis | Verdict | Evidence |",
        "|---|---|---|",
    ])
    for hid, v in out["hypotheses"].items():
        tag = "PASS" if v["passed"] else "FAIL"
        details = ", ".join(f"{k}={val:.4g}" if isinstance(val, float) else f"{k}={val}" for k, val in v.items() if k != "passed")
        lines.append(f"| `{hid}` | **`{tag}`** | `{details}` |")
    lines.extend([
        "",
        "## Phase Slice `(r × c_ver)` (`N = 10` sweep seeds)",
        "",
        "| `r` | `c_ver` | Algebraic Margin `r*(b-c)-c_ver` | Bootstrap Rate |",
        "|---|---|---|---|",
    ])
    for row in out["phase_slices"]["r_vs_c_ver"]:
        lines.append(f"| `{row['r']:.2f}` | `{row['c_ver']:.2f}` | `{row['algebraic_margin']:+.4f}` | `{row['bootstrap_rate']:.2f}` |")
    lines.extend([
        "",
        "## Phase Slice `(τ × W)` (`r=0.70, c_ver=0.20, δ=0.85, s_dmg=4.0`)",
        "",
        "| `τ` | `W` | `W - δ^τ s_dmg` | Bootstrap Rate |",
        "|---|---|---|---|",
    ])
    for row in out["phase_slices"]["tau_vs_wta_w"]:
        lines.append(f"| `{row['tau']}` | `{row['wta_w']:.1f}` | `{row['discounted_wta_net']:+.4f}` | `{row['bootstrap_rate']:.2f}` |")
    lines.append("")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    spec = verify_freeze()
    if args.verify_only:
        print("Freeze manifest SHA-256 verification OK.")
        return 0
    out = run_all(spec)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    SUMMARY_PATH.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_results_md(out), encoding="utf-8")
    print(f"Completed MAB1 held-out run. all_passed={out['all_passed']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
