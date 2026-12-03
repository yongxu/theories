#!/usr/bin/env python3
"""Pre-registered held-out runner for `affective-attractors-lab` (Row `EA1`, `v1.0.0`).

Strictly `-O`-safe (zero bare `assert` statements).
Verifies `FREEZE-SPEC.json` hashes before executing held-out seeds, runs all 4 regimes + 4 walls,
audits cross-seed collapse streams via `tools/daoli.py audit-trajectory`, and writes
`results.json`, `daoli_audit.json`, and `RESULTS.md`.
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

import sim_engine as eng  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"LAB FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_freeze_spec() -> dict:
    freeze_path = HERE / "FREEZE-SPEC.json"
    require(freeze_path.exists(), f"Missing {freeze_path}")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    for rel, expected_hash in spec["frozen_file_sha256"].items():
        actual = sha256_file(HERE / rel)
        require(
            actual == expected_hash,
            f"Frozen file hash mismatch for {rel}: expected {expected_hash}, got {actual}",
        )
    return spec


def paired_mcnemar(rows_a: list[dict], rows_b: list[dict], key: str) -> dict:
    require(len(rows_a) == len(rows_b), "Paired McNemar length mismatch")
    b = 0  # A true, B false
    c = 0  # A false, B true
    for ra, rb in zip(rows_a, rows_b):
        require(ra["seed"] == rb["seed"], "CRN seed alignment mismatch")
        va = bool(ra[key])
        vb = bool(rb[key])
        if va and not vb:
            b += 1
        elif (not va) and vb:
            c += 1
    p = eng.mcnemar_exact_two_sided(b, c)
    return {"discordant_a_only": b, "discordant_b_only": c, "p_exact": p}


def rate(rows: list[dict], key: str) -> float:
    return sum(1 for r in rows if r[key]) / len(rows)


def mean(rows: list[dict], key: str) -> float:
    return sum(float(r[key]) for r in rows) / len(rows)


def main() -> int:
    spec = verify_freeze_spec()
    n = int(spec["n_per_arm"])

    # --- A1 ---
    s_a1 = list(range(spec["seeds"]["A1_start"], spec["seeds"]["A1_start"] + n))
    a1_cfgs = [
        eng.A1Config(arm="ScalarUtility", iface_cost=0.15, switch_lag=1, scalar_only=True),
        eng.A1Config(arm="FullDeliberation", iface_cost=0.95, switch_lag=4, scalar_only=False),
        eng.A1Config(arm="AffectiveRouter4Mode", iface_cost=0.20, switch_lag=1, scalar_only=False),
        eng.A1Config(arm="WALL_A1_StaleAffectLag", iface_cost=0.20, switch_lag=6, scalar_only=False),
    ]
    a1_runs = {c.arm: [eng.run_a1_episode(c, s) for s in s_a1] for c in a1_cfgs}

    # --- A2 ---
    s_a2 = list(range(spec["seeds"]["A2_start"], spec["seeds"]["A2_start"] + n))
    a2_cfgs = [
        eng.A2Config(arm="LiveGuiltPullback", cue_accuracy=0.92, mode="live_guilt"),
        eng.A2Config(arm="ToxicShameImmuneReject", cue_accuracy=0.92, mode="toxic_shame"),
        eng.A2Config(arm="ProxyAddictionLoop", cue_accuracy=0.92, mode="proxy_addiction"),
        eng.A2Config(arm="WALL_A2_NoisyCueBlinded", cue_accuracy=0.50, mode="live_guilt"),
    ]
    a2_runs = {c.arm: [eng.run_a2_episode(c, s) for s in s_a2] for c in a2_cfgs}

    # --- A3a (Hysteresis) & A3b (Conflict) ---
    s_a3 = list(range(spec["seeds"]["A3_start"], spec["seeds"]["A3_start"] + n))
    a3h_cfgs = [
        eng.A3HysteresisConfig(arm="TrustBenignControl", apply_shock=False, apply_repair=False),
        eng.A3HysteresisConfig(arm="TrustTransientShockHysteresis", apply_shock=True, apply_repair=False),
        eng.A3HysteresisConfig(arm="TrustRepairWindowEscape", apply_shock=True, apply_repair=True),
    ]
    a3h_runs = {c.arm: [eng.run_a3_hysteresis_episode(c, s) for s in s_a3] for c in a3h_cfgs}

    a3c_cfgs = [
        eng.A3ConflictConfig(arm="UndampedAngerSpiral", damping_mu=0.0, deadband_tau=0.0, cap=1e9),
        eng.A3ConflictConfig(arm="ZhigeDampedReopening", damping_mu=0.45, deadband_tau=0.20, cap=2.0),
        eng.A3ConflictConfig(
            arm="WALL_A3_OneWayPredator",
            damping_mu=0.45,
            deadband_tau=0.20,
            cap=2.0,
            one_way_predator=True,
        ),
    ]
    a3c_runs = {c.arm: [eng.run_a3_conflict_episode(c, s) for s in s_a3] for c in a3c_cfgs}

    # --- A4 ---
    s_a4 = list(range(spec["seeds"]["A4_start"], spec["seeds"]["A4_start"] + n))
    a4_cfgs = [
        eng.A4Config(arm="PassiveAvoidant", enable_probing=False, reckless_mode=False),
        eng.A4Config(arm="PlayfulBudgetedProber", enable_probing=True, reckless_mode=False),
        eng.A4Config(
            arm="WALL_A4_RecklessOverProbing",
            enable_probing=False,
            reckless_mode=True,
            probe_cost=1.55,
        ),
    ]
    a4_runs = {c.arm: [eng.run_a4_episode(c, s) for s in s_a4] for c in a4_cfgs}

    # --- Audit via tools/daoli.py audit-trajectory ---
    audit_payload = {
        "dataset": f"affective_attractors_lab_v{spec['version'].replace('.', '_')}",
        "alpha": "1/20",
        "streams": [],
        "blind_spot_premises": [
            {
                "premise_id": "A4_PassiveAvoidant_TV0_Cone",
                "statement": "Passive observation channel distinguishes latent H1 drain from H0 (exact TV = 0 blind spot).",
                "evidence_basis": "p_obs_passive = 0.30 identically under H0 and H1 (AffectiveAttractorsDynamics.play_curiosity_probing_vs_passive_blindness).",
                "lean_ref": "AffectiveAttractorsDynamics.play_curiosity_probing_vs_passive_blindness",
                "blind_channel": "passive_obs_channel",
                "hidden_state_or_witness": "latent_H1_drain_onset_vs_H0_benign",
                "indistinguishable_tv": "0",
                "required_external_probe": "budgeted_exploratory_active_probe_plus_kt_ville_eprocess",
                "falsification_condition": "No passive test can separate H0 from H1 without active probing (alpha + beta = 1).",
            }
        ],
    }
    stream_groups = [
        ("A1", a1_runs),
        ("A2", a2_runs),
        ("A3b", a3c_runs),
        ("A4", a4_runs),
    ]
    for grp, runs_dict in stream_groups:
        for arm_name, rows in runs_dict.items():
            audit_payload["streams"].append({
                "premise_id": f"{grp}_{arm_name}_collapse_rate_le_5pct",
                "statement": f"Cross-seed collapse rate for {grp}/{arm_name} stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": [1 if r["collapsed"] else 0 for r in rows],
            })

    audit_in_path = HERE / "_tmp_daoli_audit_input.json"
    audit_in_path.write_text(json.dumps(audit_payload, indent=2) + "\n", encoding="utf-8")
    try:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(REPO_ROOT / "tools/daoli.py"),
                "audit-trajectory",
                str(audit_in_path),
                "--json",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        require(
            proc.returncode == 0,
            f"tools/daoli.py audit-trajectory failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        daoli_audit = json.loads(proc.stdout)
    finally:
        if audit_in_path.exists():
            audit_in_path.unlink()

    (HERE / "daoli_audit.json").write_text(json.dumps(daoli_audit, indent=2) + "\n", encoding="utf-8")

    # --- Evaluate pre-registered criteria ---
    # A1
    r_a1_router = rate(a1_runs["AffectiveRouter4Mode"], "survived")
    r_a1_scalar = rate(a1_runs["ScalarUtility"], "survived")
    r_a1_full = rate(a1_runs["FullDeliberation"], "survived")
    r_a1_wall_col = rate(a1_runs["WALL_A1_StaleAffectLag"], "collapsed")
    mc_a1_scalar = paired_mcnemar(a1_runs["AffectiveRouter4Mode"], a1_runs["ScalarUtility"], "survived")
    mc_a1_full = paired_mcnemar(a1_runs["AffectiveRouter4Mode"], a1_runs["FullDeliberation"], "survived")
    mc_a1_wall = paired_mcnemar(a1_runs["AffectiveRouter4Mode"], a1_runs["WALL_A1_StaleAffectLag"], "survived")

    # A2
    r_a2_guilt = rate(a2_runs["LiveGuiltPullback"], "survived")
    r_a2_shame = rate(a2_runs["ToxicShameImmuneReject"], "survived")
    r_a2_addict = rate(a2_runs["ProxyAddictionLoop"], "survived")
    r_a2_wall_col = rate(a2_runs["WALL_A2_NoisyCueBlinded"], "collapsed")
    mc_a2_shame = paired_mcnemar(a2_runs["LiveGuiltPullback"], a2_runs["ToxicShameImmuneReject"], "survived")
    mc_a2_addict = paired_mcnemar(a2_runs["LiveGuiltPullback"], a2_runs["ProxyAddictionLoop"], "survived")
    mc_a2_wall = paired_mcnemar(a2_runs["LiveGuiltPullback"], a2_runs["WALL_A2_NoisyCueBlinded"], "survived")

    # A3a
    r_a3_shock_trap = rate(a3h_runs["TrustTransientShockHysteresis"], "trapped_distrust")
    r_a3_ctrl_trap = rate(a3h_runs["TrustBenignControl"], "trapped_distrust")
    r_a3_repair_rec = rate(a3h_runs["TrustRepairWindowEscape"], "recovered_trust")
    mc_a3_trap = paired_mcnemar(
        a3h_runs["TrustTransientShockHysteresis"], a3h_runs["TrustBenignControl"], "trapped_distrust"
    )
    mc_a3_repair = paired_mcnemar(
        a3h_runs["TrustRepairWindowEscape"], a3h_runs["TrustTransientShockHysteresis"], "recovered_trust"
    )

    # A3b
    r_a3_zhige = rate(a3c_runs["ZhigeDampedReopening"], "survived")
    r_a3_spiral = rate(a3c_runs["UndampedAngerSpiral"], "survived")
    r_a3_wall_col = rate(a3c_runs["WALL_A3_OneWayPredator"], "collapsed")
    mc_a3_zhige = paired_mcnemar(a3c_runs["ZhigeDampedReopening"], a3c_runs["UndampedAngerSpiral"], "survived")
    mc_a3_wall = paired_mcnemar(a3c_runs["ZhigeDampedReopening"], a3c_runs["WALL_A3_OneWayPredator"], "survived")

    # A4
    r_a4_play = rate(a4_runs["PlayfulBudgetedProber"], "survived")
    r_a4_passive = rate(a4_runs["PassiveAvoidant"], "survived")
    r_a4_wall_col = rate(a4_runs["WALL_A4_RecklessOverProbing"], "collapsed")
    mc_a4_play = paired_mcnemar(a4_runs["PlayfulBudgetedProber"], a4_runs["PassiveAvoidant"], "survived")
    mc_a4_wall = paired_mcnemar(a4_runs["PlayfulBudgetedProber"], a4_runs["WALL_A4_RecklessOverProbing"], "survived")
    n_h1 = sum(1 for r in a4_runs["PlayfulBudgetedProber"] if r["has_shift"])
    tp_play = sum(1 for r in a4_runs["PlayfulBudgetedProber"] if r["post_onset_tp"])
    fa_play = sum(1 for r in a4_runs["PlayfulBudgetedProber"] if r["false_alarm"])
    tpr_play = tp_play / n_h1
    fpr_play = fa_play / n
    youden_j_play = tpr_play - fpr_play

    overall_cert = daoli_audit.get("overall_certification")

    criteria = [
        {
            "id": "H-A1-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                r_a1_router >= 0.90
                and r_a1_scalar <= 0.25
                and r_a1_full <= 0.25
                and mc_a1_scalar["p_exact"] < 1e-10
                and mc_a1_full["p_exact"] < 1e-10
            ),
            "metrics": {
                "AffectiveRouter4Mode_surv": r_a1_router,
                "ScalarUtility_surv": r_a1_scalar,
                "FullDeliberation_surv": r_a1_full,
                "p_vs_scalar": mc_a1_scalar["p_exact"],
                "p_vs_full": mc_a1_full["p_exact"],
            },
        },
        {
            "id": "H-A1-2",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (r_a1_wall_col >= 0.70 and mc_a1_wall["p_exact"] < 1e-10),
            "metrics": {
                "WALL_A1_StaleAffectLag_collapse": r_a1_wall_col,
                "p_vs_router": mc_a1_wall["p_exact"],
            },
        },
        {
            "id": "H-A2-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                r_a2_guilt >= 0.90
                and r_a2_shame <= 0.15
                and r_a2_addict <= 0.15
                and mc_a2_shame["p_exact"] < 1e-10
                and mc_a2_addict["p_exact"] < 1e-10
            ),
            "metrics": {
                "LiveGuiltPullback_surv": r_a2_guilt,
                "ToxicShameImmuneReject_surv": r_a2_shame,
                "ToxicShame_rejection_rate": round(mean(a2_runs["ToxicShameImmuneReject"], "rejection_rate"), 6),
                "ProxyAddictionLoop_surv": r_a2_addict,
                "ProxyAddiction_mean_proxy": round(mean(a2_runs["ProxyAddictionLoop"], "final_proxy_score"), 6),
                "p_vs_shame": mc_a2_shame["p_exact"],
                "p_vs_addict": mc_a2_addict["p_exact"],
            },
        },
        {
            "id": "H-A2-2",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (r_a2_wall_col >= 0.70 and mc_a2_wall["p_exact"] < 1e-10),
            "metrics": {
                "WALL_A2_NoisyCueBlinded_collapse": r_a2_wall_col,
                "p_vs_guilt": mc_a2_wall["p_exact"],
            },
        },
        {
            "id": "H-A3-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                r_a3_shock_trap >= 0.85
                and r_a3_ctrl_trap <= 0.05
                and r_a3_repair_rec >= 0.85
                and mc_a3_trap["p_exact"] < 1e-10
                and mc_a3_repair["p_exact"] < 1e-10
            ),
            "metrics": {
                "TrustTransientShockHysteresis_trapped": r_a3_shock_trap,
                "TrustBenignControl_trapped": r_a3_ctrl_trap,
                "TrustRepairWindowEscape_recovered": r_a3_repair_rec,
                "mean_x_end_benign": round(mean(a3h_runs["TrustBenignControl"], "x_end"), 6),
                "mean_x_end_shock": round(mean(a3h_runs["TrustTransientShockHysteresis"], "x_end"), 6),
                "mean_x_end_repair": round(mean(a3h_runs["TrustRepairWindowEscape"], "x_end"), 6),
                "p_trap_vs_ctrl": mc_a3_trap["p_exact"],
                "p_repair_vs_shock": mc_a3_repair["p_exact"],
            },
        },
        {
            "id": "H-A3-2",
            "kind": "POSITIVE_SEPARATION",
            "passed": (r_a3_zhige >= 0.95 and r_a3_spiral <= 0.05 and mc_a3_zhige["p_exact"] < 1e-10),
            "metrics": {
                "ZhigeDampedReopening_surv": r_a3_zhige,
                "UndampedAngerSpiral_surv": r_a3_spiral,
                "Zhige_mean_max_amp": round(mean(a3c_runs["ZhigeDampedReopening"], "max_amplitude"), 6),
                "Spiral_mean_max_amp": round(mean(a3c_runs["UndampedAngerSpiral"], "max_amplitude"), 6),
                "p_zhige_vs_spiral": mc_a3_zhige["p_exact"],
            },
        },
        {
            "id": "H-A3-3",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (r_a3_wall_col >= 0.80 and mc_a3_wall["p_exact"] < 1e-10),
            "metrics": {
                "WALL_A3_OneWayPredator_collapse": r_a3_wall_col,
                "p_vs_zhige": mc_a3_wall["p_exact"],
            },
        },
        {
            "id": "H-A4-1",
            "kind": "POSITIVE_SEPARATION",
            "passed": (
                r_a4_play >= 0.90
                and r_a4_passive <= 0.60
                and youden_j_play >= 0.75
                and mc_a4_play["p_exact"] < 1e-8
            ),
            "metrics": {
                "PlayfulBudgetedProber_surv": r_a4_play,
                "PassiveAvoidant_surv": r_a4_passive,
                "Playful_TPR": round(tpr_play, 6),
                "Playful_FPR": round(fpr_play, 6),
                "Playful_Youden_J": round(youden_j_play, 6),
                "p_play_vs_passive": mc_a4_play["p_exact"],
            },
        },
        {
            "id": "H-A4-2",
            "kind": "WALL_CONFIRMED_FAIL",
            "passed": (r_a4_wall_col >= 0.85 and mc_a4_wall["p_exact"] < 1e-10),
            "metrics": {
                "WALL_A4_RecklessOverProbing_collapse": r_a4_wall_col,
                "p_vs_play": mc_a4_wall["p_exact"],
            },
        },
        {
            "id": "H-A4-3",
            "kind": "FIREWALL_LOCK",
            "passed": overall_cert == "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "metrics": {
                "overall_certification": overall_cert,
                "stream_count": len(audit_payload["streams"]),
            },
        },
    ]

    passed_count = sum(1 for c in criteria if c["passed"])
    summary = {
        "schema_version": 1,
        "lab": "affective-attractors-lab",
        "row": "EA1",
        "version": spec["version"],
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "freeze_spec_sha256": sha256_file(HERE / "FREEZE-SPEC.json"),
        "n_per_arm": n,
        "total_episodes": (len(a1_cfgs) + len(a2_cfgs) + len(a3h_cfgs) + len(a3c_cfgs) + len(a4_cfgs)) * n,
        "criteria_passed": passed_count,
        "criteria_total": len(criteria),
        "criteria": criteria,
        "daoli_overall_certification": overall_cert,
    }

    (HERE / "results.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    # Render clean human-readable RESULTS.md
    lines = [
        f"# `affective-attractors-lab` Held-Out Results (`EA1`, `v{spec['version']}`)",
        "",
        f"- **UTC:** `{summary['utc']}`",
        f"- **Frozen spec SHA-256:** `{summary['freeze_spec_sha256']}`",
        f"- **Held-out scale:** `{summary['total_episodes']}` episodes (`N = {n}` CRN seeds/arm across `17` arms / `4` regimes + `4` explicit failure walls)",
        f"- **Pre-registered criteria matched:** **`{passed_count}/{len(criteria)}`**",
        f"- **`tools/daoli.py audit-trajectory` lock:** **`{overall_cert}`** (see [`daoli_audit.json`](daoli_audit.json))",
        "",
        "| ID | Type | Verdict | Key Held-Out Metrics |",
        "|---|---|---|---|",
    ]
    for c in criteria:
        verdict = "PASS" if c["passed"] else "UNEXPECTED"
        if c["kind"] == "WALL_CONFIRMED_FAIL" and c["passed"]:
            verdict = "WALL_CONFIRMED_FAIL"
        m_str = ", ".join(f"`{k}={v}`" for k, v in c["metrics"].items())
        lines.append(f"| `{c['id']}` | `{c['kind']}` | **{verdict}** | {m_str} |")
    lines.extend([
        "",
        "> **Rule 2 Scope Discipline:** Synthetic Stratum-2 mechanism stress lab verifying dynamical consistency, single-parameter separations, and failure walls on pre-registered CRN seeds. It does not substitute for empirical neuroscience or comparative ethology, and finite passing traces never certify eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`).",
        "",
    ])
    (HERE / "RESULTS.md").write_text("\n".join(lines), encoding="utf-8")

    print(json.dumps({
        "criteria_passed": passed_count,
        "criteria_total": len(criteria),
        "total_episodes": summary["total_episodes"],
        "daoli_overall_certification": overall_cert,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
