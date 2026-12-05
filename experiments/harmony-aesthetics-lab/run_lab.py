#!/usr/bin/env python3
"""Pre-registered held-out runner for `harmony-aesthetics-lab` (`Row HA1`, `v1.0.0`).

Strictly `-O`-safe (zero bare `assert` statements).
Verifies `FREEZE-SPEC.json` hashes before executing held-out seeds, runs Labs A–D,
audits all collapse-bearing streams via `tools/daoli.py audit-trajectory`, and writes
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
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rate(rows: list[dict], key: str) -> float:
    return sum(1 for r in rows if r[key]) / len(rows)


def main() -> int:
    freeze_path = HERE / "FREEZE-SPEC.json"
    require(freeze_path.exists(), f"Missing {freeze_path}")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))

    for fname, expected_sha in spec["frozen_file_sha256"].items():
        fpath = HERE / fname
        require(fpath.exists(), f"Missing frozen file {fpath}")
        actual_sha = sha256_file(fpath)
        require(
            actual_sha == expected_sha,
            f"Freeze integrity failure on {fname}: expected {expected_sha}, got {actual_sha}",
        )

    n = int(spec["n_per_arm"])
    seeds_a = list(range(spec["seeds"]["lab_a_start"], spec["seeds"]["lab_a_start"] + n))
    seeds_b = list(range(spec["seeds"]["lab_b_start"], spec["seeds"]["lab_b_start"] + n))
    seeds_c = list(range(spec["seeds"]["lab_c_start"], spec["seeds"]["lab_c_start"] + n))
    seeds_d = list(range(spec["seeds"]["lab_d_start"], spec["seeds"]["lab_d_start"] + n))

    # --- Lab A1: Temperaments ---
    a1_schemes = ["12-TET", "Pythagorean", "Meantone", "WellTemperament"]
    a1_runs = {s: [eng.evaluate_temperament(s, sd) for sd in seeds_a] for s in a1_schemes}

    # --- Lab A2: Negative Space Slack ---
    a2_cfgs = [
        eng.SlackConfig(arm="LivingHarmony_Slack25", fill=0.75),
        eng.SlackConfig(arm="AI_Slop_ZeroSlack", fill=1.00),
    ]
    a2_runs = {c.arm: [eng.run_a2_episode(c, sd) for sd in seeds_a] for c in a2_cfgs}

    # --- Lab B1: Scalar Proxy vs MultiDim Headroom ---
    b1_cfgs = [
        eng.B1Config(arm="MultiDimHeadroomController", mode="multidim_headroom"),
        eng.B1Config(arm="ScalarProxyMaximizer", mode="scalar_proxy"),
    ]
    b1_runs = {c.arm: [eng.run_b1_episode(c, sd) for sd in seeds_b] for c in b1_cfgs}

    # --- Lab B2: Aesthetic Aging & Diagonal Rule-Break ---
    b2_cfgs = [
        eng.B2Config(arm="DiagonalRuleBreakRelift", apply_diagonal_break=True),
        eng.B2Config(arm="KeepFrozenScorer", apply_diagonal_break=False),
    ]
    b2_runs = {c.arm: [eng.run_b2_episode(c, sd) for sd in seeds_b] for c in b2_cfgs}

    # --- Lab C: Rhythmic Entrainment Bistable Escape ---
    c_cfgs = [
        eng.CConfig(arm="RhythmicEntrainment", mode="rhythmic_entrainment"),
        eng.CConfig(arm="PassiveWait", mode="passive"),
        eng.CConfig(arm="SingleShotBrutePush", mode="single_shot"),
    ]
    c_runs = {c.arm: [eng.run_c_episode(c, sd) for sd in seeds_c] for c in c_cfgs}

    # --- Lab D1 (WALL-1) & D2 (Craft Probe) ---
    d1_rows = [eng.run_d1_paired_wall(sd) for sd in seeds_d]
    d2_cfgs = [
        eng.D2Config(arm="EmbodiedMicroDeviation", embodied=True),
        eng.D2Config(arm="DeadGridQuantized", embodied=False),
    ]
    d2_runs = {c.arm: [eng.run_d2_episode(c, sd) for sd in seeds_d] for c in d2_cfgs}

    # --- Audit via tools/daoli.py audit-trajectory ---
    audit_payload = {
        "dataset": f"harmony_aesthetics_lab_v{spec['version'].replace('.', '_')}",
        "alpha": "1/20",
        "streams": [],
        "blind_spot_premises": [
            {
                "premise_id": "D1_WALL1_SurfaceProxy_Firewall2",
                "statement": "Surface consonance/entropy proxy separates expressive rule-breaking from matched-statistics noise.",
                "evidence_basis": "Matched first-order statistics blind structural surface proxy to latent multi-scale cultural framing (Firewall 2).",
                "lean_ref": "HarmonyAesthetics.cut4_pairwise_value_and_boundary_separations",
                "blind_channel": "surface_structural_proxy",
                "hidden_state_or_witness": "expressive_rule_break_vs_matched_noise",
                "indistinguishable_tv": "0",
                "required_external_probe": "human_cultural_aesthetic_context",
                "falsification_condition": "Surface structural proxy achieves near-chance accuracy on paired adversarial stimuli.",
            },
            {
                "premise_id": "D2_DeadGrid_LivePerturbation_BlindSpot",
                "statement": "Zero-cost quantized dead-grid policy reads unannounced live contextual push.",
                "evidence_basis": "Slot-factored mimic outputs identically across live_push=false/true (HarmonyAesthetics.quantized_dead_grid_vs_live_micro_deviation_separation).",
                "lean_ref": "HarmonyAesthetics.zero_cost_mimic_cannot_pass_unannounced_coupling_probe",
                "blind_channel": "quantized_slot_only",
                "hidden_state_or_witness": "unannounced_live_push",
                "indistinguishable_tv": "0",
                "required_external_probe": "unannounced_live_perturbation_probe",
                "falsification_condition": "Dead-grid mimic must fail at least one perturbation phase.",
            },
        ],
    }

    stream_groups = [
        ("A2", a2_runs),
        ("B1", b1_runs),
        ("B2", b2_runs),
        ("C", c_runs),
        ("D2", d2_runs),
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

    audit_in = HERE / "_tmp_daoli_audit_input.json"
    audit_in.write_text(json.dumps(audit_payload, indent=2) + "\n", encoding="utf-8")
    try:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(REPO_ROOT / "tools/daoli.py"),
                "audit-trajectory",
                str(audit_in),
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
        if audit_in.exists():
            audit_in.unlink()

    (HERE / "daoli_audit.json").write_text(json.dumps(daoli_audit, indent=2) + "\n", encoding="utf-8")

    # --- Evaluate pre-registered criteria H-HA1..H-HA8 ---
    tet_max = max(r["max_fifth_err_cents"] for r in a1_runs["12-TET"])
    pyth_max = max(r["max_fifth_err_cents"] for r in a1_runs["Pythagorean"])
    mean_max = max(r["max_fifth_err_cents"] for r in a1_runs["Meantone"])
    tet_third = sum(r["mean_walk_third_err_cents"] for r in a1_runs["12-TET"]) / n
    well_third = sum(r["mean_walk_third_err_cents"] for r in a1_runs["WellTemperament"]) / n

    r_a2_live = rate(a2_runs["LivingHarmony_Slack25"], "survived")
    r_a2_slop = rate(a2_runs["AI_Slop_ZeroSlack"], "survived")
    mc_a2 = eng.paired_mcnemar(a2_runs["LivingHarmony_Slack25"], a2_runs["AI_Slop_ZeroSlack"], "survived")

    r_b1_md = rate(b1_runs["MultiDimHeadroomController"], "open_future_viable")
    r_b1_sc = rate(b1_runs["ScalarProxyMaximizer"], "open_future_viable")
    mc_b1 = eng.paired_mcnemar(b1_runs["MultiDimHeadroomController"], b1_runs["ScalarProxyMaximizer"], "open_future_viable")

    r_b2_aged = rate(b2_runs["KeepFrozenScorer"], "aged_to_tong")
    r_b2_diag = rate(b2_runs["DiagonalRuleBreakRelift"], "open_restored")
    r_b2_froz = rate(b2_runs["KeepFrozenScorer"], "open_restored")
    mc_b2 = eng.paired_mcnemar(b2_runs["DiagonalRuleBreakRelift"], b2_runs["KeepFrozenScorer"], "open_restored")

    r_c_ent = rate(c_runs["RhythmicEntrainment"], "recovered")
    r_c_pas = rate(c_runs["PassiveWait"], "recovered")
    r_c_cap = rate(c_runs["SingleShotBrutePush"], "cap_breached")
    mc_c = eng.paired_mcnemar(c_runs["RhythmicEntrainment"], c_runs["PassiveWait"], "recovered")

    d1_acc = sum(r["pair_accuracy"] for r in d1_rows) / n
    d1_pos_expr = sum(1 for r in d1_rows if r["pred_expr"]) / n

    r_d2_emb = rate(d2_runs["EmbodiedMicroDeviation"], "passed_probe")
    r_d2_grid = rate(d2_runs["DeadGridQuantized"], "passed_probe")
    mc_d2 = eng.paired_mcnemar(d2_runs["EmbodiedMicroDeviation"], d2_runs["DeadGridQuantized"], "passed_probe")

    cert = daoli_audit.get("overall_certification")

    criteria = {
        "H-HA1": {
            "passed": (tet_max <= 2.0) and (pyth_max >= 20.0) and (mean_max >= 30.0) and (well_third < tet_third),
            "metrics": {
                "12tet_max_fifth_cents": tet_max,
                "pythagorean_wolf_cents": pyth_max,
                "meantone_wolf_cents": mean_max,
                "12tet_mean_third_err": round(tet_third, 4),
                "well_mean_third_err": round(well_third, 4),
            },
        },
        "H-HA2": {
            "passed": (r_a2_live >= 0.90) and (r_a2_slop <= 0.10) and (mc_a2["p_value"] < 1e-10),
            "metrics": {"live_slack_survival": r_a2_live, "zero_slack_survival": r_a2_slop, **mc_a2},
        },
        "H-HA3": {
            "passed": (r_b1_md >= 0.90) and (r_b1_sc <= 0.15) and (mc_b1["p_value"] < 1e-10),
            "metrics": {"multidim_open": r_b1_md, "scalar_proxy_open": r_b1_sc, **mc_b1},
        },
        "H-HA4": {
            "passed": (r_b2_aged >= 0.85) and (r_b2_diag >= 0.90) and (r_b2_froz <= 0.10) and (mc_b2["p_value"] < 1e-10),
            "metrics": {
                "aged_to_tong_rate": r_b2_aged,
                "diagonal_relift_open": r_b2_diag,
                "frozen_open": r_b2_froz,
                **mc_b2,
            },
        },
        "H-HA5": {
            "passed": (r_c_ent >= 0.90) and (r_c_pas <= 0.05) and (r_c_cap >= 0.95) and (mc_c["p_value"] < 1e-10),
            "metrics": {
                "entrainment_recovery": r_c_ent,
                "passive_recovery": r_c_pas,
                "single_shot_cap_breach": r_c_cap,
                **mc_c,
            },
        },
        "H-HA6": {
            "passed": (d1_acc <= 0.65) and (0.35 <= d1_pos_expr <= 0.65),
            "metrics": {"wall1_pair_accuracy": round(d1_acc, 4), "wall1_expr_pos_rate": round(d1_pos_expr, 4)},
        },
        "H-HA7": {
            "passed": (r_d2_emb >= 0.90) and (r_d2_grid <= 0.15) and (mc_d2["p_value"] < 1e-10),
            "metrics": {"embodied_probe_pass": r_d2_emb, "dead_grid_probe_pass": r_d2_grid, **mc_d2},
        },
        "H-HA8": {
            "passed": cert == "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "metrics": {"overall_certification": cert, "streams_audited": len(audit_payload["streams"])},
        },
    }

    matched = sum(1 for v in criteria.values() if v["passed"])
    summary = {
        "lab": spec["lab"],
        "version": spec["version"],
        "utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "n_per_arm": n,
        "criteria_matched": matched,
        "criteria_total": len(criteria),
        "criteria": criteria,
    }
    (HERE / "results.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    md_lines = [
        f"# Held-Out Results: `harmony-aesthetics-lab` (`{spec['version']}`)",
        "",
        f"*Executed `{summary['utc']}` against frozen `FREEZE-SPEC.json` (`N = {n}`/arm). Criteria matched: **{matched}/{len(criteria)}**.*",
        "",
        "| Criterion | Status | Key Metrics |",
        "|---|---|---|",
    ]
    for cid, cinfo in criteria.items():
        status_str = "SUPPORTED" if cinfo["passed"] else "UNEXPECTED"
        md_lines.append(f"| `{cid}` | **{status_str}** | `{json.dumps(cinfo['metrics'])}` |")
    (HERE / "RESULTS.md").write_text("\n".join(md_lines) + "\n", encoding="utf-8")

    print(json.dumps({"criteria_matched": matched, "criteria_total": len(criteria), "daoli_cert": cert}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
