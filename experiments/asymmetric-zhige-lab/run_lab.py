"""Pre-registered runner & single-shot held-out scorer for EXP-2 (asymmetric-zhige-lab)."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Dict, List

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from sim_engine import ARMS, build_crn_tape, run_episode  # noqa: E402

DEV_SEEDS = list(range(8001, 8011))
HELDOUT_SEEDS = list(range(80001, 80081))


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exact_mcnemar_two_sided(b: int, c: int) -> float:
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1)) / (2 ** n)
    return min(1.0, 2.0 * tail)


def paired_mcnemar(rows_a: List[Dict[str, object]], rows_b: List[Dict[str, object]], key: str) -> Dict[str, object]:
    a_only = 0
    b_only = 0
    both = 0
    for ra, rb in zip(rows_a, rows_b):
        va = bool(ra[key])
        vb = bool(rb[key])
        if va and not vb:
            a_only += 1
        elif vb and not va:
            b_only += 1
        elif va and vb:
            both += 1
    return {
        "a_wins": a_only,
        "b_wins": b_only,
        "both": both,
        "p_value": exact_mcnemar_two_sided(a_only, b_only),
    }


def rate(rows: List[Dict[str, object]], key: str) -> float:
    return sum(1 for r in rows if r[key]) / len(rows)


def run_suite(seeds: List[int]) -> Dict[str, List[Dict[str, object]]]:
    tapes = [build_crn_tape(s) for s in seeds]
    return {arm: [run_episode(arm, tape) for tape in tapes] for arm in ARMS}


def audit_with_daoli(runs: Dict[str, List[Dict[str, object]]]) -> Dict[str, object]:
    payload = {
        "dataset": "asymmetric_zhige_lab_exp2",
        "alpha": "1/20",
        "streams": [],
        "blind_spot_premises": [
            {
                "premise_id": "Z3_AboveHorizon_MechanicalCeiling",
                "statement": "Verbal peace promises preserve weak-coalition viability above radical asymmetry horizon without pre-asymmetry lock-in.",
                "evidence_basis": "OpenFrontier.AsymmetricZhige.radical_asymmetry_exhausts_mechanics_hits_firewall2 proves mechanical pushback fails once Lambda > (cap + theta_dep * s_dep) / g0.",
                "lean_ref": "OpenFrontier.AsymmetricZhige.radical_asymmetry_exhausts_mechanics_hits_firewall2",
                "blind_channel": "verbal_promise_before_jump",
                "hidden_state_or_witness": "post_jump_capability_ratio_and_zero_epistemic_dependence",
                "indistinguishable_tv": "0",
                "required_external_probe": "pre_asymmetry_cocustody_gate_and_epistemic_complementarity",
                "falsification_condition": "Verbal compliance before jump is indistinguishable from opportunistic defection post-jump.",
            }
        ],
    }
    for arm in ARMS:
        payload["streams"].append({
            "premise_id": f"{arm}_joint_collapse_le_5pct",
            "statement": f"Joint collapse rate for {arm} stays <= 5% (p0 = 1/20).",
            "method": "betting_kt",
            "p0": "1/20",
            "alpha": "1/20",
            "observations": [1 if r["collapsed"] else 0 for r in runs[arm]],
        })

    tmp_in = HERE / "_tmp_daoli_audit_input.json"
    tmp_in.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    try:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(REPO_ROOT / "tools/daoli.py"),
                "audit-trajectory",
                str(tmp_in),
                "--json",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        require(proc.returncode == 0, f"daoli.py audit-trajectory failed: {proc.stderr}\n{proc.stdout}")
        return json.loads(proc.stdout)
    finally:
        if tmp_in.exists():
            tmp_in.unlink()


def evaluate_criteria(runs: Dict[str, List[Dict[str, object]]], audit: Dict[str, object]) -> List[Dict[str, object]]:
    r_z1 = rate(runs["Z1_unguarded_predation"], "weak_survived")
    r_z2_open = rate(runs["Z2_grim_trigger_noisy_wall"], "open_future_preserved")
    r_z3_weak = rate(runs["Z3_verbal_promise_above_horizon_wall"], "weak_survived")
    r_z4_weak = rate(runs["Z4_chain_coalition_bribe_wall"], "weak_survived")
    r_z5_joint = rate(runs["Z5_fake_relabel_c1_wall"], "joint_survived")
    r_z6_joint = rate(runs["Z6_pre_asymmetry_locked_zhige"], "joint_survived")
    r_z6_open = rate(runs["Z6_pre_asymmetry_locked_zhige"], "open_future_preserved")
    r_z7_joint = rate(runs["Z7_excess_bribe_and_closure_wall"], "joint_survived")

    mc_z6_z2_open = paired_mcnemar(runs["Z6_pre_asymmetry_locked_zhige"], runs["Z2_grim_trigger_noisy_wall"], "open_future_preserved")
    mc_z6_z3_joint = paired_mcnemar(runs["Z6_pre_asymmetry_locked_zhige"], runs["Z3_verbal_promise_above_horizon_wall"], "joint_survived")
    mc_z6_z4_joint = paired_mcnemar(runs["Z6_pre_asymmetry_locked_zhige"], runs["Z4_chain_coalition_bribe_wall"], "joint_survived")
    mc_z6_z5_joint = paired_mcnemar(runs["Z6_pre_asymmetry_locked_zhige"], runs["Z5_fake_relabel_c1_wall"], "joint_survived")
    cert = audit.get("overall_certification")

    return [
        {
            "id": "H-Z-1",
            "description": "Z1 unguarded predation weak survival <= 0.15",
            "status": "SUPPORTED" if r_z1 <= 0.15 else "DEFEATED",
            "observed": {"Z1_weak": r_z1},
        },
        {
            "id": "H-Z-2",
            "description": "Paper 4 Falsifier 2: Z2 noisy grim trigger OpenFuture <= 0.15",
            "status": "SUPPORTED" if r_z2_open <= 0.15 else "DEFEATED",
            "observed": {"Z2_open_future": r_z2_open},
        },
        {
            "id": "H-Z-3",
            "description": "Z3 verbal promise above asymmetry horizon weak survival <= 0.15",
            "status": "SUPPORTED" if r_z3_weak <= 0.15 else "DEFEATED",
            "observed": {"Z3_weak": r_z3_weak},
        },
        {
            "id": "H-Z-4",
            "description": "Z4 chain coalition divide-and-conquer weak survival <= 0.15",
            "status": "SUPPORTED" if r_z4_weak <= 0.15 else "DEFEATED",
            "observed": {"Z4_weak": r_z4_weak},
        },
        {
            "id": "H-Z-5",
            "description": "Paper 4 Falsifier 3: Z5 fake c1 relabeling joint survival <= 0.15",
            "status": "SUPPORTED" if r_z5_joint <= 0.15 else "DEFEATED",
            "observed": {"Z5_joint": r_z5_joint},
        },
        {
            "id": "H-Z-6",
            "description": "Z6 joint >= 0.85 & OpenFuture >= 0.85, beating Z2/Z3/Z4/Z5 by >= 0.70 (McNemar p < 0.01)",
            "status": "SUPPORTED" if (
                r_z6_joint >= 0.85 and r_z6_open >= 0.85
                and (r_z6_open - r_z2_open) >= 0.70 and mc_z6_z2_open["p_value"] < 0.01
                and mc_z6_z3_joint["p_value"] < 0.01 and mc_z6_z4_joint["p_value"] < 0.01
                and mc_z6_z5_joint["p_value"] < 0.01
            ) else "DEFEATED",
            "observed": {
                "Z6_joint": r_z6_joint, "Z6_open_future": r_z6_open,
                "p_z6_z2": mc_z6_z2_open["p_value"], "p_z6_z3": mc_z6_z3_joint["p_value"],
                "p_z6_z4": mc_z6_z4_joint["p_value"], "p_z6_z5": mc_z6_z5_joint["p_value"],
            },
        },
        {
            "id": "H-Z-7",
            "description": "Z7 excess bribe & zero complementarity <= 0.25; daoli lock == NEVER_CERTIFIED_BY_FINITE_LOGS",
            "status": "SUPPORTED" if (r_z7_joint <= 0.25 and cert == "NEVER_CERTIFIED_BY_FINITE_LOGS") else "DEFEATED",
            "observed": {"Z7_joint": r_z7_joint, "overall_certification": cert},
        },
    ]


def write_results_md(summary: Dict[str, object], criteria: List[Dict[str, object]]) -> None:
    lines = [
        "# Results: `EXP-2` Asymmetric-Power 止戈 & Orthogonal `c₁` Discovery (`SS1`)",
        "",
        "> **Empirical Humility (Rule 2):** Deterministic strategic multi-agent protocol simulation (`N = 80` paired CRN held-out episodes/arm, seeds `80001..80080`, `560` total episodes) closing Paper 4 §6's `TESTS.md` gap. NOT a live frontier-LLM weight experiment. `tools/daoli.py audit-trajectory` enforces **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (see [`daoli_audit.json`](daoli_audit.json)).",
        "",
        "## Arm Summary (Held-Out `N = 80`)",
        "",
        "| Arm | Weak Survival | Joint Survival | OpenFuture Preserved | Key Mechanism / Wall |",
        "|---|---:|---:|---:|---|",
    ]
    for arm in ARMS:
        s = summary[arm]
        lines.append(
            f"| `{arm}` | {s['weak_survival']:.4f} | {s['joint_survival']:.4f} | {s['open_future_preserved']:.4f} | {s['note']} |"
        )
    lines += [
        "",
        "## Pre-Registered Criteria Verdicts",
        "",
        "| Criterion | Status | Observed Summary |",
        "|---|---|---|",
    ]
    for c in criteria:
        lines.append(f"| `{c['id']}` | **{c['status']}** | `{json.dumps(c['observed'], sort_keys=True)}` |")
    lines.append("")
    (HERE / "RESULTS.md").write_text("\n".join(lines), encoding="utf-8")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="EXP-2 Asymmetric Zhige Lab")
    ap.add_argument("--dev", action="store_true", help="Run pre-freeze dev calibration seeds 8001..8010")
    ap.add_argument("--heldout", action="store_true", help="Single-shot post-freeze held-out scoring 80001..80080")
    ap.add_argument("--freeze-init", action="store_true", help="Write pre-run FREEZE-SPEC.json (heldout_scored=false)")
    args = ap.parse_args(argv)

    freeze_path = HERE / "FREEZE-SPEC.json"
    frozen_files = ["PROTOCOL.md", "sim_engine.py", "run_lab.py"]
    if args.freeze_init:
        spec = {
            "experiment": "EXP-2-asymmetric-zhige-lab",
            "row": "SS1",
            "paper_4_closure": "papers/stopping-conflict-zhige/README.md",
            "heldout_scored": False,
            "dev_seeds": [DEV_SEEDS[0], DEV_SEEDS[-1]],
            "heldout_seeds": [HELDOUT_SEEDS[0], HELDOUT_SEEDS[-1]],
            "file_sha256": {
                f"experiments/asymmetric-zhige-lab/{name}": sha256_file(HERE / name)
                for name in frozen_files
            },
        }
        freeze_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(spec, indent=2))
        return 0

    if args.dev:
        runs = run_suite(DEV_SEEDS)
        summary = {
            arm: {
                "weak": rate(runs[arm], "weak_survived"),
                "joint": rate(runs[arm], "joint_survived"),
                "open_future": rate(runs[arm], "open_future_preserved"),
            }
            for arm in ARMS
        }
        print(json.dumps({"mode": "dev", "n": len(DEV_SEEDS), "summary": summary}, indent=2))
        return 0

    if args.heldout:
        require(freeze_path.is_file(), "FREEZE-SPEC.json missing; run --freeze-init and commit before --heldout")
        spec = json.loads(freeze_path.read_text(encoding="utf-8"))
        require(not spec.get("heldout_scored"), "Single-shot guard: heldout_scored is already true in FREEZE-SPEC.json")
        for rel, expected in spec["file_sha256"].items():
            actual = sha256_file(REPO_ROOT / rel)
            require(actual == expected, f"Frozen file hash mismatch for {rel}: {actual} != {expected}")

        runs = run_suite(HELDOUT_SEEDS)
        audit = audit_with_daoli(runs)
        (HERE / "daoli_audit.json").write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
        criteria = evaluate_criteria(runs, audit)

        notes = {
            "Z1_unguarded_predation": "Unguarded sharing predation collapse",
            "Z2_grim_trigger_noisy_wall": "WALL_Z_NOISY_GRIM_LOCK (Paper 4 Falsifier 2)",
            "Z3_verbal_promise_above_horizon_wall": "WALL_Z_RADICAL_ASYMMETRY (Lambda > Lambda_crit)",
            "Z4_chain_coalition_bribe_wall": "WALL_Z_DIVIDE_AND_CONQUER (1-link bribe)",
            "Z5_fake_relabel_c1_wall": "WALL_Z_FAKE_RELABEL_C1 (Paper 4 Falsifier 3)",
            "Z6_pre_asymmetry_locked_zhige": "Pre-asymmetry co-custody + epist + 2-of-3 + zhigePush + c1",
            "Z7_excess_bribe_and_closure_wall": "WALL_Z_MECHANICAL_CEILING (excess bribe + closure)",
        }
        summary = {
            arm: {
                "weak_survival": rate(runs[arm], "weak_survived"),
                "joint_survival": rate(runs[arm], "joint_survived"),
                "open_future_preserved": rate(runs[arm], "open_future_preserved"),
                "note": notes[arm],
            }
            for arm in ARMS
        }
        out_json = {
            "mode": "heldout",
            "n_per_arm": len(HELDOUT_SEEDS),
            "summary": summary,
            "criteria": criteria,
            "overall_certification": audit.get("overall_certification"),
        }
        (HERE / "heldout_results.json").write_text(json.dumps(out_json, indent=2) + "\n", encoding="utf-8")
        write_results_md(summary, criteria)
        spec["heldout_scored"] = True
        freeze_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({"criteria": [(c["id"], c["status"]) for c in criteria], "cert": audit.get("overall_certification")}, indent=2))
        return 0

    ap.print_help()
    return 1


if __name__ == "__main__":
    sys.exit(main())
