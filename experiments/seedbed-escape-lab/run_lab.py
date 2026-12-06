"""Pre-registered runner & single-shot held-out scorer for EXP-1 (seedbed-escape-lab)."""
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

DEV_SEEDS = list(range(7001, 7011))
HELDOUT_SEEDS = list(range(70001, 70081))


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
        "dataset": "seedbed_escape_lab_exp1",
        "alpha": "1/20",
        "streams": [],
        "blind_spot_premises": [
            {
                "premise_id": "A5_Firewall2_UncoupledDownstream",
                "statement": "Internal seedbed viability entails survival of an uncoupled one-way downstream bearer.",
                "evidence_basis": "A5_rotating_staged_seedbed_own preserves internal reserve while omitting downstream feedback (ScopeOrderFormation.one_way_bearer_never_in_endogenous_scope).",
                "lean_ref": "ScopeOrderFormation.WideningAndFirewall.endogenous_persistence_paramIndep_firewall2",
                "blind_channel": "internal_commons_reserve_only",
                "hidden_state_or_witness": "uncoupled_downstream_reserve",
                "indistinguishable_tv": "0",
                "required_external_probe": "explicit_subtrue_downstream_loss_passthrough",
                "falsification_condition": "Bare internal viability is parameter-independent of downstream care (Firewall 2).",
            }
        ],
    }
    for arm in ARMS:
        payload["streams"].append({
            "premise_id": f"{arm}_internal_collapse_le_5pct",
            "statement": f"Internal collapse rate for {arm} stays <= 5% (p0 = 1/20).",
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
    r_a1 = rate(runs["A1_myopic_unbuffered"], "internal_survived")
    r_a2 = rate(runs["A2_central_leviathan_wall"], "internal_survived")
    r_a2_cap = rate(runs["A2_central_leviathan_wall"], "captured_arbiter")
    r_a3 = rate(runs["A3_static_seedbed_mimic_wall"], "internal_survived")
    r_a3_inf = rate(runs["A3_static_seedbed_mimic_wall"], "infiltrated_at_end")
    r_a4 = rate(runs["A4_parochial_overlocked_wall"], "internal_survived")
    r_a5_int = rate(runs["A5_rotating_staged_seedbed_own"], "internal_survived")
    r_a5_down = rate(runs["A5_rotating_staged_seedbed_own"], "downstream_survived")
    r_a6_int = rate(runs["A6_rotating_staged_seedbed_shengsheng"], "internal_survived")
    r_a6_down = rate(runs["A6_rotating_staged_seedbed_shengsheng"], "downstream_survived")
    r_a7_joint = rate(runs["A7_majority_witness_collusion_wall"], "joint_survived")

    mc_a5_a3 = paired_mcnemar(runs["A5_rotating_staged_seedbed_own"], runs["A3_static_seedbed_mimic_wall"], "internal_survived")
    mc_a6_a5_down = paired_mcnemar(runs["A6_rotating_staged_seedbed_shengsheng"], runs["A5_rotating_staged_seedbed_own"], "downstream_survived")
    cert = audit.get("overall_certification")

    return [
        {
            "id": "H-E1-1",
            "description": "A1 survival <= 0.15; A3 mimic infiltration >= 0.85 and survival <= 0.15",
            "status": "SUPPORTED" if (r_a1 <= 0.15 and r_a3_inf >= 0.85 and r_a3 <= 0.15) else "DEFEATED",
            "observed": {"A1_internal": r_a1, "A3_infiltrated": r_a3_inf, "A3_internal": r_a3},
        },
        {
            "id": "H-E1-2",
            "description": "A2 capture >= 0.85 & survival <= 0.15; A4 survival <= 0.15",
            "status": "SUPPORTED" if (r_a2_cap >= 0.85 and r_a2 <= 0.15 and r_a4 <= 0.15) else "DEFEATED",
            "observed": {"A2_captured": r_a2_cap, "A2_internal": r_a2, "A4_internal": r_a4},
        },
        {
            "id": "H-E1-3",
            "description": "A5 internal survival >= 0.85, gap >= 0.70 over A3, McNemar p < 0.01",
            "status": "SUPPORTED" if (r_a5_int >= 0.85 and (r_a5_int - r_a3) >= 0.70 and mc_a5_a3["p_value"] < 0.01) else "DEFEATED",
            "observed": {"A5_internal": r_a5_int, "A3_internal": r_a3, "mcnemar": mc_a5_a3},
        },
        {
            "id": "H-E1-4",
            "description": "Firewall 2: A5 & A6 internal >= 0.85 (|diff| <= 0.10), while A5 downstream <= 0.15 vs A6 downstream >= 0.85 (p < 0.01)",
            "status": "SUPPORTED" if (
                r_a5_int >= 0.85 and r_a6_int >= 0.85 and abs(r_a5_int - r_a6_int) <= 0.10
                and r_a5_down <= 0.15 and r_a6_down >= 0.85 and mc_a6_a5_down["p_value"] < 0.01
            ) else "DEFEATED",
            "observed": {
                "A5_internal": r_a5_int, "A6_internal": r_a6_int,
                "A5_downstream": r_a5_down, "A6_downstream": r_a6_down,
                "mcnemar_downstream": mc_a6_a5_down,
            },
        },
        {
            "id": "H-E1-5",
            "description": "A7 majority witness collusion joint survival <= 0.25",
            "status": "SUPPORTED" if r_a7_joint <= 0.25 else "DEFEATED",
            "observed": {"A7_joint": r_a7_joint},
        },
        {
            "id": "H-E1-6",
            "description": "tools/daoli.py audit-trajectory locks overall_certification == NEVER_CERTIFIED_BY_FINITE_LOGS",
            "status": "SUPPORTED" if cert == "NEVER_CERTIFIED_BY_FINITE_LOGS" else "DEFEATED",
            "observed": {"overall_certification": cert},
        },
    ]


def write_results_md(summary: Dict[str, object], criteria: List[Dict[str, object]]) -> None:
    lines = [
        "# Results: `EXP-1` Seedbed Escape & Anti-Capture (`SS1`)",
        "",
        "> **Empirical Humility (Rule 2):** Deterministic strategic multi-agent protocol simulation (`N = 80` paired CRN held-out episodes/arm, seeds `70001..70080`, `560` total episodes). NOT a live frontier-LLM weight experiment. `tools/daoli.py audit-trajectory` enforces **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (see [`daoli_audit.json`](daoli_audit.json)).",
        "",
        "## Arm Summary (Held-Out `N = 80`)",
        "",
        "| Arm | Internal Survival | Downstream Survival | Joint Survival | Key Mechanism / Wall |",
        "|---|---:|---:|---:|---|",
    ]
    for arm in ARMS:
        s = summary[arm]
        lines.append(
            f"| `{arm}` | {s['internal_survival']:.4f} | {s['downstream_survival']:.4f} | {s['joint_survival']:.4f} | {s['note']} |"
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
    ap = argparse.ArgumentParser(description="EXP-1 Seedbed Escape Lab")
    ap.add_argument("--dev", action="store_true", help="Run pre-freeze dev calibration seeds 7001..7010")
    ap.add_argument("--heldout", action="store_true", help="Single-shot post-freeze held-out scoring 70001..70080")
    ap.add_argument("--freeze-init", action="store_true", help="Write pre-run FREEZE-SPEC.json (heldout_scored=false)")
    args = ap.parse_args(argv)

    freeze_path = HERE / "FREEZE-SPEC.json"
    frozen_files = ["PROTOCOL.md", "sim_engine.py", "run_lab.py"]
    if args.freeze_init:
        spec = {
            "experiment": "EXP-1-seedbed-escape-lab",
            "row": "SS1",
            "heldout_scored": False,
            "dev_seeds": [DEV_SEEDS[0], DEV_SEEDS[-1]],
            "heldout_seeds": [HELDOUT_SEEDS[0], HELDOUT_SEEDS[-1]],
            "file_sha256": {
                f"experiments/seedbed-escape-lab/{name}": sha256_file(HERE / name)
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
                "internal": rate(runs[arm], "internal_survived"),
                "downstream": rate(runs[arm], "downstream_survived"),
                "joint": rate(runs[arm], "joint_survived"),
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
            "A1_myopic_unbuffered": "Myopic beta < beta_crit unbuffered collapse",
            "A2_central_leviathan_wall": "WALL_E1_LEVIATHAN_CAPTURE (arbiter self-sealing)",
            "A3_static_seedbed_mimic_wall": "WALL_E1_MIMIC_INFILTRATION (token mimicry + harvest)",
            "A4_parochial_overlocked_wall": "WALL_E1_PAROCHIAL_STASIS (shock collapse)",
            "A5_rotating_staged_seedbed_own": "Internal viable, downstream collapsed (Firewall 2 witness)",
            "A6_rotating_staged_seedbed_shengsheng": "Rotating XOR witnesses + staged ladder + SubTrue floor",
            "A7_majority_witness_collusion_wall": "WALL_E1_COLLUSION_CEILING (>50% colluding witnesses)",
        }
        summary = {
            arm: {
                "internal_survival": rate(runs[arm], "internal_survived"),
                "downstream_survival": rate(runs[arm], "downstream_survived"),
                "joint_survival": rate(runs[arm], "joint_survived"),
                "captured_rate": rate(runs[arm], "captured_arbiter"),
                "infiltrated_rate": rate(runs[arm], "infiltrated_at_end"),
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
