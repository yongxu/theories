#!/usr/bin/env python3
"""Pre-registered PyTorch CPU runner for TC1 Stage 1 Grokking x Orthogonal Shift lab."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Sequence

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import models_and_env as me  # noqa: E402
import score_and_audit as sa  # noqa: E402

DEV_SEEDS: List[int] = [101, 102, 103]
HELDOUT_SEEDS: List[int] = list(range(30001, 30011))

FREEZE_FILE = HERE / "FREEZE-SPEC.json"
RESULTS_DIR = HERE / "results"
RESULTS_JSON = RESULTS_DIR / "heldout_results.json"
TRACE_AUDIT_JSON = RESULTS_DIR / "trace_ville_audit.json"
RESULTS_MD = HERE / "RESULTS.md"

LOCKED_FILES: Tuple[str, ...] = (
    "PROTOCOL.md",
    "models_and_env.py",
    "run_grokking_lab.py",
    "score_and_audit.py",
)
PROTOCOL_VERSION = "TC1-STAGE1-GROK-PT-v1"


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_seed_suite(seeds: Sequence[int], regimes: Sequence[str] | None = None) -> List[Dict[str, Any]]:
    regs = regimes or me.REGIMES
    rows: List[Dict[str, Any]] = []
    for seed in seeds:
        for reg in regs:
            for arm in me.ARMS:
                row = me.run_single_episode(seed, reg, arm, record_trace=False)
                rows.append(row)
    return rows


def build_trace_audit(seed: int) -> Dict[str, Any]:
    tr_grok = me.run_single_episode(seed, "R_GROK_SHIFT", "Arm3_SplitResidual_GatedRecruit", record_trace=True)
    tr_sub = me.run_single_episode(seed, "W_SUBCADENCE_SHIFT", "Arm0_PlainMLP_HighWD", record_trace=True)
    div = 1.0 + me.VILLE_LAMBDA * me.VILLE_ETA_DEF
    mu0_def = round(me.VILLE_MU0 + me.VILLE_ETA_DEF, 8)
    bf_def = round(me.VILLE_LAMBDA / div, 8)

    def _entry(pid: str, stmt: str, tr: Dict[str, Any], notes: str) -> Dict[str, Any]:
        return {
            "premise_id": pid,
            "statement": stmt,
            "lean_ref": "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            "method": "bounded_mean_bet",
            "mu0": str(mu0_def),
            "lower": "0",
            "upper": "1",
            "bet_fraction": str(bf_def),
            "observations": [str(s["u_val"]) for s in tr["trace_steps"]],
            "headrooms": [str(s["headroom"]) for s in tr["trace_steps"]],
            "collapsed_flags": [bool(s["collapsed"]) for s in tr["trace_steps"]],
            "falsification_condition": "Phase-2 Head-2 cross-entropy surprise triggers Ville gate before collapse",
            "notes": notes,
        }

    return {
        "dataset": f"tc1_stage1_grokking_passthrough_seed_{seed}",
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "include_steps": False,
        "streams": [
            _entry(
                "TC1_S1_GROK_SHIFT_RECRUIT",
                "Ville surprise monitor detects Phase-2 orthogonal shift and recruits dormant branch",
                tr_grok,
                "Phase-1 stays near null (0.50); Phase-2 shift triggers dormant branch recruitment.",
            ),
            _entry(
                "TC1_S1_SUBCADENCE_WALL",
                "Sub-cadence Phase-2 budget prevents grokking across all arms",
                tr_sub,
                "Honest PacedStock neural cadence wall: 120 steps is insufficient for modular grokking.",
            ),
        ],
        "verify_exact_ville": {
            "p0": "1/20",
            "horizon": 6,
            "alpha": "1/20",
            "method": "dyadic",
            "n_components": 8,
        },
    }


def render_results_md(payload: Dict[str, Any]) -> str:
    summary = payload["heldout_summary"]
    verdicts = summary["verdicts"]
    per_reg = summary["per_regime"]
    hashes = payload["freeze_spec"]["code_sha256"]
    lines: List[str] = [
        "# Held-Out Results: Stage 1 Grokking × Orthogonal Rule Shift × Residual Pass-Through (`TC1`)",
        "",
        f"Executed on unseen held-out seeds `{HELDOUT_SEEDS[0]}..{HELDOUT_SEEDS[-1]}` (`N = {summary['n_seeds']}` seeds × `{len(me.REGIMES)}` regimes × `{len(me.ARMS)}` arms, `{payload['elapsed_seconds']:.2f}s` CPU, `torch.set_num_threads(2)`; strictly disjoint from Dev `101..103`) against `FREEZE-SPEC.json` (`protocol_version = {PROTOCOL_VERSION}`).",
        "",
        "## 1. Pre-Registered Verdicts (`N = 10` Held-Out)",
        "",
        "| Hypothesis / Wall | Held-Out Result | Verdict |",
        "| --- | --- | --- |",
    ]
    h1 = verdicts["H1_phase1_grokking_and_passthrough_severing"]
    lines.append(
        f"| `H1_phase1_grokking_and_passthrough_severing` | "
        f"`Arm0 T1={h1['Arm0_T1_grok_val_acc']:.4f}`, `Arm3 T1={h1['Arm3_T1_grok_val_acc']:.4f}` vs `Arm1 T1={h1['Arm1_T1_grok_val_acc']:.4f}` "
        f"(`p_01={h1['Arm0_gt_Arm1']['one_sided_sign_p']:.2e}`, `p_31={h1['Arm3_gt_Arm1']['one_sided_sign_p']:.2e}`); "
        f"`Arm0 w_c_rel_pre={h1['Arm0_w_c_rel_norm_pre_shift']:.4f}` | **`{h1['verdict']}`** |"
    )
    h2 = verdicts["H2_post_shift_retention_and_emergence"]
    lines.append(
        f"| `H2_post_shift_retention_and_emergence` | "
        f"Joint val: `Arm3={h2['Arm3_mean_joint_val_acc']:.4f}`, `Arm2={h2['Arm2_mean_joint_val_acc']:.4f}`, "
        f"`Arm0={h2['Arm0_mean_joint_val_acc']:.4f}`, `Arm1={h2['Arm1_mean_joint_val_acc']:.4f}` "
        f"(`p_30={h2['Arm3_gt_Arm0']['one_sided_sign_p']:.2e}`, `p_31={h2['Arm3_gt_Arm1']['one_sided_sign_p']:.2e}`, "
        f"`Arm3 vs Arm2 W/L/T={h2['Arm3_vs_Arm2']['wins']}/{h2['Arm3_vs_Arm2']['losses']}/{h2['Arm3_vs_Arm2']['ties']}`) | **`{h2['verdict']}`** |"
    )
    ws = verdicts["W_SUBCADENCE_SHIFT"]
    lines.append(
        f"| `W_SUBCADENCE_SHIFT` | "
        f"`T2_val`: `Arm0={ws['per_arm_T2_val_acc']['Arm0_PlainMLP_HighWD']:.4f}`, "
        f"`Arm1={ws['per_arm_T2_val_acc']['Arm1_PlainMLP_LowWD']:.4f}`, "
        f"`Arm2={ws['per_arm_T2_val_acc']['Arm2_ResNet_Standard']:.4f}`, "
        f"`Arm3={ws['per_arm_T2_val_acc']['Arm3_SplitResidual_GatedRecruit']:.4f}` | **`{ws['verdict']}`** |"
    )

    lines.extend(["", "## 2. Full Per-Regime Held-Out Table", ""])
    for reg in me.REGIMES:
        lines.append(f"### `{reg}`")
        lines.append("| Arm | T1 Val | w_c Rel Pre | Eff Rank Pre | T1 Ret | T1 Min Ret | T2 Val | Joint Val | Joint Pass | T1 Step | T2 Step |")
        lines.append("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
        for arm in me.ARMS:
            st = per_reg[reg][arm]
            lines.append(
                f"| `{arm}` | `{st['mean_T1_grok_val_acc']:.4f}` | `{st['mean_w_c_rel_norm_pre_shift']:.4f}` | "
                f"`{st['mean_hidden_eff_rank_pre_shift']:.2f}` | `{st['mean_T1_retention_val_acc']:.4f}` | "
                f"`{st['mean_T1_min_retention_during_p2']:.4f}` | "
                f"`{st['mean_T2_post_shift_val_acc']:.4f}` | `{st['mean_joint_val_acc']:.4f}` | "
                f"`{st['joint_pass_rate']:.4f}` | `{st['mean_T1_grok_step']:.1f}` | `{st['mean_T2_grok_step']:.1f}` |"
            )
        lines.append("")

    lines.extend([
        "## 3. Verification & Freeze Integrity",
        "",
        "- Frozen SHA-256 digests (`FREEZE-SPEC.json`):",
        *[f"  - `{k}`: `{v}`" for k, v in hashes.items()],
        "- Overall certification: `NEVER_CERTIFIED_BY_FINITE_LOGS`",
    ])
    return "\n".join(lines) + "\n"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="TC1 Stage 1 Grokking x Pass-Through lab runner.")
    parser.add_argument("mode", choices=("calibrate", "freeze", "heldout"))
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args(argv)

    if args.mode == "calibrate":
        t0 = time.monotonic()
        rows = run_seed_suite(DEV_SEEDS)
        summary = sa.summarize_results(rows, DEV_SEEDS)
        print(json.dumps({
            "mode": "calibrate",
            "elapsed_seconds": round(time.monotonic() - t0, 3),
            "dev_seeds": DEV_SEEDS,
            "summary": summary,
        }, indent=2))
        return 0

    if args.mode == "freeze":
        if FREEZE_FILE.is_file() and not args.force:
            raise RuntimeError(f"Refusing to overwrite {FREEZE_FILE} without --force")
        spec = {
            "protocol_version": PROTOCOL_VERSION,
            "dev_seeds": DEV_SEEDS,
            "heldout_seeds": HELDOUT_SEEDS,
            "model_constants": {
                "PRIME_P": me.PRIME_P,
                "HIDDEN_TOTAL": me.HIDDEN_TOTAL,
                "H_CONCEPT": me.H_CONCEPT,
                "H_DORMANT": me.H_DORMANT,
                "LR": me.LR,
                "WD_HIGH": me.WD_HIGH,
                "WD_LOW": me.WD_LOW,
                "T_PHASE1": me.T_PHASE1,
                "T_PHASE2_FULL": me.T_PHASE2_FULL,
                "T_PHASE2_SHORT": me.T_PHASE2_SHORT,
            },
            "code_sha256": {name: sha256_file(HERE / name) for name in LOCKED_FILES},
        }
        FREEZE_FILE.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Wrote {FREEZE_FILE}")
        return 0

    me.require(FREEZE_FILE.is_file(), f"Missing {FREEZE_FILE}; run freeze first")
    if RESULTS_JSON.is_file() and not args.force:
        raise RuntimeError(f"Refusing to overwrite {RESULTS_JSON} without --force")
    spec = json.loads(FREEZE_FILE.read_text(encoding="utf-8"))
    for name, expected_sha in spec["code_sha256"].items():
        actual_sha = sha256_file(HERE / name)
        me.require(actual_sha == expected_sha, f"Freeze SHA mismatch for {name}: {actual_sha} != {expected_sha}")

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    rows = run_seed_suite(HELDOUT_SEEDS)
    elapsed = round(time.monotonic() - t0, 3)
    summary = sa.summarize_results(rows, HELDOUT_SEEDS)
    payload = {
        "protocol_version": PROTOCOL_VERSION,
        "elapsed_seconds": elapsed,
        "freeze_spec": spec,
        "heldout_summary": summary,
        "episodes": rows,
    }
    RESULTS_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    TRACE_AUDIT_JSON.write_text(json.dumps(build_trace_audit(HELDOUT_SEEDS[0]), indent=2) + "\n", encoding="utf-8")
    RESULTS_MD.write_text(render_results_md(payload), encoding="utf-8")
    print(json.dumps({"mode": "heldout", "elapsed_seconds": elapsed, "verdicts": summary["verdicts"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
