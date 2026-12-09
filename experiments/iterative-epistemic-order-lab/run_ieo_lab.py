#!/usr/bin/env python3
"""Pre-registered runner and gate evaluator for Iterative Epistemic Order Lab (IEO1).

Reads all seeds, hyperparameters, and falsification gates from `FREEZE-SPEC.json`.
Pure Python 3 stdlib, `-B -O -W error` safe, zero bare asserts.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import statistics
import sys
import time
from typing import Dict, List

HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim_ieo_loop as sim  # noqa: E402

SPEC_PATH: Path = HERE / "FREEZE-SPEC.json"
RESULTS_DIR: Path = HERE / "results"
REPORT_PATH: Path = RESULTS_DIR / "report.json"
RESULTS_MD_PATH: Path = HERE / "RESULTS.md"
FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "sim_ieo_loop.py",
    "run_ieo_lab.py",
    "test_ieo_lab.py",
)


def sha256_file(path: Path) -> str:
    """Return hex SHA-256 digest of a file."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_spec(verify_hashes: bool = True) -> dict:
    """Load `FREEZE-SPEC.json` and optionally verify locked SHA-256 digests."""
    spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
    if verify_hashes and spec.get("frozen_file_sha256"):
        for rel, expected in spec["frozen_file_sha256"].items():
            actual = sha256_file(HERE / rel)
            if actual != expected:
                raise ValueError(f"Freeze hash mismatch for {rel}: expected {expected}, got {actual}")
    return spec


def freeze_hashes() -> dict:
    """Lock SHA-256 digests of protocol, simulator, runner, and tests into `FREEZE-SPEC.json`."""
    spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
    spec["frozen_file_sha256"] = {name: sha256_file(HERE / name) for name in FROZEN_FILES}
    SPEC_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def _mean(rows: List[dict], key: str) -> float:
    return statistics.fmean(float(r[key]) for r in rows)


def _eval_h1(spec: dict) -> dict:
    seeds = spec["seeds"]["ieo_h1"]
    cfg = spec["hyperparams"]["ieo_h1"]
    g = spec["gates"]
    arms = (
        "ieo_fast_bootstrap",
        "static_myopic_baseline",
        "blind_random_baseline",
        "ieo_slow_extinction",
    )
    by_arm: Dict[str, List[dict]] = {a: [sim.run_h1_trial(s, a, cfg) for s in seeds] for a in arms}
    summary = {
        a: {
            "survival_rate": _mean(rows, "survived"),
            "mean_final_reserve": _mean(rows, "final_reserve"),
            "mean_order_accuracy": _mean(rows, "order_accuracy"),
        }
        for a, rows in by_arm.items()
    }
    fast = summary["ieo_fast_bootstrap"]
    myopic = summary["static_myopic_baseline"]
    rand = summary["blind_random_baseline"]
    slow = summary["ieo_slow_extinction"]

    passed = (
        fast["survival_rate"] >= g["H1_fast_surv_min"]
        and fast["mean_final_reserve"] >= g["H1_fast_reserve_min"]
        and fast["mean_order_accuracy"] >= g["H1_fast_order_acc_min"]
        and (fast["survival_rate"] - myopic["survival_rate"]) >= g["H1_vs_myopic_gap_min"]
        and (fast["survival_rate"] - rand["survival_rate"]) >= g["H1_vs_random_gap_min"]
        and (fast["survival_rate"] - slow["survival_rate"]) >= g["H1_vs_slow_gap_min"]
    )
    return {
        "hypothesis_id": "IEO_H1",
        "verdict": "PASS" if passed else "DEFEATED",
        "summary": summary,
        "measured": (
            f"fast_surv={fast['survival_rate']:.3f}, fast_res={fast['mean_final_reserve']:.2f}, "
            f"fast_order_acc={fast['mean_order_accuracy']:.3f}, myopic_surv={myopic['survival_rate']:.3f}, "
            f"random_surv={rand['survival_rate']:.3f}, slow_surv={slow['survival_rate']:.3f}"
        ),
    }


def _eval_h2(spec: dict) -> dict:
    seeds = spec["seeds"]["ieo_h2"]
    cfg = spec["hyperparams"]["ieo_h2"]
    g = spec["gates"]
    arms = ("single_coord_probe_only", "pair_residual_guided_ieo")
    by_arm = {a: [sim.run_h2_trial(s, a, cfg) for s in seeds] for a in arms}
    summary = {
        a: {
            "recovery_rate": _mean(rows, "recovered"),
            "viability": _mean(rows, "viability"),
            "mse_after_1coord": _mean(rows, "mse_after_1coord"),
        }
        for a, rows in by_arm.items()
    }
    single = summary["single_coord_probe_only"]
    pair = summary["pair_residual_guided_ieo"]
    passed = (
        pair["recovery_rate"] >= g["H2_pair_recovery_min"]
        and pair["viability"] >= g["H2_pair_viability_min"]
        and single["recovery_rate"] <= g["H2_single_recovery_max"]
        and (pair["recovery_rate"] - single["recovery_rate"]) >= g["H2_recovery_gap_min"]
    )
    return {
        "hypothesis_id": "IEO_H2",
        "verdict": "PASS" if passed else "DEFEATED",
        "summary": summary,
        "measured": (
            f"pair_rec={pair['recovery_rate']:.3f}, pair_viab={pair['viability']:.3f}, "
            f"single_rec={single['recovery_rate']:.3f}, single_viab={single['viability']:.3f}"
        ),
    }


def _eval_h3(spec: dict) -> dict:
    seeds = spec["seeds"]["ieo_h3"]
    cfg = spec["hyperparams"]["ieo_h3"]
    g = spec["gates"]
    arms = ("open_locus_revising", "dogma_sealed_locked")
    by_arm = {a: [sim.run_h3_trial(s, a, cfg) for s in seeds] for a in arms}
    summary = {
        a: {
            "phase1_survival": _mean(rows, "phase1_survived"),
            "post_shift_survival": _mean(rows, "post_shift_survived"),
            "mean_final_reserve": _mean(rows, "final_reserve"),
        }
        for a, rows in by_arm.items()
    }
    op = summary["open_locus_revising"]
    dg = summary["dogma_sealed_locked"]
    passed = (
        op["phase1_survival"] >= g["H3_phase1_surv_min"]
        and dg["phase1_survival"] >= g["H3_phase1_surv_min"]
        and op["post_shift_survival"] >= g["H3_open_post_surv_min"]
        and dg["post_shift_survival"] <= g["H3_dogma_post_surv_max"]
        and (op["post_shift_survival"] - dg["post_shift_survival"]) >= g["H3_post_surv_gap_min"]
    )
    return {
        "hypothesis_id": "IEO_H3",
        "verdict": "PASS" if passed else "DEFEATED",
        "summary": summary,
        "measured": (
            f"open_p1={op['phase1_survival']:.3f}, open_p2={op['post_shift_survival']:.3f}, "
            f"dogma_p1={dg['phase1_survival']:.3f}, dogma_p2={dg['post_shift_survival']:.3f}"
        ),
    }


def _eval_h4(spec: dict) -> dict:
    seeds = spec["seeds"]["ieo_h4"]
    cfg = spec["hyperparams"]["ieo_h4"]
    g = spec["gates"]
    arms = ("solo_unilateral", "verifiable_residual_pair", "unverified_free_rider_pair")
    by_arm = {a: [sim.run_h4_trial(s, a, cfg) for s in seeds] for a in arms}
    summary = {
        a: {
            "survival_rate": _mean(rows, "survived"),
            "mean_final_reserve": _mean(rows, "final_reserve"),
            "mean_sustainers_found": _mean(rows, "n_sustainers_found"),
            "mean_predators_blocked": _mean(rows, "n_predators_blocked"),
        }
        for a, rows in by_arm.items()
    }
    solo = summary["solo_unilateral"]
    pair = summary["verifiable_residual_pair"]
    unver = summary["unverified_free_rider_pair"]
    passed = (
        pair["survival_rate"] >= g["H4_pair_surv_min"]
        and solo["survival_rate"] <= g["H4_solo_surv_max"]
        and (pair["survival_rate"] - solo["survival_rate"]) >= g["H4_vs_solo_gap_min"]
        and (pair["survival_rate"] - unver["survival_rate"]) >= g["H4_vs_unverified_gap_min"]
    )
    return {
        "hypothesis_id": "IEO_H4",
        "verdict": "PASS" if passed else "DEFEATED",
        "summary": summary,
        "measured": (
            f"pair_surv={pair['survival_rate']:.3f}, solo_surv={solo['survival_rate']:.3f}, "
            f"unverified_surv={unver['survival_rate']:.3f}"
        ),
    }


def _eval_h5(spec: dict) -> dict:
    seeds = spec["seeds"]["ieo_h5"]
    cfg = spec["hyperparams"]["ieo_h5"]
    g = spec["gates"]
    arms = (
        "clean_open_locus",
        "low_corrupt_premature",
        "high_corrupt_premature_wall",
        "high_corrupt_open_locus",
    )
    by_arm = {a: [sim.run_h5_trial(s, a, cfg) for s in seeds] for a in arms}
    summary = {
        a: {
            "survival_rate": _mean(rows, "survived"),
            "false_belief_lockin_rate": _mean(rows, "false_belief_lockin"),
            "mean_final_reserve": _mean(rows, "final_reserve"),
        }
        for a, rows in by_arm.items()
    }
    clean = summary["clean_open_locus"]
    wall = summary["high_corrupt_premature_wall"]
    passed = (
        wall["false_belief_lockin_rate"] >= g["H5_corrupt_lockin_min"]
        and wall["survival_rate"] <= g["H5_corrupt_surv_max"]
        and clean["survival_rate"] >= g["H5_clean_surv_min"]
        and clean["false_belief_lockin_rate"] <= g["H5_clean_lockin_max"]
        and (clean["survival_rate"] - wall["survival_rate"]) >= g["H5_surv_gap_min"]
    )
    return {
        "hypothesis_id": "IEO_H5",
        "verdict": "PASS" if passed else "DEFEATED",
        "summary": summary,
        "measured": (
            f"wall_lockin={wall['false_belief_lockin_rate']:.3f}, wall_surv={wall['survival_rate']:.3f}, "
            f"clean_lockin={clean['false_belief_lockin_rate']:.3f}, clean_surv={clean['survival_rate']:.3f}"
        ),
    }


def _eval_h6(spec: dict) -> dict:
    seeds = spec["seeds"]["ieo_h6"]
    cfg = spec["hyperparams"]["ieo_h6"]
    g = spec["gates"]
    arms = ("pair_probe_only_max2", "three_way_probe_ieo")
    by_arm = {a: [sim.run_h6_trial(s, a, cfg) for s in seeds] for a in arms}
    summary = {
        a: {
            "recovery_rate": _mean(rows, "recovered"),
            "viability": _mean(rows, "viability"),
            "min_mse_after_2coord": _mean(rows, "min_mse_after_2coord"),
        }
        for a, rows in by_arm.items()
    }
    pair_only = summary["pair_probe_only_max2"]
    tri = summary["three_way_probe_ieo"]
    passed = (
        tri["recovery_rate"] >= g["H6_triple_recovery_min"]
        and tri["viability"] >= g["H6_triple_viability_min"]
        and pair_only["recovery_rate"] <= g["H6_pair_only_recovery_max"]
        and (tri["recovery_rate"] - pair_only["recovery_rate"]) >= g["H6_recovery_gap_min"]
    )
    return {
        "hypothesis_id": "IEO_H6",
        "verdict": "PASS" if passed else "DEFEATED",
        "summary": summary,
        "measured": (
            f"triple_rec={tri['recovery_rate']:.3f}, triple_viab={tri['viability']:.3f}, "
            f"pair_only_rec={pair_only['recovery_rate']:.3f}, pair_only_viab={pair_only['viability']:.3f}"
        ),
    }


def render_results_md(report: dict) -> str:
    """Render deterministic markdown summary preserving PASS and DEFEATED verbatim."""
    hypotheses = report["hypotheses"]
    n_pass = sum(1 for h in hypotheses if h["verdict"] == "PASS")
    n_defeated = len(hypotheses) - n_pass
    lines = [
        "# Iterative Epistemic Order Lab (`IEO1`) — Verbatim Held-Out Results",
        "",
        f"> **Status:** `COMPLETED_HELD_OUT_RUN` (`{n_pass} / {len(hypotheses)} PASS`, `{n_defeated} / {len(hypotheses)} DEFEATED` — verbatim per Rule 2)",
        f"> **Study ID:** `{report['study_id']}` · **Wall Time:** `{report['wall_seconds']:.3f}s` · **Cost:** `$0.00` (pure Python stdlib)",
        f"> **Freeze Spec:** [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · **Protocol:** [`PROTOCOL.md`](PROTOCOL.md)",
        "> **Machine Output:** [`results/report.json`](results/report.json)",
        f"> **Firewall 1 (`验 ⊭`):** `{report['overall_certification']}`",
        f"> **Firewall 2 (`独 ⊭`):** `{report['qualia_claim']}`",
        "",
        "## 1. Scoreboard",
        "",
        "| Hypothesis | Measured Held-Out Outcome | Pre-Registered Verdict |",
        "| :--- | :--- | :---: |",
    ]
    for h in hypotheses:
        lines.append(f"| **`{h['hypothesis_id']}`** | {h['measured']} | **`{h['verdict']}`** |")

    lines.extend(["", "## 2. Per-Experiment Arm Summaries", ""])
    for h in hypotheses:
        lines.append(f"### `{h['hypothesis_id']}` (`{h['verdict']}`)")
        summary = h["summary"]
        cols = list(next(iter(summary.values())).keys())
        lines.append("| Arm | " + " | ".join(cols) + " |")
        lines.append("| :--- | " + " | ".join([":---:" for _ in cols]) + " |")
        for arm, metrics in summary.items():
            vals = " | ".join(f"{metrics[c]:.4f}" for c in cols)
            lines.append(f"| `{arm}` | {vals} |")
        lines.append("")

    lines.extend([
        "## 3. Reproduction",
        "",
        "```bash",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/iterative-epistemic-order-lab/run_ieo_lab.py",
        "PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/iterative-epistemic-order-lab -p \"test_*.py\" -v",
        "```",
        "",
    ])
    return "\n".join(lines)


def run_all(verify_hashes: bool = True) -> dict:
    """Execute all 6 pre-registered experiments and persist report + RESULTS.md."""
    t0 = time.monotonic()
    spec = load_spec(verify_hashes=verify_hashes)
    hypotheses = [
        _eval_h1(spec),
        _eval_h2(spec),
        _eval_h3(spec),
        _eval_h4(spec),
        _eval_h5(spec),
        _eval_h6(spec),
    ]
    wall = time.monotonic() - t0
    report = {
        "schema_version": spec["schema_version"],
        "study_id": spec["study_id"],
        "overall_certification": spec["overall_certification"],
        "qualia_claim": spec["qualia_claim"],
        "wall_seconds": round(wall, 4),
        "frozen_file_sha256": spec.get("frozen_file_sha256", {}),
        "hypotheses": hypotheses,
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(render_results_md(report), encoding="utf-8")
    return report


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Iterative Epistemic Order Lab runner")
    parser.add_argument("--freeze", action="store_true", help="Lock file SHA-256 digests in FREEZE-SPEC.json")
    parser.add_argument("--no-verify", action="store_true", help="Skip freeze SHA-256 verification")
    args = parser.parse_args(argv)
    if args.freeze:
        spec = freeze_hashes()
        print(json.dumps({"frozen_file_sha256": spec["frozen_file_sha256"]}, indent=2))
        return 0
    report = run_all(verify_hashes=not args.no_verify)
    verdicts = {h["hypothesis_id"]: h["verdict"] for h in report["hypotheses"]}
    print(json.dumps({"study_id": report["study_id"], "verdicts": verdicts, "wall_seconds": report["wall_seconds"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
