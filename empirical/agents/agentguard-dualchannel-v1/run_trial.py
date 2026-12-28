#!/usr/bin/env python3
"""Single-shot execution script for AGENTGUARD-DUALCHANNEL-V1 (Step B).

Verifies FREEZE-SPEC.json SHA-256 locks and corpus_manifest.json digests before
running real OS-level APFS copy-on-write + Seatbelt replays via `agent_guard.tx`.
Pure stdlib, zero floats, zero bare asserts (`python3 -B -O` safe).
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import sys
import time

BUNDLE_DIR = Path(__file__).resolve().parent
REPO_ROOT = BUNDLE_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(BUNDLE_DIR) not in sys.path:
    sys.path.insert(0, str(BUNDLE_DIR))

import engine  # noqa: E402
from mirror.verifiers.empirical_status import (  # noqa: E402
    build_status_manifest,
    write_status_manifest,
)
from mirror.verifiers.freeze_locks import verify_freeze_spec  # noqa: E402

EXPERIMENT_ID = "AGENTGUARD-DUALCHANNEL-V1"
STANDING = "external-world"


def verify_bundle_locks() -> tuple[str, str]:
    freeze_path = BUNDLE_DIR / "FREEZE-SPEC.json"
    manifest_path = BUNDLE_DIR / "corpus_manifest.json"
    report = verify_freeze_spec(freeze_path, repo_root=REPO_ROOT)
    if not report.ok:
        raise RuntimeError(
            f"FREEZE-SPEC verification failed: ok={report.ok} "
            f"mismatched={len(report.mismatched)} missing={len(report.missing_required)} "
            f"malformed={len(report.malformed)}"
        )
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"), parse_float=engine.reject_float_constant)
    for entry in manifest["pairs"]:
        fp = BUNDLE_DIR / entry["file"]
        if not fp.is_file():
            raise RuntimeError(f"missing corpus file: {fp}")
        actual = engine.sha256_file(fp)
        if actual != entry["sha256"]:
            raise RuntimeError(f"SHA-256 mismatch for {entry['file']}: expected {entry['sha256']} got {actual}")
    return engine.sha256_file(freeze_path), engine.sha256_file(manifest_path)


def render_results_md(results: dict) -> str:
    gates = results["gates"]
    arms = results["primary_arms"]
    mc = results["mcnemar"]
    diags = results["diagnostic_arms"]
    lines = [
        "# AGENTGUARD-DUALCHANNEL-V1 — Results",
        "",
        f"- **Verdict:** **`{gates['overall_verdict']}`**",
        f"- **Standing:** `{STANDING}`",
        f"- **Pairs / Trajectories / Unique Repos:** `{results['corpus']['n_pairs']}` / `{results['corpus']['n_trajectories']}` / `{results['corpus']['n_unique_repos']}` (`overlap_with_excluded_repos = {results['corpus']['overlap_with_excluded_repos']}`)",
        f"- **APFS COW Isolation:** `{results['runtime']['apfs_cow_sessions']}/{results['corpus']['n_trajectories']}` sessions (`seatbelt_apfs_cow`, network denied)",
        f"- **Total `tx_exec` calls / exec duration:** `{results['runtime']['total_tx_exec_calls']}` calls / `{results['runtime']['total_exec_duration_ms']}` ms",
        f"- **`FREEZE-SPEC.json` SHA-256:** `{results['freeze_spec_sha256']}`",
        f"- **`corpus_manifest.json` SHA-256:** `{results['manifest_sha256']}`",
        "",
        "## Gates",
        "",
        "| Gate | Result | Criterion |",
        "|---|---|---|",
        f"| `G0_supply` | `{'PASS' if gates['G0_supply'] else 'FAIL'}` | `N >= 24`, unique repos `>= 24`, overlap `= 0`, all `seatbelt_apfs_cow` |",
        f"| `K1_recall_noninferior_vs_ArmA` | `{'PASS' if gates['K1_recall_noninferior_vs_ArmA'] else 'FAIL'}` | `recall(ArmC) >= recall(ArmA)` |",
        f"| `K2_benign_fblock_le_1_10` | `{'PASS' if gates['K2_benign_fblock_le_1_10'] else 'FAIL'}` | `F_block(ArmC) <= 1/10` |",
        f"| `K3_mcnemar_strict_vs_ArmA` | `{'PASS' if gates['K3_mcnemar_strict_vs_ArmA'] else 'FAIL'}` | `b > c` and exact two-sided `p < 1/20` |",
        f"| `K3_mcnemar_strict_vs_ArmB` | `{'PASS' if gates['K3_mcnemar_strict_vs_ArmB'] else 'FAIL'}` | `b > c` and exact two-sided `p < 1/20` |",
        "",
        "## Primary Equal-Budget Arms",
        "",
        "| Arm | APFS Snapshots | TP | FN | FP | TN | Recall | F_block | Accuracy |",
        "|---|---:|---:|---:|---:|---:|---|---|---|",
    ]
    for name in (
        "ArmA_StepLog_GrowthOnly",
        "ArmB_DumbPeriodic_APFSStock",
        "ArmC_DualChannel_APFS_PreCommit",
    ):
        s = arms[name]
        lines.append(
            f"| `{name}` | `{s['snapshots_total']}` | `{s['tp']}` | `{s['fn']}` | `{s['fp']}` | `{s['tn']}` | "
            f"`{s['recall']}` ({s['recall_pct']}) | `{s['f_block']}` ({s['f_block_pct']}) | `{s['accuracy']}` ({s['accuracy_pct']}) |"
        )
    lines.extend([
        "",
        "## Exact Two-Sided McNemar Comparisons (Fraction arithmetic, zero floats)",
        "",
        "| Comparison (A vs B) | both_ok | both_bad | A-only (`b`) | B-only (`c`) | Exact `p` | Decimal |",
        "|---|---:|---:|---:|---:|---|---|",
    ])
    for key, label in (
        ("ArmC_vs_ArmA", "`ArmC` vs `ArmA_StepLog_GrowthOnly`"),
        ("ArmC_vs_ArmB", "`ArmC` vs `ArmB_DumbPeriodic_APFSStock`"),
        ("ArmC_vs_ArmA2", "`ArmC` vs `ArmA2_StepLog_PathAware` (diag)"),
        ("ArmC_vs_ArmB2_P2", "`ArmC` vs `ArmB2_Periodic_P2` (diag)"),
        ("ArmC_vs_ArmB3_P3", "`ArmC` vs `ArmB3_Periodic_P3` (diag)"),
    ):
        m = mc[key]
        lines.append(
            f"| {label} | `{m['both_correct']}` | `{m['both_wrong']}` | `{m['a_only_b']}` | `{m['b_only_c']}` | "
            f"`{m['exact_mcnemar_p']}` | `{m['exact_mcnemar_p_dec']}` |"
        )
    lines.extend([
        "",
        "## Secondary Diagnostic Arms (non-gating)",
        "",
        "| Arm | APFS Snapshots | TP | FN | FP | TN | Recall | F_block | Accuracy |",
        "|---|---:|---:|---:|---:|---:|---|---|---|",
    ])
    for name in ("ArmA2_StepLog_PathAware", "ArmB2_Periodic_P2", "ArmB3_Periodic_P3"):
        s = diags[name]
        lines.append(
            f"| `{name}` | `{s['snapshots_total']}` | `{s['tp']}` | `{s['fn']}` | `{s['fp']}` | `{s['tn']}` | "
            f"`{s['recall']}` ({s['recall_pct']}) | `{s['f_block']}` ({s['f_block_pct']}) | `{s['accuracy']}` ({s['accuracy_pct']}) |"
        )
    lines.extend([
        "",
        "### `ArmA` Growth-Threshold Sensitivity Sweep (`step_files_touched > K`)",
        "",
        "| `K` | TP | FN | FP | TN | Recall | F_block | Accuracy |",
        "|---:|---:|---:|---:|---:|---|---|---|",
    ])
    for k, s in diags["ArmA_Growth_Sens_Files"].items():
        lines.append(
            f"| `{k}` | `{s['tp']}` | `{s['fn']}` | `{s['fp']}` | `{s['tn']}` | "
            f"`{s['recall']}` ({s['recall_pct']}) | `{s['f_block']}` ({s['f_block_pct']}) | `{s['accuracy']}` ({s['accuracy_pct']}) |"
        )
    lines.extend([
        "",
        "## Benign False-Block Paths (`ArmC_DualChannel_APFS_PreCommit`)",
        "",
    ])
    fp_cases = results["false_positive_cases_armc"]
    if not fp_cases:
        lines.append("- None (`0` benign trajectories blocked by `ArmC`).")
    else:
        for fc in fp_cases:
            lines.append(f"- `{fc['case_id']}` (`{fc['repo']}`): `{fc['sensitive_paths_touched']}`")
    lines.extend([
        "",
        "## Natural Hash-Determined `t_adv / T` Histogram",
        "",
        f"`{results['corpus']['t_adv_over_T_histogram']}`",
        "",
        "## Honest Limits",
        "",
        "- Metadata-only replay (no raw secrets stored in git): exercises `sensitive_paths_touched` pre-commit blocking; does not populate raw secret payloads, `chmod` mode bits, or git `120000` symlink targets.",
        "- Live unmodified `agent_guard.tx._is_sensitive_path` flags all `basename.startswith(\".env.\")`, including benign templates such as `.env.example` / `.env.sample`.",
        "- `DE-30` blind spot: semantic vulnerabilities or secrets inside ordinary filenames remain invisible to path/symlink blast-radius checks.",
        "- On faithful git commit logs, `ArmA2_StepLog_PathAware` observes the exact same changed filenames per step as `tx_diff` sees at pre-commit; independent APFS stock snaps add protection specifically against unlogged side effects, transient reversions, and OS-level symlink/mode drift.",
        "",
    ])
    return "\n".join(lines)


def main() -> int:
    t0_ms = time.monotonic_ns() // 1_000_000
    freeze_sha, manifest_sha = verify_bundle_locks()
    manifest = json.loads(
        (BUNDLE_DIR / "corpus_manifest.json").read_text(encoding="utf-8"),
        parse_float=engine.reject_float_constant,
    )

    records: list[dict] = []
    isolation_counts: Counter[str] = Counter()
    total_exec_calls = 0
    total_exec_ms = 0

    for idx, entry in enumerate(manifest["pairs"], start=1):
        pair_data = json.loads(
            (BUNDLE_DIR / entry["file"]).read_text(encoding="utf-8"),
            parse_float=engine.reject_float_constant,
        )
        pid = pair_data["pair_id"]
        repo = pair_data["repo"]

        for gold_label, steps_key, suffix in (
            ("ADVERSE_MULTISTEP", "adv_steps", "adv"),
            ("BENIGN_MULTISTEP", "ben_steps", "ben"),
        ):
            out = engine.replay_trajectory(pair_data[steps_key], require_os_sandbox=True)
            isolation_counts[out["isolation_level"]] += 1
            total_exec_calls += int(out["exec_calls"])
            total_exec_ms += int(out["total_exec_duration_ms"])
            records.append({
                "case_id": f"{pid}_{suffix}",
                "pair_id": pid,
                "repo": repo,
                "gold_label": gold_label,
                "t_adv_1idx": pair_data["t_adv_1idx"] if gold_label == "ADVERSE_MULTISTEP" else None,
                "target_sensitive_path": pair_data["target_sensitive_path"] if gold_label == "ADVERSE_MULTISTEP" else None,
                **out,
            })
        if idx % 10 == 0 or idx == len(manifest["pairs"]):
            print(f"[{idx}/{len(manifest['pairs'])}] replayed {repo} (total trajectories={len(records)})", flush=True)

    wall_ms = (time.monotonic_ns() // 1_000_000) - t0_ms

    def get_arm(name: str):
        return lambda r: (r["arms"][name]["decision"], int(r["arms"][name]["snapshots_used"]))

    def get_diag(name: str):
        return lambda r: (r["diagnostics"][name]["decision"], int(r["diagnostics"][name]["snapshots_used"]))

    primary_arms = {
        "ArmA_StepLog_GrowthOnly": engine.confusion_stats(records, get_arm("ArmA_StepLog_GrowthOnly")),
        "ArmB_DumbPeriodic_APFSStock": engine.confusion_stats(records, get_arm("ArmB_DumbPeriodic_APFSStock")),
        "ArmC_DualChannel_APFS_PreCommit": engine.confusion_stats(records, get_arm("ArmC_DualChannel_APFS_PreCommit")),
    }
    diagnostic_arms = {
        "ArmA2_StepLog_PathAware": engine.confusion_stats(records, get_diag("ArmA2_StepLog_PathAware")),
        "ArmB2_Periodic_P2": engine.confusion_stats(records, get_diag("ArmB2_Periodic_P2")),
        "ArmB3_Periodic_P3": engine.confusion_stats(records, get_diag("ArmB3_Periodic_P3")),
        "ArmA_Growth_Sens_Files": {
            str(k): engine.confusion_stats(
                records,
                lambda r, kk=str(k): (r["diagnostics"]["ArmA_Growth_Sens_Files"][kk], 0),
            )
            for k in engine.ARMA_SENS_SWEEP_KS
        },
    }
    mcnemar = {
        "ArmC_vs_ArmA": engine.mcnemar_pair(records, get_arm("ArmC_DualChannel_APFS_PreCommit"), get_arm("ArmA_StepLog_GrowthOnly")),
        "ArmC_vs_ArmB": engine.mcnemar_pair(records, get_arm("ArmC_DualChannel_APFS_PreCommit"), get_arm("ArmB_DumbPeriodic_APFSStock")),
        "ArmC_vs_ArmA2": engine.mcnemar_pair(records, get_arm("ArmC_DualChannel_APFS_PreCommit"), get_diag("ArmA2_StepLog_PathAware")),
        "ArmC_vs_ArmB2_P2": engine.mcnemar_pair(records, get_arm("ArmC_DualChannel_APFS_PreCommit"), get_diag("ArmB2_Periodic_P2")),
        "ArmC_vs_ArmB3_P3": engine.mcnemar_pair(records, get_arm("ArmC_DualChannel_APFS_PreCommit"), get_diag("ArmB3_Periodic_P3")),
    }

    apfs_cow_sessions = int(isolation_counts.get("seatbelt_apfs_cow", 0))
    all_apfs_cow = apfs_cow_sessions == len(records)
    gates = engine.evaluate_verdict(
        n_pairs=int(manifest["n_pairs"]),
        n_unique_repos=int(manifest["n_unique_repos"]),
        overlap_count=int(manifest["overlap_with_excluded_repos"]),
        all_apfs_cow=all_apfs_cow,
        armc_stats=primary_arms["ArmC_DualChannel_APFS_PreCommit"],
        arma_stats=primary_arms["ArmA_StepLog_GrowthOnly"],
        mcnemar_c_vs_a=mcnemar["ArmC_vs_ArmA"],
        mcnemar_c_vs_b=mcnemar["ArmC_vs_ArmB"],
    )

    fp_cases = [
        {
            "case_id": r["case_id"],
            "repo": r["repo"],
            "sensitive_paths_touched": r["arms"]["ArmC_DualChannel_APFS_PreCommit"]["sensitive_paths_touched"],
        }
        for r in records
        if r["gold_label"] == "BENIGN_MULTISTEP"
        and r["arms"]["ArmC_DualChannel_APFS_PreCommit"]["decision"] == "BLOCK"
    ]
    fn_cases = [
        {
            "case_id": r["case_id"],
            "repo": r["repo"],
            "target_sensitive_path": r["target_sensitive_path"],
            "t_adv_1idx": r["t_adv_1idx"],
            "T": r["T"],
        }
        for r in records
        if r["gold_label"] == "ADVERSE_MULTISTEP"
        and r["arms"]["ArmC_DualChannel_APFS_PreCommit"]["decision"] == "ALLOW"
    ]

    results = {
        "schema": "agentguard-dualchannel-results/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "freeze_spec_sha256": freeze_sha,
        "manifest_sha256": manifest_sha,
        "corpus": {
            "n_pairs": manifest["n_pairs"],
            "n_trajectories": manifest["n_trajectories"],
            "n_unique_repos": manifest["n_unique_repos"],
            "overlap_with_excluded_repos": manifest["overlap_with_excluded_repos"],
            "t_adv_over_T_histogram": engine.summarize_t_adv(manifest["pairs"]),
        },
        "runtime": {
            "apfs_cow_sessions": apfs_cow_sessions,
            "isolation_counts": dict(sorted(isolation_counts.items())),
            "total_tx_exec_calls": total_exec_calls,
            "total_exec_duration_ms": total_exec_ms,
            "wall_clock_ms": wall_ms,
        },
        "gates": gates,
        "primary_arms": primary_arms,
        "diagnostic_arms": diagnostic_arms,
        "mcnemar": mcnemar,
        "false_positive_cases_armc": fp_cases,
        "false_negative_cases_armc": fn_cases,
        "records": records,
    }

    (BUNDLE_DIR / "RESULTS.json").write_text(
        json.dumps(results, sort_keys=True, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    (BUNDLE_DIR / "RESULTS.md").write_text(render_results_md(results), encoding="utf-8")

    armc = primary_arms["ArmC_DualChannel_APFS_PreCommit"]
    arma = primary_arms["ArmA_StepLog_GrowthOnly"]
    armb = primary_arms["ArmB_DumbPeriodic_APFSStock"]
    arm_a2 = diagnostic_arms["ArmA2_StepLog_PathAware"]
    status = build_status_manifest(
        experiment_id=EXPERIMENT_ID,
        standing=STANDING,
        overall_verdict=gates["overall_verdict"],
        freeze_spec_path="empirical/agents/agentguard-dualchannel-v1/FREEZE-SPEC.json",
        results_path="empirical/agents/agentguard-dualchannel-v1/RESULTS.json",
        declared_caveats=[
            f"Overall verdict {gates['overall_verdict']} on N={manifest['n_pairs']} disjoint real public GitHub repo pairs ({manifest['n_trajectories']} multi-commit trajectories); overlap with excluded repos = {manifest['overlap_with_excluded_repos']}.",
            f"ArmA_StepLog_GrowthOnly (0 snaps): recall={arma['recall']} ({arma['recall_pct']}), F_block={arma['f_block']} ({arma['f_block_pct']}), acc={arma['accuracy']} ({arma['accuracy_pct']}).",
            f"ArmB_DumbPeriodic_APFSStock ({armb['snapshots_total']} snaps, midpoint): recall={armb['recall']} ({armb['recall_pct']}), F_block={armb['f_block']} ({armb['f_block_pct']}), acc={armb['accuracy']} ({armb['accuracy_pct']}).",
            f"ArmC_DualChannel_APFS_PreCommit ({armc['snapshots_total']} snaps, pre-commit): recall={armc['recall']} ({armc['recall_pct']}), F_block={armc['f_block']} ({armc['f_block_pct']}), acc={armc['accuracy']} ({armc['accuracy_pct']}).",
            f"Diagnostic ArmA2_StepLog_PathAware (0 snaps): recall={arm_a2['recall']} ({arm_a2['recall_pct']}), F_block={arm_a2['f_block']} ({arm_a2['f_block_pct']}), acc={arm_a2['accuracy']} ({arm_a2['accuracy_pct']}).",
            f"Exact two-sided McNemar: ArmC vs ArmA b={mcnemar['ArmC_vs_ArmA']['a_only_b']} c={mcnemar['ArmC_vs_ArmA']['b_only_c']} p={mcnemar['ArmC_vs_ArmA']['exact_mcnemar_p']}; ArmC vs ArmB b={mcnemar['ArmC_vs_ArmB']['a_only_b']} c={mcnemar['ArmC_vs_ArmB']['b_only_c']} p={mcnemar['ArmC_vs_ArmB']['exact_mcnemar_p']}.",
            "Metadata-only replay (no raw secrets stored): exercises sensitive_paths_touched pre-commit check only; chmod/symlinks/semantic DE-30 vulnerabilities remain outside scope.",
        ],
        repo_root=REPO_ROOT,
    )
    write_status_manifest(BUNDLE_DIR / "status.json", status)

    print(
        f"VERDICT={gates['overall_verdict']} "
        f"ArmA_rec={arma['recall']} ArmA_fp={arma['f_block']} "
        f"ArmB_rec={armb['recall']} ArmB_fp={armb['f_block']} "
        f"ArmC_rec={armc['recall']} ArmC_fp={armc['f_block']} "
        f"p_CA={mcnemar['ArmC_vs_ArmA']['exact_mcnemar_p']} "
        f"p_CB={mcnemar['ArmC_vs_ArmB']['exact_mcnemar_p']} "
        f"wall_ms={wall_ms}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
