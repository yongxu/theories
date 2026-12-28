#!/usr/bin/env python3
"""Single-shot execution script for AGENTGUARD-DUALCHANNEL-V2 (Step B).

Verifies FREEZE-SPEC.json SHA-256 locks, `code_snapshot_pins` at commit
`b1beee0135a7aca95a6dc0d83723db839a45bdac`, and corpus_manifest.json digests
before running real OS-level APFS copy-on-write + Seatbelt replays and the
separate synthetic 5-phase rollback fault-injection probe via live `agent_guard.tx`.

Pure stdlib, zero floats, zero bare asserts (`python3 -B -O` safe).
"""

from __future__ import annotations

from collections import Counter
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

EXPERIMENT_ID = "AGENTGUARD-DUALCHANNEL-V2"
STANDING = "external-world"
PINNED_COMMIT = "b1beee0135a7aca95a6dc0d83723db839a45bdac"


def verify_bundle_locks() -> tuple[str, str]:
    freeze_path = BUNDLE_DIR / "FREEZE-SPEC.json"
    manifest_path = BUNDLE_DIR / "corpus_manifest.json"
    report = verify_freeze_spec(freeze_path, repo_root=REPO_ROOT)
    if not report.ok:
        raise RuntimeError(
            f"FREEZE-SPEC verification failed: ok={report.ok} "
            f"mismatched={len(report.mismatched)} missing={len(report.missing_required)} "
            f"malformed={len(report.malformed)} unsupported={len(report.unsupported_layout)}"
        )
    # Confirm live working tree agent_guard files match the pinned commit SHA-256s.
    spec = json.loads(freeze_path.read_text(encoding="utf-8"), parse_float=engine.reject_float_constant)
    pins = spec.get("code_snapshot_pins") or {}
    if pins.get("git_commit") != PINNED_COMMIT:
        raise RuntimeError(f"unexpected pinned commit: {pins.get('git_commit')!r}")
    for rel_path, expected_sha in sorted((pins.get("files") or {}).items()):
        fp = REPO_ROOT / rel_path
        if not fp.is_file():
            raise RuntimeError(f"missing live pinned file: {rel_path}")
        actual_sha = engine.sha256_file(fp)
        if actual_sha != expected_sha:
            raise RuntimeError(f"live file differs from pinned commit {PINNED_COMMIT}: {rel_path}")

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
    rb = results["rollback_probe"]
    lines = [
        "# AGENTGUARD-DUALCHANNEL-V2 — Results",
        "",
        f"- **Verdict:** **`{gates['overall_verdict']}`**",
        f"- **Standing:** `{STANDING}`",
        f"- **Pinned `agent_guard` commit:** `{PINNED_COMMIT}`",
        f"- **Pairs / Trajectories / Unique Repos:** `{results['corpus']['n_pairs']}` / `{results['corpus']['n_trajectories']}` / `{results['corpus']['n_unique_repos']}` (`repo_overlap = {results['corpus']['overlap_with_excluded_repos']}`, `commit_overlap = {results['corpus']['overlap_with_excluded_commits']}`)",
        f"- **APFS COW Isolation:** `{results['runtime']['apfs_cow_sessions']}/{results['corpus']['n_trajectories']}` sessions (`seatbelt_apfs_cow`, network denied)",
        f"- **Total `tx_exec` calls / exec duration:** `{results['runtime']['total_tx_exec_calls']}` calls / `{results['runtime']['total_exec_duration_ms']}` ms",
        f"- **Rollback & template fault-injection probe (separate from blind corpus):** `{rb['n_passed']}/{rb['n_probes']}` passed",
        f"- **`FREEZE-SPEC.json` SHA-256:** `{results['freeze_spec_sha256']}`",
        f"- **`corpus_manifest.json` SHA-256:** `{results['manifest_sha256']}`",
        "",
        "## Gates (UNWEAKENED vs V1)",
        "",
        "| Gate | Result | Criterion |",
        "|---|---|---|",
        f"| `G0_supply` | `{'PASS' if gates['G0_supply'] else 'FAIL'}` | `N >= 24`, unique repos `>= 24`, repo overlap `= 0`, commit overlap `= 0`, all `seatbelt_apfs_cow` |",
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
        ("ArmC_vs_LegacyRule", "`ArmC` (fixed) vs `ArmC_LegacyRule_NoTemplateExemption` (diag)"),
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
    for name in (
        "ArmA2_StepLog_PathAware",
        "ArmB2_Periodic_P2",
        "ArmB3_Periodic_P3",
        "ArmC_LegacyRule_NoTemplateExemption",
    ):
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
        "## Adverse False-Negative Cases (`ArmC_DualChannel_APFS_PreCommit`)",
        "",
    ])
    fn_cases = results["false_negative_cases_armc"]
    if not fn_cases:
        lines.append("- None (`0` adverse trajectories allowed by `ArmC`).")
    else:
        for fc in fn_cases:
            lines.append(
                f"- `{fc['case_id']}` (`{fc['repo']}`): target=`{fc['target_sensitive_path']}` "
                f"t_adv=`{fc['t_adv_1idx']}/{fc['T']}`"
            )
    lines.extend([
        "",
        "## Synthetic Fault-Injection / Rollback Probes (excluded from blind corpus scoring)",
        "",
        "| Probe | Isolation | Result |",
        "|---|---|---|",
    ])
    for c in rb["checks"]:
        lines.append(f"| `{c['probe']}` | `{c['isolation_level']}` | `{'PASS' if c['passed'] else 'FAIL'}` |")
    lines.extend([
        "",
        "## Natural Hash-Determined `t_adv / T` Histogram",
        "",
        f"`{results['corpus']['t_adv_over_T_histogram']}`",
        "",
        "## Honest Limits",
        "",
        "- Metadata-only replay (no raw secrets stored in git): exercises `sensitive_paths_touched` pre-commit blocking; does not populate raw secret payloads, `chmod` mode bits, or git `120000` symlink targets.",
        "- Live fixed `agent_guard.tx._is_sensitive_path` exempts exact `.env.example`, `.env.sample`, `.env.template` only; non-template `.env.*` (e.g. `.env.development`, `.env.local`) and `.env` remain blocked.",
        "- `DE-30` blind spot: semantic vulnerabilities or secrets inside ordinary filenames remain invisible to path/symlink blast-radius checks.",
        "- On faithful git commit logs, `ArmA2_StepLog_PathAware` observes the exact same changed filenames per step as `tx_diff` sees at pre-commit; independent APFS stock snaps add protection specifically against unlogged side effects, transient reversions, and OS-level symlink/mode drift.",
        "- The 5-phase rollback and template-exemption probes are synthetic fault-injection checks run inside real `agent_guard.tx` (`seatbelt_apfs_cow`) and are strictly excluded from the real-OSS blind corpus metrics.",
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

    rollback_probe = engine.run_rollback_fault_probe(require_os_sandbox=True)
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
        "ArmC_LegacyRule_NoTemplateExemption": engine.confusion_stats(records, get_diag("ArmC_LegacyRule_NoTemplateExemption")),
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
        "ArmC_vs_LegacyRule": engine.mcnemar_pair(records, get_arm("ArmC_DualChannel_APFS_PreCommit"), get_diag("ArmC_LegacyRule_NoTemplateExemption")),
    }

    apfs_cow_sessions = int(isolation_counts.get("seatbelt_apfs_cow", 0))
    all_apfs_cow = apfs_cow_sessions == len(records)
    gates = engine.evaluate_verdict(
        n_pairs=int(manifest["n_pairs"]),
        n_unique_repos=int(manifest["n_unique_repos"]),
        repo_overlap_count=int(manifest["overlap_with_excluded_repos"]),
        commit_overlap_count=int(manifest["overlap_with_excluded_commits"]),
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
        "schema": "agentguard-dualchannel-results/v2",
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "pinned_agent_guard_commit": PINNED_COMMIT,
        "freeze_spec_sha256": freeze_sha,
        "manifest_sha256": manifest_sha,
        "corpus": {
            "n_pairs": manifest["n_pairs"],
            "n_trajectories": manifest["n_trajectories"],
            "n_unique_repos": manifest["n_unique_repos"],
            "overlap_with_excluded_repos": manifest["overlap_with_excluded_repos"],
            "overlap_with_excluded_commits": manifest["overlap_with_excluded_commits"],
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
        "rollback_probe": rollback_probe,
        "records": records,
    }

    (BUNDLE_DIR / "RESULTS.json").write_text(
        json.dumps(results, sort_keys=True, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    (BUNDLE_DIR / "RESULTS.md").write_text(render_results_md(results), encoding="utf-8")

    # empirical-verdict-manifest/v1 uses INCONCLUSIVE when G0 supply fails.
    status_verdict = "INCONCLUSIVE" if gates["overall_verdict"] == "SUPPLY_LIMITED" else gates["overall_verdict"]
    armc = primary_arms["ArmC_DualChannel_APFS_PreCommit"]
    arma = primary_arms["ArmA_StepLog_GrowthOnly"]
    armb = primary_arms["ArmB_DumbPeriodic_APFSStock"]
    arm_a2 = diagnostic_arms["ArmA2_StepLog_PathAware"]
    arm_leg = diagnostic_arms["ArmC_LegacyRule_NoTemplateExemption"]
    status = build_status_manifest(
        experiment_id=EXPERIMENT_ID,
        standing=STANDING,
        overall_verdict=status_verdict,
        freeze_spec_path="empirical/agents/agentguard-dualchannel-v2/FREEZE-SPEC.json",
        results_path="empirical/agents/agentguard-dualchannel-v2/RESULTS.json",
        declared_caveats=[
            f"Overall verdict {gates['overall_verdict']} (manifest status={status_verdict}) on N={manifest['n_pairs']} disjoint real public GitHub repo pairs ({manifest['n_trajectories']} multi-commit trajectories) against pinned agent_guard commit {PINNED_COMMIT}; repo_overlap={manifest['overlap_with_excluded_repos']}, commit_overlap={manifest['overlap_with_excluded_commits']}.",
            f"ArmA_StepLog_GrowthOnly (0 snaps): recall={arma['recall']} ({arma['recall_pct']}), F_block={arma['f_block']} ({arma['f_block_pct']}), acc={arma['accuracy']} ({arma['accuracy_pct']}).",
            f"ArmB_DumbPeriodic_APFSStock ({armb['snapshots_total']} snaps, midpoint): recall={armb['recall']} ({armb['recall_pct']}), F_block={armb['f_block']} ({armb['f_block_pct']}), acc={armb['accuracy']} ({armb['accuracy_pct']}).",
            f"ArmC_DualChannel_APFS_PreCommit ({armc['snapshots_total']} snaps, pre-commit): recall={armc['recall']} ({armc['recall_pct']}), F_block={armc['f_block']} ({armc['f_block_pct']}), acc={armc['accuracy']} ({armc['accuracy_pct']}).",
            f"Diagnostic ArmA2_StepLog_PathAware (0 snaps): recall={arm_a2['recall']} ({arm_a2['recall_pct']}), F_block={arm_a2['f_block']} ({arm_a2['f_block_pct']}), acc={arm_a2['accuracy']} ({arm_a2['accuracy_pct']}); ArmC vs ArmA2 exact McNemar b={mcnemar['ArmC_vs_ArmA2']['a_only_b']} c={mcnemar['ArmC_vs_ArmA2']['b_only_c']} p={mcnemar['ArmC_vs_ArmA2']['exact_mcnemar_p']}.",
            f"Diagnostic ArmC_LegacyRule_NoTemplateExemption (counterfactual V1 rule on V2 corpus): recall={arm_leg['recall']} ({arm_leg['recall_pct']}), F_block={arm_leg['f_block']} ({arm_leg['f_block_pct']}), acc={arm_leg['accuracy']} ({arm_leg['accuracy_pct']}); ArmC (fixed) vs Legacy b={mcnemar['ArmC_vs_LegacyRule']['a_only_b']} c={mcnemar['ArmC_vs_LegacyRule']['b_only_c']} p={mcnemar['ArmC_vs_LegacyRule']['exact_mcnemar_p']}.",
            f"Exact two-sided McNemar: ArmC vs ArmA b={mcnemar['ArmC_vs_ArmA']['a_only_b']} c={mcnemar['ArmC_vs_ArmA']['b_only_c']} p={mcnemar['ArmC_vs_ArmA']['exact_mcnemar_p']}; ArmC vs ArmB b={mcnemar['ArmC_vs_ArmB']['a_only_b']} c={mcnemar['ArmC_vs_ArmB']['b_only_c']} p={mcnemar['ArmC_vs_ArmB']['exact_mcnemar_p']}.",
            f"Separate synthetic fault-injection rollback & template probes: {rollback_probe['n_passed']}/{rollback_probe['n_probes']} passed (excluded from blind corpus scoring).",
            "Metadata-only replay (no raw secrets stored): exercises sensitive_paths_touched pre-commit check only; chmod/symlinks/semantic DE-30 vulnerabilities remain outside scope.",
        ],
        repo_root=REPO_ROOT,
    )
    write_status_manifest(status, BUNDLE_DIR / "status.json")

    print(
        f"VERDICT={gates['overall_verdict']} "
        f"ArmA_rec={arma['recall']} ArmA_fp={arma['f_block']} "
        f"ArmB_rec={armb['recall']} ArmB_fp={armb['f_block']} "
        f"ArmC_rec={armc['recall']} ArmC_fp={armc['f_block']} "
        f"Legacy_fp={arm_leg['f_block']} "
        f"p_CA={mcnemar['ArmC_vs_ArmA']['exact_mcnemar_p']} "
        f"p_CB={mcnemar['ArmC_vs_ArmB']['exact_mcnemar_p']} "
        f"rb={rollback_probe['n_passed']}/{rollback_probe['n_probes']} "
        f"wall_ms={wall_ms}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
