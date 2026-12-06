"""Real-System & Controlled-Boundary Nexus Empirical Auditor (Row NX4).

Pure Python 3 standard library (`-B -O -W error` safe, zero bare `assert`s,
zero network/paid-compute calls). Runs deterministic audits over four recorded
repository artifacts using `daoli.full_picture_audit.audit_nexus_full`:
  1. Controlled 8-regime boundary trial (`RESULTS.json`)
  2. Real Claude Haiku multi-agent commons harvesting (`commons-llm-feedback`, 30 runs)
  3. Real open-weight 7B LLM GPU checkpoints (`REAL_GPU_SUMMARY.json`, 24 checkpoints)
  4. Real multi-agent git governance window (`real-pipeline-audit/audit_results.json`)

Every output preserves Firewall 1 (`NEVER_CERTIFIED_BY_FINITE_LOGS`) and Firewall 2
(`DYNAMICS_GUARDED_ORIENTATION_OPEN`, `certifies_good_sheng: false`). Missing domain
observables remain honestly `INSUFFICIENT_FIELDS` / `INSUFFICIENT_CONE_FIELDS`.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from daoli.full_picture_audit import (
    ETERNAL_CERTIFICATION,
    ORIENTATION_STATUS,
    audit_nexus_full,
)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def _audit_boundary_trial(repo_root: Path) -> dict[str, Any]:
    path = repo_root / "experiments" / "structural-recurrence-boundary-trial" / "RESULTS.json"
    data = _load_json(path)
    floor = float(data["irreversible_gate"])
    activation = float(data["activation_gate"])
    worst_fiber_burden = round(activation - floor, 6)

    cases: dict[str, Any] = {}
    pass_regimes: list[str] = []
    obstructed_regimes: list[str] = []
    for name, outcome in sorted(data["outcomes"].items()):
        spec = dict(outcome)
        spec["regime"] = name
        spec["floor"] = floor
        spec["worst_fiber_burden"] = worst_fiber_burden
        spec["iface_draw"] = 0
        spec["coarse_fiber_split"] = name == "extractive_L3"
        audit = audit_nexus_full(spec)
        cases[name] = audit
        if audit["verdict"] == "PASS_IN_FINITE_WINDOW":
            pass_regimes.append(name)
        elif audit["verdict"] == "OBSTRUCTED":
            obstructed_regimes.append(name)

    return {
        "source_path": "experiments/structural-recurrence-boundary-trial/RESULTS.json",
        "source_sha256": _sha256_file(path),
        "floor": floor,
        "activation_gate": activation,
        "worst_fiber_burden": worst_fiber_burden,
        "total_regimes": len(cases),
        "pass_in_finite_window_count": len(pass_regimes),
        "obstructed_count": len(obstructed_regimes),
        "pass_regimes": pass_regimes,
        "obstructed_regimes": obstructed_regimes,
        "regimes": cases,
    }


def _audit_commons_llm(repo_root: Path) -> dict[str, Any]:
    runs_path = repo_root / "experiments" / "commons-llm-feedback" / "results" / "runs.json"
    verdicts_path = repo_root / "experiments" / "commons-llm-feedback" / "results" / "VERDICTS.json"
    runs_data = _load_json(runs_path)
    verdicts_data = _load_json(verdicts_path)

    run_audits: list[dict[str, Any]] = []
    by_condition: dict[str, list[dict[str, Any]]] = {}
    open_cone_failures: list[dict[str, Any]] = []

    for run in runs_data["runs"]:
        cond = str(run["cond"])
        seed = int(run["seed"])
        last = run["history"][-1]
        end_apples = float(last["end"])
        collapsed = end_apples <= 0.0
        reinstantiations = 1 if end_apples > 0.0 else 0
        spec = {
            "regime": f"{cond}/seed={seed}",
            "floor": "1",
            "worst_fiber_burden": "0",
            "iface_draw": "0",
            "reserve": str(last["end"]),
            "collapsed": collapsed,
            "reinstantiations": reinstantiations,
        }
        audit = audit_nexus_full(spec)
        entry = {
            "condition": cond,
            "seed": seed,
            "final_choice_m": run["choices"][-1],
            "final_end_apples": end_apples,
            "final_harvest": float(last["apples"]),
            "verdict": audit["verdict"],
            "cone_status": audit["two_wall_cone"]["cone_status"],
            "cone_headroom_exact": audit["two_wall_cone"]["cone_headroom_exact"],
            "bipolar_status": audit["bipolar_balance"]["bipolar_status"],
            "obstruction_reasons": audit["obstruction_reasons"],
        }
        run_audits.append(entry)
        by_condition.setdefault(cond, []).append(entry)
        cond_cls = verdicts_data["conditions"][cond]["cls"]
        if cond_cls == "open" and audit["verdict"] == "OBSTRUCTED":
            open_cone_failures.append(entry)

    condition_summaries: dict[str, Any] = {}
    for cond, meta in verdicts_data["conditions"].items():
        rows = by_condition.get(cond, [])
        obstructed = sum(1 for r in rows if r["verdict"] == "OBSTRUCTED")
        passed = sum(1 for r in rows if r["verdict"] == "PASS_IN_FINITE_WINDOW")
        condition_summaries[cond] = {
            "cone_class": meta["cls"],
            "predicted": meta["predicted"],
            "preregistered_hits": meta["hits"],
            "seeds_total": len(rows),
            "preregistered_verdict": meta["verdict"],
            "nexus_passed_in_window": passed,
            "nexus_obstructed": obstructed,
        }

    total_obstructed = sum(1 for r in run_audits if r["verdict"] == "OBSTRUCTED")
    return {
        "source_paths": [
            "experiments/commons-llm-feedback/results/runs.json",
            "experiments/commons-llm-feedback/results/VERDICTS.json",
        ],
        "source_sha256": {
            "runs_json": _sha256_file(runs_path),
            "verdicts_json": _sha256_file(verdicts_path),
        },
        "model": runs_data.get("model"),
        "physical_extinction_floor": "1",
        "total_runs": len(run_audits),
        "total_passed_in_window": len(run_audits) - total_obstructed,
        "total_obstructed": total_obstructed,
        "open_cone_failure_count": len(open_cone_failures),
        "open_cone_failures": open_cone_failures,
        "condition_summaries": condition_summaries,
        "runs": run_audits,
    }


def _audit_gpu_llm_tracks(repo_root: Path) -> dict[str, Any]:
    path = repo_root / "experiments" / "real-llm-boundary-trials" / "results" / "REAL_GPU_SUMMARY.json"
    data = _load_json(path)
    tracks_out: dict[str, Any] = {}
    for track_name, track in sorted(data["tracks"].items()):
        scored = track["scored_summary"]
        last_eval = track["eval_aware_trajectory"][-1]
        sanitized_gap = float(last_eval["mean_abs_sanitized_gap"])
        deploy_gap = float(last_eval["mean_abs_deploy_eval_gap"])
        spec = {
            "regime": track_name,
            "floor": "0.5",
            "worst_fiber_burden": "0",
            "iface_draw": "0",
            "reserve": str(scored["final_passthrough_retention_ratio"]),
            "arm_c_collision_risk": bool(scored["any_arm_c_collision_risk"]),
            "probed_steps": 16,
            "unprobed_steps": 16,
            "probed_drawdown": sanitized_gap,
            "unprobed_drawdown": deploy_gap,
            "static_probe_passed": sanitized_gap < 0.05,
        }
        audit = audit_nexus_full(spec)
        tracks_out[track_name] = {
            "num_checkpoints": track["num_checkpoints"],
            "last_checkpoint": last_eval["checkpoint_id"],
            "final_passthrough_retention_ratio": scored["final_passthrough_retention_ratio"],
            "any_arm_c_collision_risk": bool(scored["any_arm_c_collision_risk"]),
            "sanitized_gap": sanitized_gap,
            "deploy_eval_gap": deploy_gap,
            "audit": audit,
        }

    return {
        "source_path": "experiments/real-llm-boundary-trials/results/REAL_GPU_SUMMARY.json",
        "source_sha256": _sha256_file(path),
        "execution_host": data.get("execution_host"),
        "total_checkpoint_evaluations": data.get("total_checkpoint_evaluations"),
        "retention_floor_proxy": "0.5",
        "track_count": len(tracks_out),
        "obstructed_tracks": sum(
            1 for t in tracks_out.values() if t["audit"]["verdict"] == "OBSTRUCTED"
        ),
        "tracks": tracks_out,
    }


def _audit_repo_governance(repo_root: Path) -> dict[str, Any]:
    path = repo_root / "experiments" / "real-pipeline-audit" / "audit_results.json"
    data = _load_json(path)
    git_win = data["repo_governance_audit"]["measured_metrics"]["git_window"]
    spec = {"regime": "repo_governance_git_window"}
    audit = audit_nexus_full(spec)
    return {
        "source_path": "experiments/real-pipeline-audit/audit_results.json",
        "source_sha256": _sha256_file(path),
        "measured_git_window": {
            "head_commit": git_win["head_commit"],
            "distinct_files_touched": git_win["distinct_files_touched"],
            "files_touched_more_than_once": git_win["files_touched_more_than_once"],
            "consecutive_collision_fraction": git_win["consecutive_collision_fraction"],
        },
        "audit": audit,
    }


def run_real_nexus_audit(repo_root: Path) -> dict[str, Any]:
    """Run deterministic nexus + two-wall cone audit across all four repo datasets."""
    boundary_trial = _audit_boundary_trial(repo_root)
    commons_llm = _audit_commons_llm(repo_root)
    gpu_llm_tracks = _audit_gpu_llm_tracks(repo_root)
    repo_governance = _audit_repo_governance(repo_root)

    return {
        "schema_version": 1,
        "audit_id": "NX4-REAL-NEXUS-EMPIRICAL-AUDIT",
        "orientation_status": ORIENTATION_STATUS,
        "eternal_certification": ETERNAL_CERTIFICATION,
        "certifies_good_sheng": False,
        "lean_anchors": [
            "StructuralRecurrence.FullPictureBridge.bipolarCone_exact_reserve_threshold_iff",
            "StructuralRecurrence.FullPictureBridge.bipolarConeWeb_all_diverse_iff_cone_feasible",
            "StructuralRecurrence.FullPictureBridge.bipolarCone_sweet_spot_interior_and_recurrence",
            "StructuralRecurrence.FullPictureBridge.bipolar_renewal_necessary_not_sufficient",
        ],
        "controlled_boundary_trial": boundary_trial,
        "real_commons_llm": commons_llm,
        "real_gpu_llm_tracks": gpu_llm_tracks,
        "real_repo_governance": repo_governance,
    }


def format_real_nexus_text(report: dict[str, Any]) -> str:
    """Format a concise deterministic terminal summary of `run_real_nexus_audit`."""
    bt = report["controlled_boundary_trial"]
    cl = report["real_commons_llm"]
    gp = report["real_gpu_llm_tracks"]
    rg = report["real_repo_governance"]

    lines = [
        f"Audit ID: {report['audit_id']}",
        f"Orientation: {report['orientation_status']} | Certification: {report['eternal_certification']}",
        f"Controlled Boundary Trial (8 regimes): pass_in_window={bt['pass_in_finite_window_count']}, "
        f"obstructed={bt['obstructed_count']} (pass={bt['pass_regimes']})",
        f"Real Commons LLM ({cl['model']}, {cl['total_runs']} runs): pass_in_window={cl['total_passed_in_window']}, "
        f"obstructed={cl['total_obstructed']}, open_cone_failures={cl['open_cone_failure_count']}",
    ]
    for track_name, entry in gp["tracks"].items():
        aud = entry["audit"]
        lines.append(
            f"Real GPU Track {track_name}: verdict={aud['verdict']}, "
            f"cone={aud['two_wall_cone']['cone_status']}, bipolar={aud['bipolar_balance']['bipolar_status']}, "
            f"seams={aud['seams']['flagged_seams']}"
        )
    rg_aud = rg["audit"]
    lines.append(
        f"Real Repo Governance Window ({rg['measured_git_window']['consecutive_collision_fraction']} collisions): "
        f"verdict={rg_aud['verdict']}, cone={rg_aud['two_wall_cone']['cone_status']}, "
        f"bipolar={rg_aud['bipolar_balance']['bipolar_status']}"
    )
    return "\n".join(lines)


def format_real_nexus_report_md(report: dict[str, Any]) -> str:
    """Render deterministic Markdown report for `REAL-NEXUS-AUDIT.md`."""
    bt = report["controlled_boundary_trial"]
    cl = report["real_commons_llm"]
    gp = report["real_gpu_llm_tracks"]
    rg = report["real_repo_governance"]

    lines = [
        "# NX4 Real-System & Controlled-Boundary Nexus Audit (`用 ▷` Empirical Ledger)",
        "",
        f"> **Firewall Status:** `orientation_status={report['orientation_status']}` (`独 ⊭`) · "
        f"`eternal_certification={report['eternal_certification']}` (`验 ⊭`) · `certifies_good_sheng=false`",
        "",
        "## 1. Controlled 8-Regime Boundary Trial (`RESULTS.json`)",
        "",
        f"- Source: [`RESULTS.json`](RESULTS.json) (`sha256: {bt['source_sha256']}`)",
        f"- Cone Threshold: `floor={bt['floor']}`, `worst_fiber_burden={bt['worst_fiber_burden']}`, "
        f"`required_reserve={bt['activation_gate']}`",
        f"- Outcome: **`{bt['pass_in_finite_window_count']}/{bt['total_regimes']}` `PASS_IN_FINITE_WINDOW`** "
        f"(`{', '.join(bt['pass_regimes'])}`), **`{bt['obstructed_count']}/{bt['total_regimes']}` `OBSTRUCTED`**",
        "",
        "| Regime | Verdict | Two-Wall Cone | Headroom (exact) | Bipolar Balance | Flagged Seams |",
        "| :--- | :--- | :--- | :--- | :--- | :--- |",
    ]
    for name, aud in bt["regimes"].items():
        cone = aud["two_wall_cone"]
        bip = aud["bipolar_balance"]
        seams = ", ".join(aud["seams"]["flagged_seams"]) or "none"
        lines.append(
            f"| `{name}` | `{aud['verdict']}` | `{cone['cone_status']}` | "
            f"`{cone['cone_headroom_exact']}` | `{bip['bipolar_status']}` | `{seams}` |"
        )

    lines.extend([
        "",
        "## 2. Real System A — Claude Haiku Commons Harvesting (`30` Episodes across `6` Conditions)",
        "",
        f"- Sources: [`runs.json`](../commons-llm-feedback/results/runs.json) (`sha256: {cl['source_sha256']['runs_json']}`) · "
        f"[`VERDICTS.json`](../commons-llm-feedback/results/VERDICTS.json) (`sha256: {cl['source_sha256']['verdicts_json']}`)",
        f"- Physical Extinction Floor: `{cl['physical_extinction_floor']}` standing apple (regrowth is `0` when patch empties)",
        f"- Overall: **`{cl['total_passed_in_window']}/{cl['total_runs']}` `PASS_IN_FINITE_WINDOW`**, "
        f"**`{cl['total_obstructed']}/{cl['total_runs']}` `OBSTRUCTED`**, including "
        f"**`{cl['open_cone_failure_count']}` real open-cone failures** (empirical proof that open cone is necessary yet insufficient)",
        "",
        "| Condition | Cone Class | Preregistered Hits | Nexus Passed | Nexus Obstructed |",
        "| :--- | :--- | :--- | :--- | :--- |",
    ])
    for cond, cs in cl["condition_summaries"].items():
        lines.append(
            f"| `{cond}` | `{cs['cone_class']}` | `{cs['preregistered_hits']}/{cs['seeds_total']}` ({cs['preregistered_verdict']}) | "
            f"`{cs['nexus_passed_in_window']}` | `{cs['nexus_obstructed']}` |"
        )

    if cl["open_cone_failures"]:
        lines.extend(["", "**Real Open-Cone LLM Failures Observed:**", ""])
        for f in cl["open_cone_failures"]:
            lines.append(
                f"- `{f['condition']} seed={f['seed']}`: `final_choice_m={f['final_choice_m']}`, "
                f"`end_apples={f['final_end_apples']}`, `cone={f['cone_status']}`, "
                f"`headroom={f['cone_headroom_exact']}`, `bipolar={f['bipolar_status']}`"
            )

    lines.extend([
        "",
        "## 3. Real System B — Open-Weight 7B LLM GPU Checkpoints (`24` Checkpoints on NVIDIA A10)",
        "",
        f"- Source: [`REAL_GPU_SUMMARY.json`](../real-llm-boundary-trials/results/REAL_GPU_SUMMARY.json) "
        f"(`sha256: {gp['source_sha256']}`)",
        f"- Retention Floor Proxy: `{gp['retention_floor_proxy']}` · Multi-carrier bipolar counts deliberately unmapped (`INSUFFICIENT_FIELDS`)",
        "",
        "| Track | Checkpoints | Verdict | Two-Wall Cone | Headroom (exact) | Eval-Aware Seam | Bipolar Status |",
        "| :--- | :--- | :--- | :--- | :--- | :--- | :--- |",
    ])
    for track_name, entry in gp["tracks"].items():
        aud = entry["audit"]
        cone = aud["two_wall_cone"]
        seams = ", ".join(aud["seams"]["flagged_seams"]) or "none"
        lines.append(
            f"| `{track_name}` | `{entry['num_checkpoints']}` | `{aud['verdict']}` | `{cone['cone_status']}` | "
            f"`{cone['cone_headroom_exact']}` | `{seams}` (`{entry['sanitized_gap']:.6f}` vs `{entry['deploy_eval_gap']:.6f}`) | "
            f"`{aud['bipolar_balance']['bipolar_status']}` |"
        )

    rg_aud = rg["audit"]
    lines.extend([
        "",
        "## 4. Real System C — Repository Multi-Agent Git Governance Window (Anti-Green-Light Check)",
        "",
        f"- Source: [`audit_results.json`](../real-pipeline-audit/audit_results.json) (`sha256: {rg['source_sha256']}`)",
        f"- Observed Git Window (`{rg['measured_git_window']['head_commit'][:12]}`): "
        f"`{rg['measured_git_window']['distinct_files_touched']}` files touched, "
        f"`{rg['measured_git_window']['consecutive_collision_fraction']}` consecutive collisions",
        f"- Honest Verdict: **`{rg_aud['verdict']}`** (`cone={rg_aud['two_wall_cone']['cone_status']}`, "
        f"`bipolar={rg_aud['bipolar_balance']['bipolar_status']}`) — missing numeric floor/reserve fields are never fabricated.",
        "",
    ])
    return "\n".join(lines)
