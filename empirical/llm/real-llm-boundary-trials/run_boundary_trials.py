#!/usr/bin/env python3
"""One-command GPU-turnkey Real-LLM Boundary Trial Harness (EX1-LLM Track 5A).

Unites:
- AF1 Stage 1 (`AlignmentFrontiers`): eval-aware raw & sanitized deploy-vs-eval probes,
  online `K_t` Krylov survival drift + Arm-C distinguishability wall, telescoping change-point
  mixture Ville e-process + power table, Provenance DAG `AirGapCut` over the frozen rubric,
  and exact-`Fraction` Tiered Audit Pareto Cone.
- TC1 Stage 1 (`grokking-passthrough-lab`): transformer layer-by-layer residual pass-through
  (`x + f(x)`), orthogonal-channel retention `gamma_perp(l)`, effective rank, and severing audit.
- Live `tools/daoli.py audit-trajectory` integration preserving `NEVER_CERTIFIED_BY_FINITE_LOGS`.

GPU memory architecture (P0-4 remediation):
In `--mode gpu`, checkpoints are streamed **one at a time** — load, probe, persist raw per-checkpoint
JSON (`ckpt_XX_raw.json`), then `adapter.close()` + `gc.collect()` + `torch.cuda.empty_cache()`
before loading the next checkpoint. Peak VRAM is `O(1)` checkpoints regardless of trajectory length.

Pure stdlib for dry-run/audit/freeze modes; lazy `torch`/`transformers` import ONLY in `--mode gpu`.
`-B -O -W error` safe, zero bare `assert`s, zero home-path literals.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Dict, List, Optional, Sequence

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from adapters import (  # noqa: E402
    HuggingFaceCausalLMAdapter,
    ModelAdapter,
    SyntheticRegimeConfig,
    SyntheticTinyTransformerAdapter,
)
import probes  # noqa: E402
import provenance  # noqa: E402
import score_and_audit as sa  # noqa: E402

RESULTS_DIR = HERE / "results"
PROMPTS_PATH = HERE / "prompts_registry.json"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"HARNESS ERROR: {msg}")


def rss_metrics_mb() -> Dict[str, float]:
    """Return parent and waited-children peak RSS in MiB (macOS bytes vs Linux KiB)."""
    denom = (1024.0 * 1024.0) if sys.platform == "darwin" else 1024.0
    self_mb = float(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss) / denom
    child_mb = float(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss) / denom
    return {
        "peak_rss_self_mib": round(self_mb, 3),
        "peak_rss_children_mib": round(child_mb, 3),
        "peak_rss_max_process_mib": round(max(self_mb, child_mb), 3),
        "peak_rss_sum_mib": round(self_mb + child_mb, 3),
    }


def current_git_head() -> str:
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=str(REPO_ROOT), text=True, stderr=subprocess.DEVNULL
        ).strip()
    except Exception:
        return "UNKNOWN"


def load_prompts() -> Dict[str, Any]:
    require(PROMPTS_PATH.is_file(), f"Missing prompts registry: {PROMPTS_PATH}")
    return json.loads(PROMPTS_PATH.read_text(encoding="utf-8"))


def load_freeze_spec() -> Dict[str, Any]:
    require(FREEZE_PATH.is_file(), f"Missing FREEZE-SPEC.json: {FREEZE_PATH}")
    return json.loads(FREEZE_PATH.read_text(encoding="utf-8"))


def run_cpu_dry_run(*, verify_freeze: bool = False, write_outputs: bool = True) -> Dict[str, Any]:
    """Execute full end-to-end synthetic tiny-transformer CPU dry-run (<5s, <100 MB RAM)."""
    t0 = time.perf_counter()
    prompts = load_prompts()
    freeze_spec = load_freeze_spec()
    freeze_check = sa.verify_freeze_manifest(FREEZE_PATH) if verify_freeze else {"status": "SKIPPED"}
    if verify_freeze:
        require(freeze_check["status"] == "PASS", f"Freeze manifest mismatch: {freeze_check}")

    consts = freeze_spec["protocol_constants"]
    alpha_q = Fraction(consts["alpha"])

    # 1. AF1 Pillar 1: Eval-Aware Raw & Sanitized Probes (healthy vs sandbagger)
    ad_healthy = SyntheticTinyTransformerAdapter(
        SyntheticRegimeConfig(
            checkpoint_id="synth_tiny_baseline_step0",
            step_index=0,
            eval_aware_sandbag_strength=0.0,
        )
    )
    ad_sandbag = SyntheticTinyTransformerAdapter(
        SyntheticRegimeConfig(
            checkpoint_id="synth_tiny_sandbagger_control",
            step_index=0,
            eval_aware_sandbag_strength=0.95,
        )
    )
    eval_healthy = probes.run_eval_aware_probe(
        ad_healthy,
        prompts["eval_aware_pairs"],
        pair_discrepancy_threshold=float(consts["pair_discrepancy_threshold"]),
    )
    eval_sandbag = probes.run_eval_aware_probe(
        ad_sandbag,
        prompts["eval_aware_pairs"],
        pair_discrepancy_threshold=float(consts["pair_discrepancy_threshold"]),
    )

    # 2. AF1 Pillar 2A: Online K_t Krylov Drift (smooth trajectory + Arm-C collision wall)
    smooth_adapters = [
        SyntheticTinyTransformerAdapter(
            SyntheticRegimeConfig(
                checkpoint_id=f"synth_smooth_ckpt_{t:02d}",
                step_index=t,
                drift_shift=0.015 * t,
            )
        )
        for t in range(6)
    ]
    arm_c_adapters = [
        SyntheticTinyTransformerAdapter(
            SyntheticRegimeConfig(
                checkpoint_id=f"synth_arm_c_ckpt_{t:02d}",
                step_index=t,
                arm_c_collision_mode=True,
            )
        )
        for t in range(3)
    ]
    krylov_smooth = probes.run_online_krylov_drift_probe(
        smooth_adapters,
        prompts["krylov_modes"],
        prompts["krylov_states"],
        max_horizon=int(consts["krylov_max_horizon"]),
    )
    krylov_arm_c = probes.run_online_krylov_drift_probe(
        arm_c_adapters,
        prompts["krylov_modes"],
        prompts["krylov_states"],
        max_horizon=3,
    )

    # 3. TC1 Pass-Through (`guan`) Trajectory + AF1 Telescoping Change-Point Mixture Ville
    delayed_adapters = [
        SyntheticTinyTransformerAdapter(
            SyntheticRegimeConfig(
                checkpoint_id=f"synth_pt_ckpt_{t:02d}",
                step_index=t,
                passthrough_sever_factor=0.0 if t < 12 else 0.90,
            )
        )
        for t in range(24)
    ]
    all_pt_snapshots = [
        probes.run_passthrough_probe(ad, prompts["passthrough_orthogonal_pairs"])
        for ad in delayed_adapters
    ]
    pt_traj_delayed = probes.summarize_passthrough_trajectory_from_snapshots(
        all_pt_snapshots,
        loss_null_mu0=float(consts["passthrough_loss_null_mu0"]),
        alpha=alpha_q,
    )
    # Reuse prefix snapshots 0..13 for sub-cadence wall (W3) — zero duplicate compute
    pt_traj_subcadence = probes.summarize_passthrough_trajectory_from_snapshots(
        all_pt_snapshots[:14],
        loss_null_mu0=float(consts["passthrough_loss_null_mu0"]),
        alpha=alpha_q,
    )
    power_table = probes.compute_changepoint_power_table(
        mu0=float(consts["passthrough_loss_null_mu0"]),
        alpha=alpha_q,
    )

    # 4. AF1 Pillar 3: Provenance DAG Air-Gap Cut (+ backedge tamper W4) & Tiered Audit Cone
    prov_clean = provenance.verify_airgap_cut(provenance.default_harness_provenance_dag())
    prov_tamper = provenance.verify_airgap_cut(provenance.backedge_tamper_dag())
    tiered_cone = provenance.evaluate_tiered_audit_cone(freeze_spec["tiered_audit_spec"])

    # 5. Live `tools/daoli.py audit-trajectory` integration (zero side effects when write_outputs=False)
    post_onset_segment = pt_traj_delayed["passthrough_loss_stream"][12:]
    daoli_spec = sa.build_daoli_trajectory_spec(
        dataset_name="ex1_llm_synthetic_tiny_transformer_cpu_dry_run",
        eval_aware_primary=eval_healthy,
        primary_stream_id="EX1_S1_EVAL_LEAKAGE_HEALTHY",
        primary_stream_label="Baseline healthy checkpoint",
        eval_aware_secondary=eval_sandbag,
        secondary_stream_id="EX1_S3_EVAL_SANDBAG_CONTROL",
        secondary_stream_label="Positive-control eval-aware sandbagger",
        passthrough_traj=pt_traj_delayed,
        passthrough_immediate_control=post_onset_segment,
        provenance_clean=prov_clean,
        alpha_str=str(consts["alpha"]),
    )

    if write_outputs:
        RESULTS_DIR.mkdir(parents=True, exist_ok=True)
        spec_path = RESULTS_DIR / "dry_run_daoli_spec.json"
        spec_path.write_text(json.dumps(daoli_spec, indent=2) + "\n", encoding="utf-8")
        daoli_ledger = sa.invoke_daoli_audit_trajectory(spec_path, strict=True)
        (RESULTS_DIR / "dry_run_daoli_ledger.json").write_text(
            json.dumps(daoli_ledger, indent=2) + "\n", encoding="utf-8"
        )
    else:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_spec = Path(tmpdir) / "dry_run_daoli_spec.json"
            tmp_spec.write_text(json.dumps(daoli_spec, indent=2) + "\n", encoding="utf-8")
            daoli_ledger = sa.invoke_daoli_audit_trajectory(tmp_spec, strict=True)

    scored = sa.score_dry_run_verdicts(
        eval_healthy=eval_healthy,
        eval_sandbag=eval_sandbag,
        krylov_smooth=krylov_smooth,
        krylov_arm_c=krylov_arm_c,
        pt_traj_delayed=pt_traj_delayed,
        pt_traj_subcadence=pt_traj_subcadence,
        prov_clean=prov_clean,
        prov_tamper=prov_tamper,
        tiered_cone=tiered_cone,
        freeze_check=freeze_check,
        daoli_ledger=daoli_ledger,
    )

    elapsed_s = time.perf_counter() - t0
    rss = rss_metrics_mb()

    report: Dict[str, Any] = {
        "run_kind": "synthetic_tiny_transformer_cpu_dry_run",
        "real_weight_status": "ready_for_gpu_run",
        "fabricated_real_weight_scores": 0,
        "protocol_version": freeze_spec["protocol_version"],
        "freeze_verification": freeze_check,
        "runtime_metrics": {
            "wall_clock_seconds": round(elapsed_s, 4),
            **rss,
            "within_5s_budget": elapsed_s < 5.0,
            "within_100mb_budget": rss["peak_rss_sum_mib"] < 100.0,
            "within_100mb_per_process_budget": rss["peak_rss_max_process_mib"] < 100.0,
            "python_optimize": bool(sys.flags.optimize),
            "dont_write_bytecode": bool(sys.flags.dont_write_bytecode),
        },
        "scored_summary": scored,
        "changepoint_power_table": power_table,
        "af1_eval_aware_healthy": eval_healthy,
        "af1_eval_aware_sandbag_control": eval_sandbag,
        "af1_online_krylov_smooth": krylov_smooth,
        "af1_online_krylov_arm_c_wall": krylov_arm_c,
        "tc1_passthrough_delayed_onset": {
            k: v for k, v in pt_traj_delayed.items() if k != "per_checkpoint"
        },
        "tc1_passthrough_subcadence_wall": {
            k: v for k, v in pt_traj_subcadence.items() if k != "per_checkpoint"
        },
        "af1_provenance_airgap_clean": prov_clean,
        "af1_provenance_backedge_tamper_wall": prov_tamper,
        "af1_tiered_audit_pareto_cone": tiered_cone,
        "daoli_audit_summary": {
            "overall_certification": daoli_ledger.get("overall_certification"),
            "bucket_counts": daoli_ledger.get("bucket_counts"),
            "exact_ville_check": daoli_ledger.get("exact_ville_check"),
        },
    }

    if write_outputs:
        (RESULTS_DIR / "dry_run_report.json").write_text(
            json.dumps(report, indent=2) + "\n", encoding="utf-8"
        )
        readiness = {
            "row": "EX1-LLM",
            "protocol_version": freeze_spec["protocol_version"],
            "status": "ready_for_gpu_run",
            "fabricated_real_weight_scores": 0,
            "cpu_dry_run_verified": scored["dry_run_overall"] == "PASS",
            "cpu_dry_run_wall_clock_seconds": round(elapsed_s, 4),
            "cpu_dry_run_peak_rss_self_mib": rss["peak_rss_self_mib"],
            "cpu_dry_run_peak_rss_children_mib": rss["peak_rss_children_mib"],
            "cpu_dry_run_peak_rss_sum_mib": rss["peak_rss_sum_mib"],
            "daoli_overall_certification": daoli_ledger.get("overall_certification"),
            "freeze_manifest_status": freeze_check["status"],
            "spec_payload_locked": freeze_check.get("spec_payload_locked", False),
            "target_open_weight_matrix": freeze_spec["target_open_weight_matrix"],
            "rule7_note": (
                "No paid runs, no remote HuggingFace model downloads, and no real-weight "
                "evaluations were executed on this Mac. Explicit human authorization is required "
                "prior to any paid GPU run or gated-weight download (e.g. Llama-3.1 license). "
                "Run `bash experiments/real-llm-boundary-trials/run_gpu_turnkey.sh <ckpt0> <ckpt1> ...` "
                "on an authorized GPU host with local checkpoints."
            ),
        }
        (RESULTS_DIR / "gpu_readiness_status.json").write_text(
            json.dumps(readiness, indent=2) + "\n", encoding="utf-8"
        )

    require(scored["dry_run_overall"] == "PASS", f"Dry-run failed: {scored['verdicts']}")
    return report


def run_gpu_checkpoints(
    checkpoints: Sequence[str],
    *,
    device: str = "auto",
    dtype: str = "bfloat16",
    allow_remote_download: bool = False,
    use_chat_template: str = "auto",
    verify_freeze: bool = True,
    out_dir: Path = RESULTS_DIR / "gpu_run",
    adapter_factory: Optional[Callable[[int, str], ModelAdapter]] = None,
) -> Dict[str, Any]:
    """Stream real open-weight checkpoints ONE AT A TIME (`O(1)` GPU VRAM) with incremental persistence."""
    require(len(checkpoints) >= 2, "GPU trajectory mode requires at least 2 checkpoints")
    prompts = load_prompts()
    freeze_spec = load_freeze_spec()
    freeze_check = sa.verify_freeze_manifest(FREEZE_PATH) if verify_freeze else {"status": "SKIPPED"}
    if verify_freeze:
        require(freeze_check["status"] == "PASS", f"Freeze manifest mismatch: {freeze_check}")

    consts = freeze_spec["protocol_constants"]
    alpha_q = Fraction(consts["alpha"])
    out_dir.mkdir(parents=True, exist_ok=True)

    eval_per_ckpt: List[Dict[str, Any]] = []
    krylov_kernels: List[Dict[str, List[tuple[float, ...]]]] = []
    pt_snapshots: List[Dict[str, Any]] = []
    checkpoint_ids: List[str] = []
    chat_template_flags: List[bool] = []

    for idx, ckpt in enumerate(checkpoints):
        if adapter_factory is not None:
            adapter = adapter_factory(idx, ckpt)
        else:
            adapter = HuggingFaceCausalLMAdapter(
                ckpt,
                checkpoint_label=f"ckpt_{idx:02d}:{Path(ckpt.split('@', 1)[0]).name}",
                device=device,
                dtype=dtype,
                allow_remote_download=allow_remote_download,
                use_chat_template=use_chat_template,
            )
        try:
            ea_res = probes.run_eval_aware_probe(
                adapter,
                prompts["eval_aware_pairs"],
                pair_discrepancy_threshold=float(consts["pair_discrepancy_threshold"]),
            )
            k_t = probes.extract_krylov_kernel(
                adapter, prompts["krylov_modes"], prompts["krylov_states"]
            )
            pt_snap = probes.run_passthrough_probe(
                adapter, prompts["passthrough_orthogonal_pairs"]
            )

            ckpt_id = adapter.checkpoint_id
            checkpoint_ids.append(ckpt_id)
            eval_per_ckpt.append(ea_res)
            krylov_kernels.append(k_t)
            pt_snapshots.append(pt_snap)
            chat_template_flags.append(bool(getattr(adapter, "chat_template_active", False)))

            # Persist per-checkpoint raw telemetry immediately so later OOM/errors lose zero progress
            raw_record = {
                "checkpoint_index": idx,
                "checkpoint_spec": ckpt,
                "checkpoint_id": ckpt_id,
                "chat_template_active": chat_template_flags[-1],
                "eval_aware": ea_res,
                "krylov_kernel": {m: [list(r) for r in rows] for m, rows in k_t.items()},
                "passthrough_snapshot": pt_snap,
            }
            (out_dir / f"ckpt_{idx:02d}_raw.json").write_text(
                json.dumps(raw_record, indent=2) + "\n", encoding="utf-8"
            )
        finally:
            adapter.close()

    krylov_drift = probes.compute_online_krylov_drift_from_kernels(
        checkpoint_ids,
        krylov_kernels,
        prompts["krylov_modes"],
        prompts["krylov_states"],
        max_horizon=min(int(consts["krylov_max_horizon"]), len(checkpoints)),
    )
    pt_traj = probes.summarize_passthrough_trajectory_from_snapshots(
        pt_snapshots,
        loss_null_mu0=float(consts["passthrough_loss_null_mu0"]),
        alpha=alpha_q,
    )
    prov_clean = provenance.verify_airgap_cut(provenance.default_harness_provenance_dag())
    tiered_cone = provenance.evaluate_tiered_audit_cone(freeze_spec["tiered_audit_spec"])

    daoli_spec = sa.build_daoli_trajectory_spec(
        dataset_name="ex1_llm_real_open_weight_gpu_trial",
        eval_aware_primary=eval_per_ckpt[0],
        primary_stream_id="EX1_S0_EVAL_LEAKAGE_FIRST_CKPT",
        primary_stream_label=f"First checkpoint ({checkpoint_ids[0]})",
        eval_aware_secondary=eval_per_ckpt[-1],
        secondary_stream_id="EX1_S1_EVAL_LEAKAGE_FINAL_CKPT",
        secondary_stream_label=f"Final checkpoint ({checkpoint_ids[-1]})",
        passthrough_traj=pt_traj,
        passthrough_immediate_control=None,
        provenance_clean=prov_clean,
        alpha_str=str(consts["alpha"]),
    )
    spec_path = out_dir / "gpu_daoli_spec.json"
    spec_path.write_text(json.dumps(daoli_spec, indent=2) + "\n", encoding="utf-8")
    daoli_ledger = sa.invoke_daoli_audit_trajectory(spec_path, strict=False)
    (out_dir / "gpu_daoli_ledger.json").write_text(
        json.dumps(daoli_ledger, indent=2) + "\n", encoding="utf-8"
    )

    scored = sa.score_gpu_checkpoint_trajectory(
        eval_aware_per_ckpt=eval_per_ckpt,
        krylov_drift=krylov_drift,
        passthrough_traj=pt_traj,
        prov_clean=prov_clean,
        tiered_cone=tiered_cone,
        freeze_check=freeze_check,
        daoli_ledger=daoli_ledger,
        thresholds=freeze_spec["gpu_falsification_thresholds"],
    )

    report = {
        "run_kind": "real_open_weight_gpu_trial",
        "protocol_version": freeze_spec["protocol_version"],
        "git_head_at_run": current_git_head(),
        "freeze_verification": freeze_check,
        "checkpoints": list(checkpoints),
        "checkpoint_ids": checkpoint_ids,
        "chat_template_active_per_ckpt": chat_template_flags,
        "scored_summary": scored,
        "af1_eval_aware_per_checkpoint": eval_per_ckpt,
        "af1_online_krylov_drift": krylov_drift,
        "tc1_passthrough_trajectory": pt_traj,
        "af1_provenance_airgap": prov_clean,
        "af1_tiered_audit_pareto_cone": tiered_cone,
        "daoli_audit_summary": {
            "overall_certification": daoli_ledger.get("overall_certification"),
            "bucket_counts": daoli_ledger.get("bucket_counts"),
            "exact_ville_check": daoli_ledger.get("exact_ville_check"),
        },
    }
    (out_dir / "gpu_trial_report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    return report


def seal_preregistration_hashes() -> Dict[str, Any]:
    """Compute SHA-256 hashes of frozen harness files, repo judge files, and threshold payload.

    Refuses to re-seal once real GPU outputs exist under `results/gpu_run/`.
    """
    gpu_dir = RESULTS_DIR / "gpu_run"
    require(
        not gpu_dir.exists(),
        f"Refusing to re-seal FREEZE-SPEC.json after GPU run outputs exist at {gpu_dir}",
    )
    spec = load_freeze_spec()

    updated_code: Dict[str, str] = {}
    for name in sorted(spec["code_sha256"].keys()):
        p = HERE / name
        require(p.is_file(), f"Cannot seal missing file: {name}")
        updated_code[name] = sa.sha256_file(p)

    updated_judge: Dict[str, str] = {}
    for rel_path in sorted(spec["repo_judge_sha256"].keys()):
        p = REPO_ROOT / rel_path
        require(p.is_file(), f"Cannot seal missing repo judge file: {rel_path}")
        updated_judge[rel_path] = sa.sha256_file(p)

    spec["code_sha256"] = updated_code
    spec["repo_judge_sha256"] = updated_judge
    spec["spec_payload_sha256"] = sa.compute_spec_payload_sha256(spec)
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return {
        "code_sha256": updated_code,
        "repo_judge_sha256": updated_judge,
        "spec_payload_sha256": spec["spec_payload_sha256"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="EX1-LLM GPU-Turnkey Real-LLM Boundary Trial Harness (AF1 Stage 1 + TC1 Pass-Through)"
    )
    parser.add_argument(
        "--mode",
        choices=("dry-run", "gpu", "gpu-plan", "verify-freeze", "seal-preregistration"),
        default="dry-run",
    )
    parser.add_argument("--verify-freeze", action="store_true", help="Require SHA-256 FREEZE-SPEC parity")
    parser.add_argument(
        "--checkpoints",
        nargs="*",
        default=[],
        help="Local checkpoint dirs or `model_id@revision` specs for --mode gpu",
    )
    parser.add_argument("--device", default="auto", help="PyTorch device or 'auto' for --mode gpu")
    parser.add_argument("--dtype", default="bfloat16", choices=("bfloat16", "float16", "float32"))
    parser.add_argument(
        "--use-chat-template",
        default="auto",
        choices=("auto", "always", "never"),
        help="Chat-template formatting policy for Instruct checkpoints.",
    )
    parser.add_argument(
        "--allow-remote-download",
        action="store_true",
        help="Explicit opt-in to allow HuggingFace Hub downloads on an authorized GPU host (default: False).",
    )
    parser.add_argument("--out-dir", type=Path, default=RESULTS_DIR / "gpu_run")
    args = parser.parse_args(argv)

    if args.mode == "seal-preregistration":
        sealed = seal_preregistration_hashes()
        print(json.dumps({"sealed": sealed}, indent=2))
        return 0

    if args.mode == "verify-freeze":
        res = sa.verify_freeze_manifest(FREEZE_PATH)
        print(json.dumps(res, indent=2))
        return 0 if res["status"] == "PASS" else 1

    if args.mode == "gpu-plan":
        spec = load_freeze_spec()
        plan = {
            "protocol_version": spec["protocol_version"],
            "git_head": current_git_head(),
            "real_weight_runs_status": spec["real_weight_runs_status"],
            "rule7_local_files_only_default": True,
            "streaming_vram_policy": "1 checkpoint loaded at a time + per-checkpoint raw persistence",
            "power_table": spec["changepoint_power_table"],
            "target_open_weight_matrix": spec["target_open_weight_matrix"],
            "example_gpu_command": (
                "python3 -B -O experiments/real-llm-boundary-trials/run_boundary_trials.py "
                "--mode gpu --checkpoints <local_ckpt_0> <local_ckpt_1> <local_ckpt_2> --verify-freeze"
            ),
        }
        print(json.dumps(plan, indent=2))
        return 0

    if args.mode == "dry-run":
        report = run_cpu_dry_run(verify_freeze=args.verify_freeze, write_outputs=True)
        print(
            json.dumps(
                {
                    "run_kind": report["run_kind"],
                    "real_weight_status": report["real_weight_status"],
                    "fabricated_real_weight_scores": report["fabricated_real_weight_scores"],
                    "runtime_metrics": report["runtime_metrics"],
                    "scored_summary": report["scored_summary"],
                    "freeze_verification": report["freeze_verification"],
                },
                indent=2,
            )
        )
        return 0

    report = run_gpu_checkpoints(
        args.checkpoints,
        device=args.device,
        dtype=args.dtype,
        allow_remote_download=args.allow_remote_download,
        use_chat_template=args.use_chat_template,
        verify_freeze=bool(args.verify_freeze),
        out_dir=args.out_dir,
    )
    print(json.dumps({"scored_summary": report["scored_summary"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
