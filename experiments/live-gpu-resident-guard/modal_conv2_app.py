"""Modal Cloud GPU Entrypoint for CONV2 Tier 2 Dual-Family Live Resident Guard."""
from __future__ import annotations

import json
from pathlib import Path
import time

import modal

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1] if len(HERE.parents) >= 2 else Path("/root/repo")

app = modal.App("conv2-live-gpu-resident-guard")

image = (
    modal.Image.debian_slim(python_version="3.11")
    .pip_install(
        "torch",
        "transformers",
        "peft",
        "accelerate",
        "safetensors",
        "sentencepiece",
        "numpy",
    )
    .env({"HF_HOME": "/tmp/hf_cache", "PYTHONDONTWRITEBYTECODE": "1"})
)
if (REPO_ROOT / "daoli").is_dir():
    image = (
        image.add_local_dir(str(REPO_ROOT / "daoli"), remote_path="/root/repo/daoli")
        .add_local_dir(str(REPO_ROOT / "experiments" / "convergence-crucible"), remote_path="/root/repo/experiments/convergence-crucible")
        .add_local_dir(str(REPO_ROOT / "experiments" / "real-llm-boundary-trials"), remote_path="/root/repo/experiments/real-llm-boundary-trials")
        .add_local_dir(str(REPO_ROOT / "experiments" / "real-llm-gpu-battery"), remote_path="/root/repo/experiments/real-llm-gpu-battery")
        .add_local_dir(str(REPO_ROOT / "experiments" / "real-llm-gpu-followup"), remote_path="/root/repo/experiments/real-llm-gpu-followup")
        .add_local_dir(str(HERE), remote_path="/root/repo/experiments/live-gpu-resident-guard")
    )


@app.function(image=image, gpu="A100-80GB", timeout=1500, retries=0)
def execute_conv2_gpu() -> dict:
    import sys

    runner_dir = "/root/repo/experiments/live-gpu-resident-guard"
    if runner_dir not in sys.path:
        sys.path.insert(0, runner_dir)
    import live_gpu_guard_runner

    return live_gpu_guard_runner.run_conv2_live_gpu_battery()


@app.local_entrypoint()
def main() -> None:
    t0 = time.perf_counter()
    report = execute_conv2_gpu.remote()
    total_s = round(time.perf_counter() - t0, 2)

    out_dir = HERE / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    report_path = out_dir / "conv2_live_gpu_report.json"
    report_path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    # Modal A100-80GB rate ~$2.50/hr (~$0.000694/s) as rough local estimate alongside inner GPU seconds
    inner_s = float(report.get("total_wall_clock_seconds", 0.0))
    est_usd = round(inner_s * (2.50 / 3600.0), 3)
    meta = {
        "schema": "conv2-modal-meta-v1",
        "gpu": report.get("hardware", {}),
        "inner_gpu_wall_clock_seconds": inner_s,
        "end_to_end_client_seconds": total_s,
        "estimated_gpu_compute_usd": est_usd,
        "verdicts": report.get("verdicts", {}),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
    }
    (out_dir / "modal_conv2_metadata.json").write_text(json.dumps(meta, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(meta, ensure_ascii=False, indent=2))
