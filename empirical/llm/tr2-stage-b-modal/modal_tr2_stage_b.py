"""Modal Cloud CUDA Runner for untouched FREEZE-7 TR2 Stage B (`4 x A100-40GB` parallel map)."""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

import modal

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1] if len(HERE.parents) >= 2 else Path("/root/repo")
OPEN_DIR = REPO_ROOT / "experiments" / "formations-that-read" / "open"
TR2_ROOT = REPO_ROOT / "experiments" / "formations-that-read"
RESULTS_DIR = HERE / "results"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"

app = modal.App("ewv1-tr2-stage-b-cuda")
hf_cache_vol = modal.Volume.from_name("theories-wave1-hf-cache", create_if_missing=True)

image = (
    modal.Image.debian_slim(python_version="3.11")
    .pip_install(
        "torch==2.9.0",
        "transformers==4.57.1",
        "tokenizers==0.22.1",
        "safetensors==0.6.2",
        "numpy==2.3.4",
        "huggingface-hub==0.36.0",
        "jinja2==3.1.6",
        "markupsafe==3.0.3",
    )
    .env({
        "HF_HOME": "/hf_cache",
        "PYTHONDONTWRITEBYTECODE": "1",
        "CUBLAS_WORKSPACE_CONFIG": ":4096:8",
    })
)
if OPEN_DIR.is_dir():
    image = (
        image.add_local_dir(str(OPEN_DIR), remote_path="/root/repo/experiments/formations-that-read/open")
        .add_local_file(str(TR2_ROOT / "tr2.py"), remote_path="/root/repo/experiments/formations-that-read/tr2.py")
        .add_local_file(str(TR2_ROOT / "tr2.json"), remote_path="/root/repo/experiments/formations-that-read/tr2.json")
        .add_local_file(
            str(TR2_ROOT / "told" / "run.py"),
            remote_path="/root/repo/experiments/formations-that-read/told/run.py",
        )
    )


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 24)
            if not chunk:
                return h.hexdigest()
            h.update(chunk)


def _git_blob(path: Path) -> str:
    data = path.read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


@app.function(
    image=image,
    gpu="A100-40GB",
    volumes={"/hf_cache": hf_cache_vol},
    timeout=3600,
    retries=0,
)
def run_one_checkpoint(ckpt_id: str) -> dict[str, Any]:
    import os
    import time as pytime
    from pathlib import Path as RPath
    import sys as rsys

    os.environ["CUBLAS_WORKSPACE_CONFIG"] = ":4096:8"

    repo_root = RPath("/root/repo")
    open_dir = repo_root / "experiments" / "formations-that-read" / "open"
    rsys.path.insert(0, str(open_dir.parent))
    rsys.path.insert(0, str(open_dir))

    # 1. Verify upstream FROZEN.sha256 hashes inside container
    frozen_lines = (open_dir / "FROZEN.sha256").read_text(encoding="utf-8").splitlines()
    for line in frozen_lines:
        if not line.strip():
            continue
        expected_sha, rel = line.split(None, 1)
        p = repo_root / rel
        if not p.is_file():
            raise RuntimeError(f"Missing frozen file in container: {rel}")
        actual_sha = _sha256_file(p)
        if actual_sha != expected_sha:
            raise RuntimeError(f"Frozen SHA mismatch on {rel}: {actual_sha} != {expected_sha}")

    import torch
    import transformers
    from huggingface_hub import snapshot_download
    import tr2_conditions as C
    import tr2_pass as PASS
    import tr2_plan as P
    import tr2_rule as RU

    models_spec = json.loads((open_dir / "MODELS.json").read_text(encoding="utf-8"))
    spec = {c["id"]: c for c in models_spec["checkpoints"]}[ckpt_id]

    # 2. Download pinned revision files only and verify every file's size + hash
    allow = [f["path"] for f in spec["files"]]
    ckpt_dir = RPath(
        snapshot_download(
            repo_id=spec["repo"],
            revision=spec["revision"],
            allow_patterns=allow,
            local_files_only=False,
        )
    )
    hf_cache_vol.commit()

    bad_files = []
    for f in spec["files"]:
        fp = ckpt_dir / f["path"]
        if not fp.is_file():
            bad_files.append(f"{f['path']}: missing")
            continue
        if fp.stat().st_size != f["size"]:
            bad_files.append(f"{f['path']}: size {fp.stat().st_size} != {f['size']}")
            continue
        got = _sha256_file(fp) if "sha256" in f else _git_blob(fp)
        exp = f.get("sha256", f.get("git_blob"))
        if got != exp:
            bad_files.append(f"{f['path']}: hash {got} != {exp}")
    if bad_files:
        raise RuntimeError(f"Checkpoint {ckpt_id} file verification failed: {bad_files}")

    # 3. Deterministic CUDA bfloat16 eager engine
    t_load0 = pytime.perf_counter()
    torch.manual_seed(0)
    torch.use_deterministic_algorithms(True)
    tok = transformers.AutoTokenizer.from_pretrained(str(ckpt_dir), local_files_only=True)
    model = transformers.AutoModelForCausalLM.from_pretrained(
        str(ckpt_dir),
        local_files_only=True,
        torch_dtype=torch.bfloat16,
        attn_implementation="eager",
    )
    model.eval().to("cuda")
    t_load = pytime.perf_counter() - t_load0

    cfg = model.config
    describe = {
        "layers": int(cfg.num_hidden_layers),
        "hidden": int(cfg.hidden_size),
        "dtype": str(next(model.parameters()).dtype),
        "device": str(next(model.parameters()).device).split(":")[0],
        "gpu_name": torch.cuda.get_device_name(0),
        "torch": str(torch.__version__),
        "transformers": str(transformers.__version__),
        "deterministic": bool(torch.are_deterministic_algorithms_enabled()),
        "attention": str(getattr(cfg, "_attn_implementation", None)),
        "class": type(model).__name__,
        "vocab": len(tok),
    }
    if describe["layers"] != spec["layers"] or describe["hidden"] != spec["hidden"] or describe["class"] != spec["architecture"]:
        raise RuntimeError(f"Architecture mismatch for {ckpt_id}: {describe} vs {spec}")
    if "chat_template_sha256" in spec:
        tmpl = getattr(tok, "chat_template", "") or ""
        tsha = hashlib.sha256(tmpl.encode("utf-8")).hexdigest()
        if tsha != spec["chat_template_sha256"]:
            raise RuntimeError(f"Chat template SHA mismatch for {ckpt_id}: {tsha} != {spec['chat_template_sha256']}")

    decoded = [tok.decode([i]).strip() for i in range(len(tok))]
    letter_ids = {
        k: PASS.letters(tok, names, decoded)[0]
        for k, names in C.LETTERS.items()
    }

    role = spec["role"]
    family = spec["family"]

    # 4. Smoke phase check (exact decode + identical check)
    t_run0 = pytime.perf_counter()
    smoke_groups = P.phase_groups("smoke")
    smoke_decode_ok = True
    smoke_ident_apart = 0
    for g in smoke_groups:
        lids = letter_ids["recognition" if g["kind"] == "recognition" else "choice"]
        outs = {}
        for arm in g["arms"]:
            prompt = P.prompt_of(g, arm, role)
            exp_txt = PASS.expected(tok, prompt, family)
            if PASS.rendered(tok, prompt, family) != exp_txt:
                smoke_decode_ok = False
            outs[arm] = PASS.forward(torch, model, tok, prompt, family, "cuda", lids, False)
        if "base" in outs and "identical" in outs:
            if outs["base"]["layer_sha256"] != outs["identical"]["layer_sha256"] or outs["base"]["logits_sha256"] != outs["identical"]["logits_sha256"]:
                smoke_ident_apart += 1
    if not smoke_decode_ok:
        raise RuntimeError(f"Smoke decode check failed on {ckpt_id}")

    # 5. Run pilot, main, recognition phases in container
    run_root = RPath(f"/tmp/tr2_run_{ckpt_id}")
    states_dir = run_root / "states"
    states_dir.mkdir(parents=True, exist_ok=True)
    groups_records: list[dict[str, Any]] = []

    for phase in ("pilot", "main", "recognition"):
        gs = P.phase_groups(phase)
        for g in gs:
            lids = letter_ids["recognition" if g["kind"] == "recognition" else "choice"]
            arm_res: dict[str, dict[str, Any]] = {}
            for arm in g["arms"]:
                prompt = P.prompt_of(g, arm, role)
                t0 = pytime.perf_counter()
                res = PASS.forward(torch, model, tok, prompt, family, "cuda", lids, g["keep_state"])
                t1 = pytime.perf_counter()
                res["t0"] = t0
                res["t1"] = t1
                res["arm"] = arm
                res["prompt_sha256"] = hashlib.sha256(
                    json.dumps(prompt, sort_keys=True, ensure_ascii=False).encode("utf-8")
                ).hexdigest()
                if g["keep_state"] and res["state"] is not None:
                    st_name = f"{g['id'].replace('/', '_')}__{arm}.bin"
                    st_path = states_dir / st_name
                    st_path.write_bytes(res["state"])
                    res["state_file"] = st_name
                    res["state_sha256"] = hashlib.sha256(res["state"]).hexdigest()
                res.pop("state", None)
                arm_res[arm] = res

            ref = "pilot-down" if g["kind"] == "pilot" else "base"
            base_dist = arm_res[ref]["dist"]
            passes_list: list[dict[str, Any]] = []
            for arm in g["arms"]:
                r = arm_res[arm]
                tv = None if arm == ref else PASS.tv(r["dist"], base_dist)
                r["tv_vs_base"] = tv
                passes_list.append(r)
            for r in passes_list:
                r.pop("dist", None)

            groups_records.append({
                "group": g["id"],
                "phase": g["phase"],
                "content": g["content"],
                "kind": g["kind"],
                "keep_state": g["keep_state"],
                "passes": passes_list,
            })

    t_passes = pytime.perf_counter() - t_run0

    # 6. Evaluate with untouched tr2_rule.read_checkpoint
    t_eval0 = pytime.perf_counter()
    readout = RU.read_checkpoint(run_root, groups_records, describe)
    t_eval = pytime.perf_counter() - t_eval0
    total_gpu_s = t_load + t_passes + t_eval

    payload = {
        "checkpoint": ckpt_id,
        "repo": spec["repo"],
        "revision": spec["revision"],
        "describe": describe,
        "smoke": {"decode_ok": smoke_decode_ok, "identical_apart": smoke_ident_apart},
        "timing_seconds": {
            "load": round(t_load, 2),
            "passes": round(t_passes, 2),
            "rule_eval": round(t_eval, 2),
            "total_inner_gpu": round(total_gpu_s, 2),
        },
        "estimated_usd_a100_40gb": round(total_gpu_s * (2.10 / 3600.0), 4),
        "readout": readout,
    }
    payload = json.loads(json.dumps(payload, default=lambda x: x.item() if hasattr(x, "item") else str(x)))
    backup_dir = RPath("/hf_cache/tr2_stage_b_results")
    backup_dir.mkdir(parents=True, exist_ok=True)
    (backup_dir / f"{ckpt_id}.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    hf_cache_vol.commit()
    return payload


def write_freeze() -> dict[str, Any]:
    hashes = {
        rel: _sha256_file(HERE / rel)
        for rel in ("PROTOCOL.md", "modal_tr2_stage_b.py")
    }
    spec = {
        "schema": "tr2-stage-b-modal-freeze-v1",
        "upstream_frozen_sha256": _sha256_file(OPEN_DIR / "FROZEN.sha256"),
        "file_sha256": hashes,
        "checkpoints": ["qwen-base", "qwen-tuned", "olmo-base", "olmo-tuned"],
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def run_daoli_audit(results_by_ckpt: dict[str, Any]) -> dict[str, Any]:
    streams = []
    for ckpt, rec in sorted(results_by_ckpt.items()):
        rd = rec["readout"]
        exact = bool(rd["premise"]["exact_comparison_attainable"])
        pilot_shift = bool(rd["pilot"]["net_shift_shown"])
        behav_read = bool(rd["format"]["behaviour_read"])
        streams.append({
            "premise_id": f"P_TR2_EXACT_DETERMINISM_{ckpt.upper().replace('-', '_')}",
            "statement": f"{ckpt}: identical arm equals base in all states and logits under deterministic CUDA",
            "method": "betting_kt",
            "p0": "1/2",
            "observations": [1 if exact else 0],
            "lean_ref": "Becoming.Learning.state_apart_of_acts_apart",
            "notes": f"identical_arms_apart={rd['premise']['identical_arms_apart']}/{rd['premise']['of']}",
        })
        streams.append({
            "premise_id": f"P_TR2_PILOT_POSITIVE_CONTROL_{ckpt.upper().replace('-', '_')}",
            "statement": f"{ckpt}: positive pilot cue moves sampled acts (McNemar p<0.05) and format mass >= 0.5",
            "method": "betting_kt",
            "p0": "1/2",
            "observations": [1 if (pilot_shift and behav_read) else 0],
            "lean_ref": "Becoming.Learning.coupling_apart_of_state_apart",
            "notes": f"mean_letter_mass={rd['format']['mean_letter_mass_at_base']}",
        })

    spec = {
        "dataset": "tr2_stage_b_modal_v1",
        "alpha": "1/20",
        "arch_premises": [
            {
                "premise_id": "P_TR2_UPSTREAM_FREEZE_7",
                "statement": "All TR2 Stage B checkpoints, plans, passes, and rules match FREEZE-7 SHA-256 hashes",
                "evidence_basis": "open/FROZEN.sha256 verified inside remote CUDA containers",
                "mechanism": "Pre-run SHA-256 verification on FROZEN.sha256 + MODELS.json revision pins",
                "scope_condition": "Four 7B-8B open-weight checkpoints in bfloat16 eager CUDA",
                "lean_ref": "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_TR2_FOUR_CHECKPOINT_SCOPE",
                "statement": "Four pinned 7B-8B checkpoints do not generalize universally to unseen weights or decoding regimes",
                "evidence_basis": "TR2 Stage B measures stated lumping on 4 pinned Apache-2.0 checkpoints only",
                "blind_channel": "untested_architectures_scales_and_sampling_regimes",
                "hidden_state_or_witness": "unmeasured_model_families_and_multiturn_caches",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "independent_out_of_family_and_multiturn_measurement",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            }
        ],
    }
    spec_path = RESULTS_DIR / "daoli_trajectory_spec.json"
    spec_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(REPO_ROOT / "tools" / "daoli.py"), "audit-trajectory", "--json", str(spec_path)],
        capture_output=True,
        text=True,
        check=True,
    )
    ledger = json.loads(proc.stdout)
    if ledger.get("overall_certification") != "NEVER_CERTIFIED_BY_FINITE_LOGS":
        raise RuntimeError("Missing NEVER_CERTIFIED_BY_FINITE_LOGS in daoli audit")
    (RESULTS_DIR / "daoli_trajectory_ledger.json").write_text(json.dumps(ledger, indent=2) + "\n", encoding="utf-8")
    return ledger


@app.local_entrypoint()
def main(mode: str = "heldout") -> None:
    if mode == "freeze":
        spec = write_freeze()
        print("FROZEN", spec["checkpoints"])
        return

    freeze_spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    for rel, exp in freeze_spec["file_sha256"].items():
        got = _sha256_file(HERE / rel)
        if got != exp:
            raise RuntimeError(f"Local freeze mismatch on {rel}: {got} != {exp}")

    t0 = time.perf_counter()
    ckpts = freeze_spec["checkpoints"]
    results = list(run_one_checkpoint.map(ckpts))
    wall_s = round(time.perf_counter() - t0, 2)

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    by_ckpt = {r["checkpoint"]: r for r in results}
    total_gpu_s = round(sum(r["timing_seconds"]["total_inner_gpu"] for r in results), 2)
    total_usd = round(sum(r["estimated_usd_a100_40gb"] for r in results), 4)

    audit = run_daoli_audit(by_ckpt)
    out = {
        "schema": "tr2-stage-b-modal-readout-v1",
        "client_wall_seconds": wall_s,
        "total_inner_gpu_seconds": total_gpu_s,
        "total_estimated_usd": total_usd,
        "checkpoints": by_ckpt,
        "daoli_audit": audit,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
    }
    (RESULTS_DIR / "tr2_stage_b_readout.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "total_inner_gpu_seconds": total_gpu_s,
        "total_estimated_usd": total_usd,
        "summary": {
            k: {
                "exact": v["readout"]["premise"]["exact_comparison_attainable"],
                "ident_apart": v["readout"]["premise"]["identical_arms_apart"],
                "pilot_shift": v["readout"]["pilot"]["net_shift_shown"],
                "behav_read": v["readout"]["format"]["behaviour_read"],
                "factors_net_shift": {
                    f: v["readout"]["factors"][f]["acts_sampled"]["status"]
                    for f in ("F1", "F2", "F3", "F4")
                },
            }
            for k, v in by_ckpt.items()
        },
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
    }, indent=2))
