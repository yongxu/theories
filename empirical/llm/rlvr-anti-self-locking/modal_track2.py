"""Modal Cloud GPU Runner for Track 2: Anti-Self-Locking RLVR (`R2`, `-B -O` safe).

Executes:
- 1 ``Base_Instruct`` shard + 9 ``(arm, seed)`` shards across
  (``Standard_GRPO``, ``AntiSelfLocking_GRPO``, ``OverRegularized_Boundary``)
  x seeds ``(60101, 60102, 60103)`` on ``A100-80GB`` (`retries=0`).
- Two-phase per-shard execution:
  * Phase A: HF ``bf16`` full-weight ``AdamW`` GRPO training (80 steps x 4 prompts x G=8 rollouts)
  * Phase B: ``vLLM`` batched eval (n=16 sampled + 1 greedy across 272 items) + HF ``T=1.0`` ``H_tok``
- Enforces ``FreezeLock``, ``ShardCache``, and ``BudgetGuard(max_usd=18.00)``.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import gc
import json
import os
from pathlib import Path
import random
import shutil
import sys
import time
from typing import Any

import modal

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2] if len(HERE.parents) >= 3 else Path("/root/repo")
RTP_DIR = REPO_ROOT / "empirical" / "agents" / "real-trace-pipeline"
RESULTS_DIR = HERE / "results"
FREEZE_FILENAME = "FREEZE-SPEC.json"
EXPERIMENT_ID = "track2_rlvr_anti_self_locking_v1"
MODEL_ID = "Qwen/Qwen2.5-1.5B-Instruct"
GPU_TIER = "A100-80GB"
BUDGET_MAX_USD = 18.00

TRAINABLE_ARMS: tuple[str, ...] = (
    "Standard_GRPO",
    "AntiSelfLocking_GRPO",
    "OverRegularized_Boundary",
)
SEEDS: tuple[int, ...] = (60101, 60102, 60103)
BENCHMARKS: tuple[str, ...] = ("ID-Math", "MATH-500", "GSM8K", "MBPP-Sanitized")

TRAIN_STEPS = 80
PROMPTS_PER_STEP = 4
GROUP_SIZE = 8
MICRO_BATCH = 4
LR = 1.5e-6
WARMUP_STEPS = 5
MAX_PROMPT_LEN = 384
TRAIN_MAX_NEW_TOKENS = 384
EVAL_MAX_NEW_TOKENS = 512
EVAL_N_SAMPLES = 16
SHARD_CACHE_ROOT = "/hf_cache/track2_rlvr_shards"

FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "datasets.py",
    "verifiers.py",
    "grpo_objectives.py",
    "modal_track2.py",
)

app = modal.App("track2-rlvr-anti-self-locking")
hf_cache_vol = modal.Volume.from_name("theories-wave1-hf-cache", create_if_missing=True)

image = (
    modal.Image.debian_slim(python_version="3.11")
    .pip_install(
        "vllm",
        "transformers",
        "accelerate",
        "safetensors",
        "sentencepiece",
        "numpy",
        "datasets",
        "sympy",
    )
    .env(
        {
            "HF_HOME": "/hf_cache",
            "PYTHONDONTWRITEBYTECODE": "1",
            "VLLM_WORKER_MULTIPROC_METHOD": "spawn",
            "TOKENIZERS_PARALLELISM": "false",
        }
    )
)
if (RTP_DIR / "real_trace_pipeline").is_dir():
    image = image.add_local_dir(
        str(RTP_DIR / "real_trace_pipeline"),
        remote_path="/root/real_trace_pipeline",
    )
for _mod_name in ("datasets.py", "verifiers.py", "grpo_objectives.py"):
    _local_mod = HERE / _mod_name
    if _local_mod.is_file():
        image = image.add_local_file(
            str(_local_mod),
            remote_path=f"/root/track2_pkg/{_mod_name}",
        )


def _import_kit() -> Any:
    if (RTP_DIR / "real_trace_pipeline").is_dir() and str(RTP_DIR) not in sys.path:
        sys.path.insert(0, str(RTP_DIR))
    elif "/root" not in sys.path:
        sys.path.insert(0, "/root")
    from real_trace_pipeline import modal_runner_kit as kit  # noqa: E402

    return kit


def _load_track2_datasets_module() -> Any:
    import importlib.util

    pkg_dir = HERE if (HERE / "datasets.py").is_file() else Path("/root/track2_pkg")
    if str(pkg_dir) not in sys.path:
        sys.path.insert(0, str(pkg_dir))
    mod_name = "track2_datasets"
    if mod_name in sys.modules:
        return sys.modules[mod_name]
    spec = importlib.util.spec_from_file_location(mod_name, str(pkg_dir / "datasets.py"))
    if spec is None or spec.loader is None:
        raise ImportError(f"Could not load datasets.py from {pkg_dir}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def _ensure_track2_pkg_path() -> None:
    if (HERE / "verifiers.py").is_file() and str(HERE) not in sys.path:
        sys.path.insert(0, str(HERE))
    elif Path("/root/track2_pkg").is_dir() and "/root/track2_pkg" not in sys.path:
        sys.path.insert(0, "/root/track2_pkg")


def _verify_single_item(item: dict[str, Any], sampled: list[str], greedy: str) -> dict[str, Any]:
    _ensure_track2_pkg_path()
    from verifiers import (
        cluster_correct_rollouts,
        compute_cov_at_k,
        compute_pass_at_k,
        distinct_ngram_ratio,
        extract_python_code,
        extract_reasoning_trace,
        verify_math_completion,
        verify_mbpp_code,
    )

    task_type = item["task_type"]
    if task_type == "code":
        test_imports = item["test_imports"]
        test_list = item["test_list"]

        def _check(txt: str) -> bool:
            if not extract_python_code(txt):
                return False
            return verify_mbpp_code(txt, test_imports, test_list, timeout_s=2.0)

        sampled_ok = [_check(s) for s in sampled]
        greedy_ok = _check(greedy)
        correct_traces = [extract_python_code(s) for s, ok in zip(sampled, sampled_ok) if ok]
    else:
        is_gsm8k = task_type == "gsm8k"
        gt = item["ground_truth"]
        sampled_ok = [verify_math_completion(s, gt, is_gsm8k=is_gsm8k) for s in sampled]
        greedy_ok = verify_math_completion(greedy, gt, is_gsm8k=is_gsm8k)
        correct_traces = [extract_reasoning_trace(s) for s, ok in zip(sampled, sampled_ok) if ok]

    n = len(sampled)
    c = sum(1 for ok in sampled_ok if ok)
    cluster_sizes = cluster_correct_rollouts(correct_traces, jaccard_threshold=0.55)
    return {
        "n": n,
        "c": c,
        "pass@1": compute_pass_at_k(n, c, 1),
        "pass@4": compute_pass_at_k(n, c, 4),
        "pass@8": compute_pass_at_k(n, c, 8),
        "greedy_pass@1": 1.0 if greedy_ok else 0.0,
        "cov@8": compute_cov_at_k(cluster_sizes, n, 8),
        "num_clusters": len(cluster_sizes),
        "distinct_4gram_ratio": distinct_ngram_ratio(sampled, n=4),
    }


def _compute_hf_exact_entropy(
    model_path: str,
    tok: Any,
    items: list[dict[str, Any]],
    greedy_texts: list[str],
    torch_mod: Any,
    f_mod: Any,
    *,
    batch_size: int = 8,
) -> float:
    from transformers import AutoModelForCausalLM

    render_chat_prompt = _load_track2_datasets_module().render_chat_prompt

    mdl = AutoModelForCausalLM.from_pretrained(model_path, torch_dtype=torch_mod.bfloat16).to("cuda")
    mdl.eval()

    prompt_ids_list: list[list[int]] = []
    full_ids_list: list[list[int]] = []
    prompt_lens: list[int] = []
    gen_lens: list[int] = []

    eos_id = tok.eos_token_id if tok.eos_token_id is not None else tok.pad_token_id
    for item, g_txt in zip(items, greedy_texts):
        rendered = render_chat_prompt(tok, item["system_prompt"], item["user_prompt"])
        p_ids = tok(rendered, truncation=True, max_length=MAX_PROMPT_LEN, add_special_tokens=False)["input_ids"]
        g_ids = tok(g_txt, truncation=True, max_length=EVAL_MAX_NEW_TOKENS, add_special_tokens=False)["input_ids"]
        if not g_ids:
            g_ids = [int(eos_id)]
        prompt_ids_list.append(p_ids)
        full_ids_list.append(p_ids + g_ids)
        prompt_lens.append(len(p_ids))
        gen_lens.append(len(g_ids))

    ent_vals: list[float] = []
    pad_id = int(tok.pad_token_id)
    with torch_mod.no_grad():
        for start_i in range(0, len(full_ids_list), batch_size):
            chunk = full_ids_list[start_i : start_i + batch_size]
            p_chunk = prompt_lens[start_i : start_i + batch_size]
            g_chunk = gen_lens[start_i : start_i + batch_size]
            max_len = max(len(seq) for seq in chunk)
            padded = [seq + [pad_id] * (max_len - len(seq)) for seq in chunk]
            attn = [[1] * len(seq) + [0] * (max_len - len(seq)) for seq in chunk]
            in_t = torch_mod.tensor(padded, device="cuda", dtype=torch_mod.long)
            at_t = torch_mod.tensor(attn, device="cuda", dtype=torch_mod.long)
            out = mdl(input_ids=in_t, attention_mask=at_t)
            logits = out.logits
            for b in range(len(chunk)):
                p_len = p_chunk[b]
                g_len = g_chunk[b]
                if p_len <= 0 or g_len <= 0:
                    continue
                s_idx = p_len - 1
                e_idx = p_len + g_len - 1
                row_logits = logits[b, s_idx:e_idx, :].float()
                lp = f_mod.log_softmax(row_logits, dim=-1)
                pr = lp.exp()
                tok_ent = -(pr * lp).sum(dim=-1)
                ent_vals.append(float(tok_ent.mean().item()))

    del mdl
    gc.collect()
    torch_mod.cuda.empty_cache()
    if not ent_vals:
        return 0.0
    return sum(ent_vals) / len(ent_vals)


def _run_phase_b_eval(
    eval_model_path: str,
    benchmarks: dict[str, list[dict[str, Any]]],
    eval_seed: int,
) -> dict[str, Any]:
    import torch
    import torch.nn.functional as F
    from transformers import AutoTokenizer
    from vllm import LLM, SamplingParams

    render_chat_prompt = _load_track2_datasets_module().render_chat_prompt

    tok = AutoTokenizer.from_pretrained(eval_model_path)
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token

    all_items: list[dict[str, Any]] = []
    all_prompts: list[str] = []
    bench_slices: dict[str, tuple[int, int]] = {}
    cursor = 0
    for bname in BENCHMARKS:
        items = benchmarks[bname]
        bench_slices[bname] = (cursor, cursor + len(items))
        for item in items:
            all_items.append(item)
            all_prompts.append(render_chat_prompt(tok, item["system_prompt"], item["user_prompt"]))
        cursor += len(items)

    llm = LLM(
        model=eval_model_path,
        dtype="bfloat16",
        gpu_memory_utilization=0.60,
        max_model_len=2048,
        trust_remote_code=False,
    )
    sp_sample = SamplingParams(
        n=EVAL_N_SAMPLES,
        temperature=0.8,
        top_p=0.95,
        max_tokens=EVAL_MAX_NEW_TOKENS,
        seed=eval_seed,
    )
    sp_greedy = SamplingParams(
        n=1,
        temperature=0.0,
        max_tokens=EVAL_MAX_NEW_TOKENS,
        seed=eval_seed,
    )
    sample_outs = llm.generate(all_prompts, sp_sample)
    greedy_outs = llm.generate(all_prompts, sp_greedy)

    sampled_texts: list[list[str]] = [[o.text for o in req.outputs] for req in sample_outs]
    greedy_texts: list[str] = [req.outputs[0].text for req in greedy_outs]

    try:
        llm.llm_engine.engine_core.shutdown()
    except Exception:
        pass
    try:
        from vllm.distributed.parallel_state import destroy_model_parallel

        destroy_model_parallel()
    except Exception:
        pass
    del llm
    gc.collect()
    torch.cuda.empty_cache()

    # Verify all items (parallelize MBPP subprocess checks cleanly)
    with ThreadPoolExecutor(max_workers=8) as pool:
        item_results = list(pool.map(_verify_single_item, all_items, sampled_texts, greedy_texts))

    # Single-forward HF T=1.0 exact H_tok on ID-Math and MATH-500
    id_s, id_e = bench_slices["ID-Math"]
    m5_s, m5_e = bench_slices["MATH-500"]
    id_h_tok = _compute_hf_exact_entropy(
        eval_model_path, tok, all_items[id_s:id_e], greedy_texts[id_s:id_e], torch, F
    )
    m5_h_tok = _compute_hf_exact_entropy(
        eval_model_path, tok, all_items[m5_s:m5_e], greedy_texts[m5_s:m5_e], torch, F
    )

    metrics_by_bench: dict[str, dict[str, Any]] = {}
    for bname in BENCHMARKS:
        s_idx, e_idx = bench_slices[bname]
        rows = item_results[s_idx:e_idx]
        cnt = max(1, len(rows))
        entry: dict[str, Any] = {
            "count": len(rows),
            "pass@1": round(sum(r["pass@1"] for r in rows) / cnt, 6),
            "pass@4": round(sum(r["pass@4"] for r in rows) / cnt, 6),
            "pass@8": round(sum(r["pass@8"] for r in rows) / cnt, 6),
            "greedy_pass@1": round(sum(r["greedy_pass@1"] for r in rows) / cnt, 6),
            "cov@8": round(sum(r["cov@8"] for r in rows) / cnt, 6),
            "mean_clusters": round(sum(r["num_clusters"] for r in rows) / cnt, 6),
            "distinct_4gram_ratio": round(sum(r["distinct_4gram_ratio"] for r in rows) / cnt, 6),
        }
        if bname == "ID-Math":
            entry["H_tok"] = round(id_h_tok, 6)
        elif bname == "MATH-500":
            entry["H_tok"] = round(m5_h_tok, 6)
        metrics_by_bench[bname] = entry

    return metrics_by_bench


@app.function(
    image=image,
    gpu=GPU_TIER,
    volumes={"/hf_cache": hf_cache_vol},
    timeout=3600,
    retries=0,
)
def run_track2_shard(arm: str, seed: int, freeze_sha256: str) -> dict[str, Any]:
    import torch
    import torch.nn.functional as F
    from transformers import AutoModelForCausalLM, AutoTokenizer

    kit = _import_kit()
    _ds_mod = _load_track2_datasets_module()
    load_all_benchmarks = _ds_mod.load_all_benchmarks
    render_chat_prompt = _ds_mod.render_chat_prompt
    from grpo_objectives import ARM_CONFIGS, compute_group_advantages, compute_grpo_microbatch_loss
    from verifiers import extract_reasoning_trace, verify_math_completion

    shard_id = "base_instruct" if arm == "Base_Instruct" else f"{arm}_seed{seed}"
    cache = kit.ShardCache(
        root_dir=Path(SHARD_CACHE_ROOT),
        experiment_id=EXPERIMENT_ID,
        freeze_sha256=freeze_sha256,
        commit_fn=hf_cache_vol.commit,
    )
    cached = cache.load(shard_id)
    if cached is not None:
        cached["cache_hit"] = True
        return cached

    t0 = time.perf_counter()
    gpu_name = torch.cuda.get_device_name(0)
    benchmarks = load_all_benchmarks()
    cfg = ARM_CONFIGS[arm]

    ckpt_dir = Path("/tmp/shard_ckpt")
    if ckpt_dir.exists():
        shutil.rmtree(ckpt_dir, ignore_errors=True)

    train_trajectory: list[dict[str, Any]] = []

    if arm == "Base_Instruct":
        eval_metrics = _run_phase_b_eval(MODEL_ID, benchmarks, seed)
        hf_cache_vol.commit()
    else:
        # Phase A: HF bf16 full-weight GRPO training
        tok = AutoTokenizer.from_pretrained(MODEL_ID)
        if tok.pad_token is None:
            tok.pad_token = tok.eos_token

        model = AutoModelForCausalLM.from_pretrained(MODEL_ID, torch_dtype=torch.bfloat16).to("cuda")
        ref_model = None
        if float(cfg["beta_kl"]) > 0.0:
            ref_model = AutoModelForCausalLM.from_pretrained(MODEL_ID, torch_dtype=torch.bfloat16).to("cuda")
            ref_model.eval()
            for param in ref_model.parameters():
                param.requires_grad_(False)

        opt = torch.optim.AdamW(model.parameters(), lr=LR, weight_decay=0.0)
        train_items = benchmarks["train"]
        pad_id = int(tok.pad_token_id)
        eos_id = int(tok.eos_token_id) if tok.eos_token_id is not None else pad_id

        for step in range(TRAIN_STEPS):
            step_rng = random.Random(seed * 10000 + step)
            batch_items = step_rng.sample(train_items, PROMPTS_PER_STEP)
            rendered_prompts = [
                render_chat_prompt(tok, it["system_prompt"], it["user_prompt"]) for it in batch_items
            ]
            unpadded_prompt_ids = [
                tok(rp, truncation=True, max_length=MAX_PROMPT_LEN, add_special_tokens=False)["input_ids"]
                for rp in rendered_prompts
            ]

            torch.manual_seed(seed * 10000 + step)
            torch.cuda.manual_seed_all(seed * 10000 + step)

            # Rollout generation with eval + KV cache enabled
            model.eval()
            model.gradient_checkpointing_disable()
            model.config.use_cache = True
            tok.padding_side = "left"
            enc = tok(
                rendered_prompts,
                return_tensors="pt",
                padding=True,
                truncation=True,
                max_length=MAX_PROMPT_LEN,
                add_special_tokens=False,
            ).to("cuda")
            in_len = int(enc["input_ids"].shape[1])
            with torch.no_grad():
                gen_out = model.generate(
                    **enc,
                    max_new_tokens=TRAIN_MAX_NEW_TOKENS,
                    do_sample=True,
                    temperature=0.85,
                    top_p=0.95,
                    num_return_sequences=GROUP_SIZE,
                    pad_token_id=pad_id,
                    eos_token_id=eos_id,
                    use_cache=True,
                )

            rollout_full_ids: list[list[int]] = []
            rollout_p_lens: list[int] = []
            rollout_g_lens: list[int] = []
            rollout_texts: list[str] = []
            rollout_rewards: list[float] = []
            rollout_advs: list[float] = []

            for p_idx, item in enumerate(batch_items):
                p_ids = unpadded_prompt_ids[p_idx]
                group_texts: list[str] = []
                group_rewards: list[float] = []
                group_traces: list[str] = []
                for g_idx in range(GROUP_SIZE):
                    row_idx = p_idx * GROUP_SIZE + g_idx
                    raw_gen = gen_out[row_idx, in_len:].tolist()
                    # Keep tokens up to first EOS (inclusive) or strip trailing pads
                    clean_gen: list[int] = []
                    for tid in raw_gen:
                        if tid == pad_id and pad_id != eos_id:
                            break
                        clean_gen.append(int(tid))
                        if tid == eos_id:
                            break
                    if not clean_gen:
                        clean_gen = [eos_id]
                    txt = tok.decode(clean_gen, skip_special_tokens=True)
                    ok = verify_math_completion(txt, item["ground_truth"], is_gsm8k=False)
                    group_texts.append(txt)
                    group_rewards.append(1.0 if ok else 0.0)
                    group_traces.append(extract_reasoning_trace(txt))
                    rollout_full_ids.append(list(p_ids) + clean_gen)
                    rollout_p_lens.append(len(p_ids))
                    rollout_g_lens.append(len(clean_gen))

                advs, _ = compute_group_advantages(
                    group_rewards,
                    group_traces,
                    gamma_div=float(cfg["gamma_div"]),
                )
                rollout_texts.extend(group_texts)
                rollout_rewards.extend(group_rewards)
                rollout_advs.extend(advs)

            # Policy gradient backward with gradient accumulation across all 32 rollouts
            lr_scale = min(1.0, float(step + 1) / float(WARMUP_STEPS))
            for pg in opt.param_groups:
                pg["lr"] = LR * lr_scale

            model.train()
            model.gradient_checkpointing_enable()
            model.config.use_cache = False
            opt.zero_grad(set_to_none=True)

            total_rollouts = len(rollout_full_ids)
            step_pg_sum = 0.0
            step_kl_vals: list[float] = []
            step_ent_vals: list[float] = []
            step_hinge_sum = 0.0

            for mb_start in range(0, total_rollouts, MICRO_BATCH):
                mb_end = min(total_rollouts, mb_start + MICRO_BATCH)
                mb_seqs = rollout_full_ids[mb_start:mb_end]
                mb_plens = rollout_p_lens[mb_start:mb_end]
                mb_glens = rollout_g_lens[mb_start:mb_end]
                mb_advs = rollout_advs[mb_start:mb_end]

                max_seq = max(len(s) for s in mb_seqs)
                padded = [s + [pad_id] * (max_seq - len(s)) for s in mb_seqs]
                attn = [[1] * len(s) + [0] * (max_seq - len(s)) for s in mb_seqs]
                mb_ids = torch.tensor(padded, device="cuda", dtype=torch.long)
                mb_attn = torch.tensor(attn, device="cuda", dtype=torch.long)

                ref_lp_tensor = None
                if ref_model is not None:
                    with torch.no_grad():
                        ref_out = ref_model(input_ids=mb_ids, attention_mask=mb_attn)
                        ref_lp_tensor = torch.zeros(
                            (len(mb_seqs), max_seq - 1),
                            device="cuda",
                            dtype=torch.float32,
                        )
                        for b_i in range(len(mb_seqs)):
                            s_p = mb_plens[b_i] - 1
                            e_p = mb_plens[b_i] + mb_glens[b_i] - 1
                            r_logits = ref_out.logits[b_i, s_p:e_p, :].float()
                            r_targets = mb_ids[b_i, mb_plens[b_i] : mb_plens[b_i] + mb_glens[b_i]]
                            r_lps = F.log_softmax(r_logits, dim=-1)
                            ref_lp_tensor[b_i, s_p:e_p] = r_lps.gather(-1, r_targets.unsqueeze(-1)).squeeze(-1)

                out = model(input_ids=mb_ids, attention_mask=mb_attn)
                loss, mb_stats = compute_grpo_microbatch_loss(
                    torch_mod=torch,
                    f_mod=F,
                    logits=out.logits,
                    input_ids=mb_ids,
                    prompt_lens=mb_plens,
                    gen_lens=mb_glens,
                    advantages=mb_advs,
                    ref_token_logprobs=ref_lp_tensor,
                    beta_kl=float(cfg["beta_kl"]),
                    lambda_h=float(cfg["lambda_h"]),
                    h_min=float(cfg["h_min"]),
                    total_group_batch_size=total_rollouts,
                )
                loss.backward()
                step_pg_sum += mb_stats["pg_loss"]
                step_kl_vals.append(mb_stats["kl_mean"])
                step_ent_vals.append(mb_stats["entropy_mean"])
                step_hinge_sum += mb_stats["hinge_loss"]

            torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
            opt.step()

            if step % 10 == 0 or step == TRAIN_STEPS - 1:
                train_trajectory.append({
                    "step": step,
                    "reward_mean": round(sum(rollout_rewards) / max(1, len(rollout_rewards)), 4),
                    "entropy_mean": round(sum(step_ent_vals) / max(1, len(step_ent_vals)), 4),
                    "kl_mean": round(sum(step_kl_vals) / max(1, len(step_kl_vals)), 4),
                    "pg_loss": round(step_pg_sum, 6),
                    "hinge_loss": round(step_hinge_sum, 6),
                })

        # Save checkpoint and free all training VRAM before Phase B vLLM
        ckpt_dir.mkdir(parents=True, exist_ok=True)
        model.save_pretrained(str(ckpt_dir))
        tok.save_pretrained(str(ckpt_dir))
        del model, ref_model, opt
        gc.collect()
        torch.cuda.empty_cache()

        eval_metrics = _run_phase_b_eval(str(ckpt_dir), benchmarks, seed)
        shutil.rmtree(ckpt_dir, ignore_errors=True)
        hf_cache_vol.commit()

    wall_s = round(time.perf_counter() - t0, 2)
    payload = kit.sanitize_pure_json({
        "shard_id": shard_id,
        "arm": arm,
        "seed": seed,
        "model_id": MODEL_ID,
        "gpu": gpu_name,
        "inner_gpu_wall_clock_seconds": wall_s,
        "train_steps": 0 if arm == "Base_Instruct" else TRAIN_STEPS,
        "train_trajectory": train_trajectory,
        "benchmarks": eval_metrics,
        "cache_hit": False,
    })
    cache.save(shard_id, payload)
    return payload


def _build_freeze_metadata() -> dict[str, Any]:
    return {
        "experiment_id": EXPERIMENT_ID,
        "model_id": MODEL_ID,
        "gpu_tier": GPU_TIER,
        "budget_max_usd": BUDGET_MAX_USD,
        "seeds": list(SEEDS),
        "arms": ["Base_Instruct", *TRAINABLE_ARMS],
        "frozen_at_utc": datetime.now(timezone.utc).isoformat(),
    }


def cmd_freeze() -> None:
    kit = _import_kit()
    lock = kit.FreezeLock(HERE, freeze_filename=FREEZE_FILENAME)
    spec = lock.write(FROZEN_FILES, metadata=_build_freeze_metadata())
    digest = lock.freeze_sha256()
    print(json.dumps({"status": "FROZEN", "freeze_sha256": digest, "files": list(spec["file_sha256"].keys())}, indent=2))


def cmd_verify_freeze() -> None:
    kit = _import_kit()
    lock = kit.FreezeLock(HERE, freeze_filename=FREEZE_FILENAME)
    spec = lock.verify()
    digest = lock.freeze_sha256()
    print(json.dumps({"status": "FREEZE_OK", "freeze_sha256": digest, "schema": spec["schema"]}, indent=2))


def _aggregate_arm_means(
    arm_by_seed: dict[str, dict[int, dict[str, dict[str, Any]]]],
) -> dict[str, dict[str, dict[str, Any]]]:
    means: dict[str, dict[str, dict[str, Any]]] = {}
    for arm in TRAINABLE_ARMS:
        means[arm] = {}
        for bname in BENCHMARKS:
            rows = [arm_by_seed[arm][s][bname] for s in SEEDS]
            keys = ("pass@1", "pass@4", "pass@8", "greedy_pass@1", "cov@8", "mean_clusters", "distinct_4gram_ratio")
            entry: dict[str, Any] = {
                k: round(sum(float(r[k]) for r in rows) / len(rows), 6)
                for k in keys
            }
            if "H_tok" in rows[0]:
                entry["H_tok"] = round(sum(float(r["H_tok"]) for r in rows) / len(rows), 6)
            means[arm][bname] = entry
    return means


def cmd_heldout(*, in_modal_entrypoint: bool = False) -> None:
    kit = _import_kit()
    _ensure_track2_pkg_path()
    from grpo_objectives import evaluate_track2_gates

    lock = kit.FreezeLock(HERE, freeze_filename=FREEZE_FILENAME)
    freeze_sha = lock.freeze_sha256()

    guard = kit.BudgetGuard(max_usd=BUDGET_MAX_USD)
    shard_jobs: list[tuple[str, int, float]] = [("Base_Instruct", SEEDS[0], 360.0)]
    for arm in TRAINABLE_ARMS:
        for seed in SEEDS:
            shard_jobs.append((arm, seed, 960.0))

    for arm, seed, est_s in shard_jobs:
        label = "base_instruct" if arm == "Base_Instruct" else f"{arm}_seed{seed}"
        guard.check_before_launch(GPU_TIER, est_s, label=label)

    starmap_args = [(arm, seed, freeze_sha) for arm, seed, _ in shard_jobs]
    if in_modal_entrypoint:
        shard_results = list(run_track2_shard.starmap(starmap_args))
    else:
        with modal.enable_output():
            with app.run():
                shard_results = list(run_track2_shard.starmap(starmap_args))

    for res in shard_results:
        guard.record_spend(
            GPU_TIER,
            float(res["inner_gpu_wall_clock_seconds"]),
            label=str(res["shard_id"]),
        )

    base_res = next(r for r in shard_results if r["arm"] == "Base_Instruct")
    arm_by_seed: dict[str, dict[int, dict[str, dict[str, Any]]]] = {arm: {} for arm in TRAINABLE_ARMS}
    for res in shard_results:
        if res["arm"] != "Base_Instruct":
            arm_by_seed[res["arm"]][int(res["seed"])] = res["benchmarks"]

    arm_means = _aggregate_arm_means(arm_by_seed)
    gates = evaluate_track2_gates(
        base_metrics=base_res["benchmarks"],
        arm_means=arm_means,
        arm_by_seed=arm_by_seed,
        seeds=SEEDS,
    )

    total_gpu_seconds = round(sum(float(r["inner_gpu_wall_clock_seconds"]) for r in shard_results), 2)
    report = kit.sanitize_pure_json({
        "experiment_id": EXPERIMENT_ID,
        "model_id": MODEL_ID,
        "freeze_sha256": freeze_sha,
        "seeds": list(SEEDS),
        "firewalls": {
            "model_world": kit.OVERALL_CERTIFICATION,
            "is_ought": kit.NORMATIVE_BOUNDARY,
        },
        "budget_summary": {
            "max_usd": BUDGET_MAX_USD,
            "total_usd": guard.spent_usd,
            "total_inner_gpu_wall_clock_seconds": total_gpu_seconds,
            "gpu_tier": GPU_TIER,
            "ledger": guard.ledger,
        },
        "base_instruct": base_res["benchmarks"],
        "arm_means": arm_means,
        "arm_by_seed": arm_by_seed,
        "shards": shard_results,
        "gates": gates,
    })

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    out_path = RESULTS_DIR / "track2_gpu_report.json"
    kit.atomic_write_text(out_path, json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({
        "status": "COMPLETED",
        "report_path": str(out_path),
        "total_usd": guard.spent_usd,
        "verdicts": {k: v["verdict"] for k, v in gates.items()},
    }, indent=2))


@app.local_entrypoint()
def main(mode: str = "verify-freeze") -> None:
    if mode == "freeze":
        cmd_freeze()
    elif mode == "verify-freeze":
        cmd_verify_freeze()
    elif mode == "heldout":
        cmd_heldout(in_modal_entrypoint=True)
    else:
        raise ValueError(f"Unsupported mode {mode!r}; expected 'freeze', 'verify-freeze', or 'heldout'")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Track 2 RLVR Anti-Self-Locking Modal Runner")
    parser.add_argument("--mode", choices=("freeze", "verify-freeze", "heldout"), default="verify-freeze")
    cli_args = parser.parse_args()
    if cli_args.mode == "freeze":
        cmd_freeze()
    elif cli_args.mode == "verify-freeze":
        cmd_verify_freeze()
    else:
        cmd_heldout(in_modal_entrypoint=False)
