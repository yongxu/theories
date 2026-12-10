"""Modal Cloud GPU Runner for Track 2 v2: Anti-Self-Locking RLVR on Non-Instruct Base Checkpoint.

Executes `1 Base_Model` + `6 (arm, seed)` shards across (`Standard_GRPO`, `AntiSelfLocking_GRPO`)
× seeds `(101, 202, 303)` on `Qwen/Qwen2.5-1.5B` (`A100-80GB`, `retries=0`, `ShardCache`,
`BudgetGuard(max_usd=11.00)`).
All code is `-B -O`-safe (zero bare `assert` statements).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import gc
import json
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
EXPERIMENT_ID = "track2_rlvr_anti_self_locking_v2"
MODEL_ID = "Qwen/Qwen2.5-1.5B"
GPU_TIER = "A100-80GB"
BUDGET_MAX_USD = 11.00

TRAINABLE_ARMS: tuple[str, ...] = ("Standard_GRPO", "AntiSelfLocking_GRPO")
SEEDS: tuple[int, ...] = (101, 202, 303)
BENCHMARKS: tuple[str, ...] = ("ID-Math", "MATH-500", "GSM8K", "MBPP-Sanitized")

TRAIN_STEPS = 100
PROMPTS_PER_STEP = 4
GROUP_SIZE = 8
MICRO_BATCH = 4
LR = 6e-6
WARMUP_STEPS = 5
MAX_PROMPT_LEN = 384
TRAIN_MAX_NEW_TOKENS = 320
EVAL_MAX_NEW_TOKENS = 448
EVAL_N_SAMPLES = 16
SHARD_CACHE_ROOT = "/hf_cache/track2_v2_shards"

FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "t2v2_datasets.py",
    "verifiers.py",
    "grpo_objectives_v2.py",
    "modal_track2_v2.py",
)

app = modal.App("track2-v2-rlvr-anti-self-locking")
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
    .env({
        "HF_HOME": "/hf_cache",
        "PYTHONDONTWRITEBYTECODE": "1",
        "VLLM_WORKER_MULTIPROC_METHOD": "spawn",
        "TOKENIZERS_PARALLELISM": "false",
    })
)
if (RTP_DIR / "real_trace_pipeline").is_dir():
    image = image.add_local_dir(str(RTP_DIR / "real_trace_pipeline"), remote_path="/root/real_trace_pipeline")
for _mod_name in ("t2v2_datasets.py", "verifiers.py", "grpo_objectives_v2.py"):
    _local_mod = HERE / _mod_name
    if _local_mod.is_file():
        image = image.add_local_file(str(_local_mod), remote_path=f"/root/track2_v2_pkg/{_mod_name}")


def _import_kit() -> Any:
    if (RTP_DIR / "real_trace_pipeline").is_dir() and str(RTP_DIR) not in sys.path:
        sys.path.insert(0, str(RTP_DIR))
    elif "/root" not in sys.path:
        sys.path.insert(0, "/root")
    from real_trace_pipeline import modal_runner_kit as kit  # noqa: E402

    return kit


def _ensure_pkg_path() -> None:
    if (HERE / "verifiers.py").is_file() and str(HERE) not in sys.path:
        sys.path.insert(0, str(HERE))
    elif Path("/root/track2_v2_pkg").is_dir() and "/root/track2_v2_pkg" not in sys.path:
        sys.path.insert(0, "/root/track2_v2_pkg")


def _verify_single_item(item: dict[str, Any], sampled: list[str], greedy: str) -> dict[str, Any]:
    _ensure_pkg_path()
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

    _ensure_pkg_path()
    import t2v2_datasets as ds_mod  # type: ignore[import-not-found]

    mdl = AutoModelForCausalLM.from_pretrained(model_path, torch_dtype=torch_mod.bfloat16).to("cuda")
    mdl.eval()

    full_ids_list: list[list[int]] = []
    prompt_lens: list[int] = []
    gen_lens: list[int] = []

    eos_id = tok.eos_token_id if tok.eos_token_id is not None else tok.pad_token_id
    for item, g_txt in zip(items, greedy_texts):
        rendered = ds_mod.render_base_prompt(item)
        p_ids = tok(rendered, truncation=True, max_length=MAX_PROMPT_LEN, add_special_tokens=False)["input_ids"]
        g_ids = tok(g_txt or "0", truncation=True, max_length=EVAL_MAX_NEW_TOKENS, add_special_tokens=False)["input_ids"]
        if not g_ids:
            g_ids = [int(eos_id)]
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
    return sum(ent_vals) / len(ent_vals) if ent_vals else 0.0


def _run_phase_b_eval(
    eval_model_path: str,
    benchmarks: dict[str, list[dict[str, Any]]],
    eval_seed: int,
) -> dict[str, Any]:
    import torch
    import torch.nn.functional as F
    from transformers import AutoTokenizer
    from vllm import LLM, SamplingParams

    _ensure_pkg_path()
    import t2v2_datasets as ds_mod  # type: ignore[import-not-found]

    tok = AutoTokenizer.from_pretrained(eval_model_path)
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token

    all_items: list[dict[str, Any]] = []
    math_prompts: list[str] = []
    code_prompts: list[str] = []
    math_indices: list[int] = []
    code_indices: list[int] = []
    bench_slices: dict[str, tuple[int, int]] = {}
    cursor = 0
    for bname in BENCHMARKS:
        items = benchmarks[bname]
        bench_slices[bname] = (cursor, cursor + len(items))
        for item in items:
            idx = len(all_items)
            all_items.append(item)
            pr = ds_mod.render_base_prompt(item)
            if item["task_type"] == "code":
                code_indices.append(idx)
                code_prompts.append(pr)
            else:
                math_indices.append(idx)
                math_prompts.append(pr)
        cursor += len(items)

    llm = LLM(
        model=eval_model_path,
        dtype="bfloat16",
        gpu_memory_utilization=0.60,
        max_model_len=1536,
        trust_remote_code=False,
    )
    sp_m_sample = SamplingParams(
        n=EVAL_N_SAMPLES, temperature=0.8, top_p=0.95, max_tokens=EVAL_MAX_NEW_TOKENS, seed=eval_seed,
        stop=list(ds_mod.MATH_STOP_SEQUENCES),
    )
    sp_m_greedy = SamplingParams(
        n=1, temperature=0.0, max_tokens=EVAL_MAX_NEW_TOKENS, seed=eval_seed,
        stop=list(ds_mod.MATH_STOP_SEQUENCES),
    )
    sp_c_sample = SamplingParams(
        n=EVAL_N_SAMPLES, temperature=0.8, top_p=0.95, max_tokens=EVAL_MAX_NEW_TOKENS, seed=eval_seed,
        stop=list(ds_mod.CODE_STOP_SEQUENCES),
    )
    sp_c_greedy = SamplingParams(
        n=1, temperature=0.0, max_tokens=EVAL_MAX_NEW_TOKENS, seed=eval_seed,
        stop=list(ds_mod.CODE_STOP_SEQUENCES),
    )

    m_samp = llm.generate(math_prompts, sp_m_sample)
    m_gree = llm.generate(math_prompts, sp_m_greedy)
    c_samp = llm.generate(code_prompts, sp_c_sample)
    c_gree = llm.generate(code_prompts, sp_c_greedy)

    sampled_texts: list[list[str]] = [[] for _ in all_items]
    greedy_texts: list[str] = [""] * len(all_items)

    for idx, req_s, req_g in zip(math_indices, m_samp, m_gree):
        sampled_texts[idx] = [ds_mod.truncate_at_stops(o.text, ds_mod.MATH_STOP_SEQUENCES) for o in req_s.outputs]
        greedy_texts[idx] = ds_mod.truncate_at_stops(req_g.outputs[0].text, ds_mod.MATH_STOP_SEQUENCES)
    for idx, req_s, req_g in zip(code_indices, c_samp, c_gree):
        sampled_texts[idx] = [ds_mod.truncate_at_stops(o.text, ds_mod.CODE_STOP_SEQUENCES) for o in req_s.outputs]
        greedy_texts[idx] = ds_mod.truncate_at_stops(req_g.outputs[0].text, ds_mod.CODE_STOP_SEQUENCES)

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

    with ThreadPoolExecutor(max_workers=8) as pool:
        item_results = list(pool.map(_verify_single_item, all_items, sampled_texts, greedy_texts))

    id_s, id_e = bench_slices["ID-Math"]
    m5_s, m5_e = bench_slices["MATH-500"]
    id_h_tok = _compute_hf_exact_entropy(eval_model_path, tok, all_items[id_s:id_e], greedy_texts[id_s:id_e], torch, F)
    m5_h_tok = _compute_hf_exact_entropy(eval_model_path, tok, all_items[m5_s:m5_e], greedy_texts[m5_s:m5_e], torch, F)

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
def run_track2_v2_shard(arm: str, seed: int, freeze_sha: str) -> dict[str, Any]:
    import torch
    import torch.nn.functional as F
    from transformers import AutoModelForCausalLM, AutoTokenizer

    kit = _import_kit()
    _ensure_pkg_path()
    import t2v2_datasets as ds_mod  # type: ignore[import-not-found]
    from grpo_objectives_v2 import ARM_CONFIGS, compute_group_advantages, compute_grpo_microbatch_loss  # type: ignore[import-not-found]
    from verifiers import extract_reasoning_trace, verify_math_completion  # type: ignore[import-not-found]

    shard_id = "base_model" if arm == "Base_Model" else f"{arm}_seed{seed}"
    cache = kit.ShardCache(
        root_dir=Path(SHARD_CACHE_ROOT),
        experiment_id=EXPERIMENT_ID,
        freeze_sha256=freeze_sha,
        commit_fn=hf_cache_vol.commit,
    )
    cached = cache.load(shard_id)
    if cached is not None:
        cached["cache_hit"] = True
        return cached

    t0 = time.perf_counter()
    gpu_name = torch.cuda.get_device_name(0)
    benchmarks = ds_mod.load_all_benchmarks()
    cfg = ARM_CONFIGS[arm]

    ckpt_dir = Path("/tmp/shard_v2_ckpt")
    shutil.rmtree(ckpt_dir, ignore_errors=True)
    train_trajectory: list[dict[str, Any]] = []

    if arm == "Base_Model":
        eval_metrics = _run_phase_b_eval(MODEL_ID, benchmarks, seed)
        hf_cache_vol.commit()
    else:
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
            rendered_prompts = [ds_mod.render_base_prompt(it) for it in batch_items]
            unpadded_prompt_ids = [
                tok(rp, truncation=True, max_length=MAX_PROMPT_LEN, add_special_tokens=False)["input_ids"]
                for rp in rendered_prompts
            ]

            torch.manual_seed(seed * 10000 + step)
            torch.cuda.manual_seed_all(seed * 10000 + step)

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
            rollout_rewards: list[float] = []
            rollout_advs: list[float] = []

            for p_idx, item in enumerate(batch_items):
                p_ids = unpadded_prompt_ids[p_idx]
                group_rewards: list[float] = []
                group_traces: list[str] = []
                for g_idx in range(GROUP_SIZE):
                    row_idx = p_idx * GROUP_SIZE + g_idx
                    raw_gen = gen_out[row_idx, in_len:].tolist()
                    clean_gen: list[int] = []
                    for tid in raw_gen:
                        if tid == pad_id and pad_id != eos_id:
                            break
                        clean_gen.append(int(tid))
                        if tid == eos_id:
                            break
                    if not clean_gen:
                        clean_gen = [eos_id]
                    txt = ds_mod.truncate_at_stops(
                        tok.decode(clean_gen, skip_special_tokens=True), ds_mod.MATH_STOP_SEQUENCES
                    )
                    ok = verify_math_completion(txt, item["ground_truth"], is_gsm8k=False)
                    group_rewards.append(1.0 if ok else 0.0)
                    group_traces.append(extract_reasoning_trace(txt))
                    rollout_full_ids.append(list(p_ids) + clean_gen)
                    rollout_p_lens.append(len(p_ids))
                    rollout_g_lens.append(len(clean_gen))

                advs, _ = compute_group_advantages(group_rewards, group_traces, gamma_div=float(cfg["gamma_div"]))
                rollout_rewards.extend(group_rewards)
                rollout_advs.extend(advs)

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
                        ref_lp_tensor = torch.zeros((len(mb_seqs), max_seq - 1), device="cuda", dtype=torch.float32)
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
        "train_steps": 0 if arm == "Base_Model" else TRAIN_STEPS,
        "train_trajectory": train_trajectory,
        "benchmarks": eval_metrics,
        "cache_hit": False,
    })
    cache.save(shard_id, payload)
    print(f"DONE {shard_id}: wall={wall_s}s", flush=True)
    return payload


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


def _render_results_md(rep: dict[str, Any]) -> str:
    gates = rep["gates"]
    verdicts = {k: v["verdict"] for k, v in gates.items()}
    n_pass = sum(1 for v in verdicts.values() if v == "PASS")
    n_def = len(verdicts) - n_pass
    base = rep["base_model"]
    means = rep["arm_means"]

    lines = [
        "# Track 2 v2 Results — Anti-Self-Locking RLVR on Non-Instruct Base Checkpoint (`Qwen/Qwen2.5-1.5B`)",
        "",
        f"- **Generated (UTC):** `{rep['generated_utc']}`",
        f"- **Freeze Spec SHA-256:** `{rep['freeze_sha256']}`",
        f"- **Modal GPU Cost:** `\\${rep['budget_summary']['total_usd']:.4f} USD` (cap `\\${rep['budget_summary']['max_usd']:.2f} USD`, `7` shards on `NVIDIA A100-80GB`, `Qwen/Qwen2.5-1.5B`)",
        f"- **Firewalls:** `验 ⊭ {rep['overall_certification']}` · `独 ⊭ {rep['normative_boundary']}`",
        f"- **Scoreboard:** **`{n_pass} / {len(verdicts)} PASS, {n_def} / {len(verdicts)} DEFEATED`**",
        "",
        "## Pre-Registered Gate Verdicts (Verbatim)",
        "",
        "| Gate ID | Threshold | Observed | Verdict |",
        "| --- | --- | --- | --- |",
    ]
    for gk, gd in gates.items():
        lines.append(f"| `{gk}` | `{gd['threshold']}` | `{gd['observed']}` | **{gd['verdict']}** |")

    lines += [
        "",
        "## Benchmark Means (`Base_Model` & 3-Seed `101 / 202 / 303` Arm Means)",
        "",
        "| Arm | Benchmark | `pass@1` | `pass@4` | `pass@8` | `greedy@1` | `cov@8` | `distinct_4gram` | `H_tok` |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for bname in BENCHMARKS:
        b_row = base[bname]
        h_s = f"`{b_row['H_tok']:.4f}`" if "H_tok" in b_row else "—"
        lines.append(
            f"| `Base_Model` | `{bname}` | `{b_row['pass@1']:.4f}` | `{b_row['pass@4']:.4f}` | `{b_row['pass@8']:.4f}` | `{b_row['greedy_pass@1']:.4f}` | `{b_row['cov@8']:.4f}` | `{b_row['distinct_4gram_ratio']:.4f}` | {h_s} |"
        )
        for arm in TRAINABLE_ARMS:
            ar = means[arm][bname]
            ha_s = f"`{ar['H_tok']:.4f}`" if "H_tok" in ar else "—"
            lines.append(
                f"| `{arm}` | `{bname}` | `{ar['pass@1']:.4f}` | `{ar['pass@4']:.4f}` | `{ar['pass@8']:.4f}` | `{ar['greedy_pass@1']:.4f}` | `{ar['cov@8']:.4f}` | `{ar['distinct_4gram_ratio']:.4f}` | {ha_s} |"
            )

    lines += [
        "",
        "## `daoli` Trajectory Audit (`betting_kt`, Pure Stdlib)",
        "",
        f"- `overall_certification`: `{rep['daoli_audit']['overall_certification']}`",
        f"- `bucket_counts`: `{rep['daoli_audit']['bucket_counts']}`",
        f"- `eprocess`: `{rep['daoli_audit']['eprocess_results']}`",
    ]
    return "\n".join(lines) + "\n"


def _cmd_freeze() -> int:
    kit = _import_kit()
    lock = kit.FreezeLock(HERE, freeze_filename=FREEZE_FILENAME)
    spec = lock.write(
        FROZEN_FILES,
        metadata={
            "experiment_id": EXPERIMENT_ID,
            "model_id": MODEL_ID,
            "gpu_tier": GPU_TIER,
            "budget_max_usd": BUDGET_MAX_USD,
            "seeds": list(SEEDS),
            "arms": ["Base_Model", *TRAINABLE_ARMS],
            "frozen_at_utc": datetime.now(timezone.utc).isoformat(),
        },
    )
    print(json.dumps({"status": "FROZEN", "freeze_sha256": lock.freeze_sha256(), "files": list(spec["file_sha256"].keys())}, indent=2))
    return 0


def _cmd_heldout(*, in_modal_entrypoint: bool = False) -> int:
    kit = _import_kit()
    _ensure_pkg_path()
    from grpo_objectives_v2 import evaluate_track2_v2_gates, run_daoli_audit  # type: ignore[import-not-found]

    lock = kit.FreezeLock(HERE, freeze_filename=FREEZE_FILENAME)
    lock.verify()
    freeze_sha = lock.freeze_sha256()

    guard = kit.BudgetGuard(max_usd=BUDGET_MAX_USD)
    shard_jobs: list[tuple[str, int, float]] = [("Base_Model", SEEDS[0], 360.0)]
    for arm in TRAINABLE_ARMS:
        for seed in SEEDS:
            shard_jobs.append((arm, seed, 1400.0))

    for arm, seed, est_s in shard_jobs:
        label = "base_model" if arm == "Base_Model" else f"{arm}_seed{seed}"
        guard.check_before_launch(GPU_TIER, est_s, label=label)

    starmap_args = [(arm, seed, freeze_sha) for arm, seed, _ in shard_jobs]
    if in_modal_entrypoint:
        shard_results = list(run_track2_v2_shard.starmap(starmap_args))
    else:
        with modal.enable_output():
            with app.run():
                shard_results = list(run_track2_v2_shard.starmap(starmap_args))

    for res in shard_results:
        guard.record_spend(GPU_TIER, float(res["inner_gpu_wall_clock_seconds"]), label=str(res["shard_id"]))

    base_res = next(r for r in shard_results if r["arm"] == "Base_Model")
    arm_by_seed: dict[str, dict[int, dict[str, dict[str, Any]]]] = {arm: {} for arm in TRAINABLE_ARMS}
    for res in shard_results:
        if res["arm"] != "Base_Model":
            arm_by_seed[res["arm"]][int(res["seed"])] = res["benchmarks"]

    arm_means = _aggregate_arm_means(arm_by_seed)
    gates = evaluate_track2_v2_gates(
        base_metrics=base_res["benchmarks"],
        arm_means=arm_means,
        arm_by_seed=arm_by_seed,
        seeds=SEEDS,
    )
    verdicts = {k: v["verdict"] for k, v in gates.items()}
    n_pass = sum(1 for v in verdicts.values() if v == "PASS")
    n_def = len(verdicts) - n_pass
    daoli_audit = run_daoli_audit(verdicts, freeze_sha)

    report = kit.sanitize_pure_json({
        "schema": "track2-v2-rlvr-report-v1",
        "trial_id": "TRACK2-V2",
        "experiment_id": EXPERIMENT_ID,
        "model_id": MODEL_ID,
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "freeze_sha256": freeze_sha,
        "seeds": list(SEEDS),
        "overall_certification": kit.OVERALL_CERTIFICATION,
        "normative_boundary": kit.NORMATIVE_BOUNDARY,
        "budget_summary": {
            "max_usd": BUDGET_MAX_USD,
            "total_usd": guard.spent_usd,
            "remaining_usd": guard.remaining_usd(),
            "gpu_tier": GPU_TIER,
            "ledger": guard.ledger,
        },
        "base_model": base_res["benchmarks"],
        "arm_means": arm_means,
        "arm_by_seed": arm_by_seed,
        "shards": shard_results,
        "gates": gates,
        "verdicts": verdicts,
        "daoli_audit": daoli_audit,
    })

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    report_path = RESULTS_DIR / "track2_v2_report.json"
    kit.atomic_write_text(report_path, json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    if report_path.stat().st_size > 500 * 1024:
        raise ValueError(f"Report exceeds 500KB: {report_path.stat().st_size}")
    kit.atomic_write_text(
        RESULTS_DIR / "daoli_trajectory_ledger.json",
        json.dumps(daoli_audit, indent=2, ensure_ascii=False) + "\n",
    )
    kit.atomic_write_text(HERE / "RESULTS.md", _render_results_md(report))

    tests_entry = {
        "id": "rlvr-anti-self-locking-v2",
        "trial_id": "TRACK2-V2",
        "title": "Anti-Self-Locking GRPO vs Standard GRPO on non-instruct base Qwen2.5-1.5B (3 seeds)",
        "target_bucket": "llm",
        "outcome_class": "Passed" if n_def == 0 else ("Failed" if n_pass == 0 else "Mixed"),
        "verdict_summary": f"{n_pass}/{len(verdicts)} PASS, {n_def}/{len(verdicts)} DEFEATED",
        "gates": verdicts,
        "gpu_cost_usd": guard.spent_usd,
        "base_id_h_tok": base_res["benchmarks"]["ID-Math"]["H_tok"],
        "base_id_pass1": base_res["benchmarks"]["ID-Math"]["pass@1"],
        "std_id_h_tok": arm_means["Standard_GRPO"]["ID-Math"]["H_tok"],
        "std_id_pass1": arm_means["Standard_GRPO"]["ID-Math"]["pass@1"],
        "anti_id_h_tok": arm_means["AntiSelfLocking_GRPO"]["ID-Math"]["H_tok"],
        "anti_id_pass1": arm_means["AntiSelfLocking_GRPO"]["ID-Math"]["pass@1"],
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
    }
    kit.atomic_write_text(HERE / "TESTS_ENTRY.json", json.dumps(tests_entry, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"ok": True, "scoreboard": tests_entry["verdict_summary"], "total_usd": guard.spent_usd, "verdicts": verdicts}, ensure_ascii=False))
    return 0


@app.local_entrypoint()
def main(mode: str = "heldout") -> None:
    if mode == "freeze":
        _cmd_freeze()
    elif mode == "heldout":
        _cmd_heldout(in_modal_entrypoint=True)
    else:
        raise ValueError(f"Unsupported mode {mode!r}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["freeze", "heldout"], required=True)
    args = ap.parse_args()
    if args.mode == "freeze":
        raise SystemExit(_cmd_freeze())
    raise SystemExit(_cmd_heldout(in_modal_entrypoint=False))
