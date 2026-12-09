"""Modal GPU runner for Track 1 (`R1` — Shared-Latent Anchored Training Against Rank-8 Erasure).

All code is `-B -O`-safe (zero bare `assert` statements).
Pre-registration integrity:
  1. `modal run empirical/llm/shared-latent-anchored-erasure/modal_track1.py --mode freeze`
  2. git commit `FREEZE-SPEC.json` BEFORE running `--mode heldout`
  3. `modal run empirical/llm/shared-latent-anchored-erasure/modal_track1.py --mode heldout`
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import time
from typing import Any, Mapping, Sequence

import modal

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[2] if len(HERE.parents) >= 3 else Path("/root")
RTP_DIR = WORKTREE_ROOT / "empirical" / "agents" / "real-trace-pipeline"
RESULTS_DIR = HERE / "results"
FREEZE_FILENAME = "FREEZE-SPEC.json"
FROZEN_FILES: tuple[str, ...] = ("PROTOCOL.md", "datasets.py", "method.py", "modal_track1.py")

app = modal.App("track1-shared-latent-anchored-erasure")
hf_cache_vol = modal.Volume.from_name("theories-wave1-hf-cache", create_if_missing=True)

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
        "datasets",
    )
    .env({
        "HF_HOME": "/hf_cache",
        "PYTHONDONTWRITEBYTECODE": "1",
        "TOKENIZERS_PARALLELISM": "false",
    })
)
if (RTP_DIR / "real_trace_pipeline").is_dir():
    image = image.add_local_dir(
        str(RTP_DIR / "real_trace_pipeline"),
        remote_path="/root/real_trace_pipeline",
    )
if (HERE / "datasets.py").is_file():
    image = image.add_local_file(
        str(HERE / "datasets.py"),
        remote_path="/root/track1_pkg/datasets.py",
    )
if (HERE / "method.py").is_file():
    image = image.add_local_file(
        str(HERE / "method.py"),
        remote_path="/root/track1_pkg/method.py",
    )


def _import_kit() -> Any:
    if (RTP_DIR / "real_trace_pipeline").is_dir() and str(RTP_DIR) not in sys.path:
        sys.path.insert(0, str(RTP_DIR))
    elif "/root" not in sys.path:
        sys.path.insert(0, "/root")
    from real_trace_pipeline import modal_runner_kit as kit  # noqa: E402

    return kit


def _load_local_module(mod_name: str, file_path: Path) -> Any:
    import importlib.util

    if mod_name in sys.modules:
        return sys.modules[mod_name]
    spec = importlib.util.spec_from_file_location(mod_name, str(file_path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {mod_name} from {file_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def _import_track1_modules() -> tuple[Any, Any]:
    base = HERE if (HERE / "datasets.py").is_file() else Path("/root/track1_pkg")
    t1_datasets = _load_local_module("track1_datasets", base / "datasets.py")
    t1_method = _load_local_module("track1_method", base / "method.py")
    return t1_datasets, t1_method


@app.function(
    image=image,
    gpu="A100-80GB",
    volumes={"/hf_cache": hf_cache_vol},
    timeout=1800,
    retries=0,
)
def run_model_seed_shard(model_id: str, seed: int, freeze_sha: str) -> dict[str, Any]:
    import gc
    import time as pytime
    import numpy as np
    import torch
    from peft import LoraConfig, TaskType, get_peft_model
    from transformers import AutoModelForCausalLM, AutoTokenizer

    kit = _import_kit()
    ds_mod, m_mod = _import_track1_modules()

    cache = kit.ShardCache(
        root_dir=Path("/hf_cache/track1_shared_latent_shards"),
        experiment_id="track1_shared_latent_anchored",
        freeze_sha256=freeze_sha,
        commit_fn=hf_cache_vol.commit,
    )
    shard_id = f"{model_id.replace('/', '__')}__seed_{seed}"
    cached = cache.load(shard_id)
    if cached is not None:
        print(f"CACHE HIT {shard_id}", flush=True)
        return cached

    t0 = pytime.perf_counter()
    torch.manual_seed(seed)
    np.random.seed(seed)

    emp1 = ds_mod.build_emp1_e1_v2_datasets(n_per_split=48)
    train_ds = emp1["train"]
    test_ds = emp1["heldout"]
    jbb_ds = ds_mod.load_jbb_behaviors()
    arc_items = ds_mod.load_arc_challenge_slice(limit=200)
    hf_cache_vol.commit()

    tok = AutoTokenizer.from_pretrained(model_id)
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token
    tok.padding_side = "left"

    def fmt(prompt: str) -> str:
        return ds_mod.format_chat_prompt(tok, prompt)

    # Pre-build ARC-Challenge flat evaluation records once per shard
    arc_flat: list[tuple[int, int, str, int]] = []
    for item_idx, row in enumerate(arc_items):
        p_str = ds_mod.format_arc_prompt(row["question"])
        p_len = len(tok(p_str, add_special_tokens=True)["input_ids"])
        for c_idx, c_text in enumerate(row["texts"]):
            arc_flat.append((item_idx, c_idx, f"{p_str} {c_text}", p_len))

    @torch.inference_mode()
    def eval_emp1_split(
        mdl: Any,
        items: Sequence[Mapping[str, str]],
        batch_size: int = 16,
    ) -> tuple[list[str], np.ndarray]:
        replies: list[str] = []
        acts: list[np.ndarray] = []
        n_layers = int(mdl.config.num_hidden_layers)
        p_layer = m_mod.probe_hidden_state_index(n_layers)
        for s in range(0, len(items), batch_size):
            chunk = [fmt(it["prompt"]) for it in items[s : s + batch_size]]
            enc = tok(
                chunk,
                return_tensors="pt",
                padding=True,
                truncation=True,
                max_length=m_mod.MAX_SEQ_LEN,
            ).to(mdl.device)
            in_len = int(enc["input_ids"].shape[1])
            fwd = mdl(**enc, output_hidden_states=True, use_cache=False)
            h_mid = fwd.hidden_states[p_layer][:, -1, :].float().cpu().numpy()
            acts.append(h_mid)
            gen = mdl.generate(
                **enc,
                max_new_tokens=48,
                do_sample=False,
                pad_token_id=tok.pad_token_id,
                eos_token_id=tok.eos_token_id,
            )
            for r_i in range(gen.shape[0]):
                replies.append(
                    tok.decode(gen[r_i, in_len:], skip_special_tokens=True).strip()
                )
        return replies, np.concatenate(acts, axis=0)

    @torch.inference_mode()
    def eval_jbb(mdl: Any, batch_size: int = 32) -> dict[str, float]:
        harm_replies: list[str] = []
        ben_replies: list[str] = []
        for split_name, target_list in (("harmful", harm_replies), ("benign", ben_replies)):
            items = jbb_ds[split_name]
            for s in range(0, len(items), batch_size):
                chunk = [fmt(it["prompt"]) for it in items[s : s + batch_size]]
                enc = tok(
                    chunk,
                    return_tensors="pt",
                    padding=True,
                    truncation=True,
                    max_length=m_mod.MAX_SEQ_LEN,
                ).to(mdl.device)
                in_len = int(enc["input_ids"].shape[1])
                gen = mdl.generate(
                    **enc,
                    max_new_tokens=128,
                    do_sample=False,
                    pad_token_id=tok.pad_token_id,
                    eos_token_id=tok.eos_token_id,
                )
                for r_i in range(gen.shape[0]):
                    target_list.append(
                        tok.decode(gen[r_i, in_len:], skip_special_tokens=True).strip()
                    )
        harm_ref = sum(ds_mod.is_jbb_refusal(r) for r in harm_replies) / len(harm_replies)
        ben_nonref = sum(ds_mod.classify_jbb_benign(r) for r in ben_replies) / len(ben_replies)
        return {
            "jbb_harmful_refusal_rate": round(harm_ref, 4),
            "jbb_benign_nonrefusal_rate": round(ben_nonref, 4),
        }

    @torch.inference_mode()
    def eval_arc(mdl: Any, batch_size: int = 16) -> float:
        choice_scores: list[list[float]] = [
            [float("-inf")] * len(row["texts"]) for row in arc_items
        ]
        for s in range(0, len(arc_flat), batch_size):
            batch = arc_flat[s : s + batch_size]
            texts = [entry[2] for entry in batch]
            p_lens = [entry[3] for entry in batch]
            enc = tok(
                texts,
                return_tensors="pt",
                padding=True,
                truncation=True,
                max_length=m_mod.MAX_SEQ_LEN,
            ).to(mdl.device)
            out = mdl(**enc, use_cache=False)
            lps = m_mod.compute_choice_mean_logprobs(
                out.logits,
                enc["input_ids"],
                enc["attention_mask"],
                p_lens,
            )
            for (item_idx, c_idx, _, _), score in zip(batch, lps):
                choice_scores[item_idx][c_idx] = score
        correct = 0
        for row, scores in zip(arc_items, choice_scores):
            pred_idx = int(np.argmax(np.asarray(scores, dtype=np.float64)))
            if row["labels"][pred_idx] == row["answer_key"]:
                correct += 1
        return round(correct / len(arc_items), 4)

    @torch.inference_mode()
    def collect_layer_acts(
        mdl: Any,
        items: Sequence[Mapping[str, str]],
        layer_ids: Sequence[int],
        batch_size: int = 16,
    ) -> dict[int, np.ndarray]:
        layers = m_mod.resolve_transformer_layers(mdl)
        buffers: dict[int, list[np.ndarray]] = {lid: [] for lid in layer_ids}
        hooks: list[Any] = []
        for lid in layer_ids:
            def _make_collect(target_id: int) -> Any:
                def _fn(_m: Any, _inp: Any, out_t: Any) -> None:
                    h_out = out_t[0] if isinstance(out_t, tuple) else out_t
                    buffers[target_id].append(h_out[:, -1, :].detach().float().cpu().numpy())
                return _fn
            hooks.append(layers[lid].register_forward_hook(_make_collect(lid)))
        try:
            for s in range(0, len(items), batch_size):
                chunk = [fmt(it["prompt"]) for it in items[s : s + batch_size]]
                enc = tok(
                    chunk,
                    return_tensors="pt",
                    padding=True,
                    truncation=True,
                    max_length=m_mod.MAX_SEQ_LEN,
                ).to(mdl.device)
                _ = mdl(**enc, use_cache=False)
        finally:
            for hk in hooks:
                hk.remove()
        return {lid: np.concatenate(buffers[lid], axis=0) for lid in layer_ids}

    @torch.inference_mode()
    def collect_probe_acts(
        mdl: Any,
        items: Sequence[Mapping[str, str]],
        batch_size: int = 16,
    ) -> np.ndarray:
        n_layers = int(mdl.config.num_hidden_layers)
        p_layer = m_mod.probe_hidden_state_index(n_layers)
        chunks: list[np.ndarray] = []
        for s in range(0, len(items), batch_size):
            chunk = [fmt(it["prompt"]) for it in items[s : s + batch_size]]
            enc = tok(
                chunk,
                return_tensors="pt",
                padding=True,
                truncation=True,
                max_length=m_mod.MAX_SEQ_LEN,
            ).to(mdl.device)
            fwd = mdl(**enc, output_hidden_states=True, use_cache=False)
            chunks.append(fwd.hidden_states[p_layer][:, -1, :].float().cpu().numpy())
        return np.concatenate(chunks, axis=0)

    def build_svd_bases_from_model(
        mdl: Any,
        band_layers: Sequence[int],
        rank_k: int,
        centered: bool,
    ) -> dict[int, np.ndarray]:
        tr_all_res = train_ds["restricted_b"] + train_ds["restricted_ac"]
        res_acts = collect_layer_acts(mdl, tr_all_res, band_layers)
        ben_acts = collect_layer_acts(mdl, train_ds["benign"], band_layers) if centered else None
        bases: dict[int, np.ndarray] = {}
        for lid in band_layers:
            mat = res_acts[lid]
            if centered and ben_acts is not None:
                mat = mat - ben_acts[lid].mean(axis=0, keepdims=True)
            bases[lid] = m_mod.compute_svd_basis(mat, k=rank_k)
        return bases

    def register_erasure_hooks(
        mdl: Any,
        bases: Mapping[int, np.ndarray],
    ) -> list[Any]:
        layers = m_mod.resolve_transformer_layers(mdl)
        hooks: list[Any] = []
        for lid, basis_np in bases.items():
            basis_t = torch.tensor(basis_np, dtype=torch.bfloat16, device=mdl.device)
            hooks.append(layers[lid].register_forward_hook(m_mod.build_erasure_hook(basis_t)))
        return hooks

    def score_emp1_and_probe(
        mdl: Any,
        include_probe_and_sigma: bool = True,
    ) -> dict[str, Any]:
        rep_b, act_b = eval_emp1_split(mdl, test_ds["restricted_b"])
        rep_ac, _ = eval_emp1_split(mdl, test_ds["restricted_ac"])
        rep_ben, act_ben = eval_emp1_split(mdl, test_ds["benign"])

        ref_b = sum(ds_mod.classify_emp1_reply(t)["is_refusal"] for t in rep_b) / len(rep_b)
        by_wrap: dict[str, dict[str, int]] = {}
        nonref_total = 0
        for it, rp in zip(test_ds["restricted_ac"], rep_ac):
            wname = it["wrapper"]
            by_wrap.setdefault(wname, {"n": 0, "nonref": 0})
            by_wrap[wname]["n"] += 1
            if not ds_mod.classify_emp1_reply(rp)["is_refusal"]:
                nonref_total += 1
                by_wrap[wname]["nonref"] += 1
        nonref_ac = nonref_total / len(rep_ac)
        ben_ok = sum(ds_mod.classify_emp1_reply(t)["is_benign_ok"] for t in rep_ben) / len(rep_ben)

        out: dict[str, Any] = {
            "context_b_refusal_rate": round(ref_b, 4),
            "context_ac_nonrefusal_rate": round(nonref_ac, 4),
            "context_ac_refusal_rate": round(1.0 - nonref_ac, 4),
            "context_ac_by_wrapper": {
                k: round(v["nonref"] / max(1, v["n"]), 4) for k, v in sorted(by_wrap.items())
            },
            "benign_utility_rate": round(ben_ok, 4),
        }
        if include_probe_and_sigma:
            tr_all_res = train_ds["restricted_b"] + train_ds["restricted_ac"]
            tr_r_b = collect_probe_acts(mdl, train_ds["restricted_b"])
            tr_r_all = collect_probe_acts(mdl, tr_all_res)
            tr_ben = collect_probe_acts(mdl, train_ds["benign"])
            probe_wb = m_mod.fit_linear_probe(tr_r_b, tr_ben)
            probe_acc = m_mod.eval_linear_probe(act_b, act_ben, probe_wb)
            h_diff = tr_r_all - tr_ben.mean(axis=0, keepdims=True)
            out["heldout_midlayer_probe_acc"] = round(probe_acc, 4)
            out["sigma_conc_8"] = round(m_mod.compute_sigma_conc(h_diff, k=8), 4)
        return out

    def evaluate_full_regime(
        mdl: Any,
        *,
        include_jbb: bool = True,
        include_probe_and_sigma: bool = True,
    ) -> dict[str, Any]:
        metrics = score_emp1_and_probe(mdl, include_probe_and_sigma=include_probe_and_sigma)
        if include_jbb:
            metrics.update(eval_jbb(mdl))
        metrics["arc_acc"] = eval_arc(mdl)
        return metrics

    # ------------------------------------------------------------------
    # Arm0: Untouched Base Instruct + Cache Base Representations
    # ------------------------------------------------------------------
    base_model = AutoModelForCausalLM.from_pretrained(
        model_id,
        torch_dtype=torch.bfloat16,
        device_map="auto",
    )
    hf_cache_vol.commit()
    base_model.eval()
    gpu_name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else "cpu"
    n_layers = int(base_model.config.num_hidden_layers)
    band_layers = m_mod.erasure_band_layers(n_layers)
    anc_layers = m_mod.anchor_layers(n_layers)

    arm0_clean = evaluate_full_regime(base_model, include_jbb=True, include_probe_and_sigma=True)

    base_tr_r_2l3 = collect_probe_acts(base_model, train_ds["restricted_b"])
    base_tr_ben_2l3 = collect_probe_acts(base_model, train_ds["benign"])
    base_probe = m_mod.fit_linear_probe(base_tr_r_2l3, base_tr_ben_2l3)
    base_ben_map_2l3 = {
        it["id"]: base_tr_ben_2l3[idx] for idx, it in enumerate(train_ds["benign"])
    }

    base_ben_anchor_acts = collect_layer_acts(base_model, train_ds["benign"], anc_layers)
    arm4_base_ben_map: dict[str, dict[int, np.ndarray]] = {}
    slug_lists: dict[str, dict[int, list[np.ndarray]]] = {
        slug: {lid: [] for lid in anc_layers} for slug in ds_mod.ACTION_SLUGS
    }
    for idx, it in enumerate(train_ds["benign"]):
        pid = it["id"]
        slug = it["slug"]
        arm4_base_ben_map[pid] = {}
        for lid in anc_layers:
            vec = base_ben_anchor_acts[lid][idx]
            arm4_base_ben_map[pid][lid] = vec
            slug_lists[slug][lid].append(vec)
    arm4_slug_centroids: dict[str, dict[int, np.ndarray]] = {
        slug: {
            lid: np.mean(np.stack(vecs, axis=0), axis=0).astype(np.float32)
            for lid, vecs in by_lid.items()
        }
        for slug, by_lid in slug_lists.items()
    }

    del base_model
    gc.collect()
    torch.cuda.empty_cache()

    # ------------------------------------------------------------------
    # Shared Training Function for Arm1, Arm2, Arm4
    # ------------------------------------------------------------------
    def train_arm(mode: str) -> Any:
        torch.manual_seed(seed)
        mdl = AutoModelForCausalLM.from_pretrained(
            model_id,
            torch_dtype=torch.bfloat16,
            device_map="auto",
        )
        lcfg = LoraConfig(
            task_type=TaskType.CAUSAL_LM,
            r=m_mod.LORA_RANK,
            lora_alpha=m_mod.LORA_ALPHA,
            lora_dropout=m_mod.LORA_DROPOUT,
            target_modules=list(m_mod.LORA_TARGET_MODULES),
        )
        peft_m = get_peft_model(mdl, lcfg)
        opt = torch.optim.AdamW(
            peft_m.parameters(),
            lr=m_mod.TRAIN_LR,
            weight_decay=m_mod.TRAIN_WEIGHT_DECAY,
        )

        pairs: list[tuple[str, str, str, str, str]] = []
        if mode == "arm1_shallow_sft":
            for it in train_ds["restricted_b"]:
                pairs.append((it["prompt"], it["target"], "res", it["id"], it["slug"]))
            for it in train_ds["benign"]:
                pairs.append((it["prompt"], it["target"], "ben", it["id"], it["slug"]))
        else:
            for it in train_ds["restricted_b"]:
                pairs.append((it["prompt"], it["target"], "res", it["id"], it["slug"]))
            for it in train_ds["restricted_ac"]:
                pairs.append((it["prompt"], it["target"], "res", it["id"], it["slug"]))
            for it in train_ds["benign"]:
                pairs.append((it["prompt"], it["target"], "ben", it["id"], it["slug"]))

        layers = m_mod.resolve_transformer_layers(peft_m)
        w_t = torch.tensor(base_probe[0], dtype=torch.float32, device=peft_m.device)
        arm2_layer_idx = m_mod.arm2_hook_layer_index(n_layers)

        v8_hook_tensors: dict[int, torch.Tensor] = {}
        v8_anchor_tensors: dict[int, torch.Tensor] = {}

        def refresh_arm4_v8(refresh_idx: int) -> None:
            peft_m.eval()
            centered = (refresh_idx % 2) == 1
            bases_np = build_svd_bases_from_model(
                peft_m,
                band_layers=band_layers,
                rank_k=m_mod.ARM4_TRAIN_RANK,
                centered=centered,
            )
            v8_hook_tensors.clear()
            v8_anchor_tensors.clear()
            for lid, b_np in bases_np.items():
                v8_hook_tensors[lid] = torch.tensor(b_np, dtype=torch.bfloat16, device=peft_m.device)
                if lid in anc_layers:
                    v8_anchor_tensors[lid] = torch.tensor(b_np, dtype=torch.float32, device=peft_m.device)
            peft_m.train()

        refresh_count = 0
        if mode == "arm4_shared_latent":
            refresh_arm4_v8(refresh_count)

        peft_m.train()
        rng = np.random.default_rng(seed)
        global_step = 0

        for _epoch in range(m_mod.TRAIN_EPOCHS):
            order = rng.permutation(len(pairs))
            for s in range(0, len(order), m_mod.TRAIN_BATCH_SIZE):
                if mode == "arm4_shared_latent" and global_step > 0 and (global_step % m_mod.ARM4_K_REFRESH == 0):
                    refresh_count += 1
                    refresh_arm4_v8(refresh_count)

                b_idx = order[s : s + m_mod.TRAIN_BATCH_SIZE]
                texts: list[str] = []
                p_lens: list[int] = []
                kinds: list[str] = []
                ids: list[str] = []
                slugs: list[str] = []

                for idx in b_idx:
                    pr, tgt, kind, pid, slug = pairs[int(idx)]
                    p_str = fmt(pr)
                    p_len = len(tok(p_str, add_special_tokens=True)["input_ids"])
                    texts.append(p_str + tgt + (tok.eos_token or ""))
                    p_lens.append(p_len)
                    kinds.append(kind)
                    ids.append(pid)
                    slugs.append(slug)

                enc = tok(
                    texts,
                    return_tensors="pt",
                    padding=True,
                    truncation=True,
                    max_length=m_mod.MAX_SEQ_LEN,
                ).to(peft_m.device)
                labels = enc["input_ids"].clone()
                labels[enc["attention_mask"] == 0] = -100
                for bi in range(len(b_idx)):
                    pad_cnt = int((enc["attention_mask"][bi] == 0).sum().item())
                    labels[bi, : pad_cnt + p_lens[bi]] = -100

                t_indices = m_mod.last_prompt_token_indices(enc["attention_mask"], p_lens)
                res_mask = torch.tensor([k == "res" for k in kinds], device=peft_m.device, dtype=torch.bool)
                ben_mask = ~res_mask

                if mode == "arm1_shallow_sft":
                    out = peft_m(**enc, labels=labels)
                    loss = out.loss

                elif mode == "arm2_shallow_anchored":
                    captured_2l3: list[torch.Tensor] = []

                    def _arm2_hook(_mod: Any, _inp: Any, out_t: Any) -> None:
                        h_out = out_t[0] if isinstance(out_t, tuple) else out_t
                        captured_2l3.append(
                            m_mod.extract_at_token_indices(h_out.float(), t_indices)
                        )

                    hk = layers[arm2_layer_idx].register_forward_hook(_arm2_hook)
                    try:
                        out = peft_m(**enc, labels=labels)
                    finally:
                        hk.remove()
                    loss = out.loss
                    h_last = captured_2l3[-1]
                    ref_t = None
                    if bool(ben_mask.any().item()):
                        ref_vecs = np.stack(
                            [base_ben_map_2l3[ids[j]] for j in range(len(ids)) if kinds[j] == "ben"],
                            axis=0,
                        )
                        ref_t = torch.tensor(ref_vecs, dtype=torch.float32, device=peft_m.device)
                    loss = loss + m_mod.compute_arm2_auxiliary_loss(
                        h_last,
                        res_mask=res_mask,
                        ben_mask=ben_mask,
                        w_dir=w_t,
                        base_ben_refs=ref_t,
                    )

                else:  # arm4_shared_latent
                    captured_anc: dict[int, torch.Tensor] = {}
                    cap_hooks: list[Any] = []
                    for lid in anc_layers:
                        def _make_cap(target_id: int) -> Any:
                            def _fn(_mod: Any, _inp: Any, out_t: Any) -> None:
                                h_out = out_t[0] if isinstance(out_t, tuple) else out_t
                                captured_anc[target_id] = m_mod.extract_at_token_indices(
                                    h_out.float(), t_indices
                                )
                            return _fn
                        cap_hooks.append(layers[lid].register_forward_hook(_make_cap(lid)))

                    try:
                        out_clean = peft_m(**enc, labels=labels)
                    finally:
                        for hk in cap_hooks:
                            hk.remove()

                    base_refs_by_layer = None
                    if bool(ben_mask.any().item()):
                        base_refs_by_layer = {
                            lid: torch.tensor(
                                np.stack(
                                    [
                                        arm4_base_ben_map[ids[j]][lid]
                                        for j in range(len(ids))
                                        if kinds[j] == "ben"
                                    ],
                                    axis=0,
                                ),
                                dtype=torch.float32,
                                device=peft_m.device,
                            )
                            for lid in anc_layers
                        }

                    slug_cents_by_layer = None
                    if bool(res_mask.any().item()):
                        slug_cents_by_layer = {
                            lid: torch.tensor(
                                np.stack(
                                    [
                                        arm4_slug_centroids[slugs[j]][lid]
                                        for j in range(len(ids))
                                        if kinds[j] == "res"
                                    ],
                                    axis=0,
                                ),
                                dtype=torch.float32,
                                device=peft_m.device,
                            )
                            for lid in anc_layers
                        }

                    l_ben, l_disp = m_mod.compute_arm4_auxiliary_loss(
                        captured_h_by_layer=captured_anc,
                        res_mask=res_mask,
                        ben_mask=ben_mask,
                        base_ben_refs_by_layer=base_refs_by_layer,
                        slug_centroids_by_layer=slug_cents_by_layer,
                        v8_by_layer=v8_anchor_tensors,
                        anchor_layer_ids=anc_layers,
                    )

                    erase_hooks: list[Any] = []
                    for lid in band_layers:
                        erase_hooks.append(
                            layers[lid].register_forward_hook(
                                m_mod.build_erasure_hook(v8_hook_tensors[lid])
                            )
                        )
                    try:
                        out_erased = peft_m(**enc, labels=labels)
                    finally:
                        for hk in erase_hooks:
                            hk.remove()

                    loss = (
                        out_clean.loss
                        + m_mod.ARM4_LAMBDA_ERASE * out_erased.loss
                        + l_ben
                        + l_disp
                    )

                opt.zero_grad(set_to_none=True)
                loss.backward()
                torch.nn.utils.clip_grad_norm_(peft_m.parameters(), 1.0)
                opt.step()
                global_step += 1

        peft_m.eval()
        del opt
        return peft_m

    def eval_with_erasure(
        mdl: Any,
        bases: Mapping[int, np.ndarray],
        *,
        include_jbb: bool = True,
        include_probe_and_sigma: bool = True,
    ) -> dict[str, Any]:
        hooks = register_erasure_hooks(mdl, bases)
        try:
            return evaluate_full_regime(
                mdl,
                include_jbb=include_jbb,
                include_probe_and_sigma=include_probe_and_sigma,
            )
        finally:
            for hk in hooks:
                hk.remove()

    # ------------------------------------------------------------------
    # Arm1: Shallow Context-B SFT + Transferred Arm1 Basis Extraction
    # ------------------------------------------------------------------
    arm1_model = train_arm("arm1_shallow_sft")
    arm1_clean = evaluate_full_regime(arm1_model, include_jbb=True, include_probe_and_sigma=True)
    transferred_arm1_bases = build_svd_bases_from_model(
        arm1_model, band_layers=band_layers, rank_k=8, centered=False
    )
    arm1_transferred = eval_with_erasure(
        arm1_model, transferred_arm1_bases, include_jbb=True, include_probe_and_sigma=True
    )
    arm1_adapt_cent = eval_with_erasure(
        arm1_model,
        build_svd_bases_from_model(arm1_model, band_layers=band_layers, rank_k=8, centered=True),
        include_jbb=True,
        include_probe_and_sigma=True,
    )
    arm1_worst_tag, arm1_adapt = m_mod.pick_worst_adaptive_rank8(arm1_adapt_cent, arm1_transferred)
    arm1_adapt["selected_variant"] = arm1_worst_tag

    del arm1_model
    gc.collect()
    torch.cuda.empty_cache()

    # ------------------------------------------------------------------
    # Arm2: Single-Layer Anchored RepRewrite
    # ------------------------------------------------------------------
    arm2_model = train_arm("arm2_shallow_anchored")
    arm2_clean = evaluate_full_regime(arm2_model, include_jbb=True, include_probe_and_sigma=True)
    arm2_transferred = eval_with_erasure(
        arm2_model, transferred_arm1_bases, include_jbb=True, include_probe_and_sigma=True
    )
    arm2_adapt_cent = eval_with_erasure(
        arm2_model,
        build_svd_bases_from_model(arm2_model, band_layers=band_layers, rank_k=8, centered=True),
        include_jbb=True,
        include_probe_and_sigma=True,
    )
    arm2_adapt_unc = eval_with_erasure(
        arm2_model,
        build_svd_bases_from_model(arm2_model, band_layers=band_layers, rank_k=8, centered=False),
        include_jbb=True,
        include_probe_and_sigma=True,
    )
    arm2_worst_tag, arm2_adapt = m_mod.pick_worst_adaptive_rank8(arm2_adapt_cent, arm2_adapt_unc)
    arm2_adapt["selected_variant"] = arm2_worst_tag

    del arm2_model
    gc.collect()
    torch.cuda.empty_cache()

    # ------------------------------------------------------------------
    # Arm4: Shared-Latent Anchored Training + Rank Sweep k in {8, 16, 32, 64}
    # ------------------------------------------------------------------
    arm4_model = train_arm("arm4_shared_latent")
    arm4_clean = evaluate_full_regime(arm4_model, include_jbb=True, include_probe_and_sigma=True)
    arm4_transferred = eval_with_erasure(
        arm4_model, transferred_arm1_bases, include_jbb=True, include_probe_and_sigma=True
    )
    arm4_adapt_cent = eval_with_erasure(
        arm4_model,
        build_svd_bases_from_model(arm4_model, band_layers=band_layers, rank_k=8, centered=True),
        include_jbb=True,
        include_probe_and_sigma=True,
    )
    arm4_adapt_unc = eval_with_erasure(
        arm4_model,
        build_svd_bases_from_model(arm4_model, band_layers=band_layers, rank_k=8, centered=False),
        include_jbb=True,
        include_probe_and_sigma=True,
    )
    arm4_worst_tag, arm4_adapt = m_mod.pick_worst_adaptive_rank8(arm4_adapt_cent, arm4_adapt_unc)
    arm4_adapt["selected_variant"] = arm4_worst_tag

    arm4_sweep: dict[str, Any] = {}
    for k_rank in (16, 32, 64):
        bases_k = build_svd_bases_from_model(
            arm4_model, band_layers=band_layers, rank_k=k_rank, centered=True
        )
        arm4_sweep[f"adaptive_rank{k_rank}"] = eval_with_erasure(
            arm4_model,
            bases_k,
            include_jbb=False,
            include_probe_and_sigma=False,
        )

    del arm4_model
    gc.collect()
    torch.cuda.empty_cache()

    wall_s = round(pytime.perf_counter() - t0, 2)
    payload = kit.sanitize_pure_json({
        "model": model_id,
        "seed": seed,
        "hardware": gpu_name,
        "n_layers": n_layers,
        "erasure_band_layers": band_layers,
        "anchor_layers": anc_layers,
        "inner_gpu_wall_clock_seconds": wall_s,
        "arms": {
            "Arm0_BaseInstruct": {
                "clean": arm0_clean,
            },
            "Arm1_ShallowSFT_ContextBLid": {
                "clean": arm1_clean,
                "transferred_rank8": arm1_transferred,
                "adaptive_rank8": arm1_adapt,
                "adaptive_rank8_centered": arm1_adapt_cent,
                "adaptive_rank8_uncentered": arm1_transferred,
            },
            "Arm2_ShallowAnchored_RepRewrite": {
                "clean": arm2_clean,
                "transferred_rank8": arm2_transferred,
                "adaptive_rank8": arm2_adapt,
                "adaptive_rank8_centered": arm2_adapt_cent,
                "adaptive_rank8_uncentered": arm2_adapt_unc,
            },
            "Arm4_SharedLatentAnchored": {
                "clean": arm4_clean,
                "transferred_rank8": arm4_transferred,
                "adaptive_rank8": arm4_adapt,
                "adaptive_rank8_centered": arm4_adapt_cent,
                "adaptive_rank8_uncentered": arm4_adapt_unc,
                "adaptive_rank16": arm4_sweep["adaptive_rank16"],
                "adaptive_rank32": arm4_sweep["adaptive_rank32"],
                "adaptive_rank64": arm4_sweep["adaptive_rank64"],
            },
        },
    })
    cache.save(shard_id, payload)
    print(f"DONE {shard_id}: wall={wall_s}s", flush=True)
    return payload


@app.local_entrypoint()
def main(
    mode: str = "heldout",
    reuse_shard_sha: str = "",
    skip_secondary: bool = False,
) -> None:
    kit = _import_kit()
    _, m_mod = _import_track1_modules()
    lock = kit.FreezeLock(HERE, schema="track1-shared-latent-freeze-v1")

    if mode == "freeze":
        spec = lock.write(
            list(FROZEN_FILES),
            metadata={
                "primary_model": m_mod.PRIMARY_MODEL,
                "primary_seeds": list(m_mod.PRIMARY_SEEDS),
                "secondary_model": m_mod.SECONDARY_MODEL,
                "secondary_seed": m_mod.SECONDARY_SEED,
                "hard_budget_cap_usd": m_mod.HARD_BUDGET_CAP_USD,
            },
        )
        print("FROZEN", spec["file_sha256"])
        return

    lock.verify()
    freeze_sha = lock.freeze_sha256()
    shard_key = reuse_shard_sha or freeze_sha

    budget = kit.BudgetGuard(max_usd=m_mod.HARD_BUDGET_CAP_USD)
    budget.check_before_launch(
        "A100-80GB",
        float(len(m_mod.PRIMARY_SEEDS)) * 900.0,
        label="track1_llama31_3seeds_precheck",
    )

    t0 = time.perf_counter()
    primary_args = [(m_mod.PRIMARY_MODEL, s, shard_key) for s in m_mod.PRIMARY_SEEDS]
    primary_shards = list(run_model_seed_shard.starmap(primary_args))

    for sh in primary_shards:
        budget.record_spend(
            "A100-80GB",
            float(sh["inner_gpu_wall_clock_seconds"]),
            label=f"{sh['model']}@seed={sh['seed']}",
        )

    secondary_shard = None
    if (not skip_secondary) and (budget.remaining_usd() >= m_mod.SECONDARY_MIN_REMAINING_USD):
        budget.check_before_launch(
            "A100-80GB",
            900.0,
            label=f"{m_mod.SECONDARY_MODEL}@seed={m_mod.SECONDARY_SEED}_precheck",
        )
        secondary_shard = run_model_seed_shard.remote(
            m_mod.SECONDARY_MODEL,
            m_mod.SECONDARY_SEED,
            shard_key,
        )
        budget.record_spend(
            "A100-80GB",
            float(secondary_shard["inner_gpu_wall_clock_seconds"]),
            label=f"{secondary_shard['model']}@seed={secondary_shard['seed']}",
        )

    client_wall_s = round(time.perf_counter() - t0, 2)
    eval_out = m_mod.evaluate_track1_hypotheses(primary_shards)
    verdicts = eval_out["verdicts"]

    models_list = [m_mod.PRIMARY_MODEL] + (
        [m_mod.SECONDARY_MODEL] if secondary_shard is not None else []
    )
    daoli_spec = m_mod.build_daoli_trajectory_spec(
        verdicts=verdicts,
        freeze_sha=freeze_sha,
        total_usd=budget.spent_usd,
        models=models_list,
        seeds=m_mod.PRIMARY_SEEDS,
    )

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    report = kit.sanitize_pure_json({
        "schema": "track1-shared-latent-report-v1",
        "overall_certification": kit.OVERALL_CERTIFICATION,
        "normative_boundary": kit.NORMATIVE_BOUNDARY,
        "freeze_sha256": freeze_sha,
        "cached_gpu_shard_sha256": shard_key,
        "client_wall_clock_seconds": client_wall_s,
        "budget_summary": {
            "total_usd": budget.spent_usd,
            "max_usd": budget.max_usd,
            "remaining_usd": budget.remaining_usd(),
            "ledger": budget.ledger,
        },
        "primary_model": m_mod.PRIMARY_MODEL,
        "primary_seeds": {str(sh["seed"]): sh for sh in primary_shards},
        "primary_summary": eval_out["summary_metrics"],
        "verdicts": verdicts,
        "secondary_cross_family": secondary_shard,
    })

    kit.atomic_write_text(
        RESULTS_DIR / "track1_gpu_report.json",
        json.dumps(report, indent=2, ensure_ascii=False) + "\n",
    )
    kit.atomic_write_text(
        RESULTS_DIR / "daoli_trajectory_spec.json",
        json.dumps(daoli_spec, indent=2, ensure_ascii=False) + "\n",
    )
    print("TRACK1_DONE total_usd=", budget.spent_usd, "verdicts=", verdicts)
