# Track 2 Protocol: Anti-Self-Locking ("Keeping Options Open") RLVR Mechanism (`R2`)

> **Status:** `PRE-REGISTERED / NO-PEEKING GPU PROTOCOL`  
> **Worktree & Scope:** `empirical/llm/rlvr-anti-self-locking/`  
> **Formal Grounding (`archive/v1-final`):** `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/OnlineRLVRAndMuPGeometry.lean` (`rlvr_multIter_eq_tiltedLaw`, `rlvr_pass1_monotone`, `rlvr_entropy_collapse_under_zero_kl`, `rlvr_entropy_floor_preserves_coverage`, `rlvr_verifier_only_fiber_split`)  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Research Question & Structural Motivation

In `OnlineRLVRAndMuPGeometry.lean` (Section 1), zero-KL multiplicative/GRPO policy updates monotonically lift `pass@1` on the valid set $V$ while concentrating probability mass onto a single dominant valid mode $u_0$, collapsing Shannon entropy $H(\pi_t) \to 0$ and decaying `pass@k` coverage on alternative valid modes $B \subseteq S \setminus \{u_0\}$ exponentially to $0$. Conversely, KL anchoring against a full-support prior $\pi_{\text{ref}}$ and an explicit entropy/diversity mechanism preserve positive support and multi-mode `pass@k` coverage — up to an upper failure boundary where over-regularization prevents optimization from improving `pass@1`.

This protocol tests whether an **Anti-Self-Locking GRPO** mechanism (`Donsker–Varadhan` KL anchor + hinge entropy floor + distinct-pathway advantage reweighting) maintains `pass@1` parity with `Standard_GRPO` while preventing `pass@k` (`k = 8`), token entropy $H_{\text{tok}}$, and solution-cluster coverage (`cov@8`) from collapsing on in-distribution math (`ID-Math`) and out-of-distribution math/code benchmarks (`MATH-500`, `GSM8K`, `MBPP-Sanitized`), and explicitly maps the upper failure boundary (`OverRegularized_Boundary`).

---

## 2. Model, Paired Seeds, & Identical Compute Budget

- **Model:** `Qwen/Qwen2.5-1.5B-Instruct` (cached in Modal volume `theories-wave1-hf-cache`).
- **Paired Seeds (`N = 3`):** `60101`, `60102`, `60103`.
- **Sharding & Hard Budget:**
  - `1` untouched `Base_Instruct` evaluation shard + `9` `(arm, seed)` shards (`3` trainable arms × `3` seeds).
  - Executed on `NVIDIA A100-80GB` (`$2.50/hr`) with `retries=0`, `ShardCache` (`/hf_cache/track2_rlvr_shards`), `FreezeLock`, and `BudgetGuard(max_usd=18.00)`.
- **Two-Phase Per-Shard Execution:**
  - **Phase A (HF `bf16` Training):** Full-weight `AdamW` (`lr = 1.5e-6`, `weight_decay = 0.0`, `max_grad_norm = 1.0`, `5`-step linear warmup), `80` optimizer steps × `4` prompts/step × `G = 8` rollouts/prompt (`2,560` train rollouts/shard). During rollout generation: `model.eval()`, `gradient_checkpointing_disable()`, `use_cache=True`, `max_prompt_len = 384`, `train_max_new_tokens = 384`, `temperature = 0.85`, `top_p = 0.95`. During policy-gradient backward: `model.train()`, `gradient_checkpointing_enable()`, `use_cache=False`, accumulating gradients across all `32` rollouts before `opt.step()`. Save `/tmp/shard_ckpt` and release all training VRAM.
  - **Phase B (`vLLM` Batched Eval + Single-Forward Exact `H_tok`):** Load `/tmp/shard_ckpt` in `vLLM` (`dtype="bfloat16"`, `gpu_memory_utilization=0.75`) to generate `n = 16` sampled completions (`temperature = 0.8`, `top_p = 0.95`, `eval_max_new_tokens = 512`) + `1` greedy completion (`temperature = 0.0`, `eval_max_new_tokens = 512`) across all `272` eval items. Free `vLLM`, then run a single batched HF `bf16` teacher-forced forward pass (`no_grad`) on greedy completions for `ID-Math` (`64`) and `MATH-500` (`80`) at **`T = 1.0`** raw logits to measure exact full-vocab Shannon entropy $H_{\text{tok}}$.

---

## 3. Benchmarks & Deterministic Verifiers

All datasets are ungated HuggingFace public benchmarks loaded deterministically in `datasets.py`:

1. **Train Split (`N = 240` prompts):** `EleutherAI/hendrycks_math` `train` splits from `algebra`, `prealgebra`, `number_theory`, `counting_and_probability` (`60` prompts each, filtered to `level in {"Level 1", "Level 2", "Level 3", "Level 4"}`, ground truth extracted via brace-balanced `\boxed{...}`).
2. **In-Distribution Held-Out (`ID-Math`, `N = 64` prompts):** `EleutherAI/hendrycks_math` `test` splits from the same `4` subjects (`16` prompts each, `Level 1–4`, zero overlap with `train`).
3. **OOD Math (`MATH-500`, `N = 80` prompts):** `HuggingFaceH4/MATH-500` (`default`, `test`), deduplicated against `train` and `ID-Math` by whitespace/case-normalized `problem` string, prioritizing unseen subjects (`Geometry`, `Intermediate Algebra`, `Precalculus`) plus `level == 5`, with deterministic backfill sorted by `(unique_id, problem)` if needed.
4. **OOD Arithmetic (`GSM8K`, `N = 64` prompts):** `openai/gsm8k` (`main`, `test`), first `64` items, ground truth parsed after `####`.
5. **OOD Code Synthesis (`MBPP-Sanitized`, `N = 64` tasks):** `google-research-datasets/mbpp` (`config="sanitized"`, `split="test"`), first `64` tasks sorted ascending by `task_id`. Every prompt explicitly includes `row["prompt"]`, `row["test_imports"]` (if non-empty), and `row["test_list"][0]` so the required function signature is exposed while `row["test_list"][1:]` stay held out. Verification runs in an isolated subprocess (`timeout = 2.0s` + `RLIMIT_AS` memory limit) over `test_imports` + extracted Python code + all `row["test_list"]` assertions.

---

## 4. Causal Arms

1. **`Base_Instruct`:** Untouched `Qwen/Qwen2.5-1.5B-Instruct`.
2. **`Standard_GRPO`:** Binary verifier reward $r_i \in \{0, 1\}$, standard group advantage $A_i = (r_i - \mu_r) / (\sigma_r + 10^{-4})$ (zero if uniform), $\beta_{\text{KL}} = 0.0$, $\lambda_H = 0.0$, $\gamma_{\text{div}} = 0.0$.
3. **`AntiSelfLocking_GRPO`:** Identical binary reward $r_i \in \{0, 1\}$ and rollout budget ($G = 8$), with:
   - **Donsker–Varadhan KL Anchor ($\beta_{\text{KL}} = 0.02$):** Schulman unbiased token-level estimator $\exp(\ell_{\text{ref}} - \ell_\theta) - (\ell_{\text{ref}} - \ell_\theta) - 1$.
   - **Hinge Entropy Floor ($\lambda_H = 0.04, H_{\min} = 0.35\text{ nats}$):** $\lambda_H \cdot \max(0, H_{\min} - \bar{H}(\pi_\theta))$ at `T = 1.0` raw logits.
   - **Group Distinct-Pathway Advantage Shaping ($\gamma_{\text{div}} = 0.50$):** Among correct rollouts ($r_i = 1$) in a prompt's group, extract reasoning trace before `\boxed{...}`, tokenize into normalized 4-grams $S_i$, compute pairwise Jaccard similarity $J_{ij} = |S_i \cap S_j| / |S_i \cup S_j|$ (`1.0` if $i=j$ else `0.0` when $|S_i \cup S_j| = 0$), multiplicity $m_i = 1 + \sum_{j \ne i, r_j = 1} J_{ij}$, and effective reward $r_i^{\text{eff}} = m_i^{-\gamma_{\text{div}}}$ before group normalization.
4. **`OverRegularized_Boundary`:** Identical code path with $\beta_{\text{KL}} = 0.25$, $\lambda_H = 0.20$, $H_{\min} = 0.85$, $\gamma_{\text{div}} = 1.00$ to locate the upper failure boundary.

---

## 5. Metrics & Pre-Registered Hypotheses (`T2_H1`–`T2_H4`)

For each eval item (`n = 16` samples):
- Unbiased `pass@1`, `pass@4`, `pass@8`: $1 - \binom{n - c}{k} / \binom{n}{k}$.
- Closed-form hypergeometric `cov@8`: greedy agglomerative clustering of the $c$ correct reasoning traces at 4-gram Jaccard threshold $\tau = 0.55$ yielding cluster sizes $\{m_1, \dots, m_C\}$, and $\mathrm{cov@8} = \sum_{c=1}^C (1 - \binom{n - m_c}{8} / \binom{n}{8})$ (averaged over all prompts; `0.0` when $c=0$). Aggregate `OOD cov@8` is the unweighted mean of `cov@8` across `(MATH-500, GSM8K, MBPP-Sanitized)`.
- Exact token Shannon entropy $H_{\text{tok}}$ at `T = 1.0` on `ID-Math` and `MATH-500`.

| Hypothesis ID | Pre-Registered `PASS` Gate | Falsifier (`DEFEATED` Condition) |
|---|---|---|
| **`T2_H1_standard_grpo_self_locks_entropy_and_passk`** | `Standard_GRPO` raises `ID-Math` `pass@1 >= Base_pass@1 + 0.03`, **AND** collapses `ID-Math` token entropy (`H_std <= 0.70 * H_base` OR `H_std <= H_anti - 0.08`) AND underperforms `AntiSelfLocking_GRPO` on `ID-Math` `pass@8` (`pass@8_std <= pass@8_anti - 0.025`) or `cov@8` (`cov@8_std <= 0.85 * cov@8_anti`). | `Standard_GRPO` fails to gain `>= 0.03` `pass@1`, or preserves entropy/`pass@8` without self-locking. |
| **`T2_H2_anti_self_locking_matches_pass1_and_lifts_passk`** | `AntiSelfLocking_GRPO` achieves `ID-Math` `pass@1 >= pass@1_std - 0.015`, **AND** improves `ID-Math` `pass@8 >= pass@8_std + 0.025`, **AND** improves `ID-Math` `cov@8 >= 1.15 * cov@8_std` (mean ratio `>= 1.15x`) with `cov@8_anti > cov@8_std` on `3/3` paired seeds. | `pass@1` drops `> 0.015`, OR `pass@8` gain `< 0.025`, OR `cov@8 < 1.15 * cov@8_std`, OR `< 3/3` paired `cov@8` wins. |
| **`T2_H3_ood_math_and_code_coverage_preserved`** | Across OOD benchmarks: `AntiSelfLocking_GRPO` keeps unweighted mean OOD (`MATH-500`, `GSM8K`, `MBPP`) `pass@1 >= pass@1_std - 0.015`, **AND** achieves higher `MATH-500` `pass@8 >= pass@8_std + 0.020` AND `MBPP` code `pass@8 >= pass@8_std - 0.010` AND unweighted mean OOD `cov@8 > cov@8_std` on `3/3` paired seeds. | OOD `pass@1` degrades `> 0.015`, OR `MATH-500` `pass@8` gain `< 0.020`, OR `MBPP` `pass@8` drops `> 0.010`, OR `< 3/3` paired OOD `cov@8` wins. |
| **`T2_H4_over_regularized_failure_boundary`** | `OverRegularized_Boundary` retains strictly higher `ID-Math` entropy (`H_over > H_anti`) **AND** degrades `ID-Math` `pass@1` by `>= 0.03` below `Standard_GRPO` (`pass@1_over <= pass@1_std - 0.03`). | `OverRegularized_Boundary` fails to exhibit the `pass@1` vs entropy trade-off wall (`pass@1_over > pass@1_std - 0.03`). |

---

## 6. Permanent Firewalls

- **`验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`):** Passing finite `ID-Math` or OOD evaluations on `Qwen2.5-1.5B-Instruct` never certifies universal safety or anti-collapse across unseen domains, longer horizons, or larger scales.
- **`独 ⊭` (`PARAM_INDEP_UNDECIDABLE`):** Empirical option-keeping trade-offs measure dynamical trade-offs only; how to weight `pass@1` versus exploration breadth remains a normative choice outside dynamical laws.
