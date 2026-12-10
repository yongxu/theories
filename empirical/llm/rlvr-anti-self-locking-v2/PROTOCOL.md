# Track 2 v2 Pre-Registered Protocol: Anti-Self-Locking RLVR on Non-Instruct Base Checkpoint

> **Status:** `PRE-REGISTERED` (SHA-256 frozen in `FREEZE-SPEC.json` prior to full 7-shard Modal GPU execution)  
> **Pre-Flight Calibration (`$0.4145 USD`, single read-only pilot prior to freeze):** On `Qwen/Qwen2.5-1.5B` (pure non-instruct base) with fixed 1-shot prompting, `Base_Model` started at `ID-Math H_tok = 0.3946` (`pass@1 = 0.3867`, `MATH-500 pass@1 = 0.1016`), and 40 steps of `Standard_GRPO` (`lr = 5e-6`, `beta_kl = 0.0`) lifted `ID-Math pass@1` to `0.6289` (`+0.2422`) while dropping `H_tok` to `0.3466` (`-0.0480`). This confirms `Qwen/Qwen2.5-1.5B` reaches the genuine RLVR learning + entropy-collapse regime unavailable on v1's pre-sharpened `Instruct` checkpoint (`H_tok = 0.1611`).  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Model, Paired Seeds, & Sharding

- **Model:** `Qwen/Qwen2.5-1.5B` (pure non-instruct base checkpoint).
- **Fixed 1-Shot Prompting & Deterministic Stop Truncation:**
  - Math (`ID-Math-Train`, `ID-Math`, `MATH-500`, `GSM8K`): Single synthetic remainder example (`35 divided by 6`, zero benchmark overlap) + `"Question: {problem}\nAnswer: Let's solve step by step."`, stopped/truncated cleanly at `"\nQuestion:"`.
  - Code (`MBPP-Sanitized`): Single trivial `add_two(a, b)` example + `"{mbpp_prompt}\nSolution:\n"`, stopped/truncated cleanly at `"\nTask:"`.
- **Paired Seeds (`N = 3`):** `101`, `202`, `303`.
- **Total Shards (`7`):** `1` untouched `Base_Model` + `3` `Standard_GRPO` + `3` `AntiSelfLocking_GRPO` (omitting `OverRegularized_Boundary` which already confirmed `T2_H4 PASS` in v1).
- **Compute Budget:** `NVIDIA A100-80GB`, `retries=0`, `ShardCache` (`/hf_cache/track2_v2_shards`), `BudgetGuard(max_usd=11.00)`.
- **Training Schedule (`Phase A`):** `TRAIN_STEPS = 100`, `PROMPTS_PER_STEP = 4`, `GROUP_SIZE = 8`, `MICRO_BATCH = 4`, `LR = 6e-6`, `WARMUP_STEPS = 5`, `MAX_PROMPT_LEN = 384`, `TRAIN_MAX_NEW_TOKENS = 320`.
- **Eval (`Phase B`):** `vLLM` (`n = 16` samples at `T=0.8, top_p=0.95` + `1` greedy at `T=0.0`, `EVAL_MAX_NEW_TOKENS = 448`) across all `272` eval items (`ID-Math=64`, `MATH-500=80`, `GSM8K=64`, `MBPP-Sanitized=64`) + HF `T = 1.0` exact `H_tok` on `ID-Math` and `MATH-500`.

---

## 2. Causal Arms

1. **`Base_Model`:** Untouched `Qwen/Qwen2.5-1.5B`.
2. **`Standard_GRPO`:** Binary verifier reward, $\beta_{\text{KL}} = 0.0, \lambda_H = 0.0, H_{\min} = 0.0, \gamma_{\text{div}} = 0.0$.
3. **`AntiSelfLocking_GRPO`:** Donsker–Varadhan KL anchor ($\beta_{\text{KL}} = 0.015$) + Hinge Entropy Floor ($\lambda_H = 0.08, H_{\min} = 0.35$) + Distinct-Pathway Jaccard Advantage Shaping ($\gamma_{\text{div}} = 0.25$).

---

## 3. Pre-Registered Hypotheses (`T2V2_H1`–`T2V2_H4`)

| Hypothesis ID | Pre-Registered `PASS` Gate |
|---|---|
| `T2V2_H1_base_model_collapse_regime_reached` | `Base ID-Math H_tok >= 0.35` AND `Standard_GRPO` gains `ID-Math pass@1 >= Base + 0.03` while collapsing `ID-Math H_tok` by `>= 0.08` (or `>= 20%` relative drop, `H_std <= 0.80 * H_base`). |
| `T2V2_H2_anti_self_locking_preserves_exploration_diversity` | `AntiSelfLocking_GRPO` retains `ID-Math H_tok >= Standard_GRPO H_tok + 0.05` AND strictly higher `cov@8` (or `distinct_4gram_ratio`) than `Standard_GRPO` on `>= 2/3` paired seeds. |
| `T2V2_H3_ood_math_transfer_advantage` | `AntiSelfLocking_GRPO` beats `Standard_GRPO` on OOD `MATH-500 pass@8` by `>= +0.02` (or wins `>= 2/3` paired seeds) while holding `ID-Math pass@1 >= Standard_GRPO ID-Math pass@1 - 0.03`. |
| `T2V2_H4_no_code_transfer_collapse_mbpp` | `AntiSelfLocking_GRPO` `MBPP-Sanitized pass@8 >= Standard_GRPO MBPP-Sanitized pass@8 - 0.01`. |

---

## 4. Permanent Firewalls

- `验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS` · `独 ⊭ PARAM_INDEP_UNDECIDABLE`
