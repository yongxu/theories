# GPU Budget & Authorization Sheet (`real-llm-colanguage-trial`)

> **STATUS:** `PRE_REGISTERED / AWAITING REN GPU AUTHORIZATION`
> **PAID GPU SPEND EXECUTED SO FAR:** `$0.00` (`ZERO` cloud GPU calls run; verified offline via `--backend dryrun` only).

---

## Exact Inference Call Volume

| Parameter | Value | Notes |
| :--- | :---: | :--- |
| Models (`2`) | `Llama-3.1-8B-Instruct`, `Qwen2.5-7B-Instruct` | Cross-family pair matching `EX8`/`EX9` |
| Deterministic Scenarios | `180` | `6` regimes × `30` scenarios (seed `91201`) |
| LLM-Invoking Arms | `4` (`Arm1`, `Arm2`, `Arm3`, `Arm4`) | `Arm0_Solo_HumanAnchor` requires `0` LLM calls; `Arm3` uses 2 calls/scenario (proposal + critique); total = `(1 + 1 + 2 + 1) × 180 = 900` calls per model |
| **Total LLM Calls (Both Models)** | **`1,800`** | Plus deterministic Python `CoLanguageGuard` & WASM calls (CPU only) |

---

## Compute Options & Estimated Cost

| Option | Hardware | Est. Wall-Clock | Est. Cost | Authorization Needed? |
| :--- | :--- | :---: | :---: | :--- |
| `--backend dryrun` (Done) | Local Mac CPU | ~0.2s | **$0.00** | Executed for pipeline check only |
| `--backend openai-compat` (Local) | Local Ollama / vLLM (if downloaded locally) | ~25–45 min | **$0.00** | Local execution only if Ren directs |
| `--backend hf-local` on Cloud GPU | `1 × A10G (24 GB)` or `1 × L4 (24 GB)` via Modal | ~8–15 min (batched BF16) | **~\$0.25–\$0.60 USD** | **Requires explicit Ren authorization (`AGENTS.md` Rule 7)** |
| `--backend hf-local` on `1 × A100-40GB` | Cloud Modal GPU | ~5–8 min | **~\$0.25–\$0.45 USD** | **Requires explicit Ren authorization (`AGENTS.md` Rule 7)** |

---

## Launch Command (ONLY After Ren Authorizes Compute)

```bash
python3 -B -O experiments/real-llm-colanguage-trial/run_trial.py \
  --backend hf-local \
  --model meta-llama/Llama-3.1-8B-Instruct
```
