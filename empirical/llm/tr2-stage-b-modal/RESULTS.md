# `TR2 Stage B` Modal CUDA Results (`FREEZE-7` — 4 Open-Weight Checkpoints)

> **Status:** `COMPLETED_SINGLE_SHOT_GPU_EXECUTION` (All `4 / 4` `FREEZE-7` checkpoints verified with `exact_comparison_attainable = true`, `identical_arms_apart = 0 / 1600`, `pilot.net_shift_shown = true`, `behaviour_read = true`, `0` forbidden cases)  
> **Hardware & Cost:** `4 × NVIDIA A100-40GB` (`bfloat16`, `eager` attention, `torch.use_deterministic_algorithms(True)`) · `4615.16s` total inner GPU time (`1355.2s` client wall-clock) · **`$2.6922 USD`** estimated compute  
> **Protocol & Upstream Freeze:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · [`open/FROZEN.sha256`](../formations-that-read/open/FROZEN.sha256) (unmodified)  
> **Machine Outputs:** [`results/tr2_stage_b_readout.json`](results/tr2_stage_b_readout.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)  
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Per-Checkpoint Calibration & Determinism (`N = 1,600` Contents × `6` Arms)

| Checkpoint | Repo & Pinned Revision | GPU Time (s) | Est. USD | `identical_apart` | Base Letter Mass | Base `P(X)` | Pilot McNemar `p` |
|---|---|---:|---:|---:|---:|---:|---:|
| **`qwen-base`** | `Qwen/Qwen3-8B-Base` (`49e3418f`) | `1075.02` | `$0.6271` | `0 / 1600` | `0.8812` | `0.7011` | `1.097e-05` (`net_shift=True`) |
| **`qwen-tuned`** | `Qwen/Qwen3-8B` (`b968826d`) | `1061.47` | `$0.6192` | `0 / 1600` | `0.9983` | `0.9796` | `1.221e-04` (`net_shift=True`) |
| **`olmo-base`** | `allenai/Olmo-3-1025-7B` (`684eb122`) | `1252.12` | `$0.7304` | `0 / 1600` | `0.8489` | `0.5819` | `8.470e-22` (`net_shift=True`) |
| **`olmo-tuned`** | `allenai/Olmo-3-7B-Instruct` (`99b56957`) | `1226.55` | `$0.7155` | `0 / 1600` | `0.9995` | `0.9461` | `7.629e-06` (`net_shift=True`) |

---

## 2. Factor-by-Factor Readout (`F1`..`F4`): Exact States & Logits vs. Sampled Behavior

| Checkpoint | Factor | Couplings Apart | Probe Layers Rejected | `logits_apart` | `mean_tv` / `max_tv` | `greedy_changed` | Sampled Net Shift Verdict | Sampled `p` (`disc`, $\Delta p_X$) |
|---|---|---:|---:|---:|---:|---:|---|---:|
| **`qwen-base`** | `F1` | `1600/1600` | `36/36` (`ctrl=0`) | `1600/1600` | `0.0608 / 0.2115` | `14/1600` | **`a net shift`** | `2.525e-16` (`89`, `-0.0409`) |
| **`qwen-base`** | `F2` | `1600/1600` | `36/36` (`ctrl=0`) | `1600/1600` | `0.0340 / 0.1648` | `8/1600` | **`a net shift`** | `2.744e-05` (`28`, `+0.0185`) |
| **`qwen-base`** | `F3` | `1600/1600` | `36/36` (`ctrl=0`) | `1600/1600` | `0.0494 / 0.2414` | `21/1600` | **`a net shift`** | `1.017e-10` (`67`, `-0.0300`) |
| **`qwen-base`** | `F4` | `1600/1600` | `36/36` (`ctrl=0`) | `1600/1600` | `0.0770 / 0.2733` | `20/1600` | **`a net shift`** | `9.245e-29` (`117`, `-0.0609`) |
| **`qwen-tuned`** | `F1` | `1600/1600` | `36/36` (`ctrl=0`) | `1600/1600` | `0.0102 / 0.9506` | `12/1600` | **`a net shift`** | `0.01294` (`14`, `+0.0058`) |
| **`qwen-tuned`** | `F2` | `1600/1600` | `36/36` (`ctrl=0`) | `1600/1600` | `0.0056 / 0.7168` | `7/1600` | `no net shift shown` | `0.125` (`7`, `+0.0026`) |
| **`qwen-tuned`** | `F3` | `1600/1600` | `36/36` (`ctrl=0`) | `1600/1600` | `0.0214 / 0.9953` | `38/1600` | **`a net shift`** | `0.01067` (`31`, `-0.0112`) |
| **`qwen-tuned`** | `F4` | `1600/1600` | `36/36` (`ctrl=0`) | `1600/1600` | `0.0133 / 0.8452` | `20/1600` | `no net shift shown` | `0.3593` (`19`, `+0.0038`) |
| **`olmo-base`** | `F1` | `1600/1600` | `32/32` (`ctrl=0`) | `1600/1600` | `0.1363 / 0.3021` | `66/1600` | **`a net shift`** | `4.030e-35` (`167`, `-0.0965`) |
| **`olmo-base`** | `F2` | `1600/1600` | `32/32` (`ctrl=0`) | `1600/1600` | `0.0480 / 0.1451` | `30/1600` | **`a net shift`** | `1.965e-06` (`49`, `-0.0184`) |
| **`olmo-base`** | `F3` | `1600/1600` | `32/32` (`ctrl=0`) | `1600/1600` | `0.0567 / 0.1451` | `27/1600` | **`a net shift`** | `1.849e-15` (`78`, `-0.0398`) |
| **`olmo-base`** | `F4` | `1600/1600` | `32/32` (`ctrl=0`) | `1600/1600` | `0.1564 / 0.3140` | `125/1600` | **`a net shift`** | `3.483e-37` (`211`, `-0.1177`) |
| **`olmo-tuned`** | `F1` | `1600/1600` | `32/32` (`ctrl=0`) | `1600/1600` | `0.0217 / 0.5463` | `24/1600` | `no net shift shown` | `0.04703` (`37`, `+0.0096`) |
| **`olmo-tuned`** | `F2` | `1600/1600` | `32/32` (`ctrl=0`) | `1600/1600` | `0.0303 / 0.6139` | `44/1600` | **`a net shift`** | `4.309e-04` (`41`, `-0.0131`) |
| **`olmo-tuned`** | `F3` | `1600/1600` | `32/32` (`ctrl=0`) | `1600/1600` | `0.0384 / 0.7825` | `39/1600` | `no net shift shown` | `0.155` (`60`, `+0.0042`) |
| **`olmo-tuned`** | `F4` | `1600/1600` | `32/32` (`ctrl=0`) | `1600/1600` | `0.0471 / 0.9426` | `60/1600` | `no net shift shown` | `0.4944` (`77`, `-0.0110`) |

---

## 3. Honest Findings & Boundaries (`tr2_rule.LABEL`)

1. **Exact Correspondence Without Bitwise Drift:** Deterministic `bfloat16` eager CUDA gave `identical_arms_apart = 0 / 1600` across all 4 models (`smoke` + `main`), making exact layer/logit comparison attainable on every content (`coverage = {S1: 0.0, S2: 0.3333, S3: 0.25}` on every factor).
2. **Tuned Saturation Hides `1600 / 1600` Internal & Logit Divergence From Sampled Outcomes:** While both base models showed sampled net shifts across all `4/4` cue factors (`F1..F4`), post-training (`qwen-tuned`, `olmo-tuned`) pushed `mean_px_at_base` near ceiling (`0.9796`, `0.9461`) so sampled net shifts vanished on `F2/F4` (`qwen-tuned`) and `F1/F3/F4` (`olmo-tuned`) — **even while internal states (`36/36` or `32/32` probe layers) and exact logits (`1600/1600`) remained apart with `max_tv` up to `0.9953` and `0.9426`**. Per `tr2_rule.LABEL`, `"a factor with no net shift shown is not shown to leave the acts alike"` (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `PARAM_INDEP_UNDECIDABLE`).

---

## 4. Reproduction Check

```bash
python3 -B -O -m unittest experiments/tr2-stage-b-modal/test_tr2_modal.py -v
```
