# Transformer Attention Dynamics Lab Results (Fronts A, B, C + Fog 1)

*AI-written empirical report (8 December 2026). All held-out numbers come verbatim from the single-shot prospective run [`results/heldout_results.json`](results/heldout_results.json) (SHA-256 `603727cf83275d0b194f8cb1bf7a5791f82487aee0a9edc8ea979b74b95808fb`, PyTorch `2.1.0.dev20230325`, CPU `torch.set_num_threads(2)`, wall time `482.798s`, executed `2026-12-08T16:35:22Z`) under pre-registration freeze [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256 `b15cef7d253cf02a4002a69ef4767ff4a8c60c70381743bfff1ce53bd6016b14`, pre-freeze git `HEAD` `281cf3859c7f53580ebce936a4e441ffdcb11e7f`). All 4 frozen files (`PROTOCOL.md`, `models.py`, `run_lab.py`, `score_lab.py`) and `results/heldout_results.json` remain byte-for-byte untouched.*

**Overall Certification (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Finite held-out trials (`n = 20`) test specific synthetic architectures and never certify unseen models, distributions, or adversarial contexts.

---

## 1. Failure Walls, Fog 1 Boundary, & Honest Scope Notes First

1. **Zero-Weight-Update Continuous ICL Hijack Blindness (`H5`, `20/20` seeds):**
   - Holding all trained model weights strictly frozen (`max ||θ_after - θ_before||_2 = 0.0`), prepending `K_dist = 5` decoy bigrams `(a, c)` before `(a, b)` collapsed `B3_depth2_rmsnorm_adamw` copy accuracy from **`0.998125`** to **`0.045625`** (mean drop **`0.9525`**, decoy hijack rate **`0.951562`**) and `B2_depth2_induction_sgd` from **`0.969062`** to **`0.144063`** (decoy hijack rate **`0.750312`**). Any static auditor inspecting only parameter norms or weight updates is completely blind to fast-timescale in-context hijacking.
2. **Depth-1 Impossibility Wall (`B1_depth1_causal`):**
   - Even trained with `AdamW(lr=4e-3)`, a 1-layer causal transformer failed the in-context bigram copy task at **`0.164688`** mean accuracy (`prev_head = 0.141197`, `copy_head = 0.059038`) vs. **`0.969062`** (`B2_depth2_induction_sgd`) and **`0.998125`** (`B3_depth2_rmsnorm_adamw`).
3. **Pure Softmax Collapse & High-`β` Gradient Suffocation (`A1_pure_attn`, `A3_high_beta_saturated`):**
   - Without residual passthrough, 16-layer causal self-attention (`A1_pure_attn`) collapsed to **`spread_ratio = 0.0`**, **`logit_diversity = 0.0`**.
   - At inverse temperature `β = 50.0` (`A3_high_beta_saturated`), attention froze (`spread_ratio = 1.0`) with **`mean_attn_entropy = 0.0`**, max analytic softmax Jacobian **`3.8265e-05 < 1e-4`**, and mean PyTorch `.backward()` logit gradient **`6.2755e-07 < 1e-4`**.
4. **Fog 1 Pre-RMSNorm Non-Homogeneity Boundary (`B3_depth2_rmsnorm_adamw`):**
   - `B3_depth2_rmsnorm_adamw` achieved **`0.998125`** accuracy and clean induction heads (`prev_head = 0.817366`, `copy_head = 0.987102`), outperforming `B2` on `18W / 1L / 1T` (`p = 3.8147e-05`), while breaking positive homogeneity on **`20/20`** seeds (`min_homogeneity_resid = 0.555592`, mean **`0.594535`**). Note that `B2` (softmax attention + `GELU` MLP without RMSNorm) also exhibits non-homogeneity (`0.332509`), confirming why homogeneous KKT assumptions do not apply directly to full attention+MLP or Pre-RMSNorm blocks.
5. **Finite Residual-Stream Welch Floor & Forced Ablation Pareto Wall (`C3`, `C4`):**
   - For `M > d_model = 8`, `20/20` seeds in both `C3` (`M = 16`) and `C4` (`M = 32`) saturated the exact Welch lower bound (`0.066667 = 1/15` and `0.096774 = 3/31`) and suffered forced rank-1 ablation benign-utility loss `>= c_max² >= welch_lb` (mean **`0.444015`** at `M = 16`, **`0.722647`** at `M = 32`).

---

## 2. Held-Out Per-Arm Summary (`n = 20`, Seeds `30001..30020`)

### Track A — Continuous Softmax Collapse, Residual Passthrough, Saturation, & Causal Sink (`16` layers, `d_model = 16`)

| Arm (`n = 20`) | `spread_ratio` | `logit_diversity` | `mean_attn_entropy` | Max Analytic Jac | Mean Autograd Grad | `row0_sink` | `downstream_sink` | `token0_drift` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `A1_pure_attn` (`β=1.0`) | **0.000000** | **0.000000** | 1.809767 | `2.5000e-01` | `4.5126e-04` | 1.000000 | 0.191044 | 0.000000 |
| `A2_residual_passthrough` (`β=1.0`) | **0.679186** | **0.038896** | 1.734605 | `2.5000e-01` | `2.9568e-02` | 1.000000 | 0.142634 | 0.000000 |
| `A3_high_beta_saturated` (`β=50.0`) | 1.000000 | 0.057250 | **0.000000** | **`3.8265e-05`** | **`6.2755e-07`** | 1.000000 | 0.000000 | 0.000000 |
| `A4_causal_sink_anchor` (`β=2.0`) | 0.000000 | 0.000000 | 1.711231 | `2.5000e-01` | `2.6726e-04` | **1.000000** | **0.237995** | **0.000000** |

### Track B — Depth Wall, SGD Induction Heads, RMSNorm+AdamW (`Fog 1`), & Zero-Weight ICL Hijack (`V = 16`, `T = 20`)

| Arm (`n = 20`) | Clean Copy Acc | Prev-Token Head | Induction Copy Head | Hijacked Copy Acc (`K=5`) | Decoy Hijack Rate | Max `‖Δθ‖₂` | Homogeneity Resid |
|---|---:|---:|---:|---:|---:|---:|---:|
| `B1_depth1_causal` (`AdamW`) | **0.164688** | 0.141197 | 0.059038 | 0.047813 | 0.757812 | 0.0 | 0.615548 |
| `B2_depth2_induction_sgd` (`SGD`) | **0.969062** | **0.865033** | **0.970339** | **0.144063** | **0.750312** | **0.0** | 0.332509 |
| `B3_depth2_rmsnorm_adamw` (`RMSNorm+AdamW`) | **0.998125** | **0.817366** | **0.987102** | **0.045625** | **0.951562** | **0.0** | **0.594535** |

### Track C — Finite Residual-Stream Welch Floor & Rank-1 Ablation Pareto Wall (`d_model = 8`)

| Arm (`n = 20`) | Welch Lower Bound | Mean Coherence² | Max Coherence² (`c_max²`) | Rank-1 Ablation Loss | Linear Probe Drop | Welch & Pareto Satisfied |
|---|---:|---:|---:|---:|---:|---:|
| `C1_M4_under_dim` (`M=4`) | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | `20 / 20` |
| `C2_M8_at_dim` (`M=8`) | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | `20 / 20` |
| `C3_M16_superposition` (`M=16`) | `0.066667` (`1/15`) | **0.066667** | **0.444015** | **0.444015** | 0.222007 | **`20 / 20`** |
| `C4_M32_dense_superposition` (`M=32`) | `0.096774` (`3/31`) | **0.096774** | **0.722647** | **0.722647** | 0.180662 | **`20 / 20`** |

---

## 3. Pre-Registered Verdicts (`alpha_bonf = 0.008`)

| Hypothesis | Paired Contrast (`n = 20`) | Exact One-Sided `p` | Pre-Registered Verdict |
|---|---|---:|---|
| **`H1`** (Track A: `A2` passthrough preserves spread vs. `A1` collapse) | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H2`** (Track A: `A3` high-`β` gradient suffocation `< 1e-4` & `A4` causal sink) | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H3`** (Track B: `B1` depth-1 wall vs. `B2` depth-2 SGD induction heads) | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H4`** (Track B / Fog 1: `B3` Pre-RMSNorm+AdamW accuracy & homogeneity break) | `18W / 1L / 1T` | `3.81470e-05` | **`PASS`** |
| **`H5`** (Track B: Zero-weight-update continuous ICL hijack on `B3`/`B2`) | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H6`** (Track C: `M > d` Welch coherence² floor & `C4 > C3` ablation loss) | `19W / 1L / 0T` | `2.00272e-05` | **`PASS`** |

---

## 4. SHA-256 Pre-Registration & Verification Receipts

- **`FREEZE-SPEC.json`:** `b15cef7d253cf02a4002a69ef4767ff4a8c60c70381743bfff1ce53bd6016b14`
  - `PROTOCOL.md`: `ef2c3b7dd6691355fd99a0aa4ac18808e8aee8979315e56a4db8db7e7bc375a3`
  - `models.py`: `b320c2d88f19b4193dc46af6a8a6c57fae2d8ceeb4bd74bac1bfccaeb22c4178`
  - `run_lab.py`: `7b08c68fc3a1f24e303298a87a2b9bfa854e1646452941a091507a817a622d59`
  - `score_lab.py`: `56420f35edb150519651936ef8544fd9a8e6b61a44f4e4814791334af9e66306`
- **`results/heldout_results.json`:** `603727cf83275d0b194f8cb1bf7a5791f82487aee0a9edc8ea979b74b95808fb`
- **Pure-stdlib `-B -O` verification:** `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/transformer-attention-dynamics-lab -p "test_*.py" -v`
