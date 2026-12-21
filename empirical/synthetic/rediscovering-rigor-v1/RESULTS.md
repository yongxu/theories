# `rediscovering-rigor-v1` — Tier-0 Empirical Suite (`author-built`)

> **Date:** 2026-12-21 · **Branch:** `probe/rediscovering-rigor-1221`  
> **Substrate stratum (`empirical/TESTS.md`, `DE-31`):** `author-built` (real public `sklearn.datasets.load_digits` features + controlled shifts / synthetic associative-recall tokens, locally trained small networks on deterministic CPU). **Not** `external-model` LLM or `external-world` neuroscience evidence; adds **zero** rows to `docs/LOOP.md`.  
> **Compute & determinism:** Apple M2 Max, `/Users/ren/miniconda3/bin/python3` (`Python 3.10.9`, `torch 2.1.0.dev20230325`, `numpy 1.23.5`, `scipy 1.10.1`, `sklearn 1.2.2`), **deterministic CPU only** (`torch.use_deterministic_algorithms(True)`, `OMP_NUM_THREADS=1`, `torch.set_num_threads(2)`, `$0.00` GPU). Every experiment ran a timed 1-seed smoke check before freezing `FREEZE-SPEC.json` and completed within `≤ 1` CPU-hour.

---

## Headline Scoreboard (Verbatim Pre-Registered Verdicts)

| Experiment | Target Question | Primary Gate | Verdict | Runtime (s) | `FREEZE-SPEC.json` SHA-256 (prefix) | `results/heldout.json` SHA-256 (prefix) |
|---|---|---|---:|---:|---|---|
| **Exp 3A** (`exp3a_norm_residual/`) | Norm × Residual on 8-D orthogonal nuisance (`L=4,8,12`, 10 seeds) | `F3A2` (`PreNorm` vs `Unconstrained ResNet` at `L=12`) | **`SUPPORTED`** (`+4.36 pp` shield, `p=0.000977`, `10/10` wins) | 2558.2 | `3c9a3204b442…` | `add537216405…` |
| **Exp 1** (`exp1_plasticity/`) | Turn 4 continual plasticity & task-agnostic active probing (20 seeds + 10-seed SGD witness) | `F4a` (CBP/SnP vs `B1_L2`/`B2`/`B3`) & `F4b` (`P3` vs `P1`/`P0`) | **`DEFEATED`** (`F4a` `p=0.834`; `F4b` `P3 AUROC=0.446`; 1A witness `KL=0.0`, `steps 62.7→19.0`) | 1025.6 | `4b86e4bed493…` | `2b90e30f98c3…` |
| **Exp 2** (`exp2_symmetry_breaking/`) | Turn 5 broadcast-scalar symmetry breaking vs pre-training `γ_c` (10 seeds × 4 conds) | `F5crit` (`|γ̂ - γ_c|/γ_c ≤ 25%` & ordering) | **`SUPPORTED`** (`4/4` within `2.0%–20.6%`, `0` order viol.; `F5b` shift payoff **`DEFEATED`**, `p=0.952`) | 1715.0 | `93a77288d1c5…` | `1126b067a21e…` |
| **Exp 3B** (`exp3b_attention_forgetting/`) | Beyond Turn 5 two-phase attention silent forgetting (10 seeds) | Causal Attention Patching (`lift ≥ +0.20`, `p < 0.01`, `B2 < 85%`) | **`DEFEATED`** (`patch_lift = +0.0027` at step 1800, peak `+0.1184` at step 600) | 1943.4 | `596b960a45fd…` | `a3539e687185…` |

**Whole-arc stop rule (`DE-14`):** Not triggered for the entire arc because Exp 2 `F5crit` is `SUPPORTED` (and Exp 3A `F3A2` is `SUPPORTED`). However, per `AGENTS.md#when-to-continue`, the Turn-4 continual-plasticity mechanism claim (`F4a`/`F4b`), the Turn-5 automatic modular-relearning payoff (`F5b`), and pure end-to-end "routing-only silent forgetting" (`Exp 3B`) are honestly recorded as **`DEFEATED`** and closed rather than retuned.

---

## 1. Exp 3A — Norm × Residual Geometry (`exp3a_norm_residual/`)

Direct on-manifold successor to `empirical/synthetic/pt2-revisit/`, removing the off-manifold probe and 1-D radial homogeneity artifact. An 8-D nuisance $v \sim \mathcal{N}(0, I_8)$ independent of digit class is rotated into `load_digits` (`72`-dim input). Phase 1 trains solely on 10-class digit classification (dev seeds select LR by Phase-1 accuracy only, zero probe leakage). Phase 2 freezes the trunk and trains downstream probes + an on-manifold causal shield head $s = [w \cdot v > 0]$. Known priors cited: Neural Collapse (Papyan et al. 2020), i-RevNet (Jacobsen et al. 2018), `ResidualReadout.lean`.

| Architecture (`L=12`, 10 held-out seeds) | Phase-1 Acc | Collateral Digit Flip | Linear $R^2(v)$ | MLP $R^2(v)$ | Causal Shield Acc | `DE-22` `RNC` Flag |
|---|---:|---:|---:|---:|---:|---|
| `prenorm_res` | **0.9692** | 0.0069 | **0.7063** | **0.7462** | **0.8430** | `False` |
| `unconstrained_res` | **0.9701** | 0.0052 | 0.5670 | 0.5920 | 0.7994 | `False` |
| `postnorm_res` | 0.9699 | 0.0069 | 0.5241 | 0.4584 | 0.7519 | `False` |
| `plain_normmlp` | 0.9579 | 0.0160 | -0.0054 | -0.0043 | 0.4989 | `False` |

- **Verdicts:** `F3A2 = SUPPORTED` (Phase-1 accuracy matched `0.9692` vs `0.9701`, shield `+0.0436`, paired one-sided Wilcoxon `p = 0.000977`, `10/10` seed wins; gap widens with depth: `+2.48 pp` at `L=4`, `+3.53 pp` at `L=8`, `+4.36 pp` at `L=12`). `F3A1 = PRENORM_BETTER` (`+9.11 pp` over `postnorm_res`). `plain_erasure = CONFIRMED` (`plain_normmlp` collapses nuisance to `R^2 = -0.004`, shield `49.9%`).
- **Artifacts:** [`exp3a_norm_residual/run.py`](exp3a_norm_residual/run.py), [`FREEZE-SPEC.json`](exp3a_norm_residual/FREEZE-SPEC.json), [`results/heldout.json`](exp3a_norm_residual/results/heldout.json).

---

## 2. Exp 1 — Rebuilt Turn 4: Plasticity & Active Probing (`exp1_plasticity/`)

Tests (1A) the exact zero-KL ReLU-rescaling witness under plain SGD (R3; known Dinh 2017 / Jacot 2018 parameterization geometry) and (1B) 4-pre-shift continual reversal on noisy `load_digits` (`σ = 0.20`, 4 shifted / 6 untouched classes, 20 held-out seeds), comparing `M_Plastic_SnP` and `M_Plastic_CBP` against dumb baselines (`B1_L2`, `B2_LR_Reheat`, `B3_IsoNoise`) and a strictly **task-agnostic** random-label black-box micro-probe (`P3`, zero Phase-2 labels/classes).

- **Part 1A Exact Zero-KL Witness (10 seeds, plain SGD):**
  - `max_passive_kl = 0.0` identically across all `α ∈ {0.25, 1.0, 4.0}`.
  - `α = 1.0`: `eNTK = 3,855`, `P3_active_kl = 0.760`, `steps_to_85 = 62.7`, final shifted acc `0.9597`.
  - `α = 0.25 / 4.0`: `eNTK = 22,363 / 19,357` (`5.0–5.8×`), `P3_active_kl = 7.054 / 7.508` (`9.3–9.9×`), `steps_to_85 = 19.0 / 19.0` (`3.3×` faster!), final shifted acc `0.9782 / 0.9718`.
  - Pre-registered final-accuracy spread bar (`> 0.05`) gives `SANITY_CHECK_WEAK` (`spread = 0.0185`) because 40 epochs allowed `α=1.0` to catch up after a `3.3×` slower transient.
- **Part 1B Continual Plasticity (`20` held-out seeds, `DE-17` summed over 20 seeds):**

| Arm | Phase-1 Acc | Phase-2 Shifted Acc | Steps to 85% | Untouched Acc | Dormant Frac | `DE-17` Shifted (`1→1 / 1→0 / 0→1 / 0→0`) | `DE-17` Untouched (`1→1 / 1→0 / 0→1 / 0→0`) |
|---|---:|---:|---:|---:|---:|---|---|
| `M_Rigid_Std` | 0.9622 | 0.9713 | 69.35 | 0.9543 | 0.4154 | `15 / 9 / 4181 / 115` | `6101 / 75 / 64 / 220` |
| `M_Plastic_SnP` | 0.9639 | 0.9757 | 40.85 | 0.9574 | 0.2078 | `11 / 17 / 4204 / 88` | `6138 / 47 / 47 / 228` |
| `M_Plastic_CBP` | 0.9673 | 0.9771 | 38.00 | 0.9560 | 0.0064 | `5 / 5 / 4216 / 94` | `6121 / 72 / 55 / 212` |
| **`B1_L2` (baseline)** | 0.9659 | **0.9782** | **38.00** | **0.9577** | 0.3701 | `10 / 13 / 4216 / 81` | `6143 / 50 / 44 / 223` |
| `B2_LR_Reheat` | 0.9622 | 0.9671 | 40.85 | 0.9540 | 0.4154 | `12 / 12 / 4166 / 130` | `6076 / 100 / 87 / 197` |
| `B3_IsoNoise` | 0.9560 | 0.9750 | 62.70 | 0.9563 | 0.4141 | `24 / 6 / 4188 / 102` | `6070 / 65 / 108 / 217` |

- **Verdicts:** **`F4a = DEFEATED`** (plain `B1_L2` matched `M_Plastic_CBP` on `steps_to_85 = 38.0` and edged it out on final shifted accuracy `0.9782` vs `0.9771`, Wilcoxon `p_acc = 0.834`, `p_steps = 1.0`). **`F4b = DEFEATED`** (`P3_active_kl` AUROC `0.4455` vs `P1_input_sens_kl` `0.5088`, bootstrap `p = 0.7345`; `P2` white-box max `0.6336`; `P0` max `0.5816` — all arms achieved `97%+` shifted accuracy, leaving no large continual collapse regime to separate).
- **Artifacts:** [`exp1_plasticity/run.py`](exp1_plasticity/run.py), [`FREEZE-SPEC.json`](exp1_plasticity/FREEZE-SPEC.json), [`results/heldout.json`](exp1_plasticity/results/heldout.json).

---

## 3. Exp 2 — Rebuilt Turn 5: Broadcast-Scalar Symmetry Breaking (`exp2_symmetry_breaking/`)

Directly implements Phase-1 `SymmetrySplitting.lean` (T5.0/T5.1, `#27` §3) and R1–R2: $m \in \{2, 3\}$ identical tanh units on whitened `load_digits` PCA-10 trained strictly by **antithetic broadcast-scalar node perturbation** (`private_np`, zero per-unit backprop, exact symmetric init), sweeping weight decay $\gamma$ across 17 log-spaced points against the pre-training implicit fixed point $\gamma_c$ solved in `results/theory.json` BEFORE any training.

| Condition | Pre-Training $\gamma_c$ | `private_np` $\hat{\gamma}$ | Rel. Error (`≤25%`) | `common_np` Max Spread | `DE-16` `tinybias_gd` $\hat{\gamma}$ (Rel. Err) |
|---|---:|---:|---:|---:|---:|
| `m=2, ρ=0.0` | `0.24882` | **`0.24377`** | **2.03%** | `0.0000` | `0.23039` (7.41%) |
| `m=2, ρ=0.5` | `0.25713` | **`0.20424`** | **20.57%** | `0.0000` | `0.20121` (21.75%) |
| `m=3, ρ=0.0` | `0.16588` | **`0.17524`** | **5.64%** | `0.0000` | `0.15472` (6.73%) |
| `m=3, ρ=0.5` | `0.17142` | **`0.15057`** | **12.16%** | `0.0000` | `0.14040` (18.09%) |

- **Primary Verdict (`F5crit`):** **`SUPPORTED`** (`4/4` conditions within `< 25%` of pre-registered $\gamma_c$, `0` ordering violations across the $1/m$ scaling from `m=2` to redundant `m=3`). `common_sanity = OK` (exact `0.0` spread everywhere).
- **`DE-16` Honesty (`tinybias_gd`):** Deterministic `51:49` initial bias + full-batch GD hits the **same** $\gamma_c$ boundary (`6.7%–21.8%` rel. error). Thus the **transverse Hessian instability $\gamma < \gamma_c$** governs the phase boundary regardless of asymmetry source; private exploration noise specifically enables escape from an *exact* symmetric start (where `common_np` remains strictly locked).
- **Secondary Payoff (`F5b` — Localized Regime-A Shift at `γ = 0.5 γ_c`, `m=2, ρ=0`):** **`DEFEATED` / NULL.** Untouched Regime-B retention: `private_np` `0.9176 → 0.8283` (`DE-17`: `1→1=2100, 1→0=396, 0→1=153, 0→0=71`) vs `common_np` `0.9187 → 0.8316` (`DE-17`: `1→1=2105, 1→0=394, 0→1=157, 0→0=64`; Wilcoxon `p = 0.952`). Breaking weight symmetry under a shared additive scalar loss does **not** automatically confer interference-free modular relearning.
- **Comparator (`inhibit_np`, `γ = 1.5 γ_c`):** `β = 0.0 / 0.1 / 1.0` gives mean spread `0.083 / 0.084 / 0.144` (`CRSI = 0.028` across all three).
- **Artifacts:** [`exp2_symmetry_breaking/run.py`](exp2_symmetry_breaking/run.py), [`results/theory.json`](exp2_symmetry_breaking/results/theory.json), [`FREEZE-SPEC.json`](exp2_symmetry_breaking/FREEZE-SPEC.json), [`results/heldout.json`](exp2_symmetry_breaking/results/heldout.json).

---

## 4. Exp 3B — Attention Routing & Silent Forgetting (`exp3b_attention_forgetting/`)

Two-phase associative-recall forgetting on a 2-layer causal Transformer (`d_model=48, n_head=4`, 10 held-out seeds): Phase A trains 50/50 balanced (`CUE_RARE` vs random distractor at `pos 0`) to `≥99.8%` on both rules; Phase B trains 1800 steps on 0% rare (100% default with random distractor at `pos 0`), testing **Causal Attention Patching** (splicing Phase-A attention weights onto frozen Phase-B `W_V`/MLP weights) vs `B1_ValueErasure_Null` (`wd=0.40`), `B2_InferenceTempOnly`, and `B3_FixedPool_MLP`.

- **Held-out Summary (10 seeds, step 1800):**
  - Phase A: `def_acc = 0.9982`, `rare_acc = 0.9990`.
  - Phase B: `def_acc = 0.9996`, `rare_acc = 0.0008` (`DE-17 A→B`: `1→1=4, 1→0=5111, 0→1=0, 0→0=5`).
  - **Causal Attention Patching:** `patched_rare = 0.0035`, **`patch_lift = +0.0027`** (`DE-17 B→patched`: `1→1=3, 1→0=1, 0→1=15, 0→0=5101`, Wilcoxon `p = 0.0328`).
  - **Mid-trajectory trace (10-seed mean):** `step 300`: `0.6207 → 0.7174` (`+0.0967`); `step 600`: `0.1648 → 0.2832` (**peak `+0.1184`**); `step 900`: `0.0346 → 0.1141` (`+0.0795`); `step 1200`: `0.0113 → 0.0398` (`+0.0285`); `step 1800`: `0.0008 → 0.0035` (`+0.0027`).
  - **Baselines:** `B2_InferenceTempOnly` best rare acc `0.0705` (`6.98%` recovery); `B1_erasure` `0.0006 → 0.0006` (`lift = 0.0`); `B3_FixedPool_MLP` `0.7631 → 0.1436`.
- **Verdict:** **`DEFEATED`** — In an unconstrained end-to-end Transformer, forgetting an absent rare rule is **not** pure silent routing starvation; routing drift contributes at most a modest mid-trajectory component (`+11.8 pp` at step 600) while downstream `W_V`/MLP overwriting erases the rare-rule circuit completely by step 1800.
- **Artifacts:** [`exp3b_attention_forgetting/run.py`](exp3b_attention_forgetting/run.py), [`FREEZE-SPEC.json`](exp3b_attention_forgetting/FREEZE-SPEC.json), [`results/heldout.json`](exp3b_attention_forgetting/results/heldout.json).

---

## Reproduction & Verification

```bash
# Re-verify every FREEZE-SPEC.json SHA-256 against code and held-out JSON (0 training)
/Users/ren/miniconda3/bin/python3 -B -c "
import json
from pathlib import Path
import common
for d in ['exp3a_norm_residual','exp1_plasticity','exp2_symmetry_breaking','exp3b_attention_forgetting']:
    res = json.loads(Path(d, 'results/heldout.json').read_text())
    assert res['freeze_spec_sha256'] == common.sha256_file(Path(d, 'FREEZE-SPEC.json'))
    spec = json.loads(Path(d, 'FREEZE-SPEC.json').read_text())
    for rel, digest in spec['code_sha256'].items():
        assert common.sha256_file(Path(rel)) == digest
print('ALL_4_FREEZE_SPECS_MATCH')
"
```
