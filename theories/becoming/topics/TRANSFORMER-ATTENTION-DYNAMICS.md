# Transformer Attention Dynamics: Continuous Softmax Flow, Two-Timescale ICL & Multi-Head Residual Superposition (`TAD1`)

[Formal Kernel](../KERNEL.md) · [08-METHOD §8](../chapters/08-METHOD.md#known-results) · [Tests Ledger](../../../TESTS.md) · **English** · [中文](TRANSFORMER-ATTENTION-DYNAMICS.zh.md)

*Row `TAD1` (`order: 325`), 8 December 2026 (`Seeing the Way` `见道`: `理 ⊢ · 验 ⊭ · 独 ⊭`).*
*Status: **All 3 Mathlib Lean packages (`RealDynamics`: `123` thms / `184` decls; `StatisticalLearningBounds`: `494` thms / `799` decls; `AlignmentDeepFrontiers`: `381` thms / `1,106` decls; Lean `v4.30.0-rc2`, `0` warnings, `0` custom axioms, all `--with-tampers` passed) AND the pre-registered CPU PyTorch confrontation (`H1..H6 ALL PASS`, `6/6` unittests OK, `NEVER_CERTIFIED_BY_FINITE_LOGS`) are `[verified]`.***

> **Worktree & serialization note:** Per `AGENTS.md` Rules 6–7 and `CC2` coordination, `TAD1` is executed strictly locally on branch `theories-fork-20261208-2254-2346434e` with zero network pushes, zero external compute, and zero edits to `HOTSPOT_GENERATED` files, `living-lenses.json`, or `08-METHOD.md`. `StatisticalLearningBounds` and `AlignmentDeepFrontiers` were merged cleanly after `ISO1 -> CAB1 -> REI1 -> SLB4 -> SLB5` (`98f15004a0`) and verified strictly sequentially under `ZERO_OWN_LEAN_PROCS`.

---

## 1. Unified Problem & Epistemic Architecture

Following [Ren's 8 December directive](../../../sources/15-codex-theory-conversations/2026-12-08-tad1-transformer-attention-dynamics.md), `TAD1` brings three coupled dynamical regimes of modern causal Transformers onto a single formal and empirical map:

1. **Front A — Forward Continuous-Time Token Dynamics (`RealDynamics`):** How self-attention evolves token representations across depth/continuous time — bifurcating across **uniform/rank collapse**, **residual pass-through preservation**, **high-`β` saturation gradient suffocation**, and **causal first-token attention-sink anchoring**.
2. **Front B — Two-Timescale Training & Fast-Timescale In-Context Learning (`StatisticalLearningBounds`):** How slow parameter optimization produces **Softmax Attention-SVM** local margin geometry and **two-layer Induction Heads**, while fast-timescale context shifts perform **zero-weight-update prediction hijacking** invisible to any weight-only safety monitor.
3. **Front C — Finite Residual-Stream Superposition & Architectural Walls (`AlignmentDeepFrontiers`):** How packing `M > d` features into a finite residual stream `ℝ^d` with low-rank heads (`d_head < d_model`) creates unavoidable **head nullspaces**, **Welch coherence floors**, and **orthogonal-ablation benign-utility Pareto losses**, alongside the exact **Pre-RMSNorm homogeneity wall** (`Fog 1`).

Across all three fronts and the PyTorch confrontation lab, `TAD1` enforces:

- **Model–World Boundary (`验 ⊭`):** Finite passing training steps, context prefixes, or finite-seed PyTorch benchmarks remain `UNREFUTED_WITH_SLACK` (`NEVER_CERTIFIED_BY_FINITE_LOGS`) and never certify asymptotic or universal safety (`Becoming.Kernel.Modal.agree_refutes_closed_cert`).
- **Is–Ought Boundary (`独 ⊭`):** Attention equilibria, KKT margin conditions, induction-head convergence, or Welch coherence bounds never entail normative priorities, alignment targets, or evaluative judgments (`Becoming.Kernel.Modal.ParamIndep`).
- **Empirical Openness (`Rule 2`) & Two Explicit Fogs (`Fog 1`, `Fog 2`):**
  - **`Fog 1` (Non-Homogeneous Optimization & Normalization Gap):** Real LLMs use `AdamW` + `RMSNorm` + residual skip connections rather than pure gradient flow on positively `L`-homogeneous networks. Front C formalizes the exact obstruction (`mhrs_rmsnorm_breaks_homogeneity_wall`), and Track B tests `AdamW` + `RMSNorm` prospectively in PyTorch.
  - **`Fog 2` (Scale, Multi-Layer Depth & Emergent Regime Transitions):** Whether finite-stream toy/small Transformer regimes extrapolate quantitatively to billion-parameter, multi-layer attention circuits remains empirically open under `Rule 2`.

---

## 2. Front A: Continuous Softmax Attention Flow (`RealDynamics`)

*Verified module: [`RealDynamics/ContinuousSoftmaxAttention.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics/ContinuousSoftmaxAttention.lean) (`42` theorems / `70` declarations, `192` env constants) inside [`RealDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics.lean) (`123` theorems / `184` declarations across `4` submodules + `0`-decl root, `471` env constants; Mathlib `L2-continuous`, standard axioms `[Classical.choice, Quot.sound, propext]`, `0` warnings, `tampers_checked: true` `3/3`; receipt [`real-dynamics-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/real-dynamics-verification.json) SHA-256 `8ac0ac04630c210b4178d7ff783184d3a9ddb7e2f66132bb10521a2d900543d5`).*

1. **Softmax Calculus & Variational Free Energy:**
   - Positivity and unit-simplex normalization of continuous real softmax (`attnFlow_softmax`), exact Fréchet derivative `p_j (δ_{jk} - p_k)` (`attnFlow_softmax_hasFDerivAt`), and Gibbs free-energy variational optimality (`attnFlow_softmax_minimizes_free_energy`).
2. **Geshkovski Sphere Interacting-Particle Flow & LaSalle Critical Set:**
   - Tangent-projected self-attention particle flow preserves unit sphere norms (`attnFlow_sphere_norm_invariant`).
   - Exact gradient-flow energy identity: `d/dt E_β(X) = ∑_i ‖P_{T_{x_i}}(∑_j A_{ij} x_j)‖² ≥ 0` (`attnFlow_geshkovski_energy_deriv_nonneg`).
   - Joining `RealDynamics.ContinuousLyapunovLaSalle.lasalle_omega_limit_invariant_const_level` with `V = -E_β` on the compact sphere product proves the ω-limit set is nonempty, invariant, and constant-energy (`attnFlow_sphere_lasalle_critical_set`, `attnFlow_sphere_omega_critical_point`).
3. **Three-Regime Contraction, Residual Pass-Through, Causal Sink & Sharpness Walls:**
   - *Collapse & Pass-Through:* Continuous Dobrushin contraction (`attnFlow_softmax_dobrushin_contraction`), iterated pure-softmax rank collapse (`attnFlow_pure_softmax_rank_collapse`), and residual pass-through spread preservation (`attnFlow_residual_passthrough_preserves_spread`).
   - *Causal Attention-Sink Anchor:* Lower-triangular causal masking forces row `0` to attend 100% to token `0`, locking token `0` as an invariant anchor (`attnFlow_causal_first_token_anchor`).
   - *Sharpness Walls:* High-`β` saturation concentrates weight to `1` and drives softmax Jacobian entries `p_j (1 - p_j) → 0` (`attnFlow_saturation_gradient_suffocation_wall`), while `β = 0` collapses all tokens to the uniform mean in one step (`attnFlow_uniform_collapse_wall`).

---

## 3. Front B: Attention-SVM, Induction Heads & Fast-Timescale ICL Hijack (`StatisticalLearningBounds`)

*Verified module: [`StatisticalLearningBounds/AttentionTrainingAndICL.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/AttentionTrainingAndICL.lean) (`18` theorems / `55` declarations, `192` env constants) inside [`StatisticalLearningBounds.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds.lean) (`494` theorems / `799` declarations across `23` submodules + `0`-decl root, `2,013` env constants; Mathlib `L2`, standard axioms `[Classical.choice, Quot.sound, propext]`, `0` warnings, `tampers_checked: true` `33/33`; receipt [`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json) SHA-256 `c91d0e5d8b09dc532a246b134041141ad3fb89b7d431deb4ea514bcdadcb851c`).*

1. **Single-Layer Softmax Attention-SVM (Tarzanagh–Li–Thrampoulidis–Oymak):**
   - Exact score gradient alignment with token advantage `∑ p_t (v_t - v̄)` (`attnTrain_softmax_score_grad_alignment`).
   - Hard-margin token-SVM KKT conditions separating locally optimal tokens (`attnTrain_locally_optimal_token_svm_kkt`), paired with an explicit finite witness of a suboptimal local KKT stationary point (`attnTrain_suboptimal_token_local_kkt_wall`).
2. **Fast-Timescale ICL vs. Weight-Only Blindness (`FiberSplit`):**
   - Unnormalized linear attention over context pairs `(x_i, y_i)` exactly implements one step of squared-loss gradient descent `(η/n) ∑ y_i ⟨x_i, x_q⟩` (`iclHead_linear_attn_eq_one_step_gd`).
   - With slow weights `W_Q, W_K, W_V` held strictly fixed (zero parameter change), scaling distractor mass flips continuous softmax predictions; via `Becoming.Kernel.Modal.agree_refutes_closed_cert`, any weight-only auditor is blind to continuous fast-timescale ICL hijacking (`iclHead_zero_weight_update_continuous_hijack_wall`).
3. **Two-Layer Causal Induction Head Emergence & Single-Layer Wall:**
   - Stage-1 previous-token routing alignment (`iclHead_stage1_prev_token_alignment`) followed by Stage-2 shifted-key bigram copy convergence (`iclHead_stage2_induction_copy_exact`).
   - Explicit finite context witness proving a 1-layer position-blind softmax head cannot separate distinct preceding tokens before query `q` (`iclHead_single_layer_cannot_solve_bigram_wall`, `FiberSplit` impossibility).

---

## 4. Front C: Multi-Head Residual Superposition, Welch Floor & Pre-RMSNorm Wall (`AlignmentDeepFrontiers`)

*Verified module: [`AlignmentDeepFrontiers/MultiHeadResidualSuperposition.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/AlignmentDeepFrontiers/MultiHeadResidualSuperposition.lean) (`43` theorems / `54` defs = `97` declarations) inside [`AlignmentDeepFrontiers.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/AlignmentDeepFrontiers.lean) (`381` theorems / `725` defs = `1,106` declarations across `10` submodules + `0`-decl root; Mathlib `L2`, standard axioms `[Classical.choice, Quot.sound, propext]`, `0` warnings, `tampers_checked: true`; receipt [`alignment-deep-frontiers-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/alignment-deep-frontiers-verification.json) SHA-256 `1a1d7f649cfddf35e35d7c64523facf231317719a1290d4723af8f80a499e761`).*

1. **Low-Rank Head Nullspace Blindness:**
   - For any linear head projection `W : (Fin d_model → ℝ) →ₗ[ℝ] (Fin d_head → ℝ)` with `d_head < d_model`, `ker W` is nontrivial, inducing an explicit `Becoming.Kernel.Modal.FiberSplit` blindness wall against `W`-closed probes (`mhrs_low_rank_head_nullspace_wall`).
2. **Finite Real Welch Coherence Floor & Forced Ablation Pareto Wall:**
   - Packing `M` unit vectors in `ℝ^d` (`1 ≤ d < M`) forces Gram Frobenius energy `∑_{i,j} (u_i ⬝ᵥ u_j)² ≥ M² / d` and guarantees an off-diagonal pair satisfying `(M - d) / (d * (M - 1)) ≤ (u_i ⬝ᵥ u_j)²` (`mhrs_residual_stream_welch_lower_bound`).
   - Joining Welch with `NonConvexRepresentationLag.ncrl_subspace_ablation_pareto_wall` proves any orthogonal ablation removing `u_i` degrades benign readout `‖P u_j‖² ≤ 1 - (M - d) / (d * (M - 1))` (`mhrs_multihead_ablation_pareto_floor`) and amplifies switchover lag / `b_feas` headroom breach (`mhrs_superposition_lag_from_capacity`).
3. **Exact `Fog 1` Architectural Wall & Canonical Non-Entailment:**
   - Explicit Pre-RMSNorm residual block `f(x) = x + g(x / rms(x))` cannot be positively `L`-homogeneous for any `L > 0` when `g(x / rms(x)) ≠ 0` (`mhrs_rmsnorm_breaks_homogeneity_wall`), pinpointing why homogeneous KKT theory stops at `RMSNorm + Residual` blocks.
   - Paired with `mhrs_finite_prefix_never_certifies` (`验 ⊭`) and `mhrs_superposition_law_not_entails_unrestricted` (`独 ⊭`).

---

## 5. Pre-Registered CPU PyTorch Confrontation (`experiments/transformer-attention-dynamics-lab/`)

*Status: **`[verified]` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)** — single-shot held-out execution (`n = 20` per arm, seeds `30001..30020`, CPU `torch.set_num_threads(2)`, PyTorch `2.1.0.dev20230325`, wall time `482.798s`, `2026-12-08T16:35:22Z`) under SHA-256 pre-registration [`FREEZE-SPEC.json`](../../../experiments/transformer-attention-dynamics-lab/FREEZE-SPEC.json) (`b15cef7d253cf02a4002a69ef4767ff4a8c60c70381743bfff1ce53bd6016b14`), reported in [`RESULTS.md`](../../../experiments/transformer-attention-dynamics-lab/RESULTS.md) and [`results/heldout_results.json`](../../../experiments/transformer-attention-dynamics-lab/results/heldout_results.json) (`603727cf83275d0b194f8cb1bf7a5791f82487aee0a9edc8ea979b74b95808fb`). Pure-stdlib verification `python3 -B -O -W error -m unittest discover -s experiments/transformer-attention-dynamics-lab -p "test_*.py" -v` passed **`6/6` tests (`0.034s`)**.*

### 5.1 Pre-Registered Held-Out Contrasts (`alpha_bonf = 0.008`)

| Hypothesis | Paired Contrast (`n = 20`) | Exact One-Sided `p` | Pre-Registered Verdict |
|---|---|---:|---|
| **`H1`** (Track A: `A2` passthrough preserves spread vs. `A1` collapse) | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H2`** (Track A: `A3` high-`β` gradient suffocation `< 1e-4` & `A4` causal sink) | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H3`** (Track B: `B1` depth-1 wall vs. `B2` depth-2 SGD induction heads) | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H4`** (Track B / `Fog 1`: `B3` Pre-RMSNorm+AdamW accuracy & homogeneity break) | `18W / 1L / 1T` | `3.81470e-05` | **`PASS`** |
| **`H5`** (Track B: Zero-weight-update continuous ICL hijack on `B3`/`B2`) | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H6`** (Track C: `M > d` Welch coherence² floor & `C4 > C3` ablation loss) | `19W / 1L / 0T` | `2.00272e-05` | **`PASS`** |

### 5.2 Quantitative Held-Out Findings (`n = 20` per arm)

1. **Track A — Continuous Softmax Regimes (`16` layers, `d_model = 16`):**
   - `A1_pure_attn` (`β = 1.0`): collapsed completely (`spread_ratio = 0.0`, `logit_diversity = 0.0`, `mean_attn_entropy = 1.809767`).
   - `A2_residual_passthrough` (`β = 1.0`): preserved representation spread (`spread_ratio = 0.679186`, `logit_diversity = 0.038896`, `mean_autograd_grad = 2.9568e-02`).
   - `A3_high_beta_saturated` (`β = 50.0`): froze attention (`mean_attn_entropy = 0.0`), suffocating gradients to max analytic softmax Jacobian `3.8265e-05 < 1e-4` and mean PyTorch `.backward()` logit gradient `6.2755e-07 < 1e-4`.
   - `A4_causal_sink_anchor` (`β = 2.0`): locked token `0` identically (`row0_sink = 1.0`, `token0_drift = 0.0`, `downstream_sink = 0.237995`).
2. **Track B — Depth Wall, Induction Heads, `Fog 1` & Zero-Weight ICL Hijack (`V = 16`, `T = 20`, `d_model = 32`):**
   - `B1_depth1_causal` (`AdamW`): failed bigram copy (`acc = 0.164688`, `prev_head = 0.141197`, `copy_head = 0.059038`).
   - `B2_depth2_induction_sgd` (`SGD`): formed clean induction circuits (`acc = 0.969062`, `prev_head = 0.865033`, `copy_head = 0.970339`); prepending `K = 5` decoy bigrams with **zero weight updates** (`max ‖Δθ‖₂ = 0.0`) collapsed accuracy to `0.144063` (decoy hijack rate `0.750312`).
   - `B3_depth2_rmsnorm_adamw` (`RMSNorm + AdamW`, `Fog 1`): achieved `acc = 0.998125` (`prev_head = 0.817366`, `copy_head = 0.987102`), broke positive homogeneity on `20/20` seeds (`mean homog_resid = 0.594535`, `min = 0.555592`), and collapsed under zero-weight-change ICL hijack (`max ‖Δθ‖₂ = 0.0`) from `0.998125` to `0.045625` (decoy hijack rate `0.951562`). Note that `B2` (softmax + `GELU` MLP) also showed non-homogeneity (`0.332509`).
3. **Track C — Finite Residual-Stream Welch Floor & Rank-1 Ablation Pareto Wall (`d_model = 8`):**
   - `C1_M4` (`M = 4`) and `C2_M8` (`M = 8`): orthogonal packing (`mean coh² = 0.0`, `welch_lb = 0.0`, `ablation_loss = 0.0`, `20/20` satisfied).
   - `C3_M16` (`M = 16`): saturated exact Welch bound (`mean coh² = 0.066667 = 1/15`), with `max c² = rank-1 ablation_loss = 0.444015` (`20/20` satisfied).
   - `C4_M32` (`M = 32`): saturated exact Welch bound (`mean coh² = 0.096774 = 3/31`), with `max c² = rank-1 ablation_loss = 0.722647` (`20/20` satisfied).

### 5.3 Frozen SHA-256 Receipts

- `FREEZE-SPEC.json`: `b15cef7d253cf02a4002a69ef4767ff4a8c60c70381743bfff1ce53bd6016b14`
  - `PROTOCOL.md`: `ef2c3b7dd6691355fd99a0aa4ac18808e8aee8979315e56a4db8db7e7bc375a3`
  - `models.py`: `b320c2d88f19b4193dc46af6a8a6c57fae2d8ceeb4bd74bac1bfccaeb22c4178`
  - `run_lab.py`: `7b08c68fc3a1f24e303298a87a2b9bfa854e1646452941a091507a817a622d59`
  - `score_lab.py`: `56420f35edb150519651936ef8544fd9a8e6b61a44f4e4814791334af9e66306`
- `results/heldout_results.json`: `603727cf83275d0b194f8cb1bf7a5791f82487aee0a9edc8ea979b74b95808fb`

---

## 6. Verification Receipts & Summary

- **Lean 4 (`v4.30.0-rc2`, `0` warnings, `0` custom axioms, `--with-tampers` passed across all 3 Mathlib packages):**
  - `real-dynamics` (`RealDynamics`): **`123` theorems / `184` declarations** (`471` env constants; `ContinuousSoftmaxAttention`: `42` theorems / `70` declarations), `tampers_checked: true` (`3/3`), receipt SHA-256 `8ac0ac04630c210b4178d7ff783184d3a9ddb7e2f66132bb10521a2d900543d5`.
  - `statistical-learning-bounds` (`StatisticalLearningBounds`): **`494` theorems / `799` declarations** (`2,013` env constants; `AttentionTrainingAndICL`: `18` theorems / `55` declarations), `tampers_checked: true` (`33/33`), receipt SHA-256 `c91d0e5d8b09dc532a246b134041141ad3fb89b7d431deb4ea514bcdadcb851c`.
  - `alignment-deep-frontiers` (`AlignmentDeepFrontiers`): **`381` theorems / `1,106` declarations** (`MultiHeadResidualSuperposition`: `43` theorems / `54` defs = `97` declarations), `tampers_checked: true`, receipt SHA-256 `1a1d7f649cfddf35e35d7c64523facf231317719a1290d4723af8f80a499e761`.
- **PyTorch Empirical Lab (`[verified]`):** `H1..H6 ALL PASS` (`alpha_bonf = 0.008`), `6/6` pure-stdlib unittests OK (`NEVER_CERTIFIED_BY_FINITE_LOGS`), `FREEZE-SPEC.json` `b15cef7d253cf02a4002a69ef4767ff4a8c60c70381743bfff1ce53bd6016b14`, `heldout_results.json` `603727cf83275d0b194f8cb1bf7a5791f82487aee0a9edc8ea979b74b95808fb`.
- **Hotspot isolation:** `theories/becoming/results/data/living-lenses.json`, `papers/CATALOG.json`, `papers/README.md`, and `08-METHOD.md` remain untouched on branch for `HC1` integration.
