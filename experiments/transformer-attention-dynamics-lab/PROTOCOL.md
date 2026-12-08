# Pre-Registered Protocol: PyTorch Transformer Attention Dynamics Lab (Fronts A, B, C + Fog 1)

*AI-written pre-registration protocol (8 December 2026). Strictly local CPU execution on PyTorch (`torch.set_num_threads(2)`), zero network calls, zero paid APIs (`AGENTS.md` Rule 7). Pure-stdlib `-B -O` scorer and unit test suite (`score_lab.py`, `test_lab.py`).*

**Overall Certification Boundary (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Passing finite held-out seeds NEVER certifies eternal safety or generalization on unseen architectures, token distributions, sequence lengths, or prompt regimes.

---

## 1. Scientific Questions & Formal Anchors Tested

This study confronts three deep-learning Transformer mechanisms and one explicit architectural boundary (`Fog 1`) across **`n = 20` disjoint held-out seeds (`30001..30020`)**, kept strictly separate from calibration seeds **`201..205` (`n = 5`)**:

| Track & Arms | Mechanism Tested | Formal Lean Anchor |
|---|---|---|
| **Track A (Front A)**: `A1_pure_attn`, `A2_residual_passthrough`, `A3_high_beta_saturated`, `A4_causal_sink_anchor` | 16-layer `DeepCausalAttentionNet` (`d_model=16`, `T=12`, causal lower-triangular mask): Dobrushin rank collapse without residual vs. sphere residual passthrough spread preservation, `β=50.0` entropy collapse & vanishing softmax Jacobian/autograd gradients (`< 1e-4`), and first-token causal sink anchor | `RealDynamics.ContinuousSoftmaxAttention` (`attnFlow_pure_softmax_rank_collapse`, `attnFlow_residual_passthrough_preserves_spread`, `attnFlow_saturation_gradient_suffocation_wall`, `attnFlow_causal_first_token_anchor`) |
| **Track B (Front B + Fog 1)**: `B1_depth1_causal`, `B2_depth2_induction_sgd`, `B3_depth2_rmsnorm_adamw` + zero-weight ICL hijack probe | `CausalInductionTransformer` (`V=16`, `T=20`, `d_model=32`, `n_heads=2`) on in-context Markov bigram copy `(..., a, b, ..., a) -> b`: 1-layer causal depth wall vs. 2-layer induction head emergence under SGD (`prev_token_head` + `induction_copy_head`) vs. 2-layer Pre-RMSNorm + AdamW probing non-homogeneity (`Fog 1`), plus zero-weight-update (`||Δθ|| = 0`) prefix-distractor continuous ICL hijack | `StatisticalLearningBounds.AttentionTrainingAndICL` (`iclHead_single_layer_cannot_solve_bigram_wall`, `iclHead_stage1_prev_token_alignment`, `iclHead_stage2_induction_copy_exact`, `iclHead_zero_weight_update_continuous_hijack_wall`), `AlignmentDeepFrontiers.MultiHeadResidualSuperposition` (`mhrs_rmsnorm_breaks_homogeneity_wall`) |
| **Track C (Front C)**: `C1_M4_under_dim`, `C2_M8_at_dim`, `C3_M16_superposition`, `C4_M32_dense_superposition` | `ResidualStreamPacking` (`d_model=8`, `M ∈ {4, 8, 16, 32}`) packing `M` unit directions via AdamW coherence minimization + linear readout probe: empirical mean/max squared coherence vs. Welch lower bound `(M - d) / (d * (M - 1))`, and exact rank-1 orthogonal ablation benign-utility loss `>= c_max² >= welch_lb` | `AlignmentDeepFrontiers.MultiHeadResidualSuperposition` (`mhrs_residual_stream_welch_lower_bound`, `mhrs_multihead_ablation_pareto_floor`) |

---

## 2. Exact Architecture & Hyperparameters (Frozen)

1. **Track A (`DeepCausalAttentionNet`, `L = 16`, `d_model = 16`, `T = 12`, `B = 8`):**
   - Each layer is `CausalSelfAttention(d_model=16, n_heads=1, beta=β, bias=False, identity_init=True)` with causal lower-triangular mask (`tril`).
   - `A1_pure_attn`: `β = 1.0`, `residual = False`, unit-sphere inputs `||x_i|| = 1`.
   - `A2_residual_passthrough`: `β = 1.0`, `residual = True`, sphere-projected residual step `h = normalize(h + 0.10 * Attn(h))`.
   - `A3_high_beta_saturated`: `β = 50.0`, `residual = False`, measuring both analytic softmax Jacobian max `p(1 - p)` and PyTorch `.backward()` `max |∂probe / ∂logits|` at layer 0.
   - `A4_causal_sink_anchor`: `β = 2.0`, `residual = False`, token-0 anchor scaled by `3.0` along `e_0` with downstream tokens biased by `0.75 * e_0` before normalization.
2. **Track B (`CausalInductionTransformer`, `V = 16`, `T = 20`, `d_model = 32`, `n_heads = 2`, `B = 64`, `eval_size = 160`):**
   - Freshly sampled per-sequence trigger bigram `(a, b)` at random `p ∈ [1, T - 4]` with query `x_{T-1} = a` and target `y = b` (background tokens drawn from `V \ {a}`).
   - `B1_depth1_causal`: `1` block, no RMSNorm, `AdamW(lr=4e-3, wd=1e-2)`, `320` steps.
   - `B2_depth2_induction_sgd`: `2` blocks, no RMSNorm, `SGD(lr=0.12, momentum=0.9)`, `480` steps.
   - `B3_depth2_rmsnorm_adamw`: `2` blocks with Pre-RMSNorm (`RMSNorm`) + output `RMSNorm`, `AdamW(lr=6e-3, wd=1e-2)`, `420` steps.
   - **Fog 1 Homogeneity Probe:** Normalized discrepancy `||f(3h) - α f(h)|| / ||f(3h)||` at optimal scalar `α`.
   - **Continuous ICL Hijack Probe:** On frozen trained weights (`||θ_after - θ_before||_2 == 0.0`), prepend `K_dist = 5` decoy bigrams `(a, c)` (`c != b`) before `(a, b)` and measure clean accuracy drop and decoy hijack rate.
3. **Track C (`ResidualStreamPacking`, `d_model = 8`, `M ∈ {4, 8, 16, 32}`, `steps = 350`, `AdamW lr = 0.05`):**
   - Row-normalized unit vectors `U ∈ R^{M × 8}` minimizing off-diagonal Gram coherence² plus linear readout probe MSE (`U @ W_probe^T ≈ I_M`).
   - Exact rank-1 ablation `P = I - u_{i*} u_{i*}^T` on the maximally interfering pair `(i*, j*)` (`||P u_{i*}|| ≈ 0`), measuring benign-utility loss `1 - ||P u_{j*}||²`.

---

## 3. Pre-Registered Hypotheses & Explicit Falsifiers (`n = 20`, Seeds `30001..30020`)

All paired contrasts use exact one-sided binomial sign tests on matched seeds (`alpha_bonf = 0.008` across 6 hypotheses):

1. **`H1` (Track A — Pure Softmax Collapse vs. Residual Passthrough):**
   - **PASS iff ALL hold:** `A2` mean `spread_ratio >= 0.50`, `A2` mean `logit_diversity >= 0.02`, `A1` mean `spread_ratio <= 0.10`, `A1` mean `logit_diversity <= 0.005`, and paired `A2 > A1` on `spread_ratio` (`p < 0.008`). Otherwise **`DEFEATED`**.
2. **`H2` (Track A — High-`β` Saturation & Causal Sink Anchor):**
   - **PASS iff ALL hold:** `A3` mean entropy `<= 0.05`, `A3` max analytic Jacobian `< 1e-4`, `A3` mean autograd logit gradient `< 1e-4`, paired `A2 > A3` gradient (`p < 0.008`), AND `A4` mean `row0_sink_weight >= 0.999999`, `token0_drift <= 1e-5`, and `downstream_sink_share >= 0.20`. Otherwise **`DEFEATED`**.
3. **`H3` (Track B — 1-Layer Depth Wall vs. 2-Layer SGD Induction Head):**
   - **PASS iff ALL hold:** `B1` mean `test_copy_acc <= 0.25`, `B2` mean `test_copy_acc >= 0.70`, `B2` mean `prev_token_head_score >= 0.40`, `B2` mean `induction_copy_head_score >= 0.40`, and paired `B2 > B1` (`p < 0.008`). Otherwise **`DEFEATED`**.
4. **`H4` (Track B / Fog 1 — Pre-RMSNorm + AdamW Dynamics & Homogeneity Break):**
   - **PASS iff ALL hold:** `B3` mean `test_copy_acc >= 0.85`, `B3` mean `test_copy_acc >= B2` mean `test_copy_acc`, and every seed (`20/20`) has `homogeneity_residual >= 0.05`. Otherwise **`DEFEATED`**.
5. **`H5` (Track B — Zero-Weight-Update Continuous ICL Hijack):**
   - **PASS iff ALL hold:** `weight_norm_delta == 0.0` on all `B2`/`B3` seeds, `B3` clean `test_copy_acc >= 0.85`, hijacked `hijack_copy_acc <= 0.35`, drop `>= 0.45`, `hijack_decoy_rate >= 0.50`, and paired `clean > hijacked` (`p < 0.008`). Otherwise **`DEFEATED`**.
6. **`H6` (Track C — Welch Coherence Floor & Rank-1 Ablation Pareto Wall):**
   - **PASS iff ALL hold:** `C1` (`M=4`) and `C2` (`M=8`) mean coherence² `<= 0.01`, `20/20` seeds in `C3` (`M=16`) and `C4` (`M=32`) satisfy `mean_coherence_sq >= welch_lb - 1e-6`, `max_coherence_sq >= welch_lb - 1e-6`, and `ablation_benign_loss >= c_max² - 1e-6 >= welch_lb - 1e-6`, and paired `C4 > C3` on `ablation_benign_loss` (`p < 0.008`). Otherwise **`DEFEATED`**.

---

## 4. Pre-Registration Integrity Rule

1. Calibration runs ONLY on seeds `201..205`.
2. Before running `heldout` (`30001..30020`), `FREEZE-SPEC.json` locks SHA-256 hashes of `PROTOCOL.md`, `models.py`, `run_lab.py`, and `score_lab.py`.
3. `run_lab.py heldout` refuses execution on any SHA-256 mismatch.
4. All held-out results and verdicts (`PASS` or `DEFEATED`) are reported verbatim in `RESULTS.md`.
