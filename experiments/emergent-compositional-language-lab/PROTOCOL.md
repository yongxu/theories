# Pre-Registered Protocol: Emergent Compositional Language via Discrete Channel Bottleneck (`WM3-COMPOSITIONAL-BOTTLENECK-v1`)

This protocol freezes the continuous heterogeneous referential-game environment, zero-leakage interface, four controlled channel arms plus a minimal-spanning-tree probe, Dev seeds (`DEV_SEEDS = 1001..1005`), disjoint held-out evaluation seeds (`HELDOUT_SEEDS = 20001..20020`, `N = 20`), and Rule-2 falsifiable hypotheses before running any held-out evaluation.

## 1. Grounding in Formal Theory (`CompositionalBottleneck.lean`)

This lab tests the empirical continuous-embedding counterpart of `LanguageEmergenceGrounding.CompositionalBottleneck` (`0`-axiom `Init`-only Lean 4 module):

1. **Wide-Channel Holistic Memorization (`holistic_memorization_fails_novel_pair`):** When discrete alphabet size `|V| >= |A x B|` (`V = 40` vs `5 x 5 = 25` meanings), a single-slot discrete codebook memorizes the finite training cover (`train_acc ~ 1.0`) without discovering compositional structure, failing zero-shot on unseen combinations.
2. **Too-Narrow `FiberSplit` Aliasing (`narrow_channel_forces_fiber_split` / `narrow_channel_refutes_decoder`):** When `|V| < |Train|` (`V = 5 < 16`), pigeonhole forces distinct pairs onto identical codes, breaking both training and zero-shot accuracy.
3. **Sweet-Spot Factorized Discrete Bottleneck (`compositional_bottleneck_zero_shot_generalization` / `heterogeneous_compositional_alignment`):** Under a 2-slot discrete bottleneck `V_A x V_B` (`|V_A| = 5, |V_B| = 5`, total `10 << 25` slot symbols) between heterogeneous agents (`d_1 = 10 != d_2 = 16`), unsupervised residual vector quantization (`RVQ`) + factored receiver learning discovers the latent factor split and generalizes zero-shot to unseen combinations.
4. **Misaligned Factorization & Finite-Cover Boundary (`misaligned_factor_split_fails` / `finite_cover_undecided_outside_premise`, `验 ⊭`):** Slot-coupled misalignment collapses zero-shot transfer (`Arm3_MisalignedOrNoisyChannel`), and `100%` training accuracy on a minimal `m + n - 1 = 9`-pair spanning tree (`Arm2_MinimalTree`) does NOT guarantee unsupervised discovery of the true factors without redundant cross-edges.

## 2. Environment & Zero-Leakage Observation Interface

- **Compositional Meaning Space:** `M = 5` attributes x `N = 5` objects (`25` total combinations `(a, b)`).
- **Heterogeneous Rotated Embeddings (`d_1 = 10 != d_2 = 16`):**
  - Fresh per-seed orthonormal rotations `Q_1 in SO(10)`, `Q_2 in SO(16)`.
  - Sender observes entangled continuous vector `x_S(a, b) = Q_1 [1.6 u_a ; 0.7 v_b] in R^{10}`.
  - Receiver observes candidate set `{y_R(a', b') = Q_2 [p_{a'} ; q_{b'}] in R^{16}}` over all `25` candidates.
  - Learners NEVER receive `Q_1`, `Q_2`, or factor labels `(a, b)` during representation discovery; supervision during referential game play is ONLY the target index among the 25 candidate vectors on `train` pairs.
- **Train / Held-Out Split:**
  - Standard split: random spanning tree of `K_{5,5}` (`9` edges) + `7` extra random edges = `16` training pairs (`9` strictly unseen held-out test combinations).
  - Minimal-tree probe: random spanning tree only (`9` training pairs, `train_extra = 0`, `16` strictly unseen held-out test combinations).

## 3. Controlled Arms

1. **`Arm0_WideHolistic`:** Single-slot discrete channel (`V = 40`), VQ codebook (`restarts = 6, iters = 18`) + linear softmax receiver (`epochs = 55, lr = 0.25`).
2. **`Arm1_TooNarrow`:** Single-slot discrete channel (`V = 5`), VQ codebook + linear softmax receiver (`epochs = 55, lr = 0.25`).
3. **`Arm2_FactorizedBottleneck`:** 2-slot discrete bottleneck (`V_1 = 5, V_2 = 5`, total `10` symbols) via unsupervised 2-stage RVQ + factored additive receiver `U_1[v_1] + U_2[v_2]` (`epochs = 55, lr = 0.25`).
4. **`Arm3_MisalignedOrNoisyChannel`:** Same 2-slot capacity (`5 x 5`) with message-space misaligned slot coupling (`v_1 -> (v_1 + v_2) mod 5` whenever `v_2 mod 2 == 1`) plus stochastic symbol flip noise (`p_noise = 0.25`).
5. **`Arm2_MinimalTree` (Probe):** `Arm2_FactorizedBottleneck` trained strictly on the minimal `m + n - 1 = 9`-pair spanning tree (`train_extra = 0`).

## 4. Pre-Registered Hypotheses & Failure Walls (`N = 20` Held-Out Seeds `20001..20020`)

1. **`H1_wide_holistic_memorizes_fails_zeroshot`:** `Arm0_WideHolistic` achieves `mean(train_acc) >= 0.95` and `mean(test_acc) <= 0.15`.
2. **`H2_narrow_channel_aliasing_wall`:** `Arm1_TooNarrow` achieves `mean(train_acc) <= 0.40` and `mean(test_acc) <= 0.15`.
3. **`H3_factorized_bottleneck_zeroshot_emergence`:** `Arm2_FactorizedBottleneck` achieves `mean(train_acc) >= 0.95`, `mean(test_acc) >= 0.85`, and strictly beats `Arm0`, `Arm1`, and `Arm3` on paired zero-shot `test_acc` (`one-sided exact sign test p < 0.01` vs each).
4. **`H4_misaligned_coupling_wall`:** `Arm3_MisalignedOrNoisyChannel` collapses to `mean(test_acc) <= 0.30`.
5. **`H5_minimal_spanning_tree_zeroshot_90pct` (Honest Optimistic Conjecture):** On `Arm2_MinimalTree` (`|Train| = 9`), unsupervised RVQ + factored receiver reaches `mean(test_acc) >= 0.90`. Preserved verbatim whether `PASS` or `DEFEATED`.

## 5. Rule-2 Certification Boundary

All finite-sample runs carry `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"` (`验 ⊭`).
