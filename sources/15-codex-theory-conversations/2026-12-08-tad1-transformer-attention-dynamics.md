# Source: Ren's 8 December 2026 Directives — `TAD1` (Transformer Attention Dynamics Fronts A, B, C & PyTorch Confrontation)

- **Date:** 2026-12-08 +07:00
- **Row:** `TAD1` (`order: 325`)
- **Context:** Swarm execution coordinating harmoniously with `CC2` and active peer sessions (`SLB4`, `SLB5`, `CAB1`, `HC1`) to complete all three Transformer attention-dynamics fronts (**Front A**, **Front B**, **Front C**) together with a pre-registered 3-track CPU PyTorch empirical confrontation lab (`experiments/transformer-attention-dynamics-lab/`), grounded in `理 ⊢ / 验 ⊭ / 独 ⊭`, `Rule 2`, and explicit `Fog 1` / `Fog 2` honesty boundaries.
- **Role:** Verbatim source record per `AGENTS.md` Rule 5.

## Ren's verbatim directive

> /swarm 与其他 session 和 coordinator 和谐并行，我们把 A、B、C 都做完了吧，并行做。

## Scope across the three fronts

1. **Front A — Continuous Softmax Attention Dynamics (`RealDynamics/ContinuousSoftmaxAttention.lean`):**
   - Continuous real `attnFlow_softmax`, exact Fréchet derivative (`p_j (δ_{jk} - p_k)`), and Gibbs variational free-energy optimality.
   - Geshkovski sphere interacting-particle self-attention flow: sphere norm invariance, exact gradient-flow energy derivative (`d/dt E_β(X) ≥ 0`), and LaSalle ω-limit critical-set invariance via `ContinuousLyapunovLaSalle`.
   - Three-regime dynamics & walls: Dobrushin contraction and iterated pure-softmax rank collapse, residual pass-through anti-collapse, causal lower-triangular first-token attention-sink anchor, high-`β` Jacobian gradient suffocation wall, and `β = 0` one-step uniform collapse wall.
2. **Front B — Two-Timescale Transformer Training & ICL (`StatisticalLearningBounds/AttentionTrainingAndICL.lean`):**
   - Single-layer Softmax Attention-SVM (`Tarzanagh–Li–Thrampoulidis–Oymak`): score gradient advantage alignment, local token-SVM KKT conditions, and suboptimal local KKT witness wall.
   - Fast-timescale ICL vs. slow-weight blindness: unnormalized linear attention equivalence to one-step squared-loss gradient descent, and zero-weight-change continuous ICL hijacking via `Becoming.Kernel.Modal.agree_refutes_closed_cert` (`FiberSplit`).
   - Two-layer causal Induction Head emergence on Markov bigram copy: Stage-1 previous-token routing alignment, Stage-2 bigram copy convergence, and single-layer position-blind impossibility wall (`FiberSplit`).
3. **Front C — Multi-Head Finite Residual-Stream Superposition (`AlignmentDeepFrontiers/MultiHeadResidualSuperposition.lean`):**
   - Low-rank head nullspace (`d_head < d_model`) inducing `FiberSplit` blindness against `W`-closed probes.
   - Finite real Welch coherence lower bound (`∑_{i,j} (u_i ⬝ᵥ u_j)² ≥ M² / d`, off-diagonal floor `(M - d) / (d * (M - 1))`) and forced orthogonal-ablation benign-utility Pareto wall joining `NonConvexRepresentationLag`.
   - Welch-driven switchover lag amplification and `b_feas` headroom breach.
   - Exact `Fog 1` architectural boundary: Pre-RMSNorm residual block `f(x) = x + g(x / rms(x))` breaks positive `L`-homogeneity (`L > 0`).
4. **Empirical Confrontation (`experiments/transformer-attention-dynamics-lab/`):**
   - Pre-registered, SHA-256 frozen 3-track CPU PyTorch confrontation over held-out seeds `30001..30020` (`n = 20` per arm), keeping `Fog 1` (`AdamW` + `RMSNorm` + non-homogeneous residual blocks) and `Fog 2` (depth-scaling / overparameterized dynamics beyond finite-stream models) explicitly open under `Rule 2`.
