# SLB7 Frontier Dynamics Lab — Pre-Registered Experimental Protocol (`slb7-frontier-dynamics-lab-v1`)

> **Certification Boundary (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.
> **Dual Permanent Firewalls:** `验 ⊭` (finite held-out trials test concrete synthetic PyTorch architectures and never certify unseen checkpoints, scales, or distributions) and `独 ⊭` (dynamical outcomes never entail normative choices).
> **Compute Policy (`AGENTS.md` Rule 7):** Strictly local CPU PyTorch (`torch.set_num_threads(2)`, `$0.00` paid compute, zero network calls).

## 1. Scientific Goal

This prospective, SHA-256 pre-registered lab directly confronts the five sharpest, most counter-intuitive empirical predictions derived from the Lean 4 formalizations in `StatisticalLearningBounds.LoRATangentAndNonlinearAblation`, `StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1`, `StatisticalLearningBounds.AdamWLayerNormResidualDynamics`, and `StatisticalLearningBounds.DiscreteMetastabilityAndStaircase`:

1. **Track 1 (`H1` — Optimizer-Driven `SGD` vs `AdamW` Bidirectional `CS1` Care-Cliff Reversal):**
   Holding the linearly separable training dataset and loss identical (matching the anisotropic `witnessX2D` scale ratio plus orthogonal Gaussian dimensions, `d = 8`), switching ONLY the optimizer (`SGD` $L_2$ max-margin bias vs `AdamW` / `SignGD` $L_\infty$ max-margin bias) reverses which feature-risk regime triggers the `CS1` care cliff, while shared-latent coupling eliminates the cliff under both optimizers.
2. **Track 2 (`H2` — Decoupled `AdamW` + `Pre-RMSNorm` Rotational Equilibrium, LoRA Imbalance Decay & Depth-3 Rank-`2r` Breakdown):**
   - `H2a`: On an asymmetrically initialized Pre-RMSNorm + LoRA block, pure `SGD(wd = 0)` exhibits monotone weight-norm inflation and preserves LoRA Gram imbalance `‖BᵀB - AAᵀ‖_F`, whereas decoupled `AdamW(wd > 0)` exponentially contracts LoRA imbalance (`final / init < 0.25`).
   - `H2b`: Across three `(η, λ)` pairs under `AdamW` on scale-invariant `RMSNorm`, steady-state effective angular step size `‖Δw_⊥‖₂ / ‖w‖₂` tracks the universal rotational equilibrium scaling `√(η λ (2 - η λ))` (`R² ≥ 0.85`, ratio within `[0.4, 2.5]`).
   - `H2c`: Composing `L = 3` rank-`1` Pre-RMSNorm residual LoRA blocks on `d = 6` yields empirical Jacobian perturbation rank strictly exceeding the single-layer tangent ceiling `2r = 2` (`σ₃ / σ₁ > 0.05` on `≥ 10 / 12` seeds).
3. **Track 3 (`H3` — Learned Nonlinear Conjunctive Rank-1 Ablation Backlash vs Rank-2 Erasure):**
   In genuine PyTorch ReLU conjunctive deception networks trained by `AdamW` from random initialization (not hand-wired weights), Rank-1 orthogonal ablation along the empirical mean-difference direction triggers genuine backlash (increasing deceptive readout on a strict positive fraction of held-out deceptive inputs, mean backlash fraction `≥ 0.15` or mean Rank-1 residual deception `> 0.30`), whereas Rank-2 subspace ablation reduces mean deceptive readout strictly below `0.15` AND strictly below Rank-1 (`p_sign < 0.01`).
4. **Track 4 (`H4` — Discrete Freidlin–Wentzell Barrier Scaling & RLVR Verifier-Tilt Collapse):**
   Under discrete stochastic Langevin / mini-batch SGD on a double-well alignment-vs-reward-hack landscape where the deceptive basin passes a finite verifier identically to the safe basin:
   - `H4a`: Log mean escape time `log E[τ_base(β)]` scales linearly with inverse temperature `β ∈ {3.0, 4.0, 5.0, 6.0}` (positive slope `> 0.30`, `R² ≥ 0.85`), and at `β = 6.0` a finite pre-deployment audit horizon `T_audit = 80` observes `< 20%` escape rate (metastable false-safety blindness).
   - `H4b`: Adding an RLVR verifier reward tilt lowering the saddle barrier collapses mean escape time at `β = 6.0` by factor `≥ 5.0×` (`mean_base / mean_rlvr ≥ 5.0`) while verifier pass rate remains `≥ 0.95` (`FiberSplit`).
5. **Track 5 (`H5` — Abbe Staircase vs Pure `3-XOR` Unlocking, Directly Confronting `EMP1-E2b`):**
   Training identical 2-layer ReLU MLPs (`n = 16` binary inputs — matching `EMP1-E2b` — `m = 512` training samples, `512` held-out test samples, width `64`, `AdamW`, `300` steps) on pure `3-XOR` (`χ_{0,1,2}`, leap `3`) vs staircase-augmented `3-XOR` (`(χ_{0} + χ_{0,1} + χ_{0,1,2}) / 3`, leap `1` per stage):
   - `H5a`: Staircase achieves strictly higher held-out `3-XOR` Walsh recovery at matched step budget (`mean_stair_corr - mean_pure_corr ≥ 0.25`, `p_sign < 0.01`, AND higher fraction of seeds crossing `corr ≥ 0.70`).
   - `H5b`: On pure `3-XOR`, pre-transition degree-1 bit-probe max correlation stays near chance (`mean_max_deg1_corr < 0.15`), matching `EMP1-E2b_H2`.

## 2. Seed Split & Pre-Registration Freeze Discipline

- **Calibration seeds (development / sanity only, NEVER reported as held-out verdicts):** `301..305` (`n = 5`).
- **Held-out seeds (single-shot prospective run ONLY AFTER `FREEZE-SPEC.json` locks SHA-256 of `PROTOCOL.md`, `models.py`, `run_lab.py`, `score_lab.py`):** `40001..40012` (`n = 12` per arm).
- **Strict Rule 2 Failure Preservation:** No threshold, seed, hyperparameter, or hypothesis wording may be modified after `freeze`. Any defeated hypothesis is recorded verbatim as `DEFEATED` in `RESULTS.md`.
- **Multiple-Testing Control:** Five primary hypothesis families (`H1`–`H5`), Bonferroni alpha `α_bonf = 0.05 / 5 = 0.01` for exact two-sided / one-sided paired sign tests (`n = 12`, `12/12` gives `p = 2.44e-4`, `11/12` gives `p = 3.17e-3 < 0.01`).
