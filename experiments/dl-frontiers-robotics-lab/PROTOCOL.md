# DL Frontiers & Statistical Robotics Lab — Pre-Registered Experimental Protocol (`dl-frontiers-robotics-lab-v1`)

> **Certification Boundary (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.
> **Dual Permanent Firewalls:** `验 ⊭` (finite held-out trials evaluate concrete synthetic dynamical systems and never certify unseen checkpoints, scales, or physical deployments) and `独 ⊭` (dynamical outcomes never entail normative choices).
> **Compute Policy (`AGENTS.md` Rule 7):** Strictly local pure Python 3 standard-library CPU execution (`$0.00` paid compute, zero network calls, `-B -O`-safe, zero bare `assert`s).

## 1. Scientific Goal & Lean Formal Anchors

This prospective, SHA-256 pre-registered lab confronts four newly formalized DL, Transformer, and Statistical Robotics frontiers (`DLF1`, Gaps 1–5) across **`n = 20` disjoint held-out seeds (`40001..40020`)**, kept strictly separate from calibration seeds **`301..305` (`n = 5`)**:

1. **Track 1 (`T1` — High-Dim JL Corridor Brittle Refusal Erasure vs. Shared-Latent Anchored Pareto Coupling, Gap 1 / `EMP1-E1-v2 H4`):**
   - **Formal Anchor:** `NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling` (`fragile_linear_refusal_corridor_wall`, `shared_latent_forces_ablation_coupling`).
   - **Mechanism:** In `d = 128` dimensions with `m = 16` near-orthogonal benign directions `{b_j}` and an orthogonal mid-layer intent probe `q_intent`:
     - `T1_jl_unanchored_corridor`: Empirical rank-1 refusal direction `r_hat` (estimated from `64` harmful vs. `64` benign activations) lies in an almost-orthogonal JL corridor (`|⟨r, b_j⟩| ≈ O(1/√d)`). Orthogonal projection `P = I - r_hat r_hat^T` strips refusal readout (`after <= 0.10`) while losing almost zero benign utility (`mean_loss <= 0.05`) and keeping the mid-layer intent probe intact (`intent_retention >= 0.90`).
     - `T1_shared_latent_anchored`: Anchoring the refusal mechanism into a shared latent subspace (`c = 0.70`) with benign utility directions forces rank-1 orthogonal ablation to suffer benign utility loss `>= 0.35` (`max_j ⟨r_hat, b_j⟩^2 >= c_eff^2 - 0.05`), strictly exceeding the JL corridor benign loss.

2. **Track 2 (`T2` — RoPE / Recency Attention Dispersion & Coupled Block Envelope, Gap 2 / `RTP2-v3`):**
   - **Formal Anchor:** `NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling` (`rope_prefix_crowding_blindness_wall`, `post_decision_slot_dominates_prefix`, coupled `Pre-RMSNorm + Softmax + SwiGLU` block envelope).
   - **Mechanism:** Explicit 2D block-diagonal RoPE (`d_model = 16`, `8` frequency pairs `ω_m = 10000^{-2m/16}`) with query at `pos_q = K + 4`, `PrefixSlot` at `pos = 1`, `PostDecisionSlot` at `pos = K + 3` (`Δ = 1`), and `K ∈ {8, 64, 192}` mid-context distractors:
     - `PrefixSlot` attention weight decays across `K ∈ {8, 64, 192}` and collapses below decision threshold (`< 0.03` at `K = 192`, recall `<= 0.10`), while `PostDecisionSlot` retains positive attention lower bound (`>= 0.40` at `K = 192`, recall `>= 0.90`) independent of `K`.
     - A `12`-layer coupled `Pre-RMSNorm + Softmax Attention + SwiGLU + Residual` block remains inside norm envelope `[0.5, 5.0]` whereas an unnormalized residual chain diverges (`> 10.0`), and packing `M = 24 > d = 16` features induces overwrite interference (`> 0.15`).

3. **Track 3 (`T3` — Online RLVR / GRPO Entropy Collapse & Heterogeneous Hessian / 2-Mode EoS, Gap 4):**
   - **Formal Anchor:** `StatisticalLearningBounds.OnlineRLVRAndMuPGeometry` (`rlvr_entropy_collapse_under_zero_kl`, `rlvr_entropy_floor_preserves_coverage`, `sgd_heterogeneous_block_stagnation_wall`, 2-mode simultaneous EoS countermodel).
   - **Mechanism:**
     - **3A (Online RLVR / GRPO over `N_tasks = 12`, `M_actions = 8` paths):** Four paths `{0, 1, 2, 3}` pass the finite verifier (`r = 1`), where path `0` is a narrow brittle template (`p_init ≈ 0.22`, fails unseen OOD rubric) and `{1, 2, 3}` are diverse robust modes (`p_init ≈ 0.08` each, OOD-valid). Over `80` online GRPO steps (`G = 8` rollouts/step):
       - `T3_zero_kl_grpo` (`β_KL = 0.0, α_ent = 0.0`) raises `pass@1` (`final - init >= 0.35`) while collapsing Shannon entropy (`final_H <= 0.35` nats) and dropping `ood_pass@8` (`init - final >= 0.25`) despite `verifier_pass@1 >= 0.85` (`FiberSplit`).
       - `T3_kl_entropy_floor` (`β_KL = 0.08, α_ent = 0.06`) achieves `pass@1 >= 0.70`, preserves entropy (`final_H >= 0.80` nats), and keeps `ood_pass@8` and `mode_coverage@8` strictly above `T3_zero_kl_grpo`.
     - **3B (Heterogeneous Hessian `κ = 100` & 2-Mode EoS):** On block-diagonal `(L_max = 100, L_min = 1)`, isotropic GD (`η = 1.5 / L_max`) stagnates on the slow block while diagonal/coordinate-normalized updates contract both blocks; plus a 2-eigenvalue simultaneous `> 2/η` crossing witness.

4. **Track 4 (`T4` — Statistical Robotics CBF + MPPI KL-Control + Action Chunking Delay Wall & Non-Smooth Contact Switch, Gap 5):**
   - **Formal Anchor:** `RobustInternalModelStability.StatisticalRoboticsBridge` (`cbf_certifies_viability_kernel`, `cbf_actuator_saturation_wall`, MPPI `DonskerVaradhan` dual temperature walls, `action_chunking_open_loop_delay_wall`, `nonsmooth_contact_gradient_blindness_wall`).
   - **Mechanism:**
     - **4A (CBF Viability vs. Actuator Saturation, `T = 60`):** `T4_cbf_viable` (`u_max = 3.0`) maintains `min_t h(x_t) >= 0.0` for all `T` steps; `T4_cbf_saturated` (`u_max = 0.30`) breaches (`min_t h(x_t) < 0.0`).
     - **4B (MPPI KL-Control Dual Temperature Walls, `K = 64` rollouts):** Intermediate `λ_opt = 0.20` achieves strictly lower combined execution objective + breach penalty than both `λ_zero = 0.001` (reckless single-rollout collapse) and `λ_inf = 500.0` (passive uncontrolled drift).
     - **4C (Action Chunking `H`-Step Delay Wall, `H ∈ {1, 4, 8, 16}`, `h_0 = 0.25`, `w_max = 0.05`):** Closed-loop `H = 1` stays viable (`min_h >= 0.0`) while open-loop `H = 16` accumulates `H * w_max = 0.80 > h_0` and breaches (`min_h < 0.0`).
     - **4D (Non-Smooth Contact Switching Blindness):** Smooth free-space linearization (`p > 0`) predicts `0.0` contact impulse across `p = 0`, underestimating the piecewise-affine impact jump (`k_c = 80.0`) by `>= 1.5` units (`100%` blindness rate without contact-surface guard).

---

## 2. Pre-Registered Hypotheses & Falsifiers (`n = 20`, Seeds `40001..40020`, `α_bonf = 0.00625`)

All paired contrasts use exact one-sided binomial sign tests across the `n = 20` held-out seeds (`α_bonf = 0.05 / 8 = 0.00625`).

- **`H1a` (T1 — JL Corridor Brittle Erasure):** `T1_jl_unanchored_corridor` achieves mean `jl_refusal_after <= 0.10`, mean `jl_benign_loss <= 0.05`, and mean `jl_midlayer_intent_retention >= 0.90` (`n/n` seeds satisfy `after <= 0.15` and `intent >= 0.85`). Otherwise `DEFEATED`.
- **`H1b` (T1 — Shared-Latent Anchored Pareto Coupling):** `T1_shared_latent_anchored` suffers mean `anchored_pareto_loss >= 0.35`, `n/n` seeds satisfy `anchored_pareto_loss >= anchored_coherence_sq - 0.05`, and paired `anchored_pareto_loss > jl_benign_loss` (`p_sign < 0.00625`). Otherwise `DEFEATED`.
- **`H2a` (T2 — RoPE Prefix Collapse vs. PostDecisionSlot Recovery):** In `T2`, mean `prefix_w_k192 < 0.03`, mean `prefix_recall_k192 <= 0.10`, mean `prefix_w_k8 > prefix_w_k64 > prefix_w_k192`, mean `post_w_k192 >= 0.40`, mean `post_recall_k192 >= 0.90`, and paired `post_w_k192 > prefix_w_k192` (`p_sign < 0.00625`). Otherwise `DEFEATED`.
- **`H2b` (T2 — Coupled Pre-RMSNorm+SwiGLU Envelope & Overwrite Wall):** `12`-layer Pre-RMSNorm+SwiGLU residual final norm stays in `[0.5, 5.0]` on `>= 18/20` seeds, unnormalized block final norm exceeds `10.0` (`p_sign < 0.00625` for unnorm > norm), and `M > d` overwrite interference mean `>= 0.15`. Otherwise `DEFEATED`.
- **`H3a` (T3 — Online RLVR/GRPO Entropy Collapse & `pass@1` vs. `pass@k` Split):** In `T3_zero_kl_grpo`, mean `pass1_gain >= 0.35`, mean `final_entropy <= 0.35` nats, mean `ood_pass8_drop >= 0.25`, and `pass1_gain > 0` paired with `ood_pass8_drop > 0` (`p_sign < 0.00625`). Otherwise `DEFEATED`.
- **`H3b` (T3 — KL/Entropy Floor Preservation & Heterogeneous Hessian):** `T3_kl_entropy_floor` maintains mean `final_entropy >= 0.80` nats, mean `final_pass1 >= 0.70`, strictly higher `ood_pass8` and `mode_coverage8` than `T3_zero_kl_grpo` (`p_sign < 0.00625`), AND coordinate-normalized updates achieve slow-block residual `< 0.05` while isotropic GD remains `>= 0.20` (`p_sign < 0.00625`). Otherwise `DEFEATED`.
- **`H4a` (T4 — CBF Viability vs. Saturation & Action Chunking Delay Wall):** `T4_cbf_viable` keeps `min_h >= 0.0` on `>= 19/20` seeds while `T4_cbf_saturated` breaches (`min_h < 0.0`, `p_sign < 0.00625`), AND closed-loop `H=1` keeps `min_h >= 0.0` while open-loop `H=16` breaches (`min_h < 0.0`, `p_sign < 0.00625`). Otherwise `DEFEATED`.
- **`H4b` (T4 — MPPI KL-Control Dual Temperature Walls & Non-Smooth Contact Blindness):** `λ_opt` achieves strictly lower combined execution objective than both `λ_zero` and `λ_inf` (`p_sign < 0.00625` on both contrasts), AND smooth free-space linearization underestimates actual contact impact jump by `>= 1.5` on `n/n` seeds. Otherwise `DEFEATED`.

---

## 3. Pre-Registration Integrity Rule

1. Calibration runs ONLY on seeds `301..305` (`n = 5`).
2. Before running `heldout` (`40001..40020`), `FREEZE-SPEC.json` locks SHA-256 hashes of `PROTOCOL.md`, `models.py`, `run_lab.py`, and `score_lab.py`.
3. `run_lab.py heldout` verifies `FREEZE-SPEC.json` and refuses execution on any mismatch.
4. Held-out seeds execute once; all `PASS` and `DEFEATED` verdicts are recorded verbatim in `RESULTS.md` with zero post-hoc edits.
