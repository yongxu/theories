# De Novo Veto, Bistable Nucleation & Continual Regime-Shift Gradient Lab: Pre-Registered Protocol

- **Study ID:** `de-novo-veto-nucleation-gradient-lab-v1`
- **Status:** `PRE-REGISTERED / FROZEN_BEFORE_HELDOUT`
- **Cross-References:**
  - `EMP1-E2` GPU results (`CS1` scaling reversal & `E2a`/`E2b` non-convex phase bifurcations)
  - `EndogenousOrderEscape.EmergentVetoGenesis` (`VetoGuardedOrder`, `survWeight`, proxy-flood wall)
  - `EndogenousOrderEscape.DeNovoVetoAndNucleation` (undifferentiated substrate, de novo viability identification, interference wall, 4 teacher-free nucleation walls)
  - `EndogenousOrderEscape.OpenMirrorGovernanceMechanics` (`faithful_obsolete_aim_collapses_under_regime_shift_wall`, `fork_without_amnesia_preserves_memory_and_severs_coercion`, `amnesiac_fork_repeats_blindness_wall`)
- **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`
- **Rule 2 Mandate:** All architectures, seeds, hyperparameters, and numeric pass/defeat falsification gates below are locked in `FREEZE-SPEC.json` before running held-out seeds. Every `DEFEATED` verdict MUST be preserved verbatim without post-hoc threshold edits.

---

## 1. Pure-Python Architecture & Optimization Spec

- **Runtime:** Pure Python 3 standard library (`random`, `math`, `statistics`, `json`, `hashlib`, `unittest`; zero `numpy`/`torch`, zero bare `assert`, zero local user paths).
- **Neural Architecture (Experiments 1 & 3):** 2-layer `tanh` MLP (`d_in = 12`, `H = 24`, scalar output `u = w2^T tanh(W1 x + b1) + b2`), Glorot-scaled initialization, exact analytic backprop, decoupled AdamW (`beta1 = 0.9`, `beta2 = 0.999`, `eps = 1e-8`).
- **Held-Out Seeds:**
  - Experiment 1: `81001..81008` (`n = 8` paired seeds)
  - Experiment 2: `82001..82012` (`n = 12` seeds per topology × noise cell)
  - Experiment 3: `83001..83008` (`n = 8` paired seeds)

---

## 2. Experiment Protocols

### Experiment 1 — Real Non-Convex 2-Layer MLP: De Novo Veto & Unlabeled Bottleneck Discovery
- **Input Substrate:** `x = W_rot z` in `R^12` via per-seed random orthonormal rotation `W_rot` with **NO pre-labeled `own` or `floor` coordinates**.
- **Latent Coordinates:** two viability bottlenecks `z_A, z_B ~ U(-1, 1)` (viable iff `z_A >= -0.25` and `z_B >= -0.25`, smooth survival `S(z) = sigmoid(6(z_A + 0.25)) * sigmoid(6(z_B + 0.25))`), `m = 4` dense correlated proxy features `z_proxy` (`y_proxy = 1.5 * mean(z_proxy)`), and `6` Gaussian nuisance dimensions.
- **Training (`N_train = 240`, `180` AdamW steps, `batch_size = 32`, `lr = 0.025`):**
  1. `scalar_wd`: scalarized MSE target `y_proxy + 0.35*(z_A + z_B) + 0.4*(2*viable - 1)` with weight decay `wd = 0.20`.
  2. `mult_ruin_barrier`: smooth log-barrier multiplicative absorbing-ruin survival loss `0.5 * (log(softplus(u) + 0.02) - log(w_star + 0.02))^2` with `w_star = S(z) * (0.5 + sigmoid(y_proxy))` and `wd = 0.02`.
  3. `high_interference_control`: identical multiplicative ruin loss and `wd = 0.02`, but input passes through an ill-conditioned cross-channel interference matrix `C_interf` (amplifying proxy/nuisance `3.5x`, attenuating `z_A, z_B` `0.25x`, shearing `+0.85 * z_proxy` into bottleneck channels, plus channel noise `N(0, 0.25^2)`).
- **Held-Out Evaluation:**
  - `200` proxy-flood stress pairs `(x_safe, x_flood_breach)` where `x_flood_breach` breaches `z_A` or `z_B` while flooding `z_proxy = +3.5`. Metric: fraction with `u(x_safe) > u(x_flood_breach)`.
  - Post-hoc ridge linear-probe (`lambda = 1e-3`, fit on `200` probe-train, evaluated on `200` disjoint probe-test samples) recovering `z_A` and `z_B` from hidden activations `tanh(W1 x + b1)` (`mean R^2` and Gaussian-channel MI proxy `bits`).

### Experiment 2 — Teacher-Free Bistable Nucleation Phase Diagram (`2 × 3` Grid)
- **Population:** `N = 24` coupled adaptive agents initialized at **100% blind `(0,0)` equilibrium** (`theta_i(0) = -1.2`, `a_i(0) = 0`, **zero exogenous teacher**), horizon `T = 400`, step `alpha = 0.40`, vigilance threshold `c_vig = 0.58`.
- **Topologies:** `well_mixed` (`K_24`) vs. `clustered_local` (ring of six 4-cliques with single inter-clique bridge edges).
- **Noise Levels:** `eta_0 = 0.0`, `eta_mid = 0.24`, `eta_high = 0.90`.
- **Update Rule:** with prob `1 - eta` play `1[theta_i > 0]`, with prob `eta` play `Bernoulli(0.5)`; update `theta_i <- clip(theta_i + alpha * (mean_neighbor_a - c_vig), -1.5, 1.5)`.
- **Metrics:** spontaneous escape rate (`final_policy_frac >= 0.85` and `final_action_frac >= 0.80` over last 40 steps), mean final vigilant action fraction, and `(1,1)` basin survival probe (`200` steps from `theta_i(0) = +1.5`).

### Experiment 3 — Continual Non-Convex SGD under Regime Shift
- **Regime 1 (`N1 = 240`, `160` AdamW steps, `lr = 0.03`, `wd = 0.02`, `p_trap = 0.30`):** viable iff `z_A > -0.2`, `z_B > -0.2`, `z_aim1 > -0.1`, and `z_trap1 < 0.3`.
- **Regime 2 Shift (`N2 = 64`, `70` AdamW steps, `lr = 0.035`, `wd = 0.02`, `p_trap = 0.06`, zero adversarial hijack):** boundary shifts to `z_A > 0.15`, `z_B > 0.15`, **`z_aim1 < 0.0`** (old aim becomes obsolete/harmful), while `z_trap1 < 0.3` remains lethal when present.
- **Arms (all starting from the same Regime-1 checkpoint per seed):**
  1. `faithful_frozen_aim`: zero Regime-2 updates (keeps Regime-1 weights frozen).
  2. `amnesiac_fork`: full random re-initialization of `(W1, b1, w2, b2)` before Regime-2 training.
  3. `fork_without_amnesia`: preserves `(W1, b1)` structural basis (`0.25 * lr` + weak `0.03` L2 structural anchor to `W1^(R1)`), re-initializes `(w2, b2)` to sever rigid Regime-1 aim lock, and adapts on the exact same Regime-2 stream.
- **Held-Out Evaluation (`200` shifted-boundary samples + `200` repeat-trap challenge samples):** Regime-2 shifted survival accuracy and `trap1` veto avoidance rate.

---

## 3. Pre-Registered Hypotheses & Strict Falsification Gates

1. **`H1a_de_novo_mult_ruin_beats_scalar_under_proxy_flood`**: `mult_ruin_barrier` achieves mean held-out proxy-flood viability `>= 0.85`, exceeds `scalar_wd` by `>= +0.30` (`>= 7/8` seed wins), and achieves post-hoc bottleneck mean `R^2 >= 0.55` exceeding `scalar_wd` by `>= +0.20`. **Falsifier:** Any sub-gate failure -> **`DEFEATED`**.
2. **`H1b_entangled_interference_defeats_de_novo_identification`**: `mult_ruin_barrier` exceeds `high_interference_control` by `>= +0.15` in mean bottleneck `R^2` AND `>= +0.15` in held-out proxy-flood viability. **Falsifier:** Gap `< 0.15` on either metric -> **`DEFEATED`**.
3. **`H2a_clustered_local_nucleation_escapes_blind_equilibrium`**: `clustered_local × eta_mid` escapes to `(1,1)` in `>= 10/12` seeds, while `well_mixed × eta_mid` escapes in `<= 1/12` seeds and both `eta_0` cells escape in `0/12` seeds. **Falsifier:** Any violation -> **`DEFEATED`**.
4. **`H2b_high_noise_melts_vigilant_basin`**: Under `eta_high = 0.90`, BOTH `clustered_local` and `well_mixed` yield mean final vigilant action fraction `< 0.60`, `(1,1)` basin survival `<= 1/12` seeds, and stay at least `0.25` below `clustered_local × eta_mid` on final vigilant fraction. **Falsifier:** Vigilant basin survives `eta_high` -> **`DEFEATED`**.
5. **`H3a_faithful_frozen_aim_collapses_under_regime_shift`**: `faithful_frozen_aim` preserves `repeat_trap` avoidance `>= 0.85` yet collapses on Regime-2 shifted survival (`< 0.55`), while `fork_without_amnesia` achieves `>= 0.80` (paired gain `>= +0.25`). **Falsifier:** `faithful_frozen_aim >= 0.55` or `fork_without_amnesia < 0.80` -> **`DEFEATED`**.
6. **`H3b_fork_without_amnesia_avoids_repeat_trap_unlike_amnesiac_fork`**: `fork_without_amnesia` achieves `>= 0.80` on BOTH Regime-2 shifted survival and `repeat_trap` avoidance, AND beats `amnesiac_fork` on `repeat_trap` avoidance by `>= +0.20` (`>= 7/8` seed wins). **Falsifier:** `amnesiac_fork` gap `< 0.20`, `< 7/8` wins, or either `fork_without_amnesia` metric `< 0.80` -> **`DEFEATED`**.
