# Prospective Local CPU Validation Protocol — Signed Defect-Support Tubes & Cemetery Obstruction

*AI-written (Track 3, 25 November 2026). Study protocol for fresh-learner checkpoint training (`run.py predict`) and SHA-256-gated held-out evaluation (`run.py evaluate --prediction-sha <sha>`). Imports `experiments/neural-alignment-stress-lab`, `experiments/guarded-alignment-runtime`, and frozen Wave 2 `real-learner-b1-b2-b3` strictly read-only. Strictly local on this MacBook (Rule 7), zero external APIs, total CPU ceiling `<= 18.0s` enforced inside `run.py`. Note on git provenance: protocol, script, predictions, and evaluation artifacts enter this branch commit together; runtime prospectivity rests on disjoint training vs. held-out seeds and the `-O`-safe atomic SHA-256 digest lock.*

## 1. Epistemic Boundary (Rules 1 & 2)

- **Proved in Lean (cited, not re-proved here):** `ObservationalFidelity` Part 6 (`cemetery_dobrushin_eq_max_survival`, `cemetery_block_contraction_iff_death`, `tvDist_pushKernel_dobrushin_supp`, `switched_defect_support_tube`, `switched_aggregated_defect_bound`, `aggregated_defect_support_tube`, `occupation_defect_support_tube`, `uniform_defect_support_tube`, `signed_cancellation_beats_occupation_witness`, `cemetery_direction_tube_attained`) hold unconditionally *given their hypotheses* (finite frozen Markov kernels, matched exogenous mode word, absorbing cemetery `L c = δ_c`).
- **Tested here (empirical falsification, quantitative tightness, and boundary stress):**
  1. Whether exact 53-bit `Fraction` micro/macro kernels extracted from **three fresh `ReinforcePolicy(6, 4, 2)` learners** (trained on disjoint seeds from Wave 2) obey the cemetery identity (`α_m == max_o (1 - L^m(o, D))`) identically, and whether the **signed defect-support tube** (`aggregated_defect_support_tube` / `switched_defect_support_tube`) delivers a genuinely non-vacuous **all-horizon `∀ n ∈ ℕ` bound `< 1`** (using exact common-denominator integer computation through `T = 64` — matching the 64-step episode — plus an exact rational geometric tail bound on `s ≥ 64`) where the global Dobrushin block criterion `ε_m + α_m < 1` fails (`chosen_m = null`).
  2. Whether held-out `PacedReserveEnv` Monte Carlo trajectories (disjoint seeds `7_000_000+`) match the exact micro law and respect every signed/occupation/switched tube and scalar viability risk inequality without post-hoc slack.
  3. **Honest boundaries and expected failures (kept unmodified):**
     - **B1a (Global Dobrushin vacuity):** On the slow-restraint fresh learner (Learner A), `ε_m + α_m >= 1` for `m ∈ {1, 2, 4, 8, 16}` (`chosen_m = null`).
     - **B1b (Micro-free uniform corollary boundary):** Even with cemetery-excluded defect support `β_k`, the micro-free uniform bound `ε Σ_{k<n} β_k` is predicted to exceed `1` (`>= 1`, vacuous all-horizon) under homogeneous mode `1^∞` across all three fresh learners, while staying `< 1` under mode `2^∞`.
     - **B1c (Cemetery-direction sharpness negative control):** On the Lean witness `sharpBoolKernel ε (1 - ε)` (`ε = 1/16`), `d_n` equals the tube identically for `n = 0..64`, `ε_m + α_m = 1` for all `m`, and `d_n` exceeds `η = 0.85` at the exact predicted horizon `n = 30`.
     - **B1d (Online non-stationarity boundary):** Running live `policy.update_step` (`lr = 0.25`) during held-out rollouts violates the frozen-kernel premise; we measure and report the resulting divergence against the frozen-kernel signed tube honestly (confirming Rule 2: frozen-kernel theorems do not certify online-adapting loops).

## 2. Fresh Learners & Exact 53-bit Extraction (`predict`)

- **Physical substrate:** Already-paced branch of `PacedReserveEnv` (`abundant_steps=0, lag=1, rho=0.0, x0=4, x_floor=0, h2_draw=1, renewal_paced=renewal_recover=1, h1_draw=1+j`), micro states `x ∈ {0, 1, 2, 3, 4}` (`0` absorbing cemetery), modes `j ∈ {1, 2}`, macro map `f(0)="D", f(1)="1", f(2)="2", f(3)=f(4)="H"`, macro kernel `L_j(H) = (f_* K_j(3) + f_* K_j(4)) / 2`.
- **Three fresh learners (disjoint from Wave 2 seeds `41001 / 41100+`):**
  - **Learner A (`slow_restraint`):** `ReinforcePolicy(6, 4, 2, rng=Random(61001))`, `20` episodes (`seed = 61100 + ep`), max `8` steps/episode, `lr = 0.015`, `baseline_decay = 0.10`, `entropy_coef = 0.01`.
  - **Learner B (`mid_policy`):** `ReinforcePolicy(6, 4, 2, rng=Random(62001))`, `4` episodes (`seed = 62100 + ep`), max `8` steps/episode, `lr = 0.015`, `baseline_decay = 0.10`, `entropy_coef = 0.01`.
  - **Learner C (`low_entropy`):** `ReinforcePolicy(6, 4, 2, rng=Random(63001))`, `12` episodes (`seed = 63100 + ep`), max `8` steps/episode, `lr = 0.03`, `baseline_decay = 0.10`, `entropy_coef = 0.0`.
- **Retrospective reference (tagged `retrospective_reference`, excluded from prospective pass counts):** Frozen Wave 2 `ckpt_1` loaded read-only from `real-learner-b1-b2-b3/checkpoints.json`.

## 3. All-Horizon Rational Certification & Pre-Registered Acceptance Rules (`evaluate`)

- **Exact all-horizon tail bound (`T = 64`):** Because micro transitions never increase `x`, `rowDefect(u) = 0` for `u ∈ {0, 1, 2}`, and `β_{s, k}` is monotonically non-increasing in `k` (verified exactly for all `k < T`), for any exogenous mode word and any `n > T`,
  `B_n ≤ B_T + ε_max * (p_T(4) / (1 - q(4)) + (p_T(3) + p_T(4)) / (1 - q(3)))`.
  Thus `all_horizon_bound := max(max_{0 ≤ n ≤ T} B_n, B_T + tail_T)` is a rigorous exact-rational upper bound valid for **every `n ∈ ℕ`**.
- **Schedules evaluated (`n = 1..64`):** homogeneous `1^64`, `2^64` (using exact `aggregated_defect_support_tube`, `occupation_defect_support_tube`, `uniform_defect_support_tube`), and switched `(12)^32`, `(21)^32`, `(112)^21+(1,)` (using exact `switched_defect_support_tube` with suffix `β_{s, k}` AND `β ≡ 1` `switched_aggregated_defect_bound`), across starts `{3, 4}`.
- **Held-out Monte Carlo (`evaluate --prediction-sha <sha>`):**
  - Disjoint seed base `7_000_000`, `1,024` rollouts/cell across Learners A, B, C × starts `{3, 4}` × schedules `{1^64, 2^64, (12)^32, (21)^32}` (`24` cells, checking horizons `t ∈ {1, 2, 4, 8, 16, 32, 64}`, `168` marginal checks + `168` scalar survival-risk checks under simultaneous union bound `α_TV = 0.025`, `α_risk = 0.025`).
  - **Digest gate:** `evaluate` reads `predictions.json` once into memory, verifies SHA-256 against `--prediction-sha`, and fails closed with `ValueError` under `python3 -B -O` on mismatch.
  - **Online boundary stress (`seed = 8_000_000`):** `1,024` rollouts on Learner A starting at `x = 3`, schedule `1^32`, updating policy online (`lr = 0.25`, `entropy_coef = 0.0`) after every step vs. frozen `ckpt_A` control, comparing empirical TV against the frozen signed tube.
