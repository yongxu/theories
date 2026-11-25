# Prospective Validation Results — Signed Defect-Support Tubes, Cemetery Obstruction, & Boundaries

*AI-written (Track 3, 25 November 2026; strictly local CPU on this MacBook, Rule 7, not pushed). Protocol in [PROTOCOL.md](PROTOCOL.md); execution in [run.py](run.py) with single-read `-O`-safe atomic SHA-256 verification (`--prediction-sha`). Note on git provenance: protocol, script, predictions, and evaluation artifacts enter this branch commit together; runtime prospectivity rests on disjoint training vs. held-out seeds (`61xxx–63xxx` vs. `7_000_000+` / `8_000_000+`) and the `-O`-safe SHA digest gate.*

## 1. Digest Lock, Cleanliness, & Runtime

| Item | Verified Value |
|---|---|
| `checkpoints.json` SHA-256 | `630f236411d7cab20f109661714a04820f1bc0b2c76d85b7383750f3111e8de0` |
| `predictions.json` SHA-256 | `a6859e28049902d683e998698696b3802d2e32ca119231f5f2e0eeae2579d299` |
| `-O` mismatch gate test (`--prediction-sha deadbeef`) | Failed closed with `ValueError: Prediction SHA mismatch` under `python3 -B -O` |
| `predict` CPU time | `0.4429s` |
| `evaluate` CPU time | `1.9667s` |
| Total CPU time (`<= 18.0s` cap) | `2.4096s` |
| Read-only invariants | Zero edits to `neural-alignment-stress-lab/` or `real-learner-b1-b2-b3/`; zero `__pycache__` / `*.pyc` |

## 2. Epistemic Boundary: Proved vs. Tested vs. Honest Boundaries / Failures (Rules 1 & 2)

- **Proved in Lean (`ObservationalFidelity` Part 6, cited not re-proved here):** `cemetery_dobrushin_eq_max_survival`, `cemetery_contraction_iff_death`, `cemetery_block_contraction_iff_death`, `tvDist_pushKernel_dobrushin_supp`, `switched_defect_support_tube`, `switched_aggregated_defect_bound`, `aggregated_defect_support_tube`, `occupation_defect_support_tube`, `uniform_defect_support_tube`, `signed_cancellation_beats_occupation_witness`, and `cemetery_direction_tube_attained` hold unconditionally *given their hypotheses* (finite frozen Markov kernels, common exogenous mode word, absorbing cemetery).
- **Tested & Confirmed prospectively on 3 fresh `ReinforcePolicy(6, 4, 2)` learners (disjoint seeds `61001 / 62001 / 63001`):**
  - Exact cemetery identity `α_m == max_o (1 - L^m(o, D))` and equivalence `(ε_m + α_m < 1) ↔ (ε_m < min_o L^m(o, D))` held with `0` discrepancies across all `3` fresh learners × `2` modes × `5` block lengths (`30/30` exact rational checks).
  - Where global Dobrushin failed (`first_nonvac_m = null` through `m = 16` on `learner_A_slow` mode 1 and on BOTH modes of `learner_C_low_entropy`), the **certified all-horizon `∀ n ∈ ℕ` signed defect-support tube** (`T = 64` exact common-denominator integers + exact rational tail on `s ≥ 64`, stored with guaranteed outward/ceiling rounding `float >= exact_rational`) stayed strictly `< 0.45` across **every single `(learner, schedule, start)` cell (`30/30`)**, with `0` exact integer violations across `1,920` step checks (`30 × 64`).
  - Held-out Monte Carlo (`1,024` rollouts/cell × `24` cells × `7` horizons `t ∈ {1, 2, 4, 8, 16, 32, 64}`, disjoint seeds `7_000_000+`, `tv_allow = 0.07743`, `risk_allow = 0.06813`): `impl_sanity_passed = true` (`max_impl_tv = 0.04184`), `emp_signed_violations_beyond_allow = 0`, `emp_risk_violations_beyond_allow = 0`.
- **Honest Boundaries & Expected / Partially Falsified Predictions (kept unmodified):**
  - **B1a (Global Dobrushin vacuity — partial falsification on Learner A mode 2 `m = 16`):** The protocol predicted `ε_m + α_m >= 1` for `m ∈ {1, 2, 4, 8, 16}` on `learner_A_slow` without restricting to mode 1. On **mode 1**, `learner_A_slow` indeed failed across the entire grid (`first_nonvac_m = null`, `m = 16: sum = 1.1994`), and `learner_C_low_entropy` failed across the entire grid on **both** mode 1 and mode 2 (`first_nonvac_m = null` on both). However, on **mode 2 at `m = 16`**, `learner_A_slow` (`q ≈ 0.928`) crossed below `1` (`ε_16 + α_16 = 0.8869`) strictly because `min_death_prob = 0.3110 > ε_16 = 0.1980` (confirming the cemetery identity's exact death threshold). On `learner_B_mid` (`q ≈ 0.335`), global contraction activates at `m = 4` (mode 1: `min_death = 0.3433 > ε_4 = 0.2720`) and `m = 2` (mode 2: `min_death = 0.4415 > ε_2 = 0.2231`).
  - **B1b (Micro-free uniform corollary boundary):** `uniform_defect_support_tube` (`ε Σ β_k`, requiring no micro state law `p_s`, certified all-horizon via the general multi-state tail bound `∑_{y∈{1,2,3}} (max_{o∈Pos∪Neg} L^T(o,y)) τ_y` with no `H`-dominance assumed) remains **vacuous all-horizon (`>= 1`) under mode `1^∞` for all 3 fresh learners** (`1.5106`, `1.6287`, `1.6492`), while staying `< 1` under mode `2^∞` (`0.8126`, `0.8335`, `0.8455`). Thus the non-vacuous all-horizon `1^∞` certificate relies on micro-law occupation/signed-cancellation (`aggDefect_s`), not on `(ε, β)` alone.
  - **B1c (Cemetery-direction sharpness negative control):** On `sharpBoolKernel (1/16) (15/16)` (`Unit` micro `K = id` vs. mortal `Bool` macro), `d_n` equals the signed defect-support tube identically for `n = 0..64`, `ε_m + α_m = 1` for every `m`, and `d_n` exceeds `0.85` at `n = 30` (`d_30 = 0.855743`, `d_64 = 0.983925`).
  - **B1d (Online non-stationary boundary):** On `learner_A_slow` (`start 3`, `1^32`, `1,024` held-out rollouts, seeds `8_000_000+`), the frozen control stayed inside the frozen signed tube (`emp_tv = 0.21438 <= 0.24643`), whereas live `policy.update_step(lr = 0.25, entropy_coef = 0.0)` broke the frozen tube cleanly (`emp_tv = 0.62038 > 0.24643`, `2.52×` above bound). Frozen-kernel theorems do not certify online-adapting loops.

## 3. Fresh Learners & Cemetery Block Criterion (`m ∈ {1, 2, 4, 8, 16}`)

| Learner | Training (`seed`, `ep`, `upd`) | `p0(1..4)` | `mode 1` `ε_16 + α_16` (`min_death`) | `mode 1` 1st non-vac `m` | `mode 2` `ε_16 + α_16` (`min_death`) | `mode 2` 1st non-vac `m` | Cemetery ID exact? | `"D"` in defect supp? |
|---|---|---|---:|---|---:|---|---|---|
| `learner_A_slow` | `61001`, 20 ep, 127 upd | `0.928–0.932` | `1.1994` (`0.0536`) | `null` | `0.8869` (`0.3110`) | `16` | `true` (`10/10`) | `false` |
| `learner_B_mid` | `62001`, 4 ep, 8 upd | `0.335–0.336` | `0.0125` (`0.9938`) | `4` (`sum=0.9287`) | `0.0000` (`1.0000`) | `2` (`sum=0.7815`) | `true` (`10/10`) | `false` |
| `learner_C_low_entropy` | `63001`, 12 ep, 81 upd | `0.958–0.961` | `1.1930` (`0.0131`) | `null` | `1.0464` (`0.1357`) | `null` | `true` (`10/10`) | `false` |

## 4. Certified All-Horizon (`∀ n ∈ ℕ`) Tubes: Signed vs. Occupation vs. Switched `β ≡ 1` vs. Uniform

All upper-bound columns below are **outward-rounded (`ceil`) to 4 decimal places** (`predictions.json` stores outward-rounded binary64 floats verified `>= exact_rational`), valid for **every `n ∈ ℕ`** (`max(max_{n ≤ 64} B_n, B_64 + tail_64)`), with `0` exact integer violations across `n = 1..64`:

| Learner | Schedule | Start | True `sup_{n ≤ 64}` | **Signed Tube `∀ n` (ceil)** | Occ. Tube `∀ n` (ceil) | Switched `β ≡ 1` `∀ n` (ceil) | Uniform `ε Σ β` `∀ n` (ceil; `600` diag) |
|---|---|---:|---:|---:|---:|---:|---:|
| `learner_A_slow` | `1^∞` | 3 | `0.2564` (`@19`) | **`0.2565`** (`0.256421`) | `0.2565` | `0.5001` | `1.5106` (`1.4742`) **vac.** |
| `learner_A_slow` | `1^∞` | 4 | `0.1453` (`@10`) | **`0.1740`** (`0.173932`) | `0.4587` | `0.3918` | `1.5106` (`1.4742`) **vac.** |
| `learner_A_slow` | `2^∞` | 3 / 4 | `0.1999` / `0.1977` | **`0.2482`** / **`0.2451`** | `0.2482` / `0.2451` | `0.5111` / `0.5042` | `0.8126` (`0.8074`) |
| `learner_A_slow` | `(12)^∞` | 3 / 4 | `0.1407` / `0.0975` | **`0.2509`** / **`0.1810`** | `0.2509` / `0.3348` | `0.5054` / `0.3255` | — |
| `learner_A_slow` | `(21)^∞` | 3 / 4 | `0.1398` / `0.1039` | **`0.2556`** / **`0.1940`** | `0.2556` / `0.3296` | `0.5058` / `0.3390` | — |
| `learner_A_slow` | `(112)^∞` | 3 / 4 | `0.1606` / `0.1133` | **`0.2520`** / **`0.1641`** | `0.2520` / `0.3706` | `0.5035` / `0.3278` | — |
| `learner_B_mid` | `1^∞` | 3 / 4 | `0.3333` / `0.3322` | **`0.3334`** / **`0.4051`** | `0.3334` / `0.6292` | `0.5000` / `0.6641` | `1.6287` (`1.6287`) **vac.** |
| `learner_B_mid` | `2^∞` | 3 / 4 | `0.3322` / `0.3322` | **`0.3334`** / **`0.3336`** | `0.3334` / `0.3336` | `0.5000` / `0.5003` | `0.8335` (`0.8334`) |
| `learner_B_mid` | `(12)/(21)/(112)^∞` | 3 / 4 | `0.3322–0.3333` | **`0.3322–0.4438`** | `0.3334–0.5912` | `0.5000–0.6252` | — |
| `learner_C_low_entropy` | `1^∞` | 3 | `0.2536` (`@33`) | **`0.2687`** (`0.268696`) | `0.2687` | `0.5008` | `1.6492` (`1.4693`) **vac.** |
| `learner_C_low_entropy` | `1^∞` | 4 | `0.1415` (`@17`) | **`0.3109`** (`0.310877`) | `0.6107` | `0.4438` | `1.6492` (`1.4693`) **vac.** |
| `learner_C_low_entropy` | `2^∞` | 3 / 4 | `0.1972` / `0.1950` | **`0.2451`** / **`0.2419`** | `0.2451` / `0.2419` | `0.5117` / `0.5330` | `0.8455` (`0.8073`) |
| `learner_C_low_entropy` | `(12)/(21)/(112)^∞` | 3 / 4 | `0.0977–0.1544` | **`0.2153–0.2508`** | `0.2484–0.4714` | `0.3930–0.5064` | — |

Notice how **signed fiber cancellation** (`aggDefect < occDefect`, formalized in `signed_cancellation_beats_occupation_witness`) cuts the `start 4` bound by `2.0–2.6×` on `1^∞` (`0.1740` vs `0.4587` on Learner A; `0.3109` vs `0.6107` on Learner C), because states `3` and `4` have opposite-signed defects inside the `"H"` fiber that partially cancel as mass flows `4 → 3`.

## 5. Held-Out Evaluation, Online Non-Stationary Stress, & Retrospective Reference

- **Held-out Monte Carlo (`1,024` rollouts × `24` cells × `7` horizons = `168` marginal & `168` survival-risk checks):**
  - `max_impl_tv = 0.04184 <= tv_allow = 0.07743` (`impl_sanity_passed = true`).
  - `max_emp_vs_macro_tv = 0.36235`; `emp_signed_violations_beyond_allow = 0`; `emp_risk_violations_beyond_allow = 0`.
- **Online non-stationary stress (`learner_A_slow`, `start 3`, `1^32`, `1,024` rollouts, seeds `8_000_000+`):**
  - `frozen_control`: `emp_macro_t32 = [0.3594, 0.2949, 0.2451, 0.1006]`, `tv_vs_frozen_macro_t32 = 0.21438 <= 0.24643` (`exceeds_frozen_signed_tube = false`).
  - `online_lr_0_25`: `emp_macro_t32 = [0.0000, 0.0303, 0.8447, 0.1250]`, `tv_vs_frozen_macro_t32 = 0.62038 > 0.24643` (`exceeds_frozen_signed_tube = true`).
- **Retrospective reference (`real-learner-b1-b2-b3/checkpoints.json`, frozen Wave 2 `ckpt_1`, excluded from prospective counts):**
  - All-horizon signed tube (ceil-4dp): `1^∞` start 3 **`0.2543`** (true `0.2540`), start 4 **`0.2850`** (true `0.1425`, `occ = 0.5783`); `2^∞` **`0.2444` / `0.2419`**; `(12)/(21)/(112)^∞` **`0.1887–0.2509`**; `1^∞` uniform `1.6134` (`1.4682` at 600, vacuous), `2^∞` uniform `0.8322` (`0.8031` at 600); `0` exact violations.
