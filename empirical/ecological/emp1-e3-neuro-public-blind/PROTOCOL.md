# `EMP1-E3` Pre-Registered Protocol: Public Human Fear Extinction/Reinstatement SCR (`NS-09`) & Pupillometry Uncertainty Reset (`NS-08`)

> **Status:** `PRE-REGISTERED / NO-PEEKING BLIND EVALUATION`
> **Epistemic Boundary (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`
> **Normative Boundary (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Datasets & Provenance (Public Open Licenses)

1. **`E3a` (`NS-09` Fear Extinction & Reinstatement SCR):**
   - Source: Zenodo Record `5648055` (*Effects of intolerance of uncertainty on subjective and psychophysiological measures...*, License: `CC-BY-4.0`).
   - File: `data/e3a_scr/data_SCR_long_iu_hamburg_reading.csv` (`3,328` rows, `64` subjects × `2` stimuli `CS+/CS-` × `26` trials across `ACQ` `1..9`, `EX` `1..9`, `REIN` `1..4`, `REEX` `1..4`).
   - Target variable: Differential SCR `y_t = SCR(CS+, t) - SCR(CS-, t)`.
   - Strict Split: Fit model parameters per subject **strictly on `ACQ (1..9)` and `EX (1..9)`** (`18` trials/subject). Evaluate blind on held-out `REIN (1..4)` + `REEX (1..4)` (`8` trials/subject = `512` differential test points across `64` subjects).

2. **`E3b` (`NS-08` Pupillometry & Unexpected Uncertainty / LC-NE Reset):**
   - Source: `TheComputationalBrain/Adalearn` (`Project/adalearn_pupil/group_csv_files/`, doi `10.64898/2026.02.26.708148`, open GitHub repository).
   - Files: `behavioural_df.csv` (`51,150` trials), `computational_var_df.csv` (`51,150` trials), `outcome_epoched_pupil_df.csv` (`36,570` included epochs across `28` participants), `outcome_epochs_columns_df.csv`, `outcome_epochs_time_df.csv`, exclusion files.
   - Evoked Pupil Scalar: Mean baseline-corrected pupil amplitude across post-outcome samples `33..99` (`t in [0.30s, 1.39s]`).
   - Strict Split: For each included participant, fit linear calibration weights strictly on `task_session <= 11` (`dev/fit`) and evaluate blind on held-out `task_session >= 12` (`heldout`), computing causal uncertainty signals from `outcome` sequence alone.

---

## 2. Models & Equally-Informed Rivals

### `E3a` (`NS-09`)
- **`M_DualTrace`**: Slow excitatory trace `E_t` (updated in `ACQ`, slow decay `lambda_E` in `EX`) + context-gated inhibitory lid `I_t` (learned in `EX` with rate `eta_I`, gated by context-match `m_ctx`). On `REIN` (unsignaled US + context shift) and `REEX`, lid disinhibition reveals `y_hat_t = E_t - m_ctx * I_t` before re-extinction.
- **`R1_SingleRW`**: Single-scalar Rescorla–Wagner trace `V_t` (learned in `ACQ`, extinguished toward `0` in `EX`, monotonically decaying from `V_end_EX` in `REIN`/`REEX` without a hidden slow trace).
- **`R2_SingleHysteresis_Reinstated`**: Equally-informed single-scalar rival: single trace `V_t` PLUS an explicit US-reinstatement shock rebound fraction `kappa * mean(ACQ_late)` at `REIN` onset (giving a strong single-trace explanation of reinstatement without a dual excitatory/inhibitory lid).
- **`R3_EndEX_Null`**: Predicts constant persistence of late-extinction SCR (`mean(EX[7..9])`).

### `E3b` (`NS-08`)
- **`M_LCNE_DualUncertainty`**: Causal Bayesian change-point hazard filter over binary outcomes estimating both **expected uncertainty** `u_exp = p_hat * (1 - p_hat)` and **unexpected uncertainty (change-point posterior / surprise reset)** `u_unexp = CPP_t`, predicting evoked pupil and behavioral learning-rate jumps.
- **`R1_FixedAlphaRW`**: Fixed learning-rate (`alpha = 0.15`) Rescorla–Wagner model using unsigned `|RPE_t|` alone (no separate unexpected-uncertainty reset).
- **`R2_ExpectedUncertOnly`**: Tracks smoothed running Bernoulli variance `u_exp` without change-point reset.

---

## 3. Pre-Registered Hypotheses & Rule 2 Falsifiers

All statistical comparisons use two-sided or one-sided paired exact/Monte-Carlo sign-flip permutation tests (`10,000` permutations, fixed seed `20261209`, threshold `p < 0.05`).

1. **`E3a_H1_reinstatement_revival_present`**: Mean subject-level revival `mean(REIN[1..2]) - mean(EX[8..9]) > 0` (`p < 0.05`).
2. **`E3a_H2_dual_trace_beats_single_rw`**: On blind `REIN + REEX` RMSE, `M_DualTrace < R1_SingleRW` (`p < 0.05`).
3. **`E3a_H3_dual_trace_beats_hysteresis_rival`**: On blind `REIN + REEX` RMSE, `M_DualTrace < R2_SingleHysteresis_Reinstated` (`p < 0.05`). **Falsifier:** If `p >= 0.05` or `R2` achieves lower/equal RMSE, record **`DEFEATED`** verbatim.
4. **`E3b_H1_pupil_tracks_unexpected_uncertainty`**: On held-out `task_session >= 12`, within-subject Fisher-z correlation of `u_unexp` with evoked pupil `> 0` (`p < 0.05`) AND `M_LCNE_DualUncertainty` beats `R1_FixedAlphaRW` (`|RPE|`) on held-out pupil `R^2` (`p < 0.05`). **Falsifier:** If `R1` ties or beats `M_LCNE_DualUncertainty`, record **`DEFEATED`** verbatim.
5. **`E3b_H2_cp_reset_predicts_behavioral_lr`**: On held-out `task_session >= 12`, `M_LCNE_DualUncertainty` predicts human behavioral learning-rate jumps (`0 <= outcome_dist_to_cp <= 3` vs. `> 5`) with higher held-out correlation / lower RMSE than `R1_FixedAlphaRW` and `R2_ExpectedUncertOnly` (`p < 0.05`). **Falsifier:** If beaten or tied (`p >= 0.05`), record **`DEFEATED`** verbatim.
6. **`E3_H_daoli_firewalls`**: `tools/daoli.py` trajectory audit preserves `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) and `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).
