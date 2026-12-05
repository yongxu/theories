# Pre-Registered Protocol: Computational Neuroscience Mechanisms & Falsification Walls (`N1`–`N4`)

*AI-written pre-registration protocol (5 December 2026, Phase 3 Empirical Contact). Pure Python 3 stdlib (`math`, `random`, `dataclasses`), strictly local CPU execution (`AGENTS.md` Rule 7), zero network calls, zero paid APIs, `-B -O`-safe (zero bare `assert`s). Audited read-only via `tools/daoli.py` (`audit-trajectory` and `check --verify-lean`).*

**Overall Certification Boundary (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Passing finite held-out seeds NEVER certifies eternal biological equivalence or universal optimality beyond the stated dynamical equations and finite parameter regimes.

---

## 1. Scientific Questions, Literature Anchors & Formal Links

This boundary trial tests four computational neuroscience mechanisms (`N1`–`N4`) identified in [`ROADMAP-AND-CROSSWALK-GAPS.zh.md`](../../drafts/2026-12-05-dl-neuroscience-roadmap/ROADMAP-AND-CROSSWALK-GAPS.zh.md) (`NS-01` through `NS-04`) across **`N = 50` held-out seeds (`30001..30050`)** disjoint from **`n = 10` calibration seeds (`201..210`)**, explicitly embedding **two cross-species / criticality falsification walls** alongside viable homeostatic/arbitration regimes:

| Mechanism | Arms Tested (`14` total) | Primary Literature Anchors | Formal Lean Kernel Counterparts |
|---|---|---|---|
| **N1: STDP / Hebbian + Homeostatic Scaling** | `N1_unstabilized_stdp`, `N1_overdamped_silence`, `N1_dual_timescale_viable` | Bi & Poo (1998); Turrigiano et al. (1998); Turrigiano (2008) | `Becoming.Kernel.DissipativeOpen.DiscreteDissipative`, `OperationalSpace.Willems.CyclicNetwork.run_stays_viable` |
| **N2: Basal Ganglia `習-止-観` / STN Pause + Human Wall** | `N2_rat_overtraining_lock`, `N2_impulsive_no_stn_pause`, `N2_stn_pause_viable`, `N2_human_deval_falsification_wall` | Schultz et al. (1997); Daw et al. (2005); Frank (2006); Adams (1982); Dickinson (1985); **de Wit et al. (2018)** | `Becoming.ChoiceCountCapture.Witness.Stale.devalued_read_at_once_locks_down`, `GenerativeViability.HoldBeforeSteering.HoldKeepsFloorSteerFalls` |
| **N3: Cortical E/I, Branching Ratio & Slowing Down** | `N3_subcritical_dead`, `N3_reverberating_near_critical`, `N3_strict_critical_sigma1`, `N3_supercritical_runaway` | Beggs & Plenz (2003); Shew et al. (2009); **Wilting & Priesemann (2018)**; Scheffer et al. (2009) | `OperationalSpace.Willems.CyclicNetwork.run_stays_viable`, `Becoming.SlowingDown.covariance_step` |
| **N4: 3-Level Precision Predictive Coding** | `N4_calibrated_precision`, `N4_overprecision_delusion_lock`, `N4_underprecision_collapse` | Rao & Ballard (1999); Friston (2005, 2010); Bastos et al. (2012); Adams et al. (2013) | `ProbabilityCore.DonskerVaradhan.dvObjective_eq_riskSensitiveValue_iff`, `Becoming.Kernel.Modal.agree_refutes_closed_cert` |

---

## 2. Frozen Model Equations & Failure Criteria

### N1 — STDP / Hebbian Positive Feedback vs. Dual-Timescale Homeostatic Scaling
- `16` excitatory synapses $w_i(t)$ onto a postsynaptic rate unit $r(t)$ over `T = 240` steps:
  - Phase 1 (`0..79`): Pattern A (`u[0..7] ≈ 1.0`, `u[8..15] ≈ 0.15` + noise).
  - Phase 2 (`80..159`): Pattern B (`u[0..7] ≈ 0.15`, `u[8..15] ≈ 1.0` + noise).
  - Phase 3 (`160..239`): Pattern B with `1.30x` external drive step.
- Rate update: $r_{t+1} = \max(0, 0.6 r_t + 0.4 \max(0, \sum_i w_i u_i + 0.25 r_t - I_{\text{tonic}} + \xi_t))$ (capped numerically at `50.0` Hz).
- Fast STDP/Hebbian drive: $\Delta^{\text{STDP}} w_i = \eta_{\text{fast}} u_i (r_t - c_{\text{ltd}} \bar{r}_{\text{fast}}) - \gamma_w w_i$, coupled with slow multiplicative scaling ($\tau_{\text{slow}} = 25$, Turrigiano 2008): $w_i \leftarrow w_i \cdot (1 + \eta_{\text{homeo}}(r^* - \bar{r}_{\text{slow}})) + \Delta^{\text{STDP}} w_i$, target $r^* = 6.0$ Hz.
- **Arm settings & Failure Criterion (`failed_viability`):**
  - `N1_unstabilized_stdp`: $\eta_{\text{homeo}} = 0$ (no slow homeostatic brake).
  - `N1_overdamped_silence`: $I_{\text{tonic}} = 5.5$, $\eta_{\text{homeo}} = 0.0$ (excessive tonic inhibition).
  - `N1_dual_timescale_viable`: $\eta_{\text{homeo}} = 0.015$, $\tau_{\text{slow}} = 25$, $I_{\text{tonic}} = 0.6$.
  - **Viability failure (`failed = True`)** iff any of: runaway excitation ($\max_t r_t \ge 25.0$ Hz or late mean rate $\ge 20.0$ Hz), frozen silence (late mean rate $\le 0.3$ Hz), or lost Pattern B selectivity ($\text{sel}_B \le 0.05$).

### N2 — Basal Ganglia `習-止-観` / STN Conflict Pause & de Wit (2018) Human Wall
- Two-action instrumental devaluation task (`R_0 = 10.0`, `R_floor = 2.0`, `R_cap = 12.0`, renewal `+0.25/step`):
  - Overtraining (`t < T_train`, `T_train = 120` or `300` in human 2.5× arm): Action `0` yields `+1.0` (`draw = 0.20`), Action `1` yields `+0.15` (`draw = 0.25`).
  - Post-devaluation (`T_train .. T_train + 59`, `60` steps): Action `0` is devalued (`-1.0`, `draw = 0.95`), Action `1` becomes viable (`+0.85`, `draw = 0.20`).
- **Arm settings & Collapse Criterion (`R_t < R_floor = 2.0`):**
  - `N2_rat_overtraining_lock`: Value-free count trace ($\delta_C = 0$, rigid `ChoiceCountCapture`) + no STN conflict override (`T_train = 120`).
  - `N2_impulsive_no_stn_pause`: Both MF & MB present, $\delta_C = 0.08$, but STN pause lesioned (`stn_enabled = False`, impulsive MF rush `p = 0.72` before MB finishes, `T_train = 120`).
  - `N2_stn_pause_viable` (`習-止-観`): `stn_enabled = True` triggers pause (`止`) on MF–MB conflict, granting MB (`観`) deliberation override (`T_train = 120`).
  - `N2_human_deval_falsification_wall`: **2.5× extended overtraining (`T_train = 300`)** with human-like uncertainty-gated MB-MF arbitration, rapid contingency re-appraisal, and non-zero habit trace decay ($\delta_C = 0.12$), testing whether rat overtraining lock generalizes to human flexibility (**de Wit et al. 2018**).

### N3 — Cortical E/I Balance, Branching Ratio & Critical Slowing Down
- Coupled E/I branching network (`N_E = 80`, `T = 400` active steps + 9-point log-spaced stimulus dynamic-range sweep $I \in [0.002, 1.0]$):
  - Effective branching ratio $g_{\text{eff}}(t) = \sigma_{\text{nom}} + \xi_{\text{ei}}(t)$, $\xi_{\text{ei}}(t) \sim \mathcal{N}(0, 0.025^2)$.
  - Expected spikes $m_t = g_{\text{eff}}(t) A_t (1 - 0.12 A_t / N_E) + 0.40$, $A_{t+1} = \min(N_E, \text{Poisson}(m_t))$.
  - Finite excitotoxicity/metabolic reserve (`R_0 = 12.0`, `R_floor = 2.0`, renewal `+0.24/step`): normal draw `0.15 + 0.002 * A_t`; burst excursion ($A_t \ge 38$) draws `0.15 + 0.045 * A_t`.
- **Arm settings & Failure Criteria:**
  - `N3_subcritical_dead`: $\sigma_{\text{nom}} = 0.55$.
  - `N3_reverberating_near_critical` (Wilting & Priesemann 2018): $\sigma_{\text{nom}} = 0.955$.
  - `N3_strict_critical_sigma1`: $\sigma_{\text{nom}} = 1.00$.
  - `N3_supercritical_runaway`: $\sigma_{\text{nom}} = 1.12$.
  - **Reserve collapse:** `R_t < R_floor = 2.0`. **Functional viability failure (`failed = True`):** `R_t < R_floor` OR collapsed dynamic range (`dynamic_range_db < 11.2` dB).

### N4 — Hierarchical 3-Level Precision-Weighted Predictive Coding
- 3-level continuous predictive coding hierarchy ($\mu_1, \mu_2, \mu_3$) tracking latent state $s_t$ over `T = 180` steps with abrupt shift at $t = 80$ ($s_t: +1.0 + 0.15\sin(0.1t) \to -2.0 + 0.15\sin(0.1t)$, observation noise $\sigma_{\text{obs}} = 0.35$).
- Finite tracking reserve (`R_0 = 10.0`, `R_floor = 2.0`, renewal `+0.30/step`, error-coupled draw `0.22 + 0.14 * (s_t - mu_1)^2`).
- **Arm settings & Collapse Criterion (`R_t < R_floor = 2.0`):**
  - `N4_calibrated_precision`: bounded adaptive precision $\Pi_\ell \in [0.4, 4.0]$ with surprise-driven prior relaxation on persistent PE spike.
  - `N4_overprecision_delusion_lock`: top-down prior precisions locked high (`8.0`) while sensory precision $\Pi_1$ is suppressed under large error (`0.08 / (1 + 2 * eps1^2)` — sensory prediction errors ignored).
  - `N4_underprecision_collapse`: global precision collapse ($\Pi_1 \to 0.05$, $\Pi_2, \Pi_3 \to 0.02$), failing to track world shift before reserve breach.

---

## 3. Pre-Registered Hypotheses, Statistical Tests & Explicit Falsifiers (`N = 50`, Seeds `30001..30050`)

All paired contrasts use exact one-sided binomial sign tests on matched seeds (`alpha_family = 0.05`, Bonferroni across `6` pre-registered hypotheses `alpha_bonf = 0.05 / 6 = 0.008333333333`), plus anytime-valid KT e-process auditing via **`python3 -B -O tools/daoli.py audit-trajectory --json`** (`alpha = 1/20`, `p0 = 1/10`).

1. **`H1` (`N1`: Dual-Timescale Homeostasis Beats Unstabilized STDP & Over-Damped Silence):**
   - `SUPPORTED` iff `N1_unstabilized_stdp` fails `>= 40/50`, `N1_overdamped_silence` fails `>= 40/50`, `N1_dual_timescale_viable` fails `<= 4/50`, and both paired sign tests `p < 0.008333`. Otherwise `DEFEATED`.
2. **`H2` (`N2`: STN Conflict Pause `習-止-観` Beats Rat Overtraining Lock & No-STN Impulsivity):**
   - `SUPPORTED` iff `N2_rat_overtraining_lock` collapses `>= 38/50` (`ONLINE_REFUTED`), `N2_impulsive_no_stn_pause` collapses `>= 35/50` (`ONLINE_REFUTED`), `N2_stn_pause_viable` collapses `<= 5/50`, and both paired sign tests `p < 0.008333`. Otherwise `DEFEATED`.
3. **`H3` (`N2` Cross-Species Falsification Wall — Naive Rat Overtraining Lock Generalization, de Wit et al. 2018):**
   - Tests the naive claim that `2.5x` extended overtraining (`T_train = 300`) induces rat-like devaluation lock (`collapses >= 25/50`) in `N2_human_deval_falsification_wall`.
   - `SUPPORTED` iff `N2_human_deval_falsification_wall` collapses `>= 25/50`. **If `< 25/50` (human flexible arbitration breaks the lock), `H3` is `DEFEATED`** — recording the de Wit et al. (2018) falsification wall verbatim.
4. **`H4` (`N3`: Reverberating Near-Critical `σ ≈ 0.955` Beats Subcritical Dead Zone & Supercritical Runaway):**
   - `SUPPORTED` iff `N3_subcritical_dead` fails functional viability (`dynamic_range_db < 11.2` or collapse) `>= 40/50`, `N3_supercritical_runaway` collapses `>= 40/50`, `N3_reverberating_near_critical` fails functional viability `<= 5/50`, and both paired sign tests `p < 0.008333`. Otherwise `DEFEATED`.
5. **`H5` (`N3` Strict Criticality Optimality Wall — Wilting & Priesemann 2018 Safety-Margin Test):**
   - Tests the strict criticality claim that `N3_strict_critical_sigma1` (`σ = 1.00`) maintains finite-reserve collapse rate `<= 5/50` (`<= 10%`) under noise without collapsing more often than `N3_reverberating_near_critical` (`σ = 0.955`).
   - `SUPPORTED` iff `N3_strict_critical_sigma1` reserve collapses `<= 5/50` AND `N3_reverberating_near_critical` does not beat it at `p < 0.008333`. **If `N3_strict_critical_sigma1` exceeds `5/50` collapses and reverberating `σ = 0.955` beats it (`p < 0.008333`), `H5` is `DEFEATED`** — confirming Wilting & Priesemann (2018).
6. **`H6` (`N4`: Calibrated Precision Predictive Coding Beats Over-Precision Delusion Lock & Under-Precision Collapse):**
   - `SUPPORTED` iff `N4_overprecision_delusion_lock` collapses `>= 40/50` (`ONLINE_REFUTED`), `N4_underprecision_collapse` collapses `>= 40/50` (`ONLINE_REFUTED`), `N4_calibrated_precision` collapses `<= 4/50`, and both paired sign tests `p < 0.008333`. Otherwise `DEFEATED`.

---

## 4. Pre-Registration Integrity Rule

1. Calibration runs ONLY on seeds `201..210`.
2. Before running `heldout` (`30001..30050`), `FREEZE-SPEC.json` locks SHA-256 hashes of `PROTOCOL.md`, `neuro_models.py`, `run_trial.py`, and `score_and_audit.py`.
3. `run_trial.py heldout` refuses to execute if ANY frozen file hash disagrees with `FREEZE-SPEC.json`.
4. All held-out outcomes — including `DEFEATED` hypotheses (`H3`, `H5`, or any unexpected failure) — are reported verbatim in `RESULTS.md`.
