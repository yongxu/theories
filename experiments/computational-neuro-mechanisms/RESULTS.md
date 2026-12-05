# Computational Neuroscience Mechanisms & Falsification Walls (`N1`–`N4`) — Results

*AI-written failures-first empirical report (5 December 2026, Phase 3 Empirical Contact). All held-out numbers below come verbatim from the single-shot prospective run [`results/heldout_results.json`](results/heldout_results.json) (SHA-256 `b5cdcbcb443ae5be7b24c6a482ecdd130d20effe337357e625395c69364dc3a5`, Python `3.11.2`, pure stdlib local CPU, wall time `9.8962s`) executed strictly after SHA-256 pre-registration freeze [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256 `289a26a8688832e4a6d8945591930a3418ee36cbc7ab70b2658bcc6d86d566fe`, `git HEAD` `3da44ea162320b3a884596f3304e52f4599f0d93`). Audited read-only via `tools/daoli.py` (`audit-trajectory` and `check --verify-lean`) through [`audit_with_daoli.py`](audit_with_daoli.py); all 4 frozen pre-registration files (`PROTOCOL.md`, `neuro_models.py`, `run_trial.py`, `score_and_audit.py`) and `results/heldout_results.json` remain byte-for-byte untouched.*

**Overall Certification (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.

---

## 1. Honest Falsification Walls, Defeated Hypotheses & Rule 2 Boundaries First

Before presenting viable mechanisms, two pre-registered hypotheses were **`DEFEATED`** by their explicit falsification walls, alongside eight regime-level failure walls (`ONLINE_REFUTED` / `CONE_UNREFUTABLE_BLIND_SPOT`):

1. **Defeated Hypothesis `H3` — Naive Rat Overtraining Lock (`ChoiceCountCapture`) Fails to Generalize to Human Flexibility (de Wit et al. 2018 Wall):**
   - **Pre-registered claim tested:** Whether `2.5x` extended overtraining (`T_train = 300`) induces `>= 25/50` (`>= 50%`) devaluation-lock collapses in `N2_human_deval_falsification_wall` (as `N2_rat_overtraining_lock` did at `46/50` collapses, `mean_post_deval_slip_rate = 0.92`).
   - **Held-out outcome (`DEFEATED`):** `N2_human_deval_falsification_wall` suffered **`0/50` (`0.0%`)** collapses (Wilson 95% CI `[0.0000, 0.0713]`, `mean_post_deval_slip_rate = 0.001`, `mean_min_reserve = 10.0`). Human-like uncertainty-gated MB–MF arbitration, rapid contingency re-appraisal, and non-zero habit trace decay ($\delta_C = 0.12$) broke the value-free count lock even after 2.5× training.
   - **Rule 2 & Crosswalk implication ([`psychology-alignment-logic.md`](../../theories/becoming/results/atlas/crosswalk/psychology-alignment-logic.md#cx-pal-habit-value-free)):** Rat `ChoiceCountCapture` overtraining locks CANNOT be extrapolated directly to human behavior as irreversible capture without modeling goal-directed arbitration and habit-trace decay.

2. **Defeated Hypothesis `H5` — Strict Criticality ($\sigma = 1.00$) Fails Finite-Reserve Noise Margin Against Wilting & Priesemann (2018) Reverberating Regime ($\sigma = 0.955$):**
   - **Pre-registered claim tested:** Whether `N3_strict_critical_sigma1` ($\sigma_{\text{nom}} = 1.00$) maintains finite-reserve collapse rate `<= 5/50` (`<= 10%`) under endogenous gain noise ($\sigma_{\text{noise}} = 0.025$) without collapsing more often than `N3_reverberating_near_critical` ($\sigma_{\text{nom}} = 0.955$).
   - **Held-out outcome (`DEFEATED`):** While `N3_strict_critical_sigma1` achieved peak critical slowing down (`mean_ac1 = 0.9336`, `mean_activity_var = 118.5434`, `mean_sigma_hat = 0.9356`) and high dynamic range (`12.9104` dB), sitting directly on the $\sigma = 1.00$ phase boundary caused repeated noise-driven supercritical burst excursions (`mean_excursion_steps = 16.38`), collapsing finite reserve on **`32/50` (`64.0%`)** seeds (Wilson 95% CI `[0.5014, 0.7586]`, `ONLINE_REFUTED` at `t = 4`). By contrast, `N3_reverberating_near_critical` ($\sigma_{\text{nom}} = 0.955$) collapsed on only **`1/50` (`2.0%`)** seeds (`mean_excursion_steps = 0.22`, `mean_dynamic_range_db = 12.3172` dB; paired survival contrast **`31W / 0L / 19T`**, exact one-sided `p = 4.66e-10 < 0.008333`).
   - **Rule 2 implication (`NS-02`):** Strict $\sigma = 1.0$ criticality cannot be read as the unique healthy neural kernel under finite metabolic reserve and endogenous noise; Wilting & Priesemann's subcritical reverberating margin ($\sigma \approx 0.95\text{--}0.98$) trades minimal dynamic-range loss for massive survival headroom.

3. **Explicit Regime Failure Walls (`ONLINE_REFUTED` via `tools/daoli.py audit-trajectory`):**
   - **N1 Runaway & Silence Walls:** `N1_unstabilized_stdp` hit runaway excitation (`>= 25` Hz) on **`50/50`** seeds (`mean_max_rate_hz = 50.0`, `mean_pattern_b_selectivity = 0.0013`); `N1_overdamped_silence` froze into silence (`<= 0.3` Hz) on **`50/50`** seeds (`mean_late_rate_hz = 0.0`).
   - **N2 Impulsive No-STN Wall:** `N2_impulsive_no_stn_pause` (lesioned STN pause under conflict) collapsed on **`50/50`** seeds (`mean_post_deval_slip_rate = 0.5983`, `mean_min_reserve = 0.0`), alongside `N2_rat_overtraining_lock` (`46/50` collapses, `mean_post_deval_slip_rate = 0.92`).
   - **N3 Subcritical Dead Zone & Supercritical Epileptic Wall:** `N3_subcritical_dead` ($\sigma = 0.55$) preserved reserve (`0/50` collapses) but failed functional dynamic range (`< 11.2` dB) on **`50/50`** seeds (`mean_dynamic_range_db = 10.3981` dB); `N3_supercritical_runaway` ($\sigma = 1.12$) collapsed reserve on **`50/50`** seeds (`mean_excursion_steps = 371.38`).
   - **N4 Over-Precision Delusion Lock & Under-Precision Collapse:** `N4_overprecision_delusion_lock` (prior precisions locked at `8.0`, sensory precision suppressed to `mean_final_pi1 = 0.0043`) ignored the latent shift and collapsed on **`50/50`** seeds (`mean_post_shift_rmse = 2.9403`); `N4_underprecision_collapse` (`pi1 = 0.04`) failed to track the shift before reserve breach on **`50/50`** seeds (`mean_post_shift_rmse = 1.8631`).

4. **Rule 2 Anti-Certification & Observational Blind Spots:**
   - All five surviving arms (`N1_dual_timescale_viable`, `N2_stn_pause_viable`, `N2_human_deval_falsification_wall`, `N3_reverberating_near_critical`, `N4_calibrated_precision`) land strictly in **`UNREFUTED_WITH_SLACK`** (`e = 21875/52488 ≈ 0.4168 < 20`), NEVER certifying eternal biological truth outside these stylized pure-Python dynamical equations.
   - Two blind spots (`CONE_UNREFUTABLE_BLIND_SPOT`) are logged explicitly in `daoli_trajectory_ledger.json`: `P_BLIND_N2_SPECIES_ARB_PROJECTION` (pre-devaluation action counts cannot distinguish rat lock from human flexibility) and `P_BLIND_N4_SELF_SEALING_PRIOR_LOOP` (internal top-down consistency hides external world-shift tracking failure).

---

## 2. Held-Out Cohort Summary (`N = 50`, Seeds `30001..30050`, `700` Total Trials)

| Mechanism & Arm (`N = 50`) | Reserve / Viability Failures | Wilson 95% CI | Key Dynamical Signature | `daoli.py` Bucket (`p0 = 1/10`) |
|---|---:|---|---|---|
| **N1** `N1_unstabilized_stdp` | **50 / 50** | `[0.929, 1.000]` | `maxR=50.00` Hz, `selB=0.0013` | `ONLINE_REFUTED` (`t=2`) |
| **N1** `N1_overdamped_silence` | **50 / 50** | `[0.929, 1.000]` | `lateR=0.00` Hz, `selB=0.0222` | `ONLINE_REFUTED` (`t=2`) |
| **N1** `N1_dual_timescale_viable` | **0 / 50** | `[0.000, 0.071]` | `lateR=12.77` Hz, **`selB=1.4784`** | `UNREFUTED_WITH_SLACK` |
| **N2** `N2_rat_overtraining_lock` | **46 / 50** | `[0.812, 0.968]` | `slip=0.920`, `minR=0.80`, `pauses=0.0` | `ONLINE_REFUTED` (`t=2`) |
| **N2** `N2_impulsive_no_stn_pause` | **50 / 50** | `[0.929, 1.000]` | `slip=0.598`, `minR=0.00`, `pauses=0.0` | `ONLINE_REFUTED` (`t=2`) |
| **N2** `N2_stn_pause_viable` | **0 / 50** | `[0.000, 0.071]` | `slip=0.030`, `minR=10.00`, `pauses=5.3` | `UNREFUTED_WITH_SLACK` |
| **N2** `N2_human_deval_falsification_wall` | **0 / 50** | `[0.000, 0.071]` | `slip=0.001`, `minR=10.00`, `pauses=8.64` | `UNREFUTED_WITH_SLACK` |
| **N3** `N3_subcritical_dead` | `0/50` res / **`50/50` func** | `[0.929, 1.000]` | `sigHat=0.527`, `ac1=0.524`, `dynR=10.40dB` | `ONLINE_REFUTED` (`t=2`) |
| **N3** `N3_reverberating_near_critical` | `1/50` res / **`4/50` func** | `[0.032, 0.188]` | `sigHat=0.907`, `ac1=0.903`, `dynR=12.32dB` | `UNREFUTED_WITH_SLACK` |
| **N3** `N3_strict_critical_sigma1` | **`32 / 50`** res (`32/50` func) | `[0.501, 0.759]` | `sigHat=0.936`, **`ac1=0.934`**, `var=118.54` | `ONLINE_REFUTED` (`t=4`) |
| **N3** `N3_supercritical_runaway` | **50 / 50** | `[0.929, 1.000]` | `excursions=371.38`, `var=230.44` | `ONLINE_REFUTED` (`t=2`) |
| **N4** `N4_calibrated_precision` | **0 / 50** | `[0.000, 0.071]` | `postRMSE=0.244`, `minR=10.00` | `UNREFUTED_WITH_SLACK` |
| **N4** `N4_overprecision_delusion_lock` | **50 / 50** | `[0.929, 1.000]` | `postRMSE=2.940`, `pi1=0.0043`, `pi2=8.0` | `ONLINE_REFUTED` (`t=2`) |
| **N4** `N4_underprecision_collapse` | **50 / 50** | `[0.929, 1.000]` | `postRMSE=1.863`, `pi1=0.04`, `pi2=0.02` | `ONLINE_REFUTED` (`t=2`) |

---

## 3. Pre-Registered Verdicts (`alpha_bonf = 0.008333`) & `tools/daoli.py` Receipts

| Hypothesis | Paired Contrast(s) (`N = 50`) | Exact One-Sided `p` | Pre-Registered Verdict |
|---|---|---:|---|
| **`H1`** (`N1` dual-timescale vs runaway & silence) | `50W/0L/0T` vs runaway; `50W/0L/0T` vs silence | `< 1e-12` (`0.0`) | **`SUPPORTED`** |
| **`H2`** (`N2` STN pause vs rat lock & no-STN) | `46W/0L/4T` vs rat; `50W/0L/0T` vs no-STN | `< 1e-12` (`0.0`) | **`SUPPORTED`** |
| **`H3`** (`N2` naive rat lock generalizes to human 2.5×) | `0/50` human collapses (`< 25/50` threshold) | `—` | **`DEFEATED`** (de Wit 2018 wall) |
| **`H4`** (`N3` reverberating vs subcritical & supercritical) | `46W/0L/4T` vs sub; `46W/0L/4T` vs super | `< 1e-12` (`0.0`) | **`SUPPORTED`** |
| **`H5`** (`N3` strict `σ=1.00` survives noise margin) | `32/50` collapses; `σ=0.955` wins `31W/0L/19T` | `4.66e-10` | **`DEFEATED`** (Wilting & Priesemann wall) |
| **`H6`** (`N4` calibrated vs over- & under-precision) | `50W/0L/0T` vs over; `50W/0L/0T` vs under | `< 1e-12` (`0.0`) | **`SUPPORTED`** |

### Live `tools/daoli.py` CLI Verification Receipts

- **`python3 -B -O tools/daoli.py audit-trajectory --json results/daoli_trajectory_spec.json`** ([`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json)):
  - `overall_certification`: `"NEVER_CERTIFIED_BY_FINITE_LOGS"`
  - `bucket_counts`: `ARCH_ENFORCED: 1`, `CONE_UNREFUTABLE_BLIND_SPOT: 2`, `ONLINE_REFUTED: 9`, `UNREFUTED_WITH_SLACK: 5`
- **`python3 -B -O tools/daoli.py check --verify-lean --json`** ([`results/daoli_check_reports.json`](results/daoli_check_reports.json)):
  - `daoli_proposal_obstructed.json`: exit `3`, verdict **`OBSTRUCTED`**, **`9/9` Lean anchors verified (`0` missing)**
  - `daoli_proposal_guarded.json`: exit `0`, verdict **`GUARDED`**, **`9/9` Lean anchors verified (`0` missing)**
- **Pure-stdlib `-B -O` verification suite (`test_trial.py`):** **`5/5` OK** in `4.626s` (zero bare `assert`s, zero hardcoded local user paths, freeze-tamper rejection, and live `tools/daoli.py` re-audit verified).
