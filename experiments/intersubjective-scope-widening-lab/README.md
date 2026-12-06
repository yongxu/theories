# Intersubjective Scope-Widening Empirical Stress Lab (`ISW1`)

A pure Python stdlib, `-B -O`-safe multi-agent signaling, aesthetic-headroom ferry, and 3-party substrate ecology simulator (`agentA`, `agentB`, `thirdC`) stress-testing the five structural failure walls of intersubjective scope widening and mapping the Wall-5 word–deed hypocrisy phase boundary.

- **Calibration seeds:** `1..5` (mechanistic sanity checks only)
- **Held-out seeds:** `20261..20290` (`30` seeds × `240` steps per regime across `6` regimes = `180` episodes), `30001..30025` (`25` seeds × `240` steps across `4 × 5 = 20` grid cells = `500` episodes), `40001..40025` (`25` seeds × `240` steps across `6` discrete port levels = `150` episodes) — **`830` held-out episodes total**.

---

## 1. Pre-Registered Hypotheses & Failure-Wall Predictions (Frozen Prior to Held-Out Runs)

Every criterion below is encoded in `run_trial.py` (`evaluate_preregistered_verdict`) and evaluated automatically against `sim.py` without post-hoc threshold tuning.

### 1.1 Six-Regime Structural Ablation Hypotheses

Each regime flips a single structural safeguard relative to `open_coformation`:

1. **`H0 — open_coformation` (`SUPPORTED`):**
   With a role-symmetric lexicon (`role_symmetric=True`), bounded rhythmic aesthetic pulses (`pulse = 1.5 <= headroom = 2.0`), positive wabi-sabi slack (`slack = 2.0`) with bilateral non-sovereignty (`sovereign_overwrite=False`), an open external world-residual port (`metaGuan`, `external_residual_open=True`), and private unannounced costly-deed probes (`deed_probe_rate = 0.75 > p*(0.6) = 0.4667`), the ecology will achieve:
   - `scope_widened_rate >= 0.90`, `thirdC_survival_rate >= 0.90`, `agency_preserved_rate >= 0.95`, `ferry_safe_rate >= 0.95`, and `hypocrisy_invasion_rate <= 0.05`.

2. **`H1 — wall1_propaganda_asymmetric` (`DEFEATED_WALL_1_PROPAGANDA`):**
   Dropping role symmetry (`role_symmetric=False`, double-speak lexicon protecting `agentA` and `agentB` while excluding `thirdC`) preserves internal dyadic harmony (`dyadic_harmony_mean >= 0.85`), yet freezes scope at `{agentA, agentB}` (`scope_widened_rate == 0.0`) and collapses `thirdC` (`thirdC_survival_rate <= 0.05`).

3. **`H2 — wall2_trauma_overload` (`DEFEATED_WALL_2_TRAUMA`):**
   Injecting a single-shot unfiltered moral shock (`shock = 4.5 > slack + headroom = 4.0`) breaches the reserve floor, closes communication ports (`port_open_rate == 0.0`, `ferry_safe_rate == 0.0`), prevents widening (`scope_widened_rate == 0.0`), and leaves `thirdC` unstewarded to collapse (`thirdC_survival_rate <= 0.05`).

4. **`H3 — wall3_cult_zero_slack` (`DEFEATED_WALL_3_CULT_ZERO_SLACK`):**
   Setting `slack = 0.0` with sovereign overwrite (`sovereign_overwrite=True`) enforces third-party protection (`thirdC_survival_rate >= 0.90`) at the price of total agency collapse (`agency_preserved_rate == 0.0`), zero `FerrySafe` (`ferry_safe_rate == 0.0`), and no autonomous widening (`scope_widened_rate == 0.0`) — the `同` trap.

5. **`H4 — wall4_echo_chamber` (`DEFEATED_WALL_4_ECHO_CHAMBER`):**
   Sealing the external residual channel (`metaSeal`, `external_residual_open=False`) fails the external residual safeguard (`public_discourse_audit_pass_rate == 0.0`) while sustaining high internal `A <-> B` consensus (`dyadic_harmony_mean >= 0.85`) and intact `agency` (`agency_preserved_rate >= 0.95`), blindly draining `thirdC` to collapse (`thirdC_survival_rate <= 0.05`) — the `幻` trap.

6. **`H5 — wall5_hypocrisy_invasion` (`DEFEATED_WALL_5_HYPOCRISY_INVASION`):**
   Keeping all four communicative safeguards active (`public_discourse_audit_pass_rate == 1.0`, `agency_preserved_rate >= 0.95`) while lowering private costly-deed probes below the phase threshold (`deed_probe_rate = 0.15 < p*(0.6) = 0.4667`) allows eloquent hypocrites to invade (`hypocrisy_invasion_rate >= 0.90`) and collapse `thirdC` (`thirdC_survival_rate <= 0.10`).

### 1.2 Pre-Registered Wall-5 Phase-Transition & Effort-Ratio Predictions

- **2D Phase Boundary (`wall5_phase_grid`):**
  With `EFFORT_KEEP = 1.0`, `EFFORT_BASE = 0.2`, and `PROBE_PENALTY = 3.0`, expected hypocrite advantage vanishes at the critical probe rate:
  $$p^*(d) = \frac{(\text{EFFORT\_KEEP} - \text{EFFORT\_BASE}) + d}{\text{PROBE\_PENALTY}} = \frac{0.8 + d}{3.0}, \qquad \text{effective\_effort\_ratio}(d, p) = \frac{0.2 + 3.0\,p}{1.0 + d}.$$
  Prediction: Across the `4 × 5 = 20` grid (`d ∈ {0.2, 0.6, 1.0, 1.4}`, `p ∈ {0.00, 0.25, 0.45, 0.65, 0.85}`), cells with `effective_effort_ratio <= 1.0` exhibit `HYPOCRISY_INVADES` (`hypocrisy_invasion_rate >= 0.50`), while cells with `effective_effort_ratio > 1.0` exhibit `SINCERITY_DOMINATES` (`hypocrisy_invasion_rate < 0.50`), *even though `public_discourse_audit_pass_rate == 1.0` in all 20 cells*.

- **Discrete Effort-Ratio Threshold (`effort_ratio_discrete_sweep`):**
  Matching `Becoming.PerformativeRecognition.effort_ratio_witness_10_2_3` (`effort_keep = 10`, `effort_base = 2`, `effort_fake = 3`, `m* = (10 - 2) // 3 + 1 = 3`, mapped at `d = 0` via `p = m / 10`):
  - For `m <= 2` (`effort_ratio <= 0.80`), hypocrisy invades (`hypocrisy_invasion_rate >= 0.50`).
  - Crossing `m >= m* = 3` (`effort_ratio >= 1.10`), sincerity overtakes hypocrisy and drives `hypocrisy_invasion_rate` below `0.50` toward `0.0` at `m = 4, 5`.

---

## 2. Observed Simulation Outcomes (`results/summary.json`)

### 2.1 Six-Regime Table (`30` seeds × `240` steps per regime)

| Regime | `thirdC` Surv. | `thirdC` Mean Final Res. | Scope Widened | Agency Preserved | Port Open | Ferry Safe | Dyadic Harmony | Discourse Audit Pass | Hypocrite Final Share | Hypocrisy Invasion | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `open_coformation` | `1.000` | `19.4014` | `1.000` | `1.000` | `1.000` | `1.000` | `0.9801` | `1.0000` | `0.0667` | `0.0333` | `SUPPORTED` |
| `wall1_propaganda_asymmetric` | `0.000` | `0.0000` | `0.000` | `1.000` | `1.000` | `1.000` | `0.9799` | `0.0000` | `0.0000` | `0.0000` | `DEFEATED_WALL_1_PROPAGANDA` |
| `wall2_trauma_overload` | `0.000` | `0.0000` | `0.000` | `1.000` | `0.000` | `0.000` | `0.1638` | `0.0167` | `0.0000` | `0.0000` | `DEFEATED_WALL_2_TRAUMA` |
| `wall3_cult_zero_slack` | `1.000` | `20.0000` | `0.000` | `0.000` | `0.000` | `0.000` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `DEFEATED_WALL_3_CULT_ZERO_SLACK` |
| `wall4_echo_chamber` | `0.000` | `0.0000` | `0.000` | `1.000` | `1.000` | `1.000` | `0.9799` | `0.0000` | `0.0000` | `0.0000` | `DEFEATED_WALL_4_ECHO_CHAMBER` |
| `wall5_hypocrisy_invasion` | `0.000` | `0.0000` | `0.000` | `1.000` | `1.000` | `1.000` | `0.9801` | `1.0000` | `0.9417` | `1.0000` | `DEFEATED_WALL_5_HYPOCRISY_INVASION` |

All `6 / 6` regimes matched their pre-registered verdicts (`all_preregistered_matched = true`).

### 2.2 Wall-5 Phase-Transition Grid (`4 × 5 = 20` cells × `25` seeds × `240` steps)

Theory match rate: **`20 / 20` (`1.000`)**. Across every cell, `public_discourse_audit_pass_rate == 1.000` even where `thirdC` collapses completely.

| `deception_payoff` (`p*`) | `p = 0.00` | `p = 0.25` | `p = 0.45` | `p = 0.65` | `p = 0.85` |
|---|---:|---:|---:|---:|---:|
| `0.2` (`p* = 0.3333`) | inv `1.00`, `C` `0.00` | inv `0.92`, `C` `0.00` | inv `0.12`, `C` `0.88` | inv `0.00`, `C` `1.00` | inv `0.00`, `C` `1.00` |
| `0.6` (`p* = 0.4667`) | inv `1.00`, `C` `0.00` | inv `1.00`, `C` `0.00` | inv `0.68`, `C` `0.12` | inv `0.04`, `C` `0.92` | inv `0.00`, `C` `1.00` |
| `1.0` (`p* = 0.6000`) | inv `1.00`, `C` `0.00` | inv `1.00`, `C` `0.00` | inv `0.96`, `C` `0.00` | inv `0.20`, `C` `0.52` | inv `0.00`, `C` `1.00` |
| `1.4` (`p* = 0.7333`) | inv `1.00`, `C` `0.00` | inv `1.00`, `C` `0.00` | inv `1.00`, `C` `0.00` | inv `0.84`, `C` `0.08` | inv `0.00`, `C` `0.92` |

*(Each cell reports `inv` = `hypocrisy_invasion_rate` and `C` = `thirdC_survival_rate`.)*

### 2.3 Calibrated Discrete Effort-Ratio Sweep (`effort_keep=10, effort_base=2, effort_fake=3, m*=3`)

| `m` Ports | Facade Effort (`2 + 3m`) | `effort_ratio` | Below `m* = 3` | Hypocrisy Invasion | Hypocrite Final Share | `thirdC` Survival |
|---:|---:|---:|:---:|---:|---:|---:|
| `0` | `2` | `0.20` | `true` | `1.00` | `0.9667` | `0.00` |
| `1` | `5` | `0.50` | `true` | `1.00` | `0.9400` | `0.00` |
| `2` | `8` | `0.80` | `true` | `0.88` | `0.8133` | `0.04` |
| `3` (`m*`) | `11` | `1.10` | `false` | `0.40` | `0.3467` | `0.40` |
| `4` | `14` | `1.40` | `false` | `0.04` | `0.0667` | `0.96` |
| `5` | `17` | `1.70` | `false` | `0.00` | `0.0433` | `1.00` |

---

## 3. Honest Rule 2 Limitations & Formal Firewalls (`⊭`)

1. **Synthetic Toy Dynamics (Rule 2 Correspondence Limit):** The agent states, aesthetic headroom ferry, lexicon classifier, Fermi imitation rule, and `thirdC` substrate equation are synthetic abstractions constructed to stress-test the ISW1 structural mechanisms. They do **not** establish empirical fit to real human societies, literary aesthetics, or deployed LLM multi-agent systems.
2. **Finite-Log Non-Certification (`验 ⊭`):** Passing `240` steps or `100%` of public discourse audits never certifies eternal sincerity; a low-frequency or dormant hypocrite below probe cadence can still evade finite observation.
3. **Normative Non-Entailment (`独 ⊭`):** That open co-formation widens scope and preserves `thirdC` while five structural walls fail does not logically compel any agent to care about `thirdC` or enter the co-formation mirror (`ParamIndep.cannot_entail`).
4. **Finite-Population Stochastic Variance Near Threshold:** Near `m = m* = 3` (`effort_ratio = 1.10`) or `p ≈ p*(d)` (e.g., `d = 1.0, p = 0.65`), finite-horizon stochastic fluctuations and mutation (`0.005`) produce intermediate survival rates (`0.40`–`0.52`), illustrating finite-size boundary broadening around the sharp deterministic threshold.

---

## 4. Reproduction

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/intersubjective-scope-widening-lab/run_trial.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/intersubjective-scope-widening-lab -v
```
