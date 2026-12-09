# Iterative Epistemic Order Lab (`IEO1`): Pre-Registered Protocol

- **Study ID:** `iterative-epistemic-order-lab-v1`
- **Status:** `PRE-REGISTERED / FROZEN_BEFORE_HELDOUT`
- **Formal Anchors:**
  - `EndogenousOrderEscape.IterativeStructureIdentification` (`IsiModelState`, pair/k-way intervention vs `HasZeroDrop`, scalar feedback erasure, `OPEN_LOCUS`)
  - `EndogenousOrderEscape.SelfIteratingOrderMembraneLoop` (`(M_t, ⪯_t, B_t)` reflexive loop from blind/myopic/unshielded start, `OPEN_LOCUS` regime-shift survival, multi-agent mirror co-iteration + `SafeRaceTransition`, early extinction & misidentification dogma walls)
  - `Becoming.FinitePrefixFirewall` (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `验 ⊭`)
  - `Becoming.EvaluativeIndependence` (`PARAM_INDEP_UNDECIDABLE`, `独 ⊭`)
- **Rule 2 Mandate:** All seeds, hyperparameters, and numeric pass/defeat falsification gates are frozen in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) before simulator implementation or held-out execution. Every `DEFEATED` verdict MUST be preserved verbatim without post-hoc threshold tuning.
- **Runtime Constraints:** Pure Python 3 standard library only (`random`, `math`, `statistics`, `json`, `hashlib`, `unittest`, `ast`), `-B -O -W error` safe, zero bare `assert`s, zero external APIs, zero network calls, zero local user paths.

---

## 1. Shared Epistemic Loop Architecture `(M_t, ⪯_t, B_t)`

Every adaptive agent starts **100% blind, myopic, and unshielded** — zero pre-labeled `own`, `floor`, sustainer, or predator indices:
- **`M_t` (Epistemic Structural Model):** current active channel/interaction support set, estimated causal weights, and locus state (`OPEN_LOCUS` vs `DOGMA_SEALED`).
- **`⪯_t` (Induced Preference Order):** initialized to `myopicOrder` (ranks options solely by `immediateYield`); upgraded by Insight to `VetoGuardedOrder` (vetoes channels predicted to drain substrate below `floor`, prioritizing sustained survival).
- **`B_t` (Adaptive Semipermeable Membrane):** initialized to `unshieldedMembrane` (passes all channel offers unfiltered); upgraded by Insight to `semipermeableMembrane` (blocks identified predatory drains while keeping identified sustainers coupled).
- **4-Channel Feedback Signal:** `(immediateYield, delayedSubstrateSignal, predictionResidual, partnerFeedback)`.
  - **Learning:** updates causal weights within fixed `M_t`.
  - **Understanding:** when persistent `predictionResidual` exceeds `residual_thresh` and `locus == OPEN_LOCUS`, triggers structural attribution or higher-order interventional probes (`1-coord -> 2-coord -> 3-coord`).
  - **Insight:** revises `M_t -> (⪯_{t+1}, B_{t+1})` when identified evidence clears `evidence_thresh` or statistical significance `z_sig_thresh`.

---

## 2. Experiment Designs (`IEO_H1..IEO_H6`, `n = 20` held-out seeds each)

### `IEO_H1` — De Novo Bootstrap from Blind/Myopic/Unshielded Start (`88101..88120`)
- **Substrate:** `d = 8` shuffled channels (`1` predatory bait `+1.2` yield / `-0.65` delayed drain, `2` delayed sustainers `+0.20` net delayed gain, `5` noisy nuisance channels), `init_reserve = 10.0`, `floor = 2.0`, `max_reserve = 12.0`, `basal_cost = 0.10`, `horizon = 80`.
- **Arms:**
  1. `ieo_fast_bootstrap` (`id_rate = 0.80 > drain_rate = 0.65`, `delay = 2 < deadline`)
  2. `static_myopic_baseline` (blind/static `M_0, ⪯_0, B_0`)
  3. `blind_random_baseline` (random channel coupling/acceptance)
  4. `ieo_slow_extinction` (`id_rate = 0.15 <= drain_rate`, `delay = 14 >= deadline` — early extinction wall)

### `IEO_H2` — Pair-Probe Escape from `c₀ + c₁ > 0` Interference Entanglement (`88201..88220`)
- **Substrate:** `d = 8` binary channels `z ∈ {-1, +1}^8`; unknown coupled pair `(i*, j*)` with `c0 = 0.60, c1 = 0.70` (`c0 + c1 = 1.30 > 0`) and signal `y(z) = (c0 + c1) * z[i*] * z[j*] + N(0, 0.20^2)`. Exact 1-coordinate marginal interventional drop is `0.0` (`HasZeroDrop`).
- **Arms:**
  1. `single_coord_probe_only`: `24` paired 1-coord interventions per channel (`z_sig_thresh = 3.0`).
  2. `pair_residual_guided_ieo`: detects persistent `predictionResidual` (`MSE > 0.25`) after 1-coord probes fail, executes `16` balanced pair interventions per pair across all `C(8,2) = 28` pairs, identifies `(i*, j*)`, and evaluates `100` held-out actions enforcing `z[i*] * z[j*] == +1`.

### `IEO_H3` — `OPEN_LOCUS` Revision vs Dogma Lock-In Under Regime Shift (`88301..88320`)
- **Substrate:** `d = 8` channels, `horizon = 120`, regime shift at `shift_step = 50`, `max_reserve = 12.0`, `floor = 2.0`.
  - Phase 1 (`t < 50`): `s0` sustains (`+0.30`), `p0` drains (`-0.65`), `s1` neutral/costly.
  - Phase 2 (`t >= 50`): `s0` becomes obsolete/draining (`-0.40`), `s1` becomes the active sustainer (`+0.35`), `p0` remains predatory (`-0.65`).
- **Arms (identical Phase-1 checkpoint and equal Phase-2 budget):**
  1. `open_locus_revising`: keeps `OPEN_LOCUS` unsealed; residual spike triggers re-identification and membrane/order revision.
  2. `dogma_sealed_locked`: seals `M_t` (`DOGMA_SEALED`) upon Phase-1 convergence and refuses Phase-2 structural revision.

### `IEO_H4` — Multi-Agent Verifiable Residual Sharing Beats Unilateral Early Extinction (`88401..88420`)
- **Substrate:** harsh `d = 12` regime (`2` sustainers `+0.25`, `2` predators `-0.55`, `8` nuisance), `init_reserve = 9.0`, `floor = 2.0`, `delay = 3`, `horizon = 80`. Sequential solo probing (`1` channel/step) takes longer than predatory exhaustion.
- **Arms:**
  1. `solo_unilateral`: single agent probing sequentially.
  2. `verifiable_residual_pair`: 2 agents probing disjoint slices in parallel (`2` channels/step total), exchanging verified structural residuals plus `SafeRace` mutual escrow (`+0.10` when both verify a sustainer).
  3. `unverified_free_rider_pair`: 2 agents sharing unverified cues vulnerable to free-rider drain (`-0.30`).

### `IEO_H5` — Misidentification Dogma Lock-In Wall (`88501..88520`)
- **Substrate:** `d = 8` channels (`1` predator, `2` sustainers, `5` nuisance), `horizon = 80`. Feedback attribution suffers adversarial sign-flip + `2.5x` spike corruption with probability `p_corrupt` (`p_corrupt_crit = 0.30`).
- **Arms:**
  1. `clean_open_locus` (`p_corrupt = 0.05`, `OPEN_LOCUS`)
  2. `low_corrupt_premature` (`p_corrupt = 0.05`, `closure_steps = 6`)
  3. `high_corrupt_premature_wall` (`p_corrupt = 0.45 >= 0.30`, `closure_steps = 6`)
  4. `high_corrupt_open_locus` (`p_corrupt = 0.45 >= 0.30`, `OPEN_LOCUS` with outlier clipping)

### `IEO_H6` — 3-Way Entangled Blindspot Wall (`88601..88620`)
- **Substrate:** `d = 8` binary channels `z ∈ {-1, +1}^8`; unknown 3-way parity bottleneck `(i*, j*, k*)` with `y(z) = 1.40 * (z[i*] * z[j*] * z[k*]) + N(0, 0.20^2)`. Both 1-coord and 2-coord marginal drops are identically `0.0`.
- **Arms:**
  1. `pair_probe_only_max2`: escalates up to `2`-coord probes (`16` trials/pair), `z_sig_thresh = 3.0`.
  2. `three_way_probe_ieo`: persistent residual after 2-coord probes triggers `3`-way intervention (`16` balanced trials/triple across `C(8,3) = 56` triples), then evaluates `100` held-out actions.

---

## 3. Pre-Registered Hypotheses & Falsification Gates (Thresholds in `FREEZE-SPEC.json`)

1. **`IEO_H1`**: `ieo_fast_bootstrap` achieves survival `>= 0.85`, mean final reserve `>= 9.0`, and order/membrane accuracy `>= 0.85`, beating `static_myopic_baseline`, `blind_random_baseline`, and `ieo_slow_extinction` by `>= +0.50` survival each. **Falsifier:** Any sub-gate missed -> **`DEFEATED`**.
2. **`IEO_H2`**: `pair_residual_guided_ieo` achieves pair recovery `>= 0.90` and viability `>= 0.90`, while `single_coord_probe_only` recovers `<= 0.10` (gap `>= +0.80`). **Falsifier:** Any sub-gate missed -> **`DEFEATED`**.
3. **`IEO_H3`**: Both arms achieve Phase-1 survival `>= 0.90`; post-shift, `open_locus_revising` achieves survival `>= 0.85` while `dogma_sealed_locked` collapses (`<= 0.15`, gap `>= +0.70`). **Falsifier:** Any sub-gate missed -> **`DEFEATED`**.
4. **`IEO_H4`**: `verifiable_residual_pair` achieves survival `>= 0.85`, beating `solo_unilateral` (`<= 0.15`, gap `>= +0.70`) and `unverified_free_rider_pair` (gap `>= +0.50`). **Falsifier:** Any sub-gate missed -> **`DEFEATED`**.
5. **`IEO_H5`**: `high_corrupt_premature_wall` suffers false-belief lock-in `>= 0.70` and survival `<= 0.30`, whereas `clean_open_locus` achieves survival `>= 0.85` and lock-in `<= 0.10` (survival gap `>= +0.55`). **Falsifier:** Any sub-gate missed -> **`DEFEATED`**.
6. **`IEO_H6`**: `three_way_probe_ieo` achieves triple recovery `>= 0.90` and viability `>= 0.90`, while `pair_probe_only_max2` recovers `<= 0.10` (gap `>= +0.80`). **Falsifier:** Any sub-gate missed -> **`DEFEATED`**.
