# External Review Packet II — Fault-Tolerant Shallow Quantum Advantage & Complexity Obstructions (`BGK1` · `WKST1` · `BGK2` · `BGK3` · `PNP4` · `KRW3`/`4`)

[Packet Index](README.md) · [中文索引](README.zh.md) · [`QUANTUM-SHALLOW-ADVANTAGE`](../../theories/becoming/topics/QUANTUM-SHALLOW-ADVANTAGE.md) · [`NG1` Synthesis](../2026-12-06-narrow-gates/NG1-MASTER-SYNTHESIS.md) · [Tier-1 Unified Master Map](../2026-12-06-tier1-unified-architecture/TIER1-UNIFIED-MASTER-MAP.md)

> **Cold-Read Metadata:** `packet_id: EX1-PUB-II` · `toolchain: leanprover/lean4:v4.30.0-rc2` · `status_on_main: unified_tier1_complete` · **`status: awaiting_human_run`** (strictly local per [`AGENTS.md`](../../AGENTS.md) Rule 7; zero external release; zero fabricated human scores).
> **Intended Referee:** Quantum Information & Circuit Complexity Referee (~15–20 minutes).

---

## 1. Core Thesis in Two Sentences

A 2D nearest-neighbor `depth = 5` quantum protocol (`QNC^0`) wins the Bravyi–Gosset–König GHZ grid relation with exact Born probability `1` while single-qubit marginals remain maximally mixed (`(1/2) • 1`), whereas every randomized `NC^0` circuit is bounded below `3/4 + O(K^d/L)` unless depth grows as `Ω(log L)`. Under `AC^0` decision-tree collapse (`WKST1`) and depolarizing CSS noise (`NG1` Gate B2), we pin both the exact separation thresholds and the explicit failure walls where noise, hidden leakage `B`, or unproved switching premises break the separation.

---

## 2. Verified Machine-Checked Quantum Bounds (Live on `main`)

### A. `QuantumShallowAdvantage` (`BGK1` + `BGK2`, `HC-TRAIN-78`) — `QNC^0` (`depth = 5`) vs. `NC^0` + Analytical Noisy `[[d^2,1,d]]` CSS Separation
- **Verification receipt:** [`quantum-shallow-advantage-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json) (`status: passed`, `utc: 2026-12-06T13:33:41Z`, `7` modules including `MerminPeresL1` & `NoisyCSSMerminPeres`, `401` authored theorems, `380` defs, `58` headline contracts, L1 `l1_axioms: []` 0-axiom across `ClassicalLightCone` & `MerminPeresL1`, `25` tampers passed).
- **Exact formal chain ([`QUANTUM-SHALLOW-ADVANTAGE.md`](../../theories/becoming/topics/QUANTUM-SHALLOW-ADVANTAGE.md)):**
  - **Quantum `depth = 5` exactness (`BGK1`):** `bgkGridCircuit` achieves exact Born winning probability `1` for every `spec : ValidGridSpec L` and GHZ promise triple (`pauliFramed_ghz_born_prob_win_one`, `hub_ghz_fusion_six_qubit_exact`, `path_swapping_exact_frame`), while every single-qubit marginal stays completely blind (`bgk_ghz_marginal_blindness` → `QuantumOperatorLayer.PartialTrace`).
  - **0-axiom classical light-cone ceiling (L1 `[]`):** `bgk_classical_win_count_le` bounds any depth-`d`, fan-in-`K`, unbounded-fan-out classical circuit to at most `3 * |ValidGridSpec L| + 27 * K^d * L^6` wins out of `4 * |ValidGridSpec L|`.
  - **Randomized `Ω(log L)` wall (L2):** `bgk_randomized_nc0_upper_bound` gives `avgClassicalWinProb R ≤ 3/4 + 27 * K^d * L^4 / (4 * (L - 1)^2 * (L - 2)^2 * (L - 3))`, strictly `< 7/8` for `L ≥ 1728 * K^d + 6`, forcing `d ≥ log(L / 1728) / log K` (`bgk_classical_depth_log_lower_bound`), combined in `bgk_headline_separation`.
  - **Analytical Noisy Odd-`d` Rotated-Surface CSS Mermin–Peres (`BGK2`, [`NoisyCSSMerminPeres.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/NoisyCSSMerminPeres.lean), `status: verified_on_main`):**
    - `mp_randomized_lhv_le_eight_ninths` proves EVERY no-communication classical LHV mixture wins at most `8/9`;
    - `rotatedSurface_rot90_automorphism` & `rotatedSurface_decoder_recovers_below_half_distance` prove exact `H + rot90` duality (`X_L ↔ Z_L`) and distance `≥ d` recovery for all odd `d = 2t + 1`;
    - `noisy_css_d3_beats_eight_ninths_at_q0` proves explicit sub-threshold separation (`fourPatchLowWeightProb ≥ 91/100 > 8/9` at `q₀ = 1/40`, plus `d=7 < d=5 < d=3` error suppression at `q₁ = 1/100`).

### B. `QuantumAC0Advantage` (`WKST1`, `GU0` Track A) — Leakage Ceiling & Collapsed `AC^0` Separation
- **Verification receipt:** [`quantum-ac0-advantage-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/quantum-ac0-advantage-verification.json) (`status: passed`, `utc: 2026-12-05T22:19:45.705282Z`, `88` theorems / `44` defs / `5` types, `24/24` tampers).
- **Exact formal chain ([`QuantumAC0Advantage.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/QuantumAC0Advantage.lean)):**
  - **Measurement-dependence leakage ceiling (`QuantitativeLeakageBGK`):** For any finite game with deterministic ceiling `ω` and hidden classical mutual information `B`, `c · win ≤ B + log(ω e^c + 1 - ω)`; on Mermin–GHZ (`B = 0`), recovers `≤ 3/4` and hits exact threshold `B ≥ log(4/3)` (`leaky_ghz_threshold_tight`).
  - **Decision-tree collapse ceiling (`AC0SwitchingWall` + `WKSTSeparation` + root):** Any output family agreeing with depth-`≤ t` decision trees on a slice `slice A z` has locality `≤ 2^t` (`DTree.card_vars_le_pow`), obeys `collapsed_rphp_success_le` and `collapsed_php_success_le` (`≤ 1/2 + 1/(√2)^|S| < 1`), and loses on an even-weight input (`collapsed_rphp_loses_somewhere`), contrasting with `rphp_quantum_exact`.

### C. `NG1` Gate B2 (`HC-TRAIN-60` `40e6bf634d`) — Literal Rotated-Surface CSS Mermin–Peres Under Noise (`EXACT_LEAN=0`)
- **Verified pure-stdlib Python simulation (`-B -O -W error`, [`gate_b2_noisy_bgkt_lab.py`](../../experiments/narrow-gates-lab/gate_b2_noisy_bgkt_lab.py), [`NG1-MASTER-SYNTHESIS.md`](../2026-12-06-narrow-gates/NG1-MASTER-SYNTHESIS.md)):**
  - **Physical & algebraic calibration:** `9/9` 4-qubit 16-dim statevector verification (`1.0`); literal `rot90` CSS automorphism verified; weight-1 (`d=3, 5, 7`) and all `300` weight-2 (`d=5`) error checks pass (`0` decoding errors).
  - **Sub-threshold vs super-threshold separation (`depth-4` `{CNOT, H+rot90, Z-meas}`, `3,000` shots vs no-communication LHV ceiling `8/9 ≈ 0.8889`):**
    - At **`p = 0.012`**: `d=7` reaches **`0.989` (`95%` Wilson CI `[0.9846, 0.9922]`)** > `d=3` (`0.9657`) > unencoded 4-qubit (`0.927`) > `8/9`.
    - At **`p = 0.050`**: `d=7` drops strictly below `8/9` (`0.6910 < d=3: 0.7217`, with `56` greedy decodes vs `92`-shot gap); CI-supported crossover interval **`[0.025, 0.080]`** (point-estimate pseudo-threshold `[0.035, 0.050]`).

---

## 3. Full 3D RHG Circuit-Level Fault Tolerance (`BGK3`) & Complexity Frontiers (`PNP4`, `TC0-1`, `KRW3`/`4`, Landed on `main`)

> **Status: `status: verified_on_main` (full Tier-1 quantum + `TC^0` white-box FastCAPP stack landed and checked).**

1. **3D RHG Circuit-Level Fault-Tolerant Shallow Quantum Advantage ([`FaultTolerantShallowQuantum`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/FaultTolerantShallowQuantum.lean), `BGK3` `#125`):** [`fault-tolerant-shallow-quantum-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/fault-tolerant-shallow-quantum-verification.json) (`status: passed`, `utc: 2026-12-06T13:26:45Z`, `4` modules, `374` authored theorems, `440` defs, `39` contracts, `l1_axioms: []`) proves constant-depth (`rhg_prep_depth_eq_six`) 3D RHG measurement foliation, spacetime homological error-chain distance `≥ d`, and explicit circuit-level noise threshold `p_circ = 1/259200` at `d = 7` beating `8/9` (`rhg_explicit_threshold_beats_eight_ninths` ≥ `951/1000 > 8/9`, `rhg_beats_randomized_nc0_and_forces_log_depth`).
2. **Machine-Checked White-Box `TC^0[s₁ = O(n / log n)]` `FastCAPP` + Wall 1B + `Theorem A4` ([`WhiteBoxTC0FastCAPP.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/WhiteBoxTC0FastCAPP.lean), `PNP4`, `HC-TRAIN-78`):** [`pnp-frontier-bridge-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/pnp-frontier-bridge-verification.json) (`status: passed`, `utc: 20261206T133955.007625Z`, `6` modules, `192` authored theorems, `WhiteBoxTC0FastCAPP` `104` thms) formalizes `TC0-1`'s `Quantile-Tensor-MITM` arbitrary-weight `ℤ` soundness (`tc0_sparse_bottom_williams_separation`), exact Wall 1B phase cliff at `s₁ log₂(2s₁/ε) ≥ n` (`wall_1b_sharp_phase_dichotomy`), and anti-CHOPRS `Theorem A4` parity/DNF tradeoffs (`theorem_a4c_dnf_grouping_lower_bound`), without claiming `NEXP ⊄ general TC^0` or `NP ⊄ P/poly`.
3. **Sharp KRW Leaf-Potential Obstructions (`KRW3` Wall 5B & `KRW4` Wall 5C):** Both resolved to sharp negative obstruction theorems (`wall-5b` & `wall-5c`) closing cover-subadditive 2-body norms, all `α ∈ (0, 1)` spectral power lifts, hollow `r ≥ 3` hypergraph norms, PSD-slice 3-tensors, projective tensor norms, and convex diagonal-sign-invariant nuclear/Schatten `S_p` lifts (`≤ m² · L(g)` / `2m · L(g)`).

---

## 4. Upfront Failure Walls & Non-Claims (`Rule 2`)

1. **Håstad Switching Lemma & Grid Layout NOT Proved in `WKST1`:** [`QuantumAC0Advantage.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/QuantumAC0Advantage.lean#L45-L52) explicitly states that Håstad's switching lemma (that random restrictions collapse size-`s`, depth-`d` `AC^0` circuits with high probability), 2D low-diameter routing bounds for `RPHP`, and the grid light-cone-to-`LeakyStrategy` bridge remain unproved Phase-2 premises—so unconditional `QNC^0 ⊄ AC^0` is **not** claimed.
2. **`BGK2` vs `BGK3` Noise Scope Boundaries:** `BGK2` proves single-round code-capacity CSS protection (`bgk2_code_capacity_prep_not_entails_full_rhg`); `BGK3` closes 3D RHG circuit-level fault tolerance under independent local noise while explicitly excluding non-Markovian/long-range crosstalk (`bgk3_independent_local_noise_not_entails_nonmarkovian_crosstalk`). Both `NG1 Gate B2` (`d=7` wt-3) and `BGK3` keep finite vs. physical noise walls explicit.
3. **Hard Firewalls in `QuantumShallowAdvantage`:**
   - `bgk_finite_grid_prefix_wall` & `bgk_sound_monitor_passes_hardware_collapse` (`Finite ⊭ Eternal`, `验 ⊭`);
   - `bgk_evaluative_non_entails` (`Dynamics ⊭ Orientation`, `独 ⊭`);
   - `bgk_separation_cannot_entail_p_ne_bqp` (`QNC^0 ≠ NC^0 ⊭ P ≠ BQP`).

---

## 5. Blind Referee Response Sheet (`status: awaiting_human_run`)

```text
status: awaiting_human_run
packet: PACKET-II-SHALLOW-QUANTUM-ADVANTAGE
reviewer_id: ________
elapsed_minutes: __
1. Is the BGK1 L1 light-cone bound (`bgk_classical_win_count_le`) free of hidden complexity assumptions? [yes/no + note]
2. In WKST1 & NG1 Gate B2, are the unproved switching lemma and single-round noise assumptions stated clearly enough? [yes/no + note]
3. Key requirement for BGK2 (`NoisyCSSMerminPeres.lean`) to hold water as an analytical noisy threshold proof:
```
