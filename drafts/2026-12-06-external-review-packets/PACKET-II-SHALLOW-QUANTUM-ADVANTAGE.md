# External Review Packet II — Unconditional & Noisy Shallow Quantum Advantage (`BGK1` · `WKST1` · `NG1` B2 · `BGK2` Hook)

[Packet Index](README.md) · [中文索引](README.zh.md) · [`QUANTUM-SHALLOW-ADVANTAGE`](../../theories/becoming/topics/QUANTUM-SHALLOW-ADVANTAGE.md) · [`NG1` Synthesis](../2026-12-06-narrow-gates/NG1-MASTER-SYNTHESIS.md)

> **Cold-Read Metadata:** `packet_id: EX1-PUB-II` · `toolchain: leanprover/lean4:v4.30.0-rc2` · `main_anchor: 436b288ad2` · **`status: awaiting_human_run`** (strictly local per [`AGENTS.md`](../../AGENTS.md) Rule 7; zero fabricated human scores).
> **Intended Referee:** Quantum Information & Circuit Complexity Referee (~15–20 minutes).

---

## 1. Core Thesis in Two Sentences

A 2D nearest-neighbor `depth = 5` quantum protocol (`QNC^0`) wins the Bravyi–Gosset–König GHZ grid relation with exact Born probability `1` while single-qubit marginals remain maximally mixed (`(1/2) • 1`), whereas every randomized `NC^0` circuit is bounded below `3/4 + O(K^d/L)` unless depth grows as `Ω(log L)`. Under `AC^0` decision-tree collapse (`WKST1`) and depolarizing CSS noise (`NG1` Gate B2), we pin both the exact separation thresholds and the explicit failure walls where noise, hidden leakage `B`, or unproved switching premises break the separation.

---

## 2. Verified Machine-Checked Quantum Bounds (Live on `main`)

### A. `QuantumShallowAdvantage` (`BGK1`) — Unconditional `QNC^0` (`depth = 5`) vs. Randomized `NC^0` (`Ω(log L)`)
- **Verification receipt:** [`quantum-shallow-advantage-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json) (`status: passed`, `utc: 2026-12-05T17:16:06Z`, `5` modules, `253` authored theorems, `240` defs, `32` headline contracts, L1 `l1_axioms: []` 0-axiom).
- **Exact formal chain ([`QUANTUM-SHALLOW-ADVANTAGE.md`](../../theories/becoming/topics/QUANTUM-SHALLOW-ADVANTAGE.md)):**
  - **Quantum `depth = 5` exactness:** `bgkGridCircuit` achieves exact Born winning probability `1` for every `spec : ValidGridSpec L` and GHZ promise triple (`pauliFramed_ghz_born_prob_win_one`, `hub_ghz_fusion_six_qubit_exact`, `path_swapping_exact_frame`), while every single-qubit marginal stays completely blind (`bgk_ghz_marginal_blindness` → `QuantumOperatorLayer.PartialTrace`).
  - **0-axiom classical light-cone ceiling (L1 `[]`):** `bgk_classical_win_count_le` bounds any depth-`d`, fan-in-`K`, unbounded-fan-out classical circuit to at most `3 * |ValidGridSpec L| + 27 * K^d * L^6` wins out of `4 * |ValidGridSpec L|`.
  - **Randomized `Ω(log L)` wall (L2):** `bgk_randomized_nc0_upper_bound` gives `avgClassicalWinProb R ≤ 3/4 + 27 * K^d * L^4 / (4 * (L - 1)^2 * (L - 2)^2 * (L - 3))`, strictly `< 7/8` for `L ≥ 1728 * K^d + 6`, forcing `d ≥ log(L / 1728) / log K` (`bgk_classical_depth_log_lower_bound`), combined in `bgk_headline_separation`.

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

## 3. Explicit Hook for `BGK2` (`NoisyCSSMerminPeres.lean`, Planned Slot 4)

> **Status: `status: planned_slot4_not_yet_compiled` (zero Lean claims made here for `BGK2`).**

As scheduled in [the 6 December frontier directive](../../sources/15-codex-theory-conversations/2026-12-06-push-all-four-frontiers-to-the-limit.md), Slot 4 (`BGK2`, `4dc0077c`) will formalize the analytical noisy CSS core in Lean 4 (`QuantumShallowAdvantage/NoisyCSSMerminPeres.lean`):
- Exact `8/9` no-communication local hidden-variable ceiling (`NoCommLHV ≤ 8/9`);
- `H + rot90` rotated-surface CSS automorphism and distance-`t` error-correction algebra;
- Explicit analytical sub-threshold `p₀ > 0` witness beating `8/9`, paired with Firewall 1 (`Finite ⊭ Eternal`) and Firewall 2 (`Dynamics ⊭ Orientation`).

---

## 4. Upfront Failure Walls & Non-Claims (`Rule 2`)

1. **Håstad Switching Lemma & Grid Layout NOT Proved in `WKST1`:** [`QuantumAC0Advantage.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/QuantumAC0Advantage.lean#L45-L52) explicitly states that Håstad's switching lemma (that random restrictions collapse size-`s`, depth-`d` `AC^0` circuits with high probability), 2D low-diameter routing bounds for `RPHP`, and the grid light-cone-to-`LeakyStrategy` bridge remain unproved Phase-2 premises—so unconditional `QNC^0 ⊄ AC^0` is **not** claimed.
2. **`NG1` Gate B2 Model Scope:** Uses idealized code-capacity state prep + depolarizing gate noise + readout bit-flip (no multi-round phenomenological syndrome extraction); `d=7` weight-3 was not brute-checked.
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
