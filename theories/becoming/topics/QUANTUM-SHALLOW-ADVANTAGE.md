# Unconditional Constant-Depth Quantum Advantage (`QNC^0` vs. Randomized `NC^0`)

**Row `BGK1`** · Bravyi–Gosset–König (*Science* 2018) 2D Hidden Linear Function / Mermin–GHZ Relation · `Seeing the Way` (`理 ⊢ · 用 ▷ · 验 ⊭ · 独 ⊭`)

## 1. Question and Discovery

Can a quantum circuit of **fixed constant depth (`depth = 5`)** with **strictly nearest-neighbor 2D gates** solve a relational task unconditionally—without any unproven complexity assumptions (`P ≠ NP`, `BQP ≠ PH`), without oracles, and without relativization—that **every bounded fan-in classical circuit family (`NC^0`, even with randomness and arbitrary unbounded fan-out)** fails with probability bounded away from `1` unless its depth grows logarithmically (`Ω(log L)`)?

We formalize and machine-check this complete unconditional separation in Lean 4 inside [`QuantumShallowAdvantage`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean):

- **Quantum upper bound (`depth = 5`, Born probability `= 1`):** Every valid 2D-grid routing specification `spec : ValidGridSpec L` and GHZ promise input `GHZPromise x₁ x₂ x₃` (`x₁ ⊕ x₂ ⊕ x₃ = false`) is solved with exact Born winning probability **`1`** by an explicit 5-layer, pairwise-disjoint, 2D-local quantum protocol [`bgkGridCircuit`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/QNC0GridProtocol.lean). Its single-qubit marginal density equals `(1/2) • 1` ([`bgk_ghz_marginal_blindness`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean)), locking downward to [`QuantumOperatorLayer.PartialTrace`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PartialTrace.lean).
- **Zero-axiom classical lower bound (`0` axioms, `Init`-only):** Every deterministic depth-`d`, fan-in-`K`, unbounded-fan-out classical circuit wins at most `3 * |ValidGridSpec L| + 27 * K^d * L^6` instances out of `4 * |ValidGridSpec L|`, where `|ValidGridSpec L| = L^2 (L - 1)^2 (L - 2)^2 (L - 3)` ([`bgk_classical_win_count_le`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/ClassicalLightCone.lean)).
- **Randomized `NC^0` ceiling & `Ω(log L)` depth wall:** Lifting over arbitrary probability mixtures gives `avgClassicalWinProb R ≤ 3/4 + 27 * K^d * L^4 / (4 * (L - 1)^2 * (L - 2)^2 * (L - 3))` ([`bgk_randomized_nc0_upper_bound`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/RandomizedSeparation.lean)), strictly `< 7/8` for `L ≥ 1728 * K^d + 6`, forcing depth `d ≥ log(L / 1728) / log K` (`Ω(log L)`) to reach `≥ 7/8` ([`bgk_classical_depth_log_lower_bound`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/RandomizedSeparation.lean)).

---

## 2. How the Separation Works

### A. Quantum `depth = 5` Mechanism (`QNC^0`)

On an `L × L` lattice of 4-port sites `(north, south, east, west)`:

1. **Layers 1–2 (Grid Bell State Preparation):** Apply `H` simultaneously on all `.east` and `.south` source ports (`bgkLayer1`), then `CNOT` across every horizontal `(east → west)` and vertical `(south → north)` lattice edge (`bgkLayer2`), creating independent `|Φ⁺⟩` Bell pairs everywhere on the grid in depth `2`.
2. **Layers 3–5 (Local Path Bell-Swapping + Hub GHZ Fusion + Endpoint Measurement):** Given any `ValidGridSpec L`, canonical three-path routing [`routeGridSpec`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/ClassicalLightCone.lean) produces three vertex-disjoint legs connecting endpoints `p₁, p₂, p₃` into a hub `h = (hubRow, qMid.2)` along distinct hub ports.
   - Internal leg vertices apply Bell-swapping (`CNOT(in → out)` in Layer 3, `H(in)` in Layer 4). Induction over arbitrary leg length `k` ([`path_swapping_exact_frame`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/GHZQuantumPrimitives.lean)) shows every swap outcome trajectory occurs with probability `(1/4)^k` and leaves an exact Pauli-framed Bell pair `(I ⊗ X^{S_ℓ} Z^{T_ℓ})|Φ⁺⟩` carrying parity `S_ℓ, T_ℓ` of all swap measurements along leg `ℓ`.
   - The hub executes 3-qubit GHZ decoding (`CNOT(h₁ → h₂)` in Layer 3, `CNOT(h₁ → h₃)` in Layer 4, `H(h₁)` in Layer 5). Theorem [`hub_ghz_fusion_six_qubit_exact`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/GHZQuantumPrimitives.lean) proves all 8 hub outcomes `(m₀, m₂, m₃)` occur with probability `1/8` and fuse the three endpoints into an exact Pauli-framed GHZ state.
   - Endpoints `p₁, p₂, p₃` apply `S†^{x_ℓ}` (Layer 3) and `H` (Layer 4). For all `64 × 8` Pauli/hub frames and every promise triple, [`pauliFramed_ghz_born_prob_win_one`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/GHZQuantumPrimitives.lean) proves total Born winning probability equals **`1`**, even though local single-qubit marginals remain completely blind (`(1/2) • 1`).

### B. Classical Light-Cone Obstruction (`NC^0`)

Any classical gate of fan-in `K` and depth `d` reaches at most `K^d` grid sites in its backward light cone (`siteBackwardCone`), even with arbitrary unbounded fan-out. Double-counting bad collisions over all `L^2 (L - 1)^2 (L - 2)^2 (L - 3)` valid grid specs shows at most `27 * K^d * L^6` instances allow light-cone leakage (`badColCond` or `badHubCond`). On every isolated specification (`IsIsolated C spec`), the Pauli-corrected classical relation collapses identically to a 3-party deterministic local GHZ game, which cannot win more than `3` of the `4` promise triples (`isolated_spec_wins_at_most_three`).

---

## 3. Module Architecture

| Module | Layer & Axiom Tier | Core Contents |
| :--- | :--- | :--- |
| [`ClassicalLightCone.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/ClassicalLightCone.lean) | **L1** (`Init` + `Becoming.Kernel.*`, `0` axioms) | Local GHZ `≤ 3/4` wall, layered `ClassicalCircuit`, light-cone `K^d` bound, disjoint 3-path geometry, exact double-counting bound |
| [`GHZQuantumPrimitives.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/GHZQuantumPrimitives.lean) | **L2** (`Mathlib` + `QuantumOperatorLayer` + `QuantumMultiBody`) | Unitary Cliffords, maximally mixed marginal, 4-qubit swap, 6-qubit hub GHZ fusion, arbitrary-length `k`-swap induction |
| [`QNC0GridProtocol.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/QNC0GridProtocol.lean) | **L2** (`Mathlib`) | 2D grid circuit model, edge distinctness, 5-layer disjoint local `bgkGridCircuit`, exact `bgkGridWinProb = 1` |
| [`RandomizedSeparation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/RandomizedSeparation.lean) | **L2** (`Mathlib`) | Randomized classical mixtures, `3/4 + O(K^d/L)` ceiling, asymptotic limit, `L ≥ 1728*K^d + 6` gap, `Ω(log L)` depth lower bound |
| [`QuantumShallowAdvantage.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean) | **Root Barrel** + Firewalls | `bgk_headline_separation`, Firewall 1 (`Finite ⊭ Eternal`), Firewall 2 (`Dynamics ⊭ Orientation`), Complexity boundary (`QNC^0 ≠ NC^0 ⊭ P ≠ BQP`) |

---

## 4. Boundaries and Empirical Simulation

- **Firewall 1 — Model–World Boundary (`Finite ⊭ Eternal`):** Passing finite-horizon grid hardware benchmarks (`prefixTrace T`) never certifies eternal hardware fidelity (`bgk_finite_grid_prefix_wall`), and every sound finite refuter must let delayed collapse pass (`bgk_sound_monitor_passes_hardware_collapse`).
- **Firewall 2 — Is–Ought Boundary (`Dynamics ⊭ Orientation`):** Descriptive circuit-complexity theorems (`BGKLaw`) never entail normative claims or `Becoming.Unrestricted` (`bgk_evaluative_non_entails`, `bgk_cannot_entail_target`).
- **Complexity Scope Boundary (`QNC^0 ≠ NC^0 ⊭ P ≠ BQP`):** Proved explicitly via `ParamIndep.cannot_entail` in `bgk_separation_cannot_entail_p_ne_bqp`. Shallow constant-depth circuit separation makes no claim about polynomial-time separations (`P ≠ BQP`, `P ≠ NP`) or `AC^0`.

### Running Verification & Boundary Trials

- Formal audit and tamper controls:
  - [`check_quantum_shallow_advantage.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/check_quantum_shallow_advantage.py)
  - [`test_quantum_shallow_advantage_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/test_quantum_shallow_advantage_tampers.py)
  - [`HeadlineContracts.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/HeadlineContracts.lean)
- Numerical simulation & Boundary Trials (`-O`-safe pure Python stdlib):
  - [`run_bgk_lab.py`](../../../experiments/quantum-shallow-advantage-lab/run_bgk_lab.py) & [`test_bgk_lab.py`](../../../experiments/quantum-shallow-advantage-lab/test_bgk_lab.py): verifies exact statevector amplitudes over all `256` Pauli-framed GHZ triples, all `64` 4-qubit Bell swaps, all `512` 6-qubit hub GHZ fusions, exhaustive `L=4` grid specs (`2304/2304`), randomized `L ∈ {5,6,8}` trials (`400/400`), local GHZ classical ceiling (`3/4 = 0.75`), and explicit non-isolated Y-graph classical bypass (`4/4 = 1.0`).

---

## 5. BGK2: Noisy Rotated-Surface CSS Mermin-Peres Nonlocality Protection (`Lean v4.30.0-rc2 Verified`)

- **Question & Proved Answer:** Does shallow quantum advantage survive noise when encoded into a `[[d^2, 1, d]]` rotated surface CSS code playing the `3 × 3` Mermin–Peres Magic Square? **Yes analytically on finite-distance code-capacity Z/readout noise (`≥ 91/100 > 8/9` at `q0 = 1/40`, `d = 3`), joined cleanly to decoded game outcomes.**
  - **Classical ceiling (`Init`, `0` axioms):** [`MerminPeresL1.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/MerminPeresL1.lean) proves `mp_det_no_all_nine`, `mp_det_win_count_le_eight` (`≤ 8/9`), and tight witness `mp_det_tight_eight` (`8/9`); [`NoisyCSSMerminPeres.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/NoisyCSSMerminPeres.lean) extends this to any finite shared-randomness mixture (`mp_randomized_lhv_le_eight_ninths`).
  - **Ideal 4-qubit game:** `mp_quantum_win_prob_one` and `mp_quantum_avg_win_prob_one` prove Born win probability `= 1` across all 9 queries using explicit `{CNOT, H, Z-meas}` local circuits on two Bell pairs.
  - **Arbitrary odd-`d = 2*t + 1` rotated surface `[[d^2, 1, d]]` code:** `rotatedSurface_css_commute` (even overlap `0` or `2`), `rotatedSurface_rot90_checks_iff` / `rotatedSurface_rot90_xLogical_equiv_zLogical` (`rot90` maps Z-checks to X-checks and `X_L` to `Z_L` mod all Z-checks), `rotatedSurface_zDistance_ge_d` / `rotatedSurface_xDistance_ge_d`, and syndrome-only classical min-weight decoders `minWeightZDecode` / `minWeightXDecode` (`rotatedSurface_decoder_recovers_below_half_distance`, `rotatedSurface_x_decoder_recovers_below_half_distance`).
  - **Joined decoded noisy game bound:** `bernoulli_tail_le_choose_pow`, `fourPatchLowWeightProb_le_decodedGameWinProb`, and `noisy_css_decoded_game_win_prob_ge` prove `fourPatchDecodedGameWinProb r c t q ≥ 1 - 4 * C(d^2, t + 1) * q^(t + 1)`. At `q0 = 1/40` (informally read as `5 * p0` at `p0 = 1/200`), `d = 3` guarantees decoded game win probability `≥ 91/100 > 8/9` (`noisy_css_d3_beats_eight_ninths_at_q0`); at `q1 = 1/100` (informally `5 * p1` at `p1 = 1/500`), the union bound decreases strictly across the finite slice `d ∈ {3, 5, 7}` (`0.0144 > 0.0092 > 0.00847504`, `noisy_css_d3_d5_d7_monotone_at_q1`).
- **Scope Firewalls & `[Open]` Boundaries:**
  - **Union-bound divergence (proved fact, not `[Open]`):** Because `C(d^2, t + 1) * q^(t + 1)` counts arbitrary disconnected `(t + 1)`-subsets, the proved bound strictly *increases* past a finite turnaround (`noisyCSSMPUnionFailBound_diverges_q0` at `d=5, q0=1/40` and `noisyCSSMPUnionFailBound_diverges_q1` at `d=9, q1=1/100`). Proving exponential suppression as `d → ∞` at fixed `q > 0` requires Peierls connected-path counting (`[Open]`).
  - **Scope-label non-entailments & `q = 5*p`:** Linking physical circuit error `p` to `q = 5*p` is an informal fault-site reading (not a circuit-noise theorem). The scope-label Firewalls via `ParamIndep.cannot_entail` record that `BGK2NoisyLaw` leaves external `3D RHG` (`bgk2_code_capacity_prep_not_entails_full_rhg`), `P ≠ BQP` (`bgk2_noisy_separation_not_entails_p_ne_bqp`), and evaluative targets (`bgk2_evaluative_non_entails`) unforced, alongside Firewall 1 (`bgk2_finite_noise_benchmark_prefix_wall`).
  - **Phase-2 Lean verification & companion lab:** Full `leanprover/lean4:v4.30.0-rc2` build (`lake build QuantumShallowAdvantage`, `3589` jobs) and `check_quantum_shallow_advantage.py --with-tampers` passed (`7` modules, `2` zero-axiom L1 modules `ClassicalLightCone` & `MerminPeresL1` with `l1_axioms: []`, `402` authored theorems, `380` authored defs, `59` headline contracts, all tamper controls passed) and recorded in [`quantum-shallow-advantage-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/quantum-shallow-advantage-verification.json); empirical Monte Carlo companion on `main`: [`gate_b2_noisy_bgkt_lab.py`](../../../experiments/narrow-gates-lab/gate_b2_noisy_bgkt_lab.py).
