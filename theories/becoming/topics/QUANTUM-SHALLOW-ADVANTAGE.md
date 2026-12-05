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
