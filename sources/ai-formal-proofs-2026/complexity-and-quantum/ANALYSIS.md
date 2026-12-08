# External AI Formal Proofs (2026): Complexity, Quantum Circuits, PPT Channels & Operator Algebras

> **Epistemic Status (`AGENTS.md` Rules 1 & 2):** `external_machine_checked_pending_human_peer_review`.
> All Lean 4 files in this directory are verbatim copies from [`anthropics/formal-math`](https://github.com/anthropics/formal-math) (`6bb031d7ecd6f25331359cd20e5d4333f389da9b`, Apache-2.0) and [`openai/math`](https://github.com/openai/math) (`231fff3d84657fd4e36282e32c099d048bbe6b68`, Apache-2.0). Lean 4 checks that the proofs inhabit the stated Lean types (`Statement.lean`, `MainResults.lean`, `ComparatorChallenges/*.lean`); **no machine checks that those Lean statements match the informal papers**, and this harvesting pass did **not** locally rebuild the upstream Lake projects or re-run `nanoda`.
>
> **Core Boundary Preserved (`⊭`):** **`VP ≠ VNP ⊭ P ≠ NP`**, **`¬ ETH ⊭ P = NP`**, **`¬ ETH ⊭ P ≠ NP`**, and **`Parity ∉ QAC⁰ ⊭ P ≠ BQP`**. Nothing harvested here proves Boolean `P ≠ NP`, `P = NP`, or `P ≠ BQP`.

---

## 1. Provenance & Inventory Summary

- **Anthropic (`anthropics/formal-math` @ `6bb031d7ecd6f25331359cd20e5d4333f389da9b`):** [LICENSE-anthropic](LICENSE-anthropic) (Apache-2.0), root [README.md](README.md) (verbatim upstream root README). Subprojects copied: [`anthropic-vp-vnp/`](anthropic-vp-vnp/), [`anthropic-eth/`](anthropic-eth/), [`anthropic-isp/`](anthropic-isp/). *(Note: these three subprojects do not include `formalization.yaml` at upstream HEAD; each provides `Challenge.lean`, `Solution.lean`, `Statement.lean`/`MainResults.lean`, `comparator.json`, `README.md`, and `lean-toolchain`, plus `vp-vnp/Paper.lean`, `isp-hilbert-spaces/Minimal.lean`, and `isp-hilbert-spaces/DEVIATIONS.md`.)*
- **OpenAI (`openai/math` @ `231fff3d84657fd4e36282e32c099d048bbe6b68`):** [LICENSE-openai](LICENSE-openai) (Apache-2.0). Families copied: [`openai-274-qac0/`](openai-274-qac0/) (Family 274), [`openai-272-secret-key/`](openai-272-secret-key/) (Family 272), [`openai-298-free-entropy/`](openai-298-free-entropy/) (Family 298).
- **Machine-readable manifest:** [PROVENANCE.json](PROVENANCE.json) records exact upstream URLs, commit SHAs, `license`, `epistemic_status`, and SHA-256 + byte size for all 42 copied files.

---

## 2. Crosswalk to Repository Anchors

| External Artifact | Upstream Claim (Verbatim Lean Anchor) | Proof Mechanism (Observed in Lean / Docs) | Mapping to Charter / Local Lean Anchors | What It Does **Not** Prove (`⊭` / Rule 2) |
|---|---|---|---|---|
| [`anthropic-vp-vnp/`](anthropic-vp-vnp/) | `Solution.mainTheorem`, `Solution.mainTheoremApprox`, `Solution.separation` (`VP ⊂ VNP`), `Solution.separationClosure` (`¬ VNP ⊆ VPBar`), `Solution.permanent_over_real` | Arithmetic circuit gate bound `s > m^{c (log₂ m)^{1/3}}` over `MvPolynomial V F` (and `LaurentSeries F` for `Approximates`) for `hc` (all char `p`) and `perm` (`p ≠ 2`) via `Paper/*` (`Prices`, `Crossing`, `Curvature`, `Heavy`, `Cuts`, `Approximate`) | **Six-Wall Filter Wall 4** (Algebrization & Cancellation; `COMPLEXITY-BOUNDARY-CHARTER.md` §4.4), **Wall 2** (`p ≠ 2` guard avoids char-2 `perm = det` cancellation), **Wall 5/6** (arithmetic DAGs vs Boolean leaf-convexity / catalytic space); `L-computation-complexity` | **`VP ≠ VNP ⊭ P ≠ NP`**; arithmetic circuit size over fields does not imply Boolean Turing time separation |
| [`anthropic-eth/`](anthropic-eth/) | `MainResults.ethIsFalse` (`¬ ETH`, i.e., `s₃ = 0`), `MainResults.mainTheorem` (`#k-SAT` on `Turing.FinTM2` in `2^{C·min{km/√(log m), k² n log log n / √(log n)}}` steps) | Tensor-network contraction on `K_K` (`SWAP = I - 2·singlet`, rank product `≤ 12^λ`, greedy row/col merge, exponent recursion `e(9K¹⁶) ≤ 0.9·e(K) + O(1/K)`) compiled to `TM2ComputableAux Bool Bool` via `CountedRoute`, `NamesInOrder`, `Wrap` | **Charter §3** concrete `Turing.FinTM2` alternative (vs deferred `TM2ComputableInPolyTime.comp`); **Wall 1/2/3/4/5/6** untouched (upper bound, not lower bound); **`P3`** tensor-network rank-cut gluing; `L-computation-complexity` | Purely asymptotic (`O(·)` / one `C`); **not** practical SAT solving (`验 ⊭`); **`¬ ETH ⊭ P = NP`** and **`¬ ETH ⊭ P ≠ NP`** |
| [`anthropic-isp/`](anthropic-isp/) | `Solution.onL2` (`OnL2`), `Solution.not_ISP` (`¬ ISP`), `Solution.hilbert_space_form` (`HilbertSpaceForm`) on `ℓ²(ℕ, ℂ)` | Contraction `T` as strong limit of finite-dim nilpotent cyclic perturbations `T_n` on nested `K_0 ⊂ K_1 ⊂ ⋯` (`K_{n+1} = K_n^D`), binomial-series roots (`Lemma1`), `IsBlock.reach`, compact open-cover `reach_of_qual`, `Tower.fibers` averaging | **`P1`** (refutes universal non-trivial invariant subspace closure on `ℓ²`); **`OperationalSpace.InfiniteDim`** vs **`QuantumOperatorLayer`** (highlights `QuantumOperatorLayer` Rule 2 finite-dim `[Fintype]` boundary); `DEVIATIONS.md` as honest spec-gap template | Finite-dimensional spaces always have invariant subspaces (`¬ FiniteDimensional ℂ H` essential); non-trivial `M` failure on `ℓ²` is not a Type II/III factor theorem |
| [`openai-274-qac0/`](openai-274-qac0/) | `OAI.QAC.parity_lower_bound` (`ParityStatement`), `OAI.QAC.parity_lower_bound_polynomial_size` (`< 2/3` worst-case) | Product-projection localization (`OAI.InformationTheory.QuantumCircuit.Localization`): Hadamard conjugation `inputHadamard` reduces measured-output `QAC⁰` parity advantage (`poly(n)` zero-ancillas, unrestricted garbage) to `‖(H(W† P₀ W)H)(flip(x), x)‖ ≤ exp(-N^s)` | **`FaultTolerantShallowQuantum`** (exact complement: `BGK3` beats `NC⁰` on spatial Mermin-Peres relations at depth `6`, whereas `QAC⁰` with unbounded Toffolis fails `Parity`); **`ParityOrderReduction`** (Walsh/Hadamard parity blindness & exponential dilution); **Wall 5/6** (depth-`d` locality only) | Depth-bounded `layers.length ≤ d` only; **`Parity ∉ QAC⁰ ⊭ P ≠ BQP`** and **`⊭ P ≠ NP`**; regular-trajectory pruning is outside Comparator statements (`274.md`) |
| [`openai-272-secret-key/`](openai-272-secret-key/) | `OAI.DimensionTen.main_pair` (dim-10 `PPT` pair `(Φ₁, Φ₂)` with product-free `Z = choi(Φ₂ ∘ Φ₁) ≠ 0`, `¬ EntanglementBreaking (Φ₂ ∘ Φ₁)`), `OAI.DimensionTen.exists_channel_fin21` (dim-21 TP-PPT `Θ` with `¬ EntanglementBreaking (Θ ∘ Θ)`) | Integer `blocksZ` pencil on `Mat 4` lifted via `symmetricIsometry` (`ℂ¹⁰`) & `exteriorIsometry` (`ℂ⁶`) + `hodgeComplement`; Veronese kernel pairing `6 * det(pencilMap(pure x))` on 20 rank-`<4` points + quadratic zero bound (`≤ 9`) forces product-free range; embedded into `channel21` corner | **`QuantumOperatorLayer`** (`QuantumOperatorBase`, `QuantumCone`, `BellBlindness`, `QuantumL3`): concrete `Fin 10` / `Fin 21` witness that `PPT` is **not** closed under composition/squaring (`P3` gluing failure of semi-definite relaxation); **`OperationalSpace.Classicality`** (`PositiveUnitMap` vs separable vs PPT cones) | Paper's zero-distillable-secret-key claim is explicitly **outside** the two Comparator statements (`272.md`) |
| [`openai-298-free-entropy/`](openai-298-free-entropy/) | `OAI.FiniteEntropySeparation.main`: `(⊥ : EReal) < chi τ X ≤ chiStar τ X S - 1/2 < ⊤` | Bounded self-adjoint tuple `X` in tracial von Neumann algebra `(M, τ)` with `FreeStandardNoise τ X S` where finite-dim matrix-moment microstates entropy `chi` (norm cutoff `R`, `limsup` over `d`) is strictly `≤ chi* - 1/2` (`freeFisher` heat-flow integral) | **`P1` Quotient / Truncation Blindness** (finite-dim matrix-moment microstates miss continuous Fisher/heat structure); **`QuantumOperatorLayer`** & **`OperationalSpace.InfiniteDim`** (infinite-dim `VonNeumannAlgebra H` beyond finite-dim `QuantumOperatorLayer` boundary) | Specific constructed tuple at `chosenP + 1` variables; finite-dim approximations cannot witness equality `χ = χ*` in general (`验 ⊭`-style truncation gap) |

---

## 3. Detailed Technical & Structural Mapping

### 3.1 `anthropic-vp-vnp` — Arithmetic `VP ≠ VNP` & Six-Wall Rejection Filter

**Verified Lean statement ([`anthropic-vp-vnp/Statement.lean`](anthropic-vp-vnp/Statement.lean), [`Solution.lean`](anthropic-vp-vnp/Solution.lean)):**
- `Computes f s` models a straight-line arithmetic circuit of at most `s` gates (`X v`, `C a`, `+`, `*`) over `MvPolynomial V R` (`CommSemiring R`).
- `Approximates f s` models border-complexity circuits over `LaurentSeries F` computing `q = f + ε · g` (`(coeff d q).coeff i = 0` for `i < 0`, `= coeff d f` for `i = 0`).
- `MainTheorem` / `MainTheoremApprox` prove `∃ c > 0` such that over every field `F` of characteristic `p` and large `m ≥ m₀(p)`, both exact and approximating arithmetic circuits require `s > m ^ (c * Real.logb 2 m ^ (1/3 : ℝ))` gates for `hc F m` (all `p`) and `perm F m` (`p ≠ 2`), yielding `Separation` (`VP F ⊂ VNP F`) and `SeparationClosure` (`¬ VNP F ⊆ VPBar F`).

**Mapping to [`COMPLEXITY-BOUNDARY-CHARTER.md`](../../theories/becoming/topics/COMPLEXITY-BOUNDARY-CHARTER.md):**
1. **Wall 4 (Algebrization & Cancellation Wall, Charter §4.4):** Charter §4.4 explicitly notes that conflating `VP ≠ VNP` with `P ≠ NP` triggers Wall 4, and specifically flagged November 2026 external preprints claiming machine-checked arithmetic `VP ≠ VNP`. Reading the Lean formalization confirms why **`VP ≠ VNP ⊭ P ≠ NP`** holds at the type level: `Computes` counts polynomial ring operations (`+`, `*`) computing formal multivariate polynomials in `MvPolynomial V F`, with **no** Boolean bit-truncation, **no** `AND`/`OR`/`NOT` truth-table emulation, and **no** multi-output Turing machine tape. (In our framework, `ParamIndep` over `pNeNP : Bool` immediately yields `¬ (∀ ..., Separation → pNeNP = true)` just as in `FaultTolerantShallowQuantum.bgk3_fault_tolerant_separation_not_entails_p_ne_bqp`.)
2. **Wall 2 (Easy-Control Mirror Wall, Charter §4.2):** In characteristic `2`, the permanent equals the determinant (`perm = det`), which lies in `VP` (`O(m³)`). `MainTheorem` explicitly restricts `perm` to `p ≠ 2` while proving `hc` across all characteristics—directly respecting the easy-control mirror where cancellation collapses `perm` but leaves `hc` hard.
3. **Walls 5 & 6 (Leaf-Convexity & Catalytic Space):** Arithmetic circuit DAGs (`Computes`) neither obey Boolean De Morgan formal-complexity-measure convexity (Wall 5) nor model reversible catalytic memory reuse (`TreeEval` in Wall 6); hence algebraic superpolynomial bounds cannot be lifted into Boolean formula or space lower bounds without a separate Boolean non-cancellation/non-catalyticity bridge.

---

### 3.2 `anthropic-eth` — `¬ ETH` on `Turing.FinTM2` & Tensor-Network Rank Contraction

**Verified Lean statement ([`anthropic-eth/MainResults.lean`](anthropic-eth/MainResults.lean), [`Solution.lean`](anthropic-eth/Solution.lean)):**
- Works directly on Mathlib's deterministic multi-stack Turing machine `Turing.FinTM2` via `TM2ComputableAux Bool Bool` with finite stack alphabets (`∀ i, Finite (M.tm.Γ i)`) and exact step predicate `TM2OutputsInTime`.
- `MainTheorem` constructs a single machine `M` and constant `C : ℕ` counting `numSat φ` in `≤ ⌊2^{C · min{k m / √(log₂ m), k² n log₂ log₂ n / √(log₂ n)}}⌋₊` steps for all `k ≥ 1`, `m ≥ 2`, `n ≥ 4`, `IsKCNF k φ` (`Nodup` clauses), `AllOccur φ`.
- `ethIsFalse : MainResults.ETHIsFalse` derives `s 3 = 0` (`¬ (0 < s 3)`), i.e., for every `δ > 0`, a `FinTM2` machine decides `3-SAT` in `O(2^{δ n})` steps.

**Mapping to Charter & Pillars:**
1. **Concrete Machine Model vs Charter §3 Deferral:** Charter §3 deferred Mathlib `TM2ComputableInPolyTime` chains because pinned Mathlib `ea11ccc` left `TM2ComputableInPolyTime.comp` as `proof_wanted`. `MainResults.lean` bypasses `TM2ComputableInPolyTime` entirely by stating bounds directly via `TM2ComputableAux Bool Bool`, `TM2OutputsInTime`, and unary-plus-slot input encodings (`encClauses`, `encInput`).
2. **Asymptotic Upper Bound vs Practical Feasibility (`验 ⊭`) & `P vs NP`:** As `anthropic-eth/README.md` stresses, `MainTheorem` is a purely asymptotic upper bound (absorbing polynomial state-size work per tensor operation into `C` via `CountedRoute` / `Wrap`). It neither implies `P = NP` (since `2^{o(n)}` is still superpolynomial) nor `P ≠ NP`, and says nothing about finite-`n` solver behavior (`FinitePrefixFirewall` / `验 ⊭`).
3. **Pillar `P3` (Gluing & Rank Contraction):** Structurally, the tensor-network contraction proof (`SWAP = I - 2·singlet` giving `(row rank)·(col rank) ≤ 12^λ` and recursive exponent decay `e(9K¹⁶) ≤ 0.9·e(K) + O(1/K)`) is an algorithmic **`P3` gluing decomposition**—choosing the cheaper cut orientation (row vs column) across a `K_K` graph to keep global bond dimension below subexponential growth.

---

### 3.3 `anthropic-isp` — Infinite-Dimensional `ℓ²` Operator & `DEVIATIONS.md` Discipline

**Verified Lean statement ([`anthropic-isp/Statement.lean`](anthropic-isp/Statement.lean), [`Solution.lean`](anthropic-isp/Solution.lean), [`DEVIATIONS.md`](anthropic-isp/DEVIATIONS.md)):**
- `L2 := ↥(lp (fun _ : ℕ => ℂ) 2)`. Proves `onL2 : OnL2` (`∃ T : L2 →L[ℂ] L2, ∀ M closed invariant, M = ⊥ ∨ M = ⊤`), `not_ISP : ¬ ISP`, and `hilbert_space_form : HilbertSpaceForm`.
- Constructed by norm-convergent extensions `T_n` of nilpotent cyclic blocks on finite spaces `K_0 ⊂ K_1 ⊂ ⋯` (`K_{n+1} = K_n^D`), using binomial-series root perturbation (`Minimal/Lemma1.lean`), polynomial Bézout block reachability (`IsBlock.reach`), finite open-cover compactness (`reach_of_qual`), and dyadic fiber averaging (`Tower.fibers`, `Tower.limit_step`).

**Mapping to `OperationalSpace` & `QuantumOperatorLayer`:**
1. **Boundary Beyond `QuantumOperatorLayer`:** [`QuantumOperatorLayer.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer.lean) explicitly marks infinite-dimensional von Neumann algebras and continuous/infinite-dimensional operators as outside its finite-dimensional `[Fintype]` Rule 2 boundary. Meanwhile [`OperationalSpace.InfiniteDim`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/InfiniteDim.lean) establishes dimension-free `general_baseSeminorm_dpi` and `l1_nat_infinite_dim_operational_dpi` on `ℓ¹(ℕ, ℝ)`. `anthropic-isp` demonstrates what genuinely new phenomena appear on `ℓ²(ℕ, ℂ)`: every finite-dimensional `K_n` has cyclic vectors and invariant subspaces, yet their norm limit `T` destroys **every** non-trivial closed invariant subspace (`P1` anti-closure!).
2. **Methodological Exemplar (`DEVIATIONS.md`):** `anthropic-isp/DEVIATIONS.md` catalogues every difference between Lean proof and paper text (e.g., `2δ_N` vs `δ_N`, `d_n` construction, avoiding `Â` completion boilerplate)—a direct model for our own Rule 1/2 `Statement.lean` semantic-gap auditing.

---

### 3.4 `openai-274-qac0` — `Parity ∉ QAC⁰`, `FaultTolerantShallowQuantum`, and `ParityOrderReduction`

**Verified Lean statements ([`openai-274-qac0/QACParity.lean`](openai-274-qac0/QACParity.lean), [`Parity.lean`](openai-274-qac0/Parity.lean), [`RegularParity.lean`](openai-274-qac0/RegularParity.lean), [`Main.lean`](openai-274-qac0/Main.lean)):**
- Gate set: arbitrary 1-qubit unitaries `Gate.local q u` and unbounded-arity `Gate.toffoli controls target` arranged in `d` disjoint `PhysicalLayer N` layers (`layers.length ≤ d`), with `N ≤ n^c` (or `N ≤ C * (n+1)^k`) qubits, ancillas initialized to `0` (`inputWord`), and **unrestricted final garbage** (`successProbability` sums `Complex.normSq (W y (inputWord x))` over all `y` with `y out = parity x`).
- `OAI.QAC.parity_lower_bound` proves no such constant-depth circuit achieves worst-case `successProbability ≥ 1/2 + ε` for any `ε > 0`; `parity_lower_bound_polynomial_size` specializes to `< 2/3`.
- Proof mechanism (`Parity.lean`): `inputHadamard` (`H`) conjugation + `localization` (`OAI.InformationTheory.QuantumCircuit.Localization`) yields `hadamard_high_entry_bound`, bounding `‖(H (W† P₀ W) H)(flip(x), x)‖ ≤ Real.exp (-(N:ℝ)^s)` when `N^t ≤ n` (`t = 1/(2c), s = t/2`), contradicting `parity_advantage_from_entries`.

**Mapping to `FaultTolerantShallowQuantum` & `ParityOrderReduction`:**
1. **Exact Dual to [`FaultTolerantShallowQuantum.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/FaultTolerantShallowQuantum.lean):**
   - `FaultTolerantShallowQuantum` (`bgk3_headline_fault_tolerant_separation`) proves that constant-depth (`depth = 6`) 3D RHG quantum circuits **beat** every randomized classical `NC⁰` circuit of depth `o(log L)` on a **spatial non-local relation** (Pauli-framed Mermin-Peres grid, achieving `951/1000 > 8/9` at `p_circ = 1/259200, d = 7`), while proving `bgk3_fault_tolerant_separation_not_entails_p_ne_bqp`.
   - OpenAI Family 274 maps the **opposite boundary** of shallow quantum circuits: even when augmented with unbounded-arity `Toffoli` gates (`QAC⁰`, strictly stronger than `QNC⁰`) and `poly(n)` zero-ancillas with unrestricted garbage, constant depth `d` **cannot compute global `n`-bit `Parity`** with any constant advantage `ε > 0`. Together, `BGK3` (`QNC⁰ ⊈ NC⁰` on local-constraint relations) + `QACParity` (`Parity ∉ QAC⁰` on global Boolean functions) bracket the exact power of constant-depth quantum computation without violating `⊭ P ≠ BQP`.
2. **Deep Resonance with [`ParityOrderReduction.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/world-model-language/WorldModelLanguage/ParityOrderReduction.lean):**
   - `ParityOrderReduction` proves exact hypercube `{-1, +1}^d` Walsh-parity orthogonality (`walsh_orthogonality`, `parity_k_blind_to_lower_degree`), exponential `1/d^{k-2}` Stein-slice energy dilution (`steink_exponential_dilution_wall`), and order reduction via intermediate CoT steps (`cot_step_stein2_maximal`, `cot_linear_steps_vs_choose3`).
   - `OAI.QAC.parity_lower_bound` exploits the quantum analogue of Walsh/Hadamard global-parity sensitivity: conjugating by `inputHadamard` sends global parity flips to maximal-weight operators (`flipWord (inputSet n N) (inputWord x)`), which product-projection localization suppresses exponentially (`exp(-N^s)`) under constant-depth `QAC⁰` layers—mirroring how low-degree/local probes are exponentially diluted against high-order parity unless sequential depth/CoT intermediates break the order barrier.
3. **Six-Wall Filter:** Strictly bounded-depth (`layers.length ≤ d`) quantum circuits; cannot cross Wall 5/6 to `AC⁰[2]`-style polynomial/depth regimes or `P vs BQP` / `P vs NP`.

---

### 3.5 `openai-272-secret-key` — Dimension-10/21 PPT Non-Closure & `QuantumOperatorLayer` / `OperationalSpace`

**Verified Lean statements ([`openai-272-secret-key/DimensionTenPair.lean`](openai-272-secret-key/DimensionTenPair.lean), [`Main.lean`](openai-272-secret-key/Main.lean), [`DimensionTenChannel.lean`](openai-272-secret-key/DimensionTenChannel.lean), [`Channel.lean`](openai-272-secret-key/Channel.lean)):**
- `OAI.DimensionTen.main_pair`: explicit maps `phiOne, phiTwo : Mat 10 → Mat 10` that are both `PPT` (`CP` and `transpose ∘ Φ` is `CP`), yet `Z := choi (phiTwo ∘ phiOne) ≠ 0`, `Z` has **no nonzero product vector in its range** (`Z *ᵥ w = productVector u v → u = 0 ∨ v = 0`), and `¬ EntanglementBreaking (phiTwo ∘ phiOne)`.
- `OAI.DimensionTen.exists_channel_fin21`: explicit `channel21 : Map (Fin 21) (Fin 21)` satisfying `PPT Θ`, `TracePreserving Θ`, and `¬ EntanglementBreaking (Θ.comp Θ)`, disproving Christandl's PPT-square conjecture.
- **Scope boundary ([`272.md`](openai-272-secret-key/272.md)):** The companion paper's zero-distillable-secret-key theorem is **not** inside these two formalized Comparator statements.

**Mapping to `QuantumOperatorLayer` & `OperationalSpace`:**
1. **Direct Fit into [`QuantumOperatorLayer`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer.lean):**
   - `QuantumOperatorBase`, `QuantumCone`, `BellBlindness`, and `QuantumL3` formalize finite-dimensional `Matrix n n ℂ`, `IsPosSemidef`, `IsSeparable`, `KrausChannel`, and `binaryEffectCompatible_iff_psd_table`.
   - Family 272 gives a concrete `Fin 10` / `Fin 21` finite-dimensional witness inside that exact matrix carrier showing that the **PPT cone** (widely used as an SDP outer approximation to separability) is **not closed under 2-step sequential composition** (`Θ ∘ Θ`): local PPT checks at each step fail to detect persistent distillable-free entanglement (a **`P3` composition/gluing obstruction** where a `0`-product-vector Choi kernel traps entanglement across composed PPT channels).
2. **Mapping to [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean):**
   - `OperationalSpace.Base` and `OperationalSpace.Classicality` characterize abstract `BaseNormSpace`, `PositiveUnitMap.baseDist_dpi`, `Separable` CHSH `≤ 2`, and `Broadcasts`. Family 272 illustrates a sharp `BaseNormSpace` cone split: two `PositiveUnitMap`s preserving the PPT cone can compose to leave the `EntanglementBreaking` / separable-Choi regime, proving `PPT` is a strictly lossy summary of `EntanglementBreaking` even for `Θ²`.

---

### 3.6 `openai-298-free-entropy` — Finite Separation `χ < χ*` & `P1` Matrix-Truncation Blindness

**Verified Lean statement ([`openai-298-free-entropy/FiniteEntropySeparation.lean`](openai-298-free-entropy/FiniteEntropySeparation.lean), [`Main.lean`](openai-298-free-entropy/Main.lean)):**
- `OAI.FiniteEntropySeparation.main` constructs a Hilbert space `H`, `VonNeumannAlgebra H` `M`, faithful normal tracial vector `τ : TracialVector M`, and bounded self-adjoint tuple `X : Fin n → H →L[ℂ] H` (`n = chosenP + 1 ≥ 2`) with free semicircular noise `S` (`FreeStandardNoise τ X S`) satisfying:
  `(⊥ : EReal) < chi τ X ∧ chi τ X ≤ chiStar τ X S - (1 / 2 : EReal) ∧ chiStar τ X S - (1 / 2 : EReal) < (⊤ : EReal)`.
- Here `chi` is Voiculescu's microstates free entropy (operator-norm cutoff `R`, `limsup` of normalized log Lebesgue volume of `d × d` Hermitian matrices matching `τ`-moments up to word length `m` within `ε`), and `chiStar` is nonmicrostates free entropy via `freeFisher` along `heatTuple X S s = X + √s S`.

**Mapping to `OperationalSpace`, `QuantumOperatorLayer`, & `P1`:**
1. **`P1` (Boundary/Approximation Blindness):** Finite-dimensional `d × d` matrix microstates (`matrixMoment a w ≈ wordMoment τ X w`) form a sequence of finite-dimensional algebraic shadows of an infinite-dimensional tracial von Neumann algebra `(M, τ)`. Family 298 proves that even when both entropies are finite, the microstates volume shadow `χ(X)` systematically underestimates `χ*(X)` by at least `1/2`: finite-matrix moment matching cannot see everything preserved by continuous free-Fisher heat flow (or microstates collapse onto a strictly smaller asymptotic phase volume).
2. **Layer Boundary (`QuantumOperatorLayer` vs `OperationalSpace.InfiniteDim`):** Just like `anthropic-isp`, `openai-298` inhabits infinite-dimensional `VonNeumannAlgebra H`, beyond `QuantumOperatorLayer`'s finite-dimensional `[Fintype]` boundary (`QuantumOperatorLayer.lean` L29), showing concretely why infinite-dimensional operator-algebraic limits cannot be collapsed to finite-matrix approximations without losing invariants.

---

## 4. Actionable Synthesis for Our Repository

1. **No Charter Revision Needed—Wall 4 Validation:** `anthropic-vp-vnp` confirms the foresight of `COMPLEXITY-BOUNDARY-CHARTER.md` §4.4: arithmetic `VP ≠ VNP` is now formalized externally, yet **`VP ≠ VNP ⊭ P ≠ NP`** remains intact. Do **not** reopen Route B without a Boolean non-cancellation / non-catalyticity lemma clearing Walls 1–6.
2. **Shallow Quantum Bracketing:** Pair `FaultTolerantShallowQuantum` (`BGK3`: constant-depth quantum beats `NC⁰` on spatial relations) with `openai-274-qac0` (`Parity ∉ QAC⁰`) and `ParityOrderReduction` (`WM9`) as complementary facets of **Walsh/Hadamard locality vs global parity** (noting `external_machine_checked_pending_human_peer_review` for OpenAI 274).
3. **Finite-Dim Operator Cone & Infinite-Dim Guardrail:** `openai-272-secret-key` provides an immediate finite-dimensional `Matrix (Fin 10)`/`(Fin 21)` non-closure witness for `QuantumOperatorLayer` (`PPT` vs `EntanglementBreaking` under composition), while `anthropic-isp` and `openai-298-free-entropy` demarcate genuine infinite-dimensional phenomena (`ℓ²`, `VonNeumannAlgebra`) outside `QuantumOperatorLayer`'s current finite-dimensional Rule 2 scope.
4. **Formalization Hygiene:** Adopt `anthropic-isp/DEVIATIONS.md`-style spec-gap logs and `openai/math/lean/docs/<num>.md` explicit out-of-scope disclaimers (`272.md`: zero-distillable-secret-key outside Comparator; `274.md`: regular trajectories outside Comparator) whenever summarizing formal modules.
