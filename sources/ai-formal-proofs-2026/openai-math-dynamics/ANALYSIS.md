# Technical Analysis: Five Dynamical & Learning Result Families from `openai/math`

- **Upstream Repository:** `https://github.com/openai/math`
- **Pinned Commit SHA:** `231fff3d84657fd4e36282e32c099d048bbe6b68` (`2026-12-05T01:03:54Z`)
- **License:** `Apache-2.0` (verbatim copy in [LICENSE](LICENSE))
- **Epistemic Status:** `external_machine_checked_pending_human_peer_review`
- **Verification & Audit Caveat:** All 14 `ComparatorChallenges/*.json` configs permit the standard 3 Mathlib axioms (`propext`, `Quot.sound`, `Classical.choice`) and set `"enable_nanoda": false`. No local `lake build` or `#print axioms` replay was run in this harvest; all findings below come from verbatim inspection of the copied Lean challenge/solution entry files, `lean/docs/<num>.md`, `CONTENTS.md`, and transient `/tmp` inspection of pages 1–3 of key accompanying preprints (not committed to this repo).

---

## 0. Executive Synthesis & Cross-Cutting Lessons for Becoming (`P1/P2`, `Viability`, `DissipativeOpen`, `GrokkingScaling`, `Transition-Gluing Split`)

Across our Becoming architecture ([`KERNEL.md`](../../../theories/becoming/KERNEL.md), [`LIVING-LENSES.md`](../../../theories/becoming/LIVING-LENSES.md), and [`ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md`](../../../theories/becoming/topics/ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)), the `0`-axiom relational core (`Becoming.Kernel.*`, `Init`-only) isolates universal laws of quotient blindness (`P1`), invariant viability kernels and dissipative balance (`P2`), gluing/anti-scalar obstructions (`P3`), and diagonal unfolding (`P4`), while `WorldModelLanguage.GrokkingScaling` (`WM9`) formalizes discrete finite-capacity phase walls.

These five families from `openai/math` supply **irreducible continuous-carrier witnesses and sharp boundary counterexamples** (in `Mathlib` analysis, PDEs, ergodic theory, spin glasses, and spherical information geometry) that stress-test where our discrete/finite-carrier intuition extends—and where continuous reality breaks naive extrapolations:

| Family | Headline Domain | Lean-Formalized Core vs. Preprint Scope | Primary Becoming Hook | Sharp Boundary / Counterexample Lesson |
|---|---|---|---|---|
| **149** | Weakly reversible mass-action ODEs | **Lean:** Boundedness & persistence (`ε ≤ x t i ≤ ε⁻¹`, initial-state-dependent). **Preprint-only (Oct 5):** Classwise uniform permanence set `K_P`. | `P2` · `Viability` (`Modal.Gfp`, `Certificate`) + `DissipativeOpen` (`cyclic_pair_dissipative_invariant`) | Graph weak reversibility yields forward-invariant compact convex polytopes `K` (`x0 ∈ K ⊆ PositiveState`) **even on unbounded stoichiometric classes**, bypassing closed-system drain when internal return paths recycle every reaction. |
| **152** | Ergodic theory vs. smooth positive-volume diffeomorphisms | **Lean:** Finite KS entropy system with no compact smooth positive-density model. **Preprint-only:** Zero KS entropy (`h_μ(T) = 0`). | `P1` (`FiberSplit`) + `Transition-Gluing Split` concepts (`Irreducible Carrier` / smooth-manifold obstruction) | Even **zero-entropy / finite-entropy** measure-preserving dynamics can fail measurable conjugacy to *any* finite-dimensional compact `C^∞` volume-preserving diffeomorphism—refuting the assumption that low entropy guarantees smooth finite-dimensional realization. |
| **363** | 3D periodic hard-sphere Boltzmann equation | **Lean:** Nonuniqueness of `AdmissibleGlobal` renormalized solutions (local mass, total momentum, energy & entropy inequalities + `StrongEarly`). **Preprint-only (Oct 5):** Exact local momentum & energy conservation. | `P1` (`agreed_refutes_closed_cert` / macroscopic summary blindness) + `P2` (`DissipativeOpen`, entropy dissipation ≠ unique trajectory) | Satisfying global energy inequality, entropy-dissipation inequality (`relativeEntropy + ∫ entropyDissipation ≤ ...`), and local mass conservation **does not select a unique evolution** from bounded-velocity finite-entropy initial data. |
| **222** | Ising & spherical random perceptrons | **Lean:** Ising variational finiteness; spherical perceptron limiting pressure (`variationalValue = p` in expectation & probability); spherical linear-field dual formula. **Preprint-only:** Microscopic jamming exponents `γ, θ` at margin `-1`. | `P2/P3` + `WM9` (`GrokkingScaling`, `welch_k_sparse_capacity_wall`) + `Closed-Finite Positive Slack` | Rigorous variational free-energy limits and RSB overlap-path duals (`OverlapPath`, `Trial`) bridge statistical physics spin-glass capacity to `GrokkingScaling`'s discrete capacity/cancellation walls, while exposing what remains unformalized in continuous jamming (`γ = (2+θ)⁻¹`). |
| **140** | Memory–sample lower bounds in noiseless Gaussian regression | **Lean:** Full `Ω_A(d log(1/ε))` sample lower bound for `M ≤ A d²` and `o(d²)` memory (8 comparator challenges covering replicas, localization, projection moments, subspheres). | `P1` (`FinitePrefixFirewall`, `FiberSplit`) + `P2` (`DissipativeOpen` / `KL` information budget) + `WM9` (`GrokkingScaling`) | Exact continuous linear equations (`⟨row, s⟩`) carry infinite precision in principle, yet finite-bit persistent memory (`M ≤ A d²` bits) enforces an irreducible `d log(1/ε)` sample barrier—sharpening `FinitePrefixFirewall` and capacity-memory trade-offs (`M > d²` vs `o(d²)`). |

### Epistemic & Normative Guardrails (`验 ⊭`, `独 ⊭`)

1. **`验 ⊭` (Model–World Boundary, `Becoming.FinitePrefixFirewall`):** Even machine-checked `Mathlib` proofs (`propext`, `Classical.choice`, `Quot.sound`) only establish consequences *inside* their explicit mathematical definitions (`ReactionNetwork`, `SmoothPositiveDensity`, `AdmissibleGlobal`, `OverlapPath`, `NoiselessRegression.Learner.Admissible`). Moreover, for Families 149, 152, 363, and 222, the Lean formalized target is strictly narrower than the headline preprint title (documented per family below), and `"enable_nanoda": false` leaves independent kernel/nanoda replay and human peer review open (`external_machine_checked_pending_human_peer_review`).
2. **`独 ⊭` (Is–Ought Boundary, `ParamIndep.cannot_entail`):** None of these dynamical persistence, obstruction, nonuniqueness, phase-transition, or memory-sample lower-bound theorems entail normative value or alignment orientation (`THEWAY.md`); they map structural possibility and impossibility only.

---

## 1. Family 149 — Classwise Permanence / Boundedness & Persistence for Weakly Reversible Mass-Action Systems

- **Local files:** [`family-149/149.md`](family-149/149.md), [`MassAction.lean`](family-149/ComparatorChallenges/MassAction.lean), [`MassAction.json`](family-149/ComparatorChallenges/MassAction.json), [`Main.lean`](family-149/OAI/Analysis/MassAction/Main.lean)
- **Accompanying Preprints:**
  - *Boundedness and persistence of weakly reversible mass-action systems* (Sept 25, 2026) — **matched by Lean formalization**
  - *Uniform Permanence in Weakly Reversible Mass-Action Systems* (Oct 5, 2026) — **preprint-only extension beyond Lean scope**

### 1.1 Exact Lean Theorem Statement & Scope Gap

In [`MassAction.lean`](family-149/ComparatorChallenges/MassAction.lean) and [`Main.lean`](family-149/OAI/Analysis/MassAction/Main.lean), the verified declaration is `OAI.Problem326.global_bounded_persistent_solution`:

```lean
theorem global_bounded_persistent_solution :
    ∀ (d : ℕ) (N : ReactionNetwork d) (κ : Reaction N → ℝ),
      0 < d → WeaklyReversible N → (∀ e, 0 < κ e) →
      ∀ x0 : Fin d → ℝ, PositiveState x0 →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        (∃ x : ℝ → (Fin d → ℝ), IsGlobalForwardSolution N κ x0 x) ∧
        ∀ x : ℝ → (Fin d → ℝ), IsGlobalForwardSolution N κ x0 x →
        ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, ε ≤ x t i ∧ x t i ≤ ε⁻¹
```

Inside `OAI/Analysis/MassAction/Main.lean`, this is derived directly from a stronger geometric theorem `OAI.Problem326.compact_convex_invariant_polytope`:

```lean
theorem compact_convex_invariant_polytope :
    ∀ (d : ℕ) (N : ReactionNetwork d) (κ : Reaction N → ℝ),
      0 < d → WeaklyReversible N → (∀ e, 0 < κ e) →
      ∀ x0 : Fin d → ℝ, PositiveState x0 →
      ∃ K : Set (Fin d → ℝ),
        IsCompact K ∧ Convex ℝ K ∧ IsFinitePolyhedron K ∧
        x0 ∈ K ∧ K ⊆ {x | PositiveState x} ∧ IsForwardInvariant N κ K
```

**Scope gap (Lean vs. Preprint):** Notice the quantifier order: in Lean, `ε` (and `K`) may depend on the initial state `x0`. The Oct 5 preprint (*Uniform Permanence*) upgrades this to **classwise uniformity**: a single compact convex forward-invariant absorbing set `K_P ⊂ P` for an entire positive stoichiometric compatibility class `P = (c + S) ∩ ℝ^d_{>0}`, entered in finite time `T(x0)` by every trajectory in `P`. That classwise uniformity claim is **not** in `MassAction.lean` (`external_machine_checked_pending_human_peer_review` applies to the Lean boundedness/persistence theorem; the Oct 5 uniform permanence claim is preprint-only).

### 1.2 Proof Mechanism

From the 51 imported modules in [`OAI/Analysis/MassAction/Main.lean`](family-149/OAI/Analysis/MassAction/Main.lean) and the preprint overview:
1. **Log-Coordinate Affine Approximation (`AffineCertificates`, `AffineExistence`, `UniformAffineData`):** In logarithmic coordinates $x = (h^{p_1}, \dots, h^{p_d})$ on $[h, h^{-1}]^d$, a concave minimum $F_h(x) = \min_{\lambda \in \Lambda} (r_\lambda \cdot x + b_\lambda(h))$ approximates the exponent vector $p$ uniformly within prescribed tolerances $E(r_\lambda)$, preserving the signs of $p \cdot (y' - y)$ and coordinate projections across active plateau faces.
2. **Polyhedral Barrier & Weak-Reversibility Flux Cancellation (`BarrierInvariance`, `CutDecomposition`, `CutFlux`, `NetworkBarrier`):** Weak reversibility (`Relation.TransGen (HasReaction N) e.val.2 e.val.1`) ensures that whenever a trajectory approaches a boundary face of the constructed finite polyhedron `K`, dominant monomial fluxes point strictly inward—closing `K` under the ODE vector field without requiring complex balance or bounded stoichiometric classes.
3. **ODE Global Continuation (`ODEGlobal`, `CompactContinuation`, `GlueCurves`):** Forward invariance inside compact `K ⊆ PositiveState` prevents finite-time blowup or boundary extinction, yielding global forward existence and uniform-in-time concentration bounds `ε ≤ x t i ≤ ε⁻¹`.

### 1.3 Integration Hooks into Becoming

- **`P2` · `Viability` (`Becoming.Viability.Certificate`, `Becoming.Kernel.Modal.gfp_step_viability`):**
  `K` is an explicit continuous-time **viability certificate** (`x0 ∈ K ⊆ {x | PositiveState x}` and `IsForwardInvariant N κ K`), guaranteeing membership in `Viability.Kernel` for the guard `PositiveState` (`ε ≤ x t i ≤ ε⁻¹`). Whereas `Becoming.Viability` characterizes when a certificate exists abstractly via `Modal.Gfp`, Family 149 supplies a concrete constructive recipe generating a compact convex polyhedral certificate `K` from network topology (`WeaklyReversible N`) + positive rates (`κ > 0`) alone.
- **`P2` · `DissipativeOpen` (`cyclic_pair_dissipative_invariant`, `Network.pooled_le`):**
  In `DissipativeOpen`, cyclic feedback loops preserve sublevel viability when `inRate₁ + inRate₂ ≤ outRate₁ + outRate₂` (`cyclic_pair_dissipative_invariant`), and closed unreplenished drains exhaust. Weak reversibility is the chemical-reaction-network counterpart of cyclic exchange: every reaction outflow has a directed return path (`TransGen`), preventing one-way sink depletion even when conserved linear subspaces are unbounded.
- **`Closed-Finite Positive Slack` & `Transition-Gluing Split` concepts:**
  `AffineGlobalGluing` / `IntervalGluing` glue local affine plateau certificates into a global polyhedron with positive boundary slack (`K ⊆ PositiveState`, `ε > 0`). This directly illustrates how positive slack across polyhedral facets stabilizes a cyclic system against boundary collapse, while highlighting the `验 ⊭` boundary: fixed positive constant rates `κ` are a structural assumption; real open biochemical systems experience rate drift or unmodeled external drains.

---

## 2. Family 152 — Zero/Finite Entropy Does Not Guarantee a Smooth Positive-Volume Model

- **Local files:** [`family-152/152.md`](family-152/152.md), [`SmoothObstruction.lean`](family-152/ComparatorChallenges/SmoothObstruction.lean), [`SmoothObstruction.json`](family-152/ComparatorChallenges/SmoothObstruction.json), [`Main.lean`](family-152/OAI/Dynamics/SmoothObstruction/Main.lean)
- **Accompanying Preprint:** *A zero-entropy system without a smooth positive-volume model* (Sept 25, 2026)

### 2.1 Exact Lean Theorem Statement & Scope Gap

In [`SmoothObstruction.lean`](family-152/ComparatorChallenges/SmoothObstruction.lean), `HasSmoothPositiveVolumeModel μ T` quantifies over **all** compact finite-dimensional `C^∞` manifolds (both closed `𝓡 d` and with smooth boundary `𝓡∂ d`, without orientability) preserving a strictly positive smooth probability density (`SmoothPositiveDensity I ν`, `MeasurePreserving S ν ν`), up to measurable conull conjugacy (`ConullConjugate μ T ν S`). Theorem `OAI.SmoothObstruction.main` states:

```lean
theorem main :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (T : X ≃ᵐ X),
      StandardNonatomic μ ∧ Ergodic T μ ∧ FiniteKSEntropy μ T ∧
        ¬ HasSmoothPositiveVolumeModel μ T
```

**Scope gap (Lean vs. Preprint):** As explicitly recorded in [`152.md`](family-152/152.md), the Lean theorem proves `FiniteKSEntropy μ T` (`∃ C, ∀ q P, ∃ h ≤ C, ...`), whereas the preprint proves the stronger `h_μ(T) = 0` (zero Kolmogorov–Sinai entropy). The obstruction mechanism (`no_euclidean_model` and `no_halfspace_model` via `SmoothSwitching`) is fully formalized in Lean for any finite dimension `d`.

### 2.2 Proof Mechanism

From [`Main.lean`](family-152/OAI/Dynamics/SmoothObstruction/Main.lean), [`Obstruction.lean`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Dynamics/SmoothObstruction/Obstruction.lean) (inspected upstream), and the preprint:
1. **Smooth-Volume Switching Property (`euclidean_switching`, `halfspace_switching`, `SmoothSwitching`):** Any `C^∞` diffeomorphism `S` preserving a smooth positive density `ν` on a compact `d`-manifold (with or without boundary, using `global_halfspace_collar` near `∂M`) satisfies a quantitative past–future *switching* property at dyadic scales $n = 2^k$: partitioning `M` into at most $\exp(C B_k n)$ cells ($\sum_k B_k^{16} < \infty$), independent points $x, y$ in the same cell admit a point $z$ whose future shadows $x$ and whose past shadows $y$, with $z$'s law bounded by $2\nu$.
2. **Symbolic/Hierarchical Counterexample (`WordHierarchy`, `Extension`, `wordMeasurableEquiv`, `PairUpper.integral_upper`):** The system `Extension` over `ZMod (WordParameters.length 40000 i)` builds a hierarchical word shift with prescribed nondegenerate bilinear constraints (`B : LinearMap.BilinForm (ZMod 2) V`) across past/future segments (`PairLaw.law μ P`).
3. **Contradiction (`no_switching`):** Any conull measurable conjugacy `ConullConjugate` transfers `SmoothSwitching` to `(Extension, μ, T)`, forcing past–future independence within small entropy-budgeted cells—which contradicts `integral_upper` (`≤ 31/50`) vs. `integral_success_lower` (`19/20 * 24/25`), ruling out every finite dimension `d` simultaneously.

### 2.3 Integration Hooks into Becoming

- **`P1` (`FiberSplit`, `Quotient Blindness`) & `FinitePrefixFirewall`:**
  In `P1`, scalar or coarse summary invariants (`FiniteKSEntropy` / `h_μ(T) = 0`) collapse structurally incompatible systems into the same equivalence class. Family 152 proves an analytic **realization obstruction**: matching a coarse numerical invariant (finite/zero KS entropy, necessary by Ruelle's inequality) does *not* guarantee realizability on *any* finite-dimensional smooth positive-volume manifold. Even a measurable bijection modulo null sets cannot erase the multi-scale past–future coupling barrier (`SmoothSwitching` fails).
- **`Transition-Gluing Split` & `Irreducible Carrier Razor` (`LIVING-LENSES.md`):**
  Smooth manifolds glue past and future across local neighborhoods (charts + positive density collars, giving `SmoothSwitching`), whereas `Extension`'s hierarchical cocycle imposes a **global transition-gluing obstruction** between past and future segments that cannot be pasted into any finite-dimensional chart atlas without breaking density preservation. This directly mirrors our `Transition-Gluing Split` insight: local chart-level smoothness imposes hidden gluing constraints (`SmoothSwitching`) that discrete/infinite-hierarchy symbolic carriers can violate even at finite (or zero) entropy.
- **`P4` (`OpenOntology` / dimension lift):**
  No *single* finite manifold dimension `d` suffices (`¬ HasSmoothPositiveVolumeModel μ T` quantifies over `∀ d : ℕ`); infinite-dimensional / hierarchical phase spaces (`Extension`) cannot be losslessly embedded into finite-dimensional smooth state carriers.

---

## 3. Family 363 — Nonuniqueness with Local Conservation for the Hard-Sphere Boltzmann Equation

- **Local files:** [`family-363/363.md`](family-363/363.md), [`BoltzmannNonuniqueness.lean`](family-363/ComparatorChallenges/BoltzmannNonuniqueness.lean), [`BoltzmannNonuniqueness.json`](family-363/ComparatorChallenges/BoltzmannNonuniqueness.json), [`Main.lean`](family-363/OAI/MathematicalPhysics/Boltzmann/Main.lean)
- **Accompanying Preprints:**
  - *Nonuniqueness for the periodic hard-sphere Boltzmann equation* (Sept 23, 2026) — **matched by Lean formalization**
  - *Nonuniqueness with local conservation for the hard-sphere Boltzmann equation* (Oct 5, 2026) — **preprint-only local-conservation upgrade**

### 3.1 Exact Lean Theorem Statement & Scope Gap

In [`BoltzmannNonuniqueness.lean`](family-363/ComparatorChallenges/BoltzmannNonuniqueness.lean), `AdmissibleGlobal f₀ F` requires: finite-entropy datum `FiniteEntropyDatum f₀` (`f₀ ≥ 0`, integrable `f (1 + ‖v‖² + |log f|)`), renormalized Boltzmann equation for all `Renormalization` functions `β`, exact **local mass** conservation (`local_mass`), **total momentum** conservation (`momentum_conservation`), **global energy** inequality (`energy F t ≤ energy f₀`), **entropy-dissipation** inequality (`ofReal (relativeEntropy (F t)) + ∫⁻ entropyDissipation (F s) ≤ ofReal (relativeEntropy f₀)`), plus `collision_fibers` / `gain_integrable` / `loss_integrable` finiteness guards preventing silent Bochner-integral zeroing. `StrongEarly T F` additionally enforces strong $L^1$ continuity and integrable gain/loss on $[0, T]$. Theorem `OAI.BoltzmannNonuniqueness.nonuniqueness` proves:

```lean
theorem nonuniqueness :
    ∃ f₀ : Density, BoundedVelocitySupport f₀ ∧
      ∃ (F G : Evolution) (T : ℝ), AdmissibleGlobal f₀ F ∧ AdmissibleGlobal f₀ G ∧
        StrongEarly T F ∧ StrongEarly T G ∧
        ∃ t ∈ Set.Icc 0 T, ¬(F t =ᵐ[MeasureTheory.volume] G t)
```

**Scope gap (Lean vs. Preprint):** As noted in [`363.md`](family-363/363.md), the Lean theorem guarantees local mass conservation, total momentum conservation, and global energy/entropy-dissipation inequalities. The Oct 5 preprint (*Nonuniqueness with local conservation*) strengthens this to **exact local conservation of all five collision invariants** (mass, momentum, and kinetic energy locally in spacetime, with polynomial-velocity-weight integrable gain/loss).

### 3.2 Proof Mechanism

From [`BoltzmannNonuniqueness.lean`](family-363/ComparatorChallenges/BoltzmannNonuniqueness.lean), [`UnconditionalMainProof.lean`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/MathematicalPhysics/Boltzmann/UnconditionalMainProof.lean), and the preprints:
1. **Colored Annular Jets & Branching Continuation (`Branching/PeriodicExistenceReduction`, `Compactness/PeriodicExistenceDischarge`):** Construct a single bounded-velocity nonnegative initial datum `f₀` combining a cold background with annular jets along an irrational axis.
2. **Cap Touching vs. Free Core (`nonuniqueness_without_averaging_input`):** By running a finite colored/dilated approximation scheme and passing to convergent global limits along two distinct selection branches (one interacting with a high-velocity "cap" event, one remaining close to the unperturbed core), two genuinely distinct global renormalized entropy solutions `F` and `G` emerge from the same `f₀` (`¬ (F t =ᵐ[volume] G t)`).
3. **Why Entropy Dissipation Fails to Enforce Uniqueness:** Global relative-entropy monotonicity (`H`-theorem inequality) and renormalized balances are *inequality/quotient constraints*—they do not contract the $L^1$ distance between two distinct weak branches when nonlinear gain/loss transfers mass across velocity scales.

### 3.3 Integration Hooks into Becoming

- **`P1` (`agree_refutes_closed_cert`) & `P2` (`DissipativeOpen` ≠ Determinism):**
  In our `OperationalSpace` and `ProbabilityCore` layers, contraction of TV/trace distance and `KL-DPI` hold for *linear* Markov / quantum channels, and `DissipativeOpen` bounds storage along trajectories satisfying a component's supply-draw balance. Family 363 gives a sharp **nonlinear PDE counterexample**: even when two trajectories share identical initial state `f₀`, satisfy exact conservation laws, and obey the `KL`/relative-entropy dissipation inequality (`entropy_inequality`), **the dynamics is not deterministic / contractive** (`F t ≠ G t`). Thus, `DissipativeOpen` invariants constrain admissibility (`Guard`), not uniqueness of trajectories.
- **`Finite Unstabilized Irreversibility` & `Transition-Gluing Split` concepts:**
  In `AdmissibleGlobal`, notice the explicit comment in `BoltzmannNonuniqueness.lean` L156–157: *"These finiteness conditions prevent the real Bochner integrals defining `gain` and `loss` from silently taking the value zero at divergent collision fibers."* Even with genuine integrability and entropy dissipation enforced, weak solution gluing across scale limits bifurcates (`F ≠ G`). This reinforces `验 ⊭`: passing conserved-quantity checks and entropy inequalities on finite trajectories never certifies unique or stable future continuation.

---

## 4. Family 222 — Perceptron Free Energies and Microscopic Jamming Exponents

- **Local files:** [`family-222/222.md`](family-222/222.md), [`IsingFiniteness.lean`](family-222/ComparatorChallenges/IsingFiniteness.lean), [`IsingFiniteness.json`](family-222/ComparatorChallenges/IsingFiniteness.json), [`PerceptronFreeEnergy.lean`](family-222/ComparatorChallenges/PerceptronFreeEnergy.lean), [`PerceptronFreeEnergy.json`](family-222/ComparatorChallenges/PerceptronFreeEnergy.json), [`SphericalField.lean`](family-222/ComparatorChallenges/SphericalField.lean), [`SphericalField.json`](family-222/ComparatorChallenges/SphericalField.json), and solution files [`VariationalFiniteness.lean`](family-222/OAI/Probability/IsingPerceptron/VariationalFiniteness.lean), [`Perceptron/Main.lean`](family-222/OAI/Probability/Perceptron/Main.lean), [`SphericalField/Main.lean`](family-222/OAI/Probability/SphericalField/Main.lean).
- **Accompanying Preprints:**
  - *The free energy of the Ising random perceptron* (Sept 24, 2026) — **partial Lean support** (`IsingFiniteness`)
  - *The free energy of the spherical random perceptron* (Sept 24, 2026) — **matched by Lean formalization** (`PerceptronFreeEnergy`, `SphericalField`)
  - *Microscopic jamming in the negative spherical perceptron* (Sept 24, 2026) — **preprint-only** (not in Lean comparator links)

### 4.1 Exact Lean Theorem Statements & Scope Gap

1. **Ising Perceptron Variational Finiteness ([`IsingFiniteness.lean`](family-222/ComparatorChallenges/IsingFiniteness.lean)):**
   Defines `variationalValue α f := ⨅ q : OverlapPath, (α * patternFunctional f q : ℝ) + isingEntropy q` via `gaussianTransform` folds over `FieldStep` partitions and proves:
   ```lean
   theorem variationalValue_real_of_continuous {α : ℝ} (hα : 0 ≤ α)
       {f : ℝ → ℝ} (hf : Continuous f) (hbounded : ∃ K : ℝ, ∀ x, |f x| ≤ K) :
       ∃ p : ℝ, variationalValue α f = (p : EReal)
   ```
   *(Scope note: proves finiteness/well-definedness for bounded continuous `f`, NOT convergence of finite-`N` Ising pressure or bounded Borel extension.)*

2. **Spherical Perceptron Limiting Pressure ([`PerceptronFreeEnergy.lean`](family-222/ComparatorChallenges/PerceptronFreeEnergy.lean)):**
   Defines Gaussian pattern fields `patternField g a x := (∑ i, g a i * x i) / √N`, Hamiltonian `∑ a, φ (patternField g a x)` for `M = ⌊α N⌋₊` patterns on `√N S^{N-1}`, and stochastic-control Parisi variational value `variationalValue P α β φ`, proving convergence in expectation and probability:
   ```lean
   theorem main (P : Measure BrownianPath) [IsProbabilityMeasure P]
       (hB : IsBrownianReal brownianEval P)
       (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (φ : ℝ →ᵇ ℝ) :
       ∃ p : ℝ, variationalValue P α β φ = (p : EReal) ∧
         Tendsto (fun N : ℕ => expectedPressure α β φ (N + 1)) atTop (𝓝 p) ∧
         ∀ ε : ℝ, 0 < ε →
           Tendsto (fun N : ℕ => patternLaw α (N + 1)
             {g | ε < |pressure α β φ (N + 1) g - p|}) atTop (𝓝 0)
   ```

3. **Spherical Linear-Field Dual Formula ([`SphericalField.lean`](family-222/ComparatorChallenges/SphericalField.lean)):**
   `OAI.SphericalPerceptron.spherical_linear_field_formula : SphericalLinearFieldFormula` proves uniform convergence on compact monotone parameter sets of `finiteSphericalFieldValue` to the attained dual minimum `finiteSphericalDualValues`, plus stationary-field approximation for monotone overlap quantiles `q ≤ B < 1`.

**Scope gap (Lean vs. Preprint):** The full RSB microscopic jamming theorem (*Microscopic jamming in the negative spherical perceptron*, margin `-1`, quadratic penalty, ordered limits `N → ∞`, `β → ∞`, `α ↓ α_c`, gap/force cumulative laws $G_J(u) = u^{1-\gamma+o(1)}$, $F_J(s) = s^{1+\theta+o(1)}$ with $\gamma = (2+\theta)^{-1}$, $0.4126930 < \gamma < 0.4126934$, $0.4231063 < \theta < 0.4231088$) is **preprint-only** and not part of the three Lean comparator challenges.

### 4.2 Proof Mechanism

1. **Ising Finiteness (`VariationalFiniteness.lean`):** Uses `enrichedMeanPressure_field_add_le` and cumulant-generating bounds (`random_cylinder_cgf_mean_bounds`) to prove `fieldRecursion_nonpos`, yielding `0 ≤ isingEntropy q` (`isingEntropy zeroOverlapPath = 0`) and sandwiching `variationalValue α f` in `[-(α * K), α * K]`.
2. **Spherical Free Energy (`Perceptron/Main.lean`):** Combines Guerra-style interpolation (`Interpolation.ReplicaMeanConst`), Ruelle cascade reweighting (`Cascade.ReweightedMomentComparison`), and Aizenman–Sims–Starr cavity comparison (`Cavity.CavityBoundedContinuous`) with Talagrand/Gaussian concentration (`Perceptron.Concentration`) to equate $\lim_{N\to\infty} \mathbb{E}[\text{pressure}]$ and the stochastic-control Parisi infimum.
3. **Jamming Preprint (unformalized):** Tracks full-RSB overlap quantiles near $1$ as $\beta \to \infty$ and $\alpha \downarrow \alpha_c$, extracting universal power laws invariant under small Gaussian variance mixtures $\frac{1}{2}\mathcal{N}(0,1-\varepsilon)+\frac{1}{2}\mathcal{N}(0,1+\varepsilon)$.

### 4.3 Integration Hooks into Becoming

- **`WM9` · `GrokkingScaling` (`WorldModelLanguage.GrokkingScaling`):**
  Our `GrokkingScaling` (`0` axioms `Init`) models finite-dimensional dictionary/feature capacity (`welch_k_sparse_capacity_wall`: $M > d$ forces positive coherence; `joint_capacity_data_phase_cone`: $(d, f)$ capacity-data phase cone). Family 222 supplies the **exact thermodynamic limit (`N → ∞, M = ⌊α N⌋₊`)** for random linear inequality / perceptron constraints! Specifically:
  - `PerceptronFreeEnergy.main` is the exact infinite-dimensional `L2` counterpart to finite-capacity scaling walls: pattern density `α = M/N` plays the exact role of `M/d` in `GrokkingScaling`, and the SAT/UNSAT jamming threshold `α_c` (preprint) marks where feasible overlap slack hits zero.
  - `IsingPerceptron` vs. `SphericalPerceptron` mirrors discrete binary weights vs. continuous $L^2$-norm weights in neural scaling laws.
- **`P3` (`Overlap-Gap` / Anti-Scalarity) & `Closed-Finite Positive Slack` concepts:**
  Near jamming (`α ↓ α_c`), positive gap slack `δ < h_μ(x) ≤ u` vanishes with power law $u^{1-\gamma}$ while contact forces accumulate as $s^{1+\theta}$, directly illuminating how **zero-slack regimes** (`同`) become singular and shatter into hierarchical RSB clusters (`OverlapPath`, full replica-symmetry breaking) rather than collapsing to a single scalar optimum.

---

## 5. Family 140 — Memory–Sample Lower Bounds for Noiseless Gaussian Regression

- **Local files:** [`family-140/140.md`](family-140/140.md), all 8 `ComparatorChallenges/*.{lean,json}` (`MemoryPrecision`, `NoiselessRegression`, `PosteriorReplicas`, `GaussianFiniteEntropy`, `GaussianInformation`, `ProjectionMoments`, `GaussianReplacement`, `SubsphereCurrent`), and all 8 solution `.lean` files under [`family-140/OAI/Probability/`](family-140/OAI/Probability/).
- **Accompanying Preprints:** 6 papers (Sept 27, 2026): *Memory and precision in noiseless Gaussian regression*; *Posterior replicas and conditional information in Gaussian regression*; *Localization costs and information growth for exact Gaussian observations*; *Projection moments, positive cap domination, and Riesz estimates on the sphere*; *Replacing Gaussian observations in memory-constrained inference*; *Subsphere methods for memory–sample lower bounds in noiseless Gaussian regression*.

### 5.1 Exact Lean Theorem Statements

Family 140 has the **most complete Lean formalization coverage** among the five families—8 independent comparator challenges prove the main memory–sample lower bound from multiple complementary proof engines:

1. **Headline Streaming Lower Bound ([`NoiselessRegression.lean`](family-140/ComparatorChallenges/NoiselessRegression.lean), [`GaussianRegression/Main.lean`](family-140/OAI/Probability/GaussianRegression/Main.lean)):**
   Models a randomized one-pass learner `Learner d M T Ω` with `State M := Fin (2 ^ M)` persistent bits (`M` bits of memory), adaptive early stopping `RunStatus M`, independent shared seed `(Ω, ρ)`, and exact noiseless observations `(row, ⟪row, s.val⟫)` where `row ~ stdGaussian (Vector d)`. Theorem `OAI.NoiselessRegression.main` proves both `SubquadraticMemory` (`M(d) = o(d²)`, universal constant `c > 0`, works for uniform sphere prior OR every fixed `s`) and `FixedQuadraticMemory` (`M ≤ A₀ d²`, constant `c(A₀) > 0`):
   ```lean
   def FixedQuadraticMemory : Prop :=
     ∀ A₀ : ℝ, 0 < A₀ → ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ,
       ∀ d : ℕ, d₀ ≤ d → ∀ M T : ℕ, (M : ℝ) ≤ A₀ * (d : ℝ) ^ 2 →
       ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10 →
       ∀ (Ω : Type u) [MeasurableSpace Ω] (ρ : Measure Ω), IsProbabilityMeasure ρ →
       ∀ L : Ω → Learner d M T Ω, L.Admissible ρ →
       ((2 : ℕ) / (3 : ℕ) : ℝ≥0∞) ≤ L.uniformSuccess ρ ε →
       c * (d : ℝ) * Real.log (1 / ε) ≤ (T : ℝ)

   theorem main : SubquadraticMemory.{u} ∧ FixedQuadraticMemory.{u}
   ```
   *(Scope note: formalized at success threshold `2/3` and `d ≥ 32`; the `3/5` variant and `d = 2` auxiliary reduction are noted in `140.md` as outside this selection.)*

2. **Supporting & Alternative Lower-Bound Engines (7 companion comparators):**
   - [`MemoryPrecision.lean`](family-140/ComparatorChallenges/MemoryPrecision.lean) (`OAI.MemoryPrecision.main`): Inverse Gram moments (`AmbientGramStatement`), exact projection densities (`FiniteDensityStatement`, `PointwiseDensityStatement`), sphere- and cube-prior block bounds yielding `c * d * log (1/ε) ≤ T` for `M ≤ d²` and explicit exponential-in-`M/d²` decay for `UniformSphere d`.
   - [`PosteriorReplicas.lean`](family-140/ComparatorChallenges/PosteriorReplicas.lean) (`OAI.PosteriorReplicas.source_main`): `EqualLabelMeasureIdentity` and conditional mutual information bounds via posterior replicas across Gaussian, distance, Haar, synthetic, and incidence couplings, reproving `KernelSubquadraticMemory`.
   - [`GaussianFiniteEntropy.lean`](family-140/ComparatorChallenges/GaussianFiniteEntropy.lean) (`OAI.RepeatedLocalization.FiniteEntropy.finite_expected_regularization`): Almost-sure termination and expected KL/depth budget (`∫ attempts ≤ 2(1 + ∫ depth)` and remaining KL + `(log 2 / 4) n ∫ depth ≤ initial KL + 2/e`) for cell-regularization on `{0,1}`-cube coordinates.
   - [`GaussianInformation.lean`](family-140/ComparatorChallenges/GaussianInformation.lean): `repeated_localization`, `inverse_volume_without_support`, `kernel_coercivity` (`(1/2) KL - C d ≤ Phi ν`), and `actual_row_drift` (`averagePhi (outgoingLaw μ rule) ≤ averagePhi μ + C d` whenever `log N ≤ d²`).
   - [`ProjectionMoments.lean`](family-140/ComparatorChallenges/ProjectionMoments.lean) (`OAI.ProjectionMoments.main`): Integrated frame/sphere moments, `PositiveCapDomination`, Riesz offset density bounds, and `CapFixedStoppingCost` / `CapTotalStoppingCost`.
   - [`GaussianReplacement.lean`](family-140/ComparatorChallenges/GaussianReplacement.lean): 11 theorems (`mixedMomentMain` through `fiberBlockMain`) proving `O(d)` block information increase when replacing fresh Gaussian rows with memory-coupled rows, plus exact two-point fiber identity `fiberTwoPointLeft d k = fiberTwoPointRight d k` for `1 ≤ k < d - 1`.
   - [`SubsphereCurrent.lean`](family-140/ComparatorChallenges/SubsphereCurrent.lean) (`OAI.SubsphereCurrent.full_current_main_scope`): Radius-weighted, affine-test (`AllAffineFullEstimate`), fixed-dimension (`DimensionEstimate`), and vector-valued beta-mixture (`MixtureEstimate`) bounds giving the explicit `2⁻¹⁶ d log₂(1/ε)` lower bound.

### 5.2 Proof Mechanism

Across all variants, the core insight is **information bottlenecks on observation fibers**:
1. **Why exact inner products don't break finite memory:** Although $d$ stored noiseless inner products determine $s \in S^{d-1}$ almost surely, storing $d$ real vectors to precision $\varepsilon$ requires $\Theta(d^2 \log(1/\varepsilon))$ bits. A learner limited to $M \le A d^2$ persistent bits between passes can retain at most $O(A d)$ bits per coordinate—insufficient to triangulate $s$ in one pass without reading blocks of $\Theta(d)$ rows at a time.
2. **KL / Potential Drift per $\Theta(d)$-Row Block (`KernelPotential`, `GaussianInformation`, `PosteriorReplicas`):** Splitting $T$ samples into blocks of $k = \Theta(d)$ rows, the learner's memory state $W \in \text{Fin}(2^M)$ can inject at most $H(W) \le M \log 2 \le A d^2$ bits, while each block of $k$ fresh Gaussian projections increases the coercive KL-potential `averagePhi` (or conditional mutual information given posterior replicas) by at most $O(d + M/d) = O_A(d)$ bits. Since locating a cap of angular radius $\varepsilon$ on $S^{d-1}$ requires $\Omega(d \log(1/\varepsilon))$ nats of information, the learner needs $\Omega_A(\log(1/\varepsilon))$ blocks, i.e., $T \ge c_A d \log(1/\varepsilon)$.

### 5.3 Integration Hooks into Becoming

- **`P1` (`FiberSplit`, `FinitePrefixFirewall`, `merged_reads_alike`) — Quantitative Continuous Generalization:**
  Our `FinitePrefixFirewall` (`0`-axiom) proves *qualitative* impossibility: if two histories agree on a finite prefix/memory state `q s₁ = q s₂` and split on a tail property, no `q`-factored estimator can be right on both (`prefix_split_not_both_right`). Family 140 provides the **quantitative high-dimensional continuous geometry** behind `P1` memory blindness: even when each observation `(row, ⟪row, s⟫)` is noiseless and exact, a finite-bit state `State M` (`2^M` cells) creates non-trivial posterior fibers (`fiberTwoPointLeft`, `sphericalFiberKernel`) whose conditional residual entropy shrinks by at most $O_A(d)$ per $\Theta(d)$-sample block, forcing $\Omega_A(d \log(1/\varepsilon))$ samples.
- **`P2` (`DissipativeOpen` / `ProbabilityCore` KL-DPI) & `WM9` (`GrokkingScaling`):**
  Notice the exact structural isomorphism between `KernelPotential.actual_row_drift` (`averagePhi (outgoingLaw μ rule) ≤ averagePhi μ + C d`, with `Phi ν = klDiv ν (sphereProbability d) - B ν`) and `Becoming.Kernel.DissipativeOpen.DiscreteDissipative` (`storage x' + outRate ≤ storage x + inRate`)! Here `averagePhi` acts as the **information storage potential** and `C * d` per block is the bounded **inRate** (`inRate` per $d$-row block). Integrating `nat_stretch_balance` / `OrderedScale` over $T / \Theta(d)$ blocks yields the lower bound on `T` required to reach the $\varepsilon$-cap target storage (`~ d log(1/ε)`).
  In `WM9` (`GrokkingScaling`), `welch_k_sparse_capacity_wall` and `joint_capacity_data_phase_cone` already track how finite embedding dimension `d` limits simultaneous feature recovery (`M > d`) and how data fraction `f` flips memorization vs. generalization. Family 140 adds the orthogonal **streaming memory-bit axis (`M ≤ A d²` bits vs. sample horizon `T`)**: finite persistent state forces a multiplicative trade-off between bit-memory capacity and sample horizon even without label noise!

---

## 6. Concrete Next Steps & Admission-Gate Check (`LIVING-LENSES.md` §5)

Applying our `Three-Question Admission Gate` (`LIVING-LENSES.md` §5) before adding any new Lean wrapper package:
- **Do NOT wrap** `openai/math` as a new Lean dependency in our repo (their packages use `Mathlib` + Lean `v4.34.1` experimental `module`/`public import` syntax with `enable_nanoda: false`, whereas our `Becoming.Kernel.*` spine is `0`-axiom `Init`-only on `v4.30.0-rc2`).
- **Highest-value local integration targets (for `AFP1` synthesis & future `OperationalSpace` / `WM` work):**
  1. **Information-Storage Potential Hook (`Family 140` → `P1/P2` / `ProbabilityCore`):** Mirror `KernelPotential.actual_row_drift` (`averagePhi` drift ≤ `C * d` per block) as a concrete continuous-measure instance of `DiscreteDissipative` / `OrderedScale` lower-bounding time-to-precision under finite-bit `State M` quotients.
  2. **Weakly Reversible Cyclic Polytope Hook (`Family 149` → `P2` `Viability`):** Cite `Problem326.compact_convex_invariant_polytope` as an external `Mathlib` witness of `Viability.Certificate` on unbounded conserved spaces (`ε ≤ x t i ≤ ε⁻¹`), while explicitly flagging that classwise uniform permanence remains preprint-only in this commit.
  3. **Negative Realization & Nonuniqueness Boundary Witnesses (`Families 152 & 363` → `P1`, `Transition-Gluing Split`, `验 ⊭`):** Register Family 152 (smooth switching obstruction despite finite/zero KS entropy) and Family 363 (Boltzmann nonuniqueness despite entropy dissipation & local mass conservation) as sharp `Mathlib`-level refutations of "low-entropy ⇒ smooth realizability" and "entropy inequality ⇒ trajectory uniqueness".
  4. **Thermodynamic Perceptron Bridge (`Family 222` → `WM9` `GrokkingScaling`):** Link `SphericalPerceptronFreeEnergy.main` (`α = M/N`) as the infinite-$N$ continuous counterpart to `GrokkingScaling`'s finite-$d$ Welch capacity wall, keeping the microscopic jamming exponents $(\gamma, \theta)$ clearly marked as unformalized preprint results.
