# Universal Process Kernel, Periodic Table, and Cross-Layer Paper Attack (Revised Phase B)

> **Status:** AI-written architectural audit and paper attack (27 November 2026), revised after independent cross-model critiques from Codex Astra (`01a21a92-d7b3-7552-bf45-71782ff82e36`) and Claude Opus (`read-only-review-of-phase-starry-frog.md`). Every P0/P1/P2 finding is resolved below before authoring `UniversalKernel/*.lean` or modifying `Becoming/Frame.lean`.

## 1. Cross-Layer Inventory (Verified Live Codebase)

| Layer | Representative Live Modules | Core Structures | Key Proved Results |
| :--- | :--- | :--- | :--- |
| **`L0`/`L1` Init-only Relational Core** (`0` axioms) | `Becoming.Frame`, `Becoming.Viability`, `Becoming.RelSpan`, `Becoming.OplaxHistory`, `Becoming.OpenComposition`, `Becoming.PacedStock`, `Becoming.SeamLoop`, `Becoming.MasterSpine`, `Becoming.EndogenousDetectionRace` | `Process S A`, `Frame.Respects`, `Viability.Kernel`, `Viability.Certificate`, `RelSpan.OplaxHistory`, `OpenComposition.OpenComponent`, `SeamLoop.MonitorControlledPlant` | `SeamLoop.agree_refutes_factorizing_cert`, `OplaxHistory.FiberViabilitySplit`, `OpenComposition.widen_interface_heals_blindness` (explicit `6,8,3` Nat witness), `PacedStock.pace_margin_feasibility_window`, `MasterSpine.masterSpine_cannot_entail_unrestricted`, `SeamLoop.seamLoop_metaethical_firewall` |
| **`L2` Classical Stochastic & Metric Margin** | `FiniteProbKrylov`, `ObservationalFidelity`, `Becoming.AlignmentReals`, `QuantitativeTransfer` | `FinDist U`, `FinKernel X Y`, `MetricLaxSim P R π σ`, `gaussianAliasedLaw`, `judgeScore`, `poolMean`, `augmentedPanelVar` | `tvDist_pushforward_le`, `coarsening_tv_mono`, `macro_refinement_tv_mono`, `zero_tv_does_not_prevent_fiber_viability_split`, `tvDist_pushKernel_dobrushin`, `tvDist_pushKernel_iter_bound`, `kernel_contraction_tube_via_metricLaxSim`, `metric_laxSim_contraction_tube`, `youdenJ_le_tvDist`, `sequential_gaussian_lag_sample_wall` |
| **`L3` Quantum Operator Algebra** | `QuantumOperatorBase`, `IncompatibleObservables`, `BellBlindness`, `SubalgebraBoundary`, `PetzRecovery`, `QuantumCommutativeBridge` | `DensityState n`, `KrausChannel ι m n`, `localSubalgebra`, `commutantSubalgebra`, `centerAlgebra`, `petzChannel` | `traceDist_data_processing`, `pauli_xz_no_joint_povm`, `luders_nondisturb_iff_commute`, `bell_local_marginals_blind_and_global_orthogonal`, `bell_chsh_eq_two_sqrt_two`, `lhv_chsh_le_two`, `separable_chsh_le_two_of_contraction`, `typeI_center_eq_span_centralProj`, `commutant_drain_blind_to_local`, `widening_subalgebra_heals_blindness`, `barnum_knill_petz_bound`, `diagState_traceDist_eq_tvDist`, `petz_specializes_to_bayes` |

---

## 2. Two-Part Downward Core Architecture (`Tier 0a` + `Tier 0b`)

Cross-model review established that putting `Prop`-only quotient laws inside a Mathlib `ℝ` package *above* `Becoming` creates a twin *beside* `SeamLoop` rather than *below* it (violating Board Rule 9). We therefore split `Tier 0` strictly by dependency axis:

### Tier 0a — Init-Only Relational Quotient Kernel (`Becoming.Frame`, 0 axioms, BELOW `L1`/`L2`/`L3`)
Lives inside `Becoming.Frame` (part of `BecomingKernel`, zero Mathlib dependencies):
1. `Frame.Respects (Agree : U → U → Prop) (P : U → Prop) : Prop := ∀ x y, Agree x y → P x → P y`
2. `Frame.factorizing_cert_iff_respects`: for general equivalence-free `Agree`, there exists a cert `C` respecting `Agree` and agreeing pointwise with `PropU` iff `Respects Agree PropU` (or for symmetric/general `Agree`, backward direction constructs `C := PropU` directly whenever `Respects Agree PropU` and forward extracts `Respects Agree PropU` from pointwise equality + `Respects Agree C`).
3. `Frame.agree_refutes_factorizing_cert`: general quotient-blindness theorem (`Agree u₁ u₂ → PropU u₁ → ¬ PropU u₂ → ∀ cert, Respects Agree cert → ¬ (cert u₁ ↔ PropU u₁ ∧ cert u₂ ↔ PropU u₂)` — matching `SeamLoop.agree_refutes_factorizing_cert`'s exact public signature).
4. `Frame.widening_heals_iff`: given any refined agreement `AgreeWide` with `∀ x y, AgreeWide x y → AgreeCoarse x y`, a refined factorizing certificate exists iff `Respects AgreeWide PropU`; conversely, a split `u₁, u₂` is healed by `AgreeWide` iff `¬ AgreeWide u₁ u₂` (a concrete witness showing refinement alone is insufficient when `AgreeWide = AgreeCoarse`).
5. `Frame.singleProcess {S : Type u} (A : Type v) (a b : S) : Process S A := ⟨fun s _ t => s = a ∧ t = b⟩`.
   - `Becoming.Witnesses.single` delegates to `Frame.singleProcess` (`rfl`).
   - `Becoming.Viability.Leaves.process` calls `singleProcess Unit true false`, removing `import Becoming.Witnesses` from `Becoming/Viability.lean` and detaching `Becoming.World` + `Becoming.Witnesses` from `L0-kernel` (`BecomingKernel`: `13 -> 11` modules) while preserving the exact `proof_uses` edge!
   - `Becoming.SeamLoop.agree_refutes_factorizing_cert` is refactored to call `Frame.agree_refutes_factorizing_cert` directly (preserving signature & downstream callers).

### Tier 0b — Substrate-Independent Channel & Metric Geometry (`UniversalKernel` Mathlib package)
All declarations use explicit `structure` / `def` / `theorem` / named `instance` (zero `class`, `lemma`, `private`, `opaque`, `sorry`, `admit`, `axiom`, `native_decide`, or `MARKET_WORDS` per `module_checker.py`):

1. **`AdmissibleMap (S : Type u) (T : Type v)`** — Typed operational map `apply : S → T` (supporting carrier-changing maps like `FinDist.pushforward`, `FinDist.pushKernel`, `partialTraceA`, and existential/index-erased `KrausChannel` without requiring fixed index types `ι × ι'`).
2. **`Distinguishability (S : Type u)`** — Pseudometric `(dist : S → S → ℝ)` with `dist_nonneg`, `dist_self`, `dist_symm`, `dist_triangle`.
   - **`DPI (dS : Distinguishability S) (dT : Distinguishability T) (f : AdmissibleMap S T)`**: non-expansive data processing `∀ x y, dT.dist (f.apply x) (f.apply y) ≤ dS.dist x y` (generalizable with explicit coefficient `0 ≤ coeff ≤ 1`). Note: general CPTP `traceDist_data_processing` gives `coeff = 1` (identity channels preserve positive distances).
   - **Important scope note:** Lifting deterministic `L1` types via discrete `{0, 1}` metric (`if x = y then 0 else 1` using decidable equality) yields a *trivial metric embedding* (every deterministic function satisfies `{0, 1}`-DPI unconditionally because `x = y → f x = f y`). Real quantitative DPI content starts at `L2` (`tvDist`) and `L3` (`traceDist`), where finite-kernel `ObservationalFidelity` TV-DPI is derived downward from `QuantumOperatorLayer.traceDist_data_processing` via `diagState_traceDist_eq_tvDist` and `kernelToKraus_applyDensity_diag` (Board Rule 9).
3. **`ContractiveTube (S : Type u)`** — Honest derivation of `Becoming.Viability.Certificate` without circularly assuming it:
   - Given deterministic `step : S → S`, reference orbit/point `ref : S → S`, viability guard `viable : S → Prop`, metric `D : Distinguishability S`, radius `R : ℝ`, contraction factor `0 ≤ α`, slack `0 ≤ ε`, closure inequality `α * R + ε ≤ R`, step bound `∀ s, D.dist (step s) (ref (step s)) ≤ α * D.dist s (ref s) + ε`, and band soundness `∀ s, D.dist s (ref s) ≤ R → viable s`:
   - `tubeInvariant s := D.dist s (ref s) ≤ R` defines a genuine inductive `Becoming.Viability.Certificate (detProcess step) viable tubeInvariant`, certifying eternal viability (`Kernel (detProcess step) viable s`) for every initial state in the tube!
   - Instantiated cleanly across: `L1` (trivial `α = 0, ε = 0, R = 0` deterministic invariant), `L2` (`MetricLaxSim` / `Dobrushin < 1`), and `L3` (strictly contractive depolarizing/replacer CPTP channel `(1 - λ) • ρ + λ • σ₀` with `0 < λ ≤ 1`, distinguishing strict `ContractiveTube` (`coeff < 1`) from non-expansive general `DPI` (`coeff = 1`)).
4. **Genuine `L3` Viability Split + Widening Healing Calling Tier 0a:**
   - Using `SubalgebraBoundary.commutant_drain_blind_to_local` and viability guard `fun ρ => (B * ρ.mat).trace.re = 1`, `UniversalKernel` constructs the two density states (`ρ_safe`, `ρ_drained`) agreeing on all `localSubalgebra` expectations while splitting the guard, and calls **`Frame.agree_refutes_factorizing_cert`** directly to prove no `localSubalgebra`-respecting certificate can decide viability, and **`Frame.widening_heals_iff`** on `widening_subalgebra_heals_blindness` to show widened subalgebra observability restores separation.

### Tier +1 — Four Separate Classical/Commutative Predicates (NO `OR`!)
To prevent separable quantum states (`CHSH ≤ 2`) or fixed-state product couplings from blurring `L1`/`L2` vs `L3`, `PeriodicTable.lean` defines four independent Tier +1 properties:
1. **`JointPOVMCompatible`**: Every pair of bounded measurements on the carrier admits a positive joint POVM recovering both operator marginals. Holds classically (`commuting_observables_joint_dist`); **FAILS** for `pauliX, pauliZ` (`IncompatibleObservables.pauli_xz_no_joint_povm`).
2. **`ProjectiveNonDisturbing`**: Projective measurement of any observable leaves every other observable's statistics undisturbed. Holds for commuting observables; **FAILS** for `pauliZ` measuring `pauliX` (`IncompatibleObservables.luders_nondisturb_iff_commute` & `pauli_luders_disturbs_x`).
3. **`UniversalBellLocality`**: Every bipartite state (not just separable ones) satisfies `|CHSH| ≤ 2`. Holds for all LHV (`BellBlindness.lhv_chsh_le_two`) and all diagonal/classical states (`QuantumCommutativeBridge.diagonal_state_obeys_chsh_two`); **FAILS** for `bellPhiPlus` (`bell_chsh_eq_two_sqrt_two = 2√2 > 2`, `¬ IsSeparable bellPhiPlus`).
4. **`UniversalBroadcastable`**: Every state `s` admits an admissible channel into a composite state recovering both marginals equal to `s` (`FinDist`: `pushforward (fun x => (x, x))` works for all `p : FinDist U`; fails globally for non-commuting pairs in `L3`, cleanly linked to no-joint-POVM/non-commuting obstruction).

### Standalone Metaethical Firewall (`not_entails`)
Not a 3-layer row with fake vacuous `L2`/`L3` instances: instead one standalone theorem in `UniversalLaws.lean` referencing `Becoming.MasterSpine.masterSpine_cannot_entail_unrestricted` alongside a `MetaethicalFirewallWitness` requiring an inhabited descriptive system state AND an explicit admissible evaluation falsifying the unrestricted obligation (resolving Astra P2 + Opus P1).

---

## 3. Revised 4-Tier Periodic Table

| Law Family | Tier | `L1` (Relational) | `L2` (Stochastic / Real) | `L3` (Quantum Operator) | Witness / Mechanism |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. Quotient Blindness & Widening Iff** (`Agree` + split refutes factorizing cert; widening heals iff it breaks `Agree'`) | **Tier 0a (Init-Only Universal)** | **Holds** (`Frame.agree_refutes_factorizing_cert`, `SeamLoop`, `OplaxHistory.FiberViabilitySplit`) | **Holds** (`zero_tv_does_not_prevent_fiber_viability_split`) | **Holds** (`commutant_drain_blind_to_local` + `(B*ρ).trace.re = 1` guard calling `Frame`) | Any quotient hiding a guard-relevant fiber defeats every monitor factoring through that quotient |
| **2. Typed Non-Expansive Data Processing (`DPI`, `coeff ≤ 1`)** | **Tier 0b (Metric Universal)** | **Trivial embedding only** (`{0,1}` discrete metric non-expansive on deterministic maps; no real `L1` metric content) | **Holds** (`tvDist_pushKernel_le` derived downward from quantum `traceDist_data_processing`) | **Holds** (`traceDist_data_processing`, `chi2_data_processing`) | Admissible stochastic/CPTP channels cannot create distinguishability |
| **3. Contractive Tube → Inductive Viability Certificate** (`0 ≤ α < 1`, `αR + ε ≤ R`) | **Tier 0b (Contractive Subclass)** | **Trivial invariant** (`α = 0, R = 0` exact orbit) | **Holds** (strict `MetricLaxSim`, Dobrushin `< 1`) | **Holds for strictly contractive CPTP channels** (e.g. depolarizing `(1-λ)ρ + λσ₀`; fails for unitary/identity `α = 1`) | Contraction into a safe band constructively builds `Becoming.Viability.Certificate` without assuming it |
| **4. Joint POVM Compatibility** (positive joint POVM with prescribed operator marginals) | **Tier +1 (Classical/Commutative)** | **Holds** | **Holds** (`commuting_observables_joint_dist`) | **FAILS** (`pauli_xz_no_joint_povm`) | Non-commuting observables `[X, Z] ≠ 0` have no common measurement table |
| **5. Projective Non-Disturbance** (`luders` preserves commuting expectations) | **Tier +1 (Classical/Commutative)** | **Holds** | **Holds** | **FAILS** (`pauli_luders_disturbs_x`, `luders_nondisturb_iff_commute`) | Measurement of incompatible quantum observables necessarily disturbs |
| **6. Universal Bell-CHSH ≤ 2 & Universal Broadcasting** | **Tier +1 (Classical/Commutative)** | **Holds** | **Holds** (`lhv_chsh_le_two`, `diagonal_state_obeys_chsh_two`, `pushforward (x ↦ (x,x))`) | **FAILS** (`bell_chsh_eq_two_sqrt_two`, `bell_not_separable`) | Entanglement violates all local hidden-variable & diagonal bounds (`2√2 > 2`) |
| **7. Endogenous Center `Z(A) = A ∩ A'` vs Fixed Ports** | **Tier +1 Boundary** | **Exogenous ports** (`OpenComposition.OpenComponent`) | **Fixed partition** | **Endogenous center** (`typeI_center_eq_span_centralProj`; reduces to `L1` iff `n_α = 1`: `commutative_subalgebra_induced_openComponent`) | Non-commutative boundaries carry edge modes inside `Z(A)` |
| **8. Quantitative Slack, Dobrushin Iterates, Petz `χ²`, Gaussian/Youden Walls** | **Tier +2 (Metric Margin)** | Requires real lift | **Holds** (`tvDist_pushKernel_iter_bound`, `youdenJ_le_tvDist`, `augmentedPanelVar_ge_anchor_gap_sq`) | **Holds** (`barnum_knill_petz_bound`, `petz_specializes_to_bayes`) | Exact quantitative rates require inner products, TV/trace norms, or variance splits |
| **9. Paced Drawdown, Inertia & Cadence Lag Walls** | **Tier +3 (Dynamic Interface)** | `Nat` cadence (`PacedStock.pace_margin_feasibility_window`) | `ℝ` inertia & sample-vs-lag (`inertia_lag_headroom_penalty`, `sequential_gaussian_lag_sample_wall`) | Rate-dependent open-system CPTP semigroup dynamics | Depends on explicit rate ratios `H₁, Y, α, L, T` |

**Standalone Firewall (outside Tier table):** `MasterSpine.masterSpine_cannot_entail_unrestricted` + `Becoming.ReadsOnlyDynamics.not_entails` + `MetaethicalFirewallWitness` (descriptive/viability facts + inhabited state do not entail unrestricted oughts).

---

## 4. Rule-2-Compliant Cross-Language Public Map (Five Domains)

Every mapping below is an **empirical recognition (`Rule 2`)**, NEVER proved by Lean. For each domain we state: `(a) Formal Premises P`, `(b) Lean Theorem T if P holds`, and `(c) Empirical Falsifier (what would count against P holding)`:

1. **AI Alignment Oversight (`L1`/`L2` + `L3` extension):**
   - *Premises:* Deployed system + reserve behaves like `(S, read, viable)` where the monitor predicate `cert` factors strictly through readout `Agree s₁ s₂` (`Respects Agree cert`) and two states share `Agree` while splitting `viable`.
   - *Theorem:* `Frame.agree_refutes_factorizing_cert` — no `Agree`-respecting monitor can match `viable` on both states; widening to `AgreeWide` heals this iff `Respects AgreeWide viable`. (A monitor reading outside `Agree` escapes the premise.)
   - *Counted against:* Measured monitors already capture all substrate-relevant state (`Respects Agree viable` holds empirically), or runtime traces fail independent stationarity/aliasing assumptions.
2. **Cybernetics & Control Regulation:**
   - *Premises:* Plant + reserve dynamics admits deterministic step + contractive metric `(α < 1, ε ≥ 0)` keeping states inside safe radius `R` around invariant `ref`.
   - *Theorem:* `ContractiveTube.toViabilityCertificate` — trajectories starting in `tube` stay eternally inside `viable`. Conversely, if unobserved flows share sensor `Agree` while splitting `viable`, `Frame.agree_refutes_factorizing_cert` blocks output-only certification (note: this is an observational quotient obstruction, NOT a claim of impossibility of closed-loop stabilization under full state access).
   - *Counted against:* Contraction rate `α ≥ 1` in real plant dynamics, excursion bursts exceeding `ε`, or sensors refining across the split.
3. **Statistical Inference & Information Geometry (`L2`/`L3`):**
   - *Premises:* Data-generating and processing pipeline obeys Markov (`FinKernel`) or CPTP (`KrausChannel`) admissibility under `tvDist`/`traceDist`.
   - *Theorem:* `DPI` (`tvDist_pushKernel_le` derived from `traceDist_data_processing`) — post-processing cannot increase distinguishability; `barnum_knill_petz_bound` / `classical_bayes_petz_recovery_bound` bounds recovery error by fidelity loss. Under non-commuting observables, `pauli_xz_no_joint_povm` blocks single-table joint estimation.
   - *Counted against:* Non-CPTP / non-Markovian adversarial adaptive reuse of sample outcomes, or correlated sampling violating `FinKernel`.
4. **Institutional & Ecological Commons Governance (`L1`/`L2`):**
   - *Premises:* Shared regenerative stock + users meet `PacedStock` bounded net-draw hypotheses OR institutional KPIs satisfy `Agree` while missing critical reserve depletion `viable`.
   - *Theorem:* If KPIs factorize identically across healthy vs reserve-depleted trajectories, `Frame.agree_refutes_factorizing_cert` shows KPI-only auditing cannot distinguish viable from depleting courses; `PacedStock` bounds the recovery buffer iff fixed draw/recovery rates hold.
   - *Counted against:* Accounting actually tracks reserve health, or human/institutional feedback dynamically alters rates before threshold breach.
5. **Daoist / Classical Process Readings (`生生` / `道可道`) — Explicitly Human/AI Reading (`Rule 1`), Not Proved Equivalence:**
   - *Reading:* We read classical insights ("what can be named is not the whole process", continuous renewal vs frozen form) alongside `Frame.agree_refutes_factorizing_cert` (any fixed finite quotient leaves residual viability splits possible) and `Becoming.ReadsOnlyDynamics.not_entails` / `MasterSpine.masterSpine_cannot_entail_unrestricted` (no finite model turns descriptive viability into an absolute unchallengeable ought).
   - *Rule 1/2 Guard:* This cross-tradition parallel is a **reading**, not a theorem; philosophy neither substitutes for Lean proofs nor escapes failure tests.
