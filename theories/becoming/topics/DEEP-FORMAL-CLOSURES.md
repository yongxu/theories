# Deep Formal Closures: Item 6, Item 7, `freeTailRule`, and `08-METHOD.md §8` Classical Benchmarks (`DFC1`)

[Formal Kernel](../KERNEL.md) · [08-METHOD §8](../chapters/08-METHOD.md#known-results) · [Open Items](../chapters/08-METHOD.md#open-items-ranked) · [Tests Ledger](../../../TESTS.md) · **English** · [中文](DEEP-FORMAL-CLOSURES.zh.md)

*Row `DFC1`, 8 December 2026 (`Seeing the Way` `见道`: `理 ⊢ · 验 ⊭ · 独 ⊭`).*
*Verification status: **All 8 Lean packages (`1` `Init`-only `0`-axiom package + `7` Mathlib periphery packages) machine-verified under Lean `v4.30.0-rc2` (`0` warnings, `0` custom axioms, all `--with-tampers` suites passed); Wave 1 landed on `main` (`HC-TRAIN-176`), Wave 2 verified on `antigravity/dfc1-wave2-20261208`.***

> **Worktree & hotspot isolation note:** Per Rule 6 and Rule 7, all DFC1 work is executed strictly locally on branch `theories-fork-20261208-1757-03bd62de` with zero network pushes, zero paid compute, and zero edits to `HOTSPOT_GENERATED` files, core `Becoming/`, `CausalFlowPhysics/`, `lakefile.toml`, `periphery-manifest.json`, `living-lenses.json`, or `08-METHOD.md` (deferred to the merge-train / `HC1` landing).

---

## 1. Scope, Epistemic Architecture & Non-Entailment Boundaries

[`08-METHOD.md`](../chapters/08-METHOD.md#open-items-ranked) and [Ren's 8 December prompt](../../../sources/15-codex-theory-conversations/2026-12-08-dfc1-deep-formal-closures.md) identified the remaining deep formal gaps separating the core account from classical mathematical and scientific benchmarks:

1. **Item 6 (Thermodynamic energy-loss floor beyond quasi-static Landauer erasure):** deriving strictly positive physical dissipation floors from finite-time dynamics and finite thermal baths, while proving why quasi-static limits vanish.
2. **Item 7 (`SLB3` deep nonconvex implicit bias):** moving beyond linear/diagonal models to general `L`-homogeneous deep networks (Lyu–Li KKT directional margin monotonicity), deep linear matrix balance/rank separation, manifold-Hessian trace flatness drift, and the uncoupled OOD `FiberSplit` wall.
3. **`freeTailRule` beyond finite lists & Dedekind-infinite enumerations:** proving the exact Mathlib `Ultrafilter.exists_le Filter.cofinite` equivalence between non-constant tail functionals on `C` and `Infinite C`.
4. **Eight `08-METHOD.md §8` classical benchmark gaps:** Gold/Angluin identification in the limit, Commoner's Free-Choice Petri net liveness, continuous-measure Poincaré recurrence & Kac return time, Blackwell's noisy-experiment equivalence, Pearl's do-calculus & frontdoor criterion, irreducible Perron characteristic-polynomial simple root (`rootMultiplicity r = 1`), general `n`-player Fudenberg–Maskin Folk theorem via APS self-generation, and continuous-time LaSalle invariance + Yoshizawa converse Lyapunov theorem.

Across all eight packages, DFC1 enforces a strict four-tier epistemic discipline:

- **Tier separation (`0`-axiom `Init` vs. Mathlib periphery):** Symbolic/combinatorial benchmarks (`GoldAngluinIdentification`, `FreeChoicePetriLiveness`) live inside [`MetamathematicalMinimalBasis`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/metamathematical-minimal-basis/MetamathematicalMinimalBasis.lean) as pure `Init`-only `0`-axiom (`[]`, zero `propext`, zero `Classical.choice`, zero `Quot.sound`) modules. Analytic, measure-theoretic, convex-geometric, matrix-spectral, and dynamical-systems closures live in the 7 Mathlib periphery packages using Lean's standard three axioms (`[propext, Classical.choice, Quot.sound]`).
- **Sharpness & impossibility walls (`Wall`):** Every positive theorem is paired with an explicit countermodel proving why weakening its premises breaks the conclusion (e.g., quasi-static limit vanishing, nonconvex KKT suboptimality vs. global max-margin, uncoupled OOD `FiberSplit`, non-free-choice deadlock, infinite-measure shift non-recurrence, reducible identity double root, direct-edge failure of frontdoor identification, low-discount Prisoner's Dilemma failure, noncompact escape).
- **Model–World Boundary (`验 ⊭`):** Finite passing prefix observations never certify eternal or asymptotic properties (`Becoming.Kernel.Modal.agree_refutes_closed_cert`).
- **Is–Ought Boundary (`独 ⊭`):** Pure descriptive laws (thermodynamic, learning-theoretic, statistical, causal, spectral, game-theoretic, or dynamical) never entail normative orientation or evaluative targets (`Becoming.Kernel.Modal.ParamIndep`).
- **Empirical Openness (`Rule 2`):** Lean verification confirms logical validity from explicit formal premises only; whether real physical, biological, neural, or social systems satisfy those premises remains empirically open (`Rule 2`).

---

## 2. Summary Across All Eight Lean Packages

| # | Package & Module(s) | Axiom Tier | Closed Item / `§8` Benchmark | Verified Counts | Core Positive Theorems (`Proved`) | Sharpness / Impossibility Walls (`Wall`) |
|---|---|---|---|---|---|---|
| 1 | [`MetamathematicalMinimalBasis`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/metamathematical-minimal-basis/MetamathematicalMinimalBasis.lean): `GoldAngluinIdentification`, `FreeChoicePetriLiveness` | **L1 `Init`-only (`0` axioms `[]`)** | `§8`: Gold (1967), Angluin (1980), Commoner / Hack (1972) Free-Choice Petri liveness | **`631` thms / `1,632` decls** (`2,558` env; `GoldAngluinIdentification`: `61` thms / `109` defs, `FreeChoicePetriLiveness`: `35` thms / `63` defs, root: `33` thms / `25` defs; SHA-256 `3777509f80018f86`) | `gold_superfinite_not_identifiable_under_mp`, `angluin_tell_tale_of_locking_sequence`, `angluin_tell_tale_sufficient`, `gold_angluin_synthesis`, `commoner_siphon_trap_deadlock_free`, `commoner_free_choice_live`, `commoner_liveness_synthesis` | `gold_locking_sequence_impossible`, `commoner_non_free_choice_deadlock_wall`, `commoner_untrapped_siphon_deadlock_wall`, `验 ⊭` / `独 ⊭` |
| 2 | [`InfiniteDimOperational`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/InfiniteDimOperational.lean): `FiniteTimeDissipationAndLandauer`, `PoincareKacAndUltrafilterTail` | **L2 Mathlib** (`propext`, `Classical.choice`, `Quot.sound`) | **Item 6** (TSL + finite-bath Landauer), **`freeTailRule`**, `§8`: Poincaré–Kac (1947) | **`159` thms / `223` decls** (`563` env; `FiniteTimeDissipationAndLandauer`: `12` thms / `18` decls, `PoincareKacAndUltrafilterTail`: `19` thms / `23` decls; SHA-256 `05fc196d6aeec355`) | `tsl_one_step_tv_bound`, `tsl_multi_step_bound`, `tsl_yields_positive_floor_and_stock_bound`, `finiteBath_pinsker_kl_lower`, `finiteBath_landauer_strict_deficit`, `poincare_recurrence_ae`, `kac_ergodic_return_time_eq_univ`, `ultrafilterTail_nonconstant_iff_infinite` | `tsl_quasistatic_limit_vanishes_wall`, `poincare_infinite_measure_shift_wall`, `ultrafilterTail_finite_forces_constant` |
| 3 | [`StatisticalLearningBounds`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds.lean) (`SLB3`): `HomogeneousKKTImplicitBias`, `DeepMatrixBalanceAndRank`, `ManifoldFlatnessDriftAndFiberWall` | **L2 Mathlib** | **Item 7**: Deep nonconvex implicit bias | **`215` thms / `336` decls** (`767` env; `SLB3`: `11/23`, `7/12`, `6/18` = `24` thms / `53` decls; SHA-256 `f8ab3673b8f51138`) | `lyuLi_euler_homogeneous_identity`, `lyuLi_normalized_margin_deriv_nonneg`, `lyuLi_aligned_direction_satisfies_kkt`, `deepMat_layer_balance_conserved`, `deepMat_depth2_mode_exponential_separation`, `manifoldDrift_expected_sharpness_decreases` | `lyuLi_nonconvex_kkt_not_global_max_margin_wall`, `manifoldDrift_implicit_bias_blind_to_uncoupled_fiber`, `manifoldDrift_uncoupled_ood_fiber_witness` |
| 4 | [`ObservationalChannels`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/ObservationalChannels.lean): `BlackwellEquivalence` | **L2 Mathlib** | `§8`: Blackwell (1953) noisy experiments | **`85` thms / `149` decls** (`321` env; `BlackwellEquivalence`: `10` thms / `20` decls; SHA-256 `dc7670c3cfc0b0ab`) | `blackwell_garbling_implies_dominates`, `blackwell_dominates_implies_garbling`, `blackwell_equivalence_iff` | `blackwell_incomparable_experiments_wall` |
| 5 | [`ProbabilityClosure`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-closure/ProbabilityClosure.lean): `CausalDoCalculus` | **L1 `0`-axiom (`CausalCore`) + L2 Mathlib** | `§8`: Pearl (2000) do-calculus & frontdoor | **`144` thms / `158` defs** (`302` decls, `581` env; `CausalDoCalculus`: `63` thms / `61` defs; SHA-256 `1d5b6e7629573e1f`) | `frontdoor_identifies_doDist`, `doCalc_rule1_sound`, `doCalc_rule2_sound`, `doCalc_rule3_sound`, `dag_dSep_implies_moralSep` | `frontdoor_direct_effect_breaks_formula_wall` |
| 6 | [`Representation`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation.lean): `PerronIrreducible` (extended) | **L2 Mathlib** | `§8`: Perron–Frobenius simple root | **`217` thms / `243` decls** (`437` env; `PerronIrreducible`: `57` thms / `62` decls; SHA-256 `adc29bfc78ec372d`) | `perron_charpoly_simple_root`, `perron_charpoly_simple_root_of_eigen` | `perron_reducible_double_root_wall` |
| 7 | [`ConstructiveSynthesis`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean): `GeneralFolkTheorem` | **L2 Mathlib** | `§8`: Fudenberg–Maskin (1986) Folk theorem | **`469` thms / `709` decls** (`1,624` env across `27` modules; `GeneralFolkTheorem`: `27` thms / `41` decls; SHA-256 `e04ecc6523c3c1c7`) | `folk_fudenberg_maskin_self_generating`, `folk_fudenberg_maskin_ppe` | `folk_low_discount_impossible_wall` |
| 8 | [`RealDynamics`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics.lean): `ContinuousLyapunovLaSalle` | **L2 Mathlib** | `§8`: LaSalle invariance & converse Lyapunov | **`81` thms / `114` decls** (`279` env; `ContinuousLyapunovLaSalle`: `6` thms / `12` decls; SHA-256 `a50421617b0cf5d7`) | `lasalle_omega_limit_invariant_const_level`, `converseLyap_exponential_stability` | `lasalle_noncompact_escape_wall` |

---

## 3. Detailed Formal Closures & Impossibility Walls

### 3.1 Gold–Angluin Inductive Inference & Free-Choice Petri Liveness (`MetamathematicalMinimalBasis`, `0` Axioms)

*Verified receipt ([`metamathematical-minimal-basis-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/metamathematical-minimal-basis/metamathematical-minimal-basis-verification.json), SHA-256 `3777509f80018f860dfd8b9ed6a51d2fd19b7ddb1797821d9f273df638f59543`): `631` authored theorems, `1,632` authored declarations, `2,558` environment constants, `authored_axioms: []`, `compiler_helpers_with_axioms: {}`, `0` warnings, `--with-tampers` passed.*

- **Gold (1967) & Angluin (1980) Language Identification in the Limit** ([`GoldAngluinIdentification.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/metamathematical-minimal-basis/MetamathematicalMinimalBasis/GoldAngluinIdentification.lean), `61` theorems, `109` defs/types, `269` env constants, `[]` axioms):
  - *Constructive infrastructure (`0` axioms):* Triangular pairing/unpairing (`pairCode`, `unpairIter`) for `List (Option Nat)` prefix coding, plus `Acc`-based unbounded constructive search `findFirstBool` returning `{ n : Nat // f n = true }` without `Classical.choice`.
  - *Gold's Non-Identifiability:* Inside pure `Init`, `gold_locking_sequence_impossible` proves unconditionally that no learner identifying every finite language can possess a locking sequence for the total language `L_all`; under Markov's Principle (`MP`) and decidable hypothesis equality, `gold_superfinite_not_identifiable_under_mp` diagonalizes constructively to produce an explicit text for `L_all` causing infinitely many hypothesis revisions.
  - *Angluin's Tell-Tale Criterion:* `angluin_tell_tale_of_locking_sequence` extracts a finite tell-tale subset `T ⊆ C i` separating `C i` from every strict sub-language in `C`; conversely, given a decidably enumerable indexed class with finite tell-tale oracle `tt`, `angluin_tell_tale_sufficient` proves `angluinLearner` identifies every language in the limit under `MetaEM` (`0` Lean axioms).
  - *Non-entailment boundaries & synthesis:* `gold_prefix_twin_cannot_certify_limit` (`验 ⊭`), `gold_evaluative_non_entails` (`独 ⊭`), and `gold_angluin_synthesis`.
- **Commoner's Free-Choice Petri Net Liveness** ([`FreeChoicePetriLiveness.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/metamathematical-minimal-basis/MetamathematicalMinimalBasis/FreeChoicePetriLiveness.lean), `35` theorems, `63` defs/types, `184` env constants, `[]` axioms):
  - *Multi-place siphons & traps:* Generalizes single-place `Becoming.PlaceTransitionNets.siphon_empty` to arbitrary multi-place siphons and traps on finite ordinary Petri nets `OrdPetriNet P T` (`commoner_empty_siphon_stays_empty`, `commoner_marked_trap_stays_marked`), proving `commoner_siphon_trap_deadlock_free` constructively with `0` extra hypotheses.
  - *Commoner's Theorem:* `commoner_free_choice_no_dead_at_maximal` proves in pure `Init` that at any reachable marking with a maximal dead-transition set under `SiphonTrapCond`, no transition is dead; `commoner_free_choice_live` derives full liveness from `M₀` under `MetaEM` (`0` Lean axioms).
  - *Sharpness, non-entailment walls & synthesis:* `commoner_non_free_choice_deadlock_wall` constructs a 2-place, 3-transition non-free-choice net satisfying `SiphonTrapCond` everywhere with a permanently dead transition; `commoner_untrapped_siphon_deadlock_wall` exhibits a one-step deadlock when `SiphonTrapCond` fails; `commoner_prefix_twin_cannot_certify_liveness` (`验 ⊭`), `commoner_evaluative_non_entails` (`独 ⊭`), and `commoner_liveness_synthesis`.

### 3.2 Item 6: Finite-Time TSL, Finite-Bath Landauer Deficit & Poincaré–Kac / `freeTailRule` (`InfiniteDimOperational`)

*Verified receipt ([`infinite-dim-operational-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/infinite-dim-operational-verification.json), SHA-256 `05fc196d6aeec35540adfa01e554460f72c57929cfac78c2822b4b9dce285312`): `159` theorems, `223` declarations, `563` environment constants across `6` submodules + import-only root, standard axioms only (`['Classical.choice', 'Quot.sound', 'propext']`), `0` warnings, `--with-tampers` (`14` tampers) passed.*

- **Finite-Time Thermodynamic Speed Limits & Finite-Bath Landauer Deficit** ([`FiniteTimeDissipationAndLandauer.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/InfiniteDimOperational/FiniteTimeDissipationAndLandauer.lean), `12` theorems, `18` declarations, `63` env constants):
  - *Discrete TSL:* From the logarithmic-mean flux inequality (`tsl_log_mean_flux_ineq`: `2 * (a - b)^2 / (a + b) ≤ (a - b) * Real.log (a / b)`), derives one-step (`tsl_one_step_tv_bound`: `stepEntropyProd J * stepActivity J ≥ 2 * (stepTV J)^2`) and multi-step finite-time lower bounds (`tsl_multi_step_bound`: `∑ t, stepEntropyProd (J t) ≥ 2 * (tvDist p₀ p_τ)^2 / (τ * A_max)`).
  - *Spine bridge (`ExergyWillemsBridge`):* `tsl_yields_positive_floor_and_stock_bound` derives `DestroysAtLeast` with uniform floor `T₀ * (2 * δ^2 / A_max)` and binds it directly into `ExergyWillemsBridge.exergyStoresToCyclicNetwork`.
  - *Finite-Bath Landauer Deficit:* `finiteBath_pinsker_kl_lower` (`(1/4) * (∑ |ρ' i - ω i|)^2 ≤ ∑ ρ' i * log(ρ' i / ω i)`) and `finiteBath_landauer_strict_deficit` prove that any non-equilibrium bath marginal `ρ' ≠ ω` forces strictly positive excess dissipation above `T₀ * ΔS_sys`.
  - *Quasi-Static Wall:* `tsl_quasistatic_limit_vanishes_wall` proves `Filter.Tendsto (fun τ : ℕ => 2 * δ^2 / ((τ : ℝ) * A_max)) Filter.atTop (nhds 0)`, explaining why reversible quasi-static erasure (`ExergyWillemsBridge.landauer_reversible_erasure_wall`) cannot force `Flow.Dissipative` from the pure core alone.
- **Measure-Theoretic Poincaré Recurrence, Kac Mean Return Time & `freeTailRule`** ([`PoincareKacAndUltrafilterTail.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/InfiniteDimOperational/PoincareKacAndUltrafilterTail.lean), `19` theorems, `23` declarations, `62` env constants):
  - *Poincaré & Kac (`§8`):* `poincare_recurrence_ae` lifts `MeasurePreserving.conservative` to `μ`-almost-every-point recurrence; `kac_return_time_sum_eq_swept`, `kac_return_time_le_univ`, and `kac_ergodic_return_time_eq_univ` prove Kac's identity (`∑' n, n * μ(A_n) = μ(univ)` in the ergodic finite-measure case); `poincare_infinite_measure_shift_wall` exhibits `T z = z + 1` on `ℤ` with counting measure where `A = {0}` never returns.
  - *`freeTailRule` Ultrafilter Equivalence:* Defines `ChangedByNoSingle C f` and proves `ultrafilterTail_finite_forces_constant` alongside `ultrafilterTail_nonconstant_iff_infinite`: a non-constant tail functional on `C → Bool` exists if and only if `Infinite C`, constructed via `Ultrafilter.exists_le Filter.cofinite`.

### 3.3 Item 7 (`SLB3`): Deep Homogeneous KKT Implicit Bias, Matrix Balance & Manifold Flatness (`StatisticalLearningBounds`)

*Verified receipt ([`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json), SHA-256 `f8ab3673b8f51138460f28dcf8871ddad221278c933906a71646130994be89d3`): `215` theorems, `336` declarations, `767` environment constants across `13` submodules (`10` existing + `3` new `SLB3` modules), standard axioms only (`['Classical.choice', 'Quot.sound', 'propext']`), `0` warnings, `--with-tampers` (`24` tampers) passed.*

- **Homogeneous Deep Network KKT Implicit Bias** ([`HomogeneousKKTImplicitBias.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/HomogeneousKKTImplicitBias.lean), `11` theorems, `23` declarations, `61` env constants):
  - Proves Euler's identity for positive `L`-homogeneous models (`lyuLi_euler_homogeneous_identity`), non-negative normalized margin derivative along exponential-loss gradient flow (`lyuLi_normalized_margin_deriv_nonneg`), and exact KKT stationarity/primal/dual/complementary-slackness of rescaled aligned limits (`lyuLi_aligned_direction_satisfies_kkt`).
  - *Nonconvex Wall:* `lyuLi_nonconvex_kkt_not_global_max_margin_wall` gives an explicit `2`-homogeneous KKT stationary witness strictly suboptimal relative to the global minimum-norm feasible point.
- **Deep Matrix Balance & Mode Separation** ([`DeepMatrixBalanceAndRank.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/DeepMatrixBalanceAndRank.lean), `7` theorems, `12` declarations, `37` env constants):
  - Proves exact conservation of inter-layer balance `W_{l+1}ᵀ W_{l+1} - W_l W_lᵀ` along deep linear gradient flow (`deepMat_layer_balance_deriv_zero`, `deepMat_layer_balance_conserved`) and exponential separation of singular modes in depth-2 logistic dynamics (`deepMat_depth2_mode_exponential_separation`).
- **Manifold Flatness Drift & Uncoupled OOD Wall** ([`ManifoldFlatnessDriftAndFiberWall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/ManifoldFlatnessDriftAndFiberWall.lean), `6` theorems, `18` declarations, `72` env constants):
  - Proves expected trace-Hessian sharpness decrease under zero-mean label noise on a zero-loss manifold (`manifoldDrift_expected_sharpness_decreases`).
  - *`FiberSplit` Wall:* Using existing `Becoming.Kernel.Modal.FiberSplit`, `manifoldDrift_implicit_bias_blind_to_uncoupled_fiber` (and concrete witness `manifoldDrift_uncoupled_ood_fiber_witness`) proves that any implicit-bias selector reading only training-manifold observables remains blind to parameter pairs splitting on an uncoupled out-of-distribution predicate.

### 3.4 Blackwell Equivalence (`ObservationalChannels`)

*Verified receipt ([`observational-channels-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/observational-channels-verification.json), SHA-256 `dc7670c3cfc0b0ab789533e40317eb3e980c6ce4f2ddb12b12282f75d9812b`): `85` theorems, `149` declarations, `321` environment constants across `4` submodules + import-only root, standard axioms only (`['Classical.choice', 'Quot.sound', 'propext']`), `0` warnings, `--with-tampers` (`3` tampers) passed.*

- [`BlackwellEquivalence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/ObservationalChannels/BlackwellEquivalence.lean) (`10` theorems, `20` declarations, `48` env constants):
  - `blackwell_garbling_implies_dominates`: Markov garbling `Q = P * K` implies `BlackwellDominates P Q` for every finite decision space `A` and utility `u : Θ → A → ℝ`.
  - `blackwell_dominates_implies_garbling` & `blackwell_equivalence_iff`: Using compactness and convexity of `{ P * K | K Markov }` in `(Θ × Z) → ℝ` (`blackwell_garblingSet_compact`, `blackwell_garblingSet_convex`) together with `geometric_hahn_banach_compact_closed`, constructs a separating linear functional inducing a finite decision problem that refutes `BlackwellDominates P Q` whenever `Q` is not a garbling of `P`.
  - *Wall:* `blackwell_incomparable_experiments_wall` exhibits two concrete finite Markov channels neither of which garbles or Blackwell-dominates the other.

### 3.5 Pearl Do-Calculus & Frontdoor Criterion (`ProbabilityClosure`)

*Verified receipt ([`probability-closure-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-closure/probability-closure-verification.json), SHA-256 `1d5b6e7629573e1fb7f63c2bb193e014c3da0e4023b0f7829ae318f212974bf2`): `144` authored theorems (`15` L1 `0`-axiom in `CausalCore` + `129` L2 Std-3), `158` authored defs/types (`302` authored declarations), `581` environment constants across `6` modules, `0` custom axioms, `0` warnings, `--with-tampers` (`9` tampers) passed.*

- [`CausalDoCalculus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-closure/ProbabilityClosure/CausalDoCalculus.lean) (`63` theorems, `61` defs/types, `282` env constants):
  - Formalizes finite topological DAGs (`TopoDAG n`) and structural Markov models (`FinDAGSCM n V`), incoming/outgoing graph mutilation (`dagMutilateIn`, `dagMutilateOut`), observational `dagObsDist`, interventional `dagDoDist`, `d`-separation (`dagDSep`), and moral-graph separation (`dag_dSep_implies_moralSep`, `dag_dSep_factor`).
  - Proves `frontdoor_identifies_doDist` (4-variable `frontdoorDAG` `(U, X, M, Y)` unobserved-confounder frontdoor formula) and `doCalc_rule1_sound`, `doCalc_rule2_sound`, `doCalc_rule3_sound` (Pearl's three do-calculus rules in mutilated DAG semantics).
  - *Wall:* `frontdoor_direct_effect_breaks_formula_wall` constructs a 4-variable SCM (`frontdoorDirectWitnessSCM`) with a direct `X → Y` edge violating the frontdoor formula.

### 3.6 Perron Characteristic-Polynomial Simple Root (`Representation`)

*Verified receipt ([`representation-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/representation-verification.json), SHA-256 `adc29bfc78ec372dcacb59b92faa9469fe5e3f1a05c5198dbe26ac032ed69896`): `217` theorems, `243` declarations, `437` environment constants across `5` modules, standard axioms only (`['Classical.choice', 'Quot.sound', 'propext']`), `0` warnings, `--with-tampers` (`10` tampers) passed.*

- [`PerronIrreducible.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation/PerronIrreducible.lean) (`57` theorems, `62` declarations, `116` env constants):
  - Extends `Becoming.Representation.PerronIrreducible` directly in-file with `perron_charpoly_simple_root` and `perron_charpoly_simple_root_of_eigen`: for every finite nonempty irreducible nonnegative real matrix `M`, the maximal generalized eigenspace of `Matrix.toLin' (M.map (algebraMap ℝ ℂ))` at `ρ = rate (step M) > 0` equals the 1-dimensional complex span of its positive Perron eigenvector (`finrank = 1`), yielding `M.charpoly.rootMultiplicity ρ = 1` via `LinearMap.finrank_maxGenEigenspace_eq`.
  - *Wall:* `perron_reducible_double_root_wall` shows `(1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly.rootMultiplicity 1 = 2 ≠ 1` when irreducibility is dropped.

### 3.7 General `n`-Player Folk Theorem (`ConstructiveSynthesis`)

*Verified receipt ([`constructive-synthesis-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/constructive-synthesis-verification.json), SHA-256 `e04ecc6523c3c1c7385d9dd3bf27bae82f40bd0d56f807477dfc8bc50b74bf05`): `469` theorems, `709` declarations, `1,624` environment constants across `27` modules, standard axioms only (`['Classical.choice', 'Quot.sound', 'propext']`), `0` warnings, `--with-tampers` (`17` tampers) passed.*

- [`GeneralFolkTheorem.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/GeneralFolkTheorem.lean) (`27` theorems, `41` declarations, `121` env constants):
  - Joins directly to `ConstructiveSynthesis.APSSelfGeneration` (`apsOp`, `aps_self_generation_extracts_ppe`).
  - `folk_fudenberg_maskin_self_generating` and `folk_fudenberg_maskin_ppe` prove that under full-dimensionality (`folk_FullDimSpec`), the finite `n`-player stick-and-carrot profile set `folk_stickCarrotSet` (built from `folk_vStarVec`, `folk_carrotVec`, and `folk_stickStep`) is self-generating (`⊆ apsOp G δ W`) for discount factor `δ` sufficiently close to `1`, extracting an exact public perfect equilibrium (PPE) sustaining `v*`.
  - *Wall:* `folk_low_discount_impossible_wall` proves impossibility for low `δ` in the 2-player Prisoner's Dilemma.

### 3.8 Continuous-Time LaSalle Invariance & Converse Lyapunov (`RealDynamics`)

*Verified receipt ([`real-dynamics-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/real-dynamics-verification.json), SHA-256 `a50421617b0cf5d7b7297744c595f63eb9050ec0bdb1473886fc5c6bf58ad40b`): `81` theorems, `114` declarations, `279` environment constants across `3` submodules + import-only root, standard axioms only (`['Classical.choice', 'Quot.sound', 'propext']`), `0` warnings, `--with-tampers` (`3` tampers) passed.*

- [`ContinuousLyapunovLaSalle.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics/ContinuousLyapunovLaSalle.lean) (`6` theorems, `12` declarations, `48` env constants):
  - `lasalle_omega_limit_invariant_const_level`: For any continuous semiflow `S : lasalle_Semiflow E` (`T2Space E`) with compact forward orbit closure and continuous nonincreasing `V`, `lasalle_omegaLimit S x` satisfies `lasalle_InvarianceConclusion`: nonempty, compact, forward-invariant, and `V` constant on `ω(x)`.
  - `converseLyap_exponential_stability`: Under exponential decay `‖S.flow t x‖ ≤ C * exp(-α * t) * ‖x‖`, Yoshizawa's Lyapunov construction `converseLyap_yoshizawa S β x := ⨆ t : Set.Ici (0 : ℝ), Real.exp (β * t) * ‖S.flow t x‖` (`0 < β < α`) satisfies `‖x‖ ≤ V x ≤ C * ‖x‖` and strict exponential decrease `V (S.flow s x) ≤ exp(-β * s) * V x`.
  - *Wall:* `lasalle_noncompact_escape_wall` shows `Φ t x = x + t` with strictly decreasing `V x = exp(-x)` escapes to an empty `ω`-limit set when compactness fails.

---

## 4. Dual Non-Entailment Boundaries (`验 ⊭`, `独 ⊭`) & `Rule 2`

1. **Model–World Boundary (`验 ⊭`):** Finite passing trajectories, training logs, or prefix observations can never certify eternal convergence, liveness, or generalization (`agree_refutes_closed_cert`). Every positive theorem holds strictly *given* its structural premises (`SiphonTrapCond`, bounded activity `A_max`, zero-loss manifold alignment, Markov garbling, DAG topology, irreducibility, high `δ`, or compact orbit / exponential decay).
2. **Is–Ought Boundary (`独 ⊭`):** Via `Becoming.Kernel.Modal.ParamIndep`, no dynamical, thermodynamic, statistical, causal, game-theoretic, or learning-theoretic theorem in DFC1 entails evaluative orientation, risk criteria, or normative priorities.
3. **Empirical Correspondence (`Rule 2`):** Mapping real neural networks, physical heat baths, causal graphs, or biological/social systems onto these formal structures remains open to prospective empirical testing in [`TESTS.md`](../../../TESTS.md).

---

## 5. Verification Reproducibility & Repo-Wide Gate Status

- **Per-package verification (`check_*.py --with-tampers`, Lean `v4.30.0-rc2`, `0` warnings, `0` custom axioms):**
  - `metamathematical-minimal-basis` (`Init`-only `0`-axiom `[]`): `631` theorems / `1,632` decls (`2,558` env), SHA-256 `3777509f80018f860dfd8b9ed6a51d2fd19b7ddb1797821d9f273df638f59543`.
  - `infinite-dim-operational` (`14` tampers): `159` theorems / `223` decls (`563` env), SHA-256 `05fc196d6aeec35540adfa01e554460f72c57929cfac78c2822b4b9dce285312`.
  - `statistical-learning-bounds` (`24` tampers): `215` theorems / `336` decls (`767` env), SHA-256 `f8ab3673b8f51138460f28dcf8871ddad221278c933906a71646130994be89d3`.
  - `observational-channels` (`3` tampers): `85` theorems / `149` decls (`321` env), SHA-256 `dc7670c3cfc0b0ab789533e40317eb3e980c6ce4f2ddb12b12282f75d9812b`.
  - `probability-closure` (`9` tampers): `144` theorems (`15` L1 `0`-axiom + `129` L2 Std-3) / `158` defs (`302` decls, `581` env), SHA-256 `1d5b6e7629573e1fb7f63c2bb193e014c3da0e4023b0f7829ae318f212974bf2`.
  - `representation` (`10` tampers): `217` theorems / `243` decls (`437` env), SHA-256 `adc29bfc78ec372dcacb59b92faa9469fe5e3f1a05c5198dbe26ac032ed69896`.
  - `constructive-synthesis` (`17` tampers): `469` theorems / `709` decls (`1,624` env), SHA-256 `e04ecc6523c3c1c7385d9dd3bf27bae82f40bd0d56f807477dfc8bc50b74bf05`.
  - `real-dynamics` (`3` tampers): `81` theorems / `114` decls (`279` env), SHA-256 `a50421617b0cf5d7b7297744c595f63eb9050ec0bdb1473886fc5c6bf58ad40b`.
- **Repo-wide gates on `antigravity/dfc1-wave2-20261208`:**
  - `check_periphery.py --check-stale`: passed (`total: 139`, `stale_count: 0`, `tampers_owed: []`).
  - `unittest` (`test_lean_manifest_sync`, `test_anti_drift_gates`, `test_duplicate_theorems`): passed (`27/27`, `ratchet_violations: []`).
  - `board.py check`: passed (`errors: []`, `rows: 15`, `clauses: 1`, `flagged: 0`).
  - `research.py links`: passed (`files_checked: 5,871`, `links_checked: 227,617`, `broken: 0`).
  - Note: `theories/becoming/results/data/living-lenses.json` (`file_count` refresh) is intentionally left untouched on branch for `HC1` integration.
