# Cross-Frontier Rule 4 Folding Architecture & Subtraction Map (`HA3` Route B)

**Status / 状态:** Phase 2 Verified (`check_aesthetic_mirror_deepening.py --with-tampers` + `--check-only` PASSED under Lean `v4.30.0-rc2` `-DwarningAsError=true`; `38` Lean-audited theorems [`35` explicit source theorems + `3` structure field projections], `61` declarations; Std-3 axioms, zero transitive `QuantumOperatorLayer` / `UniversalKernel`).  
**Lean Module / 形式模块:** [`CrossFrontierFolding.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/aesthetic-mirror-deepening/AestheticMirrorDeepening/CrossFrontierFolding.lean) (`namespace AestheticMirrorDeepeningDynamics`, Std-3 Mathlib `L2`).

---

## 1. Purpose & Cross-Frontier Scope (`理 ⊢`)

Five landed packages on `main` established parallel obstruction and blindness results across aesthetics, neural/cognitive learning, overlap-gap gluing, polynomial-time oversight, and cross-scale window orders:

| Record / Row | Package | Core Domain |
|---|---|---|
| `#107` (`HA1`) | [`HarmonyAesthetics`](../../experiments/integrated-correction/general-framework/generative-basis/lean/harmony-aesthetics/HarmonyAesthetics.lean) | Pythagorean comma (`3^12 ≠ 2^19`, `cycleCommaLinearSystem`), `乱/和/同`, Six-Word Confluence (`真·谐·和·好·美·善`) |
| `#116` (`OGP1`) | [`OverlapGapGluing.LocalGlobalGluing`](../../experiments/integrated-correction/general-framework/generative-basis/lean/overlap-gap-gluing/OverlapGapGluing/LocalGlobalGluing.lean) | `LocalContextNet`, `HasGlobalSection`, `parityContextNet`, `parity_glues_or_contradicts`, `parity_met_ceiling_and_indexed_gap` |
| `#117` (`GU0-C`) | [`CrossScaleUnification.WindowOrder`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/WindowOrder.lean) & [`SplitDivergence`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/SplitDivergence.lean) | `WindowOrder` (`fiberSplit_coarsen`, `readable_refine`, `lag_window_closed`, `lag_window_wall_via_kernel`), `SplitDivergence` (`fiberSplit_kl_witness`) |
| `#118` (`HA2`) | [`AestheticCognitionMirror`](../../experiments/integrated-correction/general-framework/generative-basis/lean/aesthetic-cognition-mirror/AestheticCognitionMirror.lean) | `oddCycleDefectSystem` (`FrustrationGluingCore`), `TasteCommunityAndStyleEvolution` (`T2`), `DynamicSixWordMechanism` (`T4`), `FrustrationPhaseBridge`, `AestheticCognitiveLearningBridge` |
| `#121` (`PTO1`) | [`PolyTimeOversight`](../../experiments/integrated-correction/general-framework/generative-basis/lean/polytime-oversight/PolyTimeOversight.lean) | `QTree` black-box blindness, `QueryBounded` parity-plant white-box blindness (`parity_plant_monitor_blind`, `whitebox_monitor_tradeoff`), `monitor_tpr_fpr_tradeoff` |

Under `AGENTS.md` Rule 4 (*each thing said once, joined, and compressed*) subtraction discipline, [`CrossFrontierFolding.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/aesthetic-mirror-deepening/AestheticMirrorDeepening/CrossFrontierFolding.lean) proves three direct downward reductions without copying upstream proofs (explicitly importing `OverlapGapGluing.LocalGlobalGluing`, `PolyTimeOversight`, and `CrossScaleUnification.{WindowOrder,SplitDivergence}` rather than barrel imports that pull `QuantumOperatorLayer`):

```mermaid
flowchart LR
  HA1["#107 HarmonyAesthetics\n(cycleCommaLinearSystem, SixDyn)"] --> F1["§1 cycleParitySystem\n& comma_cycle_folds_into_ogp_obstruction"]
  HA2["#118 AestheticCognitionMirror\n(oddCycleDefectSystem, T2, T4)"] --> F1
  F1 --> OGP["#116 OverlapGapGluing\n(HasGlobalSection, parity_glues_or_contradicts,\nparity_met_ceiling_and_indexed_gap)"]

  HA2 --> F2["§2 ObsFactored & parityCultureEmbed / paritySixWordEmbed\n(parity_plant_folds_t2_t4_blindness)"]
  F2 --> PTO["#121 PolyTimeOversight\n(CompIndist, QueryBounded, QTree,\nmonitor_tpr_fpr_tradeoff, whitebox_monitor_tradeoff)"]

  HA2 --> F3["§3 Window hierarchy, prefix coarsening,\nlag-window wall & KL split"]
  F3 --> CSU["#117 CrossScaleUnification\n(WindowOrder, lag_window_wall_via_kernel,\nfiberSplit_kl_witness)"]
```

---

## 2. The Three Foldings & Rule 4 Subtraction Map

### 2.1 Cycle Frustration → `OverlapGapGluing` (`#107` + `#118` → `#116`)
- **Mechanism (`理 ⊢`):** `oddOver_eq_holonomy` and `oddOver_eq_parityAmounts_totalOf` establish exact identity between `Becoming.oddOver` (used by `Becoming.ParitySystem` in `#116`) and `AestheticCognitionMirror.holonomy` / `HarmonyAesthetics.parityAmounts.totalOf`. Defining `cycleParitySystem L δ : Becoming.ParitySystem Nat Nat` gives `cycleParitySystem_support_iff` (identical context support to `oddCycleDefectSystem L δ`) and `cycleParitySystem_contradicts_of_odd_holonomy` (via `telescope_parity`).
- **Folded results:**
  - `cycle_frustration_forbids_ogp_global_section`: odd holonomy refutes `(OverlapGapGluing.parityContextNet (cycleParitySystem L δ) (indexList L)).HasGlobalSection` via `OverlapGapGluing.parity_contradiction_forbids_global_section` alongside `FrustratedCycle L δ`.
  - `cycle_glues_or_contradicts_via_ogp`: instantiates `OverlapGapGluing.parity_glues_or_contradicts` using `indexList_distinct L`.
  - `cycle_mixture_ceiling_and_indexed_gap`: instantiates `OverlapGapGluing.parity_met_ceiling_and_indexed_gap` for `2 ≤ L` using the local witness `cycleEdgeLocalAssign δ k`.
  - `comma_cycle_folds_into_ogp_obstruction`: joins `HA1`'s `comma_gluing_obstruction_int` (`Fin N`) directly beside the `OverlapGapGluing` `HasGlobalSection` refutation for `concentratedDefect (isOdd H)` (covering `L = 12`, `H = 7153 = 3^12 - 2^19`).
- **Rule 4 Subtraction (what is NOT duplicated or collapsed):** `OverlapGapGluing`'s `TwoIsland` XOR-SAT step-stability (`OGP` Layer 3) is *not* re-proved for `oddCycleDefectSystem`; only the Layer-1 `LocalContextNet` / `ParitySystem` section obstruction is folded, and `HA1`'s `Fin N`-indexed `cycleCommaLinearSystem` remains side-by-side rather than coercing `Fin N ↔ Nat` with extra boilerplate.

### 2.2 `HA2` `T2`/`T4` Blindness → `PolyTimeOversight` (`#118` → `#121`)
- **Mechanism (`理 ⊢`):**
  1. `ObsFactored obs` captures Boolean monitors factoring through a coarse observation `obs : Y → Obs`. `obsFactored_merged_pair_blind` proves `CryptoClosure.CompIndist (ObsFactored obs) 0 (diracDist s) (diracDist t)` and `acceptProb (diracDist s) M + (1 - acceptProb (diracDist t) M) ≤ 1` via `PolyTimeOversight.monitor_tpr_fpr_tradeoff` whenever `obs s = obs t`.
  2. Because `CultureWorld` and `SixWordState` carry `Nat` fields (hence have no `Fintype` instance), `parityCultureEmbed` and `paritySixWordEmbed face` embed the genuine/bubble (`T2`) and confluent/counterfeit (`T4`) dichotomies into `Fin (lam + 1) → Bool` via `CryptoClosure.bitParity`. Both `consensusSurface` and `sixWordSurfaceObs` are constant on these embeddings, so `pullback_const_in_queryBounded` proves every `ObsFactored` judge pulls back as a constant (`∅`-query) function inside `CryptoClosure.QueryBounded (lam + 1) lam`.
  3. Under `PolyTimeOversight.cleanWeights lam` vs `plantedWeights lam` (`tvDist = 1`), separate lemmas `parityCultureEmbed_grounding_prob` (`portOpen`) and `paritySixWordEmbed_gates_prob` (`sixGatesPass`) prove `1` vs `0` separation, while `parity_plant_folds_t2_t4_blindness` packages that any `QueryBounded (lam + 1) lam` monitor family `M` has `Negligible` gap (`parity_plant_monitor_blind`) and `TPR + TNR ≤ 1 + ε lam` (`whitebox_monitor_tradeoff`), alongside `QTree` polynomial-depth black-box blindness (`poly_blackbox_backdoor_blindness`).
- **Rule 4 Subtraction:** `T2`'s `TasteCommunity` (`CultureWorld`) and `T4`'s `SixWordState` are not given duplicate probability libraries; all quantitative `Negligible` and `TPR + TNR` bounds are inherited directly from `#121` (`PolyTimeOversight`).

### 2.3 `HA2` `T4` Detection & Lag Windows → `CrossScaleUnification.WindowOrder` (`#118` → `#117`)
- **Mechanism (`理 ⊢`):**
  - **Observation hierarchy:** `sixGateFull_refines_surface` shows `sixGateFullWindow` refines `sixWordSurfaceObs`; `sixGateSurface_fiberSplit` and `staticProxy_fiberSplit_persists_to_score` push `FiberSplit` down into `staticPartialProxyScore` via `CrossScaleUnification.fiberSplit_coarsen`; `sixGate_surface_vs_full_windowOrder` contrasts full readability against surface split via `CrossScaleUnification.readable_refine` and `Becoming.Kernel.Modal.reads_off_iff_fibers`.
  - **Prefix-window coarsening:** `sixGateStreamPrefix_coarsen` proves `w ≤ d` orders `sixGateStreamPrefix w` below `sixGateStreamPrefix d`, so `sixGate_prefix_split_coarsens` propagates `EternalSixWordConfluence` splits to all shorter windows `w ≤ d`.
  - **Lag-window wall:** `sixGate_lag_window_wall_via_windowOrder` pairs `stealth_detection_window_lower_bound` (`¬ Becoming.Pace.StretchFixes Bool N (N + N - 2)`) with `CrossScaleUnification.lag_window_closed` and `CrossScaleUnification.lag_window_wall_via_kernel` on `OpenCarrierEmergence.HistoryPolicy SixWordState Bool w` (`w ≤ N + N - 2`).
  - **Quantitative KL bridge:** `sixGate_surface_kl_split_witness` applies `CrossScaleUnification.fiberSplit_kl_witness` on `{false ↦ sixGateConfluentState, true ↦ sixWordCounterfeitWitness face}` to exhibit `klDiv = 0` on `sixWordSurfaceObs` alongside `0 < klDiv` on `sixGatesPass`.
- **Rule 4 Subtraction:** The `Pace`-derived `2N - 1` dynamic-gate coupling is owned by Route A (`@ha3-formal-a`); Route B folds only the `WindowOrder` / `HistoryPolicy` / `SplitDivergence` projections onto `#117` without touching `cross-scale-unification/`.

---

## 3. Two Proved Non-Entailments & Honest Boundaries (`验 ⊭` · `独 ⊭`)

| Boundary | Formal Seat in `#107` / `#116` / `#117` / `#118` / `#121` & Route B | What Is Excluded |
|---|---|---|
| **Non-Entailment 1 (`验 ⊭`, Model–World / Rule 2)** | `sixGate_prefix_split_coarsens`, `sixGate_lag_window_wall_via_windowOrder`, `ogp_finite_prefix_wall`, `pto_finite_audit_prefix_wall`, `dynamic_six_gate_boundary_separations` | Passing finite prefixes of length `w ≤ d` never certifies `EternalSixWordConfluence`; whether real networks, platforms, or tuning systems meet `cycleParitySystem`, `QueryBounded`, `QTree`, or `HistoryPolicy` premises is empirical recognition, not proof. |
| **Non-Entailment 2 (`独 ⊭`, Is–Ought / `EvaluativeIndependence`)** | `cut3_mechanics_not_entails_hao_mei_shan` (`#107`), `ogp_evaluative_non_entails` (`#116`), `pto_evaluative_non_entails` (`#121`), `frustration_mechanics_never_entails_value_selection` & `dynamic_six_gate_boundary_separations` & `learning_persistence_leaves_value_open` (`#118`), `pace_gate_mechanics_never_entails_value` & `nonlinear_iss_boundary_separations` (`HA3` Route A) | `CrossFrontierFolding` proves no separate `Independent` theorem of its own; where `sixGateFullWindow`, `sixWordSurfaceObs`, `SixWordConfluence`, and `sixGatesPass` read `EvalTriple`, that evaluation is supplied strictly as an external declared parameter and is never derived from gluing, query bounds, `WindowOrder`, or KL witnesses (`向〔生〕` stays outside dynamics). |

---

## 4. Verification Status (`Phase 2 Verified`)

- **Gate 2 / 3a / 3b / 3c / 4 static check (`tools/research/tests/test_anti_drift_gates.py`):** `35` explicit source theorems (`38` Lean-audited including `3` structure field projections), `61` declarations; `0` unused `_` binders/premises, `0` empty `Non-Entailment 2` witnesses, `0` bare `≥ 4`-tuple conjunction proofs, `0` `*firewall*` declarations, `0` forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`, `UniversalKernel`), substantive Limitations section present, zero literal home-directory paths.
- **Lean compilation & tamper audit (`check_aesthetic_mirror_deepening.py --with-tampers` & `--check-only`):** **PASSED** under Lean `v4.30.0-rc2` (`-DwarningAsError=true`, `-j 1`, `python3 -B -O`): Std-3 axioms (`Classical.choice`, `Quot.sound`, `propext`), zero transitive `QuantumOperatorLayer` / `UniversalKernel`, `10/10` tampers passed, `receipt_preserved: true`. Across all of `AestheticMirrorDeepening`: `133` Lean-audited theorems (`129` explicit source theorems + `4` generated projections/`congr_simp`), `246` declarations.
