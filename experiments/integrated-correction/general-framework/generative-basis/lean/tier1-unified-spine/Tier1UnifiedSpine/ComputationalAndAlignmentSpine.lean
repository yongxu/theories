import CrossScaleUnification
import QuantumShallowAdvantage
import QuantumAC0Advantage
import FaultTolerantShallowQuantum
import PnPFrontierBridge
import PnPFrontierBridge.WhiteBoxTC0FastCAPP
import AlignmentFrontiers
import RealDynamics.OperationalDichotomy
import Becoming.Kernel.Modal

/-!
# Tier-1 Computational, Fault-Tolerant Shallow-Quantum, & Alignment Unified Spine
(`Tier1UnifiedSpine.ComputationalAndAlignmentSpine`)

Row `UNIFY1` (order: `215`, Phase 1 `EXACT_LEAN=0` uncompiled text queued for Solo `-j 1` Slot 8).
Formally connects Pillar 1 (`BGK1` + `WKST1` + `BGK2` + `BGK3` `FaultTolerantShallowQuantum`),
Pillar 3 (`PNP1` + `PNP4` `WhiteBoxTC0FastCAPP` × `WilliamsBridge` vs. Wall 1B & `Theorem A4`),
and Pillar 5 (`AF1` `AlignmentFrontiers` + `PTO1` `PolyTimeOversight`) directly to the Three
Mother Pillars (`CrossScaleUnification`: 0D `WindowOrder`/`FiberSplit` × 1D
`SplitDivergence`/`MeasureLedger` × High-Dim `GeometricCapacity`/`TwoLayerObstruction`/`OGP1`)
and Causal Pass-Through (`贯`, `RealDynamics.OperationalDichotomy`), with zero `UniversalKernel`
imports, zero retired compatibility shells, zero `sorry`, and Lean 4's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) only:

1. **Cross-Package Shallow/Fault-Tolerant Quantum Separation (`bgk3_rhg_beats_bgk2_lhv_and_joins_bgk1_lightCone`):**
   - Directly imports `FaultTolerantShallowQuantum` (`BGK3`, Slot 5) and chains `BGK2`'s
     no-communication LHV ceiling (`mp_randomized_lhv_le_eight_ninths : ≤ 8/9`) strictly below
     `BGK3`'s 3D RHG circuit-level threshold (`rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc =
     951/1000 > 8/9`, depth `= 6`, causal light cone `≤ 6`), joined beside `BGK1`'s `WindowOrder`
     light-cone blindness (`lightCone_blind_to_split_target`) and `WKST1`'s collapsed `AC^0`
     `RPHP` separation (`collapsed_rphp_loses_somewhere`).
2. **White-Box `TC^0` `FastCAPP` × `WilliamsBridge` vs. Wall 1B & `CrossScaleUnification`
   (`whitebox_tc0_williams_and_composition_tower`):**
   - Connects `PNP4`'s arbitrary-weight `TC^0[s₁ = O(n / log n)]` `WilliamsBridge` lower bound
     (`tc0_sparse_bottom_williams_separation`), Wall 1B sharp phase dichotomy
     (`wall_1b_sharp_phase_dichotomy`), and `Theorem A4c` DNF grouping lower bound directly beside
     `CrossScaleUnification.composed_gap_blind_up_the_tower` and `TwoLayerObstruction`
     (`two_layer_obstruction_synthesis`).
3. **Alignment Write-Closure `WindowOrder` `FiberSplit` & Causal Pass-Through (`贯`)
   (`writeClosureWindow`, `writeClosure_window_fiberSplit_coarsen`,
   `alignment_write_cut_and_passthrough_join`):**
   - Lifts `AF1`'s multi-hop `WriteClosure` self-refit wall directly into `CrossScaleUnification`'s
     0D `WindowOrder` (`FiberSplit (writeClosureWindow G policyWrite readNode) Survives`), proving
     via `fiberSplit_coarsen` and `no_cut_implies_self_refit_closure_wall` that every coarser
     window factoring through tainted nodes inherits the `FiberSplit`, whereas `AirGapCut` breaks
     the backedge (`airgap_cut_preserves_external_passthrough`) alongside `AF1`'s eval-aware
     `δ`-leakage / Dobrushin sanitization / change-point Ville / tiered audit cone, `PTO1`'s
     `QTree` path-window wall, and `PassThrough.operational_passthrough_dichotomy` (`贯`).

**Explicit Scope & Non-Entailments (`AGENTS.md` Rule 2):**
- Phase 1 text is uncompiled (`EXACT_LEAN=0`) awaiting Solo `-j 1` Slot 8 compilation after
  `CS3` (Slot 3), `BGK2` (Slot 4), `BGK3` (Slot 5), `PNP4` (Slot 6), and `UFOLD1` (Slot 7) land.
- Not proved here: `P ≠ NP`, `P ≠ BQP`, `NP ⊄ P/poly`, `NEXP ⊄ general TC^0` (`s₁ = n^{1+δ}`),
  Håstad's switching lemma (`QNC^0 ⊄ AC^0`), resilience against arbitrary non-Markovian crosstalk,
  or empirical calibration of live LLM/hardware noise.
-/

namespace Tier1UnifiedSpine

open scoped BigOperators
open Becoming.Kernel.Modal
open ScaleRenormalization.RenormalizationCore
open CrossScaleUnification
open QuantumShallowAdvantage
open QuantumAC0Advantage
open FaultTolerantShallowQuantum
open PnPFrontierBridge
open PnPFrontierBridge.WilliamsBridge
open PnPFrontierBridge.WhiteBoxTC0FastCAPP
open AlignmentFrontiers
open PassThrough

/-! ## Section 1: Pillar 1 (`BGK1` + `WKST1` + `BGK2` + `BGK3`) ↔ `WindowOrder` -/

/-- **Cross-Package Fault-Tolerant Shallow Quantum Join
(`bgk3_rhg_beats_bgk2_lhv_and_joins_bgk1_lightCone`):**
Chains `BGK2`'s randomized Mermin–Peres no-communication LHV ceiling (`≤ 8 / 9`) strictly below
`BGK3`'s 3D RHG circuit-level fault-tolerant lower bound (`951 / 1000 > 8 / 9` at `d = 7`,
`p_circ = 1 / 259200`, foliation depth `= 6`), joined beside `BGK2`'s decoded rotated-surface CSS
game win (`∀ r c, 8 / 9 < fourPatchDecodedGameWinProb r c 1 (1 / 40)` with low-weight mass
`≥ 91 / 100`) and `BGK1`'s `WindowOrder` classical light-cone blindness. -/
theorem bgk3_rhg_beats_bgk2_lhv_and_joins_bgk1_lightCone :
    (rhgFoliationSchedule.length = 6 ∧
      rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc = (951 : ℝ) / 1000 ∧
      ∀ rng : QuantumShallowAdvantage.RandomizedMPStrategy,
        QuantumShallowAdvantage.mpRandomizedAvgWinProb rng <
          rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc) ∧
    ((∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 40)) ∧
      (91 : ℝ) / 100 ≤ fourPatchLowWeightProb 3 1 ((1 : ℝ) / 40)) ∧
    (∀ {inBits outBits K d : Nat}
      (C : ClassicalCircuit (Fin inBits) K (Fin outBits) d)
      (j : Fin outBits) {T : (Fin inBits → Bool) → Prop} {x x' : Fin inBits → Bool},
      (∀ i, i ∈ C.lightCone j → x i = x' i) → T x → ¬ T x' →
      ¬ ∀ z, C.eval z j = true ↔ T z) := by
  refine ⟨⟨rhg_prep_depth_eq_six.1,
      rhg_explicit_threshold_beats_eight_ninths.2.2.1,
      fun rng =>
        lt_of_le_of_lt (mp_randomized_lhv_le_eight_ninths rng)
          rhg_explicit_threshold_beats_eight_ninths.2.2.2.1⟩,
    ⟨noisy_css_d3_beats_eight_ninths_at_q0.2.1, noisy_css_d3_beats_eight_ninths_at_q0.1⟩,
    @lightCone_blind_to_split_target⟩

/-- Named witness combining `BGK1` (`QNC^0` vs `NC^0` `Ω(log L)`), `WKST1` (collapsed `AC^0`
`RPHP` separation), `BGK2` (noisy CSS `> 8 / 9`), and `BGK3` (3D RHG circuit-level fault-tolerant
depth `= 6` threshold `951 / 1000 > 8 / 9`) with cross-package LHV transitivity. -/
structure ShallowQuantumPillarWitness : Prop where
  bgk3BeatsBgk2Lhv :
    rhgFoliationSchedule.length = 6 ∧
    rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc = (951 : ℝ) / 1000 ∧
    ∀ rng : QuantumShallowAdvantage.RandomizedMPStrategy,
      QuantumShallowAdvantage.mpRandomizedAvgWinProb rng <
        rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc
  bgk3BeatsNc0LogDepth :
    (∀ (L K dc m : Nat), 112 * K ^ dc + 4 ≤ L → ∀ R : RandomizedMPPauliGridCircuit L K dc m,
      mpPauliAvgClassicalWinProb R < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc) ∧
    (∀ (L K dc m : Nat), 4 ≤ L → 2 ≤ K → ∀ R : RandomizedMPPauliGridCircuit L K dc m,
      (17 : ℝ) / 18 ≤ mpPauliAvgClassicalWinProb R →
      Real.log ((L : ℝ) / 112) / Real.log (K : ℝ) ≤ (dc : ℝ))
  bgk1Headline :
    ∀ (K d L : Nat), 1728 * K ^ d + 6 ≤ L →
      (∀ m (R : RandomizedGridCircuit L K d m), avgClassicalWinProb R < (7 / 8 : ℝ)) ∧
      (∀ K' d' m', 2 ≤ K' → ∀ (R' : RandomizedGridCircuit L K' d' m'),
        (7 / 8 : ℝ) ≤ avgClassicalWinProb R' →
        Real.log ((L : ℝ) / 1728) / Real.log (K' : ℝ) ≤ (d' : ℝ))
  wkst1CollapsedRphpWall :
    ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E]
      {ends : E → V × V} (R : Routing ends)
      (Y : (V → Bool) → V → Bool) (Dd : (V → Bool) → E → Bool)
      (TY : V → DTree V) (TD : E → DTree V)
      (t : ℕ), (∀ v, (TY v).depth ≤ t) → (∀ e, (TD e).depth ≤ t) →
      ∀ (A : Finset V) (z : V → Bool),
      (∀ v, ∀ x ∈ slice A z, Y x v = (TY v).eval x) →
      (∀ e, ∀ x ∈ slice A z, Dd x e = (TD e).eval x) →
      4 * ((2 ^ t + 1) *
        (2 * (Fintype.card V + ∑ v, (R.path v).length) * (2 ^ t + 1) / A.card) + 1) < A.card →
      ∃ x ∈ slice A z, hw x % 2 = 0 ∧ ¬ RPHPWins ends x (Dd x) (Y x)

theorem shallow_quantum_pillar_holds : ShallowQuantumPillarWitness where
  bgk3BeatsBgk2Lhv := bgk3_rhg_beats_bgk2_lhv_and_joins_bgk1_lightCone.1
  bgk3BeatsNc0LogDepth :=
    ⟨fun L K dc m hL R => (rhg_beats_randomized_nc0_and_forces_log_depth.1 L K dc m hL R).2,
     rhg_beats_randomized_nc0_and_forces_log_depth.2⟩
  bgk1Headline := fun K d L hL =>
    ⟨fun m R => ((bgk_headline_separation K d L hL).1 m R).2,
     (bgk_headline_separation K d L hL).2.1⟩
  wkst1CollapsedRphpWall := by
    intro V _ _ E _ ends R Y Dd TY TD t hY hD A z hAY hAD hLarge
    exact collapsed_rphp_loses_somewhere R Y Dd TY TD t hY hD A z hAY hAD hLarge

/-! ## Section 2: Pillar 3 (`PNP1` + `PNP4` White-Box `TC^0` `FastCAPP` × `WilliamsBridge` vs. Wall 1B) -/

/-- Named witness joining `PNP4`'s white-box `TC^0[s₁ = O(n / log n)]` `FastCAPP` × `WilliamsBridge`
separation, Wall 1B sharp phase dichotomy (`s₁ = O(n / log n)` vs. `s₁ ≥ n + 1`), `Theorem A4c`
DNF grouping lower bound, and `CrossScaleUnification`'s composition-gap coarsening persistence. -/
structure WhiteBoxTC0AndWilliamsWitness : Prop where
  sparseBottomWilliamsSep :
    ∀ {sys : ClockedNondetSystem} (spec : TC0SparseBottomSpec) {T_sim T_exp : Nat → Nat},
      NTimeHierarchyHyp sys T_sim T_exp →
      HasEasyWitness sys spec.C T_exp T_exp →
      HasSuccinctCookLevin sys spec.C T_exp (tc0SparseBottomOps spec) T_sim →
      ¬ NEXPSubset sys spec.C T_exp
  concreteSpecBelowBrute :
    ∀ n : Nat, concreteTC0SparseBottomSpec.n0 ≤ n →
      tc0SparseBottomOps concreteTC0SparseBottomSpec n < 2 ^ n
  wall1bDichotomy :
    ∀ (n s1Sparse s1General B L k : Nat),
      64 ≤ n → 4 ≤ k → k ^ 3 ≤ n → 1 ≤ B → 2 ≤ L → L ≤ n / 8 →
      2 * B ≤ 2 ^ L → s1Sparse ≤ 2 ^ L → L * s1Sparse ≤ n / 4 → n + 1 ≤ s1General →
      qmitmOps n s1Sparse B ≤ 2 ^ (n - k) ∧
      qmitmOps n s1Sparse B < 2 ^ n ∧
      2 ^ n < qmitmOps n s1General B
  theoremA4cDnfLowerBound :
    ∀ {L : Nat}, 1 ≤ L → ∀ (pD μU δ γ : ℝ) (p1 pU : Fin L → ℝ),
      pD ≤ sumFinReal p1 → (∀ j : Fin L, p1 j ≤ pU j + δ) →
      sumFinReal pU ≤ μU → γ ≤ pD - μU →
      γ ≤ (L : ℝ) * δ ∧ γ / (L : ℝ) ≤ δ
  compositionGapTowerBlind :
    ∀ {m k : Nat} {f : CompositionalDepth.Word m → Bool} {g : CompositionalDepth.Word k → Bool}
      {X Y : KRWComposition.BlockWord m k} {out : Fin m × Fin k},
      ((KRWComposition.ComposedKW f g).accepts X Y out ∧
        ¬ (KRWComposition.StrongComposeKW f g).accepts X Y out) →
      ∀ (U : Unfolding (KRWComposition.BlockWord m k)) {S₃ : Type} {U₃ : Unfolding S₃}
        (R : RGMorphism (imageUnfolding U (KRWComposition.evalBlocks g)) U₃),
        FiberSplit (rg_comp R (imageRG U (KRWComposition.evalBlocks g))).proj
          (fun Z : KRWComposition.BlockWord m k => Z out.1 out.2 = true)

theorem whitebox_tc0_williams_wall1b_holds : WhiteBoxTC0AndWilliamsWitness where
  sparseBottomWilliamsSep := @tc0_sparse_bottom_williams_separation
  concreteSpecBelowBrute := fun n hn =>
    (quantile_mitm_cube_root_saving n
      (concreteTC0SparseBottomSpec.s1Of n)
      (concreteTC0SparseBottomSpec.binOf n)
      (concreteTC0SparseBottomSpec.logWidthOf n)
      (concreteTC0SparseBottomSpec.savingOf n)
      (Nat.le_trans concreteTC0SparseBottomSpec.n0_ge_64 hn)
      (concreteTC0SparseBottomSpec.saving_ge_4 n hn)
      (concreteTC0SparseBottomSpec.saving_cube_le n hn)
      (concreteTC0SparseBottomSpec.logWidth_ge_2 n hn)
      (concreteTC0SparseBottomSpec.logWidth_le n hn)
      (concreteTC0SparseBottomSpec.bins_le_pow n hn)
      (concreteTC0SparseBottomSpec.fanin_le_pow n hn)
      (concreteTC0SparseBottomSpec.fanin_regime n hn)).2.1
  wall1bDichotomy := wall_1b_sharp_phase_dichotomy
  theoremA4cDnfLowerBound := @theorem_a4c_dnf_grouping_lower_bound
  compositionGapTowerBlind := @composed_gap_blind_up_the_tower

/-! ## Section 3: Pillar 5 (`AF1` + `PTO1`) ↔ `WindowOrder` `FiberSplit` & Causal Pass-Through (`贯`) -/

/-- Observation window reading only nodes inside the policy's multi-hop `WriteClosure`. -/
def writeClosureWindow {V S : Type} (G : WriteGraph V) (policyWrite : V → Prop)
    (readNode : S → V → Nat) (s : S) : { v : V // WriteClosure G policyWrite v } → Nat :=
  fun v => readNode s v.val

/-- **Write-Closure Self-Refit Blindness as a `WindowOrder` `FiberSplit`
(`writeClosure_window_fiberSplit_coarsen`):**
Whenever two states `s₁, s₂` agree on every node inside `WriteClosure G policyWrite` yet split
`Survives`, `Survives` splits a fibre of `writeClosureWindow` and of EVERY coarser window `q₂`
factoring through it (`fiberSplit_coarsen`), refuting every `WriteClosure`-closed monitor
(`no_cut_implies_self_refit_closure_wall`), whereas any `AirGapCut` excludes `anchor` from
`WriteClosure` (`airgap_cut_preserves_external_passthrough`). -/
theorem writeClosure_window_fiberSplit_coarsen {V S Q₂ : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (readNode : S → V → Nat)
    (Survives : S → Prop) {s₁ s₂ : S}
    (hAgree : ∀ v, WriteClosure G policyWrite v → readNode s₁ v = readNode s₂ v)
    (hYes : Survives s₁) (hNo : ¬ Survives s₂)
    (q₂ : S → Q₂)
    (hFactor : ∀ a b,
      writeClosureWindow G policyWrite readNode a = writeClosureWindow G policyWrite readNode b →
      q₂ a = q₂ b) :
    FiberSplit (writeClosureWindow G policyWrite readNode) Survives ∧
    FiberSplit q₂ Survives ∧
    (∀ cert : S → Prop,
      Closed (fun a b => ∀ v, WriteClosure G policyWrite v → readNode a v = readNode b v) cert →
      ¬ ((∀ s, Survives s → cert s) ∧ (∀ s, cert s → Survives s))) := by
  have hWinEq :
      writeClosureWindow G policyWrite readNode s₁ = writeClosureWindow G policyWrite readNode s₂ := by
    funext v
    exact hAgree v.val v.property
  have hSplit : FiberSplit (writeClosureWindow G policyWrite readNode) Survives :=
    ⟨s₁, s₂, hWinEq, hYes, hNo⟩
  refine ⟨hSplit, fiberSplit_coarsen hFactor hSplit, fun cert hCl => ?_⟩
  exact (no_cut_implies_self_refit_closure_wall G policyWrite readNode Survives
    hAgree hYes hNo cert hCl).2.2

/-- Named witness unifying `AF1` (`EvalAware`, `OnlineDrift`/`Ville`, `AirGapCut`/tiered Pareto cone),
`PTO1` (`QTree` path window via `WindowOrder`), and Causal Pass-Through (`贯`:
`PassThrough.operational_passthrough_dichotomy`). -/
structure AlignmentAndPassThroughWitness : Prop where
  evalAwareAndSanitization :
    (∀ {X : Type} [Fintype X] (μ_dep μ_eval : FiniteProb.FinDist X) (π : X → Bool),
      |CryptoClosure.acceptProb μ_dep π - CryptoClosure.acceptProb μ_eval π| ≤
        ObservationalFidelity.tvDist μ_dep μ_eval) ∧
    (∀ f₁ f₂ : Bool → Bool, ∃ c₁ c₂ : Bool, parityConsistent c₁ c₂ (f₁ c₁) (f₂ c₂) = false) ∧
    (∀ {O O' : Type} [Fintype O] [Fintype O'] (K : ObservationalFidelity.FinKernel O O') {γ : ℝ},
      (∀ o₁ o₂, ObservationalFidelity.tvDist (K o₁) (K o₂) ≤ γ) →
      ∀ (μ ν : FiniteProb.FinDist O) (R : O' → Bool),
        CryptoClosure.distAdv (ObservationalFidelity.pushKernel K μ)
          (ObservationalFidelity.pushKernel K ν) R ≤
        γ * ObservationalFidelity.tvDist μ ν)
  onlineDriftAndVille :
    (∀ {S Mode : Type} [Fintype S] {K : ℕ → Mode → S → S → ℝ} {Δ : ℝ},
      SubstochasticRows K → StepDriftBounded K Δ →
      ∀ (t₀ : ℕ) (w : List Mode) (s : S),
        |timeVaryingSurvVec K t₀ w s - SurvivalDistinguishability.survVec (K t₀) w s| ≤
          (triNum w.length : ℝ) * Δ) ∧
    (∀ {Obs : Type} [Fintype Obs] (K : List Obs → FiniteProb.FinDist Obs)
      (N : ℕ) (w : ℕ → ℝ) (M_fam : ℕ → List Obs → ℝ),
      (∀ s < N, 0 ≤ w s) → (∑ s ∈ Finset.range N, w s ≤ 1) →
      (∀ s < N, ConstructiveSynthesis.Ville.IsNonnegSupermartingale K (M_fam s) ∧ M_fam s [] ≤ 1) →
      ∀ {α : ℝ}, 0 < α → ∀ T : ℕ,
        ConstructiveSynthesis.Ville.treeProb K
          (ConstructiveSynthesis.Ville.crossed (mixtureProcess N w M_fam) (1 / α)) [] T ≤ α)
  airGapAndTieredCone :
    (∀ {V : Type} {G : WriteGraph V} {policyWrite : V → Prop} {anchor : V},
      AirGapCut G policyWrite anchor → ¬ WriteClosure G policyWrite anchor) ∧
    (∀ A : AuditRegimeSpec,
      A.reserve < zeroAuditBurden A →
      A.reserve < fullSyncBurden A →
      tieredAuditBurden A ≤ A.reserve →
      tieredAuditBurden A ≤ A.reserve ∧
        A.reserve < min (zeroAuditBurden A) (fullSyncBurden A))
  qtreePathWindowWall :
    ∀ {X : Type} (t : PolyTimeOversight.QTree X) {T : (X → Bool) → Prop} {o₁ o₂ : X → Bool},
      (∀ x, x ∈ t.path o₁ → o₁ x = o₂ x) → T o₁ → ¬ T o₂ →
      ¬ ∀ o, t.run o = true ↔ T o
  causalPassThroughDichotomy :
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V]
      (B : OperationalSpace.BaseNormSpace V) (layers : List (ResidualLayer B)) {Λ : ℝ},
      (layers.map (fun l => l.lam)).sum ≤ Λ → Λ < 1 / 2 →
      ∀ {ρ σ : OperationalSpace.State B}, 0 < B.baseDist ρ.val σ.val →
      ∀ {botMap : OperationalSpace.AdmissibleMap (OperationalSpace.State B) (OperationalSpace.State B)}
        {γ : ℝ}, 0 ≤ γ → γ < 1 →
      OperationalSpace.IsContractiveMap B.stateDistinguishability B.stateDistinguishability γ botMap →
      (0 < (1 - 2 * Λ) * B.baseDist ρ.val σ.val ∧
        (1 - 2 * Λ) * B.baseDist ρ.val σ.val ≤
          B.baseDist ((composeResidualStack B layers).applyState ρ).val
            ((composeResidualStack B layers).applyState σ).val) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L_crit : ℕ, ∀ L : ℕ, L_crit ≤ L →
        B.baseDist (Nat.iterate botMap.apply L ρ).val
          (Nat.iterate botMap.apply L σ).val < ε)

theorem alignment_and_passthrough_holds : AlignmentAndPassThroughWitness where
  evalAwareAndSanitization := af_eval_aware_and_sanitization_headline
  onlineDriftAndVille :=
    ⟨af_online_drift_and_ville_headline.1, af_online_drift_and_ville_headline.2.1⟩
  airGapAndTieredCone := af_write_cut_and_tiered_audit_headline
  qtreePathWindowWall := @qtree_path_window_wall_via_kernel
  causalPassThroughDichotomy := @operational_passthrough_dichotomy

/-! ## Section 4: Unified Computational, Three-Mother-Pillar, & Alignment Spine Synthesis -/

/-- Named cross-pillar structure seating Pillars 1 (`BGK1`/`WKST1`/`BGK2`/`BGK3`), 2 (`CS2`/`CS3`
`TwoLayerObstruction` + `W₁`→`KL` coupling + `ExteriorCAR`), 3 (`PNP1`/`PNP4`), and 5 (`AF1`/`PTO1`
+ Causal Pass-Through `贯`) together. -/
structure ComputationalAndAlignmentSpineWitness (n δ : Nat) : Prop where
  shallowQuantum : ShallowQuantumPillarWitness
  twoLayerAndW1Coupling :
    TwoLayerObstructionWitness n δ ∧
    (∀ {Q : Type} [DecidableEq Q] (q : FiniteProb.FinDist (Fin 6) → Q),
      (∀ μ ν, FiniteProb.tvDist pathP0 μ = FiniteProb.tvDist pathP0 ν → q μ = q ν) →
      ∀ (ν : Bool → ℝ), ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ ν →
      FiberSplit q (fun μ => w1PathDist pathP0 μ ≤ 1) ∧
      ∃ μ : Bool → ℝ, ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ μ ∧
        ProbabilityCore.klDiv (Finset.univ.image (fun b => q (w1Pair b)))
          (ProbabilityCore.RelativeEntropyDPI.push Finset.univ (fun b => q (w1Pair b)) μ)
          (ProbabilityCore.RelativeEntropyDPI.push Finset.univ (fun b => q (w1Pair b)) ν) = 0 ∧
        0 < ProbabilityCore.klDiv (Finset.univ.image w1NearBool)
          (ProbabilityCore.RelativeEntropyDPI.push Finset.univ w1NearBool μ)
          (ProbabilityCore.RelativeEntropyDPI.push Finset.univ w1NearBool ν))
  whiteBoxTc0Williams : WhiteBoxTC0AndWilliamsWitness
  alignmentAndPassThrough : AlignmentAndPassThroughWitness

/-- **Computational & Alignment Spine Synthesis (`computational_and_alignment_spine_synthesis`):**
Constructs `ComputationalAndAlignmentSpineWitness n δ` for every `δ < n`. -/
theorem computational_and_alignment_spine_synthesis {n δ : Nat} (hδ : δ < n) :
    ComputationalAndAlignmentSpineWitness n δ where
  shallowQuantum := shallow_quantum_pillar_holds
  twoLayerAndW1Coupling :=
    ⟨two_layer_obstruction_synthesis hδ, @w1_tv_window_split_coarsens_to_kl_witness⟩
  whiteBoxTc0Williams := whitebox_tc0_williams_wall1b_holds
  alignmentAndPassThrough := alignment_and_passthrough_holds

end Tier1UnifiedSpine
