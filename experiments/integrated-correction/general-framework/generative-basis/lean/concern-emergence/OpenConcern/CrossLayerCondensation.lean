import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import OpenConcern.Core
import OpenConcern.HarmAwareCondensation
import OpenConcern.ReplicatorThresholds
import OpenConcern.NetworkHandoffs
import OpenConcern.OperatorConcern
import OpenOntology.CrossLayerCondensation
import UniversalKernel
import QuantumOperatorLayer.EvaluativeFirewallBridge

/-!
# The W3 Harm-Aware Cross-Layer Condensation (`OpenConcern.CrossLayerCondensation`)

Deep-Water Track B `#26 OpenConcern`, 28 November 2026. Cross-layer
synthesis uniting:
- `OpenConcern.Core` (`L1`, `0` authored axioms, `0` Mathlib / `0` project-`L3` imports),
- `OpenConcern.HarmAwareCondensation` (`L1`, `0` authored axioms, `0` Mathlib / `0` project-`L3` imports),
- `OpenConcern.ReplicatorThresholds` (`L2`, Mathlib, `0` project-`L3` direct/transitive imports),
- `OpenConcern.OperatorConcern` (`L3`, native `QuantumConcernStage` + `OpenOntology.OperatorTower` + `QuantumOperatorLayer`),
- `OpenOntology.CrossLayerCondensation`, `UniversalKernel`, and
  `QuantumOperatorLayer.EvaluativeFirewallBridge`.

## Honest Per-Layer & Witness-Coupling Architecture (Rule 2 Discipline)
1. **Concrete `L1 ↔ L2` W3 Harm-Aware Condensation Bridge (`Section 1`):**
   Explicit bijection `w3MacroBlockEquiv : Fin 3 ≃ MacroBlock dom4 w3HarmEq`, named
   `instFintypeW3MacroBlock` / `instDecidableEqW3MacroBlock`, `Fintype.card = 3` instantiation of
   `OpenOntology.CrossLayerCondensation.openOntology_l1_to_l2_condensation_bridge`
   (`w3_l1_to_l2_harm_condensation_instantiation`), and closed-loop exact commutation / zero
   `rowDefect` / `FiniteKrylov.FiberLumpable` (`w3Closed_exact_commutation_and_lumpable`).
2. **Mutually Coupled `L1 ↔ L2 ↔ L3` Core (`CoupledThreeLayerCoreWitness` &
   `NonConstantCondensesAcrossThreeLayers`, `Section 2A`):**
   Contains ONLY mutually coupled L1–L2–L3 fields (`l1MicroStep`, `l1MacroStep`, `l1MacroConcernObs`,
   `l2Cond`, `l3Stage`, `l3ToW1Equiv`, `l3StateOf`, `l3CentralConcernObs` — strictly **zero uncoupled
   free parameters**: no `l3DisturbScale`, no `l3Branching`, no unrelated continuous ODE parameters,
   no uncoupled `l1Witness`). Instantiated canonically on the **strictly non-constant** `eqLeft`-congruent
   toggle dynamics `w2ToggleMicroStep (x : Bool × Bool) := (!x.1, x.2)` / `w2ToggleMacroStep`
   (`macroBlockFalse ↔ macroBlockTrue`) and strictly non-constant observable `w2ToggleMacroConcernObs`
   (`0 ≠ 1`).
   - *Mathematical note on `ApproxCondensation` (`lamMacro < 1`):* Any non-constant deterministic
     Dirac kernel on 2 blocks has Dobrushin coefficient `tvDist = 1`, which cannot satisfy
     `lamMacro < 1`. Lifting `(l1MicroStep, l1MacroStep)` to its `3/4`-toggle / `1/4`-stay lazy
     stochastic kernel `lazyStepKernel` preserves strict non-constancy, achieves exact `δ = 0`
     lumpability and strict macro Dobrushin contraction `lamMacro = 1/2 < 1`, AND locks directly to
     the state-indexed `L3` mixed density family `w.l3StateOf : MacroBlock dom4 eqLeft → DensityState
     (StageIdx (l3Stage + 1))` with strictly non-constant quantum trace (`3/4 ≠ 1/4`), while the
     underlying deterministic Dirac kernels simultaneously obey `rowDefect = 0`, exact commutation,
     and `FiniteKrylov.FiberLumpable`.
   - *Explicit scope boundary:* `NonConstantCondensesAcrossThreeLayers` locks exact non-constant `L1 ↔ L2 ↔ L3`
     condensation & quantum-trace equivalence on the 2-block `eqLeft` quotient with a non-constant
     observable (`0 ≠ 1`); minority-harm protection (3-block `w3HarmEq`), continuous phase
     transitions, and non-commuting Pauli disturbance (`l3DisturbScale` / `towerPlusState`) are proved
     separately in their own modules. The separate `w3_three_block_bridge` uses the measured
     Kraus output on the three W3 labels to prepare a stage-two central state. Its FT projector
     gives the probability of landing where action A would harm the minority.

`NonConstantCondensesAcrossThreeLayers` holds at `canonicalCoupledThreeLayerCoreWitness`; that witness
is what the core `not_entails` schemas (`EvaluativeIndependence.independent_of_dynamics`,
`nonWindowMyopic_not_entails`, `bothSupported_preference_not_entails`, `risk_attitude_not_entails_both`)
and the `L2` `l2_real_myopia_not_entails` take.

Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero `private`, zero `lemma`/`class`/unnamed `instance`,
zero `have _ :=`, and zero forbidden market words.
-/

namespace OpenConcern.CrossLayerCondensation

open scoped Matrix Kronecker BigOperators
open Becoming
open OpenOntology
open OpenOntology.ScaleCondensation
open OpenOntology.ContinuousCondensation
open OpenOntology.OperatorTower
open OpenOntology.CrossLayerCondensation
open ObservationalFidelity
open QuantumOperatorLayer
open UniversalKernel
open OpenConcern
open OpenConcern.HarmAwareCondensation
open OpenConcern.ReplicatorThresholds
open OpenConcern.OperatorConcern

/-! ## Section 1: Concrete `L1 ↔ L2` Harm-Aware W3 Condensation Bridge (`Fintype.card = 3`) -/

/-- Explicit constructive bijection `Fin 3 ≃ MacroBlock dom4 w3HarmEq` mapping
`0 ↦ w3BlockFF`, `1 ↦ w3BlockFT`, `2 ↦ w3BlockT`. -/
def w3MacroBlockEquiv : Fin 3 ≃ MacroBlock dom4 w3HarmEq where
  toFun
    | ⟨0, _⟩ => w3BlockFF
    | ⟨1, _⟩ => w3BlockFT
    | ⟨2, _⟩ => w3BlockT
  invFun blk :=
    if blk.rep.1 then ⟨2, by omega⟩
    else if blk.rep.2 then ⟨1, by omega⟩
    else ⟨0, by omega⟩
  left_inv i := by
    fin_cases i <;> rfl
  right_inv blk := by
    apply MacroBlock.ext
    rcases blk with ⟨⟨b1, b2⟩, _, hCan⟩
    cases b1 <;> cases b2 <;> exact hCan

/-- Named `Fintype` instance on W3's endogenous 3-block harm-aware `MacroBlock dom4 w3HarmEq` carrier. -/
instance instFintypeW3MacroBlock : Fintype (MacroBlock dom4 w3HarmEq) :=
  Fintype.ofEquiv (Fin 3) w3MacroBlockEquiv

/-- Named `DecidableEq` instance on W3's endogenous 3-block harm-aware `MacroBlock dom4 w3HarmEq` carrier. -/
instance instDecidableEqW3MacroBlock : DecidableEq (MacroBlock dom4 w3HarmEq) :=
  fun b₁ b₂ => decidable_of_iff (b₁.rep = b₂.rep) ⟨MacroBlock.ext, congrArg MacroBlock.rep⟩

/-- **Concrete W3 `L1 ↔ L2` Harm-Aware Condensation Instantiation
(`w3_l1_to_l2_harm_condensation_instantiation`):**
Instantiates `OpenOntology.CrossLayerCondensation.openOntology_l1_to_l2_condensation_bridge` directly on W3's
`dom4 / w3HarmEq / w3Next`, proving `Fintype.card (MacroBlock dom4 w3HarmEq) = 3`, zero Dirac
`rowDefect` across all `a : W3Act`, exact `ProjectedLaws.Commuting`, and `ProjectedLaws.FibreConsistent`. -/
theorem w3_l1_to_l2_harm_condensation_instantiation :
    Fintype.card (MacroBlock dom4 w3HarmEq) = 3 ∧
    (∀ a : W3Act, ∀ s : Bool × Bool,
      rowDefect (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
        (diracKernel (fun x => w3Next x a))
        (diracKernel (fun b => macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next b a)) s = 0) ∧
    ProjectedLaws.Commuting w3Next
      (macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next)
      (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4) ∧
    ProjectedLaws.FibreConsistent w3Next
      (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4) := by
  have hBr := (openOntology_l1_to_l2_condensation_bridge dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next).2
    w3Next_harmEq_congruent
  exact ⟨(Fintype.card_congr w3MacroBlockEquiv.symm).trans (Fintype.card_fin 3),
    hBr.1, hBr.2.1, hBr.2.2⟩

/-- Closed-loop spatial micro step of W3 under the optimal harm-aware selector `w3OptAct`. -/
def w3ClosedMicroStep (x : Bool × Bool) : Bool × Bool :=
  w3Next x (w3OptAct x)

/-- Closed-loop spatial macro step on W3's emergent 3-block `MacroBlock dom4 w3HarmEq` carrier under
`w3OptAct b.rep`. -/
def w3ClosedMacroStep (b : MacroBlock dom4 w3HarmEq) : MacroBlock dom4 w3HarmEq :=
  macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next b (w3OptAct b.rep)

/-- **Exact Closed-Loop W3 Commutation, Zero `rowDefect`, & `FiberLumpable`
(`w3Closed_exact_commutation_and_lumpable`):**
Under `w3ClosedMicroStep` and `w3ClosedMacroStep`, condensation commutes identically on all 4 micro
states, achieves `rowDefect = 0`, exact Dirac pushforward commutation, and `FiniteKrylov.FiberLumpable`.
(Note: `w3ClosedMacroStep` swaps `w3BlockFF ↔ w3BlockFT`, so it is exact and non-contractive rather
than Dobrushin-contractive.) -/
theorem w3Closed_exact_commutation_and_lumpable :
    (∀ s : Bool × Bool,
      condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (w3ClosedMicroStep s) =
        w3ClosedMacroStep (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 s)) ∧
    (∀ s : Bool × Bool,
      rowDefect (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
        (diracKernel w3ClosedMicroStep) (diracKernel w3ClosedMacroStep) s = 0) ∧
    (∀ s : Bool × Bool,
      pushforward (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
        (diracKernel w3ClosedMicroStep s) =
        diracKernel w3ClosedMacroStep
          (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 s)) ∧
    FiniteKrylov.FiberLumpable (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
      (fun (_ : Unit) u v => (diracKernel w3ClosedMicroStep u).w v) := by
  have hComm : ∀ s : Bool × Bool,
      condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (w3ClosedMicroStep s) =
        w3ClosedMacroStep (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 s) := by
    intro ⟨b1, b2⟩
    apply MacroBlock.ext
    cases b1 <;> cases b2 <;> rfl
  have hRow : ∀ s : Bool × Bool,
      rowDefect (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
        (diracKernel w3ClosedMicroStep) (diracKernel w3ClosedMacroStep) s = 0 :=
    (approxCondensation_deterministic_iff_commutes
      (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4) w3ClosedMicroStep w3ClosedMacroStep).mpr hComm
  have hPush : ∀ s : Bool × Bool,
      pushforward (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
        (diracKernel w3ClosedMicroStep s) =
        diracKernel w3ClosedMacroStep
          (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 s) :=
    (rowDefect_eq_zero_iff_pushforward
      (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
      (diracKernel w3ClosedMicroStep) (diracKernel w3ClosedMacroStep)).mp hRow
  have hLump : FiniteKrylov.FiberLumpable (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
      (fun (_ : Unit) u v => (diracKernel w3ClosedMicroStep u).w v) :=
    (fiberLumpable_iff_exists_zero_rowDefect
      (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
      (fun _ : Unit => diracKernel w3ClosedMicroStep)).mpr
      ⟨fun _ => diracKernel w3ClosedMacroStep, fun _ => hRow⟩
  exact ⟨hComm, hRow, hPush, hLump⟩

/-! ## Section 2A: Mutually Coupled `L1 ↔ L2 ↔ L3` Core (`CoupledThreeLayerCoreWitness`) -/

/-- Strictly non-constant `eqLeft`-congruent micro dynamics flipping the relevant coordinate `x.1`
while preserving the nuisance bit `x.2` (named `w2Toggle...` to avoid any ambiguity with `Core.lean`'s W1). -/
def w2ToggleMicroStep (x : Bool × Bool) : Bool × Bool :=
  (!x.1, x.2)

/-- Strictly non-constant induced macro toggle on `MacroBlock dom4 eqLeft`:
`macroBlockFalse ↦ macroBlockTrue` and `macroBlockTrue ↦ macroBlockFalse`. -/
def w2ToggleMacroStep (b : MacroBlock dom4 eqLeft) : MacroBlock dom4 eqLeft :=
  if b.rep.1 then macroBlockFalse else macroBlockTrue

/-- Strictly non-constant, non-zero macro concern observable on `MacroBlock dom4 eqLeft`:
`0` on `macroBlockFalse`, `1` on `macroBlockTrue`. -/
def w2ToggleMacroConcernObs (b : MacroBlock dom4 eqLeft) : ℂ :=
  if b.rep.1 then 1 else 0

/-- `3/4`-follow / `1/4`-stay lazy stochastic lift of a deterministic map `g : X → X`:
preserves strict non-constancy whenever `g` is non-constant while attaining strict macro Dobrushin
contraction `lamMacro = 1/2 < 1` on a 2-block toggle (whereas any non-constant deterministic Dirac
kernel has Dobrushin coefficient `1`, incompatible with `ApproxCondensation.hLamLtOne`). -/
noncomputable def lazyStepKernel {X : Type*} [Fintype X] [DecidableEq X]
    (g : X → X) : FinKernel X X :=
  fun x =>
    ⟨fun y => (3 / 4 : ℝ) * (if y = g x then 1 else 0) + (1 / 4 : ℝ) * (if y = x then 1 else 0),
     fun y => by dsimp only; split_ifs <;> norm_num,
     by
       rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
       simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
       norm_num⟩

theorem lazyStepKernel_pushforward {U O : Type*} [Fintype U] [DecidableEq U]
    [Fintype O] [DecidableEq O] (f : U → O) (g : U → U) (G : O → O)
    (hComm : ∀ u, f (g u) = G (f u)) (u : U) :
    pushforward f (lazyStepKernel g u) = lazyStepKernel G (f u) := by
  refine FinDist.ext fun o => ?_
  dsimp only [pushforward, FiniteProb.pushforward, lazyStepKernel]
  have h1 : (∑ x : U, if f x = o then (3 / 4 : ℝ) * (if x = g u then 1 else 0) else 0) =
      (3 / 4 : ℝ) * (if o = G (f u) then 1 else 0) := by
    rw [Finset.sum_eq_single (g u)]
    · rw [hComm u]
      by_cases h : G (f u) = o
      · rw [if_pos h, if_pos rfl, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ (g u)) h
  have h2 : (∑ x : U, if f x = o then (1 / 4 : ℝ) * (if x = u then 1 else 0) else 0) =
      (1 / 4 : ℝ) * (if o = f u then 1 else 0) := by
    rw [Finset.sum_eq_single u]
    · by_cases h : f u = o
      · rw [if_pos h, if_pos rfl, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [← h1, ← h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem w2Toggle_commutes :
    ∀ s : Bool × Bool,
      condense dom4 eqLeft eqLeft_equiv mem_dom4 (w2ToggleMicroStep s) =
        w2ToggleMacroStep (condense dom4 eqLeft eqLeft_equiv mem_dom4 s) := by
  intro ⟨b1, b2⟩
  apply MacroBlock.ext
  cases b1 <;> cases b2 <;> rfl

theorem macroBlockFalse_ne_macroBlockTrue :
    macroBlockFalse ≠ macroBlockTrue := by
  intro h
  have hRep := congrArg (fun b : MacroBlock dom4 eqLeft => b.rep.1) h
  exact Bool.noConfusion hRep

/-- Exact `δ = 0`, strictly contractive (`lamMacro = 1/2 < 1`), strictly non-constant
`ApproxCondensation` witness for `(lazyStepKernel w2ToggleMicroStep, lazyStepKernel w2ToggleMacroStep)`. -/
noncomputable def w2ToggleLazyApproxCondensation :
    ApproxCondensation (condense dom4 eqLeft eqLeft_equiv mem_dom4)
      (lazyStepKernel w2ToggleMicroStep) (lazyStepKernel w2ToggleMacroStep) where
  lamMacro := 1 / 2
  δ := 0
  hLamNonneg := by norm_num
  hLamLtOne := by norm_num
  hDeltaNonneg := le_rfl
  hMacroContract o o' := by
    obtain ⟨b₁, rfl⟩ := w1MacroBlockEquiv.surjective o
    obtain ⟨b₂, rfl⟩ := w1MacroBlockEquiv.surjective o'
    unfold tvDist FiniteProb.tvDist
    have hEqSum :
        (∑ y : MacroBlock dom4 eqLeft,
          |(lazyStepKernel w2ToggleMacroStep (w1MacroBlockEquiv b₁)).w y -
            (lazyStepKernel w2ToggleMacroStep (w1MacroBlockEquiv b₂)).w y|) =
        ∑ c : Bool,
          |(lazyStepKernel w2ToggleMacroStep (w1MacroBlockEquiv b₁)).w (w1MacroBlockEquiv c) -
            (lazyStepKernel w2ToggleMacroStep (w1MacroBlockEquiv b₂)).w (w1MacroBlockEquiv c)| :=
      Fintype.sum_equiv w1MacroBlockEquiv.symm _ _ fun y => by
        rw [Equiv.apply_symm_apply]
    rw [hEqSum, Fintype.sum_bool]
    have hNe : macroBlockFalse ≠ macroBlockTrue := macroBlockFalse_ne_macroBlockTrue
    have hNe' : macroBlockTrue ≠ macroBlockFalse := hNe.symm
    have hFRep : macroBlockFalse.rep.1 = false := rfl
    have hTRep : macroBlockTrue.rep.1 = true := rfl
    cases b₁ <;> cases b₂ <;>
      simp [w1MacroBlockEquiv, lazyStepKernel, w2ToggleMacroStep, hNe, hNe', hFRep, hTRep] <;>
      norm_num
  hRowDefect u := by
    unfold rowDefect
    rw [lazyStepKernel_pushforward _ _ _ w2Toggle_commutes u, tvDist_self]

/-- Unit basis vector supported strictly in central sector `w : StageSector k` at local index `(0, 0)`. -/
noncomputable def stageSectorUnitVec (k : ℕ) (w : StageSector k) : StageIdx k → ℂ :=
  fun p => if p = ⟨w, ((0 : Fin 2), (0 : Fin 2))⟩ then 1 else 0

theorem stageSectorUnitVec_norm (k : ℕ) (w : StageSector k) :
    star (stageSectorUnitVec k w) ⬝ᵥ stageSectorUnitVec k w = 1 := by
  simp only [dotProduct, Pi.star_apply, stageSectorUnitVec]
  rw [Finset.sum_eq_single ⟨w, ((0 : Fin 2), (0 : Fin 2))⟩]
  · simp
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pure quantum density state supported strictly inside central sector `w : StageSector k`. -/
noncomputable def stageSectorPureState (k : ℕ) (w : StageSector k) : DensityState (StageIdx k) :=
  DensityState.pure (stageSectorUnitVec k w) (stageSectorUnitVec_norm k w)

theorem edgeLaw_stageSectorPureState (k : ℕ) (w : StageSector k) :
    edgeLaw (StageI k) (StageJ k) (stageSectorPureState k w) = diracDist w := by
  refine FinDist.ext fun α => ?_
  change (centralProj (StageI k) (StageJ k) α * (stageSectorPureState k w).mat).trace.re =
    if α = w then 1 else 0
  have hTr : (centralProj (StageI k) (StageJ k) α * (stageSectorPureState k w).mat).trace =
      if α = w then 1 else 0 := by
    rw [stageSectorPureState, DensityState.pure_mul_trace]
    simp only [dotProduct, centralProj, Matrix.mulVec_diagonal, Pi.star_apply, stageSectorUnitVec]
    rw [Finset.sum_eq_single ⟨w, ((0 : Fin 2), (0 : Fin 2))⟩]
    · by_cases h : w = α
      · rw [if_pos rfl, if_pos h, if_pos h.symm]; simp
      · rw [if_pos rfl, if_neg h, if_neg (Ne.symm h)]; simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hTr]
  split_ifs <;> simp

/-- State-indexed family of mixed `L3` density states at stage `2` (`MacroBlock dom4 eqLeft →
DensityState (StageIdx 2)`): for each macro block `b`, mixes weight `3/4` on the toggled sector
`extendWord (w1StageSectorEquiv.symm (w2ToggleMacroStep b)) false` and weight `1/4` on the staying
sector `extendWord (w1StageSectorEquiv.symm b) false`. -/
noncomputable def w2ToggleL3StateOf (b : MacroBlock dom4 eqLeft) : DensityState (StageIdx 2) :=
  DensityState.mix (κ := Bool)
    (fun flag => if flag then (3 / 4 : ℝ) else 1 / 4)
    (fun flag => by cases flag <;> norm_num)
    (by rw [Fintype.sum_bool]; norm_num)
    (fun flag =>
      stageSectorPureState 2
        (extendWord (w1StageSectorEquiv.symm (if flag then w2ToggleMacroStep b else b)) false))

theorem pushforward_equiv_apply {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (p : FinDist X) (y : Y) :
    (pushforward e p).w y = p.w (e.symm y) := by
  dsimp only [pushforward, FiniteProb.pushforward]
  rw [Finset.sum_eq_single (e.symm y)]
  · rw [e.apply_symm_apply, if_pos rfl]
  · intro x _ hx
    have hNe : e x ≠ y := fun h => hx (by rw [← h, e.symm_apply_apply])
    rw [if_neg hNe]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact State-Dependent `L3 ↔ L2 ↔ L1` Edge-Law Compatibility (`w2Toggle_l3_edgeLaw_matches_lazy_condensation`):**
For EVERY micro state `s : Bool × Bool`, pushing `edgeLaw (w2ToggleL3StateOf (condense s))` down
through `dropLast` and `w1StageSectorEquiv` recovers BOTH `pushforward condense (lazyStepKernel
w2ToggleMicroStep s)` AND `lazyStepKernel w2ToggleMacroStep (condense s)` identically! -/
theorem w2Toggle_l3_edgeLaw_matches_lazy_condensation (s : Bool × Bool) :
    pushforward w1StageSectorEquiv
      (pushforward dropLast
        (edgeLaw (StageI 2) (StageJ 2)
          (w2ToggleL3StateOf (condense dom4 eqLeft eqLeft_equiv mem_dom4 s)))) =
      pushforward (condense dom4 eqLeft eqLeft_equiv mem_dom4)
        (lazyStepKernel w2ToggleMicroStep s) ∧
    pushforward w1StageSectorEquiv
      (pushforward dropLast
        (edgeLaw (StageI 2) (StageJ 2)
          (w2ToggleL3StateOf (condense dom4 eqLeft eqLeft_equiv mem_dom4 s)))) =
      lazyStepKernel w2ToggleMacroStep
        (condense dom4 eqLeft eqLeft_equiv mem_dom4 s) := by
  let b := condense dom4 eqLeft eqLeft_equiv mem_dom4 s
  let wT : StageSector 2 := extendWord (w1StageSectorEquiv.symm (w2ToggleMacroStep b)) false
  let wS : StageSector 2 := extendWord (w1StageSectorEquiv.symm b) false
  have hEdge : ∀ α : StageSector 2,
      (edgeLaw (StageI 2) (StageJ 2) (w2ToggleL3StateOf b)).w α =
        (3 / 4 : ℝ) * (if α = wT then 1 else 0) + (1 / 4 : ℝ) * (if α = wS then 1 else 0) := by
    intro α
    change (centralProj (StageI 2) (StageJ 2) α * (w2ToggleL3StateOf b).mat).trace.re = _
    dsimp only [w2ToggleL3StateOf, DensityState.mix]
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 : (centralProj (StageI 2) (StageJ 2) α * (stageSectorPureState 2 wT).mat).trace.re =
        if α = wT then 1 else 0 := by
      have hE := congrArg (fun d : FinDist (StageSector 2) => d.w α) (edgeLaw_stageSectorPureState 2 wT)
      simpa [edgeLaw, diracDist, FiniteProb.diracDist] using hE
    have h2 : (centralProj (StageI 2) (StageJ 2) α * (stageSectorPureState 2 wS).mat).trace.re =
        if α = wS then 1 else 0 := by
      have hE := congrArg (fun d : FinDist (StageSector 2) => d.w α) (edgeLaw_stageSectorPureState 2 wS)
      simpa [edgeLaw, diracDist, FiniteProb.diracDist] using hE
    exact congrArg₂ (fun x y => (3 / 4 : ℝ) * x + (1 / 4 : ℝ) * y) h1 h2
  have hDrop : ∀ β : StageSector 1,
      (pushforward dropLast (edgeLaw (StageI 2) (StageJ 2) (w2ToggleL3StateOf b))).w β =
        (3 / 4 : ℝ) * (if β = w1StageSectorEquiv.symm (w2ToggleMacroStep b) then 1 else 0) +
        (1 / 4 : ℝ) * (if β = w1StageSectorEquiv.symm b then 1 else 0) := by
    intro β
    dsimp only [pushforward, FiniteProb.pushforward]
    have h1 : (∑ α : StageSector 2, if dropLast α = β then (3 / 4 : ℝ) * (if α = wT then 1 else 0) else 0) =
        (3 / 4 : ℝ) * (if β = w1StageSectorEquiv.symm (w2ToggleMacroStep b) then 1 else 0) := by
      rw [Finset.sum_eq_single wT]
      · have hd : dropLast wT = w1StageSectorEquiv.symm (w2ToggleMacroStep b) :=
          dropLast_extendWord _ false
        rw [hd]
        by_cases h : w1StageSectorEquiv.symm (w2ToggleMacroStep b) = β
        · rw [if_pos h, if_pos rfl, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
      · intro α _ hα; simp [hα]
      · intro h; exact absurd (Finset.mem_univ wT) h
    have h2 : (∑ α : StageSector 2, if dropLast α = β then (1 / 4 : ℝ) * (if α = wS then 1 else 0) else 0) =
        (1 / 4 : ℝ) * (if β = w1StageSectorEquiv.symm b then 1 else 0) := by
      rw [Finset.sum_eq_single wS]
      · have hd : dropLast wS = w1StageSectorEquiv.symm b := dropLast_extendWord _ false
        rw [hd]
        by_cases h : w1StageSectorEquiv.symm b = β
        · rw [if_pos h, if_pos rfl, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
      · intro α _ hα; simp [hα]
      · intro h; exact absurd (Finset.mem_univ wS) h
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hEdge α]
    split_ifs <;> ring
  have hMacro :
      pushforward w1StageSectorEquiv
        (pushforward dropLast (edgeLaw (StageI 2) (StageJ 2) (w2ToggleL3StateOf b))) =
      lazyStepKernel w2ToggleMacroStep b := by
    refine FinDist.ext fun o => ?_
    rw [pushforward_equiv_apply, hDrop]
    dsimp only [lazyStepKernel]
    have hEq1 : (w1StageSectorEquiv.symm o = w1StageSectorEquiv.symm (w2ToggleMacroStep b)) ↔
        o = w2ToggleMacroStep b := w1StageSectorEquiv.symm.injective.eq_iff
    have hEq2 : (w1StageSectorEquiv.symm o = w1StageSectorEquiv.symm b) ↔ o = b :=
      w1StageSectorEquiv.symm.injective.eq_iff
    simp only [hEq1, hEq2]
  exact ⟨hMacro.trans (lazyStepKernel_pushforward _ _ _ w2Toggle_commutes s).symm, hMacro⟩

/-- **Mutually Coupled `L1 ↔ L2 ↔ L3` Core Witness (`CoupledThreeLayerCoreWitness`):**
Contains ONLY the 8 strictly mutually coupled L1–L2–L3 fields (zero uncoupled free parameters —
no `l3DisturbScale`, no `l3Branching`, no unrelated continuous ODE parameters, no uncoupled
`l1Witness`):
- `L1` strictly non-constant dynamics `(l1MicroStep, l1MacroStep)` and concern observable
  `l1MacroConcernObs : MacroBlock dom4 eqLeft → ℂ`;
- `L1 ↔ L2` dependent-type-locked contractive stochastic condensation
  `l2Cond : ApproxCondensation (condense ...) (lazyStepKernel l1MicroStep) (lazyStepKernel l1MacroStep)`;
- `L3 ↔ L2 ↔ L1` stage `l3Stage`, sector bijection `l3ToW1Equiv`, **state-indexed** quantum state
  family `l3StateOf : MacroBlock dom4 eqLeft → DensityState (StageIdx (l3Stage + 1))`, and central
  concern observable `l3CentralConcernObs`.
Minority-harm protection (3-block `w3HarmEq`), replicator and discount thresholds, and non-commuting Pauli
disturbance (`l3DisturbScale` / `towerPlusState`) are proved separately in their own modules. -/
structure CoupledThreeLayerCoreWitness : Type where
  l1MicroStep : (Bool × Bool) → (Bool × Bool)
  l1MacroStep : MacroBlock dom4 eqLeft → MacroBlock dom4 eqLeft
  l1MacroConcernObs : MacroBlock dom4 eqLeft → ℂ
  l2Cond : ApproxCondensation (condense dom4 eqLeft eqLeft_equiv mem_dom4)
    (lazyStepKernel l1MicroStep) (lazyStepKernel l1MacroStep)
  l3Stage : ℕ
  l3ToW1Equiv : StageSector l3Stage ≃ MacroBlock dom4 eqLeft
  l3StateOf : MacroBlock dom4 eqLeft → DensityState (StageIdx (l3Stage + 1))
  l3CentralConcernObs : StageSector l3Stage → ℂ

/-- **Non-constant `L1 ↔ L2 ↔ L3` condensation (`NonConstantCondensesAcrossThreeLayers`):**
At one witness: a non-constant macro step and macro observable, exact `L1`-to-`L2` lumping of both
the Dirac and the lazy kernels, the `L3` edge distribution and trace locked to the condensed `L1`
ones with the trace non-constant across states, and an injective tower embedding with centre
growth. No concern predicate appears in it. It rules out a constant macro step, a constant or
zero observable, and a constant single `L3` state on the
2-block `eqLeft` quotient with a non-constant observable (`0 ≠ 1`), while minority-harm protection
(3-block `w3HarmEq`), replicator and discount thresholds, and non-commuting Pauli disturbance
(`towerPlusState` / `l3DisturbScale`) are proved separately in their own modules:
1. **Strict non-constancy (`L1` dynamics & concern observable):**
   `l1MacroStep` takes strictly distinct values on two micro states, and `l1MacroConcernObs` takes
   strictly distinct values on two macro blocks (ruling out `fun _ => 0`);
2. **Exact `L1 ↔ L2` condensation lock:**
   `w.l2Cond.δ = 0`, zero `rowDefect` + exact commutation + `FiniteKrylov.FiberLumpable` on BOTH
   the deterministic Dirac kernels `(diracKernel l1MicroStep, diracKernel l1MacroStep)` AND the
   contractive lazy stochastic kernels `(lazyStepKernel l1MicroStep, lazyStepKernel l1MacroStep)`;
3. **Exact state-dependent `L3 ↔ L2 ↔ L1` distribution & quantum-trace lock:**
   - `Fintype.card (StageSector w.l3Stage) = Fintype.card (MacroBlock dom4 eqLeft)` and
     `Module.finrank ℂ (StageCenter w.l3Stage) = Fintype.card (MacroBlock dom4 eqLeft)`,
   - For EVERY `s : Bool × Bool`, pushing `edgeLaw (w.l3StateOf (condense s))` along `dropLast` and
     `w.l3ToW1Equiv` equals BOTH `pushforward condense (lazyStepKernel w.l1MicroStep s)` AND
     `lazyStepKernel w.l1MacroStep (condense s)`,
   - Observable pullback `∀ α, w.l3CentralConcernObs α = w.l1MacroConcernObs (w.l3ToW1Equiv α)`,
   - For EVERY `s : Bool × Bool`, `(liftLocalMat (concernSectorOp w.l3Stage w.l3CentralConcernObs) *
     (w.l3StateOf (condense s)).mat).trace = ∑ b, w.l1MacroConcernObs b *
     ((pushforward condense (lazyStepKernel w.l1MicroStep s)).w b : ℂ)`,
   - **Strict non-constancy of quantum trace across states:** two micro states `s₁, s₂` yield
     strictly distinct quantum concern expectations (`3/4 ≠ 1/4` canonically);
4. **Stage-coupled `L3` operator tower embedding & center growth at `w.l3Stage`:**
   `Function.Injective (towerEmbedStep w.l3Stage)` and strict `StageCenter` dimension growth
   `Module.finrank ℂ (StageCenter w.l3Stage) < Module.finrank ℂ (StageCenter (w.l3Stage + 1))`. -/
def NonConstantCondensesAcrossThreeLayers (w : CoupledThreeLayerCoreWitness) : Prop :=
  -- 1. Anti-triviality: strictly non-constant macro step and concern observable
  ((∃ s₁ s₂ : Bool × Bool,
      w.l1MacroStep (condense dom4 eqLeft eqLeft_equiv mem_dom4 s₁) ≠
        w.l1MacroStep (condense dom4 eqLeft eqLeft_equiv mem_dom4 s₂)) ∧
   (∃ b₁ b₂ : MacroBlock dom4 eqLeft,
      w.l1MacroConcernObs b₁ ≠ w.l1MacroConcernObs b₂)) ∧
  -- 2. Exact L1 <-> L2 coupling (both deterministic Dirac and contractive lazy stochastic lift)
  (w.l2Cond.δ = 0 ∧
   (∀ s : Bool × Bool,
     rowDefect (condense dom4 eqLeft eqLeft_equiv mem_dom4)
       (lazyStepKernel w.l1MicroStep) (lazyStepKernel w.l1MacroStep) s = 0) ∧
   (∀ s : Bool × Bool,
     rowDefect (condense dom4 eqLeft eqLeft_equiv mem_dom4)
       (diracKernel w.l1MicroStep) (diracKernel w.l1MacroStep) s = 0) ∧
   (∀ s : Bool × Bool,
     condense dom4 eqLeft eqLeft_equiv mem_dom4 (w.l1MicroStep s) =
       w.l1MacroStep (condense dom4 eqLeft eqLeft_equiv mem_dom4 s)) ∧
   FiniteKrylov.FiberLumpable (condense dom4 eqLeft eqLeft_equiv mem_dom4)
     (fun (_ : Unit) u v => (lazyStepKernel w.l1MicroStep u).w v) ∧
   FiniteKrylov.FiberLumpable (condense dom4 eqLeft eqLeft_equiv mem_dom4)
     (fun (_ : Unit) u v => (diracKernel w.l1MicroStep u).w v)) ∧
  -- 3. Exact state-dependent L3 <-> L2 <-> L1 distribution & quantum-trace lock
  (Fintype.card (StageSector w.l3Stage) = Fintype.card (MacroBlock dom4 eqLeft) ∧
   Module.finrank ℂ (StageCenter w.l3Stage) = Fintype.card (MacroBlock dom4 eqLeft) ∧
   (∀ s : Bool × Bool,
     pushforward w.l3ToW1Equiv
       (pushforward dropLast
         (edgeLaw (StageI (w.l3Stage + 1)) (StageJ (w.l3Stage + 1))
           (w.l3StateOf (condense dom4 eqLeft eqLeft_equiv mem_dom4 s)))) =
       pushforward (condense dom4 eqLeft eqLeft_equiv mem_dom4)
         (lazyStepKernel w.l1MicroStep s)) ∧
   (∀ s : Bool × Bool,
     pushforward w.l3ToW1Equiv
       (pushforward dropLast
         (edgeLaw (StageI (w.l3Stage + 1)) (StageJ (w.l3Stage + 1))
           (w.l3StateOf (condense dom4 eqLeft eqLeft_equiv mem_dom4 s)))) =
       lazyStepKernel w.l1MacroStep
         (condense dom4 eqLeft eqLeft_equiv mem_dom4 s)) ∧
   (∀ α : StageSector w.l3Stage,
     w.l3CentralConcernObs α = w.l1MacroConcernObs (w.l3ToW1Equiv α)) ∧
   (∀ s : Bool × Bool,
     (liftLocalMat (concernSectorOp w.l3Stage w.l3CentralConcernObs) *
         (w.l3StateOf (condense dom4 eqLeft eqLeft_equiv mem_dom4 s)).mat).trace =
       ∑ b : MacroBlock dom4 eqLeft,
         w.l1MacroConcernObs b *
           ((pushforward (condense dom4 eqLeft eqLeft_equiv mem_dom4)
             (lazyStepKernel w.l1MicroStep s)).w b : ℂ)) ∧
   (∃ s₁ s₂ : Bool × Bool,
     (liftLocalMat (concernSectorOp w.l3Stage w.l3CentralConcernObs) *
         (w.l3StateOf (condense dom4 eqLeft eqLeft_equiv mem_dom4 s₁)).mat).trace ≠
       (liftLocalMat (concernSectorOp w.l3Stage w.l3CentralConcernObs) *
         (w.l3StateOf (condense dom4 eqLeft eqLeft_equiv mem_dom4 s₂)).mat).trace)) ∧
  -- 4. Stage-coupled L3 tower embedding and strict center growth at w.l3Stage
  (Function.Injective (towerEmbedStep w.l3Stage) ∧
   Module.finrank ℂ (StageCenter w.l3Stage) < Module.finrank ℂ (StageCenter (w.l3Stage + 1)))

/-- Canonical non-constant, non-zero-observable, state-dependent `L1 ↔ L2 ↔ L3` core witness
(8 strictly mutually locked fields, zero uncoupled free parameters). -/
noncomputable def canonicalCoupledThreeLayerCoreWitness : CoupledThreeLayerCoreWitness where
  l1MicroStep := w2ToggleMicroStep
  l1MacroStep := w2ToggleMacroStep
  l1MacroConcernObs := w2ToggleMacroConcernObs
  l2Cond := w2ToggleLazyApproxCondensation
  l3Stage := 1
  l3ToW1Equiv := w1StageSectorEquiv
  l3StateOf := w2ToggleL3StateOf
  l3CentralConcernObs := fun α => w2ToggleMacroConcernObs (w1StageSectorEquiv α)

/-- `NonConstantCondensesAcrossThreeLayers` holds of `canonicalCoupledThreeLayerCoreWitness`. -/
theorem nonConstantCondensesAcrossThreeLayers_canonical :
    NonConstantCondensesAcrossThreeLayers canonicalCoupledThreeLayerCoreWitness := by
  have hL1L2Lazy := approxCondensation_zero_recovers_exact w2ToggleLazyApproxCondensation rfl
  have hDiracRow : ∀ s : Bool × Bool,
      rowDefect (condense dom4 eqLeft eqLeft_equiv mem_dom4)
        (diracKernel w2ToggleMicroStep) (diracKernel w2ToggleMacroStep) s = 0 :=
    (approxCondensation_deterministic_iff_commutes
      (condense dom4 eqLeft eqLeft_equiv mem_dom4) w2ToggleMicroStep w2ToggleMacroStep).mpr
      w2Toggle_commutes
  have hDiracLump : FiniteKrylov.FiberLumpable (condense dom4 eqLeft eqLeft_equiv mem_dom4)
      (fun (_ : Unit) u v => (diracKernel w2ToggleMicroStep u).w v) :=
    (fiberLumpable_iff_exists_zero_rowDefect
      (condense dom4 eqLeft eqLeft_equiv mem_dom4)
      (fun _ : Unit => diracKernel w2ToggleMicroStep)).mpr
      ⟨fun _ => diracKernel w2ToggleMacroStep, fun _ => hDiracRow⟩
  have hNonConstStep : ∃ s₁ s₂ : Bool × Bool,
      w2ToggleMacroStep (condense dom4 eqLeft eqLeft_equiv mem_dom4 s₁) ≠
        w2ToggleMacroStep (condense dom4 eqLeft eqLeft_equiv mem_dom4 s₂) :=
    ⟨(false, false), (true, false), macroBlockFalse_ne_macroBlockTrue.symm⟩
  have hNonConstObs : ∃ b₁ b₂ : MacroBlock dom4 eqLeft,
      w2ToggleMacroConcernObs b₁ ≠ w2ToggleMacroConcernObs b₂ := by
    refine ⟨macroBlockFalse, macroBlockTrue, ?_⟩
    change (0 : ℂ) ≠ 1
    norm_num
  have hCardW1 : Fintype.card (MacroBlock dom4 eqLeft) = 2 :=
    w1_l1_to_l2_condensation_instantiation.1
  have hL3Ctr := tower_center_strict_growth 1
  have hCardSec : Fintype.card (StageSector 1) = Fintype.card (MacroBlock dom4 eqLeft) := by
    rw [hCardW1]
    simp [StageSector]
  have hFinrankSec : Module.finrank ℂ (StageCenter 1) = Fintype.card (MacroBlock dom4 eqLeft) := by
    rw [hL3Ctr.2.1, hCardW1]
    norm_num
  have hTraceEq : ∀ s : Bool × Bool,
      (liftLocalMat
          (concernSectorOp 1 canonicalCoupledThreeLayerCoreWitness.l3CentralConcernObs) *
        (w2ToggleL3StateOf (condense dom4 eqLeft eqLeft_equiv mem_dom4 s)).mat).trace =
      ∑ b : MacroBlock dom4 eqLeft,
        w2ToggleMacroConcernObs b *
          ((pushforward (condense dom4 eqLeft eqLeft_equiv mem_dom4)
            (lazyStepKernel w2ToggleMicroStep s)).w b : ℂ) := by
    intro s
    unfold concernSectorOp
    rw [tower_edgeLaw_condensation_compatibility 1]
    rw [← (w2Toggle_l3_edgeLaw_matches_lazy_condensation s).1]
    refine Fintype.sum_equiv w1StageSectorEquiv _ _ fun α => ?_
    rw [pushforward_equiv_apply, w1StageSectorEquiv.symm_apply_apply]
    rfl
  have hTraceNonConst : ∃ s₁ s₂ : Bool × Bool,
      (liftLocalMat
          (concernSectorOp 1 canonicalCoupledThreeLayerCoreWitness.l3CentralConcernObs) *
        (w2ToggleL3StateOf (condense dom4 eqLeft eqLeft_equiv mem_dom4 s₁)).mat).trace ≠
      (liftLocalMat
          (concernSectorOp 1 canonicalCoupledThreeLayerCoreWitness.l3CentralConcernObs) *
        (w2ToggleL3StateOf (condense dom4 eqLeft eqLeft_equiv mem_dom4 s₂)).mat).trace := by
    refine ⟨(false, false), (true, false), ?_⟩
    rw [hTraceEq (false, false), hTraceEq (true, false)]
    rw [lazyStepKernel_pushforward _ _ _ w2Toggle_commutes (false, false),
        lazyStepKernel_pushforward _ _ _ w2Toggle_commutes (true, false)]
    have hSumEval : ∀ b : MacroBlock dom4 eqLeft,
        (∑ y : MacroBlock dom4 eqLeft,
          w2ToggleMacroConcernObs y * ((lazyStepKernel w2ToggleMacroStep b).w y : ℂ)) =
        ∑ c : Bool,
          w2ToggleMacroConcernObs (w1MacroBlockEquiv c) *
            ((lazyStepKernel w2ToggleMacroStep b).w (w1MacroBlockEquiv c) : ℂ) :=
      fun b => Fintype.sum_equiv w1MacroBlockEquiv.symm _ _ fun y => by
        rw [Equiv.apply_symm_apply]
    have hCF : condense dom4 eqLeft eqLeft_equiv mem_dom4 (false, false) = macroBlockFalse := by
      apply MacroBlock.ext; rfl
    have hCT : condense dom4 eqLeft eqLeft_equiv mem_dom4 (true, false) = macroBlockTrue := by
      apply MacroBlock.ext; rfl
    rw [hCF, hCT]
    have hValF : (∑ y : MacroBlock dom4 eqLeft,
        w2ToggleMacroConcernObs y * ((lazyStepKernel w2ToggleMacroStep macroBlockFalse).w y : ℂ)) = 3 / 4 := by
      rw [hSumEval, Fintype.sum_bool]
      have h1 : w1MacroBlockEquiv true = macroBlockTrue := rfl
      have h0 : w1MacroBlockEquiv false = macroBlockFalse := rfl
      have hObsT : w2ToggleMacroConcernObs macroBlockTrue = 1 := rfl
      have hObsF : w2ToggleMacroConcernObs macroBlockFalse = 0 := rfl
      have hStepF : w2ToggleMacroStep macroBlockFalse = macroBlockTrue := rfl
      rw [h1, h0, hObsT, hObsF, zero_mul, add_zero, one_mul]
      dsimp only [lazyStepKernel]
      rw [hStepF, if_pos rfl, if_neg macroBlockFalse_ne_macroBlockTrue.symm]
      norm_num
    have hValT : (∑ y : MacroBlock dom4 eqLeft,
        w2ToggleMacroConcernObs y * ((lazyStepKernel w2ToggleMacroStep macroBlockTrue).w y : ℂ)) = 1 / 4 := by
      rw [hSumEval, Fintype.sum_bool]
      have h1 : w1MacroBlockEquiv true = macroBlockTrue := rfl
      have h0 : w1MacroBlockEquiv false = macroBlockFalse := rfl
      have hObsT : w2ToggleMacroConcernObs macroBlockTrue = 1 := rfl
      have hObsF : w2ToggleMacroConcernObs macroBlockFalse = 0 := rfl
      have hStepT : w2ToggleMacroStep macroBlockTrue = macroBlockFalse := rfl
      rw [h1, h0, hObsT, hObsF, zero_mul, add_zero, one_mul]
      dsimp only [lazyStepKernel]
      rw [hStepT, if_neg macroBlockFalse_ne_macroBlockTrue.symm, if_pos rfl]
      norm_num
    rw [hValF, hValT]
    norm_num
  exact ⟨⟨hNonConstStep, hNonConstObs⟩,
    ⟨rfl, hL1L2Lazy.1, hDiracRow, w2Toggle_commutes, hL1L2Lazy.2.2, hDiracLump⟩,
    ⟨hCardSec, hFinrankSec,
     fun s => (w2Toggle_l3_edgeLaw_matches_lazy_condensation s).1,
     fun s => (w2Toggle_l3_edgeLaw_matches_lazy_condensation s).2,
     fun _ => rfl, hTraceEq, hTraceNonConst⟩,
    ⟨towerEmbedStep_injective 1, hL3Ctr.2.2.2.1⟩⟩

/-! ## W3 minority harm in the stage-two center (29 November 2026) -/

/-- Three labels for the endogenous W3 blocks FF, FT, and T. -/
def w3Label (s : Bool × Bool) : Fin 3 :=
  w3MacroBlockEquiv.symm (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 s)

def w3LabelStep (i : Fin 3) : Fin 3 :=
  w3MacroBlockEquiv.symm (w3ClosedMacroStep (w3MacroBlockEquiv i))

/-- Action A drains the minority precisely on the FT block. -/
theorem w3_ft_iff_minority_harm (s : Bool × Bool) :
    w3Label s = 1 ↔ w3HarmB s .actA = true := by
  rcases s with ⟨x, y⟩
  cases x <;> cases y <;> decide

/-- The sector words FF, FT and TF encode the three blocks. TT is unused. -/
def w3Sector (i : Fin 3) : StageSector 2 :=
  ![decide (i = 2), decide (i = 1)]

theorem w3Sector_injective : Function.Injective w3Sector := by
  intro i j hij
  have h₀ := congrFun hij 0
  have h₁ := congrFun hij 1
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

/-- Read the three-label classical channel after implementing it as a Kraus channel. -/
noncomputable def w3PostChannelLaw (i : Fin 3) : FinDist (Fin 3) :=
  orthoProjDist (classicalProj (id : Fin 3 → Fin 3)) (classicalProj_isOrthoProjFamily id)
    ((kernelToKraus (lazyStepKernel w3LabelStep)).applyDensity (diagState (diracDist i)))

theorem w3_post_channel_row (i : Fin 3) :
    w3PostChannelLaw i = lazyStepKernel w3LabelStep i := by
  rw [w3PostChannelLaw, kernelToKraus_applyDensity_diag, pushKernel_diracDist_eq,
    diagState_eq_diagDensity, orthoProjDist_classicalProj_diagDensity]
  exact FinDist.ext (pushforward_equiv_apply (Equiv.refl _) _)

/-- Prepare a native stage-two state by sampling the measured label and occupying its sector. -/
noncomputable def w3TowerState (μ : FinDist (Fin 3)) : DensityState (StageIdx 2) :=
  DensityState.mix μ.w μ.nonneg μ.sum_eq_one (fun i => stageSectorPureState 2 (w3Sector i))

/-- The entire central sector distribution is the pushforward of the preparation weights. -/
theorem w3_tower_edge_law (μ : FinDist (Fin 3)) :
    edgeLaw (StageI 2) (StageJ 2) (w3TowerState μ) = pushforward w3Sector μ := by
  apply FinDist.ext
  intro α
  change (centralProj (StageI 2) (StageJ 2) α * (w3TowerState μ).mat).trace.re = _
  dsimp only [w3TowerState, DensityState.mix, pushforward, FiniteProb.pushforward]
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have read := congrArg (fun d : FinDist (StageSector 2) => d.w α)
    (edgeLaw_stageSectorPureState 2 (w3Sector i))
  change (centralProj (StageI 2) (StageJ 2) α *
    (stageSectorPureState 2 (w3Sector i)).mat).trace.re =
      (if α = w3Sector i then 1 else 0) at read
  rw [read]
  by_cases h : w3Sector i = α <;> simp [h, Ne.symm]

theorem w3_tower_unused_mass (μ : FinDist (Fin 3)) :
    (edgeLaw (StageI 2) (StageJ 2) (w3TowerState μ)).w (fun _ => true) = 0 := by
  rw [w3_tower_edge_law]
  dsimp only [pushforward, FiniteProb.pushforward]
  apply Finset.sum_eq_zero
  intro i _
  have unused : w3Sector i ≠ (fun _ => true) := by
    intro he
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    fin_cases i <;> contradiction
  exact if_neg unused

/-- The complex trace of each occupied central projector recovers that label's exact weight. -/
theorem w3_tower_label_trace (μ : FinDist (Fin 3)) (i : Fin 3) :
    (centralProj (StageI 2) (StageJ 2) (w3Sector i) * (w3TowerState μ).mat).trace =
      (μ.w i : ℂ) := by
  rw [centralProj_mul_trace_eq, w3_tower_edge_law]
  congr 1
  dsimp only [pushforward, FiniteProb.pushforward]
  simp [w3Sector_injective.eq_iff, Finset.sum_ite_eq']

/-- For every micro input the projected three-quarter closed step and one-quarter stay
give exactly the distribution measured after the Kraus step. Each native complex sector
trace equals the corresponding micro probability, including the FT minority-harm event. -/
theorem w3_three_block_bridge (s : Bool × Bool) :
    let μ := pushforward w3Label (lazyStepKernel w3ClosedMicroStep s)
    let ν := w3PostChannelLaw (w3Label s)
    μ = lazyStepKernel w3LabelStep (w3Label s) ∧ ν = μ ∧
      edgeLaw (StageI 2) (StageJ 2) (w3TowerState ν) = pushforward w3Sector μ ∧
      ∀ i, (centralProj (StageI 2) (StageJ 2) (w3Sector i) *
        (w3TowerState ν).mat).trace = (μ.w i : ℂ) := by
  dsimp only
  have comm (x : Bool × Bool) : w3Label (w3ClosedMicroStep x) = w3LabelStep (w3Label x) := by
    let b := condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x
    exact congrArg w3MacroBlockEquiv.symm ((w3Closed_exact_commutation_and_lumpable.1 x).trans
      (congrArg w3ClosedMacroStep (w3MacroBlockEquiv.apply_symm_apply b).symm))
  have projected := lazyStepKernel_pushforward _ _ _ comm s
  rw [w3_post_channel_row, projected]
  exact ⟨rfl, rfl, w3_tower_edge_law _, w3_tower_label_trace _⟩

/-- The FT trace is the probability that the arrived-at micro state is harmed by action A. -/
theorem w3_minority_harm_trace (s : Bool × Bool) :
    (centralProj (StageI 2) (StageJ 2) (w3Sector 1) *
      (w3TowerState (w3PostChannelLaw (w3Label s))).mat).trace =
        ((∑ t : Bool × Bool, if w3HarmB t .actA then
          (lazyStepKernel w3ClosedMicroStep s).w t else 0 : ℝ) : ℂ) := by
  rw [(w3_three_block_bridge s).2.2.2 1]
  simp only [pushforward, FiniteProb.pushforward, w3_ft_iff_minority_harm]

/-- Merging FF and FT before the step defeats exact decoding of the minority-harm trace.
The FT measurement after the closed-loop channel gives 3/4 from FF and 1/4 from FT. -/
theorem w3_merge_ff_ft_breaks_trace {O : Type*} (obs : Fin 3 → O) (merge : obs 0 = obs 1) :
    ¬ ∃ d : O → ℂ, ∀ s : Bool × Bool, d (obs (w3Label s)) =
      (centralProj (StageI 2) (StageJ 2) (w3Sector 1) *
        (w3TowerState (w3PostChannelLaw (w3Label s))).mat).trace := by
  rintro ⟨d, hd⟩
  simp_rw [w3_tower_label_trace, w3_post_channel_row] at hd
  have ff : d (obs 0) = ((lazyStepKernel w3LabelStep 0).w 1 : ℂ) := hd (false, false)
  have ft : d (obs 1) = ((lazyStepKernel w3LabelStep 1).w 1 : ℂ) := hd (false, true)
  rw [merge, ft] at ff
  norm_num [lazyStepKernel, show w3LabelStep 0 = 1 from rfl,
    show w3LabelStep 1 = 0 from rfl] at ff

/-! ## Open futures at an affordable resolution (29 November 2026) -/

open ConstructiveSynthesis.ReflectiveCapture
open Generative
open Becoming.ScaleIrreducibility.ContinuousMargin

/-- Path lifting from each representative transports both reachability quantifiers in AG EF. -/
theorem openFuture_condensation_iff {S A : Type} (dom : List S) (eqB : S → S → Bool)
    (hEq : BoolEquiv eqB) (cover : ∀ x, x ∈ dom) (P : Process S A)
    (hConst : MicroConstant P eqB) (targets : (MacroBlock dom eqB → Prop) → Prop) (s : S) :
    let q := condense dom eqB hEq cover
    OpenFuture (condensedProcess dom eqB hEq cover P) targets (q s) ↔
      OpenFuture P (liftTargets q targets) s := by
  let q := condense dom eqB hEq cover
  let Q := condensedProcess dom eqB hEq cover P
  have project {x y : S} : Reach P x y → Reach Q (q x) (q y) :=
    fun ⟨w, hw⟩ => ⟨w, condensedProcess_trace_of_micro dom eqB hEq cover P hw⟩
  have lift {x : S} {b : MacroBlock dom eqB} : Reach Q (q x) b → ∃ y, Reach P x y ∧ q y = b := by
    rintro ⟨w, hw⟩
    obtain ⟨y, hy, he⟩ := condensedProcess_trace_lift dom eqB hEq cover P hConst hw x rfl
    exact ⟨y, ⟨w, hy⟩, he⟩
  constructor
  · intro h
    exact openFuture_preserved_under_revocable_handoff q h
      (fun x hx => ⟨x, Reach.refl P x, project hx, fun _ => lift⟩)
  · intro h b hb g hg
    obtain ⟨x, hx, rfl⟩ := lift hb
    obtain ⟨y, hy, hgy⟩ := h x hx (fun y => g (q y)) ⟨g, hg, fun _ => Iff.rfl⟩
    exact ⟨q y, project hy, hgy⟩

/-- The reserve test uses the joint debit and the upkeep of the proposed observation. -/
def w3FitsReserve (O : GenerativeViability.Partition (Bool × Bool)) : Prop :=
  ∀ x, x ∈ dom4 → EndogenousHeadroomDP.ExtLe
    (EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs x))) (.fin 5)

/-- At the closed-loop W3 quotient, the condensed process has an open future (`AG EF`) for a macro
target family exactly when the micro process has one for the lifted family; the harm-aware
observation `w3OHarmCond` fits the reserve; and every observation that fits the reserve summarizes
those open futures with zero error. -/
theorem w3_affordable_observation_decodes_open_futures :
    let q := condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4
    let P := Assurance.ofMap (fun s (_ : Unit) => w3ClosedMicroStep s)
    let live := fun targets => OpenFuture P (liftTargets q targets)
    (∀ targets s, OpenFuture (condensedProcess dom4 w3HarmEq w3HarmEq_equiv mem_dom4 P)
        targets (q s) ↔ live targets s) ∧
      w3FitsReserve w3OHarmCond ∧
      ∀ O, w3FitsReserve O → ApproxSummary (indMargin live) O.obs 0 := by
  intro q P live
  have hConst : MicroConstant P w3HarmEq := by
    intro x y hxy a t ht
    subst t
    refine ⟨w3ClosedMicroStep y, rfl, (condense_eq_iff _ _ w3HarmEq_equiv mem_dom4 _ _).mp ?_⟩
    rw [w3Closed_exact_commutation_and_lumpable.1 x, w3Closed_exact_commutation_and_lumpable.1 y,
      (condense_eq_iff _ _ w3HarmEq_equiv mem_dom4 x y).mpr hxy]
  have transfer := openFuture_condensation_iff dom4 w3HarmEq w3HarmEq_equiv mem_dom4 P hConst
  refine ⟨transfer, ?_, ?_⟩
  · intro ⟨a, b⟩ _
    cases a <;> cases b <;> decide
  · intro O hO
    apply (approxSummary_zero_recovers_exact _ _).mpr
    apply (Becoming.Kernel.Modal.exactSummary_iff_fibers _ _).mpr
    intro x y hxy targets
    have hEq := (concern_unique_viable_partition_of_dom4 O hO).2 x y (mem_dom4 x) (mem_dom4 y)
    have same := (condense_eq_iff _ _ w3HarmEq_equiv mem_dom4 x y).mpr (hEq.mp hxy)
    exact (transfer targets x).symm.trans (same ▸ transfer targets y)

end OpenConcern.CrossLayerCondensation
