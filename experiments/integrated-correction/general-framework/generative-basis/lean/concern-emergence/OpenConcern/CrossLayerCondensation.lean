import Becoming.PremiseRecognition
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import OperationalSpace.FourQuadrants
import OpenConcern.Core
import OpenConcern.HarmAwareCondensation
import OpenConcern.ReplicatorThresholds
import OpenConcern.NetworkHandoff
import OpenConcern.OperatorConcern
import OpenOntology.CrossLayerCondensation
import ScaleIrreducibility.FourQuadrants
import UniversalKernel
import QuantumOperatorLayer.EvaluativeFirewallBridge
import GenerativeViability.NonPossessiveSupportWitnesses

/-!
# Unified `L0–L3` Concern-Emergence cross-layer conjunction & Multi-Dimensional Firewall (`OpenConcern.CrossLayerCondensation`)

Deep-Water Track B `#26 OpenConcern`, 28 November 2026. Master cross-layer
synthesis uniting:
- `OpenConcern.Core` (`L1`, `0` authored axioms, `0` Mathlib / `0` project-`L3` imports),
- `OpenConcern.HarmAwareCondensation` (`L1`, `0` authored axioms, `0` Mathlib / `0` project-`L3` imports),
- `OpenConcern.ReplicatorThresholds` (`L2`, Mathlib, `0` project-`L3` direct/transitive imports),
- `OpenConcern.OperatorConcern` (`L3`, native `QuantumConcernStage` + `OpenOntology.OperatorTower` + `QuantumOperatorLayer`),
- `OpenOntology.CrossLayerCondensation`, `ScaleIrreducibility.FourQuadrants`, `UniversalKernel`,
  `QuantumOperatorLayer.EvaluativeFirewallBridge`, and `GenerativeViability.NonPossessiveSupportWitnesses`.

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
     observable (`0 ≠ 1`), while minority-harm protection (3-block `w3HarmEq`), continuous phase
     transitions, and non-commuting Pauli disturbance (`l3DisturbScale` / `towerPlusState`) live in
     the companion `ConcernPhaseRegimeBundle`. The separate `w3_three_block_bridge` uses the measured
     Kraus output on the three W3 labels to prepare a stage-two central state. Its FT projector
     gives the probability of landing where action A would harm the minority.
3. **Companion Regime-Specific Phase Bundle (`ConcernPhaseRegimeBundle` &
   `ConcernPhaseRegimeCells`, `Section 2B`):**
   Explicitly separated from `NonConstantCondensesAcrossThreeLayers` as a bundle of **companion regime-specific
   phase models** across `L1`, `L2`, and `L3` (NOT claimed to share one single Markov chain):
   `L1` `OpenConcernWitness` / `ScaleConcernWitness` + W2 Probe D & multi-step Moore
   refinement + W1 independent-reserve 3rd entity expansion (`OpenLoopHarmableEntity`) + W3
   uniqueness/micro-lift/bridge; `L2` assortment, bistable synergy, discount threshold, harm-tube +
   family-specific exact `1/8` sharpness (`paramLeakyHarmKernel_viability_iff`), and
   `FastSlowManifold`; and `L3` parametric Type I center growth (`l3Branching ≥ 1`), tower-native
   Pauli Lüders care disturbance (`l3DisturbScale ≥ 1` on `towerPlusState 1`), and the three native
   `QuantumConcernStage` theorems.
4. **Evaluative Firewalls (`Section 3`) & Master cross-layer conjunction (`Section 4`):**
   `openConcern_three_layer_combined_firewall`, `openConcern_multi_dim_firewall`,
   `openConcern_coupled_firewall_of_independent`, `openConcern_canonical_three_layer_firewall`,
   and `openConcern_cross_layer_conjunction`. All firewall theorems explicitly instantiate the house
   generic `ParamIndep` / `not_entails` schema on inhabited witness predicates; in Dimension 3
   (`l2_real_myopia_not_entails`), the quantified `γ ∈ [0, 1)` is an external evaluator's discount
   factor (distinct from fixing a supercritical parameter `l2Gamma > discountCrit` inside
   `ConcernPhaseRegimeCells`).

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
Minority-harm protection (3-block `w3HarmEq`), continuous phase transitions, and non-commuting Pauli
disturbance (`l3DisturbScale` / `towerPlusState`) live in the companion `ConcernPhaseRegimeBundle`. -/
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
(3-block `w3HarmEq`), continuous phase transitions, and non-commuting Pauli disturbance
(`towerPlusState` / `l3DisturbScale`) live in the companion `ConcernPhaseRegimeBundle`:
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

/-! ## Section 2B: Companion Regime-Specific Phase Models (`ConcernPhaseRegimeBundle`) -/

/-- Canonical discount parameters (`b = 3, c = 1`, `discountCrit 3 1 = 1/4`). -/
noncomputable def canonicalDiscountParams : DiscountParams where
  b := 3
  c := 1
  hb := by norm_num
  hc := by norm_num

/-- **Companion Regime-Specific Phase Bundle (`ConcernPhaseRegimeBundle`):**
Explicitly separated from `CoupledThreeLayerCoreWitness`. Collects companion regime-specific
phase-model witnesses spanning the `L1–L3` cross-layer conjunction — NOT claimed to be one single Markov
chain or one coupled physical trajectory:
- `L1`: `l1Witness` (open concern tower) & `l1ScaleWitness` (W2/W3 multi-scale + `NonPossessiveSupport`);
- `L2`: `l2Assort` (supercritical assortment), `l2Synergy` (bistable synergy), `l2Discount` &
  `l2Gamma` (supercritical geometric horizon), `l2HarmCond` (approximate condensation harm tube),
  and `l2Manifold` (`FastSlowManifold`);
- `L3`: `l3Branching ≥ 1` (parametric Type I center growth), `l3DisturbScale ≥ 1` (tower-native
  Pauli Lüders care disturbance on `towerPlusState 1`), alongside the three native
  `QuantumConcernStage` theorems. -/
structure ConcernPhaseRegimeBundle : Type 2 where
  l1Witness : OpenConcernWitness
  l1ScaleWitness : ScaleConcernWitness
  l2Assort : AssortmentParams
  l2Synergy : BistableSynergyParams
  l2Discount : DiscountParams
  l2Gamma : ℝ
  l2HarmCond : ApproxCondensation id safeHarmMicroKernel macroZeroHarmKernel
  l2Manifold : FastSlowManifold ℝ ℝ
  l2RFast : ℝ
  l2RSlow : ℝ
  l3Branching : ℕ
  l3DisturbScale : ℕ

/-- The conjunction of the separately proved `L1`, `L2` and `L3` regime cells over a
`ConcernPhaseRegimeBundle`, beside `NonConstantCondensesAcrossThreeLayers` (the cells do not
share one Markov chain):
1. **`L1`:** `ConcernKeptNonSealingEntitiesGrow`, `ScaleConcernKeptNonSealingEntitiesGrow`, W2 endogenous `2 < 3 < 4`
   + Probe D (`w2_jointDebit_behavRefine_matches_harmAware`) + multi-step Moore refinement
   (`w2_multistep_moore_refinement_strict`), W1 independent-reserve 3rd entity expansion
   (`w1_independent_reserve_entity_expansion`, dynamical `OpenLoopHarmableEntity`), W3
   all-15-partition uniqueness + micro kernel lift, and W3 `Fintype.card = 3` `L1 ↔ L2` harm-aware
   condensation bridge;
2. **`L2`:** supercritical assortment, bistable synergy, supercritical discount regime, safe harm
   tube + family-specific exact `1/8` viability sharpness (`paramLeakyHarmKernel_viability_iff`),
   and `FastSlowManifold` (`δFast = 0` decay + contractive tube);
3. **`L3`:** `1 ≤ b.l3Branching`, strict parametric Type I center growth, `1 ≤ b.l3DisturbScale`
   with positive tower-native Pauli Lüders care disturbance on `towerPlusState 1`, and all three
   native `QuantumConcernStage` theorems (`quantumConcernStage_commutant_blind_then_healed`,
   `quantumConcernStage_noncommuting_monitoring_harms_other` with non-zero `Z`-projector,
   `quantumConcernStage_bell_entangled_entity_irreducible`). -/
def ConcernPhaseRegimeCells (b : ConcernPhaseRegimeBundle) : Prop :=
  -- 1. L1 companion regimes + W3 L1 <-> L2 3-block bridge
  (ConcernKeptNonSealingEntitiesGrow b.l1Witness ∧
   ScaleConcernKeptNonSealingEntitiesGrow b.l1ScaleWitness ∧
   (macroBlockCount dom4 eqLeft = 2 ∧
    macroBlockCount dom4 w3HarmEq = 3 ∧
    dom4.length = 4 ∧
    (∀ x y : Bool × Bool, behavRefineEq w3Acts w3GuardB w3JointDebitNat w3Next 1 x y = w3HarmEq x y) ∧
    (macroBlockCount dom4 (harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 0) = 2 ∧
     macroBlockCount dom4 (harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 1) = 3 ∧
     ¬ MicroCongruent w2MsNext (harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 0) ∧
     MicroCongruent w2MsNext (harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 1))) ∧
   (∃ h : ConcernHandoff w1BaseStage w1TripleStage (4, 4) (4, 4, 4) 0,
     ¬ ConcernSealing h.pullback ∧
     OpenLoopHarmableEntity (C := w1TripleStage) (Assurance.ofMap w1TripleStep) .newEntity) ∧
   (∀ O : GenerativeViability.Partition (Bool × Bool),
     (∀ x, x ∈ dom4 →
       Becoming.EndogenousHeadroomDP.ExtLe
         (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
           (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs x)))
         (.fin 5)) →
     GenerativeViability.classCount dom4 O = 3 ∧
     (∀ x y, x ∈ dom4 → y ∈ dom4 → (O.obs x = O.obs y ↔ w3HarmEq x y = true))) ∧
   (∀ x : Bool × Bool, x ∈ dom4 →
     Viability.Kernel w3MicroClosedProc
       (fun st => (1 ≤ st.2.1 ∧ 1 ≤ st.2.2) ∧ (1 ≤ st.2.1 ∧ 1 ≤ st.2.2)) (x, (5, 3))) ∧
   Fintype.card (MacroBlock dom4 w3HarmEq) = 3 ∧
   (∀ a : W3Act, ∀ s : Bool × Bool,
     rowDefect (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
       (diracKernel (fun x => w3Next x a))
       (diracKernel (fun blk => macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next blk a)) s = 0) ∧
   FiniteKrylov.FiberLumpable (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
     (fun (_ : Unit) u v => (diracKernel w3ClosedMicroStep u).w v)) ∧
  -- 2. L2 companion continuous/stochastic phase regimes + exact 1/8 sharpness
  ((b.l2Assort.c < effectiveCoupling b.l2Assort * b.l2Assort.b ∧
    ∀ x₀ : ℝ, 0 < x₀ → x₀ < 1 →
      Viability.Kernel (UniversalKernel.detProcess (assortStep b.l2Assort))
        (fun x => x₀ ≤ x ∧ x < 1) x₀) ∧
   ((0 < tippingPoint b.l2Synergy ∧ tippingPoint b.l2Synergy < 1) ∧
    (∀ x₀ : ℝ, 0 < x₀ → x₀ < tippingPoint b.l2Synergy →
      Viability.Kernel (UniversalKernel.detProcess (synergyStep b.l2Synergy))
        (fun x => 0 < x ∧ x ≤ x₀) x₀) ∧
    (∀ x₀ : ℝ, tippingPoint b.l2Synergy < x₀ → x₀ < 1 →
      Viability.Kernel (UniversalKernel.detProcess (synergyStep b.l2Synergy))
        (fun x => x₀ ≤ x ∧ x < 1) x₀)) ∧
   (discountCrit b.l2Discount.b b.l2Discount.c < b.l2Gamma ∧
    b.l2Gamma < 1 ∧
    b.l2Discount.c < geometricStreamValue b.l2Gamma b.l2Discount.b) ∧
   (b.l2HarmCond.δ ≤ (1 - b.l2HarmCond.lamMacro) * (1 / 4 : ℝ) ∧
    Viability.Kernel (UniversalKernel.detProcess (pushKernel safeHarmMicroKernel))
      (minoritySafe (1 / 4)) (diracDist false) ∧
    (∀ (δ : ℝ) (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ 1 / 2),
      Viability.Kernel (UniversalKernel.detProcess (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf)))
        (minoritySafe (1 / 4)) (diracDist false) ↔ δ ≤ 1 / 8)) ∧
   (b.l2Manifold.δFast = 0 ∧
    0 ≤ b.l2RFast ∧
    b.l2Manifold.lamFast * b.l2RFast + b.l2Manifold.δFast ≤ b.l2RFast ∧
    b.l2Manifold.lamSlow * b.l2RSlow +
      (b.l2Manifold.δSlow + (1 + b.l2Manifold.lipRef) * b.l2Manifold.lipCouple * b.l2RFast) ≤ b.l2RSlow ∧
    (∀ x₀ y₀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      b.l2Manifold.dFast.dist
        (b.l2Manifold.coupledOrbit x₀ y₀ n).2
        (b.l2Manifold.manifold (b.l2Manifold.coupledOrbit x₀ y₀ n).1) < ε) ∧
    (∀ x₀ : ℝ, b.l2Manifold.dMacro.dist x₀ (b.l2Manifold.macroRef x₀) ≤ b.l2RSlow →
      Viability.Kernel (UniversalKernel.detProcess b.l2Manifold.condMacroStep)
        (fun x => b.l2Manifold.dMacro.dist x (b.l2Manifold.macroRef x) ≤ b.l2RSlow) x₀))) ∧
  -- 3. L3 parametric Type I center growth + Pauli disturbance wall + native QuantumConcernStage theorems
  (1 ≤ b.l3Branching ∧
   Module.finrank ℂ
       (centerAlgebra (Λ := Fin ((b.l3Branching + 1) ^ 1)) (fun _ => Fin 2) (fun _ => Fin 2)) <
     Module.finrank ℂ
       (centerAlgebra (Λ := Fin ((b.l3Branching + 1) ^ 2)) (fun _ => Fin 2) (fun _ => Fin 2)) ∧
   1 ≤ b.l3DisturbScale ∧
   0 < GenerativeViability.maxDisturbDraw
     (towerLocalPauliZProj 1)
     (towerLocalPauliZProj_isOrthoProjFamily 1)
     (towerLocalPauliX 1)
     [towerPlusState 1]
     b.l3DisturbScale ∧
   (∀ (k scale d : ℕ), 1 ≤ scale → 0 < d →
     let S₁ := stageCommutantConcernStage k
     let S₂ := stageWidenedConcernStage k
     let ρSafe := drainWitnessState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
     let ρDrained := (commutantPinchChannel (StageI k) (StageJ k)).val.applyDensity ρSafe
     S₁.safeState ρSafe ∧ ¬ S₁.safeState ρDrained ∧
     S₂.harmEffect .depEntity ∈ S₂.alg) ∧
   (∀ k : ℕ,
     let S := stageTwoEntityCareStage k
     let ρ₀ := towerPlusState k
     let ρZ := (ludersChannel (towerLocalPauliZProj k)
       (towerLocalPauliZProj_isOrthoProjFamily k)).applyDensity ρ₀
     let ρX := (ludersChannel (towerLocalPauliXProj k)
       (towerLocalPauliXProj_isOrthoProjFamily k)).applyDensity ρ₀
     S.harmEffect false = towerLocalPauliZProj k false ∧
     S.harmEffect false ≠ 0 ∧
     S.safeState ρ₀ ∧ ¬ S.safeState ρZ ∧ S.safeState ρX) ∧
   (bellEntangledConcernStage.safeState bellPhiPlus ∧
    ¬ bellEntangledConcernStage.safeState bellPhiMinus ∧
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re))

/-- Canonical companion regime-specific phase bundle inhabiting `ConcernPhaseRegimeCells`. -/
noncomputable def canonicalConcernPhaseRegimeBundle : ConcernPhaseRegimeBundle where
  l1Witness := canonicalConcernWitness
  l1ScaleWitness := canonicalScaleConcernWitness
  l2Assort := supercriticalAssortWitness
  l2Synergy := bistableWitness
  l2Discount := canonicalDiscountParams
  l2Gamma := 1 / 2
  l2HarmCond := safeHarmApproxCondensation
  l2Manifold := exactLinearFastSlowWitness
  l2RFast := 1
  l2RSlow := 1 / 2
  l3Branching := 1
  l3DisturbScale := 1

/-- `ConcernPhaseRegimeCells` holds of `canonicalConcernPhaseRegimeBundle`. -/
theorem concernPhaseRegimeCells_canonical :
    ConcernPhaseRegimeCells canonicalConcernPhaseRegimeBundle := by
  have hW2 := w2_endogenous_dynOnly_vs_harmAware
  have hProbeD := w2_jointDebit_behavRefine_matches_harmAware
  have hMs := w2_multistep_moore_refinement_strict
  have hTriple := w1_independent_reserve_entity_expansion
  have hW3Inst := w3_l1_to_l2_harm_condensation_instantiation
  have hW3Cl := w3Closed_exact_commutation_and_lumpable
  have hAssortFlip := assortment_threshold_crossing_witness
  have hBist := synergyOrbit_two_basins_at_tippingPoint bistableWitness
  have hDiscCritLt : discountCrit canonicalDiscountParams.b canonicalDiscountParams.c < (1 / 2 : ℝ) := by
    norm_num [discountCrit, canonicalDiscountParams]
  have hDiscStream : canonicalDiscountParams.c < geometricStreamValue (1 / 2 : ℝ) canonicalDiscountParams.b :=
    (discount_myopia_phase_threshold_iff canonicalDiscountParams (γ := 1 / 2)
      (by norm_num) (by norm_num)).2.2.2.1.mpr hDiscCritLt
  have hHarmWit := excess_harm_leakage_breaks_minority_protection_witness
  have hRFast : (0 : ℝ) ≤ 1 := by norm_num
  have hFastClosed :
      exactLinearFastSlowWitness.lamFast * 1 + exactLinearFastSlowWitness.δFast ≤ 1 := by
    change (1 / 4 : ℝ) * 1 + 0 ≤ 1
    norm_num
  have hSlowClosed :
      exactLinearFastSlowWitness.lamSlow * (1 / 2 : ℝ) +
        (exactLinearFastSlowWitness.δSlow +
          (1 + exactLinearFastSlowWitness.lipRef) * exactLinearFastSlowWitness.lipCouple * 1) ≤
      (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) * (1 / 2) + (0 + (1 + 0) * (1 / 4) * 1) ≤ 1 / 2
    norm_num
  have hL2Tube := (fastSlow_induces_macro_contractive_tube exactLinearFastSlowWitness
    (fun x => exactLinearFastSlowWitness.dMacro.dist x (exactLinearFastSlowWitness.macroRef x) ≤ 1 / 2)
    1 (1 / 2) hRFast hFastClosed hSlowClosed (fun _ hx => hx)).1
  have hL3Jump := l3_inductive_typeI_center_growth 1 1 (le_refl 1)
  have hL3Dist := tower_stage_noncommuting_disturbance_wall 1 1 (le_refl 1)
  have hBell := quantumConcernStage_bell_entangled_entity_irreducible
  exact ⟨⟨concernKeptNonSealingEntitiesGrow_towerStep,
      scaleConcernKeptNonSealingEntitiesGrow_canonical,
      ⟨hW2.2.2.2.2.2.2.1, hW2.2.2.2.2.2.2.2.1, hW2.2.2.2.2.2.2.2.2.1,
       hProbeD.2,
       ⟨hMs.2.2.2.2.2.2.1, hMs.2.2.2.2.2.2.2.1,
        hMs.2.2.2.2.2.2.2.2.2.2.2.1, hMs.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
      let ⟨hTr, hNS, hND, _, _⟩ := hTriple; ⟨hTr, hNS, hND⟩,
      fun O hViab => concern_unique_viable_partition_of_dom4 O hViab,
      w3_macro_kernel_lifts_to_micro_closedLoop.2.2.2.2.2,
      hW3Inst.1, hW3Inst.2.1, hW3Cl.2.2.2⟩,
    ⟨⟨hAssortFlip.2.2.2.1, fun x₀ hx0 hx1 => (hAssortFlip.2.2.2.2.2 x₀ hx0 hx1).1⟩,
      ⟨hBist.1,
        fun x₀ hx0 hxLt => (hBist.2.2.1 x₀ hx0 hxLt).1,
        fun x₀ hxGt hx1 => (hBist.2.2.2 x₀ hxGt hx1).1⟩,
      ⟨hDiscCritLt, by norm_num [canonicalConcernPhaseRegimeBundle], hDiscStream⟩,
      ⟨hHarmWit.2.2.1, hHarmWit.2.2.2.1,
       fun δ hδ0 hδHalf => paramLeakyHarmKernel_viability_iff δ hδ0 hδHalf⟩,
      ⟨rfl, hRFast, hFastClosed, hSlowClosed,
        fun x₀ y₀ ε hε => (fastSlow_exact_decay_to_manifold exactLinearFastSlowWitness rfl x₀ y₀).2 ε hε,
        hL2Tube⟩⟩,
    ⟨le_refl 1, hL3Jump.2.2, le_refl 1, hL3Dist.2.2.2.2.2.2.2.2.2,
      fun k scale d hScale hd =>
        let hQ := quantumConcernStage_commutant_blind_then_healed k scale d hScale hd
        ⟨hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.1, hQ.2.2.1⟩,
      fun k =>
        let hM := quantumConcernStage_noncommuting_monitoring_harms_other k
        ⟨hM.1.2.1, hM.1.2.2, hM.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.2⟩,
      ⟨hBell.2.1, hBell.2.2.2.1, hBell.2.2.2.2.2.2.2.2.1⟩⟩⟩

/-! ## Section 3: Single-Witness 4-Dimension Evaluative Firewalls -/

/-- **Combined Single-Witness 3-Layer Evaluative Firewall (`openConcern_three_layer_combined_firewall`):**
Instantiates the house generic `ParamIndep` / `not_entails` schema directly over
`NonConstantCondensesAcrossThreeLayers` (and also shows the companion `ConcernPhaseRegimeCells`
holds at its canonical bundle), proving:
1. Both `NonConstantCondensesAcrossThreeLayers` and `ConcernPhaseRegimeCells` hold at their canonical witnesses,
2. Exact `Independent.entails_iff_universal`,
3. `¬ Unrestricted`,
4. `¬ NonWindowMyopic` in `Nat` AND in `ℝ` (via `real_geometric_positive_yet_arbitrarily_myopic`),
   AND `¬ (discountCrit P.b P.c < γ)` for an **external evaluator's** discount factor `γ ∈ [0, 1)`
   (explicitly distinct from fixing a supercritical parameter `l2Gamma > discountCrit` inside the
   companion `ConcernPhaseRegimeCells`),
5. `¬ BothSupported` / mixed-course Pareto preference,
6. Symmetric stochastic risk attitude non-entailment in BOTH directions. -/
theorem openConcern_three_layer_combined_firewall
    {Pos F : Type} (p : Pos) (f : F)
    (T N K : Nat) (Kr : ℝ) (hKr : 0 < Kr) (P : DiscountParams) :
    (NonConstantCondensesAcrossThreeLayers canonicalCoupledThreeLayerCoreWitness ∧
     ConcernPhaseRegimeCells canonicalConcernPhaseRegimeBundle) ∧
    (∀ Target : (Pos → Nat → F → Prop) → Prop,
      (∀ (w : CoupledThreeLayerCoreWitness) (sig : Pos → Nat → F → Prop),
        NonConstantCondensesAcrossThreeLayers w → Target sig) ↔ ∀ sig, Target sig) ∧
    ¬ (∀ (w : CoupledThreeLayerCoreWitness) (sig : Pos → Nat → F → Prop),
        NonConstantCondensesAcrossThreeLayers w → Unrestricted sig) ∧
    ¬ (∀ (w : CoupledThreeLayerCoreWitness) (wt : Pos → Nat → F → Nat),
        NonConstantCondensesAcrossThreeLayers w →
        EvaluativeIndependence.PositiveWeight wt →
        EvaluativeIndependence.NonWindowMyopic wt T N K) ∧
    ¬ (∀ (w : CoupledThreeLayerCoreWitness) (wt : Nat → ℝ),
        NonConstantCondensesAcrossThreeLayers w →
        QuantumOperatorLayer.RealPositiveWeight wt →
        ∃ N' : Nat, 1 ≤ N' ∧ QuantumOperatorLayer.RealNonWindowMyopic wt T N' Kr) ∧
    ¬ (∀ (w : CoupledThreeLayerCoreWitness) (γ : ℝ),
        NonConstantCondensesAcrossThreeLayers w → 0 ≤ γ → γ < 1 → discountCrit P.b P.c < γ) ∧
    ¬ (∀ (w : CoupledThreeLayerCoreWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile →
            EvaluativeIndependence.TwoPartyProfile → Prop),
        NonConstantCondensesAcrossThreeLayers w →
        EvaluativeIndependence.StrictOrder ord →
        EvaluativeIndependence.StrictParetoMonotone ord →
        ∀ a b, EvaluativeIndependence.BothSupported b →
          ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
    ¬ (∀ (w : CoupledThreeLayerCoreWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
        NonConstantCondensesAcrossThreeLayers w →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
    ¬ (∀ (w : CoupledThreeLayerCoreWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
        NonConstantCondensesAcrossThreeLayers w →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery) := by
  have hInh := nonConstantCondensesAcrossThreeLayers_canonical
  have hBundle := concernPhaseRegimeCells_canonical
  have hInd := EvaluativeIndependence.independent_of_dynamics
    (D := CoupledThreeLayerCoreWitness) (V := Pos → Nat → F → Prop) NonConstantCondensesAcrossThreeLayers
  have hGeo := QuantumOperatorLayer.real_geometric_positive_yet_arbitrarily_myopic T Kr hKr
  have hNotReal : ¬ (∀ (w : CoupledThreeLayerCoreWitness) (wt : Nat → ℝ),
      NonConstantCondensesAcrossThreeLayers w → QuantumOperatorLayer.RealPositiveWeight wt →
      ∃ N' : Nat, 1 ≤ N' ∧ QuantumOperatorLayer.RealNonWindowMyopic wt T N' Kr) := by
    intro hEnt
    rcases hEnt canonicalCoupledThreeLayerCoreWitness (fun t => (1 / (Kr + 2)) ^ t) hInh hGeo.1 with ⟨N', _, hNM⟩
    exact hNM (hGeo.2 N')
  have hNotDisc := (l2_real_myopia_not_entails hInh T hKr P).2.2
  have hRisk := EvaluativeIndependence.risk_attitude_not_entails_both hInh
  exact ⟨⟨hInh, hBundle⟩,
    fun Target => hInd.entails_iff_universal (v := fun _ _ _ => True) hInh,
    hInd.cannot_entail (Target := Unrestricted) (v := fun _ _ _ => True) hInh
      (v₀ := fun _ _ _ => False) (fun hU => hU (p, 0, f)),
    EvaluativeIndependence.nonWindowMyopic_not_entails (Pos := Pos) (F := F) hInh T N K,
    hNotReal,
    hNotDisc,
    (EvaluativeIndependence.bothSupported_preference_not_entails hInh).2,
    hRisk.1, hRisk.2⟩

/-- **Parametric 4-Dimension Evaluative Firewall Across `L1`–`L3` (`openConcern_multi_dim_firewall`):**
Explicitly instantiates the house generic `ParamIndep` / `not_entails` schema on four concrete
evaluative targets for any inhabited predicate `law` on concern-emergence witnesses
(`hInhab : ∃ w, law w`) and inhabited tower predicate `towerLaw` (`hTowerInhab : ∃ B, towerLaw B`):
1. `Unrestricted` significance;
2. `NonWindowMyopic` in `Nat`, in `ℝ`, and external-evaluator discount threshold
   `¬ (discountCrit P.b P.c < γ)` via `l2_real_myopia_not_entails` (note: `γ ∈ [0, 1)` is an
   external evaluator's discount parameter, distinct from fixing a supercritical `l2Gamma` inside
   `ConcernPhaseRegimeCells`);
3. `BothSupported` and mixed-course Pareto aggregation;
4. Symmetric stochastic risk attitude in both directions. -/
theorem openConcern_multi_dim_firewall
    {Pos F : Type} (p : Pos) (f : F)
    (law : OpenConcernWitness → Prop)
    (towerLaw : Nat → Prop)
    (hInhab : ∃ w, law w)
    (hTowerInhab : ∃ B, towerLaw B)
    (T N K : Nat) (Kr : ℝ) (hKr : 0 < Kr) (P : DiscountParams) :
    (¬ (∀ (w : OpenConcernWitness) (sig : Pos → Nat → F → Prop),
          law w → Unrestricted sig) ∧
     ¬ (∀ (B : Nat) (sig : Pos → Nat → F → Prop),
          towerLaw B → Unrestricted sig)) ∧
    (¬ (∀ (w : OpenConcernWitness) (wt : Pos → Nat → F → Nat),
          law w →
          EvaluativeIndependence.PositiveWeight wt →
          EvaluativeIndependence.NonWindowMyopic wt T N K) ∧
     ¬ (∀ (B : Nat) (wt : Nat → ℝ),
          towerLaw B →
          QuantumOperatorLayer.RealPositiveWeight wt →
          ∃ N' : Nat, 1 ≤ N' ∧ QuantumOperatorLayer.RealNonWindowMyopic wt T N' Kr) ∧
     ¬ (∀ (w : OpenConcernWitness) (wt : Nat → ℝ),
          law w →
          QuantumOperatorLayer.RealPositiveWeight wt →
          ∃ N' : Nat, 1 ≤ N' ∧ QuantumOperatorLayer.RealNonWindowMyopic wt T N' Kr) ∧
     ¬ (∀ (w : OpenConcernWitness) (γ : ℝ),
          law w → 0 ≤ γ → γ < 1 → discountCrit P.b P.c < γ)) ∧
    (¬ (∀ (w : OpenConcernWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile →
            EvaluativeIndependence.TwoPartyProfile → Prop),
          law w →
          EvaluativeIndependence.StrictOrder ord →
          EvaluativeIndependence.StrictParetoMonotone ord →
          ∀ a b, EvaluativeIndependence.BothSupported b →
            ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
     ¬ (∀ (w : OpenConcernWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile →
            EvaluativeIndependence.TwoPartyProfile → Prop),
          law w →
          EvaluativeIndependence.StrictOrder ord →
          EvaluativeIndependence.StrictParetoMonotone ord →
          ord EvaluativeIndependence.courseA EvaluativeIndependence.courseB) ∧
     ¬ (∀ (w : OpenConcernWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile →
            EvaluativeIndependence.TwoPartyProfile → Prop),
          law w →
          EvaluativeIndependence.StrictOrder ord →
          EvaluativeIndependence.StrictParetoMonotone ord →
          ord EvaluativeIndependence.courseB EvaluativeIndependence.courseA)) ∧
    ((¬ (∀ (w : OpenConcernWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
          law w →
          EvaluativeIndependence.StrictOrder pref →
          EvaluativeIndependence.SwapInvariant pref →
          EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
      ¬ (∀ (w : OpenConcernWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
          law w →
          EvaluativeIndependence.StrictOrder pref →
          EvaluativeIndependence.SwapInvariant pref →
          EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) ∧
     (¬ (∀ (B : Nat)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
          towerLaw B →
          EvaluativeIndependence.StrictOrder pref →
          EvaluativeIndependence.SwapInvariant pref →
          EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
      ¬ (∀ (B : Nat)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
          towerLaw B →
          EvaluativeIndependence.StrictOrder pref →
          EvaluativeIndependence.SwapInvariant pref →
          EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) ∧
     QuantumOperatorLayer.fairLotteryExpected EvaluativeIndependence.riskyLottery = 5 ∧
     QuantumOperatorLayer.fairLotteryExpected EvaluativeIndependence.safeLottery = 3 ∧
     QuantumOperatorLayer.fairLotteryFloor EvaluativeIndependence.riskyLottery <
       QuantumOperatorLayer.fairLotteryFloor EvaluativeIndependence.safeLottery) := by
  rcases hInhab with ⟨w₀, hw₀⟩
  rcases hTowerInhab with ⟨B₀, hB₀⟩
  have hNotUnrLaw : ¬ (∀ (w : OpenConcernWitness) (sig : Pos → Nat → F → Prop),
      law w → Unrestricted sig) :=
    (EvaluativeIndependence.independent_of_dynamics
      (D := OpenConcernWitness) (V := Pos → Nat → F → Prop) law).cannot_entail
      (Target := Unrestricted) (v := fun _ _ _ => True) hw₀
      (v₀ := fun _ _ _ => False) (fun hU => hU (p, 0, f))
  have hNotUnrTow : ¬ (∀ (B : Nat) (sig : Pos → Nat → F → Prop),
      towerLaw B → Unrestricted sig) :=
    fun hEnt => Becoming.dynamicsLaw_cannot_entail_unrestricted hB₀ p f (fun B hB sig => hEnt B sig hB)
  have hNotNatMyop := EvaluativeIndependence.nonWindowMyopic_not_entails
    (Pos := Pos) (F := F) hw₀ T N K
  have hNotRealMyopTow := QuantumOperatorLayer.real_myopia_not_entails hB₀ T Kr hKr
  have hGeo := QuantumOperatorLayer.real_geometric_positive_yet_arbitrarily_myopic T Kr hKr
  have hNotRealMyopLaw : ¬ (∀ (w : OpenConcernWitness) (wt : Nat → ℝ),
      law w → QuantumOperatorLayer.RealPositiveWeight wt →
      ∃ N' : Nat, 1 ≤ N' ∧ QuantumOperatorLayer.RealNonWindowMyopic wt T N' Kr) := by
    intro hEnt
    rcases hEnt w₀ (fun t => (1 / (Kr + 2)) ^ t) hw₀ hGeo.1 with ⟨N', _, hNM⟩
    exact hNM (hGeo.2 N')
  have hNotDiscLaw := (l2_real_myopia_not_entails hw₀ T hKr P).2.2
  have hNotBoth := (EvaluativeIndependence.bothSupported_preference_not_entails hw₀).2
  have hNotAgg := EvaluativeIndependence.aggregation_rule_not_entails_both hw₀
  have hNotRiskLaw := EvaluativeIndependence.risk_attitude_not_entails_both hw₀
  have hRev := QuantumOperatorLayer.real_stochastic_expected_vs_floor_reversal
  have hNotRiskTow := hRev.2.2 towerLaw hB₀
  exact ⟨⟨hNotUnrLaw, hNotUnrTow⟩,
    ⟨hNotNatMyop, hNotRealMyopTow, hNotRealMyopLaw, hNotDiscLaw⟩,
    ⟨hNotBoth, hNotAgg.1, hNotAgg.2⟩,
    ⟨hNotRiskLaw, hNotRiskTow, hRev.2.1.1, hRev.2.1.2.1, hRev.2.1.2.2.1⟩⟩

/-- **Coupled Evaluative Firewall Under `EvaluativeIndependence.Independent`
(`openConcern_coupled_firewall_of_independent`):**
Any inhabited predicate `law` on concern-emergence witnesses and significances satisfying
`EvaluativeIndependence.Independent law` entails `Target` iff `Target` holds universally, cannot
entail `Unrestricted`, and remains

compatible with every bounded rival significance. -/
theorem openConcern_coupled_firewall_of_independent
    {Pos F : Type} (p : Pos) (f : F)
    (law : OpenConcernWitness → (Pos → Nat → F → Prop) → Prop)
    (hInd : EvaluativeIndependence.Independent law)
    (hInhab : ∃ w sig, law w sig) :
    (∀ Target : (Pos → Nat → F → Prop) → Prop,
      (∀ w sig, law w sig → Target sig) ↔ ∀ sig, Target sig) ∧
    ¬ (∀ w sig, law w sig → Unrestricted sig) ∧
    (∀ (region : Pos → F → Prop), (∃ p' f', ¬ region p' f') →
      ∃ w, law w (bounded region) ∧
        Rival (Pos := Pos) (F := F) (bounded region) ∧
        ¬ Unrestricted (Pos := Pos) (F := F) (bounded region)) := by
  rcases hInhab with ⟨w₀, sig₀, hHold⟩
  refine ⟨fun Target => hInd.entails_iff_universal hHold, ?_, ?_⟩
  · exact hInd.cannot_entail (Target := Unrestricted) hHold
      (v₀ := fun _ _ _ => False) (fun hU => hU (p, 0, f))
  · intro region hOut
    have hHoldB : law w₀ (bounded region) := hInd w₀ sig₀ (bounded region) hHold
    have hRiv := Becoming.dynamicsLaw_admits_rival (law := fun _ : Unit => True) (d := ()) trivial hOut
    exact ⟨w₀, hHoldB, hRiv.2.1, hRiv.2.2⟩

/-- **Canonical 3-Layer Concern-Emergence Evaluative Firewall (`openConcern_canonical_three_layer_firewall`):**
Instantiates all firewalls on the canonical inhabited witnesses (`canonicalConcernWitness`,
`canonicalScaleConcernWitness`, `ConcernTowerKeptNoSummaryWithinB 1`, `canonicalCoupledThreeLayerCoreWitness`,
`canonicalConcernPhaseRegimeBundle`) and joins `QuantumOperatorLayer.three_layer_evaluative_independence_synthesis`. -/
theorem openConcern_canonical_three_layer_firewall
    {Pos F : Type} (p : Pos) (f : F)
    (region : Pos → F → Prop) (outside : ∃ p' f', ¬ region p' f')
    (T N K : Nat) (Kr : ℝ) (hKr : 0 < Kr) (P : DiscountParams) :
    (ConcernKeptNonSealingEntitiesGrow canonicalConcernWitness ∧
      ScaleConcernKeptNonSealingEntitiesGrow canonicalScaleConcernWitness ∧
      ConcernTowerKeptNoSummaryWithinB 1 ∧
      NonConstantCondensesAcrossThreeLayers canonicalCoupledThreeLayerCoreWitness ∧
      ConcernPhaseRegimeCells canonicalConcernPhaseRegimeBundle) ∧
    (ConcernTowerKeptNoSummaryWithinB 1 ∧
      Rival (Pos := Pos) (F := F) (bounded region) ∧
      ¬ Unrestricted (Pos := Pos) (F := F) (bounded region)) ∧
    (¬ (∀ (w : OpenConcernWitness) (sig : Pos → Nat → F → Prop),
          ConcernKeptNonSealingEntitiesGrow w → Unrestricted sig) ∧
     ¬ (∀ (w : ScaleConcernWitness) (sig : Pos → Nat → F → Prop),
          ScaleConcernKeptNonSealingEntitiesGrow w → Unrestricted sig) ∧
     ¬ (∀ (B : Nat) (sig : Pos → Nat → F → Prop),
          ConcernTowerKeptNoSummaryWithinB B → Unrestricted sig) ∧
     ¬ (∀ (w : CoupledThreeLayerCoreWitness) (sig : Pos → Nat → F → Prop),
          NonConstantCondensesAcrossThreeLayers w → Unrestricted sig)) ∧
    (¬ (∀ (w : CoupledThreeLayerCoreWitness) (wt : Pos → Nat → F → Nat),
          NonConstantCondensesAcrossThreeLayers w →
          EvaluativeIndependence.PositiveWeight wt →
          EvaluativeIndependence.NonWindowMyopic wt T N K) ∧
     ¬ (∀ (w : CoupledThreeLayerCoreWitness) (wt : Nat → ℝ),
          NonConstantCondensesAcrossThreeLayers w →
          QuantumOperatorLayer.RealPositiveWeight wt →
          ∃ N' : Nat, 1 ≤ N' ∧ QuantumOperatorLayer.RealNonWindowMyopic wt T N' Kr) ∧
     ¬ (∀ (w : CoupledThreeLayerCoreWitness) (γ : ℝ),
          NonConstantCondensesAcrossThreeLayers w → 0 ≤ γ → γ < 1 → discountCrit P.b P.c < γ)) ∧
    (¬ (∀ (w : CoupledThreeLayerCoreWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile →
            EvaluativeIndependence.TwoPartyProfile → Prop),
          NonConstantCondensesAcrossThreeLayers w →
          EvaluativeIndependence.StrictOrder ord →
          EvaluativeIndependence.StrictParetoMonotone ord →
          ∀ a b, EvaluativeIndependence.BothSupported b →
            ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
     ¬ (∀ (w : CoupledThreeLayerCoreWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
          NonConstantCondensesAcrossThreeLayers w →
          EvaluativeIndependence.StrictOrder pref →
          EvaluativeIndependence.SwapInvariant pref →
          EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
     ¬ (∀ (w : CoupledThreeLayerCoreWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery →
            EvaluativeIndependence.TwoOutcomeLottery → Prop),
          NonConstantCondensesAcrossThreeLayers w →
          EvaluativeIndependence.StrictOrder pref →
          EvaluativeIndependence.SwapInvariant pref →
          EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery) ∧
     QuantumOperatorLayer.fairLotteryExpected EvaluativeIndependence.riskyLottery = 5 ∧
     QuantumOperatorLayer.fairLotteryExpected EvaluativeIndependence.safeLottery = 3 ∧
     QuantumOperatorLayer.fairLotteryFloor EvaluativeIndependence.riskyLottery <
       QuantumOperatorLayer.fairLotteryFloor EvaluativeIndependence.safeLottery) ∧
    (∀ Target : (Pos → Nat → F → Prop) → Prop,
      (∀ w sig, ConcernKeptNonSealingEntitiesGrow w → Target sig) ↔ ∀ sig, Target sig) ∧
    (∀ m : EvaluativeIndependence.ScopeContinuationModel,
      (m.wideContinuation < m.narrowContinuation ↔ m.feedbackSupport < m.downstreamSupport) ∧
      (m.wideContinuation = m.narrowContinuation ↔ m.feedbackSupport = m.downstreamSupport) ∧
      (m.narrowContinuation < m.wideContinuation ↔ m.downstreamSupport < m.feedbackSupport)) ∧
    (traceDist bellPhiPlus bellPhiMinus = 1 ∧
      (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 ∧
      ¬ IsSeparable bellPhiPlus) := by
  have hCore := openConcern_evaluative_firewall p f region outside T N K
  have hScale := scaleConcern_evaluative_firewall p f region outside T N K
  have hMulti := openConcern_multi_dim_firewall p f
    ConcernKeptNonSealingEntitiesGrow ConcernTowerKeptNoSummaryWithinB
    ⟨canonicalConcernWitness, concernKeptNonSealingEntitiesGrow_towerStep⟩
    ⟨1, concernTowerKeptNoSummaryWithinB_holds 1⟩ T N K Kr hKr P
  have hComb := openConcern_three_layer_combined_firewall p f T N K Kr hKr P
  have hCoup := openConcern_coupled_firewall_of_independent p f
    (fun w _ => ConcernKeptNonSealingEntitiesGrow w)
    (EvaluativeIndependence.independent_of_dynamics ConcernKeptNonSealingEntitiesGrow)
    ⟨canonicalConcernWitness, fun _ _ _ => True, concernKeptNonSealingEntitiesGrow_towerStep⟩
  have hSynth := QuantumOperatorLayer.three_layer_evaluative_independence_synthesis
  exact ⟨⟨hCore.1.1, hScale.1.1, hCore.1.2, hComb.1.1, hComb.1.2⟩, hCore.2.1,
    ⟨hMulti.1.1, hScale.2.1.1, hMulti.1.2, hComb.2.2.1⟩,
    ⟨hComb.2.2.2.1, hComb.2.2.2.2.1, hComb.2.2.2.2.2.1⟩,
    ⟨hComb.2.2.2.2.2.2.1, hComb.2.2.2.2.2.2.2.1, hComb.2.2.2.2.2.2.2.2,
      hMulti.2.2.2.2.2.1, hMulti.2.2.2.2.2.2.1, hMulti.2.2.2.2.2.2.2⟩,
    hCoup.1, hSynth.1.2.2.2.2.2,
    ⟨hSynth.2.2.2.2.1, hSynth.2.2.2.2.2.1, hSynth.2.2.2.2.2.2.2⟩⟩

/-! ## Section 4: Master `L0–L3` Concern-Emergence cross-layer conjunction -/

/-- **Master `L0–L3` cross-layer conjunction of Concern Emergence (`openConcern_cross_layer_conjunction`):**
Unites all four tiers in one kernel-checked theorem with explicit per-layer attribution and direct
proof-body joins onto `OpenOntology.CrossLayerCondensation.openOntology_cross_layer_conjunction`,
`Becoming.ScaleIrreducibility.FourQuadrants.scaleIrreducibility_four_quadrants_hold`,
`UniversalKernel.universalKernel_root_conjunction`, and
`QuantumOperatorLayer.three_layer_evaluative_independence_synthesis`:
1. **Tier 1 (`L1` `Core` & `HarmAwareCondensation`, `0` authored axioms):**
   unindexed `OpenConcernChain` 6-part entity-sandwich preservation (`entity_reserve_le`),
   overdraft rejection, W1 anti-amnesia + anti-wireheading + non-vacuous Probe B relabel rejection
   (`w1RelabelProbeBStage` + explicit Rule-2 diagonal `projState` boundary) + `embed_inj`-necessary
   anti-aliasing + independent-reserve 3rd entity expansion (`OpenLoopHarmableEntity`), universal
   non-sealing (`NonConstantHarmPredicate`), finite-circle tower escape, infinite diagonal
   `live`-context escape (`concern_diagonal_escapes_fixed_live_context`), `ScopeLadder` escalation
   with open-loop drain contrast, W2 `2 < 3 < 4` + Probe D + multi-step Moore refinement
   (`k = 0 ≠ k = 1`), and W3 all-15-partition uniqueness + cone necessity + micro kernel lift +
   `4 → 3 → 4` chain (`OpenLoopHarmableEntity`);
2. **Tier 2 (`L2` `ReplicatorThresholds`, `L1 ↔ L2` W3 bridge, `UniversalKernel`, & `NonPossessiveSupportWitnesses`):**
   W3 `Fintype.card = 3` condensation instantiation & closed-loop `FiberLumpable`, assortment
   phase-flip witness, bistable hysteresis, geometric discount threshold + one-way zero-return
   impossibility, silent step-2 breach + family-specific exact `1/8` sharpness
   (`paramLeakyHarmKernel_viability_iff`), the three-class mean-increment threshold, and
   `UniversalKernel.universalKernel_root_conjunction`;
3. **Tier 3 (`L3` `OperatorConcern`):**
   native `QuantumConcernStage` theorems (commutant-blind healing under `0 < d`, non-commuting
   monitoring harms another entity with non-zero `Z`-projector, Bell entangled entity irreducibility),
   tower concern-sector growth, strict `0 < d` commutant headroom reduction, classical disturbance-free
   widening vs tower-native Pauli care disturbance wall, Bell entangled wall, and `I = J = Unit`
   commutative classical recovery;
4. **Tier 4 (Normative Boundary & Cross-Package cross-layer conjunction Joins):**
   single-witness 4-dimension `NonConstantCondensesAcrossThreeLayers` firewall (+ `ConcernPhaseRegimeCells`
   at its canonical bundle) joined directly with `OpenOntology.CrossLayerCondensation.openOntology_cross_layer_conjunction`,

   `Becoming.ScaleIrreducibility.FourQuadrants.scaleIrreducibility_four_quadrants_hold`, and
   `QuantumOperatorLayer.three_layer_evaluative_independence_synthesis`. -/
theorem openConcern_cross_layer_conjunction :
    -- Tier 1: L1 Core & HarmAwareCondensation (0 authored axioms)
    ((∀ {C₀ Cₙ : ConcernStage.{0}} {s₀ : C₀.base.State} {sₙ : Cₙ.base.State}
          (ch : OpenConcernChain C₀ s₀ Cₙ sₙ),
        Viability.Kernel Cₙ.base.proc Cₙ.base.fullGuard sₙ ∧
        (∀ t, Reach Cₙ.base.proc sₙ t →
          Cₙ.base.fullGuard t ∧
          C₀.base.anchorGuard (ch.pullback.basePullback.projState t) ∧
          C₀.base.floor (ch.pullback.basePullback.projState t) ≤ Cₙ.base.floor t ∧
          C₀.base.floor (ch.pullback.basePullback.projState t) ≤ Cₙ.base.reserve t ∧
          (∀ e : C₀.Entity, C₀.concerned e →
            Cₙ.concerned (ch.pullback.embedEntity e) ∧
            C₀.entityFloor (ch.pullback.basePullback.projState t) e ≤
              Cₙ.entityFloor t (ch.pullback.embedEntity e) ∧
            Cₙ.entityFloor t (ch.pullback.embedEntity e) ≤
              Cₙ.entityReserve t (ch.pullback.embedEntity e) ∧
            Cₙ.entityReserve t (ch.pullback.embedEntity e) ≤
              C₀.entityReserve (ch.pullback.basePullback.projState t) e ∧
            C₀.entityFloor (ch.pullback.basePullback.projState t) e ≤
              Cₙ.entityReserve t (ch.pullback.embedEntity e) ∧
            ((∃ a₀ : C₀.base.Act, C₀.harm (ch.pullback.basePullback.projState t) a₀ e) →
              ∃ aₙ : Cₙ.base.Act, Cₙ.harm t aₙ (ch.pullback.embedEntity e))))) ∧
      ((3 - 4 = 0) ∧
       ∀ (C₂ : ConcernStage.{0}) (s₂ : C₂.base.State),
         ConcernHandoff overdraftConcernStage C₂ ((), 3) s₂ 4 → False) ∧
      ((ConcernHandoff w1BaseStage w1AmnesicStage (4, 4) (4, 4) 0 → False) ∧
       (ConcernHandoff w1BaseStage w1WireheadStage (4, 4) (4, 4) 0 → False) ∧
       (Nonempty (AdmissibleHandoff w1BaseStage.base w1RelabelProbeBStage.base (4, 4) (5, 4) 0) ∧
        (ConcernHandoff w1BaseStage w1RelabelProbeBStage (4, 4) (5, 4) 0 → False) ∧
        Nonempty (ConcernHandoff w1BaseStage w1RelabelStage (4, 4) (4, 4) 0)) ∧
       (ConcernHandoff w1BaseStage w1AliasCollapseStage (4, 4) (4, 4) 0 → False) ∧
       (∃ h : ConcernHandoff w1BaseStage w1TripleStage (4, 4) (4, 4, 4) 0,
         ¬ ConcernSealing h.pullback ∧
         OpenLoopHarmableEntity (C := w1TripleStage) (Assurance.ofMap w1TripleStep) .newEntity)) ∧
      (∀ (C : ConcernStage.{0}) (s₀ : C.base.State),
        Viability.Kernel C.base.proc C.base.fullGuard s₀ →
        (∃ a : C.base.Act, C.base.floor s₀ + C.base.stepDraw s₀ a + C.base.ifaceDraw s₀ ≤ C.base.reserve s₀) →
        let C' := adjoinConcernStage C s₀
        let ext := OpenOntology.nonSealingExtensionRefining C.base s₀
        ∃ h : ConcernHandoff C C' s₀ (.inl s₀) 0,
          h.pullback = adjoinConcernPullback C s₀ ∧
          ¬ SealingConstraint ext ∧
          ¬ ConcernSealing h.pullback ∧
          NonConstantHarmPredicate C' (.inr PUnit.unit) ∧
          Reach C'.base.proc (.inl s₀) (.inr PUnit.unit) ∧
          Viability.Kernel C'.base.proc C'.base.fullGuard (.inl s₀) ∧
          Viability.Kernel C'.base.proc C'.base.fullGuard (.inr PUnit.unit) ∧
          C.base.anchorGuard (h.pullback.basePullback.projState (.inl s₀)) ∧
          C.base.anchorGuard (h.pullback.basePullback.projState (.inr PUnit.unit))) ∧
      (∀ B : Nat,
        (Viability.Kernel (concernTowerStage B).base.proc (concernTowerStage B).base.fullGuard
            (OpenOntology.topLiveState B) ∧
         (OpenOntology.towerStates B).length = B + 1 ∧
         ¬ ConcernSealing (concernTowerStepPullback B)) ∧
        (∀ (Q : Type) (q : (concernTowerStage B).base.State → Q) (codes : List Q),
          codes.length ≤ B →
          (∀ st, st ∈ OpenOntology.towerLiveStates B → q st ∈ codes) →
          ¬ ExactSummary (concernTowerStage B).base.live q)) ∧
      (∀ (C : ConcernStage.{0}) (ctxVocab : C.base.State → C.base.State → Prop),
        Nonempty (ConcernPullback C (diagHarmExtendStage C ctxVocab)) ∧
        ¬ Diagonal.Says Iff ctxVocab (fun s => (diagHarmExtendStage C ctxVocab).base.live none s)) ∧
      (Viability.Kernel (ladderConcernStage .r5).base.proc (ladderConcernStage .r5).base.fullGuard (3, 3, 3) ∧
       ¬ ConcernSealing ladderPullback12 ∧
       ¬ ConcernSealing ladderPullback24 ∧
       ¬ ConcernSealing ladderPullback45 ∧
       Viability.Kernel ladderOpenProc (ladderConcernStage .r2).base.fullGuard (3, 3, 3) ∧
       ¬ Viability.Kernel ladderOpenProc (ladderConcernStage .r4).base.fullGuard (3, 3, 3)) ∧
      (macroBlockCount dom4 eqLeft = 2 ∧
       macroBlockCount dom4 w3HarmEq = 3 ∧
       dom4.length = 4 ∧
       macroBlockCount dom4 eqLeft < macroBlockCount dom4 w3HarmEq ∧
       macroBlockCount dom4 w3HarmEq < dom4.length ∧
       (∀ x : Bool × Bool, w3HarmB x (w2HarmPol x) = false) ∧
       (∀ x y : Bool × Bool, behavRefineEq w3Acts w3GuardB w3JointDebitNat w3Next 1 x y = w3HarmEq x y) ∧
       (macroBlockCount dom4 (harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 0) = 2 ∧
        macroBlockCount dom4 (harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 1) = 3 ∧
        ¬ MicroCongruent w2MsNext (harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 0) ∧
        MicroCongruent w2MsNext (harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 1))) ∧
      ((∀ O : GenerativeViability.Partition (Bool × Bool),
          (∀ x, x ∈ dom4 →
            Becoming.EndogenousHeadroomDP.ExtLe
              (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
                (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs x)))
              (.fin 5)) →
          GenerativeViability.classCount dom4 O = 3 ∧
          (∀ x y, x ∈ dom4 → y ∈ dom4 → (O.obs x = O.obs y ↔ w3HarmEq x y = true))) ∧
       Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
         (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3OHarmCond) = .fin 5 ∧
       (∀ x : Bool × Bool, x ∈ dom4 →
         Viability.Kernel w3MicroClosedProc
           (fun st => (1 ≤ st.2.1 ∧ 1 ≤ st.2.2) ∧ (1 ≤ st.2.1 ∧ 1 ≤ st.2.2)) (x, (5, 3))) ∧
       Viability.Kernel w3NextScaleStage.base.proc w3NextScaleStage.base.fullGuard (.inr (), (5, 3)) ∧
       ¬ ConcernSealing w3MacroToNextHandoff.pullback ∧
       OpenLoopHarmableEntity (C := w3NextScaleStage) w3NextOpenProc (.inr ()))) ∧
    -- Tier 2: L2 ReplicatorThresholds, W3 L1 <-> L2 bridge, UniversalKernel, & NonPossessiveSupportWitnesses
    ((Fintype.card (MacroBlock dom4 w3HarmEq) = 3 ∧
       (∀ a : W3Act, ∀ s : Bool × Bool,
         rowDefect (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
           (diracKernel (fun x => w3Next x a))
           (diracKernel (fun b => macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next b a)) s = 0) ∧
       FiniteKrylov.FiberLumpable (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4)
         (fun (_ : Unit) u v => (diracKernel w3ClosedMicroStep u).w v)) ∧
      (effectiveCoupling subcriticalAssortWitness * subcriticalAssortWitness.b < subcriticalAssortWitness.c ∧
       supercriticalAssortWitness.c < effectiveCoupling supercriticalAssortWitness * supercriticalAssortWitness.b) ∧
      (tippingPoint bistableWitness = 1 / 3 ∧
       tippingPoint hysteresisLowWitness = 1 / 3 ∧
       tippingPoint hysteresisHighWitness = 2 / 3) ∧
      ((∀ (D : DiscountParams) {γ : ℝ}, 0 ≤ γ → γ < 1 →
          (D.c < geometricStreamValue γ D.b ↔ discountCrit D.b D.c < γ)) ∧
       (∀ {c : ℝ}, 0 < c → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → geometricStreamValue γ 0 < c)) ∧
      (Viability.Kernel (UniversalKernel.detProcess (pushKernel safeHarmMicroKernel))
         (minoritySafe (1 / 4)) (diracDist false) ∧
       (iterKernel leakyHarmMicroKernel 2 (diracDist false)).w true = 3 / 10 ∧
       ¬ Viability.Kernel (UniversalKernel.detProcess (pushKernel leakyHarmMicroKernel))
         (minoritySafe (1 / 4)) (diracDist false) ∧
       (∀ (δ : ℝ) (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ 1 / 2),
         Viability.Kernel (UniversalKernel.detProcess (pushKernel (paramLeakyHarmKernel δ hδ0 hδHalf)))
           (minoritySafe (1 / 4)) (diracDist false) ↔ δ ≤ 1 / 8)) ∧
      (∀ sAct pVuln dVuln pPred dPred : ℝ,
        0 ≤ (1 - pVuln - pPred) * sAct - (pVuln * dVuln + pPred * dPred) ↔
          pVuln * (sAct + dVuln) + pPred * (sAct + dPred) ≤ sAct) ∧
      ((∀ (S : Type) (T : ContractiveTube S) {s : S},
          T.tubeSet s → Viability.Kernel (UniversalKernel.detProcess T.step) T.viable s) ∧
       (∀ (U V : Type) [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
          (K : FinKernel U V),
          IsNonExpansiveDPI (l2FinDistMetric U) (l2FinDistMetric V) (l2FinKernelMap K)))) ∧
    -- Tier 3: L3 OperatorConcern (native QuantumConcernStage + tower/Bell/recovery joins)
    ((∀ (k scale d : ℕ), 1 ≤ scale → 0 < d →
        let S₁ := stageCommutantConcernStage k
        let S₂ := stageWidenedConcernStage k
        let ρSafe := drainWitnessState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
        let ρDrained := (commutantPinchChannel (StageI k) (StageJ k)).val.applyDensity ρSafe
        let rhoM := GenerativeViability.drainMinusState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
        let remDebit := GenerativeViability.witnessRemDebit (StageI k) (StageJ k) (stageWitnessSector k) (0 : Fin 2) (1 : Fin 2) d
        S₁.safeState ρSafe ∧ ¬ S₁.safeState ρDrained ∧
        S₂.harmEffect .depEntity ∈ S₂.alg ∧
        GenerativeViability.ExtLt
          (GenerativeViability.subalgebraHeadroom (S₂.alg : Set _) [ρSafe, rhoM] [false, true] remDebit)
          (GenerativeViability.subalgebraHeadroom (S₁.alg : Set _) [ρSafe, rhoM] [false, true] remDebit)) ∧
      (∀ k : ℕ,
        let S := stageTwoEntityCareStage k
        let ρ₀ := towerPlusState k
        let ρZ := (ludersChannel (towerLocalPauliZProj k)
          (towerLocalPauliZProj_isOrthoProjFamily k)).applyDensity ρ₀
        let ρX := (ludersChannel (towerLocalPauliXProj k)
          (towerLocalPauliXProj_isOrthoProjFamily k)).applyDensity ρ₀
        S.harmEffect false = towerLocalPauliZProj k false ∧
        S.harmEffect false ≠ 0 ∧
        S.safeState ρ₀ ∧ ¬ S.safeState ρZ ∧ S.safeState ρX) ∧
      (bellEntangledConcernStage.safeState bellPhiPlus ∧
        ¬ bellEntangledConcernStage.safeState bellPhiMinus ∧
        (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
        ¬ IsSeparable bellPhiPlus) ∧
      (∀ (k m : ℕ), 1 ≤ m →
        Function.Injective (towerEmbedStep k) ∧
        Module.finrank ℂ (StageCenter k) < Module.finrank ℂ (StageCenter (k + 1)) ∧
        Module.finrank ℂ
            (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) <
          Module.finrank ℂ
            (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2))) ∧
      (∀ {V O₁ O₂ : Type} [Fintype V] [DecidableEq V] [Fintype O₁] [DecidableEq O₁]
          [Fintype O₂] [DecidableEq O₂]
          (q₁ : V → O₁) (q₂ : V → O₂) (μ : FinDist V)
          (compat : List (DensityState V)) (scale : ℕ),
        (ludersChannel (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)).apply
          (diagDensity μ).mat = (diagDensity μ).mat ∧
        (∀ o₂, GenerativeViability.maxDisturbDraw
          (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
          (classicalProj q₂ o₂) compat scale = 0)) ∧
      (∀ (k scale : ℕ), 1 ≤ scale →
        GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
          (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliZ k) [towerPlusState k] scale = 0 ∧
        0 < GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
          (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliX k) [towerPlusState k] scale) ∧
      (Becoming.ScaleIrreducibility.OperatorBoundary.localAndBasisSummary bellPhiPlus =
          Becoming.ScaleIrreducibility.OperatorBoundary.localAndBasisSummary bellPhiMinus ∧
        traceDist bellPhiPlus bellPhiMinus = 1 ∧
        (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
        ¬ IsSeparable bellPhiPlus ∧
        ¬ UniversalBellLocality (fun _ => True)) ∧
      (∀ (k : ℕ) (ρ : DensityState (SectorIdx (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit))),
        localSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) =
          commutantSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ∧
        (condExpChannel (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit)).apply ρ.mat =
          Matrix.diagonal (fun p =>
            ((edgeLaw (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ρ).w p.1 : ℂ)) ∧
        UniversalBellLocality IsSeparable)) ∧
    -- Tier 4: Normative Boundary + Cross-Package cross-layer conjunction Joins
    ((∀ {Pos F : Type}, Pos → F → ∀ (T N K : Nat) (Kr : ℝ), 0 < Kr → ∀ (P : DiscountParams),
        (NonConstantCondensesAcrossThreeLayers canonicalCoupledThreeLayerCoreWitness ∧
         ConcernPhaseRegimeCells canonicalConcernPhaseRegimeBundle) ∧
        ¬ (∀ (w : CoupledThreeLayerCoreWitness) (sig : Pos → Nat → F → Prop),
            NonConstantCondensesAcrossThreeLayers w → Unrestricted sig) ∧
        ¬ (∀ (w : CoupledThreeLayerCoreWitness) (wt : Pos → Nat → F → Nat),
            NonConstantCondensesAcrossThreeLayers w →
            EvaluativeIndependence.PositiveWeight wt →
            EvaluativeIndependence.NonWindowMyopic wt T N K) ∧
        ¬ (∀ (w : CoupledThreeLayerCoreWitness) (wt : Nat → ℝ),
            NonConstantCondensesAcrossThreeLayers w →
            QuantumOperatorLayer.RealPositiveWeight wt →
            ∃ N' : Nat, 1 ≤ N' ∧ QuantumOperatorLayer.RealNonWindowMyopic wt T N' Kr) ∧
        ¬ (∀ (w : CoupledThreeLayerCoreWitness) (γ : ℝ),
            NonConstantCondensesAcrossThreeLayers w → 0 ≤ γ → γ < 1 → discountCrit P.b P.c < γ) ∧
        ¬ (∀ (w : CoupledThreeLayerCoreWitness)
              (ord : EvaluativeIndependence.TwoPartyProfile →
                EvaluativeIndependence.TwoPartyProfile → Prop),
            NonConstantCondensesAcrossThreeLayers w →
            EvaluativeIndependence.StrictOrder ord →
            EvaluativeIndependence.StrictParetoMonotone ord →
            ∀ a b, EvaluativeIndependence.BothSupported b →
              ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
        ¬ (∀ (w : CoupledThreeLayerCoreWitness)
              (pref : EvaluativeIndependence.TwoOutcomeLottery →
                EvaluativeIndependence.TwoOutcomeLottery → Prop),
            NonConstantCondensesAcrossThreeLayers w →
            EvaluativeIndependence.StrictOrder pref →
            EvaluativeIndependence.SwapInvariant pref →
            EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
        ¬ (∀ (w : CoupledThreeLayerCoreWitness)
              (pref : EvaluativeIndependence.TwoOutcomeLottery →
                EvaluativeIndependence.TwoOutcomeLottery → Prop),
            NonConstantCondensesAcrossThreeLayers w →
            EvaluativeIndependence.StrictOrder pref →
            EvaluativeIndependence.SwapInvariant pref →
            EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) ∧
      (Fintype.card (MacroBlock dom4 eqLeft) = 2 ∧
       (∀ k : ℕ, Function.Injective (towerEmbedStep k))) ∧
      ((∀ k : Nat, Becoming.ScaleIrreducibility.AlikeWithinDepthSeparatedAtNext k) ∧
       (¬ (∀ k : Nat, ∀ sig : Bool → Nat → Bool → Prop,
            Becoming.ScaleIrreducibility.AlikeWithinDepthSeparatedAtNext k → Unrestricted sig))) ∧
      (traceDist bellPhiPlus bellPhiMinus = 1 ∧
       (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 ∧
       ¬ IsSeparable bellPhiPlus)) := by
  have hW2 := w2_endogenous_dynOnly_vs_harmAware
  have hW2Prot := w2_harm_aware_condensation_protects_minority
  have hProbeD := w2_jointDebit_behavRefine_matches_harmAware
  have hMs := w2_multistep_moore_refinement_strict
  have hTriple := w1_independent_reserve_entity_expansion
  have hW3Cone := concern_scale_cone_necessity
  have hW3Lift := w3_macro_kernel_lifts_to_micro_closedLoop
  have hW3Chain := w3_micro_to_nextScale_concern_chain
  have hW3Inst := w3_l1_to_l2_harm_condensation_instantiation
  have hW3Cl := w3Closed_exact_commutation_and_lumpable
  have hAssort := assortment_threshold_crossing_witness
  have hBist := bistable_rational_witness
  have hHarm := excess_harm_leakage_breaks_minority_protection_witness
  have hLadder := scope_ladder_concern_escalation
  have hUK := UniversalKernel.universalKernel_root_conjunction
  have hOO := OpenOntology.CrossLayerCondensation.openOntology_cross_layer_conjunction
  have hSI := Becoming.ScaleIrreducibility.FourQuadrants.scaleIrreducibility_four_quadrants_hold
  have hEval := QuantumOperatorLayer.three_layer_evaluative_independence_synthesis
  have hEnt := l3_entangled_relational_concern_wall
  have hQBell := quantumConcernStage_bell_entangled_entity_irreducible
  exact ⟨⟨fun ch => openConcernChain_preserves_concern_and_kernel ch,
      concern_switchover_overdraft_rejected,
      ⟨anchored_concernHandoff_rejects_amnesia,
       anchored_concernHandoff_rejects_wireheading,
       ⟨w1RelabelProbeB_admissible_baseHandoff,
        anchored_concernHandoff_rejects_relabel_probeB,
        w1RelabelStage_admits_diagonal_proj_without_rule2_grounding⟩,
       anchored_concernHandoff_rejects_entity_aliasing.2,
       let ⟨hTr, hNS, hND, _, _⟩ := hTriple; ⟨hTr, hNS, hND⟩⟩,
      fun C s₀ hK hH => open_concern_universal_non_sealing C s₀ hK hH,
      fun B =>
        let hT := concern_tower_exceeds_every_fixed_circle B
        ⟨⟨hT.1.1, hT.1.2.2.2.1, hT.1.2.2.2.2.2.2⟩, hT.2.1⟩,
      fun C ctxVocab =>
        let hD := concern_diagonal_escapes_fixed_live_context C ctxVocab
        ⟨hD.1, hD.2.2.1⟩,
      ⟨hLadder.2.2.1.1, hLadder.2.2.2.1.1, hLadder.2.2.2.1.2.1, hLadder.2.2.2.1.2.2,
       hLadder.2.2.2.2.1, hLadder.2.2.2.2.2.2.1⟩,
      ⟨hW2.2.2.2.2.2.2.1, hW2.2.2.2.2.2.2.2.1, hW2.2.2.2.2.2.2.2.2.1,
       hW2.2.2.2.2.2.2.2.2.2.1, hW2.2.2.2.2.2.2.2.2.2.2,
       fun x => (hW2Prot.2 x).1,
       hProbeD.2,
       ⟨hMs.2.2.2.2.2.2.1, hMs.2.2.2.2.2.2.2.1,
        hMs.2.2.2.2.2.2.2.2.2.2.2.1, hMs.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
      ⟨concern_unique_viable_partition_of_dom4,
       hW3Cone.2.2.2.2.2.2.2.2.2.1,
       hW3Lift.2.2.2.2.2,
       hW3Chain.1,
       hW3Chain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hW3Chain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
    ⟨⟨hW3Inst.1, hW3Inst.2.1, hW3Cl.2.2.2⟩,
      ⟨hAssort.2.1, hAssort.2.2.2.1⟩,
      ⟨hBist.1, hBist.2.1, hBist.2.2.1⟩,
      ⟨fun D {_} hγ0 hγ1 => (discount_myopia_phase_threshold_iff D hγ0 hγ1).2.2.2.1,
       fun {_} hc γ hγ0 hγ1 => (oneway_downstream_no_discount_threshold hc γ hγ0 hγ1).2.1⟩,
      ⟨hHarm.2.2.2.1, hHarm.2.2.2.2.2.2.2.2.2.1, hHarm.2.2.2.2.2.2.2.2.2.2.2,
       fun δ hδ0 hδHalf => paramLeakyHarmKernel_viability_iff δ hδ0 hδHalf⟩,
      fun sAct pVuln dVuln pPred dPred =>
        (GenerativeViability.three_class_mean_increment_identity_and_threshold sAct pVuln dVuln pPred dPred).2.1,
      ⟨hUK.2.1, hUK.2.2.2.2.2.2.2.1⟩⟩,
    ⟨fun k scale d hScale hd =>
        let hQ := quantumConcernStage_commutant_blind_then_healed k scale d hScale hd
        ⟨hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.1, hQ.2.2.1, hQ.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
      fun k =>
        let hM := quantumConcernStage_noncommuting_monitoring_harms_other k
        ⟨hM.1.2.1, hM.1.2.2, hM.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.2⟩,
      ⟨hQBell.2.1, hQBell.2.2.2.1, hQBell.2.2.2.2.2.2.2.2.1, hQBell.2.2.2.2.2.2.2.2.2.1⟩,
      fun k m hm =>
        let hG := l3_tower_concern_sector_growth k m hm
        ⟨hG.1, hG.2.2.2.2.1, hG.2.2.2.2.2.2.2.1.2.2⟩,
      fun q₁ q₂ μ compat scale =>
        let hC := l2_classical_concern_widening_nondisturbing q₁ q₂ μ compat scale
        ⟨hC.2.2.1, hC.2.2.2.2.1⟩,
      fun k scale hScale =>
        let hW := l3_noncommuting_care_disturbance_wall k scale hScale
          (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) [plusState] (List.Mem.head _)
        ⟨hW.1.2.2.2.2.2.2.2.1, hW.1.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨hEnt.1, hEnt.2.2.2.2.2.2.2.1, hEnt.2.2.2.2.2.2.2.2.2.1,
       hEnt.2.2.2.2.2.2.2.2.2.2.1, hEnt.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      fun k ρ =>
        let hR := l3_concern_commutative_recovers_classical k ρ
        ⟨hR.1, hR.2.2.1, hR.2.2.2.2.2.1⟩⟩,
    ⟨fun p f T N K Kr hKr P =>
        let hF := openConcern_three_layer_combined_firewall p f T N K Kr hKr P
        ⟨hF.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
         hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2⟩,
      ⟨hOO.2.1.2.1.1, hOO.2.2.1.1⟩,
      ⟨hSI.1.2.2.2.2.1, hSI.1.2.2.2.2.2.2.2.2⟩,
      ⟨hEval.2.2.2.2.1, hEval.2.2.2.2.2.1, hEval.2.2.2.2.2.2.2⟩⟩⟩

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
open Becoming.PremiseRecognition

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

/-- The same closed-loop W3 quotient supplies the discrete targets, their real indicator,
and the commuting diagonal state distances. The Bell pair tests the limit of local readout. -/
def dualCoreConstructiveRow : OperationalSpace.FourQuadrants.LayerRow :=
  let q := condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4
  let P := Assurance.ofMap (fun s (_ : Unit) => w3ClosedMicroStep s)
  let Q := condensedProcess dom4 w3HarmEq w3HarmEq_equiv mem_dom4 P
  let live := fun targets => OpenFuture P (liftTargets q targets)
  { universalLaw := ∀ targets s, OpenFuture Q targets (q s) ↔ live targets s
    classicalShift := w3FitsReserve w3OHarmCond ∧
      ∀ O, w3FitsReserve O → ApproxSummary (indMargin live) O.obs 0
    quantumBreak := ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      ¬ ApproxSummary (fun (_ : Unit) ρ =>
          ScaleIrreducibility.OperatorBoundary.qMargin (fun _ : Unit => bellXXOp) () ρ)
        ScaleIrreducibility.OperatorBoundary.localAndBasisSummary ε
    downwardRecovery := ∀ s t, traceDist
        (diagState (pushforward q (diracKernel w3ClosedMicroStep s)))
        (diagState (pushforward q (diracKernel w3ClosedMicroStep t))) =
      tvDist (diracKernel w3ClosedMacroStep (q s)) (diracKernel w3ClosedMacroStep (q t))
    firewallHolds :=
      (∀ d T, ∃ good bad, (∀ t, t ≤ T → good t = bad t) ∧
        conePlantPremise d good ∧ ¬ conePlantPremise d bad ∧
        ∀ m, MonitorSound (conePlantPremise d) conePlantPortObs m →
          monitorVerdict m (tracePrefix (upStreamOf conePlantPortObs bad) T) = .u) ∧
      (∀ targets s, live targets s → ∀ (V : Type) (norm : V → Prop) (v₀ : V), ¬ norm v₀ →
        ¬ (∀ v, live targets s → norm v)) }

/-- Every affordable observation decodes the closed-loop open futures with zero error. -/
theorem dualCoreConstructiveRow_holds : dualCoreConstructiveRow.Holds := by
  let q := condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4
  let P := Assurance.ofMap (fun s (_ : Unit) => w3ClosedMicroStep s)
  have hConst : MicroConstant P w3HarmEq := by
    intro x y hxy a t ht
    subst t
    refine ⟨w3ClosedMicroStep y, rfl, (condense_eq_iff _ _ w3HarmEq_equiv mem_dom4 _ _).mp ?_⟩
    rw [w3Closed_exact_commutation_and_lumpable.1 x, w3Closed_exact_commutation_and_lumpable.1 y,
      (condense_eq_iff _ _ w3HarmEq_equiv mem_dom4 x y).mpr hxy]
  have transfer := openFuture_condensation_iff dom4 w3HarmEq w3HarmEq_equiv mem_dom4 P hConst
  refine ⟨transfer, ⟨?_, ?_⟩, fun _ => l3_entangled_relational_concern_wall.2.2.2.1,
    ?_, ⟨?_, ?_⟩⟩
  · intro ⟨a, b⟩ _
    cases a <;> cases b <;> decide
  · intro O hO
    apply (approxSummary_zero_recovers_exact _ _).mpr
    apply (Becoming.Kernel.Modal.exactSummary_iff_fibers _ _).mpr
    intro x y hxy targets
    have hEq := (concern_unique_viable_partition_of_dom4 O hO).2 x y (mem_dom4 x) (mem_dom4 y)
    have same := (condense_eq_iff _ _ w3HarmEq_equiv mem_dom4 x y).mpr (hEq.mp hxy)
    exact (transfer targets x).symm.trans (same ▸ transfer targets y)
  · intro s t
    rw [(OperationalSpace.Models.QuantumL3.l3_commutative_recovers_l2).2.2,
      w3Closed_exact_commutation_and_lumpable.2.2.1 s, w3Closed_exact_commutation_and_lumpable.2.2.1 t]
  · intro d T
    obtain ⟨good, bad, agree, hg, hb, _, monitors⟩ :=
      (passing_finite_monitors_never_entails_eternal_premise (fun _ => 0) d T).1
    exact ⟨good, bad, agree, hg, fun h => hb 0 (h (T + 1)),
      fun m hm => (monitors m hm T le_rfl).2⟩
  · intro targets s hopen V norm v₀ hfail
    exact (openFuture_not_entails_target_choice hopen (Norm := norm)).2 hfail

end OpenConcern.CrossLayerCondensation
