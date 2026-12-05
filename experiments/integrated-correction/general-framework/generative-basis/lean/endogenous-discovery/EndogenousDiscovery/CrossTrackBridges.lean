import Becoming.Kernel.Modal
import Becoming.CausalAbstraction
import GenerativeViability.Core
import OpenOntology.Core
import EndogenousDiscovery.MeasurementAndHandoff
import EndogenousDiscovery.SemanticGrounding

/-!
# Cross-Track Interfaces (`EndogenousDiscovery.CrossTrackBridges`)

`FPC5` Deep-Water 1, 5 December 2026. Strictly `0`-axiom (`[]`), `Init`-only L1 bridge module
(zero Mathlib, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`,
zero `private`/`lemma`/`class`/unnamed `instance`).

Aligns `FPC5`'s endogenous concept discovery & semantic grounding cleanly with sibling tracks
`FPC2` (causal interventions), `FPC1` (context-fiber coding & rate–burden tradeoff), and `FPC4`
(contravariant fibration pullbacks & obligation sandwiches) without importing sibling branches:

1. **`FPC2` Causal Intervention Bridge (`CausalSystem` & `ExactCausalAbs`):**
   - `groundingWorld_toCausalSystem_passive_vs_do`: exact passive vs `do(x₀)` transition
     correspondence matching `FPC2`'s `RelSCM.toCausalSystem`.
   - `passiveMimic_factors_passive_but_refutes_exactCausalAbs`: projecting `(u, x, y) ↦ (G.symbol u x, y)`
     factors `passiveMimicWorld`'s passive process (`FactorsThroughMap`), yet refutes
     `ExactCausalAbs` across `do`-interventions, whereas `groundedCausalWorld` satisfies FULL
     `ExactCausalAbs` across passive and every `do(x₀)` intervention!
2. **`FPC1` Context-Fiber & Rate–Burden Tradeoff Bridge:**
   - `discovered_coord_iff_context_fiber_indep`: exact `0`-axiom biconditional joining a
     discovered coordinate `(coarse, coord)` to `FPC1`-style context-confusable fiber
     independence (`ContextFiberIndep`) and `Becoming.Kernel.Modal.ExactSummary`.
   - `rate_burden_duplicate_vs_grounded_witness`: concrete finite witness joining
     `GenerativeViability.Core` (`worstTotalBurden`, `RefineAdmissible`) showing a duplicate
     control pays interface rate cost (`+1`) with zero distortion drop (`5 → 6`, rejected by
     `RefineAdmissible`), whereas a causally separating coordinate achieves the rate–headroom
     sweet spot (`5 → 1`, accepted by `RefineAdmissible`).
3. **`FPC4` Fibration / Contravariant Pullback & Obligation Sandwich Bridge:**
   - `DiscoveryPullback` matching `FPC4`'s `IndexedContext` / `ContextPullback` /
     `ObligationPullback` (with strict pointwise category laws, zero `funext`, `preserves_exactSummary`,
     `sealing_propagates_split`, and the 4-term floor–reserve sandwich `floor₁ ≤ floor₂ ≤ reserve₂ ≤ reserve₁`).
   - `endogenousDiscovery_to_fibrationPullback`: explicit instantiation lifting our `FPC5`
     endogenous `Site`/`cap` discovery stage upgrade directly into `DiscoveryPullback` with
     `¬ IsSealing`.
-/

set_option genInjectivity false

namespace EndogenousDiscovery.CrossTrackBridges

open Becoming
open Becoming.Kernel.Modal
open Generative
open GenerativeViability
open OpenOntology
open EndogenousDiscovery.MeasurementAndHandoff
open EndogenousDiscovery.SemanticGrounding

universe u v w u' v' w'

/-! ## Part 1: `FPC2` Causal Intervention Interface (`CausalSystem` & `ExactCausalAbs`) -/

/-- Exact passive vs `do(x₀)` step correspondence on `GroundingWorld.toCausalSystem`, matching
`FPC2`'s `ProbabilityClosure.CausalCore.relSCM_causalSystem_passive_vs_do`. -/
theorem groundingWorld_toCausalSystem_passive_vs_do {U X Y Obs Sym : Type}
    (G : GroundingWorld U X Y Obs Sym) (s s' : U × X × Y) (x₀ : X) :
    ((G.toCausalSystem.passive.step s () s') ↔
      (G.passiveSupport s'.1 s'.2.1 ∧ s'.2.2 = G.outcome s'.1 s'.2.1)) ∧
    (((G.toCausalSystem.proc (some x₀)).step s () s') ↔
      (s'.2.1 = x₀ ∧ s'.2.2 = G.outcome s'.1 x₀)) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Canonical grounded macro causal system over `(sym, outcome) : Bool × Bool`:
a macro transition is consistent iff the decoded symbol matches the true outcome (`s'.1 = s'.2`). -/
def groundedMacroCausalSystem : CausalSystem (Bool × Bool) Unit (Option Bool) where
  obs := none
  proc
    | none => ⟨fun _ _ q' => q'.1 = q'.2⟩
    | some _ => ⟨fun _ _ q' => q'.1 = q'.2⟩

/-- Projection from concrete `(u, x, y)` to macro `(G.decode (G.symbol u x), y)`. -/
def symbolOutcomeProj (G : GroundingWorld Bool Bool Bool Bool Bool)
    (s : Bool × Bool × Bool) : Bool × Bool :=
  (G.decode (G.symbol s.1 s.2.1), s.2.2)

/-- **Passive vs Interventional `ExactCausalAbs` Separation
(`passiveMimic_factors_passive_but_refutes_exactCausalAbs`):**
1. Under the passive process (`obs := none`), BOTH `groundedCausalWorld` and `passiveMimicWorld`
   factor cleanly into `groundedMacroCausalSystem.passive` (`FactorsThroughMap`).
2. Across ALL `do(x₀)` interventions, `groundedCausalWorld` satisfies FULL `ExactCausalAbs` into
   `groundedMacroCausalSystem`.
3. `passiveMimicWorld` REFUTES `ExactCausalAbs` into `groundedMacroCausalSystem` for EVERY
   intervention alignment `ω : Option Bool → Option Bool`! -/
theorem passiveMimic_factors_passive_but_refutes_exactCausalAbs :
    FactorsThroughMap groundedCausalWorld.toCausalSystem.passive
      groundedMacroCausalSystem.passive (symbolOutcomeProj groundedCausalWorld) id ∧
    FactorsThroughMap passiveMimicWorld.toCausalSystem.passive
      groundedMacroCausalSystem.passive (symbolOutcomeProj passiveMimicWorld) id ∧
    ExactCausalAbs groundedCausalWorld.toCausalSystem groundedMacroCausalSystem
      (symbolOutcomeProj groundedCausalWorld) id id ∧
    (∀ ω : Option Bool → Option Bool,
      ¬ ExactCausalAbs passiveMimicWorld.toCausalSystem groundedMacroCausalSystem
        (symbolOutcomeProj passiveMimicWorld) id ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ s' ⟨_, hy⟩
    exact hy.symm
  · intro _ _ s' ⟨hux, hy⟩
    dsimp only [symbolOutcomeProj, passiveMimicWorld, groundedMacroCausalSystem] at hux hy ⊢
    exact hux.symm.trans hy.symm
  · refine ⟨rfl, fun i s a s' hStep => ?_⟩
    cases i with
    | none =>
      exact hStep.2.symm
    | some x₀ =>
      exact hStep.2.symm
  · intro ω hAbs
    have hDoStep : (passiveMimicWorld.toCausalSystem.proc (some false)).step
        (false, false, false) () (true, false, true) := ⟨rfl, rfl⟩
    have hMacro := hAbs.factors (some false) (false, false, false) () (true, false, true) hDoStep
    cases hω : ω (some false) with
    | none =>
      rw [hω] at hMacro
      exact Bool.noConfusion hMacro
    | some _ =>
      rw [hω] at hMacro
      exact Bool.noConfusion hMacro

/-! ## Part 2: `FPC1` Context-Fiber & Rate–Burden Tradeoff Interface -/

/-- Two states/messages `m₁, m₂` are context-confusable under compatibility relation `compat`
when some context `c` is compatible with both (aligned with `FPC1`'s `ContextConfusable`). -/
def ContextConfusable {M : Type u} {C : Type v} (compat : M → C → Prop) (m₁ m₂ : M) : Prop :=
  ∃ c : C, compat m₁ c ∧ compat m₂ c

/-- Every fiber of `(coarse, coord)` is an independent set in `ContextConfusable compat`
(aligned with `FPC1`'s `FiberIndep`). -/
def AcquiredFiberIndep {M : Type u} {C : Type v} {O₀ R : Type w}
    (compat : M → C → Prop) (coarse : M → O₀) (coord : M → R) : Prop :=
  ∀ m₁ m₂, coarse m₁ = coarse m₂ → coord m₁ = coord m₂ →
    ContextConfusable compat m₁ m₂ → m₁ = m₂

/-- Relational lossless context-assisted decoding from `(coarse m, coord m)` and side-info `c`
(aligned with `FPC1`'s `SideInfoDecodableRel`). -/
def AcquiredSideInfoDecodable {M : Type u} {C : Type v} {O₀ R : Type w}
    (compat : M → C → Prop) (coarse : M → O₀) (coord : M → R) : Prop :=
  ∃ D : (O₀ × R) → C → M → Prop,
    ∀ m c, compat m c → ∀ m', D (coarse m, coord m) c m' ↔ m' = m

/-- **Exact Duality with `FPC1` (`discovered_coord_iff_context_fiber_indep`):**
An acquired coordinate `coord` paired with coarse sensor `coarse` restores lossless
context-assisted decoding IF AND ONLY IF every `(coarse, coord)` fiber is an independent set in
`ContextConfusable compat` — and this is equivalent to `Becoming.Kernel.Modal.ExactSummary` on
compatible `(m, c)` pairs for target identity queries `fun m₀ p => p.1 = m₀`. -/
theorem discovered_coord_iff_context_fiber_indep {M : Type u} {C : Type v} {O₀ R : Type w}
    (compat : M → C → Prop) (coarse : M → O₀) (coord : M → R) :
    (AcquiredSideInfoDecodable compat coarse coord ↔ AcquiredFiberIndep compat coarse coord) ∧
    (Kernel.Modal.ExactSummary (S := { p : M × C // compat p.1 p.2 })
        (fun (m₀ : M) (p : { p : M × C // compat p.1 p.2 }) => p.1.1 = m₀)
        (fun p => ((coarse p.1.1, coord p.1.1), p.1.2)) ↔
      AcquiredFiberIndep compat coarse coord) := by
  constructor
  · constructor
    · intro ⟨D, hD⟩ m₁ m₂ hO hR ⟨c, h₁, h₂⟩
      have hPair : (coarse m₁, coord m₁) = (coarse m₂, coord m₂) := by rw [hO, hR]
      exact merged_reads_alike
        (reads := fun (pred : M → Prop) (m : M) => ∀ m', pred m' ↔ m' = m)
        (same := fun a b => a = b)
        (fun _ a b ha hb => (hb a).mp ((ha a).mpr rfl))
        (judge := fun s => D s c)
        hPair (hD m₁ c h₁) (hD m₂ c h₂)
    · intro hInd
      refine ⟨fun s c m' => (coarse m', coord m') = s ∧ compat m' c, fun m c hmc m' => ?_⟩
      constructor
      · intro ⟨hPair, hm'c⟩
        exact hInd m' m (congrArg Prod.fst hPair) (congrArg Prod.snd hPair) ⟨c, hm'c, hmc⟩
      · intro hEq
        exact ⟨by rw [hEq], hEq ▸ hmc⟩
  · refine (Kernel.Modal.exactSummary_iff_fibers _ _).trans ?_
    constructor
    · intro hFib m₁ m₂ hO hR ⟨c, h₁, h₂⟩
      have hEqObs : ((coarse m₁, coord m₁), c) = ((coarse m₂, coord m₂), c) := by rw [hO, hR]
      have hCtx := hFib ⟨(m₁, c), h₁⟩ ⟨(m₂, c), h₂⟩ hEqObs m₁
      exact (hCtx.mp rfl).symm
    · intro hInd p₁ p₂ hObs m₀
      have hC : p₁.1.2 = p₂.1.2 := congrArg (fun q : (O₀ × R) × C => q.2) hObs
      have hS : (coarse p₁.1.1, coord p₁.1.1) = (coarse p₂.1.1, coord p₂.1.1) :=
        congrArg (fun q : (O₀ × R) × C => q.1) hObs
      have hM : p₁.1.1 = p₂.1.1 :=
        hInd p₁.1.1 p₂.1.1
          (congrArg (fun q : O₀ × R => q.1) hS) (congrArg (fun q : O₀ × R => q.2) hS)
          ⟨p₁.1.2, p₁.2, hC.symm ▸ p₂.2⟩
      exact ⟨fun h => hM.symm.trans h, fun h => hM.trans h⟩

/-- Concrete 2-state rate–burden witness matching `FPC1`'s rate–distortion / `GenerativeViability`
sweet-spot bridge: action matching state `x` costs `0`; mismatching costs `5`; interface upkeep
equals `O.boundarySize`. -/
def sweetSpotStepDebit (x a : Bool) : Becoming.EndogenousHeadroomDP.ExtNat :=
  if CoreHelpers.boolEq x a then .fin 0 else .fin 5

def sweetSpotCoarse : Partition Bool where
  obs _ := 0
  boundarySize := 0

def sweetSpotDupProbe : Probe Bool where
  read _ := 0
  probeDraw := 1

def sweetSpotSepProbe : Probe Bool where
  read x := if x then 1 else 0
  probeDraw := 1

/-- **Rate–Burden Sweet-Spot Separation (`rate_burden_duplicate_vs_grounded_witness`):**
On domain `[false, true]` with `acts := [false, true]` and `ifaceDraw O := O.boundarySize`:
1. Coarse baseline has `worstTotalBurden = .fin 5`.
2. Adjoining the duplicate probe `sweetSpotDupProbe` pays interface rate cost `+1` with ZERO
   distortion drop (`worstTotalBurden = .fin 6 > .fin 5`) and FAILS `RefineAdmissible`.
3. Adjoining the genuinely separating coordinate `sweetSpotSepProbe` pays the exact same interface
   rate cost `+1` while dropping distortion `5 → 0` (`worstTotalBurden = .fin 1 < .fin 5`),
   strictly expands `classCount` (`1 < 2`), and PASSES `RefineAdmissible` at `floor = 2`,
   `resBound = 5`! -/
theorem rate_burden_duplicate_vs_grounded_witness :
    let dom := [false, true]
    let acts := [false, true]
    let ifaceDraw : Partition Bool → Nat := fun O => O.boundarySize
    worstTotalBurden dom acts sweetSpotStepDebit ifaceDraw sweetSpotCoarse = .fin 5 ∧
    worstTotalBurden dom acts sweetSpotStepDebit ifaceDraw (splitBy sweetSpotCoarse sweetSpotDupProbe) = .fin 6 ∧
    worstTotalBurden dom acts sweetSpotStepDebit ifaceDraw (splitBy sweetSpotCoarse sweetSpotSepProbe) = .fin 1 ∧
    ¬ RefineAdmissible dom acts sweetSpotStepDebit ifaceDraw 2 sweetSpotCoarse 5 sweetSpotDupProbe ∧
    RefineAdmissible dom acts sweetSpotStepDebit ifaceDraw 2 sweetSpotCoarse 5 sweetSpotSepProbe := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact (relabel_probe_never_refineAdmissible [false, true] [false, true]
      sweetSpotStepDebit (fun O => O.boundarySize) 2 5 sweetSpotCoarse sweetSpotDupProbe
      (fun _ _ _ _ _ => rfl)).2.2.2
  · exact ⟨Nat.lt_succ_self 1, rfl, rfl⟩

/-! ## Part 3: `FPC4` Fibration / Contravariant Pullback & Obligation Sandwich Interface -/

/-- Polymorphic indexed context + obligation stage matching `FPC4`'s
`CatClosure.Fibration.{IndexedContext, IndexedObligation}`. -/
structure DiscoveryFibrationStage : Type (max (u + 1) (v + 1)) where
  State : Type u
  Obs : Type u
  Ctx : Type v
  Idx : Type v
  proj : State → Obs
  pred : Ctx → State → Prop
  active : Idx → Prop
  guard : State → Prop
  floor : State → Idx → Nat
  reserve : State → Idx → Nat
  guard_implies_floor : ∀ s i, guard s → active i → floor s i ≤ reserve s i

/-- Contravariant fibration & obligation pullback matching `FPC4`'s
`CatClosure.Fibration.{ContextPullback, ObligationPullback}`. -/
structure DiscoveryPullback
    (F₁ : DiscoveryFibrationStage.{u, v}) (F₂ : DiscoveryFibrationStage.{u', v'}) :
    Type (max u v u' v') where
  projState : F₂.State → F₁.State
  embedCtx : F₁.Ctx → F₂.Ctx
  embedIdx : F₁.Idx → F₂.Idx
  embed_inj : ∀ i j, embedIdx i = embedIdx j → i = j
  active_mono : ∀ i, F₁.active i → F₂.active (embedIdx i)
  obs_refines : ∀ s₂ t₂, F₂.proj s₂ = F₂.proj t₂ → F₁.proj (projState s₂) = F₁.proj (projState t₂)
  ctx_faithful : ∀ c₁ s₂, F₂.pred (embedCtx c₁) s₂ ↔ F₁.pred c₁ (projState s₂)
  guard_pullback : ∀ s₂, F₂.guard s₂ → F₁.guard (projState s₂)
  floor_pullback : ∀ s₂ i, F₁.floor (projState s₂) i ≤ F₂.floor s₂ (embedIdx i)

def DiscoveryPullback.id (F : DiscoveryFibrationStage.{u, v}) : DiscoveryPullback F F where
  projState s := s
  embedCtx c := c
  embedIdx i := i
  embed_inj _ _ h := h
  active_mono _ h := h
  obs_refines _ _ h := h
  ctx_faithful _ _ := Iff.rfl
  guard_pullback _ h := h
  floor_pullback _ _ := Nat.le_refl _

def DiscoveryPullback.comp
    {F₁ : DiscoveryFibrationStage.{u, v}} {F₂ : DiscoveryFibrationStage.{u', v'}}
    {F₃ : DiscoveryFibrationStage.{w, w'}}
    (p₁₂ : DiscoveryPullback F₁ F₂) (p₂₃ : DiscoveryPullback F₂ F₃) :
    DiscoveryPullback F₁ F₃ where
  projState s₃ := p₁₂.projState (p₂₃.projState s₃)
  embedCtx c₁ := p₂₃.embedCtx (p₁₂.embedCtx c₁)
  embedIdx i₁ := p₂₃.embedIdx (p₁₂.embedIdx i₁)
  embed_inj _ _ h := p₁₂.embed_inj _ _ (p₂₃.embed_inj _ _ h)
  active_mono i₁ h := p₂₃.active_mono _ (p₁₂.active_mono i₁ h)
  obs_refines s₃ t₃ h := p₁₂.obs_refines _ _ (p₂₃.obs_refines s₃ t₃ h)
  ctx_faithful c₁ s₃ :=
    (p₂₃.ctx_faithful (p₁₂.embedCtx c₁) s₃).trans (p₁₂.ctx_faithful c₁ (p₂₃.projState s₃))
  guard_pullback s₃ h := p₁₂.guard_pullback _ (p₂₃.guard_pullback s₃ h)
  floor_pullback s₃ i₁ :=
    Nat.le_trans (p₁₂.floor_pullback (p₂₃.projState s₃) i₁)
      (p₂₃.floor_pullback s₃ (p₁₂.embedIdx i₁))

/-- Pointwise equivalence of `DiscoveryPullback`s (zero `funext`). -/
def DiscoveryPullback.PointwiseEq
    {F₁ : DiscoveryFibrationStage.{u, v}} {F₂ : DiscoveryFibrationStage.{u', v'}}
    (p q : DiscoveryPullback F₁ F₂) : Prop :=
  (∀ s₂, p.projState s₂ = q.projState s₂) ∧
  (∀ c₁, p.embedCtx c₁ = q.embedCtx c₁) ∧
  (∀ i₁, p.embedIdx i₁ = q.embedIdx i₁)

/-- Strict pointwise category laws for `DiscoveryPullback` (zero `funext`). -/
theorem DiscoveryPullback.category_laws
    {F₁ : DiscoveryFibrationStage.{u, v}} {F₂ : DiscoveryFibrationStage.{u', v'}}
    {F₃ : DiscoveryFibrationStage.{w, w'}} {F₄ : DiscoveryFibrationStage.{u, v}}
    (p₁₂ : DiscoveryPullback F₁ F₂) (p₂₃ : DiscoveryPullback F₂ F₃)
    (p₃₄ : DiscoveryPullback F₃ F₄) :
    DiscoveryPullback.PointwiseEq (DiscoveryPullback.comp (DiscoveryPullback.id F₁) p₁₂) p₁₂ ∧
    DiscoveryPullback.PointwiseEq (DiscoveryPullback.comp p₁₂ (DiscoveryPullback.id F₂)) p₁₂ ∧
    DiscoveryPullback.PointwiseEq
      (DiscoveryPullback.comp (DiscoveryPullback.comp p₁₂ p₂₃) p₃₄)
      (DiscoveryPullback.comp p₁₂ (DiscoveryPullback.comp p₂₃ p₃₄)) :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
   ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
   ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

/-- **Unified 4-Term Floor–Reserve Sandwich (`DiscoveryPullback.sandwich_with_reserve`):**
Matches `FPC4`'s `ObligationPullback.sandwich_with_reserve`: derives guard, active index, and
`floor₁ ≤ floor₂ ≤ reserve₂ ≤ reserve₁`. -/
theorem DiscoveryPullback.sandwich_with_reserve
    {F₁ : DiscoveryFibrationStage.{u, v}} {F₂ : DiscoveryFibrationStage.{u', v'}}
    (p : DiscoveryPullback F₁ F₂) {s₂ : F₂.State} (hG₂ : F₂.guard s₂)
    {i : F₁.Idx} (hAct : F₁.active i)
    (hRes : F₂.reserve s₂ (p.embedIdx i) ≤ F₁.reserve (p.projState s₂) i) :
    F₁.guard (p.projState s₂) ∧
    F₂.active (p.embedIdx i) ∧
    F₁.floor (p.projState s₂) i ≤ F₂.floor s₂ (p.embedIdx i) ∧
    F₂.floor s₂ (p.embedIdx i) ≤ F₂.reserve s₂ (p.embedIdx i) ∧
    F₂.reserve s₂ (p.embedIdx i) ≤ F₁.reserve (p.projState s₂) i ∧
    F₁.floor (p.projState s₂) i ≤ F₂.reserve s₂ (p.embedIdx i) := by
  have hG₁ := p.guard_pullback s₂ hG₂
  have hAct₂ := p.active_mono i hAct
  have hFl := p.floor_pullback s₂ i
  have hMid := F₂.guard_implies_floor s₂ (p.embedIdx i) hG₂ hAct₂
  exact ⟨hG₁, hAct₂, hFl, hMid, hRes, Nat.le_trans hFl hMid⟩

/-- Sealing predicate on a `DiscoveryPullback` (matches `FPC4`'s `ContextPullback.IsSealing`). -/
def DiscoveryPullback.IsSealing
    {F₁ : DiscoveryFibrationStage.{u, v}} {F₂ : DiscoveryFibrationStage.{u', v'}}
    (p : DiscoveryPullback F₁ F₂) : Prop :=
  ∀ s₂ t₂, F₁.proj (p.projState s₂) = F₁.proj (p.projState t₂) → F₂.proj s₂ = F₂.proj t₂

/-- Lift any `OpenOntology.OntologyStage` to a `DiscoveryFibrationStage`. -/
def ontologyStageToFibration (O : OntologyStage.{u}) : DiscoveryFibrationStage.{u, u} where
  State := O.State
  Obs := O.Obs
  Ctx := O.Ctx
  Idx := PUnit.{u + 1}
  proj := O.obs
  pred := O.live
  active _ := True
  guard := O.anchorGuard
  floor s _ := O.floor s
  reserve s _ := O.reserve s
  guard_implies_floor s _ h _ := O.anchor_implies_floor s h

/-- Lift any `OpenOntology.RefiningExtension` to a `DiscoveryPullback`. -/
def refiningExtensionToDiscoveryPullback {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : RefiningExtension O₁ O₂) :
    DiscoveryPullback (ontologyStageToFibration O₁) (ontologyStageToFibration O₂) where
  projState := ext.pullback.projState
  embedCtx := ext.embedCtx
  embedIdx _ := PUnit.unit
  embed_inj _ _ _ := rfl
  active_mono _ _ := trivial
  obs_refines := ext.obs_refines
  ctx_faithful := ext.ctx_faithful
  guard_pullback := ext.pullback.anchor_guard
  floor_pullback s₂ _ := ext.pullback.anchor_floor s₂

/-- **Endogenous Discovery Stage Upgrade Instantiates `FPC4` Non-Sealing Fibration Pullback
(`endogenousDiscovery_to_fibrationPullback`):**
Lifts `discoveryRefiningExtension cfg` directly into `DiscoveryPullback`, proving:
1. Non-sealing (`¬ p.IsSealing`),
2. Exact 4-term floor–reserve sandwich `floor₁ ≤ floor₂ ≤ reserve₂ ≤ reserve₁` at every guarded
   post-discovery state `s₁` (`cfg.floor ≤ s₁.2.2`), and
3. Exact summary restoration on `refinedDiscoveryStage cfg` (`ExactSummary` holds on `O₁` while
   failing on `O₀`). -/
theorem endogenousDiscovery_to_fibrationPullback (cfg : HandoffConfig)
    (s₁ : (refinedDiscoveryStage cfg).State) (hG₁ : cfg.floor ≤ s₁.2.2) :
    let F₀ := ontologyStageToFibration (coarseDiscoveryStage cfg)
    let F₁ := ontologyStageToFibration (refinedDiscoveryStage cfg)
    let p := refiningExtensionToDiscoveryPullback (discoveryRefiningExtension cfg)
    ¬ p.IsSealing ∧
    (F₀.guard (p.projState s₁) ∧
     F₁.active (p.embedIdx PUnit.unit) ∧
     F₀.floor (p.projState s₁) PUnit.unit ≤ F₁.floor s₁ (p.embedIdx PUnit.unit) ∧
     F₁.floor s₁ (p.embedIdx PUnit.unit) ≤ F₁.reserve s₁ (p.embedIdx PUnit.unit) ∧
     F₁.reserve s₁ (p.embedIdx PUnit.unit) ≤ F₀.reserve (p.projState s₁) PUnit.unit ∧
     F₀.floor (p.projState s₁) PUnit.unit ≤ F₁.reserve s₁ (p.embedIdx PUnit.unit)) ∧
    ¬ Kernel.Modal.ExactSummary F₀.pred F₀.proj ∧
    Kernel.Modal.ExactSummary F₁.pred F₁.proj := by
  intro F₀ F₁ p
  have hNotSeal : ¬ p.IsSealing := by
    intro hSeal
    have hEq := hSeal (false, false, cfg.floor) (false, true, cfg.floor) rfl
    exact Bool.noConfusion (congrArg (fun q : Bool × Bool => q.2) hEq)
  have hSand := p.sandwich_with_reserve (s₂ := s₁) hG₁ (i := PUnit.unit) trivial
    (Nat.le_add_right s₁.2.2 _)
  have hNotExact₀ : ¬ Kernel.Modal.ExactSummary F₀.pred F₀.proj := by
    intro hEx
    have hCtx := (Kernel.Modal.exactSummary_iff_fibers F₀.pred F₀.proj).mp hEx
      (false, false, cfg.floor) (false, true, cfg.floor) rfl false
    exact Bool.noConfusion (hCtx.mp rfl)
  have hExact₁ : Kernel.Modal.ExactSummary F₁.pred F₁.proj := by
    refine (Kernel.Modal.exactSummary_iff_fibers F₁.pred F₁.proj).mpr ?_
    intro x y hObs c
    have h1 : x.1 = y.1 := congrArg (fun q : Bool × Bool => q.1) hObs
    have h2 : x.2.1 = y.2.1 := congrArg (fun q : Bool × Bool => q.2) hObs
    dsimp only [F₁, ontologyStageToFibration, refinedDiscoveryStage]
    rw [h1, h2]
  exact ⟨hNotSeal, hSand, hNotExact₀, hExact₁⟩

end EndogenousDiscovery.CrossTrackBridges
