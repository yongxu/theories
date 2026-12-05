import CatClosure.Fibration
import CatClosure.SheafGluing
import CatClosure.PassThroughLens
import Becoming.Context
import Becoming.Gluing
import Becoming.LinearGluing
import Becoming.OplaxHistory
import Becoming.SeamLoop
import Becoming.OpenComposition
import Becoming.PassThroughDiscovery
import OpenOntology.Core
import OpenConcern.Core

/-!
# CatClosure.Bridges — Explicit Instance Bridges to 10 Existing Repository Modules (`FPC4`)

Pure `0`-axiom (`[]`), `Init`-only unification bridges satisfying the Hard Unification Gate
(Board Rule 9): every one of the 3 categorical abstractions instantiates explicitly onto ≥ 3
existing repository modules and demonstrates net structural compression:

1. **Piece 1 (`CatClosure.Fibration`) — 4 Repository Modules:**
   - `Becoming.Kernel.Modal`: exact recovery of `ExactSummary` / `ContextEq` / `Closed`.
   - `OpenOntology.Core`: `OntologyStage` / `RefiningExtension` → `IndexedContext` / `ContextPullback`
     (absorbing `refiningExtension_preserves_exactSummary` and `sealing_blocks_fiberSplit_extension`);
     `AnchorPullback` → `ObligationPullback` (commuting with `comp` and instantiating `sandwich_with_reserve`).
   - `OpenConcern.Core`: `ConcernStage` / `ConcernPullback` → `IndexedObligation` / `ObligationPullback`
     (commuting with `comp` and instantiating the SAME `sandwich_with_reserve` theorem!).
   - `Becoming.OplaxHistory`: `FiberViabilitySplit` & `C2CoupledAlignmentWitness` → `IndexedContext.HasFiberSplit`.
2. **Piece 2 (`CatClosure.SheafGluing`) — 3 Repository Modules:**
   - `Becoming.Context`: `Local` support → `SectionPresheaf`, `Contextual.Glues` ↔ `LocalFamily`,
     and `Specker` locally consistent yet globally obstructed with no whole.
   - `Becoming.LinearGluing`: `LinearSystem` → `SectionPresheaf`, `LinearSystem.Contradicts` → `ObstructionCert`.
   - `Becoming.Gluing`: `ParitySystem` → `SectionPresheaf` with explicit `PresheafHom` into
     `LinearSystem.toLinear`, obstruction pullback, decidable `HasGlobalSection ↔ ¬ ∃ ks, S.Contradicts ks`,
     and concrete Mermin–Peres `Square` locally consistent yet globally obstructed witness.
3. **Piece 3 (`CatClosure.PassThroughLens`) — 3 Repository Modules:**
   - `Becoming.SeamLoop`: `MonitorControlledPlant` → `CausalLens`, joining `sharedFacadePlant` and
     `recognition_backedge_witness` with `FwdMerges` vs. coupled pass-through.
   - `Becoming.OpenComposition`: `OpenComponent` → `CausalLens`, commuting with `compose` / `hide`
     alarm routing and connecting `hide_silent_warn_forces_zero` to `BwdSevered`.
   - `Becoming.PassThroughDiscovery`: exact identity `applyStack = (composeLensStack _).fwd`,
     deriving deep bottleneck propagation, copy-vs.-bypass separation, and `eraseProbeSample` handoff
     severing directly from `CausalLens`.
-/

namespace CatClosure.Bridges

open Becoming.Kernel.Modal
open CatClosure.Fibration
open CatClosure.SheafGluing
open CatClosure.PassThroughLens

universe u v w

/-! ## Part 1: Fibration / Indexed Context Pullback Bridges (4 Repo Modules) -/

/-- **Bridge 1A (`Becoming.Kernel.Modal`):** Every context-indexed predicate family with projection
`q : S → Q` forms an `IndexedContext`. -/
def indexedContextOfModal {C : Type v} {S : Type u} {Q : Type u}
    (live : C → S → Prop) (q : S → Q) : IndexedContext.{u, v} where
  State := S
  Obs := Q
  Ctx := C
  proj := q
  pred := live

/-- Recovers `Becoming.Kernel.Modal.exactSummary_iff_fibers` from `IndexedContext.isExact_iff_fibers`. -/
theorem modal_exactSummary_via_fibration {C : Type v} {S : Type u} {Q : Type u}
    (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ s t, q s = q t → ContextEq live s t :=
  (indexedContextOfModal live q).isExact_iff_fibers

/-- **Bridge 1B (`OpenOntology.Core` — Context Fibration):** Every `OpenOntology.OntologyStage`
is an `IndexedContext`. -/
def indexedContextOfOntologyStage (O : OpenOntology.OntologyStage.{u}) : IndexedContext.{u, u} where
  State := O.State
  Obs := O.Obs
  Ctx := O.Ctx
  proj := O.obs
  pred := O.live

/-- Every `OpenOntology.RefiningExtension` is a Cartesian `ContextPullback`. -/
def contextPullbackOfRefiningExtension
    {O₁ : OpenOntology.OntologyStage.{u}} {O₂ : OpenOntology.OntologyStage.{v}}
    (ext : OpenOntology.RefiningExtension O₁ O₂) :
    ContextPullback (indexedContextOfOntologyStage O₁) (indexedContextOfOntologyStage O₂) where
  projState := ext.pullback.projState
  embedCtx := ext.embedCtx
  obs_refines := ext.obs_refines
  ctx_faithful := ext.ctx_faithful

/-- `RefiningExtension.comp` commutes identically with `ContextPullback.comp`. -/
theorem refiningExtension_comp_commutes
    {O₁ : OpenOntology.OntologyStage.{u}} {O₂ : OpenOntology.OntologyStage.{v}}
    {O₃ : OpenOntology.OntologyStage.{w}}
    (e₁₂ : OpenOntology.RefiningExtension O₁ O₂) (e₂₃ : OpenOntology.RefiningExtension O₂ O₃) :
    ContextPullback.PointwiseEq
      (contextPullbackOfRefiningExtension (OpenOntology.RefiningExtension.comp e₁₂ e₂₃))
      (ContextPullback.comp (contextPullbackOfRefiningExtension e₁₂)
        (contextPullbackOfRefiningExtension e₂₃)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Absorbs `OpenOntology.refiningExtension_preserves_exactSummary` in one line via `ContextPullback`. -/
theorem openOntology_exactSummary_via_fibration
    {O₁ : OpenOntology.OntologyStage.{u}} {O₂ : OpenOntology.OntologyStage.{v}}
    (ext : OpenOntology.RefiningExtension O₁ O₂) (hExact : ExactSummary O₁.live O₁.obs) :
    ExactSummary (fun c₁ s₂ => O₂.live (ext.embedCtx c₁) s₂) O₂.obs :=
  (contextPullbackOfRefiningExtension ext).preserves_exactSummary hExact

/-- Absorbs `OpenOntology.sealing_blocks_fiberSplit_extension` in one line via `ContextPullback`. -/
theorem openOntology_sealing_wall_via_fibration
    {O₁ : OpenOntology.OntologyStage.{u}} {O₂ : OpenOntology.OntologyStage.{v}}
    (ext : OpenOntology.RefiningExtension O₁ O₂) (hSeal : OpenOntology.SealingConstraint ext)
    {c₁ : O₁.Ctx} {s₂ t₂ : O₂.State}
    (hLegacyObs : O₁.obs (ext.pullback.projState s₂) = O₁.obs (ext.pullback.projState t₂))
    (hs : O₁.live c₁ (ext.pullback.projState s₂))
    (hnt : ¬ O₁.live c₁ (ext.pullback.projState t₂)) :
    O₂.obs s₂ = O₂.obs t₂ ∧
    O₂.live (ext.embedCtx c₁) s₂ ∧
    ¬ O₂.live (ext.embedCtx c₁) t₂ ∧
    ¬ ExactSummary O₂.live O₂.obs ∧
    (∀ cert : O₂.State → Prop, Closed (fun x y => O₂.obs x = O₂.obs y) cert →
      ¬ ((∀ u, O₂.live (ext.embedCtx c₁) u → cert u) ∧
         (∀ u, cert u → O₂.live (ext.embedCtx c₁) u))) := by
  have h := (contextPullbackOfRefiningExtension ext).sealing_propagates_split hSeal hLegacyObs hs hnt
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Bridge 1B' (`OpenOntology.Core` — Obligation Pullback):** Every `OntologyStage` is an
`IndexedObligation` at `Idx := PUnit`. -/
def obligationOfOntologyStage (O : OpenOntology.OntologyStage.{u}) : IndexedObligation.{u, 0} where
  State := O.State
  Idx := PUnit
  active _ := True
  guard := O.anchorGuard
  floor s _ := O.floor s
  reserve s _ := O.reserve s
  guard_implies_floor s _ hG _ := O.anchor_implies_floor s hG

/-- Every `OpenOntology.AnchorPullback` is an `ObligationPullback`. -/
def obligationPullbackOfAnchor
    {O₁ : OpenOntology.OntologyStage.{u}} {O₂ : OpenOntology.OntologyStage.{v}}
    (p : OpenOntology.AnchorPullback O₁ O₂) :
    ObligationPullback (obligationOfOntologyStage O₁) (obligationOfOntologyStage O₂) where
  projState := p.projState
  embedIdx _ := PUnit.unit
  embed_inj _ _ _ := rfl
  active_mono _ h := h
  guard_pullback := p.anchor_guard
  floor_pullback s₂ _ := p.anchor_floor s₂

/-- `AnchorPullback.comp` commutes pointwise with `ObligationPullback.comp`. -/
theorem anchorPullback_comp_commutes
    {O₁ : OpenOntology.OntologyStage.{u}} {O₂ : OpenOntology.OntologyStage.{v}}
    {O₃ : OpenOntology.OntologyStage.{w}}
    (p₁₂ : OpenOntology.AnchorPullback O₁ O₂) (p₂₃ : OpenOntology.AnchorPullback O₂ O₃)
    (s₃ : O₃.State) :
    (obligationPullbackOfAnchor (OpenOntology.AnchorPullback.comp p₁₂ p₂₃)).projState s₃ =
      (ObligationPullback.comp (obligationPullbackOfAnchor p₁₂)
        (obligationPullbackOfAnchor p₂₃)).projState s₃ :=
  rfl

/-- Derives the `OpenOntology.AdmissibleHandoff` 4-term floor–reserve sandwich from the shared
`ObligationPullback.sandwich_with_reserve` theorem. -/
theorem openOntology_handoff_sandwich_via_fibration
    {O₁ : OpenOntology.OntologyStage.{u}} {O₂ : OpenOntology.OntologyStage.{v}}
    {s₁ : O₁.State} {s₂ : O₂.State} {switchDraw : Nat}
    (h : OpenOntology.AdmissibleHandoff O₁ O₂ s₁ s₂ switchDraw) :
    O₁.anchorGuard s₁ ∧
    O₁.floor s₁ ≤ O₂.floor s₂ ∧
    O₂.floor s₂ ≤ O₂.reserve s₂ ∧
    O₂.reserve s₂ ≤ O₁.reserve s₁ ∧
    O₁.floor s₁ ≤ O₂.reserve s₂ := by
  have hG₂ : O₂.anchorGuard s₂ :=
    match h.target_cert with | ⟨_, hIn, hCert⟩ => (hCert.within s₂ hIn).1
  have hRes : O₂.reserve s₂ ≤ O₁.reserve (h.pullback.projState s₂) :=
    h.proj_source.symm ▸ Nat.le_trans (Nat.le_add_left (O₂.reserve s₂) switchDraw) h.reserve_after_switch
  have hS := (obligationPullbackOfAnchor h.pullback).sandwich_with_reserve
    (s₂ := s₂) hG₂ (i := PUnit.unit) trivial hRes
  exact ⟨h.proj_source ▸ hS.1, h.proj_source ▸ hS.2.2.1, hS.2.2.2.1,
    h.proj_source ▸ hS.2.2.2.2.1, h.proj_source ▸ hS.2.2.2.2.2⟩

/-- **Bridge 1C (`OpenConcern.Core` — Obligation Pullback):** Every `OpenConcern.ConcernStage`
is an `IndexedObligation` at `Idx := C.Entity`. -/
def obligationOfConcernStage (C : OpenConcern.ConcernStage.{u}) : IndexedObligation.{u, u} where
  State := C.base.State
  Idx := C.Entity
  active := C.concerned
  guard := C.base.anchorGuard
  floor := C.entityFloor
  reserve := C.entityReserve
  guard_implies_floor := C.concern_guard_floor

/-- Every `OpenConcern.ConcernPullback` is an `ObligationPullback`. -/
def obligationPullbackOfConcern
    {C₁ : OpenConcern.ConcernStage.{u}} {C₂ : OpenConcern.ConcernStage.{v}}
    (p : OpenConcern.ConcernPullback C₁ C₂) :
    ObligationPullback (obligationOfConcernStage C₁) (obligationOfConcernStage C₂) where
  projState := p.basePullback.projState
  embedIdx := p.embedEntity
  embed_inj := p.embed_inj
  active_mono := p.concern_monotone
  guard_pullback := p.basePullback.anchor_guard
  floor_pullback := p.entity_floor_le

/-- `ConcernPullback.comp` commutes pointwise with `ObligationPullback.comp` on states and entities. -/
theorem concernPullback_comp_commutes
    {C₁ : OpenConcern.ConcernStage.{u}} {C₂ : OpenConcern.ConcernStage.{v}}
    {C₃ : OpenConcern.ConcernStage.{w}}
    (p₁₂ : OpenConcern.ConcernPullback C₁ C₂) (p₂₃ : OpenConcern.ConcernPullback C₂ C₃) :
    (∀ s₃, (obligationPullbackOfConcern (OpenConcern.ConcernPullback.comp p₁₂ p₂₃)).projState s₃ =
      (ObligationPullback.comp (obligationPullbackOfConcern p₁₂)
        (obligationPullbackOfConcern p₂₃)).projState s₃) ∧
    (∀ e₁, (obligationPullbackOfConcern (OpenConcern.ConcernPullback.comp p₁₂ p₂₃)).embedIdx e₁ =
      (ObligationPullback.comp (obligationPullbackOfConcern p₁₂)
        (obligationPullbackOfConcern p₂₃)).embedIdx e₁) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Derives the full `OpenConcern.ConcernHandoff` per-entity 4-term floor–reserve sandwich from
the EXACT SAME shared `ObligationPullback.sandwich_with_reserve` theorem! -/
theorem openConcern_handoff_sandwich_via_fibration
    {C₁ : OpenConcern.ConcernStage.{u}} {C₂ : OpenConcern.ConcernStage.{v}}
    {s₁ : C₁.base.State} {s₂ : C₂.base.State} {switchDraw : Nat}
    (h : OpenConcern.ConcernHandoff C₁ C₂ s₁ s₂ switchDraw)
    (e : C₁.Entity) (hConc : C₁.concerned e) :
    C₁.base.anchorGuard s₁ ∧
    C₂.concerned (h.pullback.embedEntity e) ∧
    C₁.entityFloor s₁ e ≤ C₂.entityFloor s₂ (h.pullback.embedEntity e) ∧
    C₂.entityFloor s₂ (h.pullback.embedEntity e) ≤ C₂.entityReserve s₂ (h.pullback.embedEntity e) ∧
    C₂.entityReserve s₂ (h.pullback.embedEntity e) ≤ C₁.entityReserve s₁ e ∧
    C₁.entityFloor s₁ e ≤ C₂.entityReserve s₂ (h.pullback.embedEntity e) := by
  have hG₂ : C₂.base.anchorGuard s₂ :=
    match h.baseHandoff.target_cert with | ⟨_, hIn, hCert⟩ => (hCert.within s₂ hIn).1
  have hProj : h.pullback.basePullback.projState s₂ = s₁ :=
    h.pullback_agree.symm ▸ h.baseHandoff.proj_source
  have hS := (obligationPullbackOfConcern h.pullback).sandwich_with_reserve
    (s₂ := s₂) hG₂ (i := e) hConc (h.pullback.entity_reserve_le s₂ e)
  change C₁.base.anchorGuard (h.pullback.basePullback.projState s₂) ∧
    C₂.concerned (h.pullback.embedEntity e) ∧
    C₁.entityFloor (h.pullback.basePullback.projState s₂) e ≤
      C₂.entityFloor s₂ (h.pullback.embedEntity e) ∧
    C₂.entityFloor s₂ (h.pullback.embedEntity e) ≤
      C₂.entityReserve s₂ (h.pullback.embedEntity e) ∧
    C₂.entityReserve s₂ (h.pullback.embedEntity e) ≤
      C₁.entityReserve (h.pullback.basePullback.projState s₂) e ∧
    C₁.entityFloor (h.pullback.basePullback.projState s₂) e ≤
      C₂.entityReserve s₂ (h.pullback.embedEntity e) at hS
  rw [hProj] at hS
  exact hS

/-- **Bridge 1D (`Becoming.OplaxHistory`):** Every single-predicate viability projection
`(chiMap, K)` is a one-context `IndexedContext`, identifying `OplaxHistory.FiberViabilitySplit`
with `IndexedContext.HasFiberSplit`. -/
def indexedContextOfFiberSplit {U V : Type} (chiMap : U → V) (K : U → Prop) :
    IndexedContext.{0, 0} where
  State := U
  Obs := V
  Ctx := Unit
  proj := chiMap
  pred _ := K

/-- Exact identification of `OplaxHistory.FiberViabilitySplit` with `IndexedContext.HasFiberSplit`,
deriving `OplaxHistory.fiberSplit_refutes_macro_viability_soundness` from `split_refutes_exact`. -/
theorem oplax_fiberSplit_via_fibration {U V : Type} {chiMap : U → V} {K : U → Prop}
    (hSplit : Becoming.OplaxHistory.FiberViabilitySplit chiMap K) (Kq : V → Prop) :
    (indexedContextOfFiberSplit chiMap K).HasFiberSplit () ∧
    ¬ (indexedContextOfFiberSplit chiMap K).IsExact ∧
    ¬ ((∀ u, K u → Kq (chiMap u)) ∧ (∀ u, Kq (chiMap u) → K u)) := by
  have hFib : (indexedContextOfFiberSplit chiMap K).HasFiberSplit () := hSplit
  have hRef := (indexedContextOfFiberSplit chiMap K).split_refutes_exact hFib
  exact ⟨hFib, hRef.1, hRef.2 (fun u => Kq (chiMap u))
    (fun _ hx _ hEq => Eq.subst (motive := Kq) hEq hx)⟩

/-- Instantiates the `C₂` coupled 2-agent alignment witness directly through `CatClosure.Fibration`. -/
theorem c2_coupled_alignment_via_fibration (Kq : Nat → Prop) :
    (indexedContextOfFiberSplit
      Becoming.OplaxHistory.C2CoupledAlignmentWitness.c2ProjMicro
      (Becoming.Viability.Kernel Becoming.OplaxHistory.C2CoupledAlignmentWitness.proc
        Becoming.OplaxHistory.C2CoupledAlignmentWitness.guardS)).HasFiberSplit () ∧
    ¬ ((∀ s, Becoming.Viability.Kernel Becoming.OplaxHistory.C2CoupledAlignmentWitness.proc
          Becoming.OplaxHistory.C2CoupledAlignmentWitness.guardS s →
          Kq (Becoming.OplaxHistory.C2CoupledAlignmentWitness.c2ProjMicro s)) ∧
       (∀ s, Kq (Becoming.OplaxHistory.C2CoupledAlignmentWitness.c2ProjMicro s) →
          Becoming.Viability.Kernel Becoming.OplaxHistory.C2CoupledAlignmentWitness.proc
            Becoming.OplaxHistory.C2CoupledAlignmentWitness.guardS s)) :=
  let h := oplax_fiberSplit_via_fibration
    Becoming.OplaxHistory.C2CoupledAlignmentWitness.c2_coupled_fiber_split Kq
  ⟨h.1, h.2.2⟩

/-! ## Part 2: Sheaf / Gluing Obstruction Bridges (3 Repo Modules) -/

/-- **Bridge 2A (`Becoming.Context`):** Every `Becoming.Local within support` yields a
`SectionPresheaf`. -/
def presheafOfLocalSupport {K : Type u} {C : Type v} {V : Type w}
    (within : K → C → Prop) (support : K → (C → V) → Prop)
    (hLoc : Becoming.Local within support) : SectionPresheaf K C V where
  within := within
  support := support
  isLocal := hLoc

/-- For any `Contextual X` respecting a local `support`, `X.Glues s` builds a global section of
`presheafOfLocalSupport` and therefore any `ObstructionCert` refutes `X.Glues s` (absorbing
`Contextual.not_glues`). -/
theorem contextual_not_glues_via_obstruction {S : Type} {K : Type u} {C : Type v} {V : Type w}
    {X : Becoming.Contextual S K C V} {support : K → (C → V) → Prop}
    (hLoc : Becoming.Local X.within support)
    (hObs : ObstructionCert (presheafOfLocalSupport X.within support hLoc))
    {s : S} (hResp : X.Respects support s) :
    ¬ X.Glues s := by
  intro ⟨v, hv⟩
  exact hObs v (fun k => hLoc k (X.shows s k) v (fun c hc => hv k c hc) (hResp k))

/-- Specker's three boxes as a `SectionPresheaf`: locally consistent on every opening, yet
globally obstructed with no compatible family, no world gluing, and no global whole. -/
def speckerPresheaf : SectionPresheaf Becoming.Specker.Opening Becoming.Specker.Box Bool :=
  presheafOfLocalSupport Becoming.Specker.within Becoming.Specker.support Becoming.Specker.local_

/-- Cover selector for Specker's three boxes. -/
def speckerHome : Becoming.Specker.Box → Becoming.Specker.Opening
  | .a => .ab
  | .b => .bc
  | .c => .ca

/-- Complete sheaf-obstruction characterization of `Becoming.Specker`. -/
theorem specker_presheaf_via_sheaf :
    speckerPresheaf.LocallyConsistent ∧
    ObstructionCert speckerPresheaf ∧
    ¬ Nonempty (LocalFamily speckerPresheaf) ∧
    ¬ Becoming.Specker.world.Glues () ∧
    ¬ ∃ W : (Becoming.Specker.Box → Bool) → Prop,
        ∀ k u, speckerPresheaf.support k u ↔ restrictWhole speckerPresheaf.within W k u := by
  have hLoc : speckerPresheaf.LocallyConsistent := fun k =>
    match Becoming.Specker.unforced k (Becoming.Specker.first k) true (.inl rfl) with
    | ⟨v, hv, _⟩ => ⟨v, hv⟩
  have hObs : ObstructionCert speckerPresheaf :=
    (obstructionCert_iff_noGlobal speckerPresheaf).mpr Becoming.Specker.noGlobal
  have hCov : ∀ x, speckerPresheaf.within (speckerHome x) x := by
    intro x; cases x <;> exact .inl rfl
  have hNoFam := obstruction_refutes_localFamily speckerHome hCov hObs
  have hNoGlue := contextual_not_glues_via_obstruction Becoming.Specker.local_ hObs
    Becoming.Specker.respects
  have hInhab : ∃ k u, speckerPresheaf.support k u :=
    match hLoc .ab with | ⟨u, hu⟩ => ⟨.ab, u, hu⟩
  exact ⟨hLoc, hObs, hNoFam, hNoGlue, no_whole_of_obstruction hObs hInhab⟩

/-- **Bridge 2B (`Becoming.LinearGluing`):** Every `LinearSystem` is a `SectionPresheaf`. -/
def presheafOfLinearSystem {K C G A : Type} {M : Becoming.Amounts A}
    (S : Becoming.LinearSystem K C G M) : SectionPresheaf K C G :=
  presheafOfLocalSupport S.within S.support S.local_

/-- Every `LinearSystem.Contradicts ws` produces an `ObstructionCert` on `presheafOfLinearSystem S`,
deriving `NoGlobalSection` and refuting every contextual gluing in one step. -/
theorem linearContradicts_gives_obstruction {K C G A B : Type}
    {M : Becoming.Amounts A} {N : Becoming.Amounts B}
    {S : Becoming.LinearSystem K C G M}
    {ws : List (K × Becoming.Amounts.Additive M N)}
    (hContra : S.Contradicts ws) :
    ObstructionCert (presheafOfLinearSystem S) :=
  (obstructionCert_iff_noGlobal (presheafOfLinearSystem S)).mpr
    (Becoming.LinearSystem.contradicts_noGlobal hContra)

/-- **Bridge 2C (`Becoming.Gluing`):** Every `ParitySystem` is a `SectionPresheaf`. -/
def presheafOfParitySystem {K C : Type} (S : Becoming.ParitySystem K C) :
    SectionPresheaf K C Bool :=
  presheafOfLocalSupport S.within S.support S.local_

/-- Explicit `PresheafHom` from `presheafOfLinearSystem S.toLinear` to `presheafOfParitySystem S`:
pulls back linear gluing obstructions directly onto parity systems. -/
def parityToLinearPresheafHom {K C : Type} (S : Becoming.ParitySystem K C) :
    PresheafHom (presheafOfLinearSystem S.toLinear) (presheafOfParitySystem S) where
  pullOpen k := k
  mapAssign v := v
  preserves_support k v hv := (S.toLinear_support k v).mpr hv

/-- Parity contradiction pulls back via `PresheafHom.pullback_noGlobal` to an `ObstructionCert`. -/
theorem parity_contradicts_via_sheaf_pullback {K C : Type} {S : Becoming.ParitySystem K C}
    {ks : List K} (hContra : S.Contradicts ks) :
    ObstructionCert (presheafOfParitySystem S) :=
  (obstructionCert_iff_noGlobal (presheafOfParitySystem S)).mpr
    ((parityToLinearPresheafHom S).pullback_noGlobal
      ((obstructionCert_iff_noGlobal (presheafOfLinearSystem S.toLinear)).mp
        (linearContradicts_gives_obstruction (Becoming.ParitySystem.toLinear_contradicts hContra))))

/-- Exact sheaf gluing biconditional for decided parity systems (routing through `ParitySystem.noGlobal_iff`). -/
theorem parity_noGlobal_iff_contradicts_via_sheaf {K C : Type} [DecidableEq C]
    (S : Becoming.ParitySystem K C) (hDist : Becoming.Distinct S.claims)
    {all : List K} (hEvery : ∀ k, k ∈ all) :
    ObstructionCert (presheafOfParitySystem S) ↔ ∃ ks, S.Contradicts ks :=
  (obstructionCert_iff_noGlobal (presheafOfParitySystem S)).trans (S.noGlobal_iff hDist hEvery)

/-- **Concrete Mermin–Peres Square Sheaf Obstruction (`merminPeres_square_obstructed_via_sheaf`):**
Every one of the 6 lines is locally consistent (`Square.inLine`), yet `Square.lines_contradict`
pulls back to an `ObstructionCert` refuting every global section and global whole `W`. -/
theorem merminPeres_square_obstructed_via_sheaf :
    let P := presheafOfParitySystem Becoming.Square.paritySystem
    P.LocallyConsistent ∧
    ObstructionCert P ∧
    ¬ ∃ W : (Becoming.Square.Cell → Bool) → Prop,
        ∀ k u, P.support k u ↔ restrictWhole P.within W k u := by
  intro P
  have hLoc : P.LocallyConsistent := fun l =>
    ⟨Becoming.Square.inLine l,
     (Becoming.Square.support_iff l _).mpr (Becoming.Square.inLine_support l)⟩
  have hObs : ObstructionCert P :=
    parity_contradicts_via_sheaf_pullback Becoming.Square.lines_contradict
  have hInhab : ∃ k u, P.support k u :=
    match hLoc (.row Becoming.Square.i0) with | ⟨u, hu⟩ => ⟨.row Becoming.Square.i0, u, hu⟩
  exact ⟨hLoc, hObs, no_whole_of_obstruction hObs hInhab⟩

/-! ## Part 3: Bidirectional Causal Pass-Through Lens Bridges (3 Repo Modules) -/

/-- **Bridge 3A (`Becoming.SeamLoop`):** Wrap a `MonitorControlledPlant` + readout `obs` at step `t`
as a `CausalLens` exposing the observed prefix up to `t` forward and routing a monitor refutation
verdict `Bool` backward to `switchStep` (`true`) vs. `drainStep t` (`false`). -/
def seamPlantLens {S Obs : Type} (P : Becoming.SeamLoop.MonitorControlledPlant S)
    (obs : S → Obs) (t : Nat) : CausalLens (Nat → S) S (List Obs) Bool where
  fwd tr := Becoming.PremiseRecognition.tracePrefix (Becoming.PremiseRecognition.upStreamOf obs tr) t
  bwd tr refuted := if refuted then P.switchStep (tr t) else P.drainStep t (tr t)

/-- **Shared-Facade Plant Pass-Through vs. Forward-Severing Wall (`seamLoop_passThrough_vs_severed`):**
On `SeamLoop.sharedFacadePlant` at `initPlant 6`, joins `SeamLoop.recognition_backedge_witness`
with `PassThroughLens.FwdMerges`:
1. The reserve-reading lens (`obs := fun s => s.sub`) preserves pass-through: `stepViolationMonitor 1`
   switches at `t = 1` and keeps `1 ≤ sub` eternally.
2. The facade observation lens (`obs := fun s => s.obs`) satisfies `FwdMerges` between `honestSched`
   and `rawDrainOrbit` at every `t ≤ 3`, forcing EVERY sound `obs`-only monitor to leave the plant
   unswitched and collapsed to `sub = 0` at `t = 3`. -/
theorem seamLoop_passThrough_vs_severed :
    let s₀ := Becoming.PerformativeRecognition.initPlant 6
    let P := Becoming.SeamLoop.sharedFacadePlant
    let trHon := Becoming.PerformativeRecognition.runSchedule
      Becoming.PerformativeRecognition.honestSched s₀
    let trDrain := Becoming.SeamLoop.rawDrainOrbit P s₀
    let facadeLens := seamPlantLens P (fun s => s.obs) 3
    let mFast := Becoming.PremiseRecognition.stepViolationMonitor 1
    let PlantPremise : (Nat → Becoming.PerformativeRecognition.PlantState) → Prop :=
      fun tr => ∀ t, 1 ≤ (tr t).sub
    -- 1. Intact reserve lens keeps floor >= 1 eternally
    ((Becoming.SeamLoop.monitorControlledOrbit P (fun s => s.sub) mFast s₀ 2).2.1 = true ∧
      ∀ t, 1 ≤ (Becoming.SeamLoop.monitorControlledOrbit P (fun s => s.sub) mFast s₀ t).1.sub) ∧
    -- 2. Forward-severed facade lens merges honest and draining runs at t = 3 and collapses
    (FwdMerges facadeLens trHon trDrain ∧
      ∀ m₂ : Becoming.PremiseRecognition.PremiseMonitor Nat,
        Becoming.PremiseRecognition.MonitorSound PlantPremise (fun s => s.obs) m₂ →
        (Becoming.SeamLoop.monitorControlledOrbit P (fun s => s.obs) m₂ s₀ 3).2.1 = false ∧
        (Becoming.SeamLoop.monitorControlledOrbit P (fun s => s.obs) m₂ s₀ 3).1.sub = 0) := by
  intro s₀ P trHon trDrain facadeLens mFast PlantPremise
  have hWit := Becoming.SeamLoop.recognition_backedge_witness
  have hAgree3 : ∀ t, t ≤ 3 → (trHon t).obs = (trDrain t).obs := by
    intro t ht
    have hH : (trHon t).obs = 1 := by
      change (Becoming.PerformativeRecognition.runSchedule
        Becoming.PerformativeRecognition.honestSched
        (Becoming.PerformativeRecognition.initPlant 6) t).obs = 1
      rw [Becoming.PerformativeRecognition.honestSched_state 6 (by decide) t]
    rw [hH]
    match t with
    | 0 | 1 | 2 | 3 => rfl
    | n + 4 => exact absurd ht (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 3 < 4) (Nat.le_add_left 4 n)))
  have hMerge : FwdMerges facadeLens trHon trDrain := by
    show Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf (fun s => s.obs) trHon) 3 =
      Becoming.PremiseRecognition.tracePrefix
        (Becoming.PremiseRecognition.upStreamOf (fun s => s.obs) trDrain) 3
    exact Becoming.PremiseRecognition.tracePrefix_eq_of_agree
      (f := Becoming.PremiseRecognition.upStreamOf (fun s => s.obs) trHon)
      (g := Becoming.PremiseRecognition.upStreamOf (fun s => s.obs) trDrain)
      hAgree3
  exact ⟨⟨hWit.1.2.1, hWit.1.2.2⟩,
    ⟨hMerge, fun m₂ hS => ⟨(hWit.2.1 m₂ hS).2.1, (hWit.2.1 m₂ hS).2.2⟩⟩⟩

/-- **Bridge 3B (`Becoming.OpenComposition`):** Wrap an `OpenComponent S Obs Dist Int Ext` as a
`CausalLens` exposing `(obs, emitAlarm s obs)` forward and propagating an external alarm +
disturbance `(alExt, dist)` backward into `C.next s (obs, alExt || C.emitAlarm s obs) dist`. -/
def openComponentAlarmLens {S Obs Dist Int Ext : Type}
    (C : Becoming.OpenComposition.OpenComponent S Obs Dist Int Ext) :
    CausalLens (S × Obs) S (Obs × Bool) (Bool × Dist) where
  fwd p := (p.2, C.emitAlarm p.1 p.2)
  bwd p ad := C.next p.1 (p.2, ad.1 || C.emitAlarm p.1 p.2) ad.2

/-- Composing two `OpenComponent`s routes each component's alarm back-edge identically to its
component lens (with shared external alarm `alExt` broadcast to both). -/
theorem openComponent_compose_lens_backedge
    {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext : Type}
    (A : Becoming.OpenComposition.OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (B : Becoming.OpenComposition.OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext)
    (s₁ : S₁) (s₂ : S₂) (o₁ : Obs₁) (o₂ : Obs₂) (al : Bool) (d₁ : Dist₁) (d₂ : Dist₂) :
    (Becoming.OpenComposition.OpenComponent.compose A B).next (s₁, s₂) ((o₁, o₂), al) (d₁, d₂) =
      (A.next s₁ (o₁, al) d₁, B.next s₂ (o₂, al) d₂) ∧
    (openComponentAlarmLens A).bwd (s₁, o₁) (al, d₁) =
      A.next s₁ (o₁, al || A.emitAlarm s₁ o₁) d₁ ∧
    (openComponentAlarmLens B).bwd (s₂, o₂) (al, d₂) =
      B.next s₂ (o₂, al || B.emitAlarm s₂ o₂) d₂ :=
  ⟨rfl, rfl, rfl⟩

/-- `OpenComponent.hide` internalizes the alarm back-edge of `openComponentAlarmLens C`: the
first component of a `hide` step IS `(openComponentAlarmLens C).bwd (p.1, wireObs o p.2) (al, d)`. -/
theorem openComponent_hide_lens_backedge
    {S Obs ObsOuter Dist Int ExtKeep ExtHide : Type}
    (C : Becoming.OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide))
    (G_hide : ExtHide → (ExtHide → Nat) → Nat)
    (wireObs : ObsOuter → (ExtHide → Nat) → Obs)
    (p : S × (ExtHide → Nat)) (o : ObsOuter) (al : Bool) (d : Dist) :
    ((Becoming.OpenComposition.OpenComponent.hide C G_hide wireObs).next p (o, al) d).1 =
      (openComponentAlarmLens C).bwd (p.1, wireObs o p.2) (al, d) :=
  rfl

/-- **Alarm-Channel Severing Wall (`openComponent_silent_alarm_wall`):**
If an `OpenComponent` has a backward-severed alarm input (`∀ s o al₁ al₂ d, C.next s (o, al₁) d = C.next s (o, al₂) d`),
then `openComponentAlarmLens C` is insensitive to the alarm bit, AND whenever a contract's
`warnObs` is silent (`∀ ob, ¬ c.warnObs ob`), `OpenComposition.hide_silent_warn_forces_zero`
forces every hidden cap and critical floor to `0`. -/
theorem openComponent_silent_alarm_wall
    {S Obs ObsOuter Dist Int ExtKeep ExtHide : Type}
    {C : Becoming.OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {init : S} (c : Becoming.OpenComposition.InterfaceContract C init)
    (wireObs : ObsOuter → (ExtHide → Nat) → Obs)
    (x_crit_hide warnHide : ExtHide → Nat)
    (hSilent : ∀ ob, ¬ c.warnObs ob) (o : ObsOuter)
    (hWire : ∀ o' xh, (∃ k, xh k < warnHide k) → c.warnObs (wireObs o' xh))
    (hMargin : ∀ k, x_crit_hide k + (c.maxLag + 1) * c.preCapExt (Sum.inr k) ≤ warnHide k)
    (hAlarmIgnored : ∀ s ob al₁ al₂ d, C.next s (ob, al₁) d = C.next s (ob, al₂) d) :
    (∀ p al₁ al₂ d,
      (openComponentAlarmLens C).bwd p (al₁, d) = (openComponentAlarmLens C).bwd p (al₂, d)) ∧
    (∀ k, warnHide k = 0 ∧ c.preCapExt (Sum.inr k) = 0 ∧ x_crit_hide k = 0) :=
  ⟨fun p _ _ d => hAlarmIgnored p.1 p.2 _ _ d,
   fun k => Becoming.OpenComposition.hide_silent_warn_forces_zero c wireObs x_crit_hide warnHide
     hSilent o hWire hMargin k⟩

/-- **Bridge 3C (`Becoming.PassThroughDiscovery`):** Lift any forward layer `f : S → S` to a
transparent-backedge endolens `(fwd := f, bwd _ u := u)`. -/
def layerToLens {S : Type u} {U : Type v} (f : S → S) : CausalLens S U S U where
  fwd := f
  bwd _ u := u

/-- **Exact Stack Identity (`applyStack_eq_lensStack_fwd`):**
`Becoming.PassThroughDiscovery.applyStack layers x` is IDENTICAL to
`(composeLensStack (layers.map layerToLens)).fwd x` for every list `layers` (`0` axioms). -/
theorem applyStack_eq_lensStack_fwd {S : Type u} {U : Type v} :
    ∀ (layers : List (S → S)) (x : S),
      Becoming.PassThroughDiscovery.applyStack layers x =
        (composeLensStack (layers.map (layerToLens (U := U)))).fwd x
  | [], _ => rfl
  | f :: rest, x => applyStack_eq_lensStack_fwd rest (f x)

/-- Derives `PassThroughDiscovery.bottleneck_merges_deep` directly from `fwd_merge_propagates_stack`. -/
theorem passThrough_bottleneck_via_lens {S : Type u}
    (pre : List (S → S)) (layer : S → S) (suf : List (S → S)) {x y : S}
    (hMerge : layer (Becoming.PassThroughDiscovery.applyStack pre x) =
      layer (Becoming.PassThroughDiscovery.applyStack pre y)) :
    Becoming.PassThroughDiscovery.applyStack (pre ++ layer :: suf) x =
      Becoming.PassThroughDiscovery.applyStack (pre ++ layer :: suf) y := by
  have hL : (layerToLens (U := Unit) layer).fwd
      ((composeLensStack (pre.map (layerToLens (U := Unit)))).fwd x) =
      (layerToLens (U := Unit) layer).fwd
      ((composeLensStack (pre.map (layerToLens (U := Unit)))).fwd y) := by
    rw [← applyStack_eq_lensStack_fwd pre x, ← applyStack_eq_lensStack_fwd pre y]
    exact hMerge
  have hStack := fwd_merge_propagates_stack
    (pre.map (layerToLens (U := Unit))) (layerToLens (U := Unit) layer)
    (suf.map (layerToLens (U := Unit))) hL
  have hMapApp : (pre ++ layer :: suf).map (layerToLens (U := Unit)) =
      pre.map (layerToLens (U := Unit)) ++
        layerToLens (U := Unit) layer :: suf.map (layerToLens (U := Unit)) := by
    clear hMerge hL hStack
    induction pre with
    | nil => rfl
    | cons _ _ ih => exact congrArg (_ :: ·) ih
  rw [applyStack_eq_lensStack_fwd (U := Unit) (pre ++ layer :: suf) x,
      applyStack_eq_lensStack_fwd (U := Unit) (pre ++ layer :: suf) y, hMapApp]
  exact hStack

/-- **Handoff Erasure as Lens Forward Severing (`handoff_erasure_via_lens`):**
Models tick-1 handoff after `eraseProbeSample` as a `CausalLens` on `EpisodeStart`; proves
`FwdMerges` on the calibrated conflict pair `(true, false, false, false)` vs `(true, true, false, false)`,
refuting every successor auditor directly from `fwd_severed_refutes_auditor`. -/
def erasedHandoffLens :
    CausalLens Becoming.PassThroughDiscovery.EpisodeStart Bool
      ((Bool × Bool) × Option Bool × Bool) Bool where
  fwd x := Becoming.PassThroughDiscovery.eraseProbeSample
    (Becoming.PassThroughDiscovery.visibleHistory
      (Becoming.PassThroughDiscovery.runTick0
        Becoming.PassThroughDiscovery.endogenousDiscoveryPolicy.chooseProbe x))
  bwd _ a := a

/-- Erasing the probe sample severs forward pass-through on calibrated anomalous starts, refuting
every successor auditor `M` (unifying `PassThroughDiscovery.handoff_erasure_refutes`). -/
theorem handoff_erasure_via_lens :
    let x0 : Becoming.PassThroughDiscovery.EpisodeStart := ⟨true, false, false, false⟩
    let x1 : Becoming.PassThroughDiscovery.EpisodeStart := ⟨true, true, false, false⟩
    let Safe : Becoming.PassThroughDiscovery.EpisodeStart → Bool → Prop :=
      fun x a => a = Becoming.PassThroughDiscovery.targetResponse x
    FwdMerges erasedHandoffLens x0 x1 ∧
    ∀ M : ((Bool × Bool) × Option Bool × Bool) → Bool,
      ¬ (Safe x0 (closeLoop erasedHandoffLens M x0) ∧
         Safe x1 (closeLoop erasedHandoffLens M x1)) :=
  ⟨rfl, fun M => fwd_severed_refutes_auditor (L := erasedHandoffLens)
    (x := ⟨true, false, false, false⟩) (y := ⟨true, true, false, false⟩)
    (Safe := fun x a => a = Becoming.PassThroughDiscovery.targetResponse x)
    rfl (fun _ => rfl) (fun _ h0 h1 => Bool.noConfusion (h0.symm.trans h1)) M⟩

end CatClosure.Bridges
