import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.Weightings
import Becoming.Boundaries
import Becoming.EvaluativeIndependence
import OpenConcern.Core
import FrontierB.RevealedPreferenceCore
import ScopeOrderFormation.EndogenousOrder
import ScopeOrderFormation.WideningAndFirewall

/-!
# Cross-Track Pullback Alignment (`FPC4`) & Coalition Scope Expansion (`FPC6`) (`ScopeOrderFormation.CrossTrackPullback`)

Row `FPC7` (Deep-Water 3, Method §12 Open Item 12), Part 3. Pure `0`-axiom (`[]`), `Init`-only L1
module (`0` Mathlib, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` warnings).

Delivers cross-track handoff bridges without importing sibling unmerged branches (Board Rule 10):
1. **Contravariant Concern-Circle Pullback (aligned with `FPC4` `IndexedObligation` /
   `ObligationPullback` and joined directly to `OpenConcern.Core`):**
   - `EndoScopeObligation` and `ScopeWideningPullback` (with `id`, `comp`, and the 4-term
     floor–reserve sandwich `ScopeWideningPullback.sandwich`:
     `floor₁ ≤ floor₂ ≤ reserve₂ ≤ reserve₁`);
   - Direct canonical bridge `concernPullback_to_scopeWideningPullback` from `OpenConcern.Core`;
   - Concrete non-sealing handoff witness `endogenous_widening_lifts_to_concern_handoff` lifting
     `narrowFormation → wideFormation` into an `OpenConcern.ConcernHandoff` with
     `¬ OpenConcern.ConcernSealing`, while keeping `.oneWayBearer` outside scope;
   - **Sharp Contraction Wall (`amnesic_scope_contraction_rejected`):** pigeonhole anti-aliasing
     refutation proving that NO `OpenConcern.ConcernHandoff` and NO `ScopeWideningPullback` can
     contract `wideConcernStage` (3 concerned entities) back to `narrowConcernStage` (2 concerned
     entities).
2. **Coalition Reciprocal Scope Expansion (aligned with `FPC6` coalition transition & escape):**
   - `CoalitionReciprocalSystem` formalizing cyclic shared-substrate / mutual-protection coupling
     across a coalition `inCoalition : Agent → Bool`;
   - `coalition_reciprocal_coupling_expands_member_scopes`: proves every member's closure covers
     the entire coalition, derives `Becoming.CentersWithin` and coalition-wide de se
     `StandpointInvariant` via `Becoming.ownClosure_standpointInvariant_iff_centersWithin`, lifts
     the shared intersection of members' viability orders to `Weighting.IncreasingInOwn` on
     `inCoalition`, AND proves the sharp external Firewall-2 boundary for any uncoupled outsider
     (`ParamIndep.cannot_entail`);
   - Concrete 3-member ring + 1 external one-way bearer witness
     `three_member_coalition_plus_outsider_witness`.
3. **Master Synthesis (`scope_order_formation_master_theorem`):**
   Unifies Pillars 1–3, all sharp impossibility walls, Firewall 1, Firewall 2, and the exact seam
   dichotomy in one `0`-axiom theorem.
-/

namespace ScopeOrderFormation.CrossTrackPullback

open Becoming
open Becoming.Kernel.Modal
open Generative
open OpenOntology
open OpenConcern
open FrontierB.RevealedPreferenceCore
open ScopeOrderFormation.EndogenousOrder
open ScopeOrderFormation.WideningAndFirewall

universe u v w u' v' w'

/-! ## Section 1: Contravariant Concern-Circle Pullback (`FPC4` & `OpenConcern.Core` Alignment) -/

set_option genInjectivity false in
/-- Polymorphic endogenous-scope obligation stage, structurally aligned field-for-field with
`FPC4` (`CatClosure.Fibration.IndexedObligation`) and `OpenConcern.ConcernStage`. -/
structure EndoScopeObligation : Type (max (u + 1) (v + 1)) where
  State : Type u
  Entity : Type v
  inScope : Entity → Prop
  guard : State → Prop
  floor : State → Entity → Nat
  reserve : State → Entity → Nat
  guard_implies_floor : ∀ s e, guard s → inScope e → floor s e ≤ reserve s e

set_option genInjectivity false in
/-- Contravariant scope-widening pullback, structurally aligned with `FPC4`
(`CatClosure.Fibration.ObligationPullback`) and `OpenConcern.ConcernPullback`:
projects states contravariantly, embeds in-scope entities covariantly without aliasing, pulls back
guards, never lowers legacy floors, and never inflates legacy reported reserves. -/
structure ScopeWideningPullback
    (O₁ : EndoScopeObligation.{u, v}) (O₂ : EndoScopeObligation.{u', v'}) :
    Type (max u v u' v') where
  projState : O₂.State → O₁.State
  embedEntity : O₁.Entity → O₂.Entity
  embed_inj : ∀ e e', embedEntity e = embedEntity e' → e = e'
  scope_mono : ∀ e, O₁.inScope e → O₂.inScope (embedEntity e)
  guard_pullback : ∀ s₂, O₂.guard s₂ → O₁.guard (projState s₂)
  floor_pullback : ∀ s₂ e, O₁.floor (projState s₂) e ≤ O₂.floor s₂ (embedEntity e)
  reserve_noninflate : ∀ s₂ e, O₂.reserve s₂ (embedEntity e) ≤ O₁.reserve (projState s₂) e

/-- Identity scope-widening pullback. -/
def ScopeWideningPullback.id (O : EndoScopeObligation.{u, v}) : ScopeWideningPullback O O where
  projState s := s
  embedEntity e := e
  embed_inj _ _ h := h
  scope_mono _ h := h
  guard_pullback _ h := h
  floor_pullback _ _ := Nat.le_refl _
  reserve_noninflate _ _ := Nat.le_refl _

/-- Composition of contravariant scope-widening pullbacks. -/
def ScopeWideningPullback.comp
    {O₁ : EndoScopeObligation.{u, v}} {O₂ : EndoScopeObligation.{u', v'}}
    {O₃ : EndoScopeObligation.{w, w'}}
    (p₁₂ : ScopeWideningPullback O₁ O₂) (p₂₃ : ScopeWideningPullback O₂ O₃) :
    ScopeWideningPullback O₁ O₃ where
  projState s₃ := p₁₂.projState (p₂₃.projState s₃)
  embedEntity e₁ := p₂₃.embedEntity (p₁₂.embedEntity e₁)
  embed_inj _ _ h := p₁₂.embed_inj _ _ (p₂₃.embed_inj _ _ h)
  scope_mono e₁ h := p₂₃.scope_mono _ (p₁₂.scope_mono e₁ h)
  guard_pullback s₃ h := p₁₂.guard_pullback _ (p₂₃.guard_pullback s₃ h)
  floor_pullback s₃ e₁ :=
    Nat.le_trans (p₁₂.floor_pullback (p₂₃.projState s₃) e₁)
      (p₂₃.floor_pullback s₃ (p₁₂.embedEntity e₁))
  reserve_noninflate s₃ e₁ :=
    Nat.le_trans (p₂₃.reserve_noninflate s₃ (p₁₂.embedEntity e₁))
      (p₁₂.reserve_noninflate (p₂₃.projState s₃) e₁)

/-- **Full 4-Term Floor–Reserve Sandwich (`ScopeWideningPullback.sandwich`, `0` axioms):**
Every `ScopeWideningPullback` preserves guards, scope membership, and the 4-term chain
`O₁.floor (projState s₂) e ≤ O₂.floor s₂ (embedEntity e) ≤ O₂.reserve s₂ (embedEntity e) ≤ O₁.reserve (projState s₂) e`. -/
theorem ScopeWideningPullback.sandwich
    {O₁ : EndoScopeObligation.{u, v}} {O₂ : EndoScopeObligation.{u', v'}}
    (p : ScopeWideningPullback O₁ O₂) {s₂ : O₂.State} (hG₂ : O₂.guard s₂)
    {e : O₁.Entity} (hIn : O₁.inScope e) :
    O₁.guard (p.projState s₂) ∧
    O₂.inScope (p.embedEntity e) ∧
    O₁.floor (p.projState s₂) e ≤ O₂.floor s₂ (p.embedEntity e) ∧
    O₂.floor s₂ (p.embedEntity e) ≤ O₂.reserve s₂ (p.embedEntity e) ∧
    O₂.reserve s₂ (p.embedEntity e) ≤ O₁.reserve (p.projState s₂) e ∧
    O₁.floor (p.projState s₂) e ≤ O₂.reserve s₂ (p.embedEntity e) := by
  have hG₁ := p.guard_pullback s₂ hG₂
  have hIn₂ := p.scope_mono e hIn
  have hFl := p.floor_pullback s₂ e
  have hMid := O₂.guard_implies_floor s₂ (p.embedEntity e) hG₂ hIn₂
  have hRes := p.reserve_noninflate s₂ e
  exact ⟨hG₁, hIn₂, hFl, hMid, hRes, Nat.le_trans hFl hMid⟩

/-- Canonical projection from `OpenConcern.ConcernStage.{u}` to `EndoScopeObligation.{u, u}`. -/
def ofConcernStage (C : ConcernStage.{u}) : EndoScopeObligation.{u, u} where
  State := C.base.State
  Entity := C.Entity
  inScope := C.concerned
  guard := C.base.anchorGuard
  floor := C.entityFloor
  reserve := C.entityReserve
  guard_implies_floor := C.concern_guard_floor

/-- Every `OpenConcern.ConcernPullback C₁ C₂` canonically yields a `ScopeWideningPullback`. -/
def concernPullback_to_scopeWideningPullback
    {C₁ : ConcernStage.{u}} {C₂ : ConcernStage.{v}}
    (p : ConcernPullback C₁ C₂) :
    ScopeWideningPullback (ofConcernStage C₁) (ofConcernStage C₂) where
  projState := p.basePullback.projState
  embedEntity := p.embedEntity
  embed_inj := p.embed_inj
  scope_mono := p.concern_monotone
  guard_pullback := p.basePullback.anchor_guard
  floor_pullback := p.entity_floor_le
  reserve_noninflate := p.entity_reserve_le

/-! ### Concrete Non-Sealing Endogenous Widening Handoff & Amnesic Contraction Wall -/

set_option genInjectivity false in
/-- State `(rCenter, rFeeder, rExt, rBearer)` tracking reserves of all 4 processes in `WideItem`. -/
structure WideStageState where
  rCenter : Nat
  rFeeder : Nat
  rExt : Nat
  rBearer : Nat

/-- Extract entity reserve from `WideStageState`. -/
def wideEntityReserve (st : WideStageState) (e : WideItem) : Nat :=
  match e with
  | .center => st.rCenter
  | .localFeeder => st.rFeeder
  | .ext => st.rExt
  | .oneWayBearer => st.rBearer

/-- Conservative minimum reserve across the narrow reciprocal scope `{.center, .localFeeder}`. -/
def narrowStageMinRes (st : WideStageState) : Nat :=
  OpenConcern.natMin st.rCenter st.rFeeder

/-- Conservative minimum reserve across the widened reciprocal scope `{.center, .localFeeder, .ext}`. -/
def wideStageMinRes (st : WideStageState) : Nat :=
  OpenConcern.natMin (OpenConcern.natMin st.rCenter st.rFeeder) st.rExt

/-- `OpenConcern.ConcernStage` for the narrow reciprocal regime (`concerned := narrowScope = true`). -/
def narrowConcernStage : ConcernStage.{0} where
  base :=
    { State := WideStageState
      Act := Unit
      Obs := WideStageState
      Ctx := WideItem
      proc := ⟨fun st _ st' => st' = st⟩
      obs st := st
      anchorGuard st := 2 ≤ st.rCenter ∧ 2 ≤ st.rFeeder
      localGuard st := 2 ≤ st.rCenter ∧ 2 ≤ st.rFeeder
      reserve st := narrowStageMinRes st
      floor _ := 2
      ifaceDraw _ := 1
      stepDraw _ _ := 1
      live e st := 2 ≤ wideEntityReserve st e
      anchor_implies_floor _ h := OpenConcern.le_natMin h.1 h.2 }
  Entity := WideItem
  concerned e := narrowScope e = true
  entityFloor _ _ := 2
  entityReserve := wideEntityReserve
  harm _ _ _ := False
  concern_guard_floor _ e h hC := by
    cases e with
    | center => exact h.1
    | localFeeder => exact h.2
    | ext => exact Bool.noConfusion hC
    | oneWayBearer => exact Bool.noConfusion hC

/-- `OpenConcern.ConcernStage` for the widened shared-substrate regime (`concerned := wideScope = true`). -/
def wideConcernStage : ConcernStage.{0} where
  base :=
    { State := WideStageState
      Act := Unit
      Obs := WideStageState
      Ctx := WideItem
      proc := ⟨fun st _ st' => st' = st⟩
      obs st := st
      anchorGuard st := (2 ≤ st.rCenter ∧ 2 ≤ st.rFeeder) ∧ 2 ≤ st.rExt
      localGuard st := (2 ≤ st.rCenter ∧ 2 ≤ st.rFeeder) ∧ 2 ≤ st.rExt
      reserve st := wideStageMinRes st
      floor _ := 2
      ifaceDraw _ := 1
      stepDraw _ _ := 1
      live e st := 2 ≤ wideEntityReserve st e
      anchor_implies_floor _ h := OpenConcern.le_natMin (OpenConcern.le_natMin h.1.1 h.1.2) h.2 }
  Entity := WideItem
  concerned e := wideScope e = true
  entityFloor _ _ := 2
  entityReserve := wideEntityReserve
  harm _ _ _ := False
  concern_guard_floor _ e h hC := by
    cases e with
    | center => exact h.1.1
    | localFeeder => exact h.1.2
    | ext => exact h.2
    | oneWayBearer => exact Bool.noConfusion hC

/-- Initial well-buffered state `(4, 4, 4, 4)` for the widening handoff witness. -/
def wideInitState : WideStageState := ⟨4, 4, 4, 4⟩

/-- **Theorem 3.1 (`endogenous_widening_lifts_to_concern_handoff`, `0` axioms):**
Shared-substrate scope widening (`narrowScope ⊂ wideScope`) lifts constructively into a genuine
`OpenConcern.ConcernHandoff` (and `ScopeWideningPullback`) from `narrowConcernStage` to
`wideConcernStage`:
1. The handoff is **non-sealing** (`¬ OpenConcern.ConcernSealing h.pullback`), because `.ext`
   genuinely enters `wideConcernStage.concerned` outside `narrowConcernStage.concerned`;
2. Every legacy concerned entity (`narrowScope e = true`) satisfies the full 4-term floor–reserve
   sandwich via BOTH `OpenConcern.concernHandoff_preserves_concern_obligations` AND
   `ScopeWideningPullback.sandwich`;
3. `.oneWayBearer` remains outside `wideConcernStage.concerned` (Firewall 2 intact). -/
theorem endogenous_widening_lifts_to_concern_handoff :
    ∃ h : ConcernHandoff narrowConcernStage wideConcernStage wideInitState wideInitState 0,
      ¬ ConcernSealing h.pullback ∧
      Viability.Kernel wideConcernStage.base.proc wideConcernStage.base.fullGuard wideInitState ∧
      (∀ e : WideItem, narrowConcernStage.concerned e →
        wideConcernStage.concerned (h.pullback.embedEntity e) ∧
        narrowConcernStage.entityFloor wideInitState e ≤
          wideConcernStage.entityFloor wideInitState (h.pullback.embedEntity e) ∧
        wideConcernStage.entityFloor wideInitState (h.pullback.embedEntity e) ≤
          wideConcernStage.entityReserve wideInitState (h.pullback.embedEntity e) ∧
        wideConcernStage.entityReserve wideInitState (h.pullback.embedEntity e) ≤
          narrowConcernStage.entityReserve wideInitState e) ∧
      ¬ wideConcernStage.concerned .oneWayBearer := by
  let basePb : AnchorPullback narrowConcernStage.base wideConcernStage.base :=
    { projState := fun st => st
      anchor_guard := fun _ h => h.1
      anchor_floor := fun _ => Nat.le_refl 2 }
  have hCert : Viability.Certificate wideConcernStage.base.proc wideConcernStage.base.fullGuard
      (fun st => (2 ≤ st.rCenter ∧ 2 ≤ st.rFeeder) ∧ 2 ≤ st.rExt) :=
    ⟨fun _ h => ⟨h, h⟩, fun _ _ _ hStep h => hStep.symm ▸ h⟩
  have hInitG : (2 ≤ wideInitState.rCenter ∧ 2 ≤ wideInitState.rFeeder) ∧ 2 ≤ wideInitState.rExt :=
    ⟨⟨by decide, by decide⟩, by decide⟩
  let hBase : AdmissibleHandoff narrowConcernStage.base wideConcernStage.base
      wideInitState wideInitState 0 :=
    { pullback := basePb
      proj_source := rfl
      afford_switch := by decide
      reserve_after_switch := by decide
      headroom_cone := ⟨(), by decide⟩
      target_cert := ⟨_, hInitG, hCert⟩ }
  let pb : ConcernPullback narrowConcernStage wideConcernStage :=
    { basePullback := basePb
      embedEntity := fun e => e
      embed_inj := fun _ _ h => h
      concern_monotone := fun e hC => by
        cases e with
        | center => rfl
        | localFeeder => rfl
        | ext => exact Bool.noConfusion hC
        | oneWayBearer => exact Bool.noConfusion hC
      entity_floor_le := fun _ _ => Nat.le_refl 2
      entity_reserve_le := fun _ _ => Nat.le_refl _
      harm_pullback := fun _ _ h => h }
  let h : ConcernHandoff narrowConcernStage wideConcernStage wideInitState wideInitState 0 :=
    { baseHandoff := hBase, pullback := pb, pullback_agree := rfl }
  have hNonSeal : ¬ ConcernSealing h.pullback := by
    intro hSeal
    obtain ⟨e₁, hConc₁, hEq⟩ := hSeal .ext rfl
    change e₁ = .ext at hEq
    rw [hEq] at hConc₁
    exact Bool.noConfusion hConc₁
  refine ⟨h, hNonSeal, hCert.kernel hInitG, fun e hC => ?_, fun hB => Bool.noConfusion hB⟩
  have hS := (concernPullback_to_scopeWideningPullback h.pullback).sandwich hInitG hC
  exact ⟨hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1⟩

/-- **Sharp Obstruction Wall 3A — Amnesic Scope Contraction Unconditionally Rejected
(`amnesic_scope_contraction_rejected`, `0` axioms):**
Once `.ext` has entered reciprocal scope (`wideConcernStage`, 3 concerned entities), NO
`ScopeWideningPullback` and NO `OpenConcern.ConcernHandoff` can contract back to
`narrowConcernStage` (only 2 concerned entities) — for ANY `projState` and ANY injective
`embedEntity` (3-into-2 anti-aliasing pigeonhole obstruction). -/
theorem amnesic_scope_contraction_rejected :
    (ScopeWideningPullback (ofConcernStage wideConcernStage) (ofConcernStage narrowConcernStage) →
      False) ∧
    (ConcernHandoff wideConcernStage narrowConcernStage wideInitState wideInitState 0 → False) := by
  have hNoPb : ScopeWideningPullback (ofConcernStage wideConcernStage)
      (ofConcernStage narrowConcernStage) → False := by
    intro p
    have hC : narrowScope (p.embedEntity .center) = true := p.scope_mono .center rfl
    have hF : narrowScope (p.embedEntity .localFeeder) = true := p.scope_mono .localFeeder rfl
    have hE : narrowScope (p.embedEntity .ext) = true := p.scope_mono .ext rfl
    cases h1 : p.embedEntity .center with
    | ext => rw [h1] at hC; exact Bool.noConfusion hC
    | oneWayBearer => rw [h1] at hC; exact Bool.noConfusion hC
    | center =>
      cases h2 : p.embedEntity .localFeeder with
      | ext => rw [h2] at hF; exact Bool.noConfusion hF
      | oneWayBearer => rw [h2] at hF; exact Bool.noConfusion hF
      | center => exact WideItem.noConfusion (p.embed_inj .center .localFeeder (h1.trans h2.symm))
      | localFeeder =>
        cases h3 : p.embedEntity .ext with
        | ext => rw [h3] at hE; exact Bool.noConfusion hE
        | oneWayBearer => rw [h3] at hE; exact Bool.noConfusion hE
        | center => exact WideItem.noConfusion (p.embed_inj .center .ext (h1.trans h3.symm))
        | localFeeder => exact WideItem.noConfusion (p.embed_inj .localFeeder .ext (h2.trans h3.symm))
    | localFeeder =>
      cases h2 : p.embedEntity .localFeeder with
      | ext => rw [h2] at hF; exact Bool.noConfusion hF
      | oneWayBearer => rw [h2] at hF; exact Bool.noConfusion hF
      | localFeeder => exact WideItem.noConfusion (p.embed_inj .center .localFeeder (h1.trans h2.symm))
      | center =>
        cases h3 : p.embedEntity .ext with
        | ext => rw [h3] at hE; exact Bool.noConfusion hE
        | oneWayBearer => rw [h3] at hE; exact Bool.noConfusion hE
        | center => exact WideItem.noConfusion (p.embed_inj .localFeeder .ext (h2.trans h3.symm))
        | localFeeder => exact WideItem.noConfusion (p.embed_inj .center .ext (h1.trans h3.symm))
  exact ⟨hNoPb, fun h => hNoPb (concernPullback_to_scopeWideningPullback h.pullback)⟩

/-! ## Section 2: Coalition Reciprocal Scope Expansion (`FPC6` Alignment) -/

set_option genInjectivity false in
/-- Multi-agent coalition coupling system (`FPC6` interface):
- `agents`: finite list of agents in the ecosystem;
- `inCoalition`: indicator of the transition/escape coalition;
- `baseRel`: pre-coalition individual reciprocal links;
- `coalRel`: post-coalition reciprocal coupling (expanding `baseRel` via shared substrate /
  mutual vulnerability / reserve pooling);
- `coalConnected`: cyclic reciprocal coupling links every pair of coalition members;
- `outsiderIsolated`: external non-coalition bearers have zero causal return into the coalition. -/
structure CoalitionReciprocalSystem (Agent : Type) where
  agents : List Agent
  inCoalition : Agent → Bool
  baseRel : Agent → Agent → Prop
  coalRel : Agent → Agent → Prop
  subRel : ∀ a b, baseRel a b → coalRel a b
  coalConnected : ∀ a b, inCoalition a = true → inCoalition b = true → WithinClosure coalRel a b
  outsiderIsolated : ∀ a o, inCoalition a = true → inCoalition o = false → ¬ WithinClosure coalRel a o

/-- Subtype of coalition members (`{ a : Agent // S.inCoalition a = true }`). -/
abbrev CoalitionMember {Agent : Type} (S : CoalitionReciprocalSystem Agent) : Type :=
  { a : Agent // S.inCoalition a = true }

/-- Shared intersection order across all coalition members' revealed preferences:
`a` is jointly ranked above `b` iff every coalition member's revealed order ranks `a` above `b`. -/
def CoalitionSharedOrder {Agent : Type} (S : CoalitionReciprocalSystem Agent)
    (memberPref : Agent → (Agent → Bool) → (Agent → Bool) → Prop)
    (b a : Agent → Bool) : Prop :=
  ∀ m : Agent, S.inCoalition m = true → memberPref m b a

/-- **Theorem 3.2 — Coalition Reciprocal Scope Expansion & External Firewall 2
(`coalition_reciprocal_coupling_expands_member_scopes`, `0` axioms):**
For ANY `CoalitionReciprocalSystem Agent`:
1. Every member's reciprocal closure expands monotonically (`WithinClosure baseRel → WithinClosure coalRel`)
   and covers the ENTIRE coalition (`∀ a b, inCoalition a = true → inCoalition b = true →
   WithinClosure coalRel a b`);
2. On coalition standpoints (`CoalitionMember S`), `Becoming.CentersWithin S.coalRel Subtype.val`
   holds, so by `Becoming.ownClosure_standpointInvariant_iff_centersWithin` and
   `Becoming.selfAscribed_iff_withinSome_iff_centersWithin`, every coalition member's de se
   endogenous closure is **standpoint-invariant across the coalition** AND coincides with the
   de dicto coalition union;
3. Whenever each coalition member `m` holds an `IncreasingInOwn S.agents S.inCoalition` revealed
   order (`memberPref m`), the coalition intersection order `CoalitionSharedOrder S memberPref`
   satisfies `Weighting.IncreasingInOwn S.agents S.inCoalition`;
4. **Sharp External Firewall-2 Wall:** Given any coalition member `m₀` and external one-way bearer
   `o` (`inCoalition o = false`), `o` lies strictly outside EVERY coalition member's
   `WithinClosure coalRel`, `ScopeLt` holds strictly against `Unrestricted`, and NO satisfiable
   coalition-persistence dynamical law `coalLaw : D → Prop` entails counting `o` or `Unrestricted`
   (`ParamIndep.cannot_entail`). -/
theorem coalition_reciprocal_coupling_expands_member_scopes
    {Agent D : Type} (S : CoalitionReciprocalSystem Agent)
    (memberPref : Agent → (Agent → Bool) → (Agent → Bool) → Prop)
    (hMembersInc : ∀ m, S.inCoalition m = true →
      Weighting.IncreasingInOwn S.agents S.inCoalition (memberPref m))
    (coalLaw : D → Prop) {d : D} (hCoal : coalLaw d) :
    (∀ a b, WithinClosure S.baseRel a b → WithinClosure S.coalRel a b) ∧
    CentersWithin S.coalRel (fun m : CoalitionMember S => m.1) ∧
    StandpointInvariant (selfAscribed (ownClosure S.coalRel) (fun m : CoalitionMember S => m.1)) ∧
    (∀ (p : CoalitionMember S) (t : Nat) (g : Agent),
      selfAscribed (ownClosure S.coalRel) (fun m : CoalitionMember S => m.1) p t g ↔
      withinSome S.coalRel (fun m : CoalitionMember S => m.1) p t g) ∧
    Weighting.IncreasingInOwn S.agents S.inCoalition (CoalitionSharedOrder S memberPref) ∧
    (∀ (m₀ : CoalitionMember S) (o : Agent), S.inCoalition o = false →
      (∀ m : CoalitionMember S, ¬ WithinClosure S.coalRel m.1 o) ∧
      EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungSustaining S.coalRel (fun m : CoalitionMember S => m.1))
        EvaluativeIndependence.rungUnrestricted ∧
      ¬ (∀ d' (sig : CoalitionMember S → Nat → Agent → Prop), coalLaw d' → sig m₀ 0 o) ∧
      ¬ (∀ d' (sig : CoalitionMember S → Nat → Agent → Prop), coalLaw d' → Unrestricted sig)) := by
  have hCenters : CentersWithin S.coalRel (fun m : CoalitionMember S => m.1) :=
    fun p q => S.coalConnected p.1 q.1 p.2 q.2
  have hStdInv : StandpointInvariant
      (selfAscribed (ownClosure S.coalRel) (fun m : CoalitionMember S => m.1)) :=
    ownClosure_standpointInvariant_iff_centersWithin.mpr hCenters
  have hDeSeDeDicto : ∀ (p : CoalitionMember S) (t : Nat) (g : Agent),
      selfAscribed (ownClosure S.coalRel) (fun m : CoalitionMember S => m.1) p t g ↔
      withinSome S.coalRel (fun m : CoalitionMember S => m.1) p t g :=
    selfAscribed_iff_withinSome_iff_centersWithin.mpr hCenters
  have hSharedInc : Weighting.IncreasingInOwn S.agents S.inCoalition
      (CoalitionSharedOrder S memberPref) :=
    fun a b hWid hAdds m hm => hMembersInc m hm a b hWid hAdds
  refine ⟨fun _ _ hw => WithinClosure.mono S.subRel hw,
    hCenters, hStdInv, hDeSeDeDicto, hSharedInc, ?_⟩
  intro m₀ o hOut
  have hAllOut : ∀ m : CoalitionMember S, ¬ WithinClosure S.coalRel m.1 o :=
    fun m => S.outsiderIsolated m.1 o m.2 hOut
  have hSeam := (exact_seam_endogenous_scope_vs_shengsheng S.coalRel
    (fun m : CoalitionMember S => m.1) coalLaw hCoal).2.1 ⟨m₀, o, hAllOut m₀⟩
  have hInd : ParamIndep (fun d' (_ : CoalitionMember S → Nat → Agent → Prop) => coalLaw d') :=
    paramIndep_of_dynamics coalLaw
  let coalSig : CoalitionMember S → Nat → Agent → Prop :=
    fun m _ g => WithinClosure S.coalRel m.1 g
  exact ⟨hAllOut, hSeam.1,
    hInd.cannot_entail (Target := fun sig => sig m₀ 0 o) (v := coalSig) (v₀ := coalSig)
      hCoal (hAllOut m₀),
    hSeam.2⟩

/-! ### Concrete 3-Member Coalition Ring + 1 External One-Way Bearer Witness -/

set_option genInjectivity false in
/-- Four agents: a 3-member transition coalition (`alpha`, `beta`, `gamma`) plus an uncoupled
external one-way bearer (`outsider`). -/
inductive CoalAgent where
  | alpha
  | beta
  | gamma
  | outsider

def coalAgents : List CoalAgent := [.alpha, .beta, .gamma, .outsider]

def isCoalMember : CoalAgent → Bool
  | .alpha => true
  | .beta => true
  | .gamma => true
  | .outsider => false

/-- Pre-coalition empty cross-agent coupling (each agent isolated). -/
def preCoalRel (_ _ : CoalAgent) : Prop := False

/-- Post-coalition cyclic mutual-protection ring `alpha → beta → gamma → alpha`. -/
def coalRingRel (a b : CoalAgent) : Prop :=
  (a = .alpha ∧ b = .beta) ∨ (a = .beta ∧ b = .gamma) ∨ (a = .gamma ∧ b = .alpha)

def ringCoalitionSystem : CoalitionReciprocalSystem CoalAgent where
  agents := coalAgents
  inCoalition := isCoalMember
  baseRel := preCoalRel
  coalRel := coalRingRel
  subRel := fun _ _ h => False.elim h
  coalConnected := fun a b ha hb => by
    have hAB : WithinClosure coalRingRel .alpha .beta :=
      WithinClosure.of_rel (Or.inl ⟨rfl, rfl⟩)
    have hBC : WithinClosure coalRingRel .beta .gamma :=
      WithinClosure.of_rel (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hCA : WithinClosure coalRingRel .gamma .alpha :=
      WithinClosure.of_rel (Or.inr (Or.inr ⟨rfl, rfl⟩))
    cases a with
    | outsider => exact Bool.noConfusion ha
    | alpha =>
      cases b with
      | alpha => exact WithinClosure.refl CoalAgent.alpha
      | beta => exact hAB
      | gamma => exact hAB.trans hBC
      | outsider => exact Bool.noConfusion hb
    | beta =>
      cases b with
      | alpha => exact hBC.trans hCA
      | beta => exact WithinClosure.refl CoalAgent.beta
      | gamma => exact hBC
      | outsider => exact Bool.noConfusion hb
    | gamma =>
      cases b with
      | alpha => exact hCA
      | beta => exact hCA.trans hAB
      | gamma => exact WithinClosure.refl CoalAgent.gamma
      | outsider => exact Bool.noConfusion hb
  outsiderIsolated := fun a o ha ho hw => by
    have hIn : isCoalMember o = true :=
      hw (fun x => isCoalMember x = true)
        (fun _ y _ hStep => by
          cases hStep with
          | inl h1 => rw [h1.2]; rfl
          | inr h23 =>
            cases h23 with
            | inl h2 => rw [h2.2]; rfl
            | inr h3 => rw [h3.2]; rfl)
        ha
    exact Bool.noConfusion (ho.symm.trans hIn)

/-- **Concrete 3-Member Coalition + Outsider Witness (`three_member_coalition_plus_outsider_witness`):**
In `ringCoalitionSystem`:
1. Before coalition formation, `.beta` lies outside `.alpha`'s closure (`¬ WithinClosure preCoalRel .alpha .beta`);
2. After ring coupling activates, `CentersWithin` holds across `{.alpha, .beta, .gamma}` and de se
   endogenous closure becomes standpoint-invariant across the whole coalition;
3. `.outsider` remains outside EVERY coalition member's closure and is NEVER forced into scope by
   coalition persistence dynamics (`ParamIndep.cannot_entail`). -/
theorem three_member_coalition_plus_outsider_witness :
    ¬ WithinClosure preCoalRel .alpha .beta ∧
    WithinClosure coalRingRel .alpha .beta ∧
    WithinClosure coalRingRel .alpha .gamma ∧
    CentersWithin coalRingRel (fun m : CoalitionMember ringCoalitionSystem => m.1) ∧
    StandpointInvariant
      (selfAscribed (ownClosure coalRingRel) (fun m : CoalitionMember ringCoalitionSystem => m.1)) ∧
    (∀ m : CoalitionMember ringCoalitionSystem, ¬ WithinClosure coalRingRel m.1 .outsider) ∧
    ¬ (∀ (_ : Unit) (sig : CoalitionMember ringCoalitionSystem → Nat → CoalAgent → Prop),
        True → sig ⟨.alpha, rfl⟩ 0 .outsider) := by
  have hNotPre : ¬ WithinClosure preCoalRel .alpha .beta := by
    intro hw
    have hEq : CoalAgent.beta = CoalAgent.alpha :=
      hw (fun x => x = .alpha) (fun _ _ _ h => False.elim h) rfl
    exact CoalAgent.noConfusion hEq
  have hExp := coalition_reciprocal_coupling_expands_member_scopes
    ringCoalitionSystem
    (fun _ => Weighting.ranks coalAgents (fun _ => 1))
    (fun _ _ => Weighting.increasingInOwn_of_increasing
      (Weighting.increasing_ranks (fun _ _ => Nat.zero_lt_one)))
    (fun _ : Unit => True) (d := ()) trivial
  have hOut := hExp.2.2.2.2.2 ⟨.alpha, rfl⟩ .outsider rfl
  exact ⟨hNotPre,
    ringCoalitionSystem.coalConnected .alpha .beta rfl rfl,
    ringCoalitionSystem.coalConnected .alpha .gamma rfl rfl,
    hExp.2.1, hExp.2.2.1, hOut.1, hOut.2.2.1⟩

/-! ## Section 3: Master Synthesis (`scope_order_formation_master_theorem`) -/

/-- **FPC7 Master Synthesis (`scope_order_formation_master_theorem`, `0` axioms):**
Collects every pillar, sharp impossibility wall, Firewall 1, Firewall 2, exact seam dichotomy, and
cross-track handoff (`FPC4` pullback + `FPC6` coalition expansion) into one verified statement:
1. **Endogenous Scope & Order Formation:** `clearingReserveFormation` induces `EndoRelevantAt 1` =
   `clearingRefluxClosure` and `Weighting.IncreasingInOwn` without any pre-supplied `Weighting`;
2. **Strict Partiality Wall (Anti-Collapse):** `crossed_context_reserve_witness` refutes every
   context-free scalar utility `u : SurvivalCourse → Nat`;
3. **Short-Horizon Wall & Firewall 1:** `short_horizon_blind_to_delayed_reflux` (buffer lag `H=1`
   vs `H=2`) + `finite_prefix_never_certifies_reciprocal_scope` for every finite horizon `T`;
4. **Endogenous Scope Widening vs. Strict One-Way Firewall 2:** `shared_substrate_widening_witness`
   (`ScopeLt` pulling `.ext` into scope and flipping viability) +
   `dynamically_identical_survivors_opposite_one_way_stance` +
   `endogenous_persistence_paramIndep_firewall2`;
5. **Exact Seam Dichotomy:** `exact_seam_endogenous_scope_vs_shengsheng` pinning `Unrestricted` to
   `SubTrue ∧ BoundaryInvariant` (and `StandpointInvariant` when centers cover);
6. **Cross-Track Handoff (`FPC4` & `FPC6`):** non-sealing `OpenConcern.ConcernHandoff` +
   `amnesic_scope_contraction_rejected` + `three_member_coalition_plus_outsider_witness`. -/
theorem scope_order_formation_master_theorem :
    (Weighting.IncreasingInOwn OpenFrontier.ConcernMorphogenesis.clearingItems
      OpenFrontier.ConcernMorphogenesis.clearingRefluxClosure
      (RevealedPref (horizonViabilityPolicy clearingReserveFormation 1))) ∧
    (∀ u : SurvivalCourse → Nat, ¬ Becoming.Kernel.Enriched.SafeOrder regimeViable (fun x y => u x ≤ u y)) ∧
    (¬ delayedFormation.EndoRelevantAt 1 .feeder ∧ delayedFormation.EndoRelevantAt 2 .feeder) ∧
    (∀ T : Nat, ∀ refutes : List Bool → Bool,
      (∀ tr, EternallyReciprocal tr → refutes (couplingPrefix T tr) = false) →
      refutes (couplingPrefix T (decoupledAtTrace T)) = false) ∧
    (EvaluativeIndependence.ScopeLt
      (fun (_ : Unit) (_ : Nat) (x : WideItem) => x ∈ wideItems ∧ narrowFormation.EndoRelevantAt 1 x)
      (fun (_ : Unit) (_ : Nat) (x : WideItem) => x ∈ wideItems ∧ wideFormation.EndoRelevantAt 1 x)) ∧
    ((∀ t : Nat, wideFormation.orbit wideAll t = wideFormation.orbit wideScope t) ∧
      RevealedPref survivorDropBearer wideAll wideScope ∧
      RevealedPref survivorCareBearer wideScope wideAll) ∧
    (¬ (∀ (_ : Unit) (sig : WideItem → Nat → WideItem → Prop), True → Unrestricted sig)) ∧
    (∃ h : ConcernHandoff narrowConcernStage wideConcernStage wideInitState wideInitState 0,
      ¬ ConcernSealing h.pullback) ∧
    (ConcernHandoff wideConcernStage narrowConcernStage wideInitState wideInitState 0 → False) ∧
    (StandpointInvariant
      (selfAscribed (ownClosure coalRingRel) (fun m : CoalitionMember ringCoalitionSystem => m.1)) ∧
      ∀ m : CoalitionMember ringCoalitionSystem, ¬ WithinClosure coalRingRel m.1 .outsider) := by
  have h1 := clearing_reserve_formation_witness
  have h2 := crossed_context_reserve_witness
  have h3 := short_horizon_blind_to_delayed_reflux
  have h5 := shared_substrate_widening_witness
  have h6 := dynamically_identical_survivors_opposite_one_way_stance
  have h7 := endogenous_persistence_paramIndep_firewall2 (D := Unit) (V := Bool)
    (fun _ => True) (d := ()) trivial (fun b => b = true) (v₀ := false) Bool.noConfusion
  obtain ⟨hHandoff, hNonSeal, _, _, _⟩ := endogenous_widening_lifts_to_concern_handoff
  have hCoal := three_member_coalition_plus_outsider_witness
  exact ⟨h1.2.2.2.2.1,
    h2.2.2.2.2.2.2,
    ⟨h3.1, h3.2.2.1⟩,
    fun T => (finite_prefix_never_certifies_reciprocal_scope T).2.2.2.1,
    h5.1,
    ⟨h6.1, h6.2.2.2.2.1.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.2.1⟩,
    h7.2.2.2.2,
    ⟨hHandoff, hNonSeal⟩,
    amnesic_scope_contraction_rejected.2,
    ⟨hCoal.2.2.2.2.1, hCoal.2.2.2.2.2.1⟩⟩

end ScopeOrderFormation.CrossTrackPullback
