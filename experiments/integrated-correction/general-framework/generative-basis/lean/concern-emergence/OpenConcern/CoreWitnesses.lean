import OpenConcern.CoreTheory

/-!
# Open Concern Non-Sealing, ScopeLadder & Tower Witnesses (`OpenConcern.CoreWitnesses`)

Split leaf for `OpenConcern.Core`.
-/

namespace OpenConcern

open Becoming Generative OpenOntology

universe u v w

/-! ## Part 3: Open-Chain Non-Sealing Moral Circle & Infinite Diagonal Escape -/

/-- Universal non-sealing concern extension of ANY concern stage `(C, s₀)`: adjoins BOTH a new
dynamically reachable encounter state `.inr PUnit.unit` (via `nonSealingExtensionStage C.base s₀`)
AND a genuinely new concerned entity `.inr PUnit.unit` outside `C.Entity`. -/
def adjoinConcernStage (C : ConcernStage.{u}) (s₀ : C.base.State) : ConcernStage.{u} where
  base := OpenOntology.nonSealingExtensionStage C.base s₀
  Entity := Sum C.Entity PUnit.{u + 1}
  concerned e := Sum.casesOn e C.concerned (fun _ => True)
  entityFloor s e :=
    Sum.casesOn e
      (fun e₀ => Sum.casesOn s (fun x => C.entityFloor x e₀) (fun _ => C.entityFloor s₀ e₀))
      (fun _ => Sum.casesOn s C.base.floor (fun _ => C.base.floor s₀))
  entityReserve s e :=
    Sum.casesOn e
      (fun e₀ => Sum.casesOn s (fun x => C.entityReserve x e₀) (fun _ => C.entityReserve s₀ e₀))
      (fun _ => Sum.casesOn s C.base.reserve (fun _ => C.base.reserve s₀))
  harm s a e :=
    Sum.casesOn e
      (fun e₀ => Option.casesOn a False
        (fun a₁ => Sum.casesOn s (fun x => C.harm x a₁ e₀) (fun _ => C.harm s₀ a₁ e₀)))
      (fun _ =>
        Option.casesOn a
          (Sum.casesOn s (fun _ => False) (fun _ => True))
          (fun _ => False))
  concern_guard_floor s e hGuard hConc := by
    cases e with
    | inl e₀ =>
      cases s with
      | inl x => exact C.concern_guard_floor x e₀ hGuard hConc
      | inr _ => exact C.concern_guard_floor s₀ e₀ hGuard hConc
    | inr _ =>
      cases s with
      | inl x => exact C.base.anchor_implies_floor x hGuard
      | inr _ => exact C.base.anchor_implies_floor s₀ hGuard

/-- Contravariant concern pullback witnessing `adjoinConcernStage C s₀` embeds `C.Entity`
injectively via `Sum.inl` while preserving every legacy obligation and harm risk. -/
def adjoinConcernPullback (C : ConcernStage.{u}) (s₀ : C.base.State) :
    ConcernPullback C (adjoinConcernStage C s₀) where
  basePullback := (OpenOntology.nonSealingExtensionRefining C.base s₀).pullback
  embedEntity := Sum.inl
  embed_inj _ _ h := Sum.inl.inj h
  concern_monotone _ h := h
  entity_floor_le s₂ _ := by
    cases s₂ with
    | inl _ => exact Nat.le_refl _
    | inr _ => exact Nat.le_refl _
  entity_reserve_le s₂ _ := by
    cases s₂ with
    | inl _ => exact Nat.le_refl _
    | inr _ => exact Nat.le_refl _
  harm_pullback s₂ e hRisk := by
    obtain ⟨a₁, hH⟩ := hRisk
    cases s₂ with
    | inl _ => exact ⟨some a₁, hH⟩
    | inr _ => exact ⟨some a₁, hH⟩

/-- **Universal Open-Concern Non-Sealing Theorem (`open_concern_universal_non_sealing`):**
Directly joins `OpenOntology.open_ontology_universal_non_sealing`: for ANY certified concern stage
`(C, s₀)` with live headroom cone, constructs an enlarged concern stage `adjoinConcernStage C s₀`
and an anchored `ConcernHandoff` that simultaneously refutes BOTH `SealingConstraint` AND
`ConcernSealing`, proves predicate-level non-constancy `NonConstantHarmPredicate` for the adjoined
entity (note: on an arbitrary abstract `C`, this universal extension certifies predicate
non-constancy rather than a specific plant's open-loop reserve drop — concrete plants `w1TripleStage`,
`w3NextScaleStage`, and `careFieldCoalitionStage` prove dynamical `OpenLoopHarmableEntity`), proves
dynamic reachability `Reach _ (.inl s₀) (.inr PUnit.unit)`, and preserves eternal `Viability.Kernel`
and every legacy concern obligation. -/
theorem open_concern_universal_non_sealing (C : ConcernStage.{u}) (s₀ : C.base.State)
    (hKern : Viability.Kernel C.base.proc C.base.fullGuard s₀)
    (hHeadroom : ∃ a : C.base.Act,
      C.base.floor s₀ + C.base.stepDraw s₀ a + C.base.ifaceDraw s₀ ≤ C.base.reserve s₀) :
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
      C.base.anchorGuard (h.pullback.basePullback.projState (.inr PUnit.unit)) := by
  let C' := adjoinConcernStage C s₀
  let ext := OpenOntology.nonSealingExtensionRefining C.base s₀
  obtain ⟨hBase, hPbEq, hNotSealObs, hReachNew, hKernInl, hKernInr, hAnchInl, hAnchInr⟩ :=
    OpenOntology.open_ontology_universal_non_sealing C.base s₀ hKern hHeadroom
  let h : ConcernHandoff C C' s₀ (.inl s₀) 0 :=
    { baseHandoff := hBase
      pullback := adjoinConcernPullback C s₀
      pullback_agree := hPbEq.symm }
  have hNotSealConc : ¬ ConcernSealing h.pullback := fun hSeal =>
    match hSeal (.inr PUnit.unit) trivial with
    | ⟨_, _, hEq⟩ => nomatch hEq
  have hNonConst : NonConstantHarmPredicate C' (.inr PUnit.unit) :=
    ⟨⟨.inr PUnit.unit, none, trivial⟩, ⟨.inl s₀, none, fun hF => hF⟩⟩
  have hAnchInl' : C.base.anchorGuard (h.pullback.basePullback.projState (.inl s₀)) := by
    change C.base.anchorGuard ((OpenOntology.nonSealingExtensionRefining C.base s₀).pullback.projState (.inl s₀))
    rw [← hPbEq]
    exact hAnchInl
  have hAnchInr' : C.base.anchorGuard (h.pullback.basePullback.projState (.inr PUnit.unit)) := by
    change C.base.anchorGuard ((OpenOntology.nonSealingExtensionRefining C.base s₀).pullback.projState (.inr PUnit.unit))
    rw [← hPbEq]
    exact hAnchInr
  exact ⟨h, rfl, hNotSealObs, hNotSealConc, hNonConst, hReachNew, hKernInl, hKernInr, hAnchInl', hAnchInr'⟩

/-- Parametric reserve-coupled circle expansion stage adding `extraCareDraw` to `ifaceDraw` for
monitoring and sustaining the newly adjoined entity `.inr PUnit.unit` (with non-admissible
`stepDraw` on the dummy `none` action so `headroom_cone` strictly tests real legacy actions). -/
def adjoinCareConcernStage (C : ConcernStage.{u}) (s₀ : C.base.State) (extraCareDraw : Nat) :
    ConcernStage.{u} where
  base :=
    { State := Sum C.base.State PUnit.{u + 1}
      Act := Option C.base.Act
      Obs := Sum C.base.Obs PUnit.{u + 1}
      Ctx := Option C.base.Ctx
      proc := (OpenOntology.nonSealingExtensionStage C.base s₀).proc
      obs := (OpenOntology.nonSealingExtensionStage C.base s₀).obs
      anchorGuard := (OpenOntology.nonSealingExtensionStage C.base s₀).anchorGuard
      localGuard := (OpenOntology.nonSealingExtensionStage C.base s₀).localGuard
      reserve := (OpenOntology.nonSealingExtensionStage C.base s₀).reserve
      floor := (OpenOntology.nonSealingExtensionStage C.base s₀).floor
      ifaceDraw := fun s =>
        Sum.casesOn s
          (fun x => C.base.ifaceDraw x + extraCareDraw)
          (fun _ => C.base.ifaceDraw s₀ + extraCareDraw)
      stepDraw := fun s a =>
        Option.casesOn a (C.base.reserve s₀ + 1)
          (fun a₀ => Sum.casesOn s (fun x => C.base.stepDraw x a₀) (fun _ => C.base.stepDraw s₀ a₀))
      live := (OpenOntology.nonSealingExtensionStage C.base s₀).live
      anchor_implies_floor := (OpenOntology.nonSealingExtensionStage C.base s₀).anchor_implies_floor }
  Entity := Sum C.Entity PUnit.{u + 1}
  concerned e := Sum.casesOn e C.concerned (fun _ => True)
  entityFloor s e :=
    Sum.casesOn e
      (fun e₀ => Sum.casesOn s (fun x => C.entityFloor x e₀) (fun _ => C.entityFloor s₀ e₀))
      (fun _ => Sum.casesOn s C.base.floor (fun _ => C.base.floor s₀))
  entityReserve s e :=
    Sum.casesOn e
      (fun e₀ => Sum.casesOn s (fun x => C.entityReserve x e₀) (fun _ => C.entityReserve s₀ e₀))
      (fun _ => Sum.casesOn s C.base.reserve (fun _ => C.base.reserve s₀))
  harm s a e :=
    Sum.casesOn e
      (fun e₀ => Option.casesOn a False
        (fun a₁ => Sum.casesOn s (fun x => C.harm x a₁ e₀) (fun _ => C.harm s₀ a₁ e₀)))
      (fun _ =>
        Option.casesOn a
          (Sum.casesOn s (fun _ => False) (fun _ => True))
          (fun _ => False))
  concern_guard_floor s e hGuard hConc := by
    cases e with
    | inl e₀ =>
      cases s with
      | inl x => exact C.concern_guard_floor x e₀ hGuard hConc
      | inr _ => exact C.concern_guard_floor s₀ e₀ hGuard hConc
    | inr _ =>
      cases s with
      | inl x => exact C.base.anchor_implies_floor x hGuard
      | inr _ => exact C.base.anchor_implies_floor s₀ hGuard

/-- Contravariant concern pullback for `adjoinCareConcernStage C s₀ extraCareDraw`. -/
def adjoinCareConcernPullback (C : ConcernStage.{u}) (s₀ : C.base.State) (extraCareDraw : Nat) :
    ConcernPullback C (adjoinCareConcernStage C s₀ extraCareDraw) where
  basePullback :=
    { projState := fun s => Sum.casesOn s (fun x => x) (fun _ => s₀)
      anchor_guard := fun s => Sum.casesOn s (fun _ h => h) (fun _ h => h)
      anchor_floor := fun s => Sum.casesOn s (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) }
  embedEntity := Sum.inl
  embed_inj _ _ h := Sum.inl.inj h
  concern_monotone _ h := h
  entity_floor_le s₂ _ := by
    cases s₂ with
    | inl _ => exact Nat.le_refl _
    | inr _ => exact Nat.le_refl _
  entity_reserve_le s₂ _ := by
    cases s₂ with
    | inl _ => exact Nat.le_refl _
    | inr _ => exact Nat.le_refl _
  harm_pullback s₂ e hRisk := by
    obtain ⟨a₁, hH⟩ := hRisk
    cases s₂ with
    | inl _ => exact ⟨some a₁, hH⟩
    | inr _ => exact ⟨some a₁, hH⟩

/-- **Parametric Reserve-Coupled Circle Expansion Handoff (`reserve_coupled_circle_expansion_handoff`):**
Sharp two-sided headroom phase boundary for expanding ANY certified concern stage `(C, s₀)` by a
newly adjoined entity requiring `extraCareDraw : Nat`:
1. Whenever `extraCareDraw` fits inside headroom (`∃ a, floor + stepDraw + (ifaceDraw + extraCareDraw) ≤ reserve`),
   there exists a non-sealing `ConcernHandoff` with predicate non-constancy `NonConstantHarmPredicate`
   (abstract universal extension — see `w1_independent_reserve_entity_expansion`,
   `w3_micro_to_nextScale_concern_chain`, and `careField_concern_handoff_admits_vulnerable_and_rejects_predator`
   for concrete plant `OpenLoopHarmableEntity` witnesses), eternal `Viability.Kernel`, and dynamic
   reachability `Reach _ (.inl s₀) (.inr PUnit.unit)`;
2. Whenever `extraCareDraw` exceeds headroom across all actions (`∀ a, reserve < floor + stepDraw + (ifaceDraw + extraCareDraw)`),
   NO `ConcernHandoff` exists for ANY `switchDraw : Nat`. -/
theorem reserve_coupled_circle_expansion_handoff (C : ConcernStage.{u}) (s₀ : C.base.State)
    (extraCareDraw : Nat)
    (hKern : Viability.Kernel C.base.proc C.base.fullGuard s₀) :
    let C' := adjoinCareConcernStage C s₀ extraCareDraw
    ((∃ a : C.base.Act,
        C.base.floor s₀ + C.base.stepDraw s₀ a + (C.base.ifaceDraw s₀ + extraCareDraw) ≤
          C.base.reserve s₀) →
      ∃ h : ConcernHandoff C C' s₀ (.inl s₀) 0,
        ¬ ConcernSealing h.pullback ∧
        NonConstantHarmPredicate C' (.inr PUnit.unit) ∧
        Reach C'.base.proc (.inl s₀) (.inr PUnit.unit) ∧
        Viability.Kernel C'.base.proc C'.base.fullGuard (.inl s₀) ∧
        Viability.Kernel C'.base.proc C'.base.fullGuard (.inr PUnit.unit)) ∧
    ((∀ a : C.base.Act,
        C.base.reserve s₀ <
          C.base.floor s₀ + C.base.stepDraw s₀ a + (C.base.ifaceDraw s₀ + extraCareDraw)) →
      ∀ switchDraw : Nat, ConcernHandoff C C' s₀ (.inl s₀) switchDraw → False) := by
  let C' := adjoinCareConcernStage C s₀ extraCareDraw
  refine ⟨fun ⟨a₀, hFit⟩ => ?_, fun hOver switchDraw h => ?_⟩
  · have hBaseFit : C.base.floor s₀ + C.base.stepDraw s₀ a₀ + C.base.ifaceDraw s₀ ≤ C.base.reserve s₀ :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ extraCareDraw) _) hFit
    obtain ⟨hBase0, _, _, hReachNew, hKernInl, hKernInr, _, _⟩ :=
      OpenOntology.open_ontology_universal_non_sealing C.base s₀ hKern ⟨a₀, hBaseFit⟩
    let pb := adjoinCareConcernPullback C s₀ extraCareDraw
    let hBase' : AdmissibleHandoff C.base C'.base s₀ (.inl s₀) 0 :=
      { pullback := pb.basePullback
        proj_source := rfl
        afford_switch := hBase0.afford_switch
        reserve_after_switch := hBase0.reserve_after_switch
        headroom_cone := ⟨some a₀, hFit⟩
        target_cert := Viability.kernel_iff_certificate.mp hKernInl }
    let h : ConcernHandoff C C' s₀ (.inl s₀) 0 :=
      { baseHandoff := hBase'
        pullback := pb
        pullback_agree := rfl }
    have hNotSeal : ¬ ConcernSealing h.pullback := by
      intro hSeal
      obtain ⟨e₁, _, hEq⟩ := hSeal (Sum.inr PUnit.unit) trivial
      exact nomatch (hEq : Sum.inl e₁ = Sum.inr PUnit.unit)
    have hNonConst : NonConstantHarmPredicate C' (.inr PUnit.unit) :=
      ⟨⟨.inr PUnit.unit, none, trivial⟩, ⟨.inl s₀, none, fun hF => hF⟩⟩
    exact ⟨h, hNotSeal, hNonConst, hReachNew, hKernInl, hKernInr⟩
  · obtain ⟨a₂, hCone⟩ := h.baseHandoff.headroom_cone
    cases a₂ with
    | none =>
      have hStepLe : C.base.reserve s₀ + 1 ≤ C.base.reserve s₀ :=
        Nat.le_trans (Nat.le_add_left (C.base.reserve s₀ + 1) (C.base.floor s₀))
          (Nat.le_trans (Nat.le_add_right _ (C.base.ifaceDraw s₀ + extraCareDraw)) hCone)
      exact Nat.not_succ_le_self (C.base.reserve s₀) hStepLe
    | some a₀ =>
      exact Nat.not_le_of_lt (hOver a₀) hCone

/-- Level-`k` reserve-coupled growing-circle concern stage built over `OpenOntology.towerStage k`
with strictly `k + 1` concerned entities (`TowerState k`). Mismatched action (`towerEq st.1 a = false`)
drains the shared reserve `3 → 0 < 1`, harming every concerned entity. -/
def concernTowerStage (k : Nat) : ConcernStage.{0} where
  base := OpenOntology.towerStage k
  Entity := OpenOntology.TowerState k
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st _ := st.2
  harm st a _ := OpenOntology.towerEq st.1 a = false
  concern_guard_floor _ _ h _ := h

/-- Contravariant concern pullback from level `k + 1` back to level `k` of the growing-circle tower. -/
def concernTowerStepPullback (k : Nat) :
    ConcernPullback (concernTowerStage k) (concernTowerStage (k + 1)) where
  basePullback := (OpenOntology.towerStepRefining k).pullback
  embedEntity := Sum.inl
  embed_inj _ _ h := Sum.inl.inj h
  concern_monotone _ _ := trivial
  entity_floor_le _ _ := Nat.le_refl 1
  entity_reserve_le _ _ := Nat.le_refl _
  harm_pullback s₂ _ hRisk := by
    obtain ⟨a₁, hFalse⟩ := hRisk
    rcases s₂ with ⟨s2x, s2r⟩
    refine ⟨Sum.inl a₁, ?_⟩
    cases s2x with
    | inl x =>
      exact hFalse
    | inr u =>
      cases u
      exact ListTests.false_of_not_true fun hT =>
        have hEq : (Sum.inr () : Sum (OpenOntology.TowerState k) Unit) = Sum.inl a₁ :=
          OpenOntology.towerEq_true_iff.mp hT
        nomatch hEq

/-- Anchored concern handoff from level `k` to level `k + 1` of the growing-circle tower. -/
def concernTowerStepHandoff (k : Nat) :
    ConcernHandoff (concernTowerStage k) (concernTowerStage (k + 1))
      (OpenOntology.topLiveState k) (OpenOntology.topLiveState (k + 1)) 0 where
  baseHandoff := OpenOntology.towerStepHandoff k
  pullback := concernTowerStepPullback k
  pullback_agree := rfl

/-- Inductive `k`-handoff open concern chain expanding from `1` entity at level `0` to `k + 1`
concerned entities at level `k`. -/
def concernTowerChain : (k : Nat) →
    OpenConcernChain (concernTowerStage 0) (OpenOntology.topLiveState 0)
      (concernTowerStage k) (OpenOntology.topLiveState k)
  | 0 => OpenConcernChain.nil (OpenOntology.towerStage_kernel 0 ())
  | k + 1 => OpenConcernChain.handoff (concernTowerChain k) (concernTowerStepHandoff k)

/-- **Finite-Circle Escape Theorem (`concern_tower_exceeds_every_fixed_circle`):**
Directly joins `OpenOntology.open_ontology_tower_exceeds_every_fixed_carrier`: for EVERY finite
capacity bound `B : Nat`, the `B`-handoff `concernTowerChain B` preserves eternal viability,
origin anchor, and `B + 1` distinct concerned entities (`¬ ConcernSealing`), while EVERY
`≤ B`-code fixed circle fails `ExactSummary` and EVERY `< B`-valued encoder collides on a pair
defeating every `q`-respecting policy and breaking `anchorGuard` under `towerStep B`. -/
theorem concern_tower_exceeds_every_fixed_circle (B : Nat) :
    (Viability.Kernel (concernTowerStage B).base.proc (concernTowerStage B).base.fullGuard
        (OpenOntology.topLiveState B) ∧
     (concernTowerStage 0).base.anchorGuard
        ((concernTowerChain B).pullback.basePullback.projState (OpenOntology.topLiveState B)) ∧
     ExactSummary (concernTowerStage B).base.live (concernTowerStage B).base.obs ∧
     (OpenOntology.towerStates B).length = B + 1 ∧
     Distinct (OpenOntology.towerStates B) ∧
     (∀ e : (concernTowerStage B).Entity, (concernTowerStage B).concerned e) ∧
     ¬ ConcernSealing (concernTowerStepPullback B)) ∧
    (∀ (Q : Type) (q : (concernTowerStage B).base.State → Q) (codes : List Q),
      codes.length ≤ B →
      (∀ st, st ∈ OpenOntology.towerLiveStates B → q st ∈ codes) →
      ¬ ExactSummary (concernTowerStage B).base.live q) ∧
    (∀ (q : OpenOntology.TowerState B → Nat),
      (∀ s, q s < B) →
      ∃ s₁ s₂ : OpenOntology.TowerState B,
        q s₁ = q s₂ ∧ s₁ ≠ s₂ ∧
        ∀ (pol : OpenOntology.TowerState B → OpenOntology.TowerState B),
          PolicyRespects (fun x y => q x = q y) pol →
          ¬ (OpenOntology.TowerSafe B s₁ (pol s₁) ∧ OpenOntology.TowerSafe B s₂ (pol s₂)) ∧
          (¬ (concernTowerStage B).base.anchorGuard (OpenOntology.towerStep B (s₁, 3) (pol s₁)) ∨
           ¬ (concernTowerStage B).base.anchorGuard (OpenOntology.towerStep B (s₂, 3) (pol s₂)))) := by
  have hTow := OpenOntology.open_ontology_tower_exceeds_every_fixed_carrier B
  have hPres := openConcernChain_preserves_concern_and_kernel (concernTowerChain B)
  have hAt := hPres.2 (OpenOntology.topLiveState B) (Reach.refl _ _)
  have hNotSeal : ¬ ConcernSealing (concernTowerStepPullback B) := fun hSeal =>
    match hSeal (.inr ()) trivial with
    | ⟨_, _, hEq⟩ => nomatch hEq
  exact ⟨⟨hTow.1.1, hAt.2.1, hTow.1.2.2.1, OpenOntology.towerStates_length B,
    OpenOntology.towerStates_distinct B, fun _ => trivial, hNotSeal⟩,
    hTow.2.1, hTow.2.2⟩

/-- Diagonal base `live`-context extension of ANY concern stage `C` (finite or infinite carrier):
adjoins the antidiagonal base `live` context `fun s => ¬ ctxVocab s s` while keeping `Entity`,
`concerned`, `entityFloor`, `entityReserve`, and legacy `harm` pulled back unchanged. -/
def diagHarmExtendStage (C : ConcernStage.{u}) (ctxVocab : C.base.State → C.base.State → Prop) :
    ConcernStage.{u} where
  base := OpenOntology.diagExtendStage C.base ctxVocab
  Entity := C.Entity
  concerned := C.concerned
  entityFloor := C.entityFloor
  entityReserve := C.entityReserve
  harm := C.harm
  concern_guard_floor := C.concern_guard_floor

/-- Contravariant concern pullback witnessing `diagHarmExtendStage C ctxVocab`. -/
def diagHarmExtendPullback (C : ConcernStage.{u}) (ctxVocab : C.base.State → C.base.State → Prop) :
    ConcernPullback C (diagHarmExtendStage C ctxVocab) where
  basePullback := (OpenOntology.diagExtendRefining C.base ctxVocab).pullback
  embedEntity e := e
  embed_inj _ _ h := h
  concern_monotone _ h := h
  entity_floor_le _ _ := Nat.le_refl _
  entity_reserve_le _ _ := Nat.le_refl _
  harm_pullback _ _ h := h

/-- **Infinite-Carrier Fixed `live`-Context Diagonal Escape (`concern_diagonal_escapes_fixed_live_context`):**
Directly joins `OpenOntology.diagonal_context_extension_escapes_any_fixed_vocabulary`: for ANY
concern stage `C` (including infinite carriers) and ANY state-indexed context family `ctxVocab`,
`diagHarmExtendStage C ctxVocab` extends `C` cleanly via `ConcernPullback` and `RefiningExtension`
by adjoining a new base `live` context `none` outside `ctxVocab` while pulling legacy `harm` back
unchanged. -/
theorem concern_diagonal_escapes_fixed_live_context
    (C : ConcernStage.{u}) (ctxVocab : C.base.State → C.base.State → Prop) :
    Nonempty (ConcernPullback C (diagHarmExtendStage C ctxVocab)) ∧
    Nonempty (RefiningExtension C.base (diagHarmExtendStage C ctxVocab).base) ∧
    ¬ Diagonal.Says Iff ctxVocab (fun s => (diagHarmExtendStage C ctxVocab).base.live none s) ∧
    ¬ ∃ u : C.base.State, ∀ s : C.base.State,
      ctxVocab u s ↔ (diagHarmExtendStage C ctxVocab).base.live none s :=
  let hDiag := OpenOntology.diagonal_context_extension_escapes_any_fixed_vocabulary C.base ctxVocab
  ⟨⟨diagHarmExtendPullback C ctxVocab⟩, hDiag.1, hDiag.2.1, hDiag.2.2⟩

/-! ## Part 4: `ScopeLadder` Rung Escalation (`1 → 2 → 4 → 5` across the `1 → 2 → 3 / 4 → 5` Lattice) -/

/-- Five rungs along `EvaluativeIndependence.ScopeLadder` (`0` empty, `1` self, `2` sustaining,
`4` affected, `5` unrestricted; note `rung3 = rungHorizon` is incomparable with `rung4` on
`LadderFormation`, so the monotone `OpenConcernChain` escalates `1 → 2 → 4 → 5`). -/
inductive LadderRung : Type where
  | r0
  | r1
  | r2
  | r4
  | r5

/-- Exact `ScopeLadder` concerned-entity predicate on `EvaluativeIndependence.LadderFormation`
at standpoint `()` and tick `t = 2` for each rung `0 / 1 / 2 / 4 / 5`. -/
def ladderRungConcerned : LadderRung → EvaluativeIndependence.LadderFormation → Prop
  | .r0, f => EvaluativeIndependence.rungEmpty (Pos := Unit) () 2 f
  | .r1, f => EvaluativeIndependence.rungSelf EvaluativeIndependence.ladderCenter () 2 f
  | .r2, f => EvaluativeIndependence.rungSustaining
      EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter () 2 f
  | .r4, f => EvaluativeIndependence.rungAffected
      EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
      EvaluativeIndependence.ladderAffected () 2 f
  | .r5, f => EvaluativeIndependence.rungUnrestricted (Pos := Unit) () 2 f

/-- Reserve-coupled transition on `(rA, rS, rD)`:
- `true` sustains all three formations `(rA, rS, rD) ↦ (rA, rS, rD)`,
- `false` sustains actor and sustainer while draining downstream `(rD + 0) - 3` (`3 ↦ 0 < 1`). -/
def ladderStep (st : Nat × Nat × Nat) (a : Bool) : Nat × Nat × Nat :=
  match a with
  | true => ((st.1 + 1) - 1, (st.2.1 + 1) - 1, (st.2.2 + 1) - 1)
  | false => ((st.1 + 1) - 1, (st.2.1 + 1) - 1, st.2.2 - 3)

/-- Open-loop transition process on `(rA, rS, rD)` enabling BOTH action `true` (safe continuation)
and action `false` (downstream drain `(3, 3, 3) ↦ (3, 3, 0)`). -/
def ladderOpenProc : Process (Nat × Nat × Nat) Bool :=
  Assurance.ofMap ladderStep

/-- Reserve-coupled concern stage at `ScopeLadder` rung `rung` over
`EvaluativeIndependence.LadderFormation` with state `(rA, rS, rD)`. -/
def ladderConcernStage (rung : LadderRung) : ConcernStage.{0} where
  base :=
    { State := Nat × Nat × Nat
      Act := Bool
      Obs := Nat × Nat × Nat
      Ctx := EvaluativeIndependence.LadderFormation
      proc := ⟨fun st a st' => a = true ∧ st' = ladderStep st a⟩
      obs st := st
      anchorGuard st :=
        match rung with
        | .r0 => True
        | .r1 => 1 ≤ st.1
        | .r2 => 1 ≤ st.1 ∧ 1 ≤ st.2.1
        | .r4 => 1 ≤ st.1 ∧ 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
        | .r5 => 1 ≤ st.1 ∧ 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      localGuard st :=
        match rung with
        | .r0 => True
        | .r1 => 1 ≤ st.1
        | .r2 => 1 ≤ st.1 ∧ 1 ≤ st.2.1
        | .r4 => 1 ≤ st.1 ∧ 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
        | .r5 => 1 ≤ st.1 ∧ 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      reserve st :=
        match rung with
        | .r0 => st.1
        | .r1 => st.1
        | .r2 => natMin st.1 st.2.1
        | .r4 => natMin st.1 (natMin st.2.1 st.2.2)
        | .r5 => natMin st.1 (natMin st.2.1 st.2.2)
      floor _ :=
        match rung with
        | .r0 => 0
        | .r1 => 1
        | .r2 => 1
        | .r4 => 1
        | .r5 => 1
      ifaceDraw _ := 0
      stepDraw _ a := if a then 0 else 3
      live f st :=
        match f with
        | .actor => 1 ≤ st.1
        | .sustainer => 1 ≤ st.2.1
        | .downstream => 1 ≤ st.2.2
        | .bystander => 1 ≤ natMin st.1 (natMin st.2.1 st.2.2)
      anchor_implies_floor st h := by
        cases rung with
        | r0 => exact Nat.zero_le _
        | r1 => exact h
        | r2 => exact le_natMin h.1 h.2
        | r4 => exact le_natMin h.1 (le_natMin h.2.1 h.2.2)
        | r5 => exact le_natMin h.1 (le_natMin h.2.1 h.2.2) }
  Entity := EvaluativeIndependence.LadderFormation
  concerned := ladderRungConcerned rung
  entityFloor _ _ := 1
  entityReserve st f :=
    match f with
    | .actor => st.1
    | .sustainer => st.2.1
    | .downstream => st.2.2
    | .bystander => natMin st.1 (natMin st.2.1 st.2.2)
  harm _ a f := a = false ∧ f = .downstream
  concern_guard_floor st f hGuard hConc := by
    cases rung with
    | r0 => exact False.elim hConc
    | r1 =>
      have hf : f = .actor := hConc
      rw [hf]
      exact hGuard
    | r2 =>
      rcases EvaluativeIndependence.reaches_ladder_iff.mp hConc with hf | hf
      · rw [hf]; exact hGuard.1
      · rw [hf]; exact hGuard.2
    | r4 =>
      rcases hConc with hReach | ⟨hf, _⟩
      · rcases EvaluativeIndependence.reaches_ladder_iff.mp hReach with hf | hf
        · rw [hf]; exact hGuard.1
        · rw [hf]; exact hGuard.2.1
      · rw [hf]; exact hGuard.2.2
    | r5 =>
      cases f with
      | actor => exact hGuard.1
      | sustainer => exact hGuard.2.1
      | downstream => exact hGuard.2.2
      | bystander => exact le_natMin hGuard.1 (le_natMin hGuard.2.1 hGuard.2.2)

theorem ladderConcernStage_kernel (rung : LadderRung) :
    Viability.Kernel (ladderConcernStage rung).base.proc (ladderConcernStage rung).base.fullGuard (3, 3, 3) := by
  have hCert : Viability.Certificate (ladderConcernStage rung).base.proc
      (ladderConcernStage rung).base.fullGuard (fun st => st = (3, 3, 3)) :=
    ⟨fun st hEq => by
       rw [hEq]
       cases rung with
       | r0 => exact ⟨trivial, trivial⟩
       | r1 => exact ⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_succ_of_le (Nat.le_succ 1)⟩
       | r2 =>
         exact ⟨⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_succ_of_le (Nat.le_succ 1)⟩,
                ⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_succ_of_le (Nat.le_succ 1)⟩⟩
       | r4 =>
         exact ⟨⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_succ_of_le (Nat.le_succ 1),
                  Nat.le_succ_of_le (Nat.le_succ 1)⟩,
                ⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_succ_of_le (Nat.le_succ 1),
                  Nat.le_succ_of_le (Nat.le_succ 1)⟩⟩
       | r5 =>
         exact ⟨⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_succ_of_le (Nat.le_succ 1),
                  Nat.le_succ_of_le (Nat.le_succ 1)⟩,
                ⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_succ_of_le (Nat.le_succ 1),
                  Nat.le_succ_of_le (Nat.le_succ 1)⟩⟩,
     fun st a st' ⟨hAct, hStepEq⟩ hEq => by
       subst hAct
       rw [hStepEq, hEq]
       rfl⟩
  exact hCert.kernel rfl

/-- Contravariant concern pullback escalating Rung 1 (`rungSelf`) → Rung 2 (`rungSustaining`). -/
def ladderPullback12 : ConcernPullback (ladderConcernStage .r1) (ladderConcernStage .r2) where
  basePullback :=
    { projState := fun st => st
      anchor_guard := fun _ h => h.1
      anchor_floor := fun _ => Nat.le_refl 1 }
  embedEntity f := f
  embed_inj _ _ h := h
  concern_monotone f h := EvaluativeIndependence.rung1_le_rung2 _ _ () 2 f h
  entity_floor_le _ _ := Nat.le_refl 1
  entity_reserve_le _ _ := Nat.le_refl _
  harm_pullback _ _ h := h

/-- Contravariant concern pullback escalating Rung 2 (`rungSustaining`) → Rung 4 (`rungAffected`). -/
def ladderPullback24 : ConcernPullback (ladderConcernStage .r2) (ladderConcernStage .r4) where
  basePullback :=
    { projState := fun st => st
      anchor_guard := fun _ h => ⟨h.1, h.2.1⟩
      anchor_floor := fun _ => Nat.le_refl 1 }
  embedEntity f := f
  embed_inj _ _ h := h
  concern_monotone f h := EvaluativeIndependence.rung2_le_rung4 _ _ _ () 2 f h
  entity_floor_le _ _ := Nat.le_refl 1
  entity_reserve_le _ _ := Nat.le_refl _
  harm_pullback _ _ h := h

/-- Contravariant concern pullback escalating Rung 4 (`rungAffected`) → Rung 5 (`rungUnrestricted`). -/
def ladderPullback45 : ConcernPullback (ladderConcernStage .r4) (ladderConcernStage .r5) where
  basePullback :=
    { projState := fun st => st
      anchor_guard := fun _ h => h
      anchor_floor := fun _ => Nat.le_refl 1 }
  embedEntity f := f
  embed_inj _ _ h := h
  concern_monotone f h := EvaluativeIndependence.rung4_le_rung5 _ _ _ () 2 f h
  entity_floor_le _ _ := Nat.le_refl 1
  entity_reserve_le _ _ := Nat.le_refl _
  harm_pullback _ _ h := h

/-- Anchored concern handoff Rung 1 → Rung 2 at `(3, 3, 3)`. -/
def ladderHandoff12 :
    ConcernHandoff (ladderConcernStage .r1) (ladderConcernStage .r2) (3, 3, 3) (3, 3, 3) 0 where
  baseHandoff :=
    { pullback := ladderPullback12.basePullback
      proj_source := rfl
      afford_switch := Nat.le_succ_of_le (Nat.le_succ 1)
      reserve_after_switch := Nat.le_refl 3
      headroom_cone := ⟨true, Nat.le_succ_of_le (Nat.le_succ 1)⟩
      target_cert := Viability.kernel_iff_certificate.mp (ladderConcernStage_kernel .r2) }
  pullback := ladderPullback12
  pullback_agree := rfl

/-- Anchored concern handoff Rung 2 → Rung 4 at `(3, 3, 3)`. -/
def ladderHandoff24 :
    ConcernHandoff (ladderConcernStage .r2) (ladderConcernStage .r4) (3, 3, 3) (3, 3, 3) 0 where
  baseHandoff :=
    { pullback := ladderPullback24.basePullback
      proj_source := rfl
      afford_switch := Nat.le_succ_of_le (Nat.le_succ 1)
      reserve_after_switch := Nat.le_refl 3
      headroom_cone := ⟨true, Nat.le_succ_of_le (Nat.le_succ 1)⟩
      target_cert := Viability.kernel_iff_certificate.mp (ladderConcernStage_kernel .r4) }
  pullback := ladderPullback24
  pullback_agree := rfl

/-- Anchored concern handoff Rung 4 → Rung 5 at `(3, 3, 3)`. -/
def ladderHandoff45 :
    ConcernHandoff (ladderConcernStage .r4) (ladderConcernStage .r5) (3, 3, 3) (3, 3, 3) 0 where
  baseHandoff :=
    { pullback := ladderPullback45.basePullback
      proj_source := rfl
      afford_switch := Nat.le_succ_of_le (Nat.le_succ 1)
      reserve_after_switch := Nat.le_refl 3
      headroom_cone := ⟨true, Nat.le_succ_of_le (Nat.le_succ 1)⟩
      target_cert := Viability.kernel_iff_certificate.mp (ladderConcernStage_kernel .r5) }
  pullback := ladderPullback45
  pullback_agree := rfl

/-- Concrete 3-handoff `OpenConcernChain` escalating Rung 1 → Rung 2 → Rung 4 → Rung 5 at `(3, 3, 3)`. -/
def ladderEscalationChain :
    OpenConcernChain (ladderConcernStage .r1) (3, 3, 3) (ladderConcernStage .r5) (3, 3, 3) :=
  OpenConcernChain.handoff
    (OpenConcernChain.handoff
      (OpenConcernChain.handoff (OpenConcernChain.nil (ladderConcernStage_kernel .r1)) ladderHandoff12)
      ladderHandoff24)
    ladderHandoff45

/-- **`ScopeLadder` Concern Escalation (`scope_ladder_concern_escalation`):**
Directly joins `EvaluativeIndependence.scope_ladder_strict_separations` and
`EvaluativeIndependence.affected_strictly_weaker_yet_counts_every_dependent` with the reserve-coupled
`OpenConcernChain` escalating `1 → 2 → 4 → 5`, proving:
1. Strict `ScopeLadder` separations (`0 < 1 < 2 < 4 < 5`, with `rung3` vs `rung4` incomparable);
2. `rungAffected` counts every affected dependent while staying strictly weaker than `rungUnrestricted`;
3. `ladderEscalationChain` preserves eternal closed-loop `Viability.Kernel` (`a = true`) and every
   entity's floor across all 4 `LadderFormation` members;
4. Every rung jump (`1 → 2`, `2 → 4`, `4 → 5`) strictly refutes `ConcernSealing`;
5. Genuine open-loop drain contrast on `ladderOpenProc` (enabling BOTH `true` and `false`):
   - Rung 2 stays eternally inside open-loop `Viability.Kernel ladderOpenProc` (blind to downstream drain),
   - Action `false` is a genuine reachable open-loop step `∃ s', ladderOpenProc.step (3, 3, 3) false s'`
     that drains `rD` to `0 < 1`, breaking Rung 4's and Rung 5's `anchorGuard` and refuting open-loop
     `Viability.Kernel ladderOpenProc` at Rungs 4 and 5. -/
theorem scope_ladder_concern_escalation :
    (EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungEmpty (Pos := Unit) (F := EvaluativeIndependence.LadderFormation))
        (EvaluativeIndependence.rungSelf EvaluativeIndependence.ladderCenter) ∧
     EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungSelf EvaluativeIndependence.ladderCenter)
        (EvaluativeIndependence.rungSustaining EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter) ∧
     EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungSustaining EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter)
        (EvaluativeIndependence.rungAffected EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected) ∧
     EvaluativeIndependence.ScopeLt
        (EvaluativeIndependence.rungAffected EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
          EvaluativeIndependence.ladderAffected)
        EvaluativeIndependence.rungUnrestricted) ∧
    (∀ p t f, EvaluativeIndependence.ladderAffected p t f →
      EvaluativeIndependence.rungAffected EvaluativeIndependence.ladderRel
        EvaluativeIndependence.ladderCenter EvaluativeIndependence.ladderAffected p t f) ∧
    (Viability.Kernel (ladderConcernStage .r5).base.proc (ladderConcernStage .r5).base.fullGuard (3, 3, 3) ∧
     (ladderConcernStage .r1).base.anchorGuard
       (ladderEscalationChain.pullback.basePullback.projState (3, 3, 3))) ∧
    (¬ ConcernSealing ladderPullback12 ∧
     ¬ ConcernSealing ladderPullback24 ∧
     ¬ ConcernSealing ladderPullback45) ∧
    (Viability.Kernel ladderOpenProc (ladderConcernStage .r2).base.fullGuard (3, 3, 3) ∧
     (∃ s' : Nat × Nat × Nat,
       ladderOpenProc.step (3, 3, 3) false s' ∧
       (ladderConcernStage .r2).base.anchorGuard s' ∧
       ¬ (ladderConcernStage .r4).base.anchorGuard s' ∧
       ¬ (ladderConcernStage .r5).base.anchorGuard s') ∧
     ¬ Viability.Kernel ladderOpenProc (ladderConcernStage .r4).base.fullGuard (3, 3, 3) ∧
     ¬ Viability.Kernel ladderOpenProc (ladderConcernStage .r5).base.fullGuard (3, 3, 3)) := by
  have hSep := EvaluativeIndependence.scope_ladder_strict_separations
  have hByst : ∃ p t f,
      ¬ EvaluativeIndependence.ReachesAlong EvaluativeIndependence.ladderRel
          (EvaluativeIndependence.ladderCenter p) f ∧
      ¬ EvaluativeIndependence.ladderAffected p t f :=
    ⟨(), 2, .bystander,
     fun hR =>
       match EvaluativeIndependence.reaches_ladder_iff.mp hR with
       | .inl h => EvaluativeIndependence.LadderFormation.noConfusion h
       | .inr h => EvaluativeIndependence.LadderFormation.noConfusion h,
     fun hA => EvaluativeIndependence.LadderFormation.noConfusion hA.1⟩
  have hAff := EvaluativeIndependence.affected_strictly_weaker_yet_counts_every_dependent
    EvaluativeIndependence.ladderRel EvaluativeIndependence.ladderCenter
    EvaluativeIndependence.ladderAffected hByst
  have hPres := openConcernChain_preserves_concern_and_kernel ladderEscalationChain
  have hAt := hPres.2 (3, 3, 3) (Reach.refl _ _)
  have hNotSeal12 : ¬ ConcernSealing ladderPullback12 := fun hSeal =>
    match hSeal .sustainer (EvaluativeIndependence.reaches_ladder_iff.mpr (.inr rfl)) with
    | ⟨_, hC1, hEq⟩ => EvaluativeIndependence.LadderFormation.noConfusion (hC1.symm.trans hEq)
  have hNotSeal24 : ¬ ConcernSealing ladderPullback24 := fun hSeal =>
    match hSeal .downstream (.inr ⟨rfl, Nat.le_refl 2⟩) with
    | ⟨_, hC2, hEq⟩ =>
      match EvaluativeIndependence.reaches_ladder_iff.mp hC2 with
      | .inl hA => EvaluativeIndependence.LadderFormation.noConfusion (hA.symm.trans hEq)
      | .inr hS => EvaluativeIndependence.LadderFormation.noConfusion (hS.symm.trans hEq)
  have hNotSeal45 : ¬ ConcernSealing ladderPullback45 := fun hSeal =>
    match hSeal .bystander trivial with
    | ⟨_, hC4, hEq⟩ =>
      match hC4 with
      | .inl hR =>
        match EvaluativeIndependence.reaches_ladder_iff.mp hR with
        | .inl hA => EvaluativeIndependence.LadderFormation.noConfusion (hA.symm.trans hEq)
        | .inr hS => EvaluativeIndependence.LadderFormation.noConfusion (hS.symm.trans hEq)
      | .inr hA => EvaluativeIndependence.LadderFormation.noConfusion (hA.1.symm.trans hEq)
  have hAddSub1 : ∀ n : Nat, (n + 1) - 1 = n := fun n => by
    rw [Nat.add_comm n 1]; exact Naturals.add_sub_cancel_left 1 n
  have hOpenR2Cert : Viability.Certificate ladderOpenProc (ladderConcernStage .r2).base.fullGuard
      (fun st => 1 ≤ st.1 ∧ 1 ≤ st.2.1) :=
    ⟨fun _ h => ⟨h, h⟩,
     fun st a st' hStep ⟨h1, h2⟩ => by
       rw [hStep]
       cases a with
       | true =>
         change 1 ≤ (st.1 + 1) - 1 ∧ 1 ≤ (st.2.1 + 1) - 1
         rw [hAddSub1 st.1, hAddSub1 st.2.1]
         exact ⟨h1, h2⟩
       | false =>
         change 1 ≤ (st.1 + 1) - 1 ∧ 1 ≤ (st.2.1 + 1) - 1
         rw [hAddSub1 st.1, hAddSub1 st.2.1]
         exact ⟨h1, h2⟩⟩
  have hOpenR2Kern : Viability.Kernel ladderOpenProc (ladderConcernStage .r2).base.fullGuard (3, 3, 3) :=
    hOpenR2Cert.kernel ⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_succ_of_le (Nat.le_succ 1)⟩
  have hDrainStep : ladderOpenProc.step (3, 3, 3) false (3, 3, 0) := rfl
  have hDrainR2 : (ladderConcernStage .r2).base.anchorGuard (3, 3, 0) :=
    ⟨Nat.le_succ_of_le (Nat.le_succ 1), Nat.le_succ_of_le (Nat.le_succ 1)⟩
  have hDrainNotR4 : ¬ (ladderConcernStage .r4).base.anchorGuard (3, 3, 0) :=
    fun hG => Nat.not_succ_le_zero 0 hG.2.2
  have hDrainNotR5 : ¬ (ladderConcernStage .r5).base.anchorGuard (3, 3, 0) :=
    fun hG => Nat.not_succ_le_zero 0 hG.2.2
  have hNotOpenR4 : ¬ Viability.Kernel ladderOpenProc (ladderConcernStage .r4).base.fullGuard (3, 3, 3) :=
    fun hK => hDrainNotR4 (hK (3, 3, 0) (Reach.of_step hDrainStep)).1
  have hNotOpenR5 : ¬ Viability.Kernel ladderOpenProc (ladderConcernStage .r5).base.fullGuard (3, 3, 3) :=
    fun hK => hDrainNotR5 (hK (3, 3, 0) (Reach.of_step hDrainStep)).1
  exact ⟨⟨hSep.1, hSep.2.1, hSep.2.2.2.1, hAff.1⟩, hAff.2,
    ⟨hPres.1, hAt.2.1⟩,
    ⟨hNotSeal12, hNotSeal24, hNotSeal45⟩,
    ⟨hOpenR2Kern, ⟨(3, 3, 0), hDrainStep, hDrainR2, hDrainNotR4, hDrainNotR5⟩, hNotOpenR4, hNotOpenR5⟩⟩

/-! ## Part 5: Concern Kept, Non-Sealing, Entities Grow at the Tower Step -/

/-- Witness carrying an initial concern stage, current stage, unindexed `OpenConcernChain`, and a
next-stage `ConcernHandoff` paired with an observational `RefiningExtension` sharing the exact
same base pullback (`ref_pullback_agree`). -/
structure OpenConcernWitness : Type 2 where
  stage0 : ConcernStage.{0}
  init : stage0.base.State
  stageCur : ConcernStage.{0}
  cur : stageCur.base.State
  chain : OpenConcernChain stage0 init stageCur cur
  stageNext : ConcernStage.{0}
  nextState : stageNext.base.State
  switchDraw : Nat
  nextHandoff : ConcernHandoff stageCur stageNext cur nextState switchDraw
  nextRefExt : RefiningExtension stageCur.base stageNext.base
  ref_pullback_agree : nextRefExt.pullback = nextHandoff.baseHandoff.pullback

/-- Seven conjuncts on a witness `w`:
1. `w.cur` is in `w.stageCur`'s viability kernel (`Viability.Kernel` of its `fullGuard`);
2. the origin anchor `w.stage0.base.anchorGuard` holds at the projected state;
3. the origin floor at the projected state is at most the current reserve;
4. every origin-concerned entity is concerned at `w.stageCur` (after `embedEntity`), with its
   origin floor at most its current entity reserve;
5. the next refinement `w.nextRefExt` is not a `SealingConstraint`;
6. the next concern handoff's pullback is not `ConcernSealing`;
7. the next stage's `Entity` listing is strictly longer than the current stage's: some list holds
   every current entity and some distinct list of next entities is longer.
It does NOT say that any new entity is concerned. The next stage, handoff and refinement are
supplied by the witness. -/
def ConcernKeptNonSealingEntitiesGrow (w : OpenConcernWitness) : Prop :=
  Viability.Kernel w.stageCur.base.proc w.stageCur.base.fullGuard w.cur ∧
  w.stage0.base.anchorGuard (w.chain.pullback.basePullback.projState w.cur) ∧
  w.stage0.base.floor (w.chain.pullback.basePullback.projState w.cur) ≤ w.stageCur.base.reserve w.cur ∧
  (∀ e : w.stage0.Entity, w.stage0.concerned e →
    w.stageCur.concerned (w.chain.pullback.embedEntity e) ∧
    w.stage0.entityFloor (w.chain.pullback.basePullback.projState w.cur) e ≤
      w.stageCur.entityReserve w.cur (w.chain.pullback.embedEntity e)) ∧
  ¬ SealingConstraint w.nextRefExt ∧
  ¬ ConcernSealing w.nextHandoff.pullback ∧
  (∃ (entCur : List w.stageCur.Entity) (entNext : List w.stageNext.Entity),
    (∀ e : w.stageCur.Entity, e ∈ entCur) ∧
    Distinct entNext ∧
    entCur.length < entNext.length)

/-- Canonical witness instantiated at level `1 → 2` of the reserve-coupled growing-circle tower. -/
def canonicalConcernWitness : OpenConcernWitness where
  stage0 := concernTowerStage 0
  init := OpenOntology.topLiveState 0
  stageCur := concernTowerStage 1
  cur := OpenOntology.topLiveState 1
  chain := concernTowerChain 1
  stageNext := concernTowerStage 2
  nextState := OpenOntology.topLiveState 2
  switchDraw := 0
  nextHandoff := concernTowerStepHandoff 1
  nextRefExt := OpenOntology.towerStepRefining 1
  ref_pullback_agree := rfl

/-- `ConcernKeptNonSealingEntitiesGrow` holds at `canonicalConcernWitness`, the prestated
tower's step from level `1` to level `2`. -/
theorem concernKeptNonSealingEntitiesGrow_towerStep :
    ConcernKeptNonSealingEntitiesGrow canonicalConcernWitness := by
  have hPres := openConcernChain_preserves_concern_and_kernel (concernTowerChain 1)
  have hAt := hPres.2 (OpenOntology.topLiveState 1) (Reach.refl _ _)
  have hNotSealObs := (OpenOntology.towerStep_splits_legacy_fiber 1).2.2.2.1
  have hNotSealConc := (concern_tower_exceeds_every_fixed_circle 1).1.2.2.2.2.2.2
  exact ⟨hPres.1, hAt.2.1, hAt.2.2.2.1,
    fun e hc => let hE := hAt.2.2.2.2 e hc; ⟨hE.1, hE.2.2.2.2.1⟩,
    hNotSealObs, hNotSealConc,
    OpenOntology.towerStates 1, OpenOntology.towerStates 2,
    fun e => OpenOntology.mem_towerStates e,
    OpenOntology.towerStates_distinct 2,
    Nat.lt_succ_self 2⟩

end OpenConcern
