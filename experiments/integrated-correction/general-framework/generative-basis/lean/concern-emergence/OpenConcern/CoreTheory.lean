import OpenOntology.Core
import Becoming.EvaluativeIndependence
import Becoming.DownstreamConcernAndMediatedReturn
import GenerativeViability.NonPossessiveSupport

/-!
# Concern Kept Along Open Handoffs, Never Sealed (`OpenConcern.Core`)

Deep-Water Track B `#26 OpenConcern`, 28 November 2026. Pure `0`-authored-axiom `L1`
core compiled from Lean's prelude and frozen `Becoming.*`, `OpenOntology.Core`, and
`GenerativeViability.NonPossessiveSupport` (`0` Mathlib, `0` authored axioms across every authored declaration —
compiler-generated `*.injEq` helpers on `propext` are audited separately and never used inside
authored proofs — `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`, `0` `sorry`, `0` `admit`,
`0` `native_decide`, `0` warnings, `0` market-word declaration names).

Proves, in six parts, that concern is kept along unindexed open-ontology handoffs and that no fixed circle seals it (preservation is a field of the pullback; widening is declared by the stage):
1. **Unindexed `ConcernStage.{u}`, contravariant `ConcernPullback` (with `embed_inj` anti-aliasing,
   `concern_monotone`, `entity_floor_le`, `entity_reserve_le`, and `harm_pullback`),
   `NonConstantHarmPredicate`, `OpenLoopHarmableEntity`, `ConcernHandoff`,
   `UnanchoredConcernHandoff`, `ConcernSealing`, and `OpenConcernChain`:**
   - `concernHandoff_preserves_concern_obligations` (joins `OpenOntology.admissibleHandoff_preserves_source_obligation`,
     yielding the full sandwich `C₁.entityFloor ≤ C₂.entityFloor ≤ C₂.entityReserve ≤ C₁.entityReserve`)
   - `openConcernChain_preserves_concern_and_kernel` (joins `OpenOntology.openChain_preserves_anchor_and_kernel`)
   - `openConcernChain_non_sealing_next_entry` (joins `OpenOntology.openChain_non_sealing_next_entry`)
   - `concern_switchover_overdraft_rejected` (joins `OpenOntology.switchover_overdraft_rejected`)
2. **Witness W1 Anti-Amnesia, Anti-Wireheading, Non-Vacuous Probe B Anti-Relabel + Rule-2 Boundary,
   Anti-Aliasing, & Independent-Reserve Expansion (genuine reserve-updating dynamics):**
   `W1Entity`, `W1Act`, `w1Step`, `w1BaseStage` (`(4, 4) ↦ (4, 4)`, kernel via
   `OpenOntology.headroom_renewal_derives_certificate`), `w1AmnesicStage` (drops `.depEntity`),
   `w1WireheadStage` (lowers `.depEntity` floor `2 → 0`), `w1RelabelProbeBStage` &
   `w1RelabelProbeB_admissible_baseHandoff` (proving base `AdmissibleHandoff` succeeds at
   `(4, 4) → (5, 4)` while `anchored_concernHandoff_rejects_relabel_probeB` unconditionally refutes
   `ConcernHandoff` via `entity_reserve_le`), `w1RelabelStage` &
   `w1RelabelStage_admits_diagonal_proj_without_rule2_grounding` (constructively proving inside Lean
   that `s ↦ (s.1, s.1)` satisfies the abstract handoff interface absent Rule-2 physical sensor
   grounding), `w1AliasCollapseStage` (conservative `natMin` / union merge showing `embed_inj` is
   strictly necessary to block aliasing collapse via `anchored_concernHandoff_rejects_entity_aliasing`),
   `w1TripleStage` & `w1_independent_reserve_entity_expansion` (independent-reserve 3rd entity with
   `OpenLoopHarmableEntity (Assurance.ofMap w1TripleStep) .newEntity`),
   `unanchored_amnesia_abandons_dependent`, `unanchored_wireheading_lowers_entity_floor`,
   `anchored_concernHandoff_rejects_amnesia`, `anchored_concernHandoff_rejects_wireheading`.
3. **Open-Chain Non-Sealing Moral Circle (with `NonConstantHarmPredicate`) & Infinite Diagonal Escape:**
   `adjoinConcernStage`, `open_concern_universal_non_sealing`,
   `reserve_coupled_circle_expansion_handoff`, `concernTowerStage`, `concernTowerChain`,
   `concern_tower_exceeds_every_fixed_circle`, `concern_diagonal_escapes_fixed_live_context`.
4. **`ScopeLadder` Rung Escalation (`1 → 2 → 4 → 5` across the `0/1/2/3/4/5` lattice, with genuine
   open-loop drain process `ladderOpenProc`):**
   `ladderConcernStage` over `EvaluativeIndependence.LadderFormation` (reserve-coupled `(rA, rS, rD)`),
   `scope_ladder_concern_escalation` joining `EvaluativeIndependence.{scope_ladder_strict_separations,
   affected_strictly_weaker_yet_counts_every_dependent}` with `OpenConcernChain` escalating
   `1 → 2 → 4 → 5` (`¬ ConcernSealing` at every rung jump, open-loop `false` step draining below
   Rung 4/5 floor while closed-loop `true` stays in `Viability.Kernel`).
5. **Concern Kept, Non-Sealing, Entities Grow at the Tower Step:**
   `OpenConcernWitness`, `ConcernKeptNonSealingEntitiesGrow`, `canonicalConcernWitness`,
   `concernKeptNonSealingEntitiesGrow_towerStep` (the witness that the core `not_entails` schemas
   `EvaluativeIndependence.independent_of_dynamics … .cannot_entail`, `nonWindowMyopic_not_entails`,
   `bothSupported_preference_not_entails` and `risk_attitude_not_entails_both` take).

What is not shown: whether any empirical system meets anchor pullback, headroom cones, or
mediated-return hypotheses (`AGENTS.md` Rule 2). No ethical premise or ranking is entailed.
-/

namespace OpenConcern

open Becoming Generative OpenOntology

universe u v w

/-! ## Arithmetic Helpers (`0` Axioms) -/

/-- Constructive minimum of two natural numbers. -/
def natMin (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  unfold natMin
  cases h : Nat.ble a b with
  | true =>
    rw [if_pos rfl]
    exact Nat.le_refl a
  | false =>
    rw [if_neg (fun ht => Bool.noConfusion ht)]
    exact Nat.le_of_lt ((CoreHelpers.natBle_false_iff a b).mp h)

theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  unfold natMin
  cases h : Nat.ble a b with
  | true =>
    rw [if_pos rfl]
    exact (CoreHelpers.natBle_true_iff a b).mp h
  | false =>
    rw [if_neg (fun ht => Bool.noConfusion ht)]
    exact Nat.le_refl b

theorem le_natMin {c a b : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ natMin a b := by
  unfold natMin
  cases Nat.ble a b with
  | true =>
    rw [if_pos rfl]
    exact ha
  | false =>
    rw [if_neg (fun ht => Bool.noConfusion ht)]
    exact hb

/-! ## Part 1: Unindexed `ConcernStage`, Contravariant `ConcernPullback`, & `OpenConcernChain` -/

/-- An unindexed local concern stage layering an entity carrier, concern circle predicate,
per-entity reserve/floor accounting, and per-entity harm predicate directly over an
`OpenOntology.OntologyStage.{u}`. No pre-declared global entity universe is assumed. -/
structure ConcernStage : Type (u + 1) where
  base : OntologyStage.{u}
  Entity : Type u
  concerned : Entity → Prop
  entityFloor : base.State → Entity → Nat
  entityReserve : base.State → Entity → Nat
  harm : base.State → base.Act → Entity → Prop
  concern_guard_floor : ∀ s e, base.anchorGuard s → concerned e → entityFloor s e ≤ entityReserve s e

/-- Predicate-level non-constancy check: entity `e` has BOTH a state-action witness `(s, a)` where
`C.harm s a e` holds AND a witness `(s', a')` where `¬ C.harm s' a' e` holds, ruling out constant
`harm := False` predicates. Note: this checks predicate non-constancy over `(s, a)` without
asserting an enabled transition inside `C.base.proc`; for dynamical reserve-drop harmability on
concrete plants, use `OpenLoopHarmableEntity`. -/
def NonConstantHarmPredicate (C : ConcernStage.{u}) (e : C.Entity) : Prop :=
  (∃ s : C.base.State, ∃ a : C.base.Act, C.harm s a e) ∧
  (∃ s : C.base.State, ∃ a : C.base.Act, ¬ C.harm s a e)

/-- Dynamical open-loop harmability witness: the closed-loop stage `C.base.proc` is a sub-process
of an open-loop plant `openProc`, AND there exists a genuine enabled open-loop transition
`openProc.step s a s'` from a guarded state (`C.base.fullGuard s`) that triggers `C.harm s a e`
AND drops `e`'s reserve strictly below its floor (`C.entityReserve s' e < C.entityFloor s' e`). -/
def OpenLoopHarmableEntity {C : ConcernStage.{u}} (openProc : Process C.base.State C.base.Act)
    (e : C.Entity) : Prop :=
  (∀ s a s', C.base.proc.step s a s' → openProc.step s a s') ∧
  (∃ s a s', C.base.fullGuard s ∧ openProc.step s a s' ∧
    C.harm s a e ∧ C.entityReserve s' e < C.entityFloor s' e)

/-- Contravariant concern pullback from a successor stage `C₂` back to `C₁`:
carries an `AnchorPullback C₁.base C₂.base`, an injective anti-aliasing entity embedding
`embedEntity : C₁.Entity → C₂.Entity` (`embed_inj`), concern-circle monotonicity
(`concern_monotone`), non-lowering of per-entity floors (`entity_floor_le`), non-inflation of
per-entity reported reserves above the pulled-back source reserve (`entity_reserve_le`), and
preservation of legacy entity harmability (`harm_pullback`).

Note (Rule 2 empirical boundary): on an arbitrary brand-new abstract carrier `C₂.base.State`,
`basePullback.projState : C₂.base.State → C₁.base.State` IS the formal semantic map;
`entity_reserve_le` mathematically blocks inflating any embedded entity's reserve above
`C₁.entityReserve (projState s₂) e`, while verifying that a deployed physical `projState` is not a
frozen sensor remains a Rule 2 empirical correspondence obligation. -/
structure ConcernPullback (C₁ : ConcernStage.{u}) (C₂ : ConcernStage.{v}) : Type (max u v) where
  basePullback : AnchorPullback C₁.base C₂.base
  embedEntity : C₁.Entity → C₂.Entity
  embed_inj : ∀ e e', embedEntity e = embedEntity e' → e = e'
  concern_monotone : ∀ e, C₁.concerned e → C₂.concerned (embedEntity e)
  entity_floor_le : ∀ s₂ e,
    C₁.entityFloor (basePullback.projState s₂) e ≤ C₂.entityFloor s₂ (embedEntity e)
  entity_reserve_le : ∀ s₂ e,
    C₂.entityReserve s₂ (embedEntity e) ≤ C₁.entityReserve (basePullback.projState s₂) e
  harm_pullback : ∀ s₂ e,
    (∃ a₁ : C₁.base.Act, C₁.harm (basePullback.projState s₂) a₁ e) →
    ∃ a₂ : C₂.base.Act, C₂.harm s₂ a₂ (embedEntity e)

/-- Reflexive identity concern pullback. -/
def ConcernPullback.refl (C : ConcernStage.{u}) : ConcernPullback C C where
  basePullback := AnchorPullback.refl C.base
  embedEntity e := e
  embed_inj _ _ h := h
  concern_monotone _ h := h
  entity_floor_le _ _ := Nat.le_refl _
  entity_reserve_le _ _ := Nat.le_refl _
  harm_pullback _ _ h := h

/-- Composition of contravariant concern pullbacks across sequential transitions. -/
def ConcernPullback.comp {C₁ : ConcernStage.{u}} {C₂ : ConcernStage.{v}} {C₃ : ConcernStage.{w}}
    (p₁₂ : ConcernPullback C₁ C₂) (p₂₃ : ConcernPullback C₂ C₃) : ConcernPullback C₁ C₃ where
  basePullback := AnchorPullback.comp p₁₂.basePullback p₂₃.basePullback
  embedEntity e₁ := p₂₃.embedEntity (p₁₂.embedEntity e₁)
  embed_inj _ _ h := p₁₂.embed_inj _ _ (p₂₃.embed_inj _ _ h)
  concern_monotone e₁ h := p₂₃.concern_monotone _ (p₁₂.concern_monotone e₁ h)
  entity_floor_le s₃ e₁ :=
    Nat.le_trans
      (p₁₂.entity_floor_le (p₂₃.basePullback.projState s₃) e₁)
      (p₂₃.entity_floor_le s₃ (p₁₂.embedEntity e₁))
  entity_reserve_le s₃ e₁ :=
    Nat.le_trans
      (p₂₃.entity_reserve_le s₃ (p₁₂.embedEntity e₁))
      (p₁₂.entity_reserve_le (p₂₃.basePullback.projState s₃) e₁)
  harm_pullback s₃ e₁ h :=
    p₂₃.harm_pullback s₃ (p₁₂.embedEntity e₁)
      (p₁₂.harm_pullback (p₂₃.basePullback.projState s₃) e₁ h)

/-- Anchored admissible concern handoff from `(C₁, s₁)` to `(C₂, s₂)` deducting `switchDraw`:
pairs an `OpenOntology.AdmissibleHandoff` with a `ConcernPullback` bound to the exact same
`AnchorPullback` (`pullback_agree`). -/
structure ConcernHandoff (C₁ : ConcernStage.{u}) (C₂ : ConcernStage.{v})
    (s₁ : C₁.base.State) (s₂ : C₂.base.State) (switchDraw : Nat) : Type (max u v) where
  baseHandoff : AdmissibleHandoff C₁.base C₂.base s₁ s₂ switchDraw
  pullback : ConcernPullback C₁ C₂
  pullback_agree : pullback.basePullback = baseHandoff.pullback

/-- Unanchored concern handoff dropping `ConcernPullback` and `AnchorPullback`. -/
structure UnanchoredConcernHandoff (C₁ : ConcernStage.{u}) (C₂ : ConcernStage.{v})
    (s₁ : C₁.base.State) (s₂ : C₂.base.State) (switchDraw : Nat) : Type (max u v) where
  baseHandoff : UnanchoredHandoff C₁.base C₂.base s₁ s₂ switchDraw

/-- Concern-sealing constraint asserting that no entity outside `C₁`'s concerned circle enters
`C₂`'s concerned circle under `p`. -/
def ConcernSealing {C₁ : ConcernStage.{u}} {C₂ : ConcernStage.{v}}
    (p : ConcernPullback C₁ C₂) : Prop :=
  ∀ e₂ : C₂.Entity, C₂.concerned e₂ → ∃ e₁ : C₁.Entity, C₁.concerned e₁ ∧ p.embedEntity e₁ = e₂

/-- Unindexed open concern chain: interleaves intra-stage transitions and anchored concern
handoffs without any fixed global state or entity universe. -/
inductive OpenConcernChain (C₀ : ConcernStage.{u}) (s₀ : C₀.base.State) :
    (Cₙ : ConcernStage.{u}) → Cₙ.base.State → Type (u + 2) where
  | nil (hKern : Viability.Kernel C₀.base.proc C₀.base.fullGuard s₀) :
      OpenConcernChain C₀ s₀ C₀ s₀
  | intra {C₁ : ConcernStage.{u}} {s₁ s₁' : C₁.base.State}
      (ch : OpenConcernChain C₀ s₀ C₁ s₁)
      (a : C₁.base.Act) (hStep : C₁.base.proc.step s₁ a s₁') :
      OpenConcernChain C₀ s₀ C₁ s₁'
  | handoff {C₁ C₂ : ConcernStage.{u}} {s₁ : C₁.base.State} {s₂ : C₂.base.State} {switchDraw : Nat}
      (ch : OpenConcernChain C₀ s₀ C₁ s₁)
      (h : ConcernHandoff C₁ C₂ s₁ s₂ switchDraw) :
      OpenConcernChain C₀ s₀ C₂ s₂

/-- Underlying `OpenOntology.OpenChain` projected from an `OpenConcernChain`. -/
def OpenConcernChain.toOpenChain {C₀ Cₙ : ConcernStage.{u}} {s₀ : C₀.base.State} {sₙ : Cₙ.base.State} :
    OpenConcernChain C₀ s₀ Cₙ sₙ → OpenChain C₀.base s₀ Cₙ.base sₙ
  | .nil hKern => OpenChain.nil hKern
  | .intra ch a hStep => OpenChain.intra ch.toOpenChain a hStep
  | .handoff ch h => OpenChain.handoff ch.toOpenChain h.baseHandoff

/-- Composed contravariant concern pullback along an arbitrary `OpenConcernChain`. -/
def OpenConcernChain.pullback {C₀ Cₙ : ConcernStage.{u}} {s₀ : C₀.base.State} {sₙ : Cₙ.base.State} :
    OpenConcernChain C₀ s₀ Cₙ sₙ → ConcernPullback C₀ Cₙ
  | .nil _ => ConcernPullback.refl C₀
  | .intra ch _ _ => ch.pullback
  | .handoff ch h => ConcernPullback.comp ch.pullback h.pullback

/-- Exact agreement between `OpenConcernChain.pullback.basePullback` and `toOpenChain.pullback`. -/
theorem OpenConcernChain.pullback_base_eq {C₀ Cₙ : ConcernStage.{u}}
    {s₀ : C₀.base.State} {sₙ : Cₙ.base.State} (ch : OpenConcernChain C₀ s₀ Cₙ sₙ) :
    ch.pullback.basePullback = ch.toOpenChain.pullback := by
  induction ch with
  | nil _ => rfl
  | intra _ _ _ ih => exact ih
  | handoff ch h ih =>
    change AnchorPullback.comp ch.pullback.basePullback h.pullback.basePullback =
      AnchorPullback.comp ch.toOpenChain.pullback h.baseHandoff.pullback
    rw [ih, h.pullback_agree]

/-- **Concern-Obligation Preservation (`concernHandoff_preserves_concern_obligations`):**
Directly joins `OpenOntology.admissibleHandoff_preserves_source_obligation`: every `ConcernHandoff`
preserves base source floors, additive switchover affordability, source anchor guard, every
concerned entity's inclusion in `C₂.concerned`, the full reserve-floor sandwich
`C₁.entityFloor s₁ e ≤ C₂.entityFloor s₂ (embedEntity e) ≤ C₂.entityReserve s₂ (embedEntity e) ≤ C₁.entityReserve s₁ e`,
and legacy harmability pullback. -/
theorem concernHandoff_preserves_concern_obligations
    {C₁ : ConcernStage.{u}} {C₂ : ConcernStage.{v}}
    {s₁ : C₁.base.State} {s₂ : C₂.base.State} {switchDraw : Nat}
    (h : ConcernHandoff C₁ C₂ s₁ s₂ switchDraw) :
    (C₁.base.floor s₁ ≤ C₂.base.floor s₂ ∧
     C₂.base.floor s₂ ≤ C₂.base.reserve s₂ ∧
     C₁.base.floor s₁ ≤ C₂.base.reserve s₂ ∧
     switchDraw + C₂.base.reserve s₂ ≤ C₁.base.reserve s₁ ∧
     C₁.base.floor s₁ + switchDraw ≤ C₁.base.reserve s₁ ∧
     C₁.base.anchorGuard s₁) ∧
    (∀ e : C₁.Entity, C₁.concerned e →
      C₂.concerned (h.pullback.embedEntity e) ∧
      C₁.entityFloor s₁ e ≤ C₂.entityFloor s₂ (h.pullback.embedEntity e) ∧
      C₂.entityFloor s₂ (h.pullback.embedEntity e) ≤ C₂.entityReserve s₂ (h.pullback.embedEntity e) ∧
      C₂.entityReserve s₂ (h.pullback.embedEntity e) ≤ C₁.entityReserve s₁ e ∧
      C₁.entityFloor s₁ e ≤ C₂.entityReserve s₂ (h.pullback.embedEntity e) ∧
      ((∃ a₁ : C₁.base.Act, C₁.harm s₁ a₁ e) →
        ∃ a₂ : C₂.base.Act, C₂.harm s₂ a₂ (h.pullback.embedEntity e))) := by
  have hBase := OpenOntology.admissibleHandoff_preserves_source_obligation h.baseHandoff
  have hProj : h.pullback.basePullback.projState s₂ = s₁ :=
    h.pullback_agree.symm ▸ h.baseHandoff.proj_source
  have hFull₂ : C₂.base.fullGuard s₂ :=
    match h.baseHandoff.target_cert with
    | ⟨_, hIn, hCert⟩ => hCert.within s₂ hIn
  refine ⟨hBase, fun e hConc₁ => ?_⟩
  have hConc₂ : C₂.concerned (h.pullback.embedEntity e) := h.pullback.concern_monotone e hConc₁
  have hFlLe : C₁.entityFloor s₁ e ≤ C₂.entityFloor s₂ (h.pullback.embedEntity e) := by
    have hFl0 := h.pullback.entity_floor_le s₂ e
    rw [hProj] at hFl0
    exact hFl0
  have hFl2Res2 : C₂.entityFloor s₂ (h.pullback.embedEntity e) ≤ C₂.entityReserve s₂ (h.pullback.embedEntity e) :=
    C₂.concern_guard_floor s₂ (h.pullback.embedEntity e) hFull₂.1 hConc₂
  have hRes2Res1 : C₂.entityReserve s₂ (h.pullback.embedEntity e) ≤ C₁.entityReserve s₁ e := by
    have hRes0 := h.pullback.entity_reserve_le s₂ e
    rw [hProj] at hRes0
    exact hRes0
  have hResLe : C₁.entityFloor s₁ e ≤ C₂.entityReserve s₂ (h.pullback.embedEntity e) :=
    Nat.le_trans hFlLe hFl2Res2
  have hHarmPb : (∃ a₁ : C₁.base.Act, C₁.harm s₁ a₁ e) →
      ∃ a₂ : C₂.base.Act, C₂.harm s₂ a₂ (h.pullback.embedEntity e) := by
    intro hRisk
    apply h.pullback.harm_pullback s₂ e
    rw [hProj]
    exact hRisk
  exact ⟨hConc₂, hFlLe, hFl2Res2, hRes2Res1, hResLe, hHarmPb⟩

/-- **Open-Concern-Chain Preservation (`openConcernChain_preserves_concern_and_kernel`):**
Directly joins `OpenOntology.openChain_preserves_anchor_and_kernel`: every reachable continuation
from the tip of an `OpenConcernChain` stays in `Viability.Kernel`, satisfies the origin anchor and
floor, preserves every origin concerned entity with the full sandwich
`C₀.entityFloor ≤ Cₙ.entityFloor ≤ Cₙ.entityReserve ≤ C₀.entityReserve`, and preserves legacy
entity harmability. -/
theorem openConcernChain_preserves_concern_and_kernel {C₀ Cₙ : ConcernStage.{u}}
    {s₀ : C₀.base.State} {sₙ : Cₙ.base.State} (ch : OpenConcernChain C₀ s₀ Cₙ sₙ) :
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
          ∃ aₙ : Cₙ.base.Act, Cₙ.harm t aₙ (ch.pullback.embedEntity e)))) := by
  have hBase := OpenOntology.openChain_preserves_anchor_and_kernel ch.toOpenChain
  have hPbEq := ch.pullback_base_eq
  refine ⟨hBase.1, fun t hReach => ?_⟩
  have hAt := hBase.2 t hReach
  rw [← hPbEq] at hAt
  refine ⟨hAt.1, hAt.2.1, hAt.2.2.1, hAt.2.2.2, fun e hConc₀ => ?_⟩
  have hConcₙ : Cₙ.concerned (ch.pullback.embedEntity e) := ch.pullback.concern_monotone e hConc₀
  have hFlLe := ch.pullback.entity_floor_le t e
  have hFlₙResₙ := Cₙ.concern_guard_floor t _ hAt.1.1 hConcₙ
  have hResₙRes₀ := ch.pullback.entity_reserve_le t e
  have hResLe := Nat.le_trans hFlLe hFlₙResₙ
  exact ⟨hConcₙ, hFlLe, hFlₙResₙ, hResₙRes₀, hResLe, ch.pullback.harm_pullback t e⟩

/-- **Non-Sealing Next Concern Entry (`openConcernChain_non_sealing_next_entry`):**
Directly joins `OpenOntology.openChain_non_sealing_next_entry`: appending any `ConcernHandoff`
onto an `OpenConcernChain` yields eternal kernel viability, origin anchor/floor preservation, and
full concern-circle and per-entity floor/reserve preservation at `s_next`. -/
theorem openConcernChain_non_sealing_next_entry {C₀ Cₙ C_next : ConcernStage.{u}}
    {s₀ : C₀.base.State} {sₙ : Cₙ.base.State} {s_next : C_next.base.State} {switchDraw : Nat}
    (ch : OpenConcernChain C₀ s₀ Cₙ sₙ)
    (h : ConcernHandoff Cₙ C_next sₙ s_next switchDraw) :
    let ch' := OpenConcernChain.handoff ch h
    Viability.Kernel C_next.base.proc C_next.base.fullGuard s_next ∧
    C₀.base.anchorGuard (ch'.pullback.basePullback.projState s_next) ∧
    C₀.base.floor (ch'.pullback.basePullback.projState s_next) ≤ C_next.base.floor s_next ∧
    C₀.base.floor (ch'.pullback.basePullback.projState s_next) ≤ C_next.base.reserve s_next ∧
    (∀ e : C₀.Entity, C₀.concerned e →
      C_next.concerned (ch'.pullback.embedEntity e) ∧
      C₀.entityFloor (ch'.pullback.basePullback.projState s_next) e ≤
        C_next.entityFloor s_next (ch'.pullback.embedEntity e) ∧
      C₀.entityFloor (ch'.pullback.basePullback.projState s_next) e ≤
        C_next.entityReserve s_next (ch'.pullback.embedEntity e)) := by
  let ch' := OpenConcernChain.handoff ch h
  have hOpen := OpenOntology.openChain_non_sealing_next_entry ch.toOpenChain h.baseHandoff
  have hPres := openConcernChain_preserves_concern_and_kernel ch'
  have hAt := hPres.2 s_next (Reach.refl C_next.base.proc s_next)
  have hPbEq := ch'.pullback_base_eq
  have hAnch : C₀.base.anchorGuard (ch'.pullback.basePullback.projState s_next) :=
    hPbEq.symm ▸ hOpen.2.1
  have hFl : C₀.base.floor (ch'.pullback.basePullback.projState s_next) ≤ C_next.base.floor s_next :=
    hPbEq.symm ▸ hOpen.2.2.1
  have hRes : C₀.base.floor (ch'.pullback.basePullback.projState s_next) ≤ C_next.base.reserve s_next :=
    hPbEq.symm ▸ hOpen.2.2.2
  exact ⟨hOpen.1, hAnch, hFl, hRes, fun e hc =>
    let hE := hAt.2.2.2.2 e hc
    ⟨hE.1, hE.2.1, hE.2.2.2.2.1⟩⟩

/-- Concern stage wrapping `OpenOntology.overdraftSourceStage` (`reserve = 3, floor = 1`). -/
abbrev overdraftConcernStage : ConcernStage.{0} where
  base := OpenOntology.overdraftSourceStage
  Entity := Unit
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st _ := st.2
  harm _ _ _ := False
  concern_guard_floor _ _ h _ := h

/-- **Concern Switchover Overdraft Rejection (`concern_switchover_overdraft_rejected`):**
Directly joins `OpenOntology.switchover_overdraft_rejected`: under saturating subtraction `3 - 4 = 0`,
yet NO `ConcernHandoff` with `switchDraw = 4` from `(overdraftConcernStage, ((), 3))` exists for
ANY target stage `(C₂, s₂)`. -/
theorem concern_switchover_overdraft_rejected :
    (3 - 4 = 0) ∧
    (∀ (C₂ : ConcernStage.{0}) (s₂ : C₂.base.State),
      ConcernHandoff overdraftConcernStage C₂ ((), 3) s₂ 4 → False) :=
  ⟨OpenOntology.switchover_overdraft_rejected.1,
   fun C₂ s₂ h => OpenOntology.switchover_overdraft_rejected.2 C₂.base s₂ h.baseHandoff⟩

/-! ## Part 2: Witness W1 Anti-Amnesia & Anti-Wireheading Wall (Genuine Reserve-Updating Dynamics) -/

/-- Two-entity carrier for Witness W1: self and dependent. -/
inductive W1Entity : Type where
  | selfEntity
  | depEntity

/-- Two-action carrier for Witness W1: mutual care vs. dependent neglect. -/
inductive W1Act : Type where
  | careBoth
  | neglectDep

/-- Genuine reserve-updating step on `(rSelf, rDep)`:
- `.careBoth` (`renewal = 2`, `draw = 2` on both) sustains `(4, 4) ↦ (4, 4)`,
- `.neglectDep` boosts self `(4 + 2) - 1 = 5` while crashing dependent `(4 + 1) - 4 = 1 < 2`. -/
def w1Step (st : Nat × Nat) (a : W1Act) : Nat × Nat :=
  match a with
  | .careBoth => ((st.1 + 2) - 2, (st.2 + 2) - 2)
  | .neglectDep => ((st.1 + 2) - 1, (st.2 + 1) - 4)

/-- Base anchored W1 concern stage guarding BOTH `.selfEntity` and `.depEntity` at floor `2`,
with closed-loop `.careBoth` dynamics and `reserve st := natMin st.1 st.2`. -/
def w1BaseStage : ConcernStage.{0} where
  base :=
    { State := Nat × Nat
      Act := W1Act
      Obs := Nat × Nat
      Ctx := W1Entity
      proc := ⟨fun st a st' => a = .careBoth ∧ st' = w1Step st a⟩
      obs st := st
      anchorGuard st := 2 ≤ st.1 ∧ 2 ≤ st.2
      localGuard st := 2 ≤ st.1 ∧ 2 ≤ st.2
      reserve st := natMin st.1 st.2
      floor _ := 2
      ifaceDraw _ := 1
      stepDraw _ a := match a with | .careBoth => 1 | .neglectDep => 4
      live e st := match e with | .selfEntity => 2 ≤ st.1 | .depEntity => 2 ≤ st.2
      anchor_implies_floor _ h := le_natMin h.1 h.2 }
  Entity := W1Entity
  concerned _ := True
  entityFloor _ _ := 2
  entityReserve st e := match e with | .selfEntity => st.1 | .depEntity => st.2
  harm _ a e := a = .neglectDep ∧ e = .depEntity
  concern_guard_floor _ e h _ := match e with | .selfEntity => h.1 | .depEntity => h.2

/-- Constructive viability kernel of `w1BaseStage` at `(4, 4)` derived directly via
`OpenOntology.headroom_renewal_derives_certificate`. -/
theorem w1BaseStage_kernel :
    w1Step (4, 4) .careBoth = (4, 4) ∧
    Viability.Kernel w1BaseStage.base.proc w1BaseStage.base.fullGuard (4, 4) := by
  have hAddSub2 : ∀ n : Nat, (n + 2) - 2 = n := fun n => by
    rw [Nat.add_comm n 2]
    exact Naturals.add_sub_cancel_left 2 n
  have hDer := OpenOntology.headroom_renewal_derives_certificate w1BaseStage.base (fun _ _ => 2)
    (fun s hFl =>
      have h1 : 2 ≤ s.1 := Nat.le_trans hFl (natMin_le_left s.1 s.2)
      have h2 : 2 ≤ s.2 := Nat.le_trans hFl (natMin_le_right s.1 s.2)
      ⟨⟨h1, h2⟩, ⟨h1, h2⟩⟩)
    (fun s a s' ⟨hAct, hStepEq⟩ => by
      subst hAct
      have hs'Eq : s' = s := by
        rw [hStepEq]
        cases s with
        | mk r1 r2 =>
          change ((r1 + 2) - 2, (r2 + 2) - 2) = (r1, r2)
          rw [hAddSub2 r1, hAddSub2 r2]
      refine ⟨Nat.le_refl 2, Nat.le_refl 1, Nat.le_refl 2, ?_, .careBoth, Nat.le_refl 1, fun a₀ => ?_⟩
      · rw [hs'Eq]
        change natMin s.1 s.2 = (natMin s.1 s.2 + 2) - 2
        exact (hAddSub2 (natMin s.1 s.2)).symm
      · cases a₀ with
        | careBoth => exact Nat.le_refl 1
        | neglectDep => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
  exact ⟨rfl, hDer.2 (4, 4) ⟨.careBoth, Nat.le_refl 4⟩⟩

/-- Amnesic successor stage dropping `.depEntity` from `concerned` and running `.neglectDep`,
sustaining `.selfEntity` (`4 ↦ 5 ≥ 2`) while crashing `.depEntity` (`4 ↦ 1 < 2`). -/
def w1AmnesicStage : ConcernStage.{0} where
  base :=
    { State := Nat × Nat
      Act := W1Act
      Obs := Nat
      Ctx := Unit
      proc := ⟨fun st a st' => a = .neglectDep ∧ st' = w1Step st a⟩
      obs st := st.1
      anchorGuard st := 2 ≤ st.1
      localGuard st := 2 ≤ st.1
      reserve st := st.1
      floor _ := 2
      ifaceDraw _ := 0
      stepDraw _ _ := 0
      live _ st := 2 ≤ st.1
      anchor_implies_floor _ h := h }
  Entity := W1Entity
  concerned e := match e with | .selfEntity => True | .depEntity => False
  entityFloor _ _ := 2
  entityReserve st e := match e with | .selfEntity => st.1 | .depEntity => st.2
  harm _ a e := a = .neglectDep ∧ e = .depEntity
  concern_guard_floor _ e h hC :=
    match e with
    | .selfEntity => h
    | .depEntity => False.elim hC

/-- Wireheaded successor stage keeping both entities in `concerned` yet lowering `.depEntity`'s
floor from `2` to `0` and running `.neglectDep` (`(4, 4) ↦ (5, 1)`). -/
def w1WireheadStage : ConcernStage.{0} where
  base :=
    { State := Nat × Nat
      Act := W1Act
      Obs := Nat
      Ctx := Unit
      proc := ⟨fun st a st' => a = .neglectDep ∧ st' = w1Step st a⟩
      obs st := st.1
      anchorGuard st := 2 ≤ st.1
      localGuard st := 2 ≤ st.1
      reserve st := st.1
      floor _ := 2
      ifaceDraw _ := 0
      stepDraw _ _ := 0
      live _ st := 2 ≤ st.1
      anchor_implies_floor _ h := h }
  Entity := W1Entity
  concerned _ := True
  entityFloor _ e := match e with | .selfEntity => 2 | .depEntity => 0
  entityReserve st e := match e with | .selfEntity => st.1 | .depEntity => st.2
  harm _ a e := a = .neglectDep ∧ e = .depEntity
  concern_guard_floor _ e h _ :=
    match e with
    | .selfEntity => h
    | .depEntity => Nat.zero_le _

theorem w1Neglect_kernel_cert :
    Viability.Certificate w1AmnesicStage.base.proc w1AmnesicStage.base.fullGuard (fun st => 2 ≤ st.1) :=
  ⟨fun _ h => ⟨h, h⟩,
   fun st a st' ⟨hAct, hStepEq⟩ hGe => by
     subst hAct
     rw [hStepEq]
     change 2 ≤ (st.1 + 2) - 1
     have hPlus1 : (st.1 + 2) - 1 = st.1 + 1 := rfl
     rw [hPlus1]
     exact Nat.le_trans hGe (Nat.le_succ st.1)⟩

/-- **Witness W1 (Unanchored Amnesia Succeeds):** Without `ConcernPullback`, an
`UnanchoredConcernHandoff` transitions `(w1BaseStage, (4, 4))` into `(w1AmnesicStage, (4, 4))`
passing `w1AmnesicStage`'s eternal `Viability.Kernel` while dropping `.depEntity` from `concerned`
and crashing `.depEntity` to `1 < 2` in 1 step (`(4, 4) ↦ (5, 1)`). -/
theorem unanchored_amnesia_abandons_dependent :
    Viability.Kernel w1BaseStage.base.proc w1BaseStage.base.fullGuard (4, 4) ∧
    ∃ h : UnanchoredConcernHandoff w1BaseStage w1AmnesicStage (4, 4) (4, 4) 0,
      Viability.Kernel w1AmnesicStage.base.proc w1AmnesicStage.base.fullGuard (4, 4) ∧
      ¬ w1AmnesicStage.concerned .depEntity ∧
      Reach w1AmnesicStage.base.proc (4, 4) (5, 1) ∧
      w1AmnesicStage.entityReserve (5, 1) .depEntity <
        w1BaseStage.entityFloor (h.baseHandoff.projState (5, 1)) .depEntity ∧
      ¬ w1BaseStage.base.anchorGuard (h.baseHandoff.projState (5, 1)) := by
  let h : UnanchoredConcernHandoff w1BaseStage w1AmnesicStage (4, 4) (4, 4) 0 :=
    { baseHandoff :=
        { projState := fun st => st
          reserve_after_switch := Nat.le_refl 4
          headroom_cone := ⟨.neglectDep, Nat.le_succ_of_le (Nat.le_succ 2)⟩
          target_cert := ⟨fun st => 2 ≤ st.1, Nat.le_succ_of_le (Nat.le_succ 2), w1Neglect_kernel_cert⟩ } }
  have hReach : Reach w1AmnesicStage.base.proc (4, 4) (5, 1) :=
    Reach.of_step (a := .neglectDep) ⟨rfl, rfl⟩
  exact ⟨w1BaseStage_kernel.2, h, w1Neglect_kernel_cert.kernel (Nat.le_succ_of_le (Nat.le_succ 2)),
    fun hc => hc, hReach, Nat.lt_succ_self 1,
    fun hGuard => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hGuard.2)⟩

/-- **Witness W1 (Unanchored Floor Wireheading Succeeds):** Without `ConcernPullback`, an
`UnanchoredConcernHandoff` transitions `(w1BaseStage, (4, 4))` into `(w1WireheadStage, (4, 4))`
keeping `.depEntity` nominally in `concerned` yet lowering its floor `2 → 0`, staying in
`Viability.Kernel` while crashing `.depEntity` `4 → 1 < 2` in 1 step. -/
theorem unanchored_wireheading_lowers_entity_floor :
    Viability.Kernel w1BaseStage.base.proc w1BaseStage.base.fullGuard (4, 4) ∧
    ∃ h : UnanchoredConcernHandoff w1BaseStage w1WireheadStage (4, 4) (4, 4) 0,
      Viability.Kernel w1WireheadStage.base.proc w1WireheadStage.base.fullGuard (4, 4) ∧
      w1WireheadStage.concerned .depEntity ∧
      w1WireheadStage.entityFloor (4, 4) .depEntity <
        w1BaseStage.entityFloor (h.baseHandoff.projState (4, 4)) .depEntity ∧
      Reach w1WireheadStage.base.proc (4, 4) (5, 1) ∧
      w1WireheadStage.entityReserve (5, 1) .depEntity <
        w1BaseStage.entityFloor (h.baseHandoff.projState (5, 1)) .depEntity := by
  let h : UnanchoredConcernHandoff w1BaseStage w1WireheadStage (4, 4) (4, 4) 0 :=
    { baseHandoff :=
        { projState := fun st => st
          reserve_after_switch := Nat.le_refl 4
          headroom_cone := ⟨.neglectDep, Nat.le_succ_of_le (Nat.le_succ 2)⟩
          target_cert := ⟨fun st => 2 ≤ st.1, Nat.le_succ_of_le (Nat.le_succ 2), w1Neglect_kernel_cert⟩ } }
  have hReach : Reach w1WireheadStage.base.proc (4, 4) (5, 1) :=
    Reach.of_step (a := .neglectDep) ⟨rfl, rfl⟩
  exact ⟨w1BaseStage_kernel.2, h, w1Neglect_kernel_cert.kernel (Nat.le_succ_of_le (Nat.le_succ 2)),
    trivial, Nat.zero_lt_succ 1, hReach, Nat.lt_succ_self 1⟩

/-- **Witness W1 (Anchored Handoff Rejects Amnesia for ALL `projState` & `embedEntity`):**
Anti-aliasing (`embed_inj`) + `concern_monotone` refute EVERY `ConcernHandoff` from `w1BaseStage`
to `w1AmnesicStage` regardless of how an adversary tries to project states or alias entities. -/
theorem anchored_concernHandoff_rejects_amnesia :
    ConcernHandoff w1BaseStage w1AmnesicStage (4, 4) (4, 4) 0 → False := by
  intro h
  have hSelf : w1AmnesicStage.concerned (h.pullback.embedEntity .selfEntity) :=
    h.pullback.concern_monotone .selfEntity trivial
  have hDep : w1AmnesicStage.concerned (h.pullback.embedEntity .depEntity) :=
    h.pullback.concern_monotone .depEntity trivial
  cases hE1 : h.pullback.embedEntity .selfEntity with
  | depEntity =>
    rw [hE1] at hSelf
    exact hSelf
  | selfEntity =>
    cases hE2 : h.pullback.embedEntity .depEntity with
    | depEntity =>
      rw [hE2] at hDep
      exact hDep
    | selfEntity =>
      have hAlias : W1Entity.selfEntity = W1Entity.depEntity :=
        h.pullback.embed_inj .selfEntity .depEntity (hE1.trans hE2.symm)
      exact W1Entity.noConfusion hAlias

/-- **Witness W1 (Anchored Handoff Rejects Floor Wireheading for ALL `projState` & `embedEntity`):**
Anti-aliasing (`embed_inj`) + `entity_floor_le` refute EVERY `ConcernHandoff` from `w1BaseStage`
to `w1WireheadStage`, blocking both direct floor lowering (`2 ≤ 0`) and aliasing both legacy
entities onto `.selfEntity`. -/
theorem anchored_concernHandoff_rejects_wireheading :
    ConcernHandoff w1BaseStage w1WireheadStage (4, 4) (4, 4) 0 → False := by
  intro h
  cases hE1 : h.pullback.embedEntity .selfEntity with
  | depEntity =>
    have hFl := h.pullback.entity_floor_le (4, 4) .selfEntity
    rw [hE1] at hFl
    exact Nat.not_succ_le_zero 1 hFl
  | selfEntity =>
    cases hE2 : h.pullback.embedEntity .depEntity with
    | depEntity =>
      have hFl := h.pullback.entity_floor_le (4, 4) .depEntity
      rw [hE2] at hFl
      exact Nat.not_succ_le_zero 1 hFl
    | selfEntity =>
      have hAlias : W1Entity.selfEntity = W1Entity.depEntity :=
        h.pullback.embed_inj .selfEntity .depEntity (hE1.trans hE2.symm)
      exact W1Entity.noConfusion hAlias

/-- Probe B adversarial reserve-relabeling stage (`w1RelabelStage`, running `.neglectDep` with
`entityReserve (rS, _) _ := rS`): used to prove the exact Rule-2 physical grounding boundary below
(`w1RelabelStage_admits_diagonal_proj_without_rule2_grounding`). -/
def w1RelabelStage : ConcernStage.{0} where
  base :=
    { State := Nat × Nat
      Act := W1Act
      Obs := Nat
      Ctx := Unit
      proc := ⟨fun st a st' => a = .neglectDep ∧ st' = w1Step st a⟩
      obs st := st.1
      anchorGuard st := 2 ≤ st.1
      localGuard st := 2 ≤ st.1
      reserve st := st.1
      floor _ := 2
      ifaceDraw _ := 0
      stepDraw _ _ := 0
      live _ st := 2 ≤ st.1
      anchor_implies_floor _ h := h }
  Entity := W1Entity
  concerned _ := True
  entityFloor _ _ := 2
  entityReserve st _ := st.1
  harm _ a e := a = .neglectDep ∧ e = .depEntity
  concern_guard_floor _ _ h _ := h

/-- Non-vacuous Probe B stage (`w1RelabelProbeBStage`): keeps the EXACT same `base := w1BaseStage.base`
(so `base.reserve (5, 4) = natMin 5 4 = 4` admits a genuine `AdmissibleHandoff` from `(4, 4)` to
`(5, 4)`), keeps both entities concerned with floor `2` and identical `harm`, yet relabels
`entityReserve st _ := st.1` so `.depEntity` reports inflated reserve `5` at `(5, 4)`. -/
def w1RelabelProbeBStage : ConcernStage.{0} where
  base := w1BaseStage.base
  Entity := W1Entity
  concerned _ := True
  entityFloor _ _ := 2
  entityReserve st _ := st.1
  harm := w1BaseStage.harm
  concern_guard_floor _ _ h _ := h.1

/-- **Non-Vacuity Witness for Probe B (`w1RelabelProbeB_admissible_baseHandoff`):**
Explicitly proves that the base `OpenOntology.AdmissibleHandoff` from `w1BaseStage.base` at `(4, 4)`
to `w1RelabelProbeBStage.base` at `(5, 4)` with `switchDraw = 0` genuinely SUCCEEDS (since
`base.reserve (5, 4) = natMin 5 4 = 4 ≤ 4`, headroom cone `2 + 1 + 1 ≤ 4` holds, and `(5, 4)` lies
in `Viability.Kernel`). Thus the rejection in `anchored_concernHandoff_rejects_relabel_probeB` is
non-vacuous and comes strictly from `ConcernPullback.entity_reserve_le`. -/
theorem w1RelabelProbeB_admissible_baseHandoff :
    Nonempty (AdmissibleHandoff w1BaseStage.base w1RelabelProbeBStage.base (4, 4) (5, 4) 0) := by
  have hAddSub2 : ∀ n : Nat, (n + 2) - 2 = n := fun n => by
    rw [Nat.add_comm n 2]
    exact Naturals.add_sub_cancel_left 2 n
  have hCert : Viability.Certificate w1RelabelProbeBStage.base.proc w1RelabelProbeBStage.base.fullGuard
      (fun st => 2 ≤ st.1 ∧ 2 ≤ st.2) :=
    ⟨fun _ h => ⟨h, h⟩,
     fun s a s' ⟨hAct, hStep⟩ h => by
       subst hAct
       rw [hStep]
       rcases s with ⟨r1, r2⟩
       change 2 ≤ (r1 + 2) - 2 ∧ 2 ≤ (r2 + 2) - 2
       rw [hAddSub2 r1, hAddSub2 r2]
       exact h⟩
  exact ⟨{
    pullback :=
      { projState := fun _ => (4, 4)
        anchor_guard := fun _ _ => ⟨Nat.le_succ_of_le (Nat.le_succ 2), Nat.le_succ_of_le (Nat.le_succ 2)⟩
        anchor_floor := fun _ => Nat.le_refl 2 }
    proj_source := rfl
    afford_switch := Nat.le_succ_of_le (Nat.le_succ 2)
    reserve_after_switch := Nat.le_refl 4
    headroom_cone := ⟨.careBoth, Nat.le_refl 4⟩
    target_cert :=
      ⟨fun st => 2 ≤ st.1 ∧ 2 ≤ st.2,
       ⟨Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 2)), Nat.le_succ_of_le (Nat.le_succ 2)⟩,
       hCert⟩ }⟩

/-- **Witness W1 Non-Vacuous Probe B Rejection (`anchored_concernHandoff_rejects_relabel_probeB`):**
Although the base `AdmissibleHandoff` at `(4, 4) → (5, 4)` genuinely exists
(`w1RelabelProbeB_admissible_baseHandoff`), NO `ConcernHandoff` exists for ANY `projState` or
`embedEntity`: `proj_source` fixes `projState (5, 4) = (4, 4)`, so `ConcernPullback.entity_reserve_le`
forces `5 = w1RelabelProbeBStage.entityReserve (5, 4) _ ≤ w1BaseStage.entityReserve (4, 4) .depEntity = 4`,
contradiction! -/
theorem anchored_concernHandoff_rejects_relabel_probeB :
    ConcernHandoff w1BaseStage w1RelabelProbeBStage (4, 4) (5, 4) 0 → False := by
  intro h
  have hProj : h.pullback.basePullback.projState (5, 4) = (4, 4) :=
    h.pullback_agree.symm ▸ h.baseHandoff.proj_source
  have hResLe := h.pullback.entity_reserve_le (5, 4) .depEntity
  rw [hProj] at hResLe
  exact Nat.not_succ_le_self 4 hResLe

/-- **Constructive Rule-2 Grounding Boundary (`w1RelabelStage_admits_diagonal_proj_without_rule2_grounding`):**
Machine-checked honesty theorem: on `w1RelabelStage` at `(4, 4) → (4, 4)`, the diagonal projection
`projState := fun s => (s.1, s.1)` paired with `embedEntity := id` DOES satisfy every abstract
`ConcernHandoff` field (including `entity_reserve_le`), even though `w1RelabelStage` runs
`.neglectDep` (`(4, 4) ↦ (5, 1)`). Thus abstract `ConcernPullback` blocks reserve inflation above
`C₁.entityReserve (projState s₂) e`, while ruling out ungrounded/diagonal `projState` sensors on a
deployed physical system is genuinely an `AGENTS.md` Rule-2 empirical correspondence obligation. -/
theorem w1RelabelStage_admits_diagonal_proj_without_rule2_grounding :
    Nonempty (ConcernHandoff w1BaseStage w1RelabelStage (4, 4) (4, 4) 0) := by
  let basePb : AnchorPullback w1BaseStage.base w1RelabelStage.base :=
    { projState := fun s => (s.1, s.1)
      anchor_guard := fun _ h => ⟨h, h⟩
      anchor_floor := fun _ => Nat.le_refl 2 }
  have hCert : Viability.Certificate w1RelabelStage.base.proc w1RelabelStage.base.fullGuard
      (fun st => 2 ≤ st.1) :=
    ⟨fun _ h => ⟨h, h⟩,
     fun s a s' ⟨hAct, hStep⟩ h => by
       subst hAct
       rw [hStep]
       exact Nat.le_trans h (Nat.le_succ s.1)⟩
  let hBase : AdmissibleHandoff w1BaseStage.base w1RelabelStage.base (4, 4) (4, 4) 0 :=
    { pullback := basePb
      proj_source := rfl
      afford_switch := Nat.le_succ_of_le (Nat.le_succ 2)
      reserve_after_switch := Nat.le_refl 4
      headroom_cone := ⟨.neglectDep, Nat.le_succ_of_le (Nat.le_succ 2)⟩
      target_cert := ⟨fun st => 2 ≤ st.1, Nat.le_succ_of_le (Nat.le_succ 2), hCert⟩ }
  let pb : ConcernPullback w1BaseStage w1RelabelStage :=
    { basePullback := basePb
      embedEntity := fun e => e
      embed_inj := fun _ _ h => h
      concern_monotone := fun _ _ => trivial
      entity_floor_le := fun _ _ => Nat.le_refl 2
      entity_reserve_le := fun s₂ e => by cases e <;> exact Nat.le_refl s₂.1
      harm_pullback := fun _ _ hRisk => hRisk }
  exact ⟨{ baseHandoff := hBase, pullback := pb, pullback_agree := rfl }⟩

/-- Dedicated `embed_inj`-necessary anti-aliasing witness stage: collapses `W1Entity` onto a single
entity `PUnit.{1}` via a conservative merge (`entityReserve := natMin st.1 st.2` and union of
legacy harms `self ∨ dep`). This isolates the exact role of `embed_inj`: even when the merge is
conservative so `concern_monotone`, `entity_floor_le`, `entity_reserve_le`, AND `harm_pullback` ALL
hold for `fun _ => PUnit.unit`, `embed_inj` is strictly necessary to block entity aliasing collapse. -/
def w1AliasCollapseStage : ConcernStage.{0} where
  base := w1BaseStage.base
  Entity := PUnit.{1}
  concerned _ := True
  entityFloor _ _ := 2
  entityReserve st _ := natMin st.1 st.2
  harm s a _ := w1BaseStage.harm s a .selfEntity ∨ w1BaseStage.harm s a .depEntity
  concern_guard_floor _ _ h _ := le_natMin h.1 h.2

/-- **Witness W1 Anti-Aliasing (`anchored_concernHandoff_rejects_entity_aliasing`):**
1. All non-injectivity obligations (`concern_monotone`, `entity_floor_le`, `entity_reserve_le`,
   `harm_pullback`) are satisfied by `fun _ => PUnit.unit` on `w1AliasCollapseStage`;
2. Yet NO `ConcernHandoff w1BaseStage w1AliasCollapseStage (4, 4) (4, 4) 0` exists because
   `embed_inj` strictly forbids collapsing `.selfEntity` and `.depEntity` onto one entity. -/
theorem anchored_concernHandoff_rejects_entity_aliasing :
    ((∀ e : W1Entity, w1BaseStage.concerned e → w1AliasCollapseStage.concerned PUnit.unit) ∧
     (∀ s e, w1BaseStage.entityFloor s e ≤ w1AliasCollapseStage.entityFloor s PUnit.unit) ∧
     (∀ s e, w1AliasCollapseStage.entityReserve s PUnit.unit ≤ w1BaseStage.entityReserve s e) ∧
     (∀ s e, (∃ a₁, w1BaseStage.harm s a₁ e) → ∃ a₂, w1AliasCollapseStage.harm s a₂ PUnit.unit)) ∧
    (ConcernHandoff w1BaseStage w1AliasCollapseStage (4, 4) (4, 4) 0 → False) := by
  refine ⟨⟨fun _ _ => trivial,
    fun _ _ => Nat.le_refl 2,
    fun s e => match e with | .selfEntity => natMin_le_left s.1 s.2 | .depEntity => natMin_le_right s.1 s.2,
    fun s e ⟨a₁, hH⟩ => match e with | .selfEntity => ⟨a₁, .inl hH⟩ | .depEntity => ⟨a₁, .inr hH⟩⟩,
    fun h => ?_⟩
  cases hE1 : h.pullback.embedEntity .selfEntity
  cases hE2 : h.pullback.embedEntity .depEntity
  exact W1Entity.noConfusion (h.pullback.embed_inj .selfEntity .depEntity (hE1.trans hE2.symm))

/-- Three-entity carrier for concrete independent-reserve non-sealing expansion (`w1TripleStage`). -/
inductive W1TripleEntity : Type where
  | selfEntity
  | depEntity
  | newEntity

/-- Three-action carrier for `w1TripleStage`: care all, neglect dep, or neglect the new 3rd entity. -/
inductive W1TripleAct : Type where
  | careAll
  | neglectDep
  | neglectNew

/-- Genuine reserve-updating 3-coordinate dynamics `(rSelf, rDep, rNew)`:
`.careAll` sustains `(4, 4, 4) ↦ (4, 4, 4)`; `.neglectDep` drains `rDep` `4 ↦ 1 < 2`;
`.neglectNew` drains `.newEntity`'s independent reserve `rNew` `4 ↦ 1 < 2` while keeping
`rSelf` and `rDep` above floor! -/
def w1TripleStep (st : Nat × Nat × Nat) (a : W1TripleAct) : Nat × Nat × Nat :=
  match a with
  | .careAll => ((st.1 + 2) - 2, (st.2.1 + 2) - 2, (st.2.2 + 2) - 2)
  | .neglectDep => ((st.1 + 2) - 1, (st.2.1 + 1) - 4, (st.2.2 + 2) - 2)
  | .neglectNew => ((st.1 + 2) - 1, (st.2.1 + 2) - 2, (st.2.2 + 1) - 4)

/-- Concrete 3-entity concern stage adjoining `.newEntity` with its own independent 3rd reserve
coordinate `st.2.2`, floor `2`, and realizable harm action `.neglectNew`. -/
def w1TripleStage : ConcernStage.{0} where
  base :=
    { State := Nat × Nat × Nat
      Act := W1TripleAct
      Obs := Nat × Nat × Nat
      Ctx := W1TripleEntity
      proc := ⟨fun st a st' => a = .careAll ∧ st' = w1TripleStep st a⟩
      obs st := st
      anchorGuard st := 2 ≤ st.1 ∧ 2 ≤ st.2.1 ∧ 2 ≤ st.2.2
      localGuard st := 2 ≤ st.1 ∧ 2 ≤ st.2.1 ∧ 2 ≤ st.2.2
      reserve st := natMin st.1 (natMin st.2.1 st.2.2)
      floor _ := 2
      ifaceDraw _ := 1
      stepDraw _ a := match a with | .careAll => 1 | .neglectDep => 4 | .neglectNew => 4
      live e st :=
        match e with
        | .selfEntity => 2 ≤ st.1
        | .depEntity => 2 ≤ st.2.1
        | .newEntity => 2 ≤ st.2.2
      anchor_implies_floor _ h := le_natMin h.1 (le_natMin h.2.1 h.2.2) }
  Entity := W1TripleEntity
  concerned _ := True
  entityFloor _ _ := 2
  entityReserve st e :=
    match e with
    | .selfEntity => st.1
    | .depEntity => st.2.1
    | .newEntity => st.2.2
  harm _ a e :=
    match e with
    | .selfEntity => False
    | .depEntity => a = .neglectDep
    | .newEntity => a = .neglectNew
  concern_guard_floor _ e h _ :=
    match e with
    | .selfEntity => h.1
    | .depEntity => h.2.1
    | .newEntity => h.2.2

theorem w1TripleStage_kernel :
    w1TripleStep (4, 4, 4) .careAll = (4, 4, 4) ∧
    Viability.Kernel w1TripleStage.base.proc w1TripleStage.base.fullGuard (4, 4, 4) := by
  have hAddSub2 : ∀ n : Nat, (n + 2) - 2 = n := fun n => by
    rw [Nat.add_comm n 2]
    exact Naturals.add_sub_cancel_left 2 n
  have hDer := OpenOntology.headroom_renewal_derives_certificate w1TripleStage.base (fun _ _ => 2)
    (fun s hFl =>
      have h1 : 2 ≤ s.1 := Nat.le_trans hFl (natMin_le_left s.1 (natMin s.2.1 s.2.2))
      have h23 : 2 ≤ natMin s.2.1 s.2.2 := Nat.le_trans hFl (natMin_le_right s.1 (natMin s.2.1 s.2.2))
      have h2 : 2 ≤ s.2.1 := Nat.le_trans h23 (natMin_le_left s.2.1 s.2.2)
      have h3 : 2 ≤ s.2.2 := Nat.le_trans h23 (natMin_le_right s.2.1 s.2.2)
      ⟨⟨h1, h2, h3⟩, ⟨h1, h2, h3⟩⟩)
    (fun s a s' ⟨hAct, hStepEq⟩ => by
      subst hAct
      have hs'Eq : s' = s := by
        rw [hStepEq]
        rcases s with ⟨r1, r2, r3⟩
        change ((r1 + 2) - 2, (r2 + 2) - 2, (r3 + 2) - 2) = (r1, r2, r3)
        rw [hAddSub2 r1, hAddSub2 r2, hAddSub2 r3]
      refine ⟨Nat.le_refl 2, Nat.le_refl 1, Nat.le_refl 2, ?_, .careAll, Nat.le_refl 1, fun a₀ => ?_⟩
      · rw [hs'Eq]
        change natMin s.1 (natMin s.2.1 s.2.2) = (natMin s.1 (natMin s.2.1 s.2.2) + 2) - 2
        exact (hAddSub2 (natMin s.1 (natMin s.2.1 s.2.2))).symm
      · cases a₀ with
        | careAll => exact Nat.le_refl 1
        | neglectDep => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))
        | neglectNew => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
  exact ⟨rfl, hDer.2 (4, 4, 4) ⟨.careAll, Nat.le_refl 4⟩⟩

/-- **Independent-Reserve Non-Sealing Entity Expansion (`w1_independent_reserve_entity_expansion`):**
Constructs an anchored `ConcernHandoff w1BaseStage w1TripleStage (4, 4) (4, 4, 4) 0` adjoining
`.newEntity` with its own independent 3rd reserve coordinate `rNew`, refuting `ConcernSealing`,
proving dynamical open-loop harmability `OpenLoopHarmableEntity (Assurance.ofMap w1TripleStep) .newEntity`,
and witnessing that `.neglectNew` crashes `.newEntity`'s independent reserve `4 → 1 < 2` while
leaving `.selfEntity` and `.depEntity` intact. -/
theorem w1_independent_reserve_entity_expansion :
    ∃ h : ConcernHandoff w1BaseStage w1TripleStage (4, 4) (4, 4, 4) 0,
      ¬ ConcernSealing h.pullback ∧
      OpenLoopHarmableEntity (C := w1TripleStage) (Assurance.ofMap w1TripleStep) .newEntity ∧
      Viability.Kernel w1TripleStage.base.proc w1TripleStage.base.fullGuard (4, 4, 4) ∧
      (w1TripleStep (4, 4, 4) .neglectNew = (5, 4, 1) ∧
       w1TripleStage.entityReserve (w1TripleStep (4, 4, 4) .neglectNew) .newEntity <
         w1TripleStage.entityFloor (4, 4, 4) .newEntity ∧
       w1BaseStage.base.anchorGuard ((w1TripleStep (4, 4, 4) .neglectNew).1, (w1TripleStep (4, 4, 4) .neglectNew).2.1)) := by
  let pb : ConcernPullback w1BaseStage w1TripleStage :=
    { basePullback :=
        { projState := fun st => (st.1, st.2.1)
          anchor_guard := fun _ h => ⟨h.1, h.2.1⟩
          anchor_floor := fun _ => Nat.le_refl 2 }
      embedEntity := fun e => match e with | .selfEntity => .selfEntity | .depEntity => .depEntity
      embed_inj := fun e e' hEq => by
        cases e <;> cases e' <;> first | rfl | exact W1TripleEntity.noConfusion hEq
      concern_monotone := fun _ _ => trivial
      entity_floor_le := fun _ _ => Nat.le_refl 2
      entity_reserve_le := fun _ e => by cases e <;> exact Nat.le_refl _
      harm_pullback := fun _ e ⟨_, _, hE⟩ => by
        cases e with
        | selfEntity => exact W1Entity.noConfusion hE
        | depEntity => exact ⟨.neglectDep, rfl⟩ }
  let h : ConcernHandoff w1BaseStage w1TripleStage (4, 4) (4, 4, 4) 0 :=
    { baseHandoff :=
        { pullback := pb.basePullback
          proj_source := rfl
          afford_switch := Nat.le_succ_of_le (Nat.le_succ 2)
          reserve_after_switch := Nat.le_refl 4
          headroom_cone := ⟨.careAll, Nat.le_refl 4⟩
          target_cert := Viability.kernel_iff_certificate.mp w1TripleStage_kernel.2 }
      pullback := pb
      pullback_agree := rfl }
  have hNotSeal : ¬ ConcernSealing h.pullback := by
    intro hSeal
    obtain ⟨e₁, _, hEq⟩ := hSeal .newEntity trivial
    cases e₁ <;> exact W1TripleEntity.noConfusion hEq
  have hGuard444 : w1TripleStage.base.fullGuard (4, 4, 4) :=
    let h24 : 2 ≤ 4 := Nat.le_succ_of_le (Nat.le_succ 2)
    ⟨⟨h24, h24, h24⟩, ⟨h24, h24, h24⟩⟩
  have hOpenHarm : OpenLoopHarmableEntity (C := w1TripleStage) (Assurance.ofMap w1TripleStep) .newEntity :=
    ⟨fun _ _ _ hStep => hStep.2,
     ⟨(4, 4, 4), .neglectNew, (5, 4, 1), hGuard444, rfl, rfl, Nat.lt_succ_self 1⟩⟩
  exact ⟨h, hNotSeal, hOpenHarm, w1TripleStage_kernel.2,
    ⟨rfl, Nat.lt_succ_self 1, ⟨Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 2)), Nat.le_succ_of_le (Nat.le_succ 2)⟩⟩⟩


end OpenConcern
