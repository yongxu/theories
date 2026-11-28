import OpenOntology.Core
import Becoming.EvaluativeIndependence
import Becoming.EndogenousOrder
import Becoming.DownstreamConcernAndMediatedReturn
import Becoming.ScopeDynamics
import GenerativeViability.LoveField

/-!
# Open-Ontology Endogenous Concern-Order Emergence (`ConcernEmergence.Core`)

AI-written (Deep-Water Track B `#26 ConcernEmergence`, 28 November 2026). Pure `0`-authored-axiom `L1`
core compiled from Lean's prelude and frozen `Becoming.*`, `OpenOntology.Core`, and
`GenerativeViability.LoveField` (`0` Mathlib, `0` authored axioms across every authored declaration —
compiler-generated `*.injEq` helpers on `propext` are audited separately and never used inside
authored proofs — `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`, `0` `sorry`, `0` `admit`,
`0` `native_decide`, `0` warnings, `0` market-word declaration names).

Implements unindexed open-ontology concern-order emergence across six parts:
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
3. **Cross-Regime Synthesis Joins (Endogenous Widening Phase Transitions, Greedy Multi-Entity
   Barriers, & Hard One-Way Downstream `not_entails` Wall across their respective upstream specs):**
   - `endogenous_concern_widening_phase_transition`
   - `greedy_multi_entity_concern_barrier`
   - `hard_one_way_downstream_not_entails_wall`
4. **Open-Chain Non-Sealing Moral Circle (with `NonConstantHarmPredicate`) & Infinite Diagonal Escape:**
   `adjoinConcernStage`, `open_concern_universal_non_sealing`,
   `reserve_coupled_circle_expansion_handoff`, `concernTowerStage`, `concernTowerChain`,
   `concern_tower_exceeds_every_fixed_circle`, `concern_diagonal_escapes_fixed_live_context`.
5. **`ScopeLadder` Rung Escalation (`1 → 2 → 4 → 5` across the `0/1/2/3/4/5` lattice, with genuine
   open-loop drain process `ladderOpenProc`):**
   `ladderConcernStage` over `EvaluativeIndependence.LadderFormation` (reserve-coupled `(rA, rS, rD)`),
   `scope_ladder_concern_escalation` joining `EvaluativeIndependence.{scope_ladder_strict_separations,
   affected_strictly_weaker_yet_counts_every_dependent}` with `OpenConcernChain` escalating
   `1 → 2 → 4 → 5` (`¬ ConcernSealing` at every rung jump, open-loop `false` step draining below
   Rung 4/5 floor while closed-loop `true` stays in `Viability.Kernel`).
6. **Inhabited L1 Law & Universal 4-Dimension Evaluative Firewall:**
   `ConcernEmergenceWitness`, `GenuineConcernEmergenceLaw`, `canonicalConcernWitness`,
   `genuineConcernEmergenceLaw_inhabited`, `ConcernTowerLaw`, `concernTowerLaw_holds`,
   `concernEmergence_evaluative_firewall`.

What is not shown: whether any empirical system meets anchor pullback, headroom cones, or
mediated-return hypotheses (`AGENTS.md` Rule 2). No ethical premise or ranking is entailed.
-/

namespace ConcernEmergence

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

/-! ## Part 3: Cross-Regime Synthesis Joins (Widening Transitions, Greedy Barriers, & Hard One-Way Wall) -/

/-- **Cross-Regime Synthesis Join — Endogenous Concern-Widening Phase Transitions
(`endogenous_concern_widening_phase_transition`):**
Cross-regime synthesis join collecting eight upstream widening/cutoff theorems across their
respective regime specifications (mediated latency specs `S_ok`, `S_late`; chain-template specs
`C_full`, `C_tie`, `C_weak`; online updater `U`; and mode-switch parameters `preDraw..mMode`),
without claiming a single shared trajectory across those distinct regime specs. -/
theorem endogenous_concern_widening_phase_transition
    {S' Dist X : Type}
    (S_ok S_late : DownstreamConcernAndMediatedReturn.MediatedChainSpec)
    (hOk : DownstreamConcernAndMediatedReturn.mediatedLatency S_ok + 1 ≤ 2 * S_ok.reserve)
    (M : CausalConeDownstream.AdaptiveMech S' (Option Bool) Bool Dist) (δ : Nat → Dist)
    (hLate : 2 * S_late.reserve + 1 ≤ DownstreamConcernAndMediatedReturn.mediatedLatency S_late + 1)
    (C_full C_tie C_weak : DownstreamConcernAndMediatedReturn.ChainTemplateSpec)
    (hTie : DownstreamConcernAndMediatedReturn.prefixSum C_tie.upkeep (C_tie.edges + 1) = C_tie.evidence)
    (kWeak : Nat) (hkWeak : kWeak < C_weak.edges)
    (hWeak : DownstreamConcernAndMediatedReturn.prefixSum C_weak.upkeep (C_weak.edges + 1) ≥
      DownstreamConcernAndMediatedReturn.prefixSum C_weak.upkeep (kWeak + 1) + C_weak.coUsage kWeak)
    (U : EndogenousOrder.OrderUpdater X) (feedback : Nat → X → Bool) {B K T : Nat}
    (ownBase : ∀ x, x ∈ U.items → U.own x = true → U.base x ≤ B)
    (offBase : ∀ y, y ∈ U.items → U.own y = false → U.base y ≤ U.initPos y)
    (probed : ∀ x, x ∈ U.items → U.own x = true → K ≤ EndogenousOrder.hitCount feedback T x)
    (enough : B < K * U.stepGain)
    (preDraw coopDraw maxLagN initLag envCap x_crit warnLevel x₀ : Nat)
    (coop_le_pre : coopDraw ≤ preDraw)
    (init_in : 0 < initLag ∧ initLag ≤ maxLagN)
    (propose : (p : Σ m, EndogenousOrder.ScopeS m) →
      EndogenousOrder.ScopeObs p.1 × Bool → EndogenousOrder.ScopeDist p.1 →
      Σ m', EndogenousOrder.ScopeS m')
    (G : Nat → Nat) (G_rises : ∀ a b, a ≤ b → G a ≤ G b)
    (post_viable : x_crit ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole (fun _ e => G (e ()))
        (fun _ => coopDraw + envCap) (fun _ => x_crit) ())
    (warn_margin : x_crit + (maxLagN + 1) * (preDraw + envCap) ≤ warnLevel)
    (init_margin : x_crit + initLag * (preDraw + envCap) ≤ x₀)
    (mMode : EndogenousOrder.ScopeMode) :
    (let K_ok := DownstreamConcernAndMediatedReturn.mediatedLatency S_ok
     let L_ok := S_ok.hops + 1
     let U_ok := DownstreamConcernAndMediatedReturn.mediatedUpdater L_ok (fun i => Nat.blt i L_ok)
     ((∀ t, 1 ≤ (CausalConeDownstream.coneOrbit (CausalConeDownstream.delayedSignalExt K_ok true)
         (CausalConeDownstream.hedgeLatchMech S_ok.reserve) (fun _ => ()) 0 (S_ok.reserve + 1) t).d) ∧
      (∀ t, 1 ≤ (CausalConeDownstream.coneOrbit (CausalConeDownstream.delayedSignalExt K_ok false)
         (CausalConeDownstream.hedgeLatchMech S_ok.reserve) (fun _ => ()) 0 (S_ok.reserve + 1) t).d)) ∧
     (Weighting.IncreasingInOwn U_ok.items U_ok.own
         (U_ok.ranksAt (DownstreamConcernAndMediatedReturn.mediatedFeedback K_ok) (K_ok + 2)) ∧
       U_ok.ranksAt (DownstreamConcernAndMediatedReturn.mediatedFeedback K_ok) (K_ok + 2)
         (DownstreamConcernAndMediatedReturn.safeChainCourse L_ok)
         (DownstreamConcernAndMediatedReturn.fullChainCourse L_ok))) ∧
    (¬ ((∀ t, 1 ≤ (CausalConeDownstream.coneOrbit
            (CausalConeDownstream.delayedSignalExt (DownstreamConcernAndMediatedReturn.mediatedLatency S_late) true)
            M δ 0 (S_late.reserve + 1) t).d) ∧
        (∀ t, 1 ≤ (CausalConeDownstream.coneOrbit
            (CausalConeDownstream.delayedSignalExt (DownstreamConcernAndMediatedReturn.mediatedLatency S_late) false)
            M δ 0 (S_late.reserve + 1) t).d))) ∧
    (((DownstreamConcernAndMediatedReturn.prefixSum C_full.upkeep (C_full.edges + 1) < C_full.evidence ∧
       ∀ k, k < C_full.edges →
         DownstreamConcernAndMediatedReturn.prefixSum C_full.upkeep (C_full.edges + 1) <
           DownstreamConcernAndMediatedReturn.prefixSum C_full.upkeep (k + 1) + C_full.coUsage k) ↔
      (∀ b : Nat → Bool, (∃ i, i ≤ C_full.edges ∧ b i = false) →
        DownstreamConcernAndMediatedReturn.tieLt C_full
          (DownstreamConcernAndMediatedReturn.prefixMask (C_full.edges + 1)) b)) ∧
     DownstreamConcernAndMediatedReturn.tieLt C_tie
       (DownstreamConcernAndMediatedReturn.prefixMask 0)
       (DownstreamConcernAndMediatedReturn.prefixMask (C_tie.edges + 1)) ∧
     DownstreamConcernAndMediatedReturn.tieLt C_weak
       (DownstreamConcernAndMediatedReturn.prefixMask (kWeak + 1))
       (DownstreamConcernAndMediatedReturn.prefixMask (C_weak.edges + 1))) ∧
    (∀ t, T ≤ t → Weighting.IncreasingInOwn U.items U.own (U.ranksAt feedback t)) ∧
    Viability.Kernel
      (PolyComposition.polyClosedProcess
        (PolyComposition.anchoredSelfModComponent
          (EndogenousOrder.scopeBase preDraw coopDraw maxLagN coop_le_pre)
          (EndogenousOrder.scopeAdmitDec maxLagN) EndogenousOrder.scopeFallback propose)
        EndogenousOrder.scopeRoute
        (PolyComposition.anchoredSelfModContract
          (EndogenousOrder.scopeBase preDraw coopDraw maxLagN coop_le_pre)
          (init := ⟨.narrowUnmonitored, initLag⟩) ⟨init_in⟩
          (EndogenousOrder.scopeAdmitDec maxLagN) EndogenousOrder.scopeFallback
          (EndogenousOrder.scopeAdmit_sound preDraw coopDraw maxLagN coop_le_pre) propose)
        (EndogenousOrder.scopeObs warnLevel) EndogenousOrder.scopeChannel
        (fun _ e => G (e ())) (fun _ _ => envCap) (fun _ => True))
      (PolyComposition.polyClosedGuard
        (PolyComposition.anchoredSelfModComponent
          (EndogenousOrder.scopeBase preDraw coopDraw maxLagN coop_le_pre)
          (EndogenousOrder.scopeAdmitDec maxLagN) EndogenousOrder.scopeFallback propose)
        (PolyComposition.anchoredSelfModContract
          (EndogenousOrder.scopeBase preDraw coopDraw maxLagN coop_le_pre)
          (init := ⟨.narrowUnmonitored, initLag⟩) ⟨init_in⟩
          (EndogenousOrder.scopeAdmitDec maxLagN) EndogenousOrder.scopeFallback
          (EndogenousOrder.scopeAdmit_sound preDraw coopDraw maxLagN coop_le_pre) propose)
        (fun _ => x_crit))
      (fun _ => x₀, ⟨.narrowUnmonitored, initLag⟩) ∧
    Nonempty (PolyComposition.ModeRefines
      (EndogenousOrder.scopeBase preDraw coopDraw maxLagN coop_le_pre)
      EndogenousOrder.scopeRoute (EndogenousOrder.scopeObs warnLevel) (fun _ => warnLevel)
      .narrowUnmonitored mMode) :=
  ⟨DownstreamConcernAndMediatedReturn.mediated_chain_viable_of_le_two_h S_ok hOk,
   DownstreamConcernAndMediatedReturn.mediated_chain_impossible_of_gt_two_h S_late M δ hLate,
   ⟨DownstreamConcernAndMediatedReturn.full_chain_strictly_best_iff C_full,
    DownstreamConcernAndMediatedReturn.tie_at_threshold_prefers_shorter C_tie hTie,
    DownstreamConcernAndMediatedReturn.weak_link_truncates_before_terminal C_weak kWeak hkWeak hWeak⟩,
   EndogenousOrder.adaptive_order_converges_increasingInOwn U feedback ownBase offBase probed enough,
   EndogenousOrder.timely_modeSwitch_viability_kernel preDraw coopDraw maxLagN initLag envCap x_crit
     warnLevel x₀ coop_le_pre init_in propose G G_rises post_viable warn_margin init_margin,
   ⟨EndogenousOrder.wide_modeRefines_narrow preDraw coopDraw maxLagN warnLevel coop_le_pre mMode⟩⟩

/-- **Cross-Regime Synthesis Join — Greedy Multi-Entity Concern Barriers
(`greedy_multi_entity_concern_barrier`):**
Cross-regime synthesis join collecting four upstream L1 barriers across their respective regime
specifications (without claiming a single common trajectory across all four):
1. Single-site greedy coordination trap (`single_site_greedy_trap_witness`: `E(00)=4 < E(10)=7, E(01)=11`
   yet joint widening `E(11)=2 < 4`);
2. Off-support online learner reversal (`online_weight_learner_reverses_off_support`);
3. Anti-martyrdom over-giving collapse (`martyrdom_overgiving_crashes_giver_and_dependent`);
4. Solo carer deficit impossibility vs. `m`-carer coalition load-sharing rescue
   (`solo_carer_deficit_impossibility_and_coalition_rescue`). -/
theorem greedy_multi_entity_concern_barrier
    {X : Type} (U : EndogenousOrder.OrderUpdater X) (feedback : Nat → X → Bool) {B K T : Nat}
    (probe : X → Bool)
    (ownBase : ∀ x, x ∈ U.items → U.own x = true → probe x = true → U.base x ≤ B)
    (offBase : ∀ y, y ∈ U.items → U.own y = false → probe y = true → U.base y ≤ U.initPos y)
    (probed : ∀ x, x ∈ U.items → U.own x = true → probe x = true →
      K ≤ EndogenousOrder.hitCount feedback T x)
    (enough : B < K * U.stepGain)
    {u : X} (neverU : ∀ s, s < T → feedback s u = false)
    (belowBase : U.initPos u < U.base u)
    {a b : X → Bool} (byU : Weighting.WidensBy U.items u a b)
    (pMart : GenerativeViability.CarePairParams)
    (hFloorA : 0 < pMart.floorA) (hFloorB : 0 < pMart.floorB)
    (hInitA : pMart.floorA ≤ pMart.resA0) (hSoloA : pMart.drawA ≤ pMart.renewA)
    (hOvergive : pMart.renewA < pMart.drawA + pMart.give)
    (hDeficitB : pMart.renewB < pMart.drawB)
    (floorA resA0 renewA drawA floorB resB0 renewB drawB m : Nat)
    (hCInitA : floorA ≤ resA0) (hCInitB : floorB ≤ resB0)
    (hCSoloA : drawA ≤ renewA) (hCDefB : renewB ≤ drawB)
    (hSoloShort : renewA - drawA < drawB - renewB)
    (hCoalitionCovers : drawB - renewB ≤ m * (renewA - drawA)) :
    (DownstreamConcernAndMediatedReturn.energy DownstreamConcernAndMediatedReturn.greedyTrapSpec
        DownstreamConcernAndMediatedReturn.mask00 = 4 ∧
     DownstreamConcernAndMediatedReturn.energy DownstreamConcernAndMediatedReturn.greedyTrapSpec
        DownstreamConcernAndMediatedReturn.mask10 = 7 ∧
     DownstreamConcernAndMediatedReturn.energy DownstreamConcernAndMediatedReturn.greedyTrapSpec
        DownstreamConcernAndMediatedReturn.mask01 = 11 ∧
     DownstreamConcernAndMediatedReturn.energy DownstreamConcernAndMediatedReturn.greedyTrapSpec
        DownstreamConcernAndMediatedReturn.mask11 = 2 ∧
     DownstreamConcernAndMediatedReturn.energy DownstreamConcernAndMediatedReturn.greedyTrapSpec
        DownstreamConcernAndMediatedReturn.mask00 <
      DownstreamConcernAndMediatedReturn.energy DownstreamConcernAndMediatedReturn.greedyTrapSpec
        DownstreamConcernAndMediatedReturn.mask10 ∧
     DownstreamConcernAndMediatedReturn.energy DownstreamConcernAndMediatedReturn.greedyTrapSpec
        DownstreamConcernAndMediatedReturn.mask00 <
      DownstreamConcernAndMediatedReturn.energy DownstreamConcernAndMediatedReturn.greedyTrapSpec
        DownstreamConcernAndMediatedReturn.mask01 ∧
     DownstreamConcernAndMediatedReturn.energy DownstreamConcernAndMediatedReturn.greedyTrapSpec
        DownstreamConcernAndMediatedReturn.mask11 <
      DownstreamConcernAndMediatedReturn.energy DownstreamConcernAndMediatedReturn.greedyTrapSpec
        DownstreamConcernAndMediatedReturn.mask00) ∧
    (Weighting.IncreasingInOwnOn (fun c d => ∀ z, z ∈ U.items → probe z = false → c z = d z)
        U.items U.own (U.ranksAt feedback T) ∧
      U.ranksAt feedback T a b ∧
      ¬ U.ranksAt feedback T b a ∧
      (U.own u = true → ¬ Weighting.IncreasingInOwn U.items U.own (U.ranksAt feedback T))) ∧
    (Viability.Kernel (GenerativeViability.SharedPoolProcess (fun r => (r + pMart.renewA) - pMart.drawA))
        (fun r => pMart.floorA ≤ r) pMart.resA0 ∧
     ∃ tA : Nat,
       tA ≤ (pMart.resA0 - pMart.floorA) / ((pMart.drawA + pMart.give) - pMart.renewA) + 1 ∧
       (GenerativeViability.martyrdomOrbit pMart tA).exhausted = true ∧
       (GenerativeViability.martyrdomOrbit pMart tA).rA < pMart.floorA ∧
       ∃ uT : Nat,
         uT ≤ ((GenerativeViability.martyrdomOrbit pMart tA).rB - pMart.floorB) /
           (pMart.drawB - pMart.renewB) + 1 ∧
         (GenerativeViability.martyrdomOrbit pMart (tA + uT)).rB < pMart.floorB) ∧
    ((∀ period give : Nat, 0 < period →
       ¬ (period * (drawB - renewB) ≤ give ∧ give ≤ period * (renewA - drawA))) ∧
     Viability.Kernel (GenerativeViability.SharedPoolProcess (fun r => (r + renewA) - (drawA + (renewA - drawA))))
       (fun r => floorA ≤ r) resA0 ∧
     Viability.Kernel (GenerativeViability.SharedPoolProcess (fun r => (r + renewB + m * (renewA - drawA)) - drawB))
       (fun r => floorB ≤ r) resB0) :=
  ⟨DownstreamConcernAndMediatedReturn.single_site_greedy_trap_witness,
   EndogenousOrder.online_weight_learner_reverses_off_support U feedback probe ownBase offBase
     probed enough neverU belowBase byU,
   GenerativeViability.martyrdom_overgiving_crashes_giver_and_dependent pMart hFloorA hFloorB
     hInitA hSoloA hOvergive hDeficitB,
   GenerativeViability.solo_carer_deficit_impossibility_and_coalition_rescue floorA resA0 renewA
     drawA floorB resB0 renewB drawB m hCInitA hCInitB hCSoloA hCDefB hSoloShort hCoalitionCovers⟩

/-- **Cross-Regime Synthesis Join — Hard One-Way Downstream `not_entails` Wall
(`hard_one_way_downstream_not_entails_wall`):**
Cross-regime synthesis join collecting all five downstream non-entailment and conditional-bridge
theorems of `Becoming.DownstreamConcernAndMediatedReturn` across their respective regime specs
(without claiming a single common trajectory across all five):
1. True one-way drain indifference (`true_one_way_drain_indifference`);
2. Reversed-efficacy twin non-entailment (`reversed_efficacy_twin_not_entails`);
3. Tripartite epistemic + self-concern non-entailment (`tripartite_epistemic_plus_selfConcern_not_entails_unrestricted`);
4. Conditional ethical bridge (`conditional_bridge_unrestricted_lifts_cFull_above_cSafe`);
5. Conditional dynamical bridge (`conditional_bridge_coupled_feedback_lifts_cFull_above_cSafe`). -/
theorem hard_one_way_downstream_not_entails_wall {Pos F : Type} (p : Pos) (f : F) (θ : Bool)
    (S : DownstreamConcernAndMediatedReturn.MediatedChainSpec)
    (U_drain : EndogenousOrder.OrderUpdater Nat) (fb_drain : Nat → Nat → Bool)
    (hItemsDrain : U_drain.items = DownstreamConcernAndMediatedReturn.natRange (S.hops + 1))
    (hNever : ∀ t, fb_drain t S.hops = false) (hInit0 : U_drain.initPos S.hops = 0)
    (U_eth : EndogenousOrder.OrderUpdater EndogenousEmergence.EmergenceItem)
    (fb_eth : Nat → EndogenousEmergence.EmergenceItem → Bool) (t_eth : Nat)
    {rel : EndogenousEmergence.EmergenceItem → EndogenousEmergence.EmergenceItem → Prop}
    {center : Pos → EndogenousEmergence.EmergenceItem}
    {own : EndogenousEmergence.EmergenceItem → Bool}
    (hOwn : Weighting.IncreasingInOwn EndogenousEmergence.emergenceItems own (U_eth.ranksAt fb_eth t_eth))
    (hUnr : Unrestricted (selfAscribed (ownClosure rel) center))
    (hMarks : ∀ x, WithinClosure rel (center p) x → own x = true)
    (U_fb : EndogenousOrder.OrderUpdater EndogenousEmergence.EmergenceItem)
    (fb_coup : Nat → EndogenousEmergence.EmergenceItem → Bool) (t_fb s_fb : Nat)
    (hItemsFb : U_fb.items = EndogenousEmergence.emergenceItems)
    (hst : s_fb < t_fb) (hPulse : fb_coup s_fb .downstreamDependent = true)
    (hGain : U_fb.base .downstreamDependent < U_fb.initPos .downstreamDependent + U_fb.stepGain) :
    ((∀ t, U_drain.posAt fb_drain t S.hops = 0) ∧
     ¬ (∀ (U' : EndogenousOrder.OrderUpdater Nat) (sig : Pos → Nat → F → Prop),
         (∀ t, U'.posAt fb_drain t S.hops = 0) → Unrestricted sig)) ∧
    (DownstreamConcernAndMediatedReturn.ChainAcquiredLaw
        DownstreamConcernAndMediatedReturn.witnessChainGood ∧
     DownstreamConcernAndMediatedReturn.ChainAcquiredLaw
        DownstreamConcernAndMediatedReturn.witnessChainBad ∧
     ¬ (∀ (sys' : DownstreamConcernAndMediatedReturn.ChainAcquiredSystem)
           (sig : Pos → Nat → F → Prop),
         DownstreamConcernAndMediatedReturn.ChainAcquiredLaw sys' → Unrestricted sig)) ∧
    (DownstreamConcernAndMediatedReturn.TripartiteEpistemicAndSelfConcern
        (DownstreamConcernAndMediatedReturn.witnessTripartiteSystem θ) ∧
     ¬ (∀ (sys' : DownstreamConcernAndMediatedReturn.DownstreamTripartiteSystem)
           (sig : Pos → Nat → F → Prop),
         DownstreamConcernAndMediatedReturn.TripartiteEpistemicAndSelfConcern sys' →
           Unrestricted sig)) ∧
    U_eth.ranksAt fb_eth t_eth EndogenousEmergence.cSafe EndogenousEmergence.cFull ∧
    U_fb.ranksAt fb_coup t_fb EndogenousEmergence.cSafe EndogenousEmergence.cFull := by
  have hDrain := DownstreamConcernAndMediatedReturn.true_one_way_drain_indifference
    p f S U_drain fb_drain hItemsDrain hNever hInit0
  have hTwin := DownstreamConcernAndMediatedReturn.reversed_efficacy_twin_not_entails p f
  have hTri := DownstreamConcernAndMediatedReturn.tripartite_epistemic_plus_selfConcern_not_entails_unrestricted
    p f θ
  have hBridgeEth := DownstreamConcernAndMediatedReturn.conditional_bridge_unrestricted_lifts_cFull_above_cSafe
    U_eth fb_eth t_eth hOwn hUnr hMarks
  have hBridgeFb := DownstreamConcernAndMediatedReturn.conditional_bridge_coupled_feedback_lifts_cFull_above_cSafe
    U_fb fb_coup t_fb s_fb hItemsFb hst hPulse hGain
  exact ⟨⟨hDrain.2.1, hDrain.2.2.2.2.2.2⟩,
    ⟨hTwin.2.2.2.1.1, hTwin.2.2.2.1.2, hTwin.2.2.2.2.2.2⟩,
    ⟨hTri.1, hTri.2.2.2.2⟩,
    hBridgeEth, hBridgeFb⟩

/-! ## Part 4: Open-Chain Non-Sealing Moral Circle & Infinite Diagonal Escape -/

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

/-! ## Part 5: `ScopeLadder` Rung Escalation (`1 → 2 → 4 → 5` across the `1 → 2 → 3 / 4 → 5` Lattice) -/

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

/-! ## Part 6: Inhabited L1 Law & Universal 4-Dimension Evaluative Firewall -/

/-- Witness carrying an initial concern stage, current stage, unindexed `OpenConcernChain`, and a
next-stage `ConcernHandoff` paired with an observational `RefiningExtension` sharing the exact
same base pullback (`ref_pullback_agree`). -/
structure ConcernEmergenceWitness : Type 2 where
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

/-- Non-hollow dynamical open-ontology concern-emergence law: eternal kernel viability on `stageCur`,
origin anchor/floor/entity-circle preservation, simultaneous refutation of BOTH `SealingConstraint`
and `ConcernSealing`, and strict entity-carrier cardinality growth. -/
def GenuineConcernEmergenceLaw (w : ConcernEmergenceWitness) : Prop :=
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
def canonicalConcernWitness : ConcernEmergenceWitness where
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

theorem genuineConcernEmergenceLaw_inhabited :
    GenuineConcernEmergenceLaw canonicalConcernWitness := by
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

/-- `Type 0`-indexed dynamical concern-tower law matching `Becoming.dynamicsLaw_cannot_entail_unrestricted`. -/
def ConcernTowerLaw (B : Nat) : Prop :=
  Viability.Kernel (concernTowerStage B).base.proc (concernTowerStage B).base.fullGuard
    (OpenOntology.topLiveState B) ∧
  (concernTowerStage 0).base.anchorGuard
    ((concernTowerChain B).pullback.basePullback.projState (OpenOntology.topLiveState B)) ∧
  ExactSummary (concernTowerStage B).base.live (concernTowerStage B).base.obs ∧
  ¬ ConcernSealing (concernTowerStepPullback B) ∧
  (∀ (Q : Type) (q : (concernTowerStage B).base.State → Q) (codes : List Q),
    codes.length ≤ B →
    (∀ st, st ∈ OpenOntology.towerLiveStates B → q st ∈ codes) →
    ¬ ExactSummary (concernTowerStage B).base.live q)

theorem concernTowerLaw_holds (B : Nat) : ConcernTowerLaw B :=
  let h := concern_tower_exceeds_every_fixed_circle B
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.2.2.2, h.2.1⟩

/-- **Universal `0`-Authored-Axiom 4-Dimension Evaluative Firewall (`concernEmergence_evaluative_firewall`):**
Even an inhabited open-ontology concern-emergence law (`GenuineConcernEmergenceLaw` & `ConcernTowerLaw`)
admits every bounded rival significance and entails NONE of:
1. `Unrestricted` significance (on both `ConcernTowerLaw` and `GenuineConcernEmergenceLaw`);
2. `NonWindowMyopic` positive weights for any `(T, N, K)`;
3. `BothSupported` preference under `StrictOrder` + `StrictParetoMonotone`;
4. Either direction of symmetric stochastic risk attitude under `StrictOrder` + `SwapInvariant` +
   `StochasticDominanceMonotone`. -/
theorem concernEmergence_evaluative_firewall {Pos F : Type} (p : Pos) (f : F)
    (region : Pos → F → Prop) (outside : ∃ p' f', ¬ region p' f') (T N K : Nat) :
    (GenuineConcernEmergenceLaw canonicalConcernWitness ∧ ConcernTowerLaw 1) ∧
    (ConcernTowerLaw 1 ∧
      Rival (Pos := Pos) (F := F) (bounded region) ∧
      ¬ Unrestricted (Pos := Pos) (F := F) (bounded region)) ∧
    (¬ (∀ B : Nat, ConcernTowerLaw B → ∀ sig : Pos → Nat → F → Prop, Unrestricted sig) ∧
     ¬ (∀ (w : ConcernEmergenceWitness) (sig : Pos → Nat → F → Prop),
        GenuineConcernEmergenceLaw w → Unrestricted sig)) ∧
    (¬ (∀ (w : ConcernEmergenceWitness) (wt : Pos → Nat → F → Nat),
        GenuineConcernEmergenceLaw w →
        EvaluativeIndependence.PositiveWeight wt →
        EvaluativeIndependence.NonWindowMyopic wt T N K)) ∧
    (¬ (∀ (w : ConcernEmergenceWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile → EvaluativeIndependence.TwoPartyProfile → Prop),
        GenuineConcernEmergenceLaw w →
        EvaluativeIndependence.StrictOrder ord →
        EvaluativeIndependence.StrictParetoMonotone ord →
        ∀ a b, EvaluativeIndependence.BothSupported b → ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
     ¬ (∀ (w : ConcernEmergenceWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        GenuineConcernEmergenceLaw w →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
     ¬ (∀ (w : ConcernEmergenceWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        GenuineConcernEmergenceLaw w →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) := by
  have hInh := genuineConcernEmergenceLaw_inhabited
  have hTow := concernTowerLaw_holds 1
  have hRival := Becoming.dynamicsLaw_admits_rival hTow outside
  have hNotUnrTow := Becoming.dynamicsLaw_cannot_entail_unrestricted hTow p f
  have hNotUnrWit : ¬ (∀ (w : ConcernEmergenceWitness) (sig : Pos → Nat → F → Prop),
      GenuineConcernEmergenceLaw w → Unrestricted sig) :=
    (EvaluativeIndependence.independent_of_dynamics
      (D := ConcernEmergenceWitness) (V := Pos → Nat → F → Prop) GenuineConcernEmergenceLaw).cannot_entail
      (Target := Unrestricted) (v := fun _ _ _ => True) hInh
      (v₀ := fun _ _ _ => False) (fun u => u (p, 0, f))
  have hNotMyop := EvaluativeIndependence.nonWindowMyopic_not_entails
    (Pos := Pos) (F := F) hInh T N K
  have hNotBoth := (EvaluativeIndependence.bothSupported_preference_not_entails hInh).2
  have hNotRisk := EvaluativeIndependence.risk_attitude_not_entails_both hInh
  exact ⟨⟨hInh, hTow⟩, hRival, ⟨hNotUnrTow, hNotUnrWit⟩, hNotMyop,
    ⟨hNotBoth, hNotRisk.1, hNotRisk.2⟩⟩

end ConcernEmergence
