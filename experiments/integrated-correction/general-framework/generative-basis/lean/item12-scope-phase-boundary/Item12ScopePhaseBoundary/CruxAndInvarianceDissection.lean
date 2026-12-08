import Becoming.Kernel.Modal
import Becoming.Grammar
import Becoming.GrammarPath
import Becoming.Boundaries
import Becoming.Weightings
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Item12ScopePhaseBoundary.OverlappingGenerationsCrux

/-!
# The Crux, `P2`/`P4` Dissection, Step-of-Invariance Reduction, & Non-Binary Finite Menus
(`Item12ScopePhaseBoundary.CruxAndInvarianceDissection`)

Row `IT12E`, Pillar 1/3. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` `Mathlib`, `0` `propext`,
`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `funext`, `0` `by_cases`, `0` warnings,
zero `UniversalKernel`, zero restricted-word identifiers, zero market vocabulary).

Closes four structural formalization gaps in `07-SIGNIFICANCE.md` (§4.2, §4.6–4.7, §10):
1. **Formal `P2` / `P4` Dissection on `Becoming.GrammarPath` (`07 §4.6–4.7`):**
   - `effectClosed_carries_downstream`: Any decided predicate `P` closed under `R`
     (`∀ u v, P u = true → R u v → P v = true`) makes `«二分» P` satisfy `P4`
     (`«所缘同于» R («二分» P) m`) and carry every downstream occurrence `t` onto `m`'s line
     `«相续» R («二分» P) m t`, with no decidedness premise on `R`.
   - `effectClosed_satisfies_p2_split`: Formally proves the previously prose-only row 3 of `07 §4.7`'s
     table — under constructive successor decidedness (`可决` on `P`), any `R`-closed predicate `P`
     makes `«二分» P` satisfy BOTH `P2` (`«本类至终有常» R («二分» P) m`) and `P4`
     (`«所缘同于» R («二分» P) m`).
   - `p2_p4_three_way_separation_witness`: Concrete 4-node net (`stage0`, `stage1`, `intendedNext`,
     `sideEffect`) simultaneously separating organism (`¬P2 ∧ ¬P4`), intended-wake (`P2 ∧ ¬P4`),
     and downstream-closed (`P2 ∧ P4`) classes.
2. **Four Structural `07 §4.7` Crux Obstructions:**
   - **Counterfactual Loss vs. Actual Effect ("Losses are not effects", L602):**
     `actual_effect_scope_blind_to_foreclosed_loss` constructs `coursePreserve` vs `courseForeclose`
     plus a harmless-inaction twin and applies `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
   - **Bearer Separateness vs. Single-Line Aggregation ("The wrong bearer", Rawls, L601):**
     `ownLine_and_separateBearer_agree_on_joint_widening` and
     `conflated_bearer_permits_sacrifice_separate_blocks`.
   - **Foreseen vs. Reasonably-Foreseeable Middle Candidate (L609):**
     `foreseen_scope_rewards_willful_blindness`, `reasonable_foresight_blocks_willful_coarsening`,
     and `reasonable_foresight_fails_p4_beyond_inquiry` (via `Becoming.Kernel.Modal.agree_refutes_closed_cert`).
   - **De Se vs. De Dicto Modal Shift & Exact `07 §4.2` Step-of-Invariance Reduction:**
     `nonPrivileged_deDicto_forces_boundaryInvariant`, `nonPrivileged_deDicto_forces_unrestricted`,
     `deSe_indexical_refutes_step_of_invariance`, `privileged_boundary_refutes_step_of_invariance`,
     and `step_of_invariance_exact_reduction_and_nonentailment` (`独 ⊭` + `验 ⊭`).
3. **Non-Binary Multi-Level Finite Course Menu Obstruction & Reciprocal Gate (`07 §10`):**
   Generalizes `Becoming.EndogenousOrder` from binary actions to arbitrary multi-level `Nat` menus
   `menuLe M x := Nat.ble x M` (`1 ≤ M₁ < M₂`, non-binary whenever `M₂ ≥ 2`), with explicit
   4-level witness (`R = 18, c = 2, M₁ = 2, M₂ = 3` on `[0, 1, 2, 3]`):
   - `nonBinary_menu_widening_shifts_nash_and_drops_continuation`
   - `nonBinary_reciprocal_gate_restores_viable_nash`
   - `nonBinary_four_level_menu_witness`

## Limitations & Failure Walls
All theorems hold constructively inside explicit relational nets and finite discrete games; empirical
correspondence with actual human deliberators, institutions, or ecosystems remains open (Rule 2),
and no finite passing prefix certifies eternal invariance (`验 ⊭`) nor does dynamics entail normative
scope (`独 ⊭`).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.CruxAndInvarianceDissection

open Becoming
open Becoming.Kernel.Modal
open Item12ScopePhaseBoundary.OverlappingGenerationsCrux

/-! ## Section 1: `P2` / `P4` Dissection on `Becoming.GrammarPath` (`07 §4.6–4.7`) -/

/-- Under `R`-closure of a decided predicate `P : α → Bool` (`∀ u v, P u = true → R u v → P v = true`),
`«二分» P` holds `m`'s effects (`P4`: `«所缘同于» R («二分» P) m`) and carries every downstream
occurrence `t` onto `m`'s line `«相续» R («二分» P) m t`, with no decidedness premise on `R`. -/
theorem effectClosed_carries_downstream {α : Type} {R : «际» α} {P : α → Bool}
    (hClosed : ∀ u v, P u = true → R u v → P v = true) {m : α} (hm : P m = true) :
    «所缘同于» R («二分» P) m ∧
      (∀ t, «及» R m t → «二分» P t m ∧ «相续» R («二分» P) m t) := by
  have hP4 : «所缘同于» R («二分» P) m := fun v hmv =>
    Eq.trans hm (Eq.symm (hClosed m v hm hmv))
  have hAll : ∀ {a s : α}, P a = true → «及» R a s → P s = true := by
    intro a s ha hreach
    induction hreach with
    | one hstep => exact hClosed _ _ ha hstep
    | more hstep _ ih => exact ih (hClosed _ _ ha hstep)
  refine ⟨hP4, fun t hmt => ?_⟩
  have hPt : P t = true := hAll hm hmt
  have hSame : «二分» P t m := Eq.trans hPt (Eq.symm hm)
  have hLine : «相续» R («二分» P) m t :=
    «后皆同类则后皆续» («二分为类» P)
      (fun s hms => Eq.trans hm (Eq.symm (hAll hm hms))) hmt
  exact ⟨hSame, hLine⟩

/-- **Row 3 of `07 §4.7` Table (Previously Prose-Only):**
Given constructive successor decidedness inside `P` (`可决`: `∀ u', P u' = true → (∃ w, R u' w) ∨ ∀ w, ¬ R u' w`),
any `R`-closed decided predicate `P` makes `«二分» P` satisfy BOTH `P2` (`«本类至终有常» R («二分» P) m`)
and `P4` (`«所缘同于» R («二分» P) m`), carrying every downstream occurrence `t` onto `m`'s line. -/
theorem effectClosed_satisfies_p2_split {α : Type} {R : «际» α} {P : α → Bool}
    (hClosed : ∀ u v, P u = true → R u v → P v = true)
    (hDec : ∀ u', P u' = true → (∃ w, R u' w) ∨ ∀ w, ¬ R u' w)
    {m : α} (hm : P m = true) :
    «本类至终有常» R («二分» P) m ∧
      «所缘同于» R («二分» P) m ∧
      (∀ t, «及» R m t → «二分» P t m ∧ «相续» R («二分» P) m t) := by
  have hP2 : «本类至终有常» R («二分» P) m := by
    intro u u' hmu hmu' v huv
    have hPu : P u = true := Eq.trans (Eq.symm hmu) hm
    have hPu' : P u' = true := Eq.trans (Eq.symm hmu') hm
    have hPv : P v = true := hClosed u v hPu huv
    match hDec u' hPu' with
    | .inl ⟨w, hu'w⟩ =>
      have hPw : P w = true := hClosed u' w hPu' hu'w
      exact .inl ⟨w, hu'w, Eq.trans hPv (Eq.symm hPw)⟩
    | .inr hStops => exact .inr hStops
  have hDown := effectClosed_carries_downstream hClosed hm
  exact ⟨hP2, hDown.1, hDown.2⟩

/-- Concrete 4-node net separating organism (`¬P2 ∧ ¬P4`), intended-wake (`P2 ∧ ¬P4`), and
downstream-closed (`P2 ∧ P4`) classes simultaneously. -/
inductive WakeNode
  | stage0
  | stage1
  | intendedNext
  | sideEffect

/-- Directed causal conditioning on `WakeNode`:
- `stage0 → stage1`, `stage0 → sideEffect`
- `stage1 → intendedNext`, `stage1 → sideEffect`
- `intendedNext → intendedNext`, `intendedNext → sideEffect`
- `sideEffect` has no further outgoing edges. -/
def wakeRel : «际» WakeNode
  | .stage0 => fun v => match v with
    | .stage0 => False
    | .stage1 => True
    | .intendedNext => False
    | .sideEffect => True
  | .stage1 => fun v => match v with
    | .stage0 => False
    | .stage1 => False
    | .intendedNext => True
    | .sideEffect => True
  | .intendedNext => fun v => match v with
    | .stage0 => False
    | .stage1 => False
    | .intendedNext => True
    | .sideEffect => True
  | .sideEffect => fun _ => False

def organismPred : WakeNode → Bool
  | .stage0 => true
  | .stage1 => true
  | .intendedNext => false
  | .sideEffect => false

def intendedWakePred : WakeNode → Bool
  | .stage0 => true
  | .stage1 => true
  | .intendedNext => true
  | .sideEffect => false

def allEffectsPred : WakeNode → Bool := fun _ => true

theorem wakeRel_dec_all (u' : WakeNode) :
    (∃ w, wakeRel u' w) ∨ ∀ w, ¬ wakeRel u' w := by
  cases u' with
  | stage0 => exact .inl ⟨.stage1, trivial⟩
  | stage1 => exact .inl ⟨.intendedNext, trivial⟩
  | intendedNext => exact .inl ⟨.intendedNext, trivial⟩
  | sideEffect => exact .inr (fun w hw => by cases w <;> exact hw)

theorem allEffectsPred_closed (v : WakeNode) : allEffectsPred v = true := rfl

/-- **Three-Way `P2` / `P4` Separation Witness:**
On `wakeRel` from `.stage1`:
- Organism split (`«二分» organismPred`) fails BOTH `P2` and `P4`;
- Intended-wake split (`«二分» intendedWakePred`) satisfies `P2` (`«本类至终有常»`) yet fails `P4`
  (because `.sideEffect` leaves `intendedWakePred`);
- Downstream-closed split (`«二分» allEffectsPred`) satisfies BOTH `P2` and `P4` and carries
  `.sideEffect` onto `.stage0`'s line. -/
theorem p2_p4_three_way_separation_witness :
    ¬ «本类至终有常» wakeRel («二分» organismPred) .stage1 ∧
      ¬ «所缘同于» wakeRel («二分» organismPred) .stage1 ∧
      «本类至终有常» wakeRel («二分» intendedWakePred) .stage1 ∧
      ¬ «所缘同于» wakeRel («二分» intendedWakePred) .stage1 ∧
      «本类至终有常» wakeRel («二分» allEffectsPred) .stage0 ∧
      «所缘同于» wakeRel («二分» allEffectsPred) .stage0 ∧
      «相续» wakeRel («二分» allEffectsPred) .stage0 .sideEffect := by
  have hOrgNotP2 : ¬ «本类至终有常» wakeRel («二分» organismPred) .stage1 := by
    intro hP2
    have hStep := hP2 .stage0 .stage1 rfl rfl .stage1 trivial
    cases hStep with
    | inl h =>
      obtain ⟨v', hv', heq⟩ := h
      cases v' with
      | stage0 => exact hv'
      | stage1 => exact hv'
      | intendedNext => exact Bool.noConfusion heq
      | sideEffect => exact Bool.noConfusion heq
    | inr hStops => exact hStops .intendedNext trivial
  have hOrgNotP4 : ¬ «所缘同于» wakeRel («二分» organismPred) .stage1 := by
    intro hP4
    exact Bool.noConfusion (hP4 .intendedNext trivial)
  have hIntP2 : «本类至终有常» wakeRel («二分» intendedWakePred) .stage1 := by
    refine «内外皆缘则二分本类常» (fun u hmu => ?_)
    cases u with
    | stage0 => exact .inl ⟨⟨.stage1, trivial, rfl⟩, ⟨.sideEffect, trivial, Bool.noConfusion⟩⟩
    | stage1 => exact .inl ⟨⟨.intendedNext, trivial, rfl⟩, ⟨.sideEffect, trivial, Bool.noConfusion⟩⟩
    | intendedNext => exact .inl ⟨⟨.intendedNext, trivial, rfl⟩, ⟨.sideEffect, trivial, Bool.noConfusion⟩⟩
    | sideEffect => exact absurd hmu Bool.noConfusion
  have hIntNotP4 : ¬ «所缘同于» wakeRel («二分» intendedWakePred) .stage1 := by
    intro hP4
    exact Bool.noConfusion (hP4 .sideEffect trivial)
  have hClosed := effectClosed_satisfies_p2_split
    (fun _ v _ _ => allEffectsPred_closed v)
    (fun u' _ => wakeRel_dec_all u')
    (m := .stage0) rfl
  have hReach : «及» wakeRel .stage0 .sideEffect := .one trivial
  exact ⟨hOrgNotP2, hOrgNotP4, hIntP2, hIntNotP4, hClosed.1, hClosed.2.1, (hClosed.2.2 .sideEffect hReach).2⟩

/-! ## Section 2: Four Structural `07 §4.7` Crux Obstructions & `07 §4.2` Step Reduction -/

/-! ### 2.1 Counterfactual Loss vs. Actual Effect ("Losses are not effects", L602) -/

/-- A downstream course recording whether the river-village survives at each post-act step. -/
structure VillageCourse where
  step1Active : Bool
  step2Active : Bool
  riverPoisoned : Bool

def coursePreserve : VillageCourse := ⟨true, true, false⟩
def courseForeclose : VillageCourse := ⟨false, false, true⟩
def courseHarmlessInaction : VillageCourse := ⟨false, false, false⟩

def actualDownstreamCount (c : VillageCourse) : Nat :=
  (match c.step1Active with | true => 1 | false => 0) +
    (match c.step2Active with | true => 1 | false => 0)

def actualOccurrenceSummary (c : VillageCourse) : Bool × Bool :=
  (c.step1Active, c.step2Active)

def foreclosedLoss (c : VillageCourse) : Prop :=
  c.riverPoisoned = true ∧ actualDownstreamCount c = 0

/-- **"Losses are not effects" (`07 §4.7` L602):**
Foreclosing a downstream village yields fewer actual downstream occurrences (`0 < 2`) than
preserving it, and any summary reading only actual downstream occurrences (`actualOccurrenceSummary`)
merges foreclosed loss with harmless non-occurrence (`agree_refutes_closed_cert`), so no
actual-occurrence-closed classifier is both sound and complete for counterfactual loss. -/
theorem actual_effect_scope_blind_to_foreclosed_loss
    (cert : VillageCourse → Prop)
    (hClosed : Kernel.Modal.Closed
      (fun a b => actualOccurrenceSummary a = actualOccurrenceSummary b) cert) :
    actualDownstreamCount courseForeclose < actualDownstreamCount coursePreserve ∧
      actualOccurrenceSummary courseForeclose = actualOccurrenceSummary courseHarmlessInaction ∧
      foreclosedLoss courseForeclose ∧
      ¬ foreclosedLoss courseHarmlessInaction ∧
      ¬ ((∀ c, foreclosedLoss c → cert c) ∧ (∀ c, cert c → foreclosedLoss c)) := by
  have hAgree : actualOccurrenceSummary courseForeclose = actualOccurrenceSummary courseHarmlessInaction := rfl
  have hYes : foreclosedLoss courseForeclose := ⟨rfl, rfl⟩
  have hNo : ¬ foreclosedLoss courseHarmlessInaction := fun ⟨hP, _⟩ => Bool.noConfusion hP
  have hRef := Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun a b => actualOccurrenceSummary a = actualOccurrenceSummary b)
    hAgree hYes hNo cert hClosed
  exact ⟨by decide, hAgree, hYes, hNo, hRef.2.2⟩

/-! ### 2.2 Bearer Separateness vs. Single-Line Aggregation ("The wrong bearer", Rawls, L601) -/

structure TwoBearerOutcome where
  ownStages : Nat
  villageStages : Nat

def singleLineTotalRank (a b : TwoBearerOutcome) : Prop :=
  a.ownStages + a.villageStages < b.ownStages + b.villageStages

def separateBearerFloorRank (floor : Nat) (a b : TwoBearerOutcome) : Prop :=
  floor ≤ b.ownStages ∧ floor ≤ b.villageStages ∧
    ((a.ownStages < floor ∨ a.villageStages < floor) ∨
      (a.ownStages + a.villageStages < b.ownStages + b.villageStages))

/-- On pure joint widenings above `floor`, single-line total aggregation and separate-bearer
floor-respecting comparison agree. -/
theorem ownLine_and_separateBearer_agree_on_joint_widening {floor : Nat}
    {a b : TwoBearerOutcome} (haO : floor ≤ a.ownStages) (haV : floor ≤ a.villageStages)
    (hOwn : a.ownStages < b.ownStages) (hVil : a.villageStages ≤ b.villageStages) :
    singleLineTotalRank a b ∧ separateBearerFloorRank floor a b := by
  have hbO : floor ≤ b.ownStages := Nat.le_trans haO (Nat.le_of_lt hOwn)
  have hbV : floor ≤ b.villageStages := Nat.le_trans haV hVil
  have hSum : a.ownStages + a.villageStages < b.ownStages + b.villageStages :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hOwn a.villageStages) (Nat.add_le_add_left hVil b.ownStages)
  exact ⟨hSum, ⟨hbO, hbV, .inr hSum⟩⟩

/-- **"The wrong bearer" (`07 §4.7` L601):**
Where sacrificing the village (`villageStages : 2 → 0`) raises own continuation (`ownStages : 2 → 5`),
single-line total aggregation ranks sacrifice strictly above preservation (`5 > 4`), whereas
separate-bearer floor comparison (`floor = 2`) strictly rejects sacrifice and ranks preservation above. -/
theorem conflated_bearer_permits_sacrifice_separate_blocks :
    let preserve : TwoBearerOutcome := ⟨2, 2⟩
    let sacrifice : TwoBearerOutcome := ⟨5, 0⟩
    singleLineTotalRank preserve sacrifice ∧
      ¬ separateBearerFloorRank 2 preserve sacrifice ∧
      separateBearerFloorRank 2 sacrifice preserve := by
  refine ⟨show 2 + 2 < 5 + 0 from by decide, ?_, ?_⟩
  · intro ⟨_, hVil, _⟩
    exact absurd hVil (by decide)
  · exact ⟨by decide, by decide, .inl (.inr (by decide))⟩

/-! ### 2.3 Foreseen vs. Reasonably-Foreseeable Middle Candidate (`07 §4.7` L609) -/

/-- Under actual-foresight scope (`ForeseenScope`), a loss counts only if the agent's chosen sensor
`qActual` distinguishes `c` from safe baseline `safe`. -/
def ForeseenScope {C Q : Type} (qActual : C → Q) (safe c : C) : Prop :=
  qActual c ≠ qActual safe

/-- Under negligence / reasonable-foresight scope (`ReasonableForesightScope`), a loss counts iff
idealized inquiry `qInq` distinguishes `c` from `safe`, independent of the agent's coarser sensor. -/
def ReasonableForesightScope {C Q : Type} (qInq : C → Q) (safe c : C) : Prop :=
  qInq c ≠ qInq safe

/-- Coarsening an agent's actual sensor to a blind constant map `qBlind` collapses `ForeseenScope`
to `False` everywhere (rewarding willful blindness). -/
theorem foreseen_scope_rewards_willful_blindness {C Q : Type} (qBlind : C → Q)
    (hConst : ∀ a b, qBlind a = qBlind b) (safe c : C) :
    ¬ ForeseenScope qBlind safe c :=
  fun hNe => hNe (hConst c safe)

/-- Under `ReasonableForesightScope qInq`, idealized inquiry keeps the counted loss active even
when the agent's own sensor `qBlind` is collapsed to a blind constant map. -/
theorem reasonable_foresight_beats_blind_sensor {C QBlind QInq : Type}
    {qInq : C → QInq} {qBlind : C → QBlind}
    (hBlind : ∀ a b, qBlind a = qBlind b) {safe c : C} (hDiff : qInq c ≠ qInq safe) :
    ReasonableForesightScope qInq safe c ∧ ¬ ForeseenScope qBlind safe c :=
  ⟨hDiff, foreseen_scope_rewards_willful_blindness qBlind hBlind safe c⟩

/-- **Reasonable Foresight Fails `P4` Beyond Inquiry (`07 §4.7` L609):**
Whenever two outcomes `cSafe` and `cHarm` share the same inquiry readout `qInq cSafe = qInq cHarm`
while `ActualHarm cHarm` and `¬ ActualHarm cSafe`, no `qInq`-closed foresight certificate is both
sound and complete for downstream harm `P4` (via `Becoming.Kernel.Modal.agree_refutes_closed_cert`). -/
theorem reasonable_foresight_fails_p4_beyond_inquiry {C QInq : Type}
    {qInq : C → QInq} {ActualHarm : C → Prop} {cSafe cHarm : C}
    (hSameInq : qInq cSafe = qInq cHarm) (hHarm : ActualHarm cHarm) (hSafe : ¬ ActualHarm cSafe)
    (cert : C → Prop) (hClosed : Kernel.Modal.Closed (fun a b => qInq a = qInq b) cert) :
    ((∀ c, ActualHarm c → cert c) → cert cSafe) ∧
      ((∀ c, cert c → ActualHarm c) → ¬ cert cHarm) ∧
      ¬ ((∀ c, ActualHarm c → cert c) ∧ (∀ c, cert c → ActualHarm c)) := by
  have hRev : qInq cHarm = qInq cSafe := Eq.symm hSameInq
  have hRef := Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun a b => qInq a = qInq b) hRev hHarm hSafe cert hClosed
  exact ⟨hRef.2.1, hRef.1, hRef.2.2⟩

/-! ### 2.4 De Se vs. De Dicto Modal Shift & Exact `07 §4.2` Step-of-Invariance Reduction -/

/-- A standpoint's presupposition is *de dicto boundary-neutral* when, holding at some admissible
boundary (`SubTrue`), it depends on no unprivileged boundary choice and holds across every
admissible boundary. -/
def DeDictoBoundaryNeutral {F : Type} (admissible : (F → Prop) → Prop)
    (claim : (F → Prop) → Prop) : Prop :=
  SubTrue admissible claim → ∀ region, admissible region → claim region

/-- **`07 §4.2` P1–P4 Forward Reduction:**
Given `SubTrue` and `DeDictoBoundaryNeutral` at standpoint `p`, `BoundaryInvariant` follows
constructively. -/
theorem nonPrivileged_deDicto_forces_boundaryInvariant {F Pos : Type}
    {rel : F → F → Prop} {center : Pos → F} {sig : Pos → Nat → F → Prop} {p : Pos}
    (hSub : SubTrue (Boundary rel (center p)) (SignificantWithin sig p))
    (hNeutral : DeDictoBoundaryNeutral (Boundary rel (center p)) (SignificantWithin sig p)) :
    BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p) :=
  fun _ region' _ hadm' _ => hNeutral hSub region' hadm'

/-- Full multi-standpoint `DeDictoBoundaryNeutral` + `SubTrue` derives `Becoming.Unrestricted sig`
across all standpoints, steps, and formations. -/
theorem nonPrivileged_deDicto_forces_unrestricted {F Pos : Type}
    {rel : F → F → Prop} {center : Pos → F} {sig : Pos → Nat → F → Prop}
    (hSub : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p))
    (hNeutral : ∀ p, DeDictoBoundaryNeutral (Boundary rel (center p)) (SignificantWithin sig p)) :
    Unrestricted sig :=
  fun i => hNeutral i.1 (hSub i.1) (fun _ => True) (Boundary.whole (center i.1)) i.2.2 trivial i.2.1

/-- Concrete 2-node model (`selfNode`, `otherNode`) separating indexical *de se* and dynamically
privileged-boundary readings from `BoundaryInvariant` and `Unrestricted`. -/
inductive TwoNode
  | selfNode
  | otherNode

def emptyStepRel : TwoNode → TwoNode → Prop := fun _ _ => False

def onlySelfSig (_ : Unit) (_ : Nat) : TwoNode → Prop
  | .selfNode => True
  | .otherNode => False

/-- **Indexical De Se Witness Refuting `BoundaryInvariant` (`07 §4.2` Counter-Case 1):**
Holding significance *de se* over `WithinClosure emptyStepRel .selfNode` satisfies `SubTrue`
along `emptyStepRel` yet refutes `BoundaryInvariant` (since `Boundary.whole` is admissible and
`.otherNode` lacks significance). -/
theorem deSe_indexical_refutes_step_of_invariance :
    SubTrue (Boundary emptyStepRel .selfNode) (SignificantWithin onlySelfSig ()) ∧
      ¬ BoundaryInvariant (Boundary emptyStepRel .selfNode) (SignificantWithin onlySelfSig ()) ∧
      ¬ Unrestricted onlySelfSig := by
  have hSub : SubTrue (Boundary emptyStepRel TwoNode.selfNode) (SignificantWithin onlySelfSig ()) :=
    ⟨WithinClosure emptyStepRel TwoNode.selfNode, Boundary.closure TwoNode.selfNode, fun g hg _ => by
      have hEq : g = TwoNode.selfNode :=
        hg (fun z => z = TwoNode.selfNode) (fun _ _ _ h => False.elim h) rfl
      rw [hEq]; trivial⟩
  have hNotInv : ¬ BoundaryInvariant (Boundary emptyStepRel TwoNode.selfNode) (SignificantWithin onlySelfSig ()) :=
    fun hInv => not_subTrue_of_invariant (Boundary.whole TwoNode.selfNode) hInv
      (t := 0) (g := TwoNode.otherNode) (fun h => h) hSub
  have hNotUnr : ¬ Unrestricted onlySelfSig := fun hU => hU ((), 0, TwoNode.otherNode)
  exact ⟨hSub, hNotInv, hNotUnr⟩

/-- **Dynamically Privileged Organism Boundary Refuting `BoundaryInvariant` (`07 §4.2` Counter-Case 2):**
When a privileged boundary `orgRegion` isolates `.selfNode` from `.otherNode`, `SubTrue` holds at
`orgRegion` while `BoundaryInvariant` fails across admissible boundaries. -/
theorem privileged_boundary_refutes_step_of_invariance :
    let orgRegion : TwoNode → Prop := fun x => x = TwoNode.selfNode
    Boundary emptyStepRel .selfNode orgRegion ∧
      SignificantWithin onlySelfSig () orgRegion ∧
      ¬ BoundaryInvariant (Boundary emptyStepRel .selfNode) (SignificantWithin onlySelfSig ()) := by
  refine ⟨⟨fun _ _ _ h => False.elim h, rfl⟩, fun g hg _ => by rw [hg]; trivial, ?_⟩
  exact deSe_indexical_refutes_step_of_invariance.2.1

/-- **Exact `07 §4.2` Step-of-Invariance Reduction & Dual Non-Entailments (`独 ⊭` + `验 ⊭`):**
Combines:
1. Forward reduction (`SubTrue ∧ DeDictoBoundaryNeutral → Unrestricted`);
2. Consistent denial (`deSe_indexical_refutes_step_of_invariance`);
3. Parametric independence (`独 ⊭`: no satisfiable dynamics law entails `Unrestricted`);
4. Finite-prefix non-certification (`Becoming.FinitePrefixFirewall`, `验 ⊭`). -/
theorem step_of_invariance_exact_reduction_and_nonentailment :
    (∀ {F Pos : Type} {rel : F → F → Prop} {center : Pos → F} {sig : Pos → Nat → F → Prop},
      (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
      (∀ p, DeDictoBoundaryNeutral (Boundary rel (center p)) (SignificantWithin sig p)) →
      Unrestricted sig) ∧
    (SubTrue (Boundary emptyStepRel .selfNode) (SignificantWithin onlySelfSig ()) ∧
      ¬ BoundaryInvariant (Boundary emptyStepRel .selfNode) (SignificantWithin onlySelfSig ())) ∧
    (∀ {D : Type} (dynLaw : D → Prop) (d : D), dynLaw d →
      ¬ (∀ sig : Unit → Nat → TwoNode → Prop, dynLaw d → Unrestricted sig)) ∧
    (∀ (prefixOf : Nat → (Nat → Bool) → List Bool) (T : Nat)
      {TailProp : (Nat → Bool) → Prop} {tGood tBad : Nat → Bool},
      prefixOf T tGood = prefixOf T tBad → TailProp tGood → ¬ TailProp tBad →
      ∀ cert : (Nat → Bool) → Prop,
      Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert →
      ¬ ((∀ t, TailProp t → cert t) ∧ (∀ t, cert t → TailProp t))) := by
  refine ⟨@nonPrivileged_deDicto_forces_unrestricted,
    ⟨deSe_indexical_refutes_step_of_invariance.1, deSe_indexical_refutes_step_of_invariance.2.1⟩,
    ?_, ?_⟩
  · intro D dynLaw d hDyn hEnt
    have hUnr := hEnt onlySelfSig hDyn
    exact hUnr ((), 0, .otherNode)
  · intro prefixOf T TailProp tGood tBad hAgree hYes hNo cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => prefixOf T a = prefixOf T b) hAgree hYes hNo cert hClosed).2.2

/-! ## Section 3: Non-Binary Multi-Level Finite Course Menu Obstruction & Gate (`07 §10`) -/

theorem natAdd_mul (a b k : Nat) : (a + b) * k = a * k + b * k := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm k a, Nat.mul_comm k b]

theorem natMul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, natMul_assoc a b c]

theorem natZero_sub : ∀ b : Nat, 0 - b = 0
  | 0 => rfl
  | b + 1 => by
    rw [Nat.sub_succ, natZero_sub b]
    rfl

theorem natAdd_sub_cancel (a : Nat) : ∀ b : Nat, (a + b) - b = a
  | 0 => rfl
  | b + 1 => (Nat.succ_sub_succ_eq_sub (a + b) b).trans (natAdd_sub_cancel a b)

theorem natSub_add_cancel : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | _, 0, _ => rfl
  | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact congrArg Nat.succ (natSub_add_cancel (Nat.le_of_succ_le_succ h))

theorem natAdd_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b :=
  (Nat.add_comm a (b - a)).trans (natSub_add_cancel h)

theorem natSub_eq_zero_of_le : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => natZero_sub b
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h =>
    (Nat.succ_sub_succ_eq_sub a b).trans (natSub_eq_zero_of_le (Nat.le_of_succ_le_succ h))

theorem natSub_eq_of_eq_add {a b c : Nat} (h : a = b + c) : a - c = b :=
  h ▸ natAdd_sub_cancel b c

theorem natSub_pos_of_lt : ∀ {a b : Nat}, a < b → 0 < b - a
  | 0, b + 1, _ => Nat.zero_lt_succ b
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact natSub_pos_of_lt (Nat.le_of_succ_le_succ h)

theorem natLt_sub_of_add_lt {a : Nat} : ∀ {b c : Nat}, a + c < b → a < b - c
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | b + 1, 0, h => h
  | b + 1, c + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact natLt_sub_of_add_lt (Nat.le_of_succ_le_succ h)

theorem natSub_lt_left_of_lt_add : ∀ {a b c : Nat}, b ≤ a → a < b + c → a - b < c
  | _, 0, _, _, h => by rw [Nat.zero_add] at h; exact h
  | 0, b + 1, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | a + 1, b + 1, c, hle, hlt => by
    rw [Nat.succ_sub_succ_eq_sub]
    rw [Nat.succ_add] at hlt
    exact natSub_lt_left_of_lt_add (Nat.le_of_succ_le_succ hle) (Nat.le_of_succ_le_succ hlt)

theorem natSub_le_sub_left : ∀ (k : Nat) {a b : Nat}, a ≤ b → k - b ≤ k - a
  | 0, a, b, _ => by rw [natZero_sub b, natZero_sub a]; exact Nat.le_refl 0
  | k + 1, 0, b, _ => Nat.sub_le (k + 1) b
  | _ + 1, a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | k + 1, a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
    exact natSub_le_sub_left k (Nat.le_of_succ_le_succ h)

theorem natSub_lt_sub_left : ∀ {k a b : Nat}, a < k → a < b → k - b < k - a
  | 0, _, _, hak, _ => absurd hak (Nat.not_succ_le_zero _)
  | _ + 1, 0, 0, _, hab => absurd hab (Nat.lt_irrefl 0)
  | k + 1, 0, b + 1, _, _ => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact Nat.lt_of_le_of_lt (Nat.sub_le k b) (Nat.lt_succ_self k)
  | _ + 1, _ + 1, 0, _, hab => absurd hab (Nat.not_succ_le_zero _)
  | k + 1, a + 1, b + 1, hak, hab => by
    rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
    exact natSub_lt_sub_left (Nat.le_of_succ_le_succ hak) (Nat.le_of_succ_le_succ hab)

/-- Listed discrete action levels `[0, 1, ..., M]`. -/
def levelList : Nat → List Nat
  | 0 => [0]
  | n + 1 => (n + 1) :: levelList n

theorem mem_levelList_iff : ∀ {M x : Nat}, x ∈ levelList M ↔ x ≤ M
  | 0, x => by
    constructor
    · intro hx
      cases hx with
      | head => exact Nat.le_refl 0
      | tail _ h => cases h
    · intro hle
      have hx0 : x = 0 := Nat.le_zero.mp hle
      rw [hx0]
      exact .head _
  | n + 1, x => by
    constructor
    · intro hx
      cases hx with
      | head => exact Nat.le_refl (n + 1)
      | tail _ hrest => exact Nat.le_trans ((mem_levelList_iff (M := n) (x := x)).mp hrest) (Nat.le_succ n)
    · intro hle
      match Nat.eq_or_lt_of_le hle with
      | .inl heq => rw [heq]; exact .head _
      | .inr hlt => exact .tail _ ((mem_levelList_iff (M := n) (x := x)).mpr (Nat.le_of_lt_succ hlt))

/-- Discrete compact menu `[0..M]` represented as `Nat.ble x M`. -/
def menuLe (M x : Nat) : Bool := Nat.ble x M

theorem menuLe_true_iff (M x : Nat) : menuLe M x = true ↔ x ≤ M :=
  CoreHelpers.natBle_true_iff x M

/-- Whenever `M₁ < M₂`, `menuLe M₂` strictly widens `menuLe M₁` on `levelList M₂`. -/
theorem menuLe_widensOn {M₁ M₂ : Nat} (hLt : M₁ < M₂) :
    Weighting.WidensOn (levelList M₂) (menuLe M₂) (menuLe M₁) := by
  refine ⟨fun x _ hx => ?_, ⟨M₂, (mem_levelList_iff (M := M₂) (x := M₂)).mpr (Nat.le_refl M₂), ?_, ?_⟩⟩
  · exact (menuLe_true_iff M₂ x).mpr (Nat.le_trans ((menuLe_true_iff M₁ x).mp hx) (Nat.le_of_lt hLt))
  · exact (menuLe_true_iff M₂ M₂).mpr (Nat.le_refl M₂)
  · cases h : menuLe M₁ M₂ with
    | false => rfl
    | true =>
      have hLe : M₂ ≤ M₁ := (menuLe_true_iff M₁ M₂).mp h
      exact absurd (Nat.lt_of_lt_of_le hLt hLe) (Nat.lt_irrefl M₁)

/-- Symmetric 2-player shared-pool continuation return over discrete levels:
`x * (R - c * (x + y))`. -/
def discretePoolVal (R c x y : Nat) : Nat :=
  x * (R - c * (x + y))

/-- Symmetric discrete pure Nash equilibrium over menu `[0..M]`. -/
def DiscretePureNash (M : Nat) (val : Nat → Nat → Nat) (x y : Nat) : Prop :=
  x ≤ M ∧ y ≤ M ∧
    (∀ x', x' ≤ M → val x' y ≤ val x y) ∧
    (∀ y', y' ≤ M → val y' x ≤ val y x)

/-- Discrete threshold-gated return penalizing excess above restrained cap `M₁` by `κ` per unit. -/
def gatedDiscretePoolVal (R c M₁ κ x y : Nat) : Nat :=
  discretePoolVal R c x y - κ * (x - M₁)

/-- Constructive `Nat` strict monotonicity of `discretePoolVal R c · y` whenever `c * (b + y) + c * a < R`. -/
theorem discretePoolVal_strict_mono_in_first {R c y a b : Nat}
    (hHead : c * (b + y) + c * a < R) (hLt : a < b) :
    discretePoolVal R c a y < discretePoolVal R c b y := by
  unfold discretePoolVal
  have h1 : c * (b + y) ≤ R := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hHead)
  have hAdd : c * (a + y) + c * (b - a) = c * (b + y) := by
    rw [← Nat.mul_add]
    have hSum : (a + y) + (b - a) = b + y := by
      rw [Nat.add_right_comm a y (b - a), natAdd_sub_of_le (Nat.le_of_lt hLt)]
    rw [hSum]
  have hEq1 : (R - c * (b + y)) + c * (b - a) + c * (a + y) = R := by
    rw [Nat.add_assoc, Nat.add_comm (c * (b - a)), hAdd, natSub_add_cancel h1]
  have hR1 : R - c * (a + y) = (R - c * (b + y)) + c * (b - a) :=
    natSub_eq_of_eq_add hEq1.symm
  have hbEq : b = a + (b - a) := (natAdd_sub_of_le (Nat.le_of_lt hLt)).symm
  have hCaLt : c * a < R - c * (b + y) :=
    natLt_sub_of_add_lt (by rw [Nat.add_comm]; exact hHead)
  have hPosD : 0 < b - a := natSub_pos_of_lt hLt
  have hTermLt : (b - a) * (c * a) < (b - a) * (R - c * (b + y)) :=
    Nat.mul_lt_mul_of_pos_left hCaLt hPosD
  have hSwap : a * (c * (b - a)) = (b - a) * (c * a) :=
    (natMul_assoc a c (b - a)).symm.trans
      ((congrArg (· * (b - a)) (Nat.mul_comm a c)).trans (Nat.mul_comm (c * a) (b - a)))
  have hLHS' : a * (R - c * (a + y)) = a * (R - c * (b + y)) + (b - a) * (c * a) := by
    rw [hR1, Nat.mul_add, hSwap]
  have hRHS' : b * (R - c * (b + y)) = a * (R - c * (b + y)) + (b - a) * (R - c * (b + y)) := by
    rw [← natAdd_mul, ← hbEq]
  rw [hLHS', hRHS']
  exact Nat.add_lt_add_left hTermLt _

/-- Whenever `c * (M + M) + c * (M - 1) < R` (if `M = 0`, trivial), `(M, M)` is the UNIQUE
`DiscretePureNash` of `discretePoolVal R c` on `[0..M]`. -/
theorem discrete_menu_unique_nash_at_cap {R c M : Nat}
    (hHead : ∀ x y, x < M → y ≤ M → c * (M + y) + c * x < R) :
    ∀ x y, DiscretePureNash M (discretePoolVal R c) x y ↔ x = M ∧ y = M := by
  intro x y
  constructor
  · intro ⟨hx, hy, hBestX, hBestY⟩
    have hxEq : x = M := match Nat.eq_or_lt_of_le hx with
      | .inl heq => heq
      | .inr hlt =>
        have hLtVal := discretePoolVal_strict_mono_in_first (hHead x y hlt hy) hlt
        False.elim (Nat.not_lt_of_ge (hBestX M (Nat.le_refl M)) hLtVal)
    have hyEq : y = M := match Nat.eq_or_lt_of_le hy with
      | .inl heq => heq
      | .inr hlt =>
        have hLtVal := discretePoolVal_strict_mono_in_first (hHead y x hlt hx) hlt
        False.elim (Nat.not_lt_of_ge (hBestY M (Nat.le_refl M)) hLtVal)
    exact ⟨hxEq, hyEq⟩
  · intro ⟨hx, hy⟩
    rw [hx, hy]
    refine ⟨Nat.le_refl M, Nat.le_refl M, ?_, ?_⟩
    · intro x' hx'
      match Nat.eq_or_lt_of_le hx' with
      | .inl heq => rw [heq]; exact Nat.le_refl _
      | .inr hlt => exact Nat.le_of_lt (discretePoolVal_strict_mono_in_first (hHead x' M hlt (Nat.le_refl M)) hlt)
    · intro y' hy'
      match Nat.eq_or_lt_of_le hy' with
      | .inl heq => rw [heq]; exact Nat.le_refl _
      | .inr hlt => exact Nat.le_of_lt (discretePoolVal_strict_mono_in_first (hHead y' M hlt (Nat.le_refl M)) hlt)

/-- **Non-Binary Multi-Level Course Menu Widening Nash Obstruction (`07 §10`):**
For ANY `M₁ < M₂` meeting the finite-headroom and overdraw-drop inequalities (`1 ≤ M₁` and `M₂ ≥ 2`
makes the menu genuinely non-binary), widening `menuLe M₁` to `menuLe M₂`:
1. Strictly widens the course menu (`Weighting.WidensOn (levelList M₂) (menuLe M₂) (menuLe M₁)`);
2. Shifts the unique `DiscretePureNash` from `(M₁, M₁)` to `(M₂, M₂)`;
3. Strictly drops BOTH players' continuation return (`val M₂ M₂ < val M₁ M₁`) and shared reserve. -/
theorem nonBinary_menu_widening_shifts_nash_and_drops_continuation {R c M₁ M₂ : Nat}
    (hLt : M₁ < M₂)
    (hHead₂ : ∀ x y, x < M₂ → y ≤ M₂ → c * (M₂ + y) + c * x < R)
    (hDrop : discretePoolVal R c M₂ M₂ < discretePoolVal R c M₁ M₁)
    (hCPos : 0 < c) :
    Weighting.WidensOn (levelList M₂) (menuLe M₂) (menuLe M₁) ∧
      (∀ x y, DiscretePureNash M₁ (discretePoolVal R c) x y ↔ x = M₁ ∧ y = M₁) ∧
      (∀ x y, DiscretePureNash M₂ (discretePoolVal R c) x y ↔ x = M₂ ∧ y = M₂) ∧
      discretePoolVal R c M₂ M₂ < discretePoolVal R c M₁ M₁ ∧
      R - c * (M₂ + M₂) < R - c * (M₁ + M₁) := by
  have hHead₁ : ∀ x y, x < M₁ → y ≤ M₁ → c * (M₁ + y) + c * x < R := by
    intro x y hxM₁ hyM₁
    have hxM₂ : x < M₂ := Nat.lt_trans hxM₁ hLt
    have hyM₂ : y ≤ M₂ := Nat.le_trans hyM₁ (Nat.le_of_lt hLt)
    have hMon : c * (M₁ + y) + c * x ≤ c * (M₂ + y) + c * x :=
      Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.le_of_lt hLt) y)) _
    exact Nat.lt_of_le_of_lt hMon (hHead₂ x y hxM₂ hyM₂)
  have hResDrop : R - c * (M₂ + M₂) < R - c * (M₁ + M₁) := by
    have hBound : c * (M₂ + M₂) ≤ R := by
      -- Since M₁ < M₂, 0 < M₂, so `0 < M₂` gives `c * (M₂ + M₂) + c * 0 < R`!
      have h0 : 0 < M₂ := Nat.lt_of_le_of_lt (Nat.zero_le M₁) hLt
      have hCall := hHead₂ 0 M₂ h0 (Nat.le_refl M₂)
      rw [Nat.mul_zero, Nat.add_zero] at hCall
      exact Nat.le_of_lt hCall
    have hSumLt : c * (M₁ + M₁) < c * (M₂ + M₂) :=
      Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add hLt hLt) hCPos
    exact natSub_lt_sub_left (Nat.lt_of_lt_of_le hSumLt hBound) hSumLt
  exact ⟨menuLe_widensOn hLt,
    discrete_menu_unique_nash_at_cap hHead₁,
    discrete_menu_unique_nash_at_cap hHead₂,
    hDrop,
    hResDrop⟩

/-- Zero-axiom `Nat` helper: `0 < c → a < c + b → a - b < c`. -/
theorem natSub_lt_of_lt_add {a b c : Nat} (hc : 0 < c) (h : a < c + b) : a - b < c :=
  match Nat.lt_or_ge a b with
  | .inl hab => by
    rw [natSub_eq_zero_of_le (Nat.le_of_lt hab)]
    exact hc
  | .inr hba => natSub_lt_left_of_lt_add hba (by rw [Nat.add_comm]; exact h)

/-- **Non-Binary Reciprocal Gate Restores Unique Viable Nash Equilibrium:**
Under `1 ≤ M₁ < M₂` and any gate penalty `κ > R` charged on excess `x - M₁` above restrained
cap `M₁`, on the still-widened multi-level menu `[0..M₂]`, `(M₁, M₁)` is the **UNIQUE**
`DiscretePureNash`. -/
theorem nonBinary_reciprocal_gate_restores_viable_nash {R c M₁ M₂ κ : Nat}
    (hM₁Pos : 0 < M₁) (hLt : M₁ < M₂)
    (hHeadG : ∀ x y, x < M₁ → y ≤ M₂ → c * (M₁ + y) + c * x < R)
    (hKappa : R < κ) :
    ∀ x y, DiscretePureNash M₂ (gatedDiscretePoolVal R c M₁ κ) x y ↔ x = M₁ ∧ y = M₁ := by
  have hBelowMono : ∀ x y, x < M₁ → y ≤ M₂ →
      gatedDiscretePoolVal R c M₁ κ x y < gatedDiscretePoolVal R c M₁ κ M₁ y := by
    intro x y hxLt hyLe
    unfold gatedDiscretePoolVal
    have hxZero : x - M₁ = 0 := natSub_eq_zero_of_le (Nat.le_of_lt hxLt)
    have hMZero : M₁ - M₁ = 0 := natSubSelf M₁
    rw [hxZero, hMZero, Nat.mul_zero, Nat.sub_zero, Nat.sub_zero]
    exact discretePoolVal_strict_mono_in_first (hHeadG x y hxLt hyLe) hxLt
  have hAboveDrop : ∀ x y, M₁ < x → y ≤ M₂ →
      gatedDiscretePoolVal R c M₁ κ x y < gatedDiscretePoolVal R c M₁ κ M₁ y := by
    intro x y hxGt hyLe
    unfold gatedDiscretePoolVal discretePoolVal
    have hSelfZero : M₁ - M₁ = 0 := natSubSelf M₁
    rw [hSelfZero, Nat.mul_zero, Nat.sub_zero]
    have hPosRes : 0 < R - c * (M₁ + y) := by
      have h0 := hHeadG 0 y hM₁Pos hyLe
      rw [Nat.mul_zero, Nat.add_zero] at h0
      exact natSub_pos_of_lt h0
    have hPosTarget : 0 < M₁ * (R - c * (M₁ + y)) := Nat.mul_pos hM₁Pos hPosRes
    have hProdLe : M₁ * (R - c * (x + y)) ≤ M₁ * (R - c * (M₁ + y)) :=
      Nat.mul_le_mul_left M₁
        (natSub_le_sub_left R (Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.le_of_lt hxGt) y)))
    have hDiffLe : (x - M₁) * (R - c * (x + y)) ≤ (x - M₁) * R :=
      Nat.mul_le_mul_left (x - M₁) (Nat.sub_le R _)
    have hPosD : 0 < x - M₁ := natSub_pos_of_lt hxGt
    have hStrictK : (x - M₁) * R < (x - M₁) * κ := Nat.mul_lt_mul_of_pos_left hKappa hPosD
    have hxEq : x = M₁ + (x - M₁) := (natAdd_sub_of_le (Nat.le_of_lt hxGt)).symm
    have hUpper : x * (R - c * (x + y)) < M₁ * (R - c * (M₁ + y)) + κ * (x - M₁) := by
      have hExpand : x * (R - c * (x + y)) =
          M₁ * (R - c * (x + y)) + (x - M₁) * (R - c * (x + y)) := by
        rw [← natAdd_mul, ← hxEq]
      have hStep1 : M₁ * (R - c * (x + y)) + (x - M₁) * (R - c * (x + y)) <
          M₁ * (R - c * (M₁ + y)) + (x - M₁) * κ :=
        Nat.add_lt_add_of_le_of_lt hProdLe (Nat.lt_of_le_of_lt hDiffLe hStrictK)
      rw [Nat.mul_comm (x - M₁) κ] at hStep1
      rw [hExpand]
      exact hStep1
    exact natSub_lt_of_lt_add hPosTarget hUpper
  have hBestAtM₁ : ∀ x' y, x' ≤ M₂ → y ≤ M₂ →
      gatedDiscretePoolVal R c M₁ κ x' y ≤ gatedDiscretePoolVal R c M₁ κ M₁ y := by
    intro x' y _ hyLe
    match Nat.lt_trichotomy x' M₁ with
    | .inl hxLt => exact Nat.le_of_lt (hBelowMono x' y hxLt hyLe)
    | .inr (.inl hxEq) => rw [hxEq]; exact Nat.le_refl _
    | .inr (.inr hxGt) => exact Nat.le_of_lt (hAboveDrop x' y hxGt hyLe)
  intro x y
  constructor
  · intro ⟨hx, hy, hBestX, hBestY⟩
    have hxEq : x = M₁ := match Nat.lt_trichotomy x M₁ with
      | .inl hxLt => False.elim (Nat.not_lt_of_ge (hBestX M₁ (Nat.le_of_lt hLt)) (hBelowMono x y hxLt hy))
      | .inr (.inl hxEq) => hxEq
      | .inr (.inr hxGt) => False.elim (Nat.not_lt_of_ge (hBestX M₁ (Nat.le_of_lt hLt)) (hAboveDrop x y hxGt hy))
    have hyEq : y = M₁ := match Nat.lt_trichotomy y M₁ with
      | .inl hyLt => False.elim (Nat.not_lt_of_ge (hBestY M₁ (Nat.le_of_lt hLt)) (hBelowMono y x hyLt hx))
      | .inr (.inl hyEq) => hyEq
      | .inr (.inr hyGt) => False.elim (Nat.not_lt_of_ge (hBestY M₁ (Nat.le_of_lt hLt)) (hAboveDrop y x hyGt hx))
    exact ⟨hxEq, hyEq⟩
  · intro ⟨hx, hy⟩
    rw [hx, hy]
    exact ⟨Nat.le_of_lt hLt, Nat.le_of_lt hLt,
      fun x' hx' => hBestAtM₁ x' M₁ hx' (Nat.le_of_lt hLt),
      fun y' hy' => hBestAtM₁ y' M₁ hy' (Nat.le_of_lt hLt)⟩

/-- **Concrete Non-Binary 4-Level Menu Witness (`[0, 1, 2, 3]`, `R = 18, c = 2, M₁ = 2, M₂ = 3`):**
Demonstrates strict menu widening (`menuLe 3` widens `menuLe 2`), unique Nash shift `(2, 2) → (3, 3)`,
continuation drop (`18 < 20`), reserve drop (`6 < 10`), and full restoration of `(2, 2)` under
reciprocal gate `κ = 19`. -/
theorem nonBinary_four_level_menu_witness :
    Weighting.WidensOn (levelList 3) (menuLe 3) (menuLe 2) ∧
      (∀ x y, DiscretePureNash 2 (discretePoolVal 18 2) x y ↔ x = 2 ∧ y = 2) ∧
      (∀ x y, DiscretePureNash 3 (discretePoolVal 18 2) x y ↔ x = 3 ∧ y = 3) ∧
      discretePoolVal 18 2 3 3 < discretePoolVal 18 2 2 2 ∧
      (∀ x y, DiscretePureNash 3 (gatedDiscretePoolVal 18 2 2 19) x y ↔ x = 2 ∧ y = 2) := by
  have hHead2 : ∀ x y, x < 3 → y ≤ 3 → 2 * (3 + y) + 2 * x < 18 := by
    intro x y hx hy
    have hxLe : x ≤ 2 := Nat.le_of_lt_succ hx
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hy 3)) (Nat.mul_le_mul_left 2 hxLe))
      (by decide)
  have hHeadG : ∀ x y, x < 2 → y ≤ 3 → 2 * (2 + y) + 2 * x < 18 := by
    intro x y hx hy
    have hxLe : x ≤ 1 := Nat.le_of_lt_succ hx
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hy 2)) (Nat.mul_le_mul_left 2 hxLe))
      (by decide)
  have hMain := nonBinary_menu_widening_shifts_nash_and_drops_continuation
    (R := 18) (c := 2) (M₁ := 2) (M₂ := 3) (by decide) hHead2 (by decide) (by decide)
  have hGate := nonBinary_reciprocal_gate_restores_viable_nash
    (R := 18) (c := 2) (M₁ := 2) (M₂ := 3) (κ := 19) (by decide) (by decide) hHeadG (by decide)
  exact ⟨hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1, hGate⟩

end Item12ScopePhaseBoundary.CruxAndInvarianceDissection

