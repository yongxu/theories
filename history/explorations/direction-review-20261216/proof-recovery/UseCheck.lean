import ExplanatoryInquiry
import ExplanatorySupportChanges

/-!
Use the old events, costs, gate histories and acquisition. Distinguish
existence of a path from uniform selection of its suffix from a record.
The rule choosing a suffix is supplied here, not learned by the old process.
-/
namespace Recovery.UseCheck

open Generative Generative.ExplanatoryInquiry
open Generative.ExplanatoryVariation (GateState GateStep gates leftBlocked rightBlocked
  passedState release_left_then_pass release_right_then_pass probeWord)

abbrev Movement := Generative.ExplanatoryVariation.Event

def movements (word : List Event) : List Movement :=
  word.foldr (fun a rest => match a with
    | .gate e => e :: rest
    | .prepare | .readTarget | .readReference | .judge | .reverseChannel => rest) []

theorem project {s t : State} {w : List Event} (h : Trace inquiry s w t) :
    Trace gates s.gates (movements w) t.gates := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih =>
    cases step with
    | gate _ _ g => exact .cons g ih
    | _ => exact ih

/-- Replay the very same gate actions, leaving the inquiry records untouched. -/
theorem replay {g u : GateState} {w : List Movement} (h : Trace gates g w u)
    (s : State) (start : s.gates = g) :
    ∃ t, Trace inquiry s (w.map Event.gate) t ∧ t.gates = u ∧
      t.fuel = s.fuel ∧ t.judgment = s.judgment ∧ t.targetRead = s.targetRead ∧
      t.referenceRead = s.referenceRead := by
  induction h generalizing s with
  | nil => exact ⟨_, .nil s, start, rfl, rfl, rfl, rfl⟩
  | @cons a b _ e _ step _ ih =>
    subst a
    obtain ⟨t, ht, eqs⟩ := ih { s with gates := b, epoch := s.epoch + 1 } rfl
    exact ⟨t, .cons (.gate s e b step) ht, eqs⟩

theorem eraseInquiry {s t : State} {w : List Event} (h : Trace inquiry s w t) :
    ∃ u, Trace inquiry s ((movements w).map Event.gate) u ∧ u.gates = t.gates ∧
      u.fuel = s.fuel ∧ u.judgment = s.judgment ∧ u.targetRead = s.targetRead ∧
      u.referenceRead = s.referenceRead :=
  replay (project h) s rfl

theorem bypass :
    ∃ u, Trace inquiry cycleStart [.gate .releaseLeft, .gate .pass] u ∧
      u.gates = cycleFinish.gates ∧ u.fuel = 8 ∧ u.judgment = none ∧
      u.targetRead = none ∧ u.referenceRead = none :=
  eraseInquiry cycle_realized

/-- Choosing the wrong gate consumes the only support. -/
theorem stuck {l r : Bool} (closed : l = false ∨ r = false)
    {w : List Movement} {t : GateState}
    (h : Trace gates ⟨l, r, false, false⟩ w t) (passed : t.passed = true) : False := by
  cases h with
  | nil => cases passed
  | cons step _ =>
    cases step
    rcases closed with h | h <;> cases h

def Crosses (s : State) (w : List Event) :=
  ∃ t, Trace inquiry s w t ∧ t.gates.passed = true

def OneClosed (s : State) := s.gates = leftBlocked ∨ s.gates = rightBlocked

/-- Read the decision from its first physical movement. -/
def inferLeft (word : List Event) : Option Bool :=
  match movements word with
  | .releaseLeft :: _ => some false
  | .releaseRight :: _ => some true
  | .pass :: _ | [] => none

theorem decision {s : State} (one : OneClosed s) {w : List Event} (a : Crosses s w) :
    inferLeft w = some s.gates.leftOpen := by
  obtain ⟨u, hu, pu⟩ := a
  have x := project hu
  unfold inferLeft
  rcases one with g | g <;> rw [g] at x ⊢ <;> cases h : movements w with
  | nil =>
    rw [h] at x
    exact False.elim (Bool.false_ne_true ((congrArg GateState.passed (trace_nil_iff.mp x)).trans pu))
  | cons e rest =>
    rw [h] at x
    obtain ⟨m, hm, tail⟩ := trace_cons_iff.mp x
    cases hm <;> first
      | rfl
      | exact False.elim (stuck (.inl rfl) tail pu)
      | exact False.elim (stuck (.inr rfl) tail pu)

/-- This rules out any single word, even with further inquiry events. -/
theorem noCommon {s t : State} (left : s.gates = leftBlocked) (right : t.gates = rightBlocked)
    {w : List Event} (a : Crosses s w) (b : Crosses t w) : False := by
  have diff := Option.some.inj ((decision (.inl left) a).symm.trans (decision (.inr right) b))
  rw [left, right] at diff
  cases diff

/-- The two raw readings coincide even though different releases are needed. -/
theorem rawInsufficient (choose : Bool → List Event) (n : Nat) :
    let a := initial leftBlocked false n
    let b := initial rightBlocked true n
    ¬ (Crosses a (choose (targetSignal a)) ∧ Crosses b (choose (targetSignal b))) :=
  fun h => noCommon (s := initial leftBlocked false n) (t := initial rightBlocked true n)
    rfl rfl h.1 h.2

def route : Option Bool → List Event
  | some bit => (probeWord (!bit)).map Event.gate
  | none => []

theorem follow {s : State} (one : OneClosed s) :
    ∃ t, Trace inquiry s (route (some s.gates.leftOpen)) t ∧
      t.gates = passedState ∧ t.fuel = s.fuel := by
  have h : Trace gates s.gates (probeWord (!s.gates.leftOpen)) passedState := by
    rcases one with e | e
    · rw [e]; exact release_left_then_pass
    · rw [e]; exact release_right_then_pass
  obtain ⟨t, ht, endGate, endFuel, _⟩ := replay h s rfl
  exact ⟨t, ht, endGate, endFuel⟩

open Generative.KnowledgeCorrespondence (ExactOn Resolves exact_possible_iff_resolves)

section
variable {H : Type u} {E : Type v} (D : H → Prop) (atChoice : H → State) (read : H → E)

/-- The rule commits to the whole suffix at this point. Both transformations
are explicit. Neither constructs a rule from a bare separation property. -/
theorem actionIffDecoder (one : ∀ h, D h → OneClosed (atChoice h)) :
    (∃ choose : E → List Event, ∀ h, D h → Crosses (atChoice h) (choose (read h))) ↔
      ∃ decode, ExactOn D read (fun h => (atChoice h).gates.leftOpen) decode := by
  constructor
  · rintro ⟨choose, works⟩
    exact ⟨fun e => inferLeft (choose e), fun h hh => decision (one h hh) (works h hh)⟩
  · rintro ⟨decode, correct⟩
    refine ⟨fun e => route (decode e), fun h hh => ?_⟩
    change Crosses (atChoice h) (route (decode (read h)))
    rw [correct h hh]
    obtain ⟨t, ht, gate, _⟩ := follow (one h hh)
    exact ⟨t, ht, congrArg GateState.passed gate⟩

/-- This further existential step invokes the historical noncomputable decoder. -/
theorem actionIffSeparation (one : ∀ h, D h → OneClosed (atChoice h)) :
    (∃ choose : E → List Event, ∀ h, D h → Crosses (atChoice h) (choose (read h))) ↔
      Resolves D read (fun h => (atChoice h).gates.leftOpen) :=
  (actionIffDecoder D atChoice read one).trans (exact_possible_iff_resolves _ _ _)
end

def onRecord (s : State) := route (s.judgment.map Receipt.bit)

/-- A valid *current* judgment can supply the input of the external rule. -/
theorem current {s : State} (one : OneClosed s) (ok : Valid s)
    {r : Receipt} (written : s.judgment = some r) (fresh : r.epoch = s.epoch) :
    ∃ t, Trace inquiry s (onRecord s) t ∧ t.gates = passedState ∧ t.fuel = s.fuel := by
  unfold onRecord
  rw [written]
  change ∃ t, Trace inquiry s (route (some r.bit)) t ∧ _
  rw [current_judgment_correct ok written fresh]
  exact follow one

/-- This rule reads the first judgment immediately after normal acquisition.
The initial state need not be valid: the four actions overwrite those records. -/
theorem useRecord (s : State) (one : OneClosed s) (n : Nat) (fuel : s.fuel = n + 4) :
    ∃ m t, Trace inquiry s acquisition m ∧ Trace inquiry m (onRecord m) t ∧
      t.gates = passedState ∧ t.fuel = n := by
  obtain ⟨t, ht, gate, left⟩ := current (s := acquired s n) one
    (acquisition_repairs_records s n) (acquired_record_exact s n) rfl
  exact ⟨acquired s n, t, acquisition_realized s n fuel, ht, gate, left⟩

/-- Same initial state and rule. Bad preparation can give a fresh but wrong
bit. Taking the first suggested action then prevents *every* normal suffix
from crossing. -/
theorem badReference :
    let s := initial leftBlocked false 4
    let m := wrongReferenceEnd
    Trace faultyInquiry s acquisition m ∧
      m.judgment = some ⟨m.epoch, true⟩ ∧
      onRecord m = [.gate .releaseRight, .gate .pass] ∧
      ∃ u, inquiry.step m (.gate .releaseRight) u ∧
        u.gates.support = false ∧ ∀ w, ¬ Crosses u w := by
  refine ⟨bad_preparation_from_valid_start, wrong_reference_can_mislead.2.1, rfl,
    _, .gate _ _ _ (.releaseRight false true false), rfl, ?_⟩
  rintro w ⟨t, run, passed⟩
  exact stuck (.inl rfl) (project run) passed

/-- With the already open case admitted, the same chosen word succeeds for
both states, even though a constant reading cannot recover the original bit. -/
theorem successWithoutRecovery :
    let start (b : Bool) := initial ⟨b, true, true, false⟩ false 0
    (∃ choose : Unit → List Event, ∀ b, Crosses (start b) (choose ())) ∧
    ¬ ∃ decode, ExactOn (fun _ : Bool => True) (fun _ => ()) (fun b => (start b).gates.leftOpen)
        decode := by
  intro start
  constructor
  · refine ⟨fun _ => [.gate .releaseLeft, .gate .pass], fun b => ?_⟩
    have run : Trace gates (start b).gates [.releaseLeft, .pass] passedState := by
      cases b
      · exact release_left_then_pass
      · exact Generative.ExplanatoryVariation.already_open_probe_also_succeeds
    obtain ⟨t, ht, endGate, _⟩ := replay run (start b) rfl
    exact ⟨t, ht, congrArg GateState.passed endGate⟩
  · rintro ⟨decode, correct⟩
    have h := (correct false trivial).symm.trans (correct true trivial)
    exact Bool.false_ne_true (Option.some.inj h)

open Generative.ExplanatoryStablePlans (Position guarded unbounded_schedule_certificate
  after_every_history_can_complete)

/-- Another old example. Admissible at every moment and completed at none. -/
theorem alwaysReady :
    ∃ states : Nat → Position Nat, ∃ events : Nat → Generative.ExplanatoryStablePlans.Event Nat,
      (∀ n, guarded.step (states n) (events n) (states (n + 1))) ∧
      ∀ n, (states n).remaining = [0] ∧
        ∃ t, Trace guarded (states n) [.advance] t ∧ t.remaining = [] := by
  obtain ⟨states, events, ok, steps, pending⟩ :=
    Generative.ExplanatorySupportChanges.never_finishing_schedule
  refine ⟨states, events, steps, fun n => ⟨pending n, ?_⟩⟩
  have now := unbounded_schedule_certificate states events ok steps n
  obtain ⟨t, run, empty, _⟩ := after_every_history_can_complete now (.nil _)
  rw [pending n] at run
  exact ⟨t, run, empty⟩

/-- Reuse the prepared standard after opening, not its out-of-date reading.
The second inquiry of the historical cycle can omit its preparation. -/
theorem reuseAfterOpening :
    let recheck : List Event := [.readReference, .readTarget, .judge]
    ∃ m t, Trace inquiry cycleOpened recheck m ∧ Valid m ∧
      m.judgment = some ⟨m.epoch, true⟩ ∧
      inquiry.step m (.gate .pass) t ∧ t = {cycleFinish with fuel := 1} := by
  intro recheck
  have first := valid_trace (initial_valid _ _ _) cycle_first_acquisition
  have opened := valid_step first cycle_changes_target
  let read := {cycleOpened with
    referenceRead := some ⟨cycleOpened.epoch, referenceSignal cycleOpened false⟩, fuel := 3}
  have reread : inquiry.step cycleOpened .readReference read :=
    .readReference _ 3 false rfl rfl
  have last := reference_reuse_realized (valid_step opened reread) 1 rfl
    (r := ⟨cycleOpened.epoch, referenceSignal cycleOpened false⟩) rfl rfl
  have run : Trace inquiry cycleOpened recheck (refreshed read 1) := .cons reread last
  exact ⟨_, _, run, valid_trace opened run, rfl, .gate _ _ _ (.pass false), rfl⟩

#print axioms project
#print axioms replay
#print axioms eraseInquiry
#print axioms bypass
#print axioms stuck
#print axioms decision
#print axioms noCommon
#print axioms rawInsufficient
#print axioms follow
#print axioms actionIffDecoder
#print axioms actionIffSeparation
#print axioms current
#print axioms useRecord
#print axioms badReference
#print axioms successWithoutRecovery
#print axioms alwaysReady
#print axioms reuseAfterOpening
end Recovery.UseCheck
