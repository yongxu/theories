import OwedResponse

/-!
AI-written. Two named clients use one nonpreemptive server. Every reservation
takes one tick, and the next reservation starts on the clock left by the last.
Both permits are open. Only deadlines or evidence readiness vary.
-/
namespace OwedExamples

open OwedSchedule

def unitServer (ready : Bool → Nat) : Resources Bool where
  permit _ := true
  readyAt := ready
  duration _ := 1

private theorem head_receipts {ready : Bool → Nat} {start : Nat} {j : Bool}
    {rest : List Bool} {rs : List (Bool × Nat)}
    (run : execute (unitServer ready) start (j :: rest) = some rs) :
    ∃ tail, execute (unitServer ready) (finishAt (unitServer ready) start j) rest = some tail ∧
      rs = (j, finishAt (unitServer ready) start j) :: tail := by
  let finish := finishAt (unitServer ready) start j
  unfold execute at run
  rw [show (unitServer ready).permit j = true from rfl] at run
  dsimp only at run
  cases result : execute (unitServer ready) finish rest with
  | none => rw [result] at run; contradiction
  | some tail =>
    rw [result] at run
    exact ⟨tail, rfl, (Option.some.inj run).symm⟩

private theorem receipt_after {ready : Bool → Nat} {start : Nat} {plan : List Bool}
    {rs : List (Bool × Nat)} {client : Bool} {t : Nat}
    (run : execute (unitServer ready) start plan = some rs) (seen : (client, t) ∈ rs) :
    start < t := by
  induction plan generalizing start rs with
  | nil => cases run; cases seen
  | cons j rest ih =>
    obtain ⟨_, next, rfl⟩ := head_receipts run
    have first : start < finishAt (unitServer ready) start j :=
      Nat.lt_succ_of_le (Becoming.CoreHelpers.le_natMax_left start (ready j))
    cases seen with
    | head => exact first
    | tail _ later => exact Nat.lt_trans first (ih next later)

/-- Even an arbitrarily long tail cannot fit a distinct client's unit slot
before the head finishes. The argument does not enumerate candidate schedules. -/
private theorem misses_after_head {due ready : Bool → Nat} {j k : Bool} {rest : List Bool}
    (different : k ≠ j) (tooLate : due k ≤ finishAt (unitServer ready) 0 j) :
    ¬ Good due (fun _ => True) (unitServer ready) 0 (j :: rest) := by
  intro good
  obtain ⟨_, rs, run, all⟩ := good
  obtain ⟨t, hit, within⟩ := all k trivial
  obtain ⟨_, next, rfl⟩ := head_receipts run
  cases hit with
  | head => exact different rfl
  | tail _ later =>
    exact (Nat.not_lt_of_ge (Nat.le_trans within tooLate)) (receipt_after next later)

private theorem empty_misses (due ready : Bool → Nat) :
    ¬ Good due (fun _ => True) (unitServer ready) 0 [] := by
  intro good
  obtain ⟨_, rs, run, cover⟩ := good
  cases run
  obtain ⟨_, hit, _⟩ := cover false trivial
  cases hit

/-- The two named claims are each timely on their own, yet no one authorized
serial schedule can acknowledge them both by tick one. -/
theorem individually_timely_but_not_joint :
    (∀ j : Bool, Good (fun _ => 1) (fun k => k = j) (unitServer (fun _ => 0)) 0 [j]) ∧
    ¬ ∃ plan, Good (fun _ => 1) (fun _ => True) (unitServer (fun _ => 0)) 0 plan := by
  constructor
  · intro j
    apply good_of_slots
    · exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
    · intro k eq; cases eq; exact List.Mem.head _
    · exact ⟨rfl, Nat.le_refl 1, trivial⟩
  · intro ⟨plan, good⟩
    cases plan with
    | nil => exact empty_misses _ _ good
    | cons j rest =>
      cases j with
      | false => exact misses_after_head (k := true) (by decide) (Nat.le_refl 1) good
      | true => exact misses_after_head (k := false) (by decide) (Nat.le_refl 1) good

def staggeredDue (j : Bool) : Nat := if j then 2 else 1

/-- One additional tick for the second named claim now permits both. -/
theorem jointly_timely_staggered :
    Good staggeredDue (fun _ => True) (unitServer (fun _ => 0)) 0 [false, true] := by
  apply good_of_slots (by decide)
  · intro j _; cases j
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  · exact ⟨rfl, Nat.le_refl 1, rfl, Nat.le_refl 2, trivial⟩

/-- A hidden bit says which client's usable evidence first arrives at tick one. -/
def readyIn (late j : Bool) : Nat := if late == j then 1 else 0

def orderFor : Bool → List Bool
  | false => [true, false]
  | true => [false, true]

/-- In both worlds the same two clients can be served by tick two if the
order may depend on which evidence is ready. No fixed order works in both. -/
theorem statewise_joint_but_no_common_order :
    (∀ world, Good (fun _ => 2) (fun _ => True) (unitServer (readyIn world)) 0 (orderFor world)) ∧
    ¬ ∃ plan, ∀ world, Good (fun _ => 2) (fun _ => True) (unitServer (readyIn world)) 0 plan := by
  constructor
  · intro world; cases world
    · apply good_of_slots (by decide)
      · intro j _; cases j
        · exact List.Mem.tail _ (List.Mem.head _)
        · exact List.Mem.head _
      · exact ⟨rfl, by decide, rfl, by decide, trivial⟩
    · apply good_of_slots (by decide)
      · intro j _; cases j
        · exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.head _)
      · exact ⟨rfl, by decide, rfl, by decide, trivial⟩
  · intro ⟨plan, works⟩
    cases plan with
    | nil => exact empty_misses _ _ (works false)
    | cons j rest =>
      cases j with
      | false => exact misses_after_head (k := true) (by decide) (Nat.le_refl 2) (works false)
      | true => exact misses_after_head (k := false) (by decide) (Nat.le_refl 2) (works true)

open OwedResponse

private def correlatedProfile (w : Bool) : Profile Unit where
  owed _ := True
  start := 0
  resources := {
    permit := fun _ => true
    readyAt := fun _ => if w then 0 else 1
    duration := fun _ => if w then 2 else 1 }

/-- The one-job plan always finishes at two. Combining the maximum readiness
and duration from different worlds gives at least three for any envelope. -/
theorem common_plan_without_certifiable_envelope :
    (∀ w, Good (fun _ => 2) (correlatedProfile w).owed (correlatedProfile w).resources 0 [()]) ∧
    (∀ envelope : Profile Unit, (∀ w, Covers (correlatedProfile w) envelope) →
      ¬ ∃ plan, Certificate (fun _ => 2) envelope.owed envelope.resources envelope.start plan) := by
  constructor
  · intro w
    refine good_of_slots (.cons (fun _ h => nomatch h) .nil) (fun () _ => .head _) ?_
    cases w <;> exact ⟨rfl, Nat.le_refl 2, trivial⟩
  · intro envelope covers
    have demanded : envelope.owed () := (covers false).owed () trivial
    have ready : 1 ≤ envelope.resources.readyAt () := (covers false).resources.ready ()
    have duration : 2 ≤ envelope.resources.duration () := (covers true).resources.duration ()
    have earliest : 3 ≤ finishAt envelope.resources envelope.start () :=
      Nat.add_le_add (Nat.le_trans ready
        (Becoming.CoreHelpers.le_natMax_right envelope.start (envelope.resources.readyAt ()))) duration
    intro ⟨plan, certificate⟩
    cases plan with
    | nil => exact nomatch certificate.2.1 () demanded
    | cons j _ =>
      cases j
      exact Nat.not_succ_le_self 2 (Nat.le_trans earliest certificate.2.2.2.1)

end OwedExamples
