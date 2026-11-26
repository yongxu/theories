/-!
AI-written. A finite serial service plan uses one clock. Before serving an
item, the worker waits for its evidence to be ready and needs its permission.
The resulting model receipt names the job and its completion time. Reading
that event as an actual recipient's acknowledgement is an application premise.
-/
namespace OwedSchedule

structure Resources (Job : Type) where
  permit : Job → Bool
  readyAt : Job → Nat
  duration : Job → Nat

def finishAt {Job : Type} (r : Resources Job) (start : Nat) (j : Job) : Nat :=
  max start (r.readyAt j) + r.duration j

/-- Scheduling the next item uses the previous item's completion time. -/
def execute {Job : Type} (r : Resources Job) (start : Nat) :
    List Job → Option (List (Job × Nat))
  | [] => some []
  | j :: tail =>
    match r.permit j with
    | false => none
    | true =>
      let t := finishAt r start j
      match execute r t tail with
      | none => none
      | some rest => some ((j, t) :: rest)

/-- Check each occupied slot against its own absolute deadline. -/
def Slots {Job : Type} (due : Job → Nat) (r : Resources Job) (start : Nat) : List Job → Prop
  | [] => True
  | j :: tail =>
    r.permit j = true ∧ finishAt r start j ≤ due j ∧ Slots due r (finishAt r start j) tail

/-- One execution covers all currently owed work. Extra authorised items are
allowed, and no item may occur twice. -/
def Good {Job : Type} (due : Job → Nat) (owed : Job → Prop) (r : Resources Job)
    (start : Nat) (plan : List Job) : Prop :=
  plan.Nodup ∧ ∃ receipts, execute r start plan = some receipts ∧
    ∀ j, owed j → ∃ t, (j, t) ∈ receipts ∧ t ≤ due j

def Certificate {Job : Type} (due : Job → Nat) (owed : Job → Prop) (r : Resources Job)
    (start : Nat) (plan : List Job) : Prop :=
  plan.Nodup ∧ (∀ j, owed j → j ∈ plan) ∧ Slots due r start plan

/-- Slot checks construct the receipt list of the executable plan. -/
theorem slots_execute {Job : Type} {due : Job → Nat} {r : Resources Job}
    {start : Nat} {plan : List Job} (fits : Slots due r start plan) :
    ∃ receipts, execute r start plan = some receipts ∧
      ∀ j, j ∈ plan → ∃ t, (j, t) ∈ receipts ∧ t ≤ due j := by
  induction plan generalizing start with
  | nil =>
    exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons j tail ih =>
    obtain ⟨enabled, timely, rest⟩ := fits
    obtain ⟨rs, run, served⟩ := ih rest
    refine ⟨(j, finishAt r start j) :: rs, ?_, ?_⟩
    · unfold execute
      rw [enabled]
      dsimp only
      rw [run]
    · intro k hk
      cases hk with
      | head => exact ⟨_, List.Mem.head _, timely⟩
      | tail _ h =>
        obtain ⟨t, hr, ht⟩ := served k h
        exact ⟨t, List.Mem.tail _ hr, ht⟩

theorem good_of_slots {Job : Type} {due : Job → Nat} {owed : Job → Prop}
    {r : Resources Job} {start : Nat} {plan : List Job} (once : plan.Nodup)
    (covered : ∀ j, owed j → j ∈ plan) (fits : Slots due r start plan) :
    Good due owed r start plan := by
  obtain ⟨rs, run, receipts⟩ := slots_execute fits
  exact ⟨once, rs, run, fun j h => receipts j (covered j h)⟩

theorem Certificate.good {Job : Type} {due : Job → Nat} {owed : Job → Prop}
    {r : Resources Job} {start : Nat} {plan : List Job}
    (cert : Certificate due owed r start plan) : Good due owed r start plan :=
  good_of_slots cert.1 cert.2.1 cert.2.2

/-- In a successful execution the sequence of acknowledged names is exactly
the schedule. In particular a no-duplicate schedule acknowledges each
scheduled item just once. -/
theorem execute_names {Job : Type} {r : Resources Job} {start : Nat}
    {plan : List Job} {receipts : List (Job × Nat)} (run : execute r start plan = some receipts) :
    receipts.map Prod.fst = plan := by
  induction plan generalizing start receipts with
  | nil =>
    cases run
    rfl
  | cons j tail ih =>
    unfold execute at run
    cases enabled : r.permit j with
    | false =>
      rw [enabled] at run
      contradiction
    | true =>
      rw [enabled] at run
      dsimp only at run
      cases h : execute r (finishAt r start j) tail with
      | none =>
        rw [h] at run
        contradiction
      | some rs =>
        rw [h] at run
        cases run
        exact congrArg (List.cons j) (ih h)

end OwedSchedule
