import TwoTraces

/-! An extra channel on the two existing signatures. Each sender
attaches the same payload to every delivery. The vote is still a yes.
Only arrivals by the setting deadline can control the readout. -/
set_option autoImplicit false
namespace InTime
open JointDecision JointDecision.Attempts JointDecision.Raw
open JointDecision.Raw.Four (J fromA first last fork)
open RosterRevoke

abbrev Background := Division.Values J
abbrev Tags (X : Type) := (Trace → X) × (Trace → X)
abbrev Mail (X : Type) := Option X × Option X

/-- Only the first three slots are used. Repeated delivery does not
produce a second observation. -/
def arrived (j : Nat) (t : Bool) (who : Nat) :=
  ((AfterDeparture.schedule t).take (min j 3)).any fun
    | .arrived i => i == who
    | _ => false

def mail {X : Type} (tags : Tags X) (j : Nat) (t : Bool) (v : Background) (x : ℤ) : Mail X :=
  (if arrived j t 1 then some (tags.1 (receipt first v x)) else none,
   if arrived j t 3 then some (tags.2 (receipt last v x)) else none)

def signals {X : Type} (tags : Tags X) (j : Nat) (x : ℤ) : Set (Mail X) :=
  {s | ∃ t v, mail tags j t v x = s}

theorem observed {X : Type} (tags : Tags X) (j : Nat) (x : ℤ) :
    (signals tags j x).Nonempty := ⟨_, false, 0, rfl⟩

/-- In the slower schedule even an unbounded payload from the first
site leaves an ambiguity. Both histories have the same background. -/
theorem earlyCollision {X : Type} (tags : Tags X) {j : Nat} (early : j < 3) :
    ∃ s, s ∈ signals tags j 1 ∧ s ∈ signals tags j 0 := by
  have absent : arrived j false 3 = false := by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  refine ⟨_, ⟨false, 0, rfl⟩, false, 0, ?_⟩
  have eq : receipt first 0 1 = receipt first 0 0 := fork.firstSame _ _
  simp [mail, absent, eq]

def bits : Tags Bool :=
  (fun b => decide (early b % 2 = 0), fun c => decide (lateChange c % 2 = 0))

private theorem completeMail {j : Nat} (ready : 3 ≤ j) (t : Bool) (v : Background) (x : ℤ) :
    mail bits j t v x =
      (some (decide (v fromA % 2 = 0)), some (decide ((v fromA + x) % 2 = 0))) := by
  have both : arrived j t 1 = true ∧ arrived j t 3 = true := by
    unfold arrived
    rw [min_eq_right ready]
    cases t <;> decide
  simp only [mail, both.1, both.2, if_true, bits, receipt, fork.before, fork.later]

/-- The controller compares the two bits. Its default on absent mail
will not be used once both signatures have arrived. -/
def shortCase (s : Mail Bool) := decide (s.1 ≠ s.2)

theorem decode {j : Nat} (ready : 3 ≤ j) {x : ℤ} (allowed : x = 0 ∨ x = 1)
    {s : Mail Bool} (got : s ∈ signals bits j x) : shortCase s = decide (x = 1) := by
  obtain ⟨t, v, rfl⟩ := got
  rw [shortCase, completeMail ready]
  rcases allowed with rfl | rfl
  · simp
  · simp only [ne_eq, Option.some.injEq, decide_eq_decide, decide_true,
      decide_eq_true_eq]
    omega

theorem separatesAt (j : Nat) :
    (∀ s ∈ signals bits j 1, s ∉ signals bits j 0) ↔
      ∀ t, OneWindow.byTime late 2 (AfterDeparture.schedule t) j JointPoll.all := by
  rw [hearingCost]
  constructor
  · intro sep
    by_contra! h
    obtain ⟨s, a, b⟩ := earlyCollision bits h
    exact sep s a b
  · intro ready s a b
    have eq := (decode ready (.inr rfl) a).symm.trans (decode ready (.inl rfl) b)
    contradiction

end InTime
