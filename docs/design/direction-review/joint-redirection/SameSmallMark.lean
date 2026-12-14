import OneSharedHistory

/-! Use the very same +3 for all objections. If an additional
objection is folded into the first sum, it can hide the old one,
regardless of how long we keep listening. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open SharedDecision Division.Return.CommonField Division.Demo WhoActs
open Composite JointDecision.Attempts
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {strict same : Bool} {τ : Release} {n : ℕ}

def afterFirst (same : Bool) (τ : Release) :=
  ∀ i j, j ≠ i → firstFor same i < τ j + distance middleHere j i

theorem plusThree (strict same : Bool) (τ : Release) :
    clear strict same 3 τ ↔ afterFirst same τ := by
  constructor
  · intro yes i j ji
    by_contra late
    have one : ∑ k, notes (only j) k = 3 := by
      rw [Finset.sum_eq_single j]
      · simp [notes,only,request]
      · intro b _ bj;simp [notes,only,request,bj]
      simp
    have all : reaches τ i (only j) (firstFor same i) := by
      intro b e
      have : b = j := by simpa [only] using e
      subst b; omega
    have h := yes i (only j) (by simp [only,Ne.symm ji]) all true true true
      (Or.inl rfl) true true (by simp [totalWith,one,baseline,arriving])
    exact h.2 rfl
  intro wait i votes quiet all way e old stop route other eq
  have silent : votes = noneRaised Places := by
    funext j
    apply Bool.eq_false_iff.mpr
    intro h
    have ji : j ≠ i := by rintro rfl;contradiction
    exact (wait i j ji).not_ge (all j h)
  have before : old = true := stop.resolve_right (by simp [silent,noneRaised])
  subst old
  simp [totalWith,silent,noneRaised,notes,request,baseline,arriving] at eq
  split_ifs at eq <;> omega

def fits (same : Bool) (τ : Release) (n : ℕ) :=
  (if same then 2 else 1) ≤ τ a ∧ 2 ≤ τ m ∧ (if same then 2 else 1) ≤ τ b ∧
  τ a + 2 ≤ n ∧ τ m + 1 ≤ n ∧ τ b + 2 ≤ n

theorem window (same : Bool) (τ : Release) (n : ℕ) :
    inReach τ n ∧ afterFirst same τ ↔ fits same τ n := by
  have unit (p : Unit → Prop) : (∀ x, p x) ↔ p () := ⟨fun h => h (),fun h _ => h⟩
  cases same <;>
    simp [inReach,informed,afterFirst,firstFor,firstRead,distance,middleHere,
      fits,a,m,b,Places,I,Option.forall,unit] <;> omega

theorem sameObjection (fr : d.Free) (ne : p ≠ q) :
    (∃ f : Rule Places G n, (same = true → anonymous f) ∧ answers strict d p q 3 τ f) ↔
      fits same τ n := by
  rw [whenPossible fr ne,plusThree,window]

/-- This one policy needs neither schedule nor realized direction. -/
theorem oneReading (fr : d.Free) (ne : p ≠ q) (yes : fits same τ n) (strict : Bool) :
    answers strict d p q 3 τ (byReadings same d p q n) := by
  obtain ⟨on,wait⟩ := (window same τ n).mpr yes
  exact works fr ne on ((plusThree ..).mpr wait)

end InTime.LastCrossing
