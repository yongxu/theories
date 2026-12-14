import FirstTwoReadings

/-! The same two comparisons work over all admissible timetables,
without knowing which one happened. One comparison looks back to
the earliest possible sum. The other uses the last two readings. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open Division.Return.CommonField SharedDecision AtTheReceiver JointDecision.Raw.Four
open Composite JointDecision.Attempts WhoActs
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {strict same : Bool} {c : ℤ} {τ : Release} {n : ℕ}

def totalWith (c : ℤ) (way e old : Bool) (votes : Places → Bool) : ℤ :=
  baseline way e + arriving way (if old then c else 0) + ∑ j, notes votes j

/-- Check only the leftover ambiguities at the first reading. An
objection reaching the actor later will change the final reading. -/
def clear (strict same : Bool) (c : ℤ) (τ : Release) :=
  ∀ i votes, votes i ≠ true → reaches τ i votes (firstFor same i) →
    ∀ way e old, refused old votes → ∀ route other,
      totalWith c way e old votes = baseline route other → strict = false ∧ e ≠ other

def atStep (info : View n) (k : ℕ) :=
  info.2 ⟨min k n,by omega⟩ + 2 * info.2 ⟨min (k-1) n,by omega⟩

def compareAt (d : Two G) (p q : Past) (k : ℕ) (info : View n) :=
  if info.1 = some true ∨ atStep info k ≠ atStep info n then none
  else interpret d p q (atStep info n)

def byReadings (same : Bool) (d : Two G) (p q : Past) (n : ℕ) : Rule Places G n :=
  fun i => compareAt d p q (firstFor same i)

theorem observed {K : Type} [Fintype K] (r : Situation Places K)
    (votes : Places → Bool) (i : Places) {k : ℕ} (byThen : k ≤ n) :
    atStep (SharedDecision.localView r τ n votes i) k = recent r.rows r.data τ (notes votes) 2 k i := by
  simp [atStep,SharedDecision.localView,recent,min_eq_left byThen,min_eq_left (show k-1 ≤ n by omega)]

theorem unchangedTotal {way e old : Bool} {votes : Places → Bool}
    (no : ¬refused old votes) : totalWith c way e old votes = baseline way e := by
  simp [refused] at no
  simp [totalWith,arriving,no.1,notes,request,no.2]

theorem canAct (fr : d.Free) (ne : p ≠ q) {way e old : Bool}
    {votes : Places → Bool} (sep : refused old votes → ∀ route other,
      totalWith c way e old votes = baseline route other → strict = false ∧ e ≠ other) :
    acceptable strict d (which p q e) (refused old votes)
      (interpret d p q (totalWith c way e old votes)) := by
  by_cases stop : refused old votes
  · rw [interpret]
    split
    next yes =>
      have good : strict = false ∧ e ≠ true :=
        yes.elim (fun y => sep stop true true y) (fun y => sep stop false true y)
      exact Or.inr ⟨stop,good.1,noChange fr ne _ _ good.2⟩
    split
    next yes =>
      have good := sep stop true false yes
      exact Or.inr ⟨stop,good.1,noChange fr ne _ _ good.2⟩
    exact stop
  rw [unchangedTotal stop,show refused old votes = False from propext (iff_false_intro stop)]
  cases way <;> cases e <;> exact taken fr p q _ _

theorem works (fr : d.Free) (ne : p ≠ q) (on : inReach τ n) (sep : clear strict same c τ) :
    answers strict d p q c τ (byReadings same d p q n) := by
  intro way e old w v u x y votes i r
  have own : τ i ≤ n := by simpa [distance] using on i i
  have given : (SharedDecision.localView r τ n votes i).1 = some (votes i) := by simp [SharedDecision.localView,own]
  change acceptable _ _ _ _ (compareAt _ _ _ _ _)
  rw [compareAt,given]
  by_cases yes : votes i = true
  · rw [if_pos (Or.inl (by rw [yes]))]
    exact Or.inr ⟨i,yes⟩
  have big := (validFirst same i).1
  have early := (validFirst same i).2.trans (length on)
  have later := big.trans early
  have last := wholeSum way u τ yes later (fun j _ => on i j)
  have sum : (∑ j, r.data j) = _ :=
    (SharedDecision.total x y (lastStock way)).trans (signed fr ne way e w _)
  have endVal : atStep (SharedDecision.localView r τ n votes i) n = totalWith c way e old votes := by
    rw [observed r votes i le_rfl,last]
    exact congrArg (· + ∑ j, notes votes j) sum
  rw [endVal]
  by_cases agree : atStep (SharedDecision.localView r τ n votes i) (firstFor same i) = totalWith c way e old votes
  · rw [if_neg (by simp [agree,yes])]
    have all : reaches τ i votes (firstFor same i) := by
      apply withoutLate way u τ yes big
      dsimp only
      rw [← observed (τ := τ) r votes i early,agree]
      exact congrArg (· + ∑ j, notes votes j) sum.symm
    exact canAct fr ne (sep i votes yes all way e old)
  rw [if_pos (Or.inr agree)]
  change refused old votes
  by_contra no
  apply agree
  have all : reaches τ i votes (firstFor same i) :=
    fun j h => (no (.inr ⟨j,h⟩)).elim
  rw [observed r votes i early,wholeSum way u τ yes big all]
  exact congrArg (· + ∑ j, notes votes j) sum

end
end InTime.LastCrossing
