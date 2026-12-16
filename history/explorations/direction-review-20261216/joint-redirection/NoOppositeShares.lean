import FirstAtEachPlace

/-! The uniform four-round lower bound uses arbitrary signed
allocations. Retain, on the unopposed histories alone, an elementary
lower bound satisfied when allocations preserve sign. The three-round
schedule can now be decoded without a role or a self test. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open Division.Return.CommonField SharedDecision AtTheReceiver JointDecision.Raw.Four
open Composite JointDecision.Attempts
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {τ : Release} {n : ℕ}

def screen (d : Two G) (p q : Past) (info : View n) :=
  if atStep info 1 < 3 * min 0 (atStep info n) then none else compareAt d p q 2 info

def lowerBound (v : Division.Values Places) :=
  ∀ j, min 0 (∑ i, v i) ≤ v j

omit [DecidableEq G] in
theorem stopAtCentre {info : View n}
    (more : atStep info 1 + 3 ≤ atStep info n) : screen d p q info = none := by
  unfold screen
  split
  · rfl
  next notLow =>
    have far : atStep info n < -1 ∨ 1 < atStep info n := by omega
    rw [compareAt]
    split
    · rfl
    rw [interpret,if_neg (by omega),if_neg (by omega)]

theorem restrictedReadings (fr : d.Free) (ne : p ≠ q) (time : fits false τ n)
    (way e old : Bool) (w : H → ℤ) {v : Division.Values (Option J)} {u : Shares}
    (x : JointDecision.Field.inherits (changed d p q way e w (if old then 3 else 0)) middle v)
    (y : JointDecision.Field.inherits v none u) (votes : Places → Bool) (i : Places)
    (noAmplification : ¬refused old votes → lowerBound (family (lastStock way) middle u).data) :
    let r := family (lastStock way) middle u
    acceptable true d (which p q e) (refused old votes)
      (screen d p q (localView r τ n votes i)) := by
  intro r
  let seen := localView r τ n votes i
  have on := ((window ..).mpr time).1
  have byNow : τ i ≤ n := by simpa [distance] using on i i
  have base : acceptable true d (which p q e) (refused old votes)
      (compareAt d p q (firstRead middleHere i) seen) :=
    oneReading fr ne time true way e old w v u x y votes i
  change acceptable _ _ _ _ (screen _ _ _ seen)
  by_cases yes : votes i = true
  · have myVote : seen.1 = some true := by simp [seen,localView,yes,byNow]
    simp only [screen,compareAt,myVote,true_or,if_true,ite_self]
    exact Or.inr ⟨i,yes⟩
  have last : atStep seen n = (∑ j, r.data j) + ∑ j, notes votes j :=
    terminal way u time yes
  have first : atStep seen 1 =
      if i = middleHere then (∑ j, r.data j) else r.data middleHere + 2 * r.data i :=
    firstValue way u time yes
  by_cases later : ∃ j, votes j = true
  · by_cases im : i = middleHere
    · rw [if_pos im] at first
      have extra := atLeastThree votes later
      rw [stopAtCentre (by omega)]
      exact Or.inr later
    rw [firstRead,if_neg im] at base
    rw [screen]
    split
    · exact Or.inr later
    exact base
  have z : ∑ j, notes votes j = 0 := by
    push Not at later
    simp [notes,WhoActs.request,later]
  rw [z,add_zero] at last
  rw [screen]
  split
  next low =>
    change refused old votes
    by_contra none
    have h := noAmplification none
    have a : min 0 (∑ j, r.data j) ≤ r.data i := h i
    have b : min 0 (∑ j, r.data j) ≤ r.data middleHere := h middleHere
    split_ifs at first <;> omega
  by_cases im : i = middleHere
  · rw [if_pos im] at first
    have same : atStep seen 2 = atStep seen n := silentAtTwo way u time i later
    have eq : compareAt d p q (firstRead middleHere i) seen = compareAt d p q 2 seen := by
      simp only [firstRead,if_pos im,compareAt,first,same,last]
    rw [← eq]; exact base
  rw [firstRead,if_neg im] at base
  exact base

end
end InTime.LastCrossing
