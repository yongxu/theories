import BeforeAndAfter

/-! A required alternative history is constructed using actual
permitted allocations. A centre's initial number or a leaf's first
two numbers can each be freely chosen at fixed total. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open Division.Return.CommonField SharedDecision AtTheReceiver JointDecision.Raw.Four
open JointDecision.Field Division.Demo
noncomputable section

theorem allocate (w : Division.Values J) (way : Bool) (j : Places) (x y : ℤ) :
    ∃ v u, inherits w middle v ∧ inherits v none u ∧
      (family (lastStock way) middle u).data j = x ∧
      (j ≠ middleHere → (family (lastStock way) middle u).data middleHere = y) := by
  rcases j with _|(_|⟨⟨⟩⟩)
  · exact ⟨_,_,anyShare w _ (x+y),anyShare _ _ x,rfl,
      by simp [SharedDecision.family,place,middleHere,m,portion]⟩
  · exact ⟨_,_,anyShare w _ x,anyShare _ _ 0,by simp [SharedDecision.family,place,portion],
      fun no => (no rfl).elim⟩
  refine ⟨_,_,anyShare w _ (w middle-x),anyShare _ _ (w middle-x-y),?_,?_⟩ <;>
    simp [SharedDecision.family,place,portion,middleHere,m]

def traceAt (way : Bool) (u : Shares) (τ : Release) (votes : Places → Bool)
    (i : Places) (k : ℕ) :=
  let r := family (lastStock way) middle u
  Division.Return.CommonField.run r.rows r.data τ (notes votes) k i

theorem settle (way : Bool) (u : Shares) (τ : Release) (votes : Places → Bool)
    (i : Places) (quiet : votes i ≠ true) (k : ℕ)
    (big : firstRead middleHere i ≤ k+1) (all : reaches τ i votes (k+1)) :
    traceAt way u τ votes i (k+1) + 2 * traceAt way u τ votes i k =
      (∑ j, (family (lastStock way) middle u).data j) + ∑ j, notes votes j :=
  wholeSum way u τ quiet big all

theorem mimic (way route : Bool) (u : Shares) (τ : Release) (votes : Places → Bool)
    (i j : Places) (quiet : votes i ≠ true)
    (oldEnough : firstRead middleHere i ≤ firstRead middleHere j)
    (all : reaches τ i votes (firstRead middleHere j)) (w : Division.Values J)
    (sum : (∑ b, (family (lastStock way) middle u).data b) + ∑ b, notes votes b = w middle) :
    ∃ v t, inherits w middle v ∧ inherits v none t ∧
      ∀ k, traceAt way u τ votes i k = traceAt route t τ (noneRaised Places) j k := by
  let data := traceAt way u τ votes i
  obtain ⟨v,t,l,r,x,y⟩ := allocate w route j (data 0) (data 1)
  have total : (∑ b, (family (lastStock route) middle t).data b) +
      ∑ b, notes (noneRaised Places) b = w middle := by
    simp [SharedDecision.total l r,notes,noneRaised,WhoActs.request]
  have initial : traceAt route t τ (noneRaised Places) j 0 = data 0 := by
    simp [traceAt,Division.Return.CommonField.run,entry,notes,noneRaised,WhoActs.request,x]
  have second (neq : j ≠ middleHere) : traceAt route t τ (noneRaised Places) j 1 = data 1 := by
    simp [traceAt,Division.Return.CommonField.run,entry,notes,noneRaised,WhoActs.request,
      leaf (shape (goneAtD route) t) neq,y neq]
  refine ⟨v,t,l,r,?_⟩
  intro k
  induction k with
  | zero => exact initial.symm
  | succ k ih =>
    by_cases ok : firstRead middleHere j ≤ k + 1
    · have left := settle way u τ votes i quiet k (oldEnough.trans ok)
        (fun b h => (all b h).trans ok)
      have right := settle route t τ (noneRaised Places) j (by simp [noneRaised]) k ok
        (by simp [reaches,noneRaised])
      rw [sum,ih] at left
      rw [total] at right
      omega
    have diff : j ≠ middleHere := by rintro rfl;simp [firstRead] at ok
    simp [firstRead,diff] at ok
    have z : k = 0 := by omega
    subst k;exact (second diff).symm

end
end InTime.LastCrossing
