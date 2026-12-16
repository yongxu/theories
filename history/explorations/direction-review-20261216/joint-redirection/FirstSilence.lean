import OutOfReach
import LeftUnheard

/-! Two questions on the same four-site growth: who can interrupt
a recurrent path, and who can still act at the interruption? -/
set_option autoImplicit false
namespace Division.Return.GroupOfFour
open JointDecision.Field
open Amount

/-- The only nonzero contributions are at the first sender and the
site never tried by skipped. -/
def opposing (i : Sites) : ℤ :=
  (if i = center then 1 else 0) - if i = last then 1 else 0

theorem possible : Distributed initial opposing ∧ ∃ w, datum initial w = opposing := by
  have good : JointDecision.Field.balanced opposing := by
    simp [JointDecision.Field.balanced,opposing,Finset.sum_sub_distrib]
  exact ⟨origin.mpr ⟨formed.1.formed,good⟩,(formed.2.1.range _).mpr good⟩

theorem amount (s : ℕ → Sites) (n : ℕ) :
    ∑ i ∈ seen center second s n, opposing i =
      if ∃ j, j < n ∧ s j = last then 0 else 1 := by
  classical
  have d : last ≠ center := by decide
  have e : last ≠ second := by decide
  have mem : center ∈ seen center second s n := (seenIff ..).mpr (.inl rfl)
  have old : last ∈ seen center second s n ↔ ∃ j, j < n ∧ s j = last := by
    simp only [seenIff,d,e,false_or]
  simp only [opposing,Finset.sum_sub_distrib,Finset.sum_ite_eq',mem,if_true]
  by_cases p : ∃ j, j < n ∧ s j = last <;> simp [old,p]

theorem asLongAs (s : ℕ → Sites) :
    ongoing (starts initial center second opposing) s ↔
      beyondTwo s ∧ ∀ t, s t ≠ last := by
  rw [fromInput formed.2.2 (by decide) (by decide : opposing center ≠ 0)]
  simp_rw [amount]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h t ht
    exact h (t+1) (if_pos ⟨t,by omega,ht⟩)
  · intro omitLast n
    exact (if_neg (show ¬∃ j, j < n ∧ s j = last by
      rintro ⟨j,_,q⟩;exact omitLast j q)).trans_ne (by decide)

theorem foreverWithout : ongoing (starts initial center second opposing) skipped :=
  (asLongAs _).mpr ⟨rotates (by decide) (by decide) (by decide),notInvited⟩

theorem firstVisit {s : ℕ → Sites} {n : ℕ} (was : ∀ j, j < n → s j ≠ last) (now : s n = last) :
    firstTie center second opposing s (n+1) := by
  constructor
  · rw [amount];exact if_pos ⟨n,by omega,now⟩
  intro k lt
  have absent : ¬∃ j, j < k ∧ s j = last := by
    rintro ⟨j,l,e⟩;exact was j (by omega) e
  rw [amount,if_neg absent];decide

end Division.Return.GroupOfFour
