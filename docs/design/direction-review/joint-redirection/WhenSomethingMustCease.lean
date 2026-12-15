import WhichItemsAreAtRisk
import AReversibleQuestion

/-! Exact price of keeping any specified subset continually present
in the two-history problem. A path to the target and a path to a
question do not have to be compatible in general. Here one of them
can always be chosen to do both jobs. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s P : State G} {z : G}
    {n : ℕ} {L : Script G}

theorem untilMade (out : z ∉ s) (h : adding s L) (made : z ∈ run s L) :
    ∃ K, adding s K ∧ K.length < L.length ∧ z ∉ run s K ∧ canMake (run s K) z := by
  induction L generalizing s with
  | nil => exact (out made).elim
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,new,tail⟩ := h
    rw [run,inserted on new] at made
    by_cases hit : x*y = z
    · exact ⟨[],trivial,by simp,out,hit ▸ byThis on⟩
    have fresh : z ∉ insert (x*y) s := by simp [out,Ne.symm hit]
    obtain ⟨K,grow,k,no,can⟩ := ih fresh tail made
    refine ⟨(x,y)::K,⟨on,new,grow⟩,by simpa using k,?_,?_⟩ <;> rw [run,inserted on new]
    · exact no
    exact can

theorem afterGrowth (sub : P ⊆ s) (grow : adding s L) (cost : L.length + 2 ≤ n)
    (absent : z ∉ run s L) (able : canMake (run s L) z)
    (openNow : ¬blockedBy P (run s L) z) : restores P s z n := by
  exact makeBefore sub grow absent (by omega)
    (askFirst (sub.trans (sizeOf grow).2) absent openNow able (by omega))

/-- If z needs an intermediate at all, a last pair forming z
already supplies the means to discriminate without losing any
original item. It is not necessary to add a separate trial budget. -/
theorem neededIntermediate (sub : P ⊆ s) (out : z ∉ s)
    (late : ¬canMake s z) (time : sooner s {z} n) : restores P s z n := by
  obtain ⟨L,k,done⟩ := time
  obtain ⟨A,h,len,e⟩ := harvest (Subset.refl s) L
  have m : z ∈ run s A := by
    rw [e];exact mem_union.mpr (.inr (endSub _ _ (done (mem_singleton_self ..))))
  obtain ⟨K,ok,b,fresh,can⟩ := untilMade out h m
  exact afterGrowth sub ok (by omega) fresh can
    (opensBeforeProduct sub (sizeOf ok).2 late can)

/-- When z is already available in one step, any short
preparation of the question is compatible with making z. -/
theorem immediateProduct (sub : P ⊆ s) (can : canMake s z)
    (time : canExpose P s z n) : restores P s z n := by
  obtain ⟨L,k,out,yes⟩ := time
  obtain ⟨A,grow,b,eq⟩ := harvest (Subset.refl s) L
  rw [union_eq_right.mpr (startSub ..)] at eq
  obtain ⟨x,m,y,h,on,e⟩ := can
  have bigger := (sizeOf grow).2
  exact afterGrowth sub grow (by omega) (by rw [eq];exact out)
    ⟨x,bigger m,y,bigger h,on,e⟩ (by rw [eq];exact yes)

theorem bothNeeded (sub : P ⊆ s) (out : z ∉ s) :
    possibleWhile P s z n ↔ sooner s {z} n ∧ canExpose P s z n := by
  refine ⟨fun h => ⟨beforeLast out h,needsExposure sub out h⟩,?_⟩
  rintro ⟨time,expose⟩
  by_cases first : canMake s z
  · exact (immediateProduct sub first expose).weak
  exact (neededIntermediate sub out first time).weak

theorem mayRestore (sub : P ⊆ s) (out : z ∉ s) :
    restores P s z n ↔ possibleWhile P s z n := by
  refine ⟨restores.weak,?_⟩
  rw [bothNeeded sub out]
  rintro ⟨time,expose⟩
  by_cases first : canMake s z
  · exact immediateProduct sub first expose
  exact neededIntermediate sub out first time

end JointDecision.Attempts.Futures
