import TurnCost

/-! The listener starts with the visit but gets no end mark. For
either meaning it has to commit by the last live sign that arrives.
A strictly alternating record can extend another such record. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem plain_prefix (xs ys : List Bool) (size : xs.length ≤ ys.length)
    (a : listen none xs = none) (b : listen none ys = none) (same : xs.head? = ys.head?) :
    ∃ u : List Bool, ys = xs++u := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      simp only [List.head?_cons,Option.some.injEq] at same
      subst y
      rw [head_repeat] at a b
      rw [List.length_cons,List.length_cons] at size
      by_cases z : xs = []
      · exact ⟨ys,by rw [z]; rfl⟩
      have a0 : xs.head? ≠ none := by simpa using z
      have b0 : ys.head? ≠ none := by
        intro e
        have v : ys = [] := by simpa using e
        simp [v] at size
        contradiction
      have ne := a.1
      have nf := b.1
      have eq : xs.head? = ys.head? := by
        rcases m : xs.head? with _|(_|_) <;> rcases n : ys.head? with _|(_|_) <;>
          cases x <;> first | rfl | simp [m,n] at ne nf a0 b0
      obtain ⟨u,rfl⟩ := ih ys (by omega) a.2 b.2 eq
      exact ⟨u,rfl⟩

theorem count_places (zs : List Int) (base n : Nat)
    (covers : ∀ i : Nat, base ≤ i → i < base+n → (i : Int) ∈ zs) : n ≤ zs.length := by
  induction n generalizing zs with
  | zero => omega
  | succ n ih =>
    have top := covers (base+n) (by omega) (by omega)
    have rest := ih (zs.erase (↑(base+n) : Int)) (by
      intro i lo hi
      rw [List.mem_erase_of_ne (by omega)]
      exact covers i lo (by omega))
    have nonempty : zs.length ≠ 0 := by intro z; rw [List.eq_nil_of_length_eq_zero z] at top; contradiction
    rw [List.length_erase_of_mem top] at rest
    omega

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
