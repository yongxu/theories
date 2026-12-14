import WhenItArrives

/-! Who can notice a change? The schedule and times are fixed.
Even the entire sequence of settled local readings may agree. -/
set_option autoImplicit false
namespace Division.Return.Inward
open OpenContact
variable {I K : Type} [Fintype K] [DecidableEq I]
  {r : State I K} {m a : I} {z w : Values I}
  {s : ℕ → I × I} {τ : I → ℕ}

theorem outsideAlone (h : Hub r.rows m) (am : a ≠ m) (eq : z a = w a)
    (s : ℕ → I × I) (τ : I → ℕ) (n : ℕ) :
    (run r s τ z n).data a = (run r s τ w n).data a := by
  induction n with
  | zero => simp [run,addHere,eq]
  | succ n ih =>
    have one : Hub (run r s τ z n).rows m := by rw [rows h];exact h
    have two : Hub (run r s τ w n).rows m := by rw [rows h];exact h
    simp only [run,addHere,outsideReading one am,outsideReading two am,ih,eq]

theorem equalBefore (h : Hub r.rows m) (eq : ∀ i, i ≠ a → z i = w i)
    (n : ℕ) (lost : ¬served s a m (τ a) n) (i : I) (away : i ≠ a ∨ n < τ a) :
    (run r s τ z n).data i = (run r s τ w n).data i := by
  have entry (i : I) (k : ℕ) (kaway : i ≠ a ∨ k < τ a) :
      (if τ i = k then z i else 0) = (if τ i = k then w i else 0) := by
    by_cases d : i = a
    · subst i;rw [if_neg (kaway.resolve_left (not_not.mpr rfl)).ne',
        if_neg (kaway.resolve_left (not_not.mpr rfl)).ne']
    · rw [eq i d]
  induction n generalizing i with
  | zero => simp only [run,addHere,entry i _ away]
  | succ n ih =>
    have one : Hub (run r s τ z n).rows m := by rw [rows h];exact h
    have two : Hub (run r s τ w n).rows m := by rw [rows h];exact h
    have old : ¬served s a m (τ a) n := fun p => lost ((next _ _ _ _ _).mpr (.inl p))
    have own := ih old i (away.imp_right (fun l => by omega))
    simp only [run,addHere,entry i _ away,toward one,toward two]
    split
    · next p =>
      have other : (s n).1 ≠ a ∨ n < τ a := by
        by_cases d : (s n).1 = a
        · exact .inr (lt_of_not_ge fun l =>
            lost ((next _ _ _ _ _).mpr (.inr ⟨l,Prod.ext d p.2⟩)))
        exact .inl d
      have sent := ih old (s n).1 other
      simp only [pass,effect,rows h,sent,own]
      by_cases e : i = m
      · subst i; rw [own]
      · rw [if_neg e,if_neg e]
    · rw [own]

def collected (s : ℕ → I × I) (m : I) (τ : I → ℕ) (n : ℕ) :=
  ∀ i, i ≠ m → served s i m (τ i) n

theorem allHere [Fintype I] (h : Hub r.rows m) {n : ℕ}
    (done : collected s m τ n) (known : ∀ i, τ i ≤ n) (z : Values I) :
    (run r s τ z n).data m = (∑ i, r.data i) + ∑ i, z i ∧
    ∀ i, i ≠ m → (run r s τ z n).data i = 0 := by
  have rest (i : I) (im : i ≠ m) := cleared h im s τ z n (done i im)
  have eq := cumulative h s τ z n
  simp only [if_pos (known _)] at eq
  rw [Finset.sum_eq_single m (fun i _ d => rest i d) (by simp)] at eq
  exact ⟨eq,rest⟩

end Division.Return.Inward
