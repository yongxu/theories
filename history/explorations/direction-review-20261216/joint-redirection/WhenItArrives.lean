import StayingAvailable

/-!
Each place may introduce one signed change at its own time.
It is written just before that tick's offered contact. The reading
at time n includes that write but only the first n contacts.
-/
set_option autoImplicit false
namespace Division.Return.Inward
open OpenContact Finset
variable {I K : Type} [Fintype K] [DecidableEq I]
  {r : State I K} {m a : I}

def addHere (r : State I K) (τ : I → ℕ) (z : Values I) (n : ℕ) : State I K :=
  ⟨r.rows,fun i => r.data i + if τ i = n then z i else 0⟩

def run (r : State I K) (s : ℕ → I × I) (τ : I → ℕ) (z : Values I) : ℕ → State I K
  | 0 => addHere r τ z 0
  | n+1 => addHere (offer (run r s τ z n) (s n).1 (s n).2) τ z (n+1)

def served (s : ℕ → I × I) (a m : I) (u n : ℕ) :=
  ∃ t, u ≤ t ∧ t < n ∧ s t = (a,m)

omit [DecidableEq I] in
theorem earlier (s : ℕ → I × I) (a m : I) {u v n : ℕ} (le : u ≤ v) :
    served s a m v n → served s a m u n :=
  fun ⟨t,l,h,e⟩ => ⟨t,le_trans le l,h,e⟩

omit [DecidableEq I] in
theorem next (s : ℕ → I × I) (a m : I) (u n : ℕ) :
    served s a m u (n+1) ↔ served s a m u n ∨ u ≤ n ∧ s n = (a,m) := by
  constructor
  · rintro ⟨t,l,h,e⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with d|d
    · subst t;exact .inr ⟨l,e⟩
    · exact .inl ⟨t,l,d,e⟩
  · rintro (⟨t,l,h,e⟩ | ⟨l,e⟩)
    · exact ⟨t,l,by omega,e⟩
    · exact ⟨n,l,by omega,e⟩

theorem rows (h : Hub r.rows m) (s : ℕ → I × I) (τ : I → ℕ) (z : Values I) (n : ℕ) :
    (run r s τ z n).rows = r.rows := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have now : Hub (run r s τ z n).rows m := ih.symm ▸ h
    exact (sameRows now _ _).trans ih

theorem cumulative [Fintype I] (h : Hub r.rows m)
    (s : ℕ → I × I) (τ : I → ℕ) (z : Values I) (n : ℕ) :
    ∑ i, (run r s τ z n).data i =
    (∑ i, r.data i) + ∑ i, (if τ i ≤ n then z i else 0) := by
  induction n with
  | zero => simp [run,addHere,sum_add_distrib]
  | succ n ih =>
    have now : Hub (run r s τ z n).rows m := by rw [rows h];exact h
    simp only [run,addHere,sum_add_distrib,sumUnchanged now]
    change (∑ i, (run r s τ z n).data i) + _ = _
    rw [ih,add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl;intro i _
    split_ifs <;> omega

omit [DecidableEq I] in
theorem noTime (s : ℕ → I × I) (a m : I) {u n : ℕ} (late : n ≤ u) :
    ¬served s a m u n := by
  rintro ⟨t,l,h,_⟩
  omega

theorem cleared (h : Hub r.rows m) (am : a ≠ m) (s : ℕ → I × I)
    (τ : I → ℕ) (z : Values I) (n : ℕ) (reached : served s a m (τ a) n) :
    (run r s τ z n).data a = 0 := by
  induction n with
  | zero => exact (noTime s a m (Nat.zero_le _) reached).elim
  | succ n ih =>
    have now : Hub (run r s τ z n).rows m := by rw [rows h];exact h
    have past : τ a ≠ n+1 := fun e => noTime s a m e.ge reached
    simp only [run,addHere,outsideReading now am,Prod.mk.eta,if_neg past,add_zero]
    split
    · rfl
    next ne => exact ih (((next _ _ _ _ _).mp reached).resolve_right fun p => ne p.2)

end Division.Return.Inward
