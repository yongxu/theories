import AloneAtTheCenter

/-! Loss of a pending contribution is exactly its first appearance
at either end of a successful trial. A scheduled miss does not count. -/
set_option autoImplicit false
namespace Division.Return.OpenContact
variable {I K : Type} [Fintype K] [DecidableEq I]
    {r : State I K} {m : I} {s : ℕ → I × I}

def run (r : State I K) (s : ℕ → I × I) : ℕ → State I K
  | 0 => r
  | n+1 => meet (run r s n) (s n).1 (s n).2

theorem current (h : Hub r.rows m) (s : ℕ → I × I) (n : ℕ) :
    ∃ b, Hub (run r s n).rows b := by
  induction n with
  | zero => exact ⟨m,h⟩
  | succ n ih =>
    obtain ⟨_,prev⟩ := ih
    exact preserved prev _ _

theorem fixedSum [Fintype I] (h : Hub r.rows m) (s : ℕ → I × I) (n : ℕ) :
    ∑ i, (run r s n).data i = ∑ i, r.data i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,prev⟩ := current h s n
    rw [run,sumFixed prev,ih]

def moved (r : State I K) (s : ℕ → I × I) (n : ℕ) :=
  run r s (n+1) ≠ run r s n

def heardAt (r : State I K) (s : ℕ → I × I) (a : I) (n : ℕ) :=
  moved r s n ∧ (a = (s n).1 ∨ a = (s n).2)

theorem movement (h : Hub r.rows m) (n : ℕ) :
    moved r s n ↔ effective (run r s n) (s n).1 (s n).2 := by
  obtain ⟨_,prev⟩ := current h s n
  refine ⟨fun ne => Classical.byContradiction fun off => ne (miss off),?_⟩
  exact fun on => (fire prev on).2.2.2

theorem remaining (h : Hub r.rows m) (a : I) (n : ℕ) :
    pending (run r s n) a ↔ pending r a ∧ ∀ t, t < n → ¬heardAt r s a t := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have step : pending (run r s (n+1)) a ↔ pending (run r s n) a ∧ ¬heardAt r s a n := by
      obtain ⟨_,prev⟩ := current h s n
      by_cases yes : moved r s n
      · have on := (movement h n).mp yes
        rw [run,leaves prev on]
        simp only [heardAt,yes,true_and,not_or]
      · have e := not_ne_iff.mp yes
        rw [e];simp [heardAt,yes]
    rw [step,ih]
    exact ⟨fun ⟨⟨p,old⟩,now⟩ => ⟨p,fun t lt =>
      (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt)).elim (fun e => e.symm ▸ now) (old t)⟩,
      fun ⟨p,ok⟩ => ⟨⟨p,fun t l => ok t (by omega)⟩,ok _ (by omega)⟩⟩

theorem unchanged (h : Hub r.rows m) {a : I} {n : ℕ} (p : pending (run r s n) a) :
    (run r s n).rows a = r.rows a ∧ (run r s n).data a = r.data a := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨_,prev⟩ := current h s n
    by_cases yes : moved r s n
    · have on := (movement h n).mp yes
      rw [run,leaves prev on] at p
      rw [run]
      obtain ⟨x,y⟩ := untouched prev on p.2.1 p.2.2
      exact ⟨x.trans (ih p.1).1,y.trans (ih p.1).2⟩
    · rw [not_ne_iff.mp yes] at p ⊢
      exact ih p

end Division.Return.OpenContact
