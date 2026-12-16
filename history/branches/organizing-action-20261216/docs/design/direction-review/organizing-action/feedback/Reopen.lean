import Commitment

/-! Continue to listen when the new work itself begins. This also
covers visits that conveyed no information at all. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

/-- At the first beat of a correction the previous live sign, if any,
differs from the one here. Keep this invariant along the whole drain. -/
def Fresh (h : H) (last : Option Bool) :=
  ∀ b : Bool, port h = some b → last ≠ some b

theorem enters {h : H} {b : Bool} (read : port h = some b) : Fresh (spend h) (some b) := by
  intro c a
  have active : size (spend h) ≠ 0 := (mt (silent _).mpr) (by rw [a]; simp)
  rw [spend_size] at active
  rw [spend_port _ (by omega),read] at a
  cases b <;> cases c <;> first | contradiction | decide

theorem alternates (h : H) (last : Option Bool) (fresh : Fresh h last)
    (n : Nat) (le : n ≤ size h) (b : Bool) :
    listen last ((repairs h n).filterMap id ++ [b,b]) = some b := by
  induction n generalizing h last with
  | zero => exact doubled _ _ _
  | succ n ih =>
    obtain ⟨c,a⟩ : ∃ c, port h = some c := by
      cases g : port h with
      | some c => exact ⟨c,rfl⟩
      | none => rw [silent] at g; omega
    rw [repairs,a]
    change listen last (c :: ((repairs _ _).filterMap id ++ _)) = _
    rw [listen,if_neg (fresh _ a)]
    exact ih _ _ (enters a) (by rw [spend_size]; omega)

theorem through_visit (h d : H) (last : Option Bool) (fresh : Fresh h last) :
    listen last ((reports h d).filterMap id ++ [wire d,wire d]) = some (wire d) := by
  by_cases low : size h ≤ 1
  · rw [short_report _ _ low]
    unfold size at low
    unfold Fresh at fresh
    rw [read_outside] at fresh
    generalize outside h = x at *
    rcases show x = 0 ∨ x = -1 ∨ x = 1 by omega with e|e|e <;> subst x <;>
      rcases last with _|(_|_) <;> cases wire d <;>
      first | rfl | exact False.elim (fresh _ rfl rfl)
  obtain ⟨b,a⟩ : ∃ b, port h = some b := by
    cases g : port h with
    | some b => exact ⟨b,rfl⟩
    | none => rw [silent] at g; omega
  let r := twice h (some (!wire d))
  have again : port r = some b := by
    rw [read_outside,twice_outside,← read_outside,a]
  have other : some b ≠ some (!b) := by cases b <;> decide
  have reset : Fresh r (some (!b)) := by
    intro c e
    rw [again] at e
    cases e
    exact Ne.symm other
  have z : port (hit h (!wire d)) = some (!b) := by
    rw [hit,invisible _ (by omega),a]; rfl
  dsimp only [reports]
  rw [a,z]
  change listen last (b :: (!b) :: ((repairs r (size r)).filterMap id ++ _)) = _
  rw [listen,if_neg (fresh _ a),listen,if_neg other]
  exact alternates _ _ reset _ (Nat.le_refl _) _

theorem through_all (h : H) (j : Nat) (le : j ≤ size h) (d : H)
    (last : Option Bool) (fresh : Fresh h last) :
    listen last (live h j d ++ [wire d,wire d]) = some (wire d) := by
  induction j generalizing h last with
  | zero => exact through_visit _ _ _ fresh
  | succ j ih =>
    obtain ⟨b,a⟩ : ∃ b, port h = some b := by
      cases g : port h with
      | some b => exact ⟨b,rfl⟩
      | none => rw [silent] at g; omega
    rw [live,whole,repairs,drain_succ,a]
    change listen last (b :: (live (spend h) j d ++ _)) = _
    rw [listen,if_neg (fresh _ a)]
    exact ih _ (by rw [spend_size]; omega) _ (enters a)

/-- No parity, timing condition, bound on the original cost or
knowledge of where the visit begins is used. -/
theorem reopen (h : H) (j : Nat) (le : j ≤ size h) (d : H) :
    listen none (live h j d ++ [wire d,wire d]) = some (wire d) :=
  through_all h j le d none (by simp [Fresh])

end Organizing.Ports.Drafts.Feedback.Arrival
