import TwiceOpen

/-! Exactly when can an earlier correction frame a later change
of route as a disagreement? This predicate is for the analysis.
No participant is told the time, remaining burden or visitor's route. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

def lastOld (h : H) := port (drain h (size h-1))

theorem repeated_low (h : H) (j : Nat) (d : H)
    (le : j ≤ size h) (low : size h ≤ j+1)
    (last : Option Bool) (fresh : Fresh h last) :
    listen last (live h j d) =
      if (if size h = 0 then last else lastOld h) = some (wire d)
      then some (wire d) else none := by
  induction j generalizing h last with
  | zero =>
    change listen last ((reports h d).filterMap id) = _
    by_cases z : size h = 0
    · rw [released _ _ z,if_pos z,listen]; split <;> rfl
    have unit : size h = 1 := by omega
    have prev : lastOld h = port h := by rw [lastOld,unit]; rfl
    rw [short_report _ _ low,if_neg z,prev,read_outside]
    have a : outside h = 1 ∨ outside h = -1 := by unfold size at unit; omega
    unfold Fresh at fresh
    rw [read_outside] at fresh
    rcases a with e | e <;> rw [e] at fresh ⊢
    · rcases last with _|(_|_) <;> cases wire d <;> first | rfl | exact (fresh true rfl rfl).elim
    · rcases last with _|(_|_) <;> cases wire d <;> first | rfl | exact (fresh false rfl rfl).elim
  | succ j ih =>
    obtain ⟨b,has⟩ := start_sign h
    have a := has (by omega)
    rw [live,whole,repairs,drain_succ,a,if_neg (by omega : ¬ size h = 0)]
    change listen last (b::live (spend h) j d) = _
    rw [listen,if_neg (fresh _ a),ih _ (by rw [spend_size];omega)
      (by rw [spend_size];omega) _ (enters a)]
    have same : (if size (spend h) = 0 then some b else lastOld (spend h)) = lastOld h := by
      rw [spend_size,lastOld,lastOld,spend_size]
      split
      next eq => rw [eq]; exact a.symm
      next pos =>
        conv => rhs; rw [show size h-1 = (size h-1-1)+1 by omega,drain_succ]
    rw [same]

theorem repeated (h : H) (j : Nat) (d : H) (le : j ≤ size h) :
    listen none (live h j d) =
      if size h ≤ j+1 ∧ lastOld h = some (wire d) then some (wire d) else none := by
  by_cases low : size h ≤ j+1
  · rw [repeated_low _ _ _ le low _ (by simp [Fresh])]
    by_cases z : size h = 0
    · have empty : lastOld h = none := by rw [lastOld,silent,drain_size,z]
      simp [z,empty]
    · simp [low,z]
  rw [if_neg (fun e => low e.1)]
  cases e : listen none (live h j d) with
  | none => rfl
  | some b =>
    have f := reopen h j le (site (!b))
    have same : live h j (site (!b)) = live h j d := by
      rw [live,live,identical _ _ (by omega) _ d]
    rw [same,latch _ _ _ _ e,site_wire] at f
    cases b <;> contradiction

variable {w : Work}

def exposes (q : Window w) (i : Nat) (d e : H) :=
  size q.desk.ear ≤ i+1 ∧ lastOld q.desk.ear = some (wire d) ∧ wire d ≠ wire e

theorem visible_change (q : Window w) (i : Nat) (d e : H) :
    exposes q i d e ↔ listen none (live q.desk.ear (q.early i) d) = some (!wire e) := by
  rw [exposes,repeated _ (q.early i) d (Nat.min_le_right ..)]
  have bound : size q.desk.ear ≤ q.early i + 1 ↔ size q.desk.ear ≤ i+1 := by
    unfold Window.early; omega
  by_cases haveIt : size q.desk.ear ≤ i+1 ∧ lastOld q.desk.ear = some (wire d)
  · rw [if_pos ⟨bound.mpr haveIt.1,haveIt.2⟩]
    simp only [haveIt.1,haveIt.2,true_and]
    cases wire d <;> cases wire e <;> decide
  · rw [if_neg (fun h => haveIt ⟨bound.mp h.1,h.2⟩)]
    exact ⟨fun h => (haveIt ⟨h.1,h.2.1⟩).elim,fun h => by contradiction⟩

end Organizing.Ports.Drafts.Feedback.Arrival
