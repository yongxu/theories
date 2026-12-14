import OutOfPhase

/-! At an arbitrarily late round, just transpose two adjacent
trials. No new site, pair, amount or extra trial is supplied. -/
set_option autoImplicit false
namespace Division.Return.OpenContact.Phase
open Division.Demo

def swapAt (n t : ℕ) :=
  if t = 6*n+2 then 6*n+3 else if t = 6*n+3 then 6*n+2 else t

def earlier (n t : ℕ) := schedule (swapAt n t)

theorem reorder (n t : ℕ) :
    swapAt n (swapAt n t) = t ∧ swapAt n t / 6 = t / 6 := by
  unfold swapAt
  split_ifs <;> omega

theorem sameList (n t : ℕ) (first : t ≤ 6*n+2) :
    run start (earlier n) t = run start schedule t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : earlier n t = schedule t := by
      rw [earlier,swapAt,if_neg (by omega),if_neg (by omega)]
    rw [run,e,ih (by omega),run]

theorem zeros {r : State I K} (h : atCenter r m b) :
    (meet r a m).rows = r.rows ∧ ∀ i, (meet r a m).data i = 0 := by
  obtain ⟨hub,plus,zero,minus⟩ := h
  have on := (hub.forward (by decide : a ≠ m)).reverse
  have yes := (Amount.admissible hub r.data a m).mpr ⟨by rw [minus];decide,on⟩
  have pay := passes_unit r.data on.1 on.2.1
  have z : pass r.rows r.data a m m = 0 := by rw [pay.2,plus,minus];decide
  have rest := ((untouched hub yes (by decide : b ≠ a) (by decide : b ≠ m)).2).trans zero
  rw [(fire hub yes).1] at rest ⊢
  refine ⟨still on (hub.unit _ on.1),fun i => ?_⟩
  by_cases e : i = b
  · rw [e];exact rest
  rcases Demo.exhaust m b a i (by decide) (by decide) (by decide) e with u|u
  · rw [u];exact z
  · rw [u];exact pay.1

theorem intervenes (n : ℕ) :
    run start (earlier n) (6*n+3) = meet (run start schedule (6*n)) a m := by
  have p := whole n
  have one : run start schedule (6*n+1) = run start schedule (6*n) := by
    rw [run,schedule,show 6*n%6 = 0 by omega]
    exact noLink p.1 (by decide : a ≠ m) (by decide : b ≠ m)
  have two : run start schedule (6*n+2) = run start schedule (6*n) := by
    rw [run,one,schedule,show (6*n+1)%6 = 1 by omega]
    exact noLink p.1 (by decide : b ≠ m) (by decide : a ≠ m)
  rw [run,sameList n _ le_rfl,two,earlier,swapAt,if_pos rfl,schedule,
    show (6*n+3)%6 = 3 by omega]
  rfl

theorem fallsQuiet (n : ℕ) :
    (∀ t, 6*n+3 ≤ t → run start (earlier n) t = run start (earlier n) (6*n+3)) ∧
    (∀ i, (run start (earlier n) (6*n+3)).data i = 0) ∧ recurs (earlier n) := by
  have z : ∀ i, (run start (earlier n) (6*n+3)).data i = 0 := by
    rw [intervenes];exact (zeros (whole n)).2
  have off : quiet (run start (earlier n) (6*n+3)) := fun i j e =>
    ((Amount.test _ _ _ _).mp e).1 (z i)
  refine ⟨?_,z,?_⟩
  · intro t le
    induction t, le using Nat.le_induction with
    | base => rfl
    | succ t _ ih => rw [run,ih,miss (off _ _)]
  · intro i j ne k
    obtain ⟨t,late,e⟩ := often i j ne (k+6*n+4)
    exact ⟨t,by omega,by rw [earlier,swapAt,if_neg (by omega),if_neg (by omega),e]⟩

end Division.Return.OpenContact.Phase
