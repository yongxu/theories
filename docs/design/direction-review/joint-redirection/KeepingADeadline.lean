import WorkStillOwed

/-! Earliest co-presence, earliest secure presence, and the deadline independent of scheduling. A finished run counts even if shorter than the deadline. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {n : ℕ}

def maySee (s : Scene H) (w : State H) (n : ℕ) :=
  ∃ l, Local s l ∧ l.length ≤ n ∧ w ⊆ (sceneAfter s l).here

def maySecure (s : Scene H) (w : State H) (n : ℕ) :=
  ∃ l, Local s l ∧ l.length ≤ n ∧ secure (sceneAfter s l) w

def alwaysBy (s : Scene H) (w : State H) (n : ℕ) :=
  ∀ l, Local s l → (n ≤ l.length ∨ Quiet (sceneAfter s l)) → w ⊆ (sceneAfter s l).here

def untilSecure (s : Scene H) (w : State H) := 2 * (aimed s w).card - missing s w

def untilLast (s : Scene H) := weight s - (harvest s).card

theorem anyReach (a : Settling s) (h : Local s l) (now : w ⊆ (sceneAfter s l).here) :
    w ⊆ harvest s := by
  intro x hx
  exact a.reachable.mp ⟨_,h,now hx⟩

theorem whenTogether (a : Settling s) :
    maySee s w n ↔ w ⊆ harvest s ∧ missing s w ≤ n := by
  constructor
  · rintro ⟨l,h,time,ok⟩
    exact ⟨anyReach a h ok,(whenSeen h ok).trans time⟩
  rintro ⟨yes,time⟩
  obtain ⟨l,h,now,t⟩ := soonest a yes
  exact ⟨l,h,t.le.trans time,now⟩

theorem equalBudget (s : Scene H) (w : State H) :
    untilSecure s w = effort s w - w.card := by
  have sub : (w ∩ s.here).card ≤ w.card := card_le_card inter_subset_left
  unfold untilSecure effort missing
  rw [card_sdiff,inter_comm s.here]
  omega

theorem whenSafe (a : Settling s) :
    maySecure s w n ↔ w ⊆ harvest s ∧ untilSecure s w ≤ n := by
  rw [equalBudget]
  constructor
  · rintro ⟨l,h,time,ok⟩
    have later := effortBound a h w
    rw [effortWhenSecure (a.along h).1 ok] at later
    exact ⟨anyReach a h (ok [] trivial),by omega⟩
  rintro ⟨yes,time⟩
  obtain ⟨l,h,ok,k⟩ := takeFirst a yes
  exact ⟨l,h,by omega,ok⟩

theorem everyOrder (a : Settling s) :
    alwaysBy s w n ↔ w ⊆ harvest s ∧ (aimed s w = ∅ ∨ untilLast s ≤ n) := by
  constructor
  · intro ok
    obtain ⟨l,fin⟩ := a.stop
    refine ⟨anyReach a fin.1 (ok _ fin.1 (.inr fin.2)),?_⟩
    by_cases quiet : aimed s w = ∅
    · exact .inl quiet
    obtain ⟨e,go⟩ := nonempty_iff_ne_empty.mpr quiet
    obtain ⟨ready,part⟩ := mem_filter.mp go
    have can := (available (s := s) (x := child e)).mpr ⟨e,ready_iff.mpr ready,rfl⟩
    obtain ⟨k,localK,whenK,out⟩ := lastMissing a can
    refine .inr ?_
    unfold untilLast
    have late : ¬ n ≤ k.length := fun h => out (ok _ localK (.inl h) part)
    omega
  rintro ⟨yes,cond⟩ l h atEnd
  rcases cond with done|time
  · exact (ifAllCanReturn a yes).mpr done _ h
  have fin : Complete s l := by
    refine ⟨h,atEnd.elim (fun passed => ?_) id⟩
    have m := a.limit h
    unfold untilLast at time
    exact m.2.mp (by omega)
  rw [(a.outcome fin).1]
  exact yes

end Composite.Ties.Returns
