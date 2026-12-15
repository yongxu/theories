import SharedPartner

namespace Composite.Invitation
variable {H : Type*} [Group H] [DecidableEq H] {s : World H}

omit [DecidableEq H] in
theorem no_requests (z : s.pending = ∅) : Stopped s := by
  intro i h
  have a := h.1
  rw [z] at a
  exact Finset.notMem_empty _ a

theorem idle_end {l : List H} (t : Stopped s) (h : Follows s l) : l = [] := by
  cases l
  · rfl
  · exact (t _ h.1).elim

theorem only_one {i : H} (o : Open s i)
    (u : ∀ j ∈ s.here, Open s j → j = i) (f : Stopped (advance s i))
    {l : List H} (h : Follows s l) (t : Stopped (follow s l)) :
    l = [i] ∧ follow s l = advance s i := by
  cases l with
  | nil => exact (t _ o).elim
  | cons j r =>
    obtain ⟨a,b⟩ := h
    have e := u j (pending_iff.mp a.1).1 a
    subst j
    rw [idle_end f b]
    exact ⟨rfl,rfl⟩

end Composite.Invitation

namespace Composite.Possibility.Four.Echo
open Composite.Invitation Finset

def bothReady (d : Bool) := addOne (readyAt d true) (traceItem d) J U

theorem restart (d : Bool) :
    CanAdd (startAt d true) (traceItem d) J U ∧
    advance (startAt d true) (traceItem d) = bothReady d := by
  rw [exactly]
  have h : CanAdd (readyAt d true) (traceItem d) J U := by cases d <;> decide
  exact ⟨h,adds h⟩

theorem shared (d : Bool) :
    CanAdd (bothReady d) K U X ∧ CanAdd (bothReady d) T U V := by
  cases d <;> decide

/-- The second flag names which birth came last. Never offered to an agent. -/
def ordering (d vLast : Bool) :=
  traceItem d :: (if vLast then [K,T] else [T,K])

def complete (d vLast : Bool) : Local :=
  if vLast then addOne (addOne (bothReady d) K U X) T U V
  else addOne (addOne (bothReady d) T U V) K U X

theorem two_real_orders (d b : Bool) :
    Follows (startAt d true) (ordering d b) ∧
    follow (startAt d true) (ordering d b) = complete d b := by
  obtain ⟨h,e⟩ := restart d
  obtain ⟨x,y⟩ := shared d
  simp only [ordering,Follows,follow,e]
  refine ⟨⟨h.1,?_⟩,?_⟩
  · cases b
    · exact (take_both y x (by decide) (by decide)).1
    · exact (take_both x y (by decide) (by decide)).1
  · cases b
    · exact (take_both y x (by decide) (by decide)).2
    · exact (take_both x y (by decide) (by decide)).2

theorem settled (d b : Bool) :
    (complete d b).here = insert (traceItem d) (house full) ∧
    (complete d b).pending = ∅ ∧
    (complete d b).note U = Mark.made (if b then V else X) := by
  refine ⟨?_,?_,?_⟩ <;> cases d <;> cases b <;> decide

theorem complete_stop (d b : Bool) : Stopped (complete d b) :=
  no_requests (settled d b).2.1

/-- Exactly which entries continue to differ, even if every participant
gets to report a local record. -/
theorem only_U (d : Bool) :
    (complete d true).here = (complete d false).here ∧
    (complete d true).note U ≠ (complete d false).note U ∧
    ∀ i ∈ (complete d true).here, i ≠ U →
      (complete d true).note i = (complete d false).note i := by
  refine ⟨?_,?_,?_⟩ <;> cases d <;> decide

end Composite.Possibility.Four.Echo
