import EvenIfTheReplyIsLate

/-! Even before the pending reply, a withdrawal cannot open another contact by joining old ends. A different history with the same product name can have a different answer. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

theorem noNewContact (a : Stable s) (h : Ready s e) (old : child e ∈ s.here) :
    joins s e = ∅ ∧ (act s e).calls = s.calls ∧ (act s e).later = s.later := by
  rcases a with v | ⟨f,t,v⟩
  · obtain ⟨wait,_,calls⟩ := v.change h
    exact ⟨v.none h.1,calls.trans (if_pos old),wait.trans v.1.symm⟩
  have ne : e ≠ f := fun eq => v.2.1 (eq ▸ old)
  obtain ⟨calls,wait,_⟩ := v.before h ne
  exact ⟨(v.after h ne).2,calls.trans (if_pos old),wait⟩

theorem staysStable (a : Stable s) (h : Local s l) : Stable (sceneAfter s l) := by
  induction l generalizing s with
  | nil => exact a
  | cons f l ih => exact ih (a.this_step h.1).2 h.2

theorem afterEveryLoss (a : Stable s) (h : Local s l) (fire : Ready (sceneAfter s l) e)
    (now : x ∈ (sceneAfter s l).here) (gone : x ∉ (act (sceneAfter s l) e).here) :
    child e = x ∧ joins (sceneAfter s l) e = ∅ ∧
    (act (sceneAfter s l) e).calls = (sceneAfter s l).calls ∧
    (act (sceneAfter s l) e).later = (sceneAfter s l).later := by
  have eq : child e = x := by
    by_contra ne
    rw [matter,step,if_pos fire.2] at gone
    exact gone ((other _ (Ne.symm ne)).mpr now)
  exact ⟨eq,noNewContact (staysStable a h) fire (eq.symm ▸ now)⟩

end Composite.Ties.Returns
