import WhenTheCallsEnd

/-! What remains enabled when the participants have no more marked calls? Follow a specific pair through the actual intervening contacts. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {f : Call H}

theorem cannotUseMissing (a : Settling s) (h : Local s l)
    (no : f ∉ s.calls) : f ∉ l := by
  induction l generalizing s with
  | nil => simp
  | cons p l ih =>
    have absent : f ∉ (act s p).calls := by
      rw [(a.change h.1).2.2]
      split
      · exact no
      exact fun m => no (mem_erase.mp m).2
    exact fun b => (List.mem_cons.mp b).elim
      (fun eq => no (eq.symm ▸ h.1.1)) (ih (a.remains h.1) h.2 absent)

theorem stillReady (a : Settling s) (h : Local s l)
    (yes : Ready s f) (absent : f ∉ l) : Ready (sceneAfter s l) f := by
  induction l generalizing s with
  | nil => exact yes
  | cons p l ih =>
    have ne : f ≠ p := fun eq => absent (List.mem_cons.mpr (.inl eq))
    have fire : Ready (act s p) f := by
      rw [ready_iff,a.available h.1]
      split
      · exact ready_iff.mp yes
      exact mem_erase.mpr ⟨ne,ready_iff.mp yes⟩
    exact ih (a.remains h.1) h.2 fire (fun b => absent (List.mem_cons_of_mem _ b))

theorem stillWhenLate {t : Later H} (a : Pending s e t) (h : Local s l) (used : e ∈ l)
    (yes : Ready (born s e) f) (absent : f ∉ l) : Ready (sceneAfter s l) f := by
  obtain ⟨k,p,r,eq⟩ := movedToFront a h used
  rw [eq]
  exact stillReady a.2.2.2.2.2 r yes
    (fun b => absent (p.mem_iff.mpr (List.mem_cons_of_mem _ b)))

theorem neverUsed {t : Later H} (a : Pending s e t) (h : Complete s l)
    (ne : f ≠ e) (no : f ∉ (born s e).calls) : f ∉ l := by
  obtain ⟨k,p,r,_⟩ := asIfFirst a h
  rw [p.mem_iff,List.mem_cons]
  exact not_or.mpr ⟨ne,cannotUseMissing a.2.2.2.2.2 r.1 no⟩

end Composite.Ties.Returns
