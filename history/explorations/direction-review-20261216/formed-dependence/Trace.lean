import Three

namespace Contact
namespace Three
open Site Equiv

/-- Return both earlier participants to their original operations. The last
site then carries the result without keeping a separate transcript. -/
def stored (b : Op) : Site → Op
  | left => a
  | middle => b
  | right => carry (carry b a) c

theorem write (b : Op) : Reach (setup b) (stored b) := by
  let s := setup b
  let t := update s left b
  let u := update t right (t left)
  have ht : Reach s t := Reach.step .start left middle (.inl rfl)
  have hu : Reach s u := Reach.step ht right left (.inl rfl)
  have hv := Reach.step hu left middle (.inr rfl)
  have eq : update u left (u middle)⁻¹ = stored b := by
    funext k
    cases k <;> simp [u, t, s, update, setup, stored, undo]
  rw [eq] at hv
  exact hv

/-- Reuse the restored first operation. No fourth site, label or readout bit. -/
def returned (b : Op) := update (stored b) left (stored b right)

theorem return_reachable (b : Op) : Reach (setup b) (returned b) :=
  Reach.step (write b) left right (.inl rfl)

/-- As in write, but omit only the middle action (on the third site). -/
theorem skip (b : Op) :
    update (update (setup b) left b) left b⁻¹ = setup b ∧
    update (setup b) left c = setup b := by
  constructor
  · funext k
    cases k <;> simp [update, undo]
  · have h : carry c a = a := (fixed _ _).mpr initial.1.symm
    funext k
    cases k <;> simp [update, setup, h]

theorem seen : returned together left = (swap 3 1 : Op) ∧
    returned together left 0 = 0 ∧ a 0 = 1 := by
  have h : returned together left = (swap 3 1 : Op) := by
    simp only [returned, update, Function.update_self, stored, changed.2]
    exact (swap_apply_apply (swap (0 : M) 3) 0 1).symm
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

theorem no_return : stored apart = setup apart ∧ returned apart = setup apart := by
  have e := separated _ (Reach.step (Reach.start (s := setup apart)) left middle (.inl rfl))
  have ec : carry (carry apart a) c = c := by
    apply (fixed _ _).mpr
    simpa [update, setup] using e
  have h : stored apart = setup apart := by
    funext k
    cases k <;> simp [stored, setup, ec]
  exact ⟨h, by rw [returned, h]; exact (skip apart).2⟩

end Three
end Contact
