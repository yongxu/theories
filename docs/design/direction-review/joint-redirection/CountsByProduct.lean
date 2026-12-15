import AllRemainingOrders

/-! The set of active calls splits by product at a settling scene. We do not identify the calls themselves, or the histories leading to them. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

def serving (s : Scene H) (x : H) := (options s).filter (fun f => child f = x)

def visits (s : Scene H) (x : H) :=
  2 * (serving s x).card - if x ∈ s.here then 0 else 1

theorem available : 0 < visits s x ↔ ∃ f, Ready s f ∧ child f = x := by
  have pos : 0 < visits s x ↔ 0 < (serving s x).card := by
    unfold visits;split <;> omega
  rw [pos,card_pos]
  simp only [Finset.Nonempty,serving,mem_filter,← ready_iff]

theorem sameCall (a : Settling s) (h : Ready s e) :
    visits (act s e) (child e) + 1 = visits s (child e) := by
  have fire : e ∈ serving s (child e) := mem_filter.mpr ⟨ready_iff.mp h,rfl⟩
  have count := card_erase_add_one fire
  unfold visits serving at *
  rw [a.available h,matter,step,if_pos h.2]
  change 2 * _ - (if child e ∈ flip (child e) s.here then 0 else 1) + 1 = _
  by_cases old : child e ∈ s.here
  · simp [old,flip]
    omega
  simp [old,flip,filter_erase]
  omega

theorem allOthers (a : Settling s) (h : Ready s e) (ne : child e ≠ x) :
    visits (act s e) x = visits s x := by
  have untouched : ((options s).erase e).filter (fun f => child f = x) = serving s x := by
    rw [filter_erase]
    exact erase_eq_of_notMem (by simp [ne])
  have same : x ∈ (act s e).here ↔ x ∈ s.here := by
    rw [matter,step,if_pos h.2]
    exact other _ ne.symm
  unfold visits
  rw [show serving (act s e) x = serving s x by
    unfold serving
    rw [a.available h]
    split
    · rfl
    exact untouched,if_congr same rfl rfl]

theorem account (a : Settling s) (h : Local s l) (x : H) :
    (l.map child).count x + visits (sceneAfter s l) x = visits s x := by
  induction l generalizing s with
  | nil => simp [sceneAfter]
  | cons e l ih =>
    have left := ih (a.remains h.1) h.2
    rw [sceneAfter,List.map_cons]
    by_cases eq : child e = x
    · subst x
      rw [List.count_cons_self]
      have := sameCall a h.1
      omega
    rw [List.count_cons_of_ne eq,left,allOthers a h.1 eq]

theorem completeCount (a : Settling s) (h : Complete s l) (x : H) :
    (l.map child).count x = visits s x := by
  have p := account a h.1 x
  have over : options (sceneAfter s l) = ∅ := h.2
  simpa [visits,serving,over] using p

end Composite.Ties.Returns
