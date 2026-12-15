import SeenAndSecure

/-! A targeted analogue of the structural weight. Every call changing a requested item reduces the remaining work by exactly one. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

def effort (s : Scene H) (w : State H) := (s.here ∩ w).card + 2 * (aimed s w).card

theorem aimedAfter (a : Settling s) (h : Ready s e) (w : State H) :
    aimed (act s e) w =
      if child e ∈ s.here then aimed s w else (aimed s w).erase e := by
  unfold aimed
  rw [a.available h]
  split
  · rfl
  exact filter_erase ..

theorem stepIn (a : Settling s) (h : Ready s e) (z : child e ∈ w) :
    effort (act s e) w + 1 = effort s w := by
  have p : e ∈ aimed s w := mem_filter.mpr ⟨ready_iff.mp h,z⟩
  unfold effort
  rw [aimedAfter a h,matter,step,if_pos h.2]
  change (flip (child e) s.here ∩ w).card + _ + 1 = _
  unfold flip
  by_cases inS : child e ∈ s.here
  · rw [if_pos inS,if_pos inS,erase_inter]
    have old := card_erase_add_one (mem_inter.mpr ⟨inS,z⟩)
    omega
  rw [if_neg inS,if_neg inS,insert_inter_of_mem z,card_insert_of_notMem (by simp [inS])]
  have := card_erase_add_one p
  omega

theorem stepOut (a : Settling s) (h : Ready s e) (z : child e ∉ w) :
    effort (act s e) w = effort s w := by
  have no : e ∉ aimed s w := fun hit => z (mem_filter.mp hit).2
  have same : (act s e).here ∩ w = s.here ∩ w := by
    ext i
    by_cases iw : i ∈ w
    · have ne : i ≠ e.1 * e.2 := by intro b;subst i;exact z iw
      rw [matter,step,if_pos h.2,mem_inter,mem_inter,other _ ne]
    simp [iw]
  unfold effort
  rw [same,aimedAfter a h,erase_eq_of_notMem no,ite_self]

theorem effortBound (a : Settling s) (h : Local s l) (w : State H) :
    effort s w ≤ effort (sceneAfter s l) w + l.length := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons e l ih =>
    have next := ih (a.remains h.1) h.2
    have k : effort s w ≤ effort (act s e) w + 1 := by
      by_cases target : child e ∈ w
      · exact (stepIn a h.1 target).symm.le
      rw [stepOut a h.1 target]
      omega
    rw [List.length_cons,sceneAfter]
    omega

theorem effortWhenSecure (a : Settling s) (ok : secure s w) :
    effort s w = w.card := by
  obtain ⟨sub,eq⟩ := (fixedNow a).mp ok
  simp [effort,eq,inter_eq_right.mpr sub]

theorem takeFirst {s : Scene H} (a : Settling s) (yes : w ⊆ harvest s) :
    ∃ l, Local s l ∧ secure (sceneAfter s l) w ∧ l.length + w.card = effort s w := by
  by_cases done : aimed s w = ∅
  · have fixed := (ifAllCanReturn a yes).mpr done
    exact ⟨[],trivial,fixed,by simp [effortWhenSecure a fixed]⟩
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr done
  obtain ⟨can,part⟩ := mem_filter.mp he
  have fire := ready_iff.mpr can
  have k := stepIn a fire part
  obtain ⟨l,h,ok,n⟩ := takeFirst (a.remains fire) (by rw [(a.step_law fire).1];exact yes)
  exact ⟨e::l,⟨fire,h⟩,ok,by rw [List.length_cons];omega⟩
termination_by effort s w
decreasing_by omega

end Composite.Ties.Returns
