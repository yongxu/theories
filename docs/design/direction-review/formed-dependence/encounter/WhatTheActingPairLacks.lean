import AnAvoidableLoss

/-! The global toggle in Composite.step must be audited separately
from which encounters are offered. One of the four steps needs
more than the participants' immediate records. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}

/-- An independently supplied product-presence test drives both the
material update and every use of the withdrawal guard in wake.
The surviving links are still maintained by the given incidence law. -/
def fromTest (r : Rule) (s : Scene H) (e : Call H) (present : Bool) : Window H :=
  if enabled s.here e.1 e.2 then
    let after := if present then cut s e else born s e
    let fromLoss := if present then
      (offered r.identify s e).filter (fun f => enabled after.here f.1 f.2) else ∅
    let fromNotice := if present then released s (child e) else ∅
    (after,(if r.atBreak then fromLoss else ∅) ∪
      (if r.tryNew then options after \ s.calls else ∅) ∪ (if r.listen then fromNotice else ∅))
  else (s,∅)

theorem adequate (r : Rule) {p : Bool} (e : Call H) (a : enabled s.here e.1 e.2)
    (b : p = true ↔ child e ∈ s.here) : fromTest r s e p = go r s e := by
  simp only [fromTest,go,wake,act,heard,departing,a,b,true_and,if_true]

theorem first_layer (r : Rule) {s : Scene H} (e : Call H)
    (sound : Sound s) (v : Visible s e) (a : enabled s.here e.1 e.2) :
    fromTest r s e (decide (child e ∈ one s e)) = go r s e :=
  adequate r e a (decide_eq_true_iff.trans ((local_iff sound a).mp v))

namespace Trial
variable {w : Trial H} (h : Valid w)
include h

theorem Valid.living :
    Sound w.board ∧ Sound w.waiting ∧ Sound w.latched ∧ Sound w.paid ∧ Sound w.renewed := by
  classical
  have a := h.prepared (qs := w.qs.toList) (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have b : Sound w.board := a.2 ▸ live_path (empty_links _) _
  have c : Sound w.waiting := h.one_scene.1 ▸ live_act b _
  have k : Sound w.latched := h.transfer ▸ live_act c _
  have n : Sound w.paid := h.removes_u.2.2.1 ▸ live_act k _
  exact ⟨b,c,k,n,h.removes_u.2.2.2.2.2 ▸ live_act n _⟩

theorem Valid.no_direct :
    view w.latched (pair w.answer) = view w.lost (pair w.answer) ∧
    w.u ∉ one w.latched w.answer ∧ w.u ∈ two w.latched w.answer := by
  obtain ⟨_,_,z,_⟩ := h.lies_apart h.selected
  have y := h.separate.2.2.2.2.2.2.2.2.1
  have n : w.u ∉ pair w.answer := by
    unfold answer
    cases w.d <;> simp [pair,place,Ne.symm (h.off h.selected).1,y]
  have q : w.k ∉ pair w.answer := by
    have x : w.k ≠ w.x*w.k := fun t => (h.off h.selected).2.2.2.2 (t ▸ h.selected)
    unfold answer
    cases w.d <;> simp [pair,place,x,z]
  have same : view w.latched (pair w.answer) = view w.lost (pair w.answer) := by
    have a : pair w.answer ∩ w.latched.here = pair w.answer ∩ w.latched.here.erase w.u := by
      ext x
      simp only [mem_inter,mem_erase]
      grind
    rw [h.missing.1]
    apply (scene_eq _ _).mpr
    refine ⟨a,rfl,?_,rfl,rfl⟩
    simp [view,latched,reply,n,q,filter_singleton]
  have unseen : w.u ∉ one w.latched w.answer := by
    unfold one near
    rw [same]
    exact fun k => (notMem_erase _ _)
      (inside (erase_live h.living.2.2.1 w.u) (pair w.answer) k)
  have b : w.relay ∈ (view w.latched (pair w.answer)).later := by
    apply mem_filter.mpr
    refine ⟨mem_singleton_self _,.inl ?_⟩
    change w.x*w.k ∈ pair w.answer
    unfold answer
    cases w.d <;> simp [pair,place]
  have k : w.k ∈ one w.latched w.answer :=
    mem_union_right _ (mem_biUnion.mpr ⟨w.relay,b,by simp [ends,relay]⟩)
  have m : w.reply ∈ (view w.latched (one w.latched w.answer)).cuts :=
    mem_filter.mpr ⟨mem_singleton_self _,.inr k⟩
  exact ⟨same,unseen,mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨w.reply,m,mem_insert_self ..⟩)))⟩

theorem Valid.enough (r : Rule) :
    fromTest r w.board w.last (decide (child w.last ∈ one w.board w.last)) =
      go r w.board w.last ∧
    fromTest r w.waiting w.reply (decide (child w.reply ∈ one w.waiting w.reply)) =
      go r w.waiting w.reply ∧
    fromTest r w.latched w.answer (decide (child w.answer ∈ two w.latched w.answer)) =
      go r w.latched w.answer ∧
    fromTest r w.paid w.answer (decide (child w.answer ∈ one w.paid w.answer)) =
      go r w.paid w.answer ∧
    fromTest r w.renewed w.reply (decide (child w.reply ∈ one w.renewed w.reply)) =
      go r w.renewed w.reply := by
  obtain ⟨a,b,_,c,d⟩ := h.living
  have q : child w.answer ∉ w.paid.here := h.missing.2.2
  refine ⟨first_layer _ _ a h.last_ready.2.2 h.last_ready.1,
    first_layer _ _ b h.at_loss.2.2 h.at_loss.1,adequate _ _ h.removes_u.1 ?_,
    first_layer _ _ c (fun _ v => (q v).elim) h.missing.2.1,
    first_layer _ _ d h.finish.2.2.1 h.renewal.2.2.1⟩
  rw [decide_eq_true_iff,h.returns]
  exact iff_of_true h.no_direct.2.2 h.left_at_x.1

theorem Valid.what_would_fail :
    ¬ Visible w.latched w.answer ∧
    w.u ∈ (incident w.latched w.answer).here ∧
    w.u ∉ (act w.latched w.answer).here := by
  have b : child w.answer ∉ one w.latched w.answer := by rw [h.returns]; exact h.no_direct.2.1
  refine ⟨fun v => b (v h.removes_u.1 h.removes_u.2.1),?_,?_⟩
  · rw [incident,if_pos h.removes_u.1,if_neg b]
    exact mem_insert_of_mem h.left_at_x.1
  · rw [h.removes_u.2.2.1]; exact h.removes_u.2.2.2.1

end Trial
end Composite.Ties.Return
