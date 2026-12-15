import WithoutFreshness

/-! The earlier two cases as consequences of the unrestricted
classification. This retains the earlier names and their hypotheses. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] {w : Trial H} (h : Valid w) {p : Finset H}
  (g : ∀ q ∈ p, w.viable q) (z : w.freshOrX p) {q : H} (b : q ∈ p) (i : Bool)
include h g z b

theorem Valid.special_case :
    w.restOf p q = w.beyond p q ∧ (w.strike q ∉ w.qs ∨ w.opens q) := by
  by_cases u : w.opens q
  · simp [restOf,u]
  have n := (z q b).resolve_left u
  have v : w.strike q ∉ w.qs := fun t => n (h.candidate_left p t).1
  have a : w.firstOutcome p q = born (w.left p) (w.retell q).reply :=
    congrArg Prod.fst (h.begins_another g b true n).1
  simp [restOf,u,v,beyond,a]

theorem Valid.what_follows :
    Forced (full i) (go (full i) (w.left p) (w.retell q).reply)
      (w.beyond p q).1 (w.after p q) := by
  simpa only [endpoint,(h.special_case g z b).1,after] using h.which_rest g b i

theorem Valid.real_branch : w.finishes p i (w.branch p q) (w.after p q) := by
  simpa only [course,endpoint,(h.special_case g z b).1,branch,after] using h.available g b i

theorem Valid.return_test :
    ((w.after p q).1.here = (w.left p).here ↔ w.opens q) ∧
    ((w.branch p q).length = 4 ↔ w.opens q) ∧
    ((w.branch p q).length = 1 ↔ ¬w.opens q) ∧
    w.x ∈ (w.after p q).1.here := by
  obtain ⟨a,u⟩ := h.special_case g z b
  have t := h.actual_value g b
  simp only [course,endpoint,a] at t
  have d : (w.after p q).1.here = (w.left p).here ↔ w.opens q :=
    t.1.trans ⟨fun k => k.elim id (fun m => u.resolve_left (not_not.mpr m)),Or.inl⟩
  exact ⟨d,t.2.1,t.2.2.2.1.trans (not_congr d),t.2.2.2.2⟩

omit b in
theorem Valid.every_end (l : Script H) (t : Window H) :
    w.finishes p i l t ↔
      (p = ∅ ∧ l = [] ∧ t = (w.left p,∅)) ∨
      ∃ q ∈ p, l = w.branch p q ∧ t = w.after p q := by
  rw [h.complete_range g]
  refine or_congr_right (exists_congr fun q => and_congr_right fun c => ?_)
  rw [course,endpoint,(h.special_case g z c).1];rfl

omit b in
theorem Valid.same_material_iff :
    (∀ l t, w.finishes p i l t → t.1.here = (w.left p).here) ↔
      ∀ q ∈ p, q*q = w.k*w.k := by
  rw [h.returns_exactly g]
  refine forall_congr' fun q => forall_congr' fun c => ?_
  have v : w.v*w.k*w.k = w.x := by rw [h.parent,h.later]
  have k : w.v*q*q = w.x ↔ q*q = w.k*w.k := by
    rw [← v,mul_assoc,mul_assoc,mul_right_inj]
  rw [mem_insert,← k]
  exact ⟨fun t => t.elim id (fun m => (h.special_case g z c).2.resolve_left
    (not_not.mpr m)),Or.inl⟩

end Composite.Ties.Return.Trial
