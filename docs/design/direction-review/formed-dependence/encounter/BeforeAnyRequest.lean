import OneFewerAction

/-! No initial pulse and no suppressed attempt before the break.
There are also legitimate histories giving the same inventory earlier,
without creating the v,k birth. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s t : Scene H} {l : Script H}

def EmptyDuring (r : Rule) (s : Scene H) : Script H → Prop
  | [] => True
  | e::m => wake r s e = ∅ ∧ EmptyDuring r (act s e) m

theorem Plant.quiet_all (h : Plant s l) (a : s.calls = ∅) (b : s.later = ∅) (r : Rule) :
    EmptyDuring r s l := by
  induction l generalizing s with
  | nil => trivial
  | cons f l ih =>
    have t : (act s f).calls = ∅ ∧ (act s f).later = ∅ := by
      rw [act,if_pos h.1,if_neg h.2.1]
      simp [born,a,b]
    refine ⟨?_,ih h.2.2 t.1 t.2⟩
    rw [new_birth _ _ _ h.2.1]
    simp [options,t.1]

def extraItem (s : Scene H) (p : H) : Scene H := {s with here := insert p s.here}

theorem Plant.only_adds (h : Plant s l) : s.here ⊆ (sceneAfter s l).here := by
  induction l generalizing s with
  | nil => exact Subset.refl _
  | cons f l ih =>
    have m : s.here ⊆ (act s f).here := by
      rw [act,if_pos h.1,if_neg h.2.1]; exact subset_insert _ _
    exact m.trans (ih h.2.2)

theorem Planted.extra {p : H} (h : Planted s l t) (b : p ∉ t.here) :
    Planted (extraItem s p) l (extraItem t p) := by
  induction l generalizing s with
  | nil =>
    have g : s = t := h.2
    exact ⟨trivial,by rw [g,sceneAfter]⟩
  | cons f l ih =>
    have k : child f ∈ (act s f).here := by
      rw [act,if_pos h.1.1,if_neg h.1.2.1]
      exact mem_insert_self ..
    have n : child f ≠ p := by
      intro m
      apply b
      rw [← h.2,sceneAfter,← m]
      exact h.1.2.2.only_adds k
    have a : enabled (extraItem s p).here f.1 f.2 :=
      ⟨mem_insert_of_mem h.1.1.1,mem_insert_of_mem h.1.1.2.1,h.1.1.2.2⟩
    have d : child f ∉ (extraItem s p).here := by simp [extraItem,n,h.1.2.1]
    have e : act (extraItem s p) f = extraItem (act s f) p := by
      rw [act,if_pos a,if_neg d,act,if_pos h.1.1,if_neg h.1.2.1]
      simp only [born,extraItem,insert_comm (child f) p]
    have t := ih ⟨h.1.2.2,h.2⟩
    exact ⟨⟨a,d,by rw [e]; exact t.1⟩,by rw [sceneAfter,e]; exact t.2⟩

namespace Trial
variable {w : Trial H} (h : Valid w)
include h

theorem Valid.either_source {qs : List H} (n : qs.Nodup) (d : qs.toFinset = w.qs) :
    Planted (Ties.start w.initial) (w.prepare qs) w.board ∧
    Planted (Ties.start (insert w.u w.initial)) (w.front qs) w.noOrigin := by
  have k := h.grow (done := ∅) n (fun q b => ⟨by rw [← d]; exact List.mem_toFinset.mpr b,
    notMem_empty _⟩)
  rw [empty_union,d] at k
  have v : w.u ∉ w.now w.qs := by
    intro b
    rcases mem_union.mp b with z|z
    · exact h.freshU z
    obtain ⟨q,a,g⟩ := mem_image.mp z
    exact (h.off a).1 g
  exact ⟨h.prepared n d,(h.seed.more k).extra v⟩

theorem Valid.unsuppressed {qs : List H} (n : qs.Nodup) (d : qs.toFinset = w.qs) (r : Rule) :
    EmptyDuring r (Ties.start w.initial) (w.prepare qs) ∧
    EmptyDuring r (Ties.start (insert w.u w.initial)) (w.front qs) ∧
    throughLinks (Ties.start w.initial) (w.prepare qs) = w.board ∧
    throughLinks (Ties.start (insert w.u w.initial)) (w.front qs) = w.noOrigin := by
  obtain ⟨a,b⟩ := h.either_source n d
  exact ⟨a.1.quiet_all rfl rfl r,b.1.quiet_all rfl rfl r,
    a.quiet.implemented (empty_links _),b.quiet.implemented (empty_links _)⟩

theorem Valid.if_supplied (r : Rule) : go r w.noOrigin w.last = (w.waiting,∅) := by
  have q : options w.waiting = ∅ := rfl
  simp [go,wake,h.one_scene.2,q,no_signal (s := w.noOrigin) w.last rfl,
    (h.no_origin r.identify).2]

end Trial
end Composite.Ties.Return
