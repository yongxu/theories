import WithoutFreshness
import TheSameLiveScene

/-! A first life of x and a new one. Every supplied step in the
preparation is material, visible to its participants and unaccompanied
by an internal request. No unused signal is discarded here. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s t u : Scene H} {e : Call H} {l j : Script H} {i : Bool}

inductive External (i : Bool) : Scene H → Script H → Scene H → Prop
  | nil (s : Scene H) : External i s [] s
  | cons {s t u : Scene H} {e : Call H} {l : Script H} :
      enabled s.here e.1 e.2 → Visible s e → Visible (bare s.here s.parents) e →
      go (full i) s e = (t,∅) →
      External i t l u → External i s (e::l) u

theorem External.append (a : External i s l t) (b : External i t j u) :
    External i s (l ++ j) u := by
  induction a with
  | nil => exact b
  | cons n v w k _ ih => exact .cons n v w k (ih b)

theorem External.actual (a : External i s l t) :
    sceneAfter s l = t ∧ EmptyDuring (full i) s l ∧ VisiblePath s l := by
  induction a with
  | nil => exact ⟨rfl,trivial,trivial⟩
  | @cons b c d f m _ v _ k _ ih =>
    have r : act b f = c := congrArg Prod.fst k
    rw [sceneAfter,EmptyDuring,VisiblePath,r]
    exact ⟨ih.1,⟨congrArg Prod.snd k,ih.2.1⟩,v,ih.2.2⟩

theorem Planted.external (a : Planted s l t) (b : s.calls = ∅) (c : s.later = ∅) (i : Bool) :
    External i s l t := by
  induction l generalizing s with
  | nil => rw [show s = t from a.2]; exact .nil _
  | cons f l ih =>
    have p : (act s f).calls = ∅ ∧ (act s f).later = ∅ := by
      rw [act,if_pos a.1.1,if_neg a.1.2.1]; simp [born,b,c]
    exact .cons a.1.1 (fun _ k => (a.1.2.1 k).elim) (fun _ k => (a.1.2.1 k).elim)
      (Prod.ext rfl (a.1.quiet_all b c (full i)).1) (ih ⟨a.1.2.2,a.2⟩ p.1 p.2)

theorem visible_birth (b : e ∈ s.parents) : Visible s e := by
  intro _ _
  have t : e ∈ (view s (pair e)).parents :=
    mem_filter.mpr ⟨b,.inl (mem_insert_self ..)⟩
  exact mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨_,t,mem_insert_self ..⟩))))

namespace Trial
variable (w : Trial H)
def source : Call H := (w.a,w.b)
def awake (m : State H) := bare (insert w.x m) {w.source}
def between (m : State H) : Scene H := ⟨m,∅,{w.source},∅,∅⟩

variable {w} (h : Valid w) {y : H} (k : y ∈ w.qs) (i : Bool)
include h

theorem Valid.source_act {m : State H} (a : w.initial ⊆ m) :
    enabled m w.source.1 w.source.2 :=
  ⟨a (by simp [source,initial]),a (by simp [source,initial]),h.firstAct⟩

theorem Valid.source_born :
    Planted (Ties.start w.initial) [w.source] (w.awake w.initial) :=
  add_one (p := ∅) (e := w.source) (h.source_act (Subset.refl _)) h.start h.freshX

theorem Valid.again {m : State H} (a : w.initial ⊆ m) (n : w.x ∉ m) :
    External i (w.between m) [w.source] (w.awake m) := by
  have u : child w.source = w.x := h.start
  have z : child w.source ∉ (w.between m).here := by rw [u]; exact n
  have t : enabled (w.between m).here w.source.1 w.source.2 := h.source_act a
  refine .cons t (fun _ b => (z b).elim) (fun _ b => (z b).elim) ?_ (.nil _)
  rw [go,new_birth _ _ _ z,act,if_pos t,if_neg z]
  simp [born,between,awake,bare,u,options]

include k
theorem Valid.first_loss {m : State H} (a : w.initial ⊆ m) (n : w.x ∉ m)
    (p : Marks H) (f : p ⊆ {(w.x,y)}) :
    External i (bare (insert w.x m) (insert w.source p)) [w.source] (w.between m) := by
  let s := bare (insert w.x m) (insert w.source p)
  have b : enabled s.here w.source.1 w.source.2 :=
    h.source_act (a.trans (subset_insert _ _))
  have t : child w.source = w.x := h.start
  have c : child w.source ∈ s.here := t.symm ▸ (show w.x ∈ s.here from mem_insert_self ..)
  have z : ¬touches w.x w.source := by
    rw [← t]
    exact misses_actors (e := w.source) h.firstAct
  have j : ¬eligible i s y w.source := by
    apply cannot_recognize i (misses_actors (e := w.source) h.firstAct)
    intro g v r
    rcases mem_insert.mp v with rfl|w₁
    · exact (r.elim (Ne.symm (h.lies_apart k).2.2.2.2.1) (Ne.symm (h.lies_apart k).2.2.2.2.2)).elim
    rw [mem_singleton.mp (f w₁),t]
    exact ⟨.inl rfl,by simp [otherEnd,Ne.symm (h.lies_apart k).1]⟩
  have empty : departing i s w.source = ∅ := by
    apply eq_empty_of_forall_notMem
    intro g v
    obtain ⟨_,_,_,r,d,u,q,_⟩ := (only_at_the_break i ..).mp v
    rw [t] at u q
    rcases mem_insert.mp d with rfl|p
    · exact z u
    rw [mem_singleton.mp (f p),show otherEnd w.x (w.x,y) = y by simp [otherEnd]] at q
    exact j q
  have keep : s.parents.filter (fun e => ¬touches w.x e ∧ child e ≠ w.x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro g v
    obtain ⟨d,u,q⟩ := mem_filter.mp v
    rcases mem_insert.mp d with rfl|p
    · exact q t
    rw [mem_singleton.mp (f p)] at u; exact u (.inl rfl)
  have g : joins s w.source = ∅ := by simp [joins,show s.cuts = ∅ from rfl]
  change External i s _ _
  refine .cons b (visible_birth (mem_insert_self ..)) (visible_birth (mem_insert_self ..)) ?_ (.nil _)
  rw [go,only_immediate _ _ rfl rfl rfl,empty,act,if_pos b,if_pos c]
  have d : s.here.erase w.x = m := erase_insert n
  simp [cut,g,remove,keep,t,d,z,show s.cuts = ∅ from rfl,
    show s.calls = ∅ from rfl,show s.later = ∅ from rfl,between,filter_singleton]

end Trial
end Composite.Ties.Return
