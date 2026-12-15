import AskingOnChange

/-! An exact incident test and a cheap impossibility certificate for any earlier request. The latter uses the outsider’s vantage only to verify silence. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

namespace Repair

variable {i : H} {f g : Call H}

theorem grounded (a : Sound s) (p : f ∈ atEnd s (act s e) i) :
    ∃ g ∈ s.parents, child g = child e ∧ touches i g ∧
      g.1 ∈ near (act s e) {i} ∧ g.2 ∈ near (act s e) {i} := by
  obtain ⟨q,_,g,old,out,u,v,_⟩ := mem_filter.mp p
  obtain ⟨_,gone,k⟩ := oneLoss a old out u v
  obtain ⟨m,t⟩ := mem_filter.mp old
  refine ⟨g,m,k.symm,?_,u,v⟩
  simp only [mem_singleton] at t
  rcases t with h|h|h
  · exact .inl h
  · exact .inr h
  have live := (live_act a e).2.2.1 f (mem_filter.mp q).1
  exact (gone (h.symm ▸ participant live (request a p).1)).elim

theorem atOneEnd (a : Sound s) (hf : Ready (act s e) f)
    (touch : touches i f) (matchName : child f = child e) :
    f ∈ atEnd s (act s e) i ↔
      ∃ g ∈ s.parents, child g = child e ∧ touches i g ∧
        g.1 ∈ near (act s e) {i} ∧ g.2 ∈ near (act s e) {i} ∧
        g ∉ (act s e).parents := by
  constructor
  · intro p
    obtain ⟨g,r,c,d,u,v⟩ := grounded a p
    refine ⟨g,r,c,d,u,v,fun k => ?_⟩
    have present := ((live_act a e).1 g k).2
    rw [c,← matchName] at present
    exact (request a p).2.2.2.2.2 present
  rintro ⟨g,r,c,d,u,v,z⟩
  have k : f ∈ (view (act s e) {i}).calls := mem_filter.mpr
    ⟨hf.1,touch.imp mem_singleton.mpr mem_singleton.mpr⟩
  have j : g ∈ (view s {i}).parents := by
    apply mem_filter.mpr
    refine ⟨r,?_⟩
    simp only [mem_singleton]
    exact d.imp id Or.inl
  exact mem_filter.mpr ⟨k,hf.2.2.2,g,j,fun t => z (mem_filter.mp t).1,u,v,c.trans matchName.symm⟩

def opportunity (s : Scene H) (e : Call H) :=
  decide (∃ g ∈ s.parents, child g = child e ∧ ∃ f ∈ (act s e).calls, child f = child e ∧
    (touches f.1 g ∨ touches f.2 g))

theorem possible (a : Sound s) (p : f ∈ atEnd s (act s e) i) : opportunity s e = true := by
  obtain ⟨g,r,c,d,_⟩ := grounded a p
  obtain ⟨t,h,_,eq,_⟩ := request a p
  apply decide_eq_true
  refine ⟨g,r,c,f,h.1,eq.symm,?_⟩
  rcases t with v|v
  · exact .inl (v.symm ▸ d)
  exact .inr (v.symm ▸ d)

def noneYet (s : Scene H) : Script H → Bool
  | [] => true
  | g::q => !opportunity s g && noneYet (act s g) q

theorem nobody (a : Sound s) (k : noneYet s l = true) (i : H) (u v : Script H)
    (b : l = u ++ e :: v) :
    atEnd (sceneAfter s u) (act (sceneAfter s u) e) i = ∅ := by
  subst l
  induction u generalizing s with
  | nil =>
    apply eq_empty_iff_forall_notMem.mpr
    intro f p
    have g := possible a p
    simp [noneYet,g] at k
  | cons j u ih =>
    exact ih (live_act a j) ((Bool.and_eq_true _ _).mp k).2

end Repair

end Composite.Ties.Returns
