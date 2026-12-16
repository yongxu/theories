import SignalAndContact
import WhenNothingJoins

/-! Before the waiting reply there is no need to know how long it will take. The silence tags stay with their respective pending ports. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

namespace Net
variable {z : Net H} {f : Call H} {t : Later H}

theorem openWithAll (all : z.lit = z.site.calls) : z.openSite = z.sending := by
  simp [openSite,active,sending,all]

theorem markAllOpen (all : z.lit = z.site.calls) (h : Ready z.site f) :
    (z.advance f).lit = (act z.sending f).calls := by
  have h' : Ready z.sending f := h
  change z.send f = _
  rw [send,all]
  split
  next p =>
    rw [kin_all h,act,if_pos h.2,if_pos p,act,if_pos h'.2,
      if_pos (show child f ∈ z.sending.here from p)]
    rfl
  exact kin_all h'

theorem trimStep (good : z.consistent) (all : z.lit = z.site.calls)
    (h : Lit z.site z.lit f) :
    (z.advance f).openSite = act z.openSite f := by
  have st : Stable z.site := good.imp And.left (by
    rintro ⟨u,v,a,_⟩; exact ⟨u,v,a⟩)
  obtain ⟨m,sil⟩ := material good h
  have target := markAllOpen all h.1
  rw [openWithAll all]
  apply (scene_eq _ _).mpr
  refine ⟨?_,?_,?_,target,?_⟩
  · change (z.advance f).site.here = _
    rw [m,matter,matter];rfl
  · change (z.advance f).site.parents = _
    rw [m,act,if_pos h.1.2,act,if_pos (show enabled z.sending.here f.1 f.2 from h.1.2)]
    simp only [sending]
    split <;> rfl
  · change (z.advance f).site.cuts = _
    rw [m,act,if_pos h.1.2,act,if_pos (show enabled z.sending.here f.1 f.2 from h.1.2)]
    simp only [sending]
    split <;> rfl
  change (z.advance f).site.later \ (z.advance f).silent = _
  rw [m,sil,act,if_pos h.1.2,act,if_pos (show enabled z.sending.here f.1 f.2 from h.1.2)]
  by_cases p : child f ∈ z.site.here
  · have no := (noNewContact st h.1 p).1
    have eq : joins z.sending f = ∅ := no
    rw [if_pos p,if_pos (show child f ∈ z.sending.here from p)]
    simp only [cut,remove,eq,no,Finset.image_empty,union_empty]
    ext w
    simp [sending];grind
  rw [if_neg p,if_neg (show child f ∉ z.sending.here from p)]
  ext w
  simp [born,sending];grind

theorem preserved (a : Pending z.site e t) (all : z.lit = z.site.calls)
    (h : Lit z.site z.lit f) : (z.advance f).consistent := by
  have m := (material (.inr ⟨_,_,a,all⟩) h).1
  have sent := markAllOpen all h.1
  by_cases eq : f = e
  · subst f
    left
    rw [sent,m,a.early]
    have he : enabled z.sending.here e.1 e.2 := a.1.2
    have absent : child e ∉ z.sending.here := a.2.1
    rw [act,if_pos he,if_neg absent]
    refine ⟨a.2.2.2.2.2,union_subset_union (Subset.refl _) (image_mono _ ?_)⟩
    intro u b
    obtain ⟨u₁,u₂⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨(mem_sdiff.mp u₁).1,u₂⟩
  right
  refine ⟨e,t,?_,?_⟩
  · rw [m]; exact a.pass h.1 eq
  rw [m,sent,(a.before h.1 eq).1,act,if_pos (show enabled z.sending.here f.1 f.2 from h.1.2)]
  have no : z.sending.later.filter (fun u => touches u.1 f) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u b
    obtain ⟨b,c⟩ := mem_filter.mp b
    exact (a.2.2.2.2.1 _ h.1.1 eq).1 _ (mem_sdiff.mp b).1 c
  by_cases y : child f ∈ z.site.here
  · rw [if_pos (show child f ∈ z.sending.here from y),if_pos y]
    exact (show (cut z.site f).calls = z.site.calls by
      simpa only [act,if_pos h.1.2,if_pos y] using (a.before h.1 eq).1)
  rw [if_neg (show child f ∉ z.sending.here from y),if_neg y]
  simp only [born,no,image_empty,union_empty];rfl

end Net

end Composite.Ties.Returns
