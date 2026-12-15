import WhenTheDangerIsNew

/-! Dual to the birth result. Cutting a live relation can remove
the ability to see one of two already possible producers. This
mechanism does not require any new element at all. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {f g : Call H} {n : Nat}

omit [DecidableEq H] in
theorem partner_comm {p x y : H} (v : partner p x y) : partner p y x :=
  ⟨Ne.symm v.1,v.2.symm⟩

theorem fewer_births (s : Scene H) (g : Call H) {a b : State H} (u : a ⊆ b) :
    near (asScene (net (cut s g))) a ⊆ near (asScene (net s)) b := by
  intro x v
  simp only [near,names,view,asScene,net,bare,cut,remove,mem_union,mem_inter,mem_erase,
    mem_biUnion,mem_filter,notMem_empty,false_and,exists_false,or_false] at v ⊢
  rcases v with ⟨m,_,t⟩|⟨d,⟨⟨y,_⟩,l⟩,w⟩
  · exact .inl ⟨u m,t⟩
  · exact .inr ⟨d,⟨y,l.imp (fun z => u z) (Or.imp (fun z => u z) (fun z => u z))⟩,w⟩

theorem narrower (s : Scene H) (g f : Call H) (n : Nat) :
    reach (cut s g) f n ⊆ reach s f n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => rw [reach_more,reach_more];exact fewer_births s g ih

def fellOut (s t : Scene H) (f : Call H) (n : Nat) :=
  reach s f n ∩ outside t f n

theorem lost_by_cut (u : enabled s.here g.1 g.2) (v : child g ∈ s.here)
    (r : Covered s f n) :
    ¬Covered (act s g) f n ↔
      ∃ x ∈ fellOut s (act s g) f n, ∃ y ∈ outside (act s g) f n, partner (child f) x y := by
  rw [covered_iff] at r ⊢
  have p : (act s g).here ⊆ s.here := by
    rw [act,if_pos u,if_pos v];exact erase_subset ..
  constructor
  · unfold noPair
    intro z
    push Not at z
    obtain ⟨x,b,y,c,t⟩ := z
    by_cases m : x ∈ reach s f n
    · exact ⟨x,mem_inter.mpr ⟨m,b⟩,y,c,t⟩
    have d : y ∈ reach s f n := by
      by_contra k
      exact r x (mem_sdiff.mpr ⟨p (mem_sdiff.mp b).1,m⟩)
        y (mem_sdiff.mpr ⟨p (mem_sdiff.mp c).1,k⟩) t
    exact ⟨y,mem_inter.mpr ⟨d,c⟩,x,b,partner_comm t⟩
  · rintro ⟨x,b,y,c,t⟩ a
    exact a x (mem_inter.mp b).2 y c t

theorem no_hidden_cut_loss (a : Made s) (h : enabled s.here f.1 f.2)
    (u : enabled s.here g.1 g.2) (v : child g ∈ s.here) (r : Covered s f n)
    (z : ¬Covered (act s g) f n) : detectable f n s g := by
  obtain ⟨x,b,_⟩ := (lost_by_cut u v r).mp z
  obtain ⟨k,j⟩ := mem_inter.mp b
  exact fun d => (mem_sdiff.mp j).2 ((same_range a (a.after _) h d).symm ▸ k)

end Composite.Ties.Return.Interval
