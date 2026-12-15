import WhichReturnsCanBeSeen

/-! A birth can create a new way to fill a gap without filling it.
An exact pre-contact criterion for losing a previously sufficient
observation range. Both orders of a potential future contact count. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {f g : Call H} {p x y : H} {n : Nat}

def partner (p x y : H) := x*y ≠ y*x ∧ (x*y = p ∨ y*x = p)
instance (p x y : H) : Decidable (partner p x y) := by unfold partner;infer_instance

def outside (s : Scene H) (f : Call H) (n : Nat) := s.here \ reach s f n

def noPair (p : H) (m : State H) := ∀ a ∈ m, ∀ b ∈ m, ¬partner p a b
instance (p : H) (m : State H) : Decidable (noPair p m) := by unfold noPair; infer_instance

theorem covered_iff : Covered s f n ↔ noPair (child f) (outside s f n) := by
  simp only [Covered,noPair,outside,mem_sdiff,enabled,child,among,partner]
  constructor
  · intro h a m b y z
    rcases z.2 with u|u
    · exact (h (a,b) ⟨m.1,y.1,z.1⟩ u).elim m.2 y.2
    · exact (h (b,a) ⟨y.1,m.1,Ne.symm z.1⟩ u).elim y.2 m.2
  · intro h g j e
    by_contra! b
    exact h _ ⟨j.1,b.1⟩ _ ⟨j.2.1,b.2⟩ ⟨j.2.2,.inl e⟩

theorem more_births (s : Scene H) (g : Call H) {a b : State H} (u : a ⊆ b) :
    near (asScene (net s)) a ⊆ near (asScene (net (born s g))) b := by
  intro x v
  simp only [near,names,view,asScene,net,bare,born,mem_union,mem_inter,
    mem_biUnion,mem_filter,notMem_empty,false_and,exists_false,or_false,mem_insert] at v ⊢
  rcases v with ⟨m,t⟩|⟨d,⟨y,l⟩,w⟩
  · exact .inl ⟨u m,.inr t⟩
  · exact .inr ⟨d,⟨.inr y,l.imp (fun z => u z) (Or.imp (fun z => u z) (fun z => u z))⟩,w⟩

theorem wider (s : Scene H) (g f : Call H) (n : Nat) :
    reach s f n ⊆ reach (born s g) f n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => rw [reach_more,reach_more];exact more_births s g ih

theorem silent_birth (a : Made s) (h : enabled s.here f.1 f.2)
    (u : enabled s.here g.1 g.2) (v : child g ∉ s.here)
    (b : child g ∉ reach (act s g) f n) : reach (act s g) f n = reach s f n := by
  cases n with
  | zero => rfl
  | succ n =>
    have t := mt (first_seen a h u v n).mpr b
    rw [act,if_pos u,if_neg v,reach_more,reach_more,(same_below a h v t).2]

theorem lost_by_birth (a : Made s) (h : enabled s.here f.1 f.2)
    (u : enabled s.here g.1 g.2) (v : child g ∉ s.here) (r : Covered s f n) :
    ¬Covered (act s g) f n ↔ child g ∉ reach (act s g) f n ∧
      ∃ y ∈ outside s f n, partner (child f) (child g) y := by
  have t : (act s g).here = insert (child g) s.here := by rw [act,if_pos u,if_neg v];rfl
  have j : reach s f n ⊆ reach (act s g) f n := by
    rw [act,if_pos u,if_neg v];exact wider ..
  rw [covered_iff] at r ⊢
  constructor
  · unfold noPair
    intro b
    push Not at b
    obtain ⟨x,l,y,m,p⟩ := b
    simp only [outside,t,mem_sdiff,mem_insert] at l m
    rcases l.1 with rfl|d
    · refine ⟨l.2,y,mem_sdiff.mpr ⟨?_,fun z => m.2 (j z)⟩,p⟩
      exact m.1.resolve_left (fun c => p.1 (by rw [c]))
    · have w : x ∈ outside s f n := mem_sdiff.mpr ⟨d,fun z => l.2 (j z)⟩
      rcases m.1 with rfl|d'
      · exact ⟨m.2,x,w,Ne.symm p.1,p.2.symm⟩
      · exact (r _ w _ (mem_sdiff.mpr ⟨d',fun z => m.2 (j z)⟩) p).elim
  · rintro ⟨m,y,b,p⟩ k
    have w := silent_birth a h u v m
    exact k _ (mem_sdiff.mpr ⟨t.symm ▸ mem_insert_self (child g) s.here,m⟩) y
      (by rw [outside,t,w];exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp b).1,
        (mem_sdiff.mp b).2⟩) p

end Composite.Ties.Return.Interval
