import Catalysis

/-! One preparation has to precede the loss. All subsequent attempts
are quantified over, including attempts using newly formed operations. -/
namespace Composite.Possibility
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {s : State G} {a b x y : G}

/-- One operation can affect a given test. The rest are inert,
and composing two inert operations is inert for this test. -/
structure Sole (s : State G) (a : G) (quiet : G → Prop) : Prop where
  here : a ∈ s
  acts : ¬ quiet a
  rest : ∀ z ∈ s, z ≠ a → quiet z
  closed : ∀ u v, quiet u → quiet v → quiet (u*v)

def Retains (t : State G) (a : G) (quiet : G → Prop) :=
  ∃ l, Live (t.erase a) l ∧ ∃ z ∈ run (t.erase a) l, ¬quiet z

def Together (s : State G) (a b : G) (P Q : G → Prop) :=
  ∃ x y, enabled s x y ∧ Retains (step s x y) a P ∧ Retains (step s x y) b Q

/-- A stronger, one-step conclusion. No designation of a repairer. -/
def Repairs (s : State G) (a : G) :=
  a ∈ s ∧ ∃ u v, enabled (s.erase a) u v ∧ step (s.erase a) u v = s

variable {P Q : G → Prop}

theorem from_product (z : a ∈ s) (e : enabled s x y) (p : x*y = a) :
    Repairs s a := by
  subst a
  obtain ⟨u,v⟩ := different e.2.2
  have h : enabled (s.erase (x*y)) x y :=
    ⟨mem_erase.mpr ⟨u,e.1⟩,mem_erase.mpr ⟨v,e.2.1⟩,e.2.2⟩
  exact ⟨z,x,y,h,by rw [step,if_pos h,flip,if_neg (notMem_erase _ _),insert_erase z]⟩

/-- Within this reversible law, the same pair can also make the source
disappear. Neither participant in this removal is the source. -/
def CanLeave (s : State G) (a : G) :=
  a ∈ s ∧ ∃ u v, u ≠ a ∧ v ≠ a ∧ enabled s u v ∧ step s u v = s.erase a

theorem leave_iff : CanLeave s a ↔ Repairs s a := by
  constructor
  · rintro ⟨m,u,v,_,_,e,h⟩
    exact ⟨m,u,v,by rw [← h]; exact stay e,by rw [← h,undo]⟩
  · rintro ⟨m,u,v,e,h⟩
    exact ⟨m,u,v,(mem_erase.mp e.1).1,(mem_erase.mp e.2.1).1,
      by rw [← h]; exact stay e,by rw [← h,undo,h]⟩

theorem leave_by_product (m : a ∈ s) :
    CanLeave s a ↔ ∃ x y, enabled s x y ∧ x*y = a := by
  constructor
  · rintro ⟨_,x,y,_,_,e,k⟩
    refine ⟨x,y,e,?_⟩
    by_contra f
    have n : a ∈ step s x y := by
      rw [step,if_pos e,other _ (Ne.symm f)]
      exact m
    rw [k] at n
    exact (notMem_erase _ _) n
  · rintro ⟨x,y,e,h⟩
    exact leave_iff.mpr (from_product m e h)

theorem Repairs.retains (r : Repairs s a) (p : ¬P a) : Retains s a P := by
  obtain ⟨ha,u,v,h,t⟩ := r
  exact ⟨[(u,v)],⟨h,trivial⟩,a,by rw [run,run,t]; exact ha,p⟩

theorem remains_quiet (q : ∀ u v, P u → P v → P (u*v))
    (start : ∀ u ∈ s, P u) (l : Script G) : ∀ u ∈ run s l, P u := by
  induction l generalizing s with
  | nil => exact start
  | cons h l ih =>
    obtain ⟨x,y⟩ := h
    apply ih
    intro u m
    by_cases e : enabled s x y
    · rw [step,if_pos e] at m
      by_cases d : u = x*y
      · rw [d]; exact q _ _ (start _ e.1) (start _ e.2.1)
      exact start _ ((other s d).mp m)
    rw [step,if_neg e] at m
    exact start _ m

/-- No internal history can extinguish an effect whose inert operations
are closed under composition. The carrier may still change. -/
theorem conserved (q : ∀ u v, P u → P v → P (u*v)) (l : Script G) :
    (∀ u ∈ run s l, P u) ↔ ∀ u ∈ s, P u := by
  refine ⟨fun h => ?_,fun h => remains_quiet q h l⟩
  have back := remains_quiet q h l.reverse
  rw [rewind] at back
  exact back

theorem Sole.vulnerable (h : Sole s a P) : ¬Retains s a P := by
  rintro ⟨l,_,z,m,p⟩
  exact p (remains_quiet h.closed
    (fun u v => h.rest u (mem_erase.mp v).2 (mem_erase.mp v).1) l z m)

theorem Sole.cannot_leave (h : Sole s a P) : ¬CanLeave s a :=
  fun m => h.vulnerable ((leave_iff.mp m).retains h.acts)

/-- With a sole source, arbitrary later recombination adds nothing to this
test. The product must itself act, even when we allow a different carrier. -/
theorem Sole.after (h : Sole s a P) (e : enabled s x y) :
    Retains (step s x y) a P ↔ x*y ≠ a ∧ ¬P (x*y) := by
  constructor
  · rintro ⟨l,_,z,m,p⟩
    by_contra bad
    apply p
    refine remains_quiet h.closed ?_ l z m
    intro w n
    obtain ⟨d,k⟩ := mem_erase.mp n
    by_cases f : w = x*y
    · subst w
      by_contra np
      exact bad ⟨d,np⟩
    rw [step,if_pos e,other _ f] at k
    exact h.rest _ k d
  · rintro ⟨d,np⟩
    refine ⟨[],trivial,x*y,mem_erase.mpr ⟨d,?_⟩,np⟩
    rw [step,if_pos e,target]
    exact fun m => np (h.rest _ m d)

theorem Sole.needs (h : Sole s a P) (e : enabled s x y)
    (r : Retains (step s x y) a P) : x = a ∨ y = a := by
  by_contra bad
  exact ((h.after e).mp r).2 (h.closed _ _
    (h.rest x e.1 (fun eq => bad (.inl eq))) (h.rest y e.2.1 (fun eq => bad (.inr eq))))

/-- The order of the encounter can matter. No inverse-closure assumed. -/
theorem together_iff (u : Sole s a P) (v : Sole s b Q) (d : a ≠ b) :
    Together s a b P Q ↔ a*b ≠ b*a ∧
      ((¬P (a*b) ∧ ¬Q (a*b)) ∨ (¬P (b*a) ∧ ¬Q (b*a))) := by
  constructor
  · rintro ⟨x,y,e,r,t⟩
    have h := u.needs e r
    have k := v.needs e t
    have f := And.intro ((u.after e).mp r).2 ((v.after e).mp t).2
    rcases h with rfl|rfl <;> rcases k with rfl|rfl
    · exact False.elim (d rfl)
    · exact ⟨e.2.2,.inl f⟩
    · exact ⟨Ne.symm e.2.2,.inr f⟩
    · exact False.elim (d rfl)
  · rintro ⟨h,f|f⟩
    · have e : enabled s a b := ⟨u.here,v.here,h⟩
      exact ⟨a,b,e,(u.after e).mpr ⟨(different h).1.symm,f.1⟩,
        (v.after e).mpr ⟨(different h).2.symm,f.2⟩⟩
    · have e : enabled s b a := ⟨v.here,u.here,Ne.symm h⟩
      exact ⟨b,a,e,(u.after e).mpr ⟨(different e.2.2).2.symm,f.1⟩,
        (v.after e).mpr ⟨(different e.2.2).1.symm,f.2⟩⟩

/-- Each source can now be rebuilt by the other and their product,
even if that possibility is never exercised. -/
theorem shared (e : enabled s a b) (fresh : a*b ∉ s)
    (aa : a*a = 1) (bb : b*b = 1) :
    Repairs (step s a b) a ∧ Repairs (step s a b) b ∧ Repairs (step s a b) (a*b) := by
  obtain ⟨_,x,y⟩ := starts e fresh
  exact ⟨from_product x.1 y (by rw [mul_assoc,bb,mul_one]),
    from_product y.2.1 x (by rw [← mul_assoc,aa,one_mul]),
    from_product y.1 (stay e) rfl⟩

omit [DecidableEq G] in
theorem Sole.absent (u : Sole s a P) (v : b ∈ s) (bb : b*b = 1) (h : a*b ≠ b*a) :
    a*b ∉ s := by
  intro m
  have z := u.closed _ _ (u.rest _ m (different h).1.symm)
    (u.rest _ v (by rintro rfl; exact h rfl))
  rw [mul_assoc,bb,mul_one] at z
  exact u.acts z

theorem involutions (u : Sole s a P) (v : Sole s b Q) (d : a ≠ b)
    (aa : a*a = 1) (bb : b*b = 1) :
    Together s a b P Q ↔ a*b ≠ b*a := by
  refine ⟨fun t => ((together_iff u v d).mp t).1,?_⟩
  intro h
  have e : enabled s a b := ⟨u.here,v.here,h⟩
  have t := shared e (u.absent v.here bb h) aa bb
  exact ⟨a,b,e,t.1.retains u.acts,t.2.1.retains v.acts⟩

/-- The same criterion when disappearance must itself be a legal action.
The alternatives are available after the same preparation. -/
theorem allow_departure (u : Sole s a P) (v : Sole s b Q) (d : a ≠ b)
    (aa : a*a = 1) (bb : b*b = 1) :
    (∃ x y, enabled s x y ∧ CanLeave (step s x y) a ∧ CanLeave (step s x y) b)
      ↔ a*b ≠ b*a := by
  constructor
  · rintro ⟨x,y,e,l,r⟩
    exact (involutions u v d aa bb).mp
      ⟨x,y,e,(leave_iff.mp l).retains u.acts,(leave_iff.mp r).retains v.acts⟩
  · intro h
    have e : enabled s a b := ⟨u.here,v.here,h⟩
    have t := shared e (u.absent v.here bb h) aa bb
    exact ⟨a,b,e,leave_iff.mpr t.1,leave_iff.mpr t.2.1⟩

/-- Without interruption or a bound on preparation, no live script can
enlarge or shrink the set of eventually reachable states here. -/
theorem same_eventual {l : Script G} (h : Live s l) (t : State G) :
    (∃ k, Live (run s l) k ∧ run (run s l) k = t) ↔ ∃ k, Live s k ∧ run s k = t := by
  constructor
  · rintro ⟨k,p,q⟩
    exact ⟨l ++ k,(live_append ..).mpr ⟨h,p⟩,by rw [append,q]⟩
  · rintro ⟨k,p,q⟩
    exact ⟨l.reverse ++ k,(live_append ..).mpr
      ⟨live_reverse h,by rw [rewind]; exact p⟩,by rw [append,rewind,q]⟩

end Composite.Possibility
