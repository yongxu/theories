import AllThatCanHappenOutside

/-! A proof of hidden generation produces a realizing history of
actual fresh births. Branches may share operands and intermediate
outputs. No copy of a previously built item is required. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s t u : Scene H} {f : Call H} {n : Nat} {x y : H} {l : Script H}

def Grow (f : Call H) (n : Nat) (s t : Scene H) :=
  ∃ l, Planted s l t ∧ Unnoticed f n s l

theorem Grow.stay (s : Scene H) (f : Call H) (n : Nat) : Grow f n s s :=
  ⟨[],⟨trivial,rfl⟩,trivial⟩

theorem Grow.trans (b : Grow f n s t) (c : Grow f n t u) : Grow f n s u := by
  obtain ⟨p,v,d⟩ := b
  obtain ⟨q,w,e⟩ := c
  exact ⟨p++q,v.more w,d.append (v.2.symm ▸ e)⟩

theorem Grow.extends_set (b : Grow f n s t) : s.here ⊆ t.here := by
  obtain ⟨l,⟨g,rfl⟩,_⟩ := b
  exact extends_here g

theorem Grow.agree (b : Grow f n s t) : atRange t f n = atRange s f n := by
  obtain ⟨l,⟨_,rfl⟩,d⟩ := b
  exact d.finish

theorem Grow.sound (b : Grow f n s t) (a : Made s) : Made t := by
  obtain ⟨l,⟨_,rfl⟩,_⟩ := b
  exact a.path l

def Extendible (f : Call H) (n : Nat) (s : Scene H) (x : H) :=
  x ∉ reach s f n ∧ ∀ t, Grow f n s t → ∃ u, Grow f n t u ∧ x ∈ u.here

theorem extend_both (a : Made s) (h : enabled s.here f.1 f.2)
    (e : Extendible f n s x) (d : Extendible f n s y)
    (q : x*y ≠ y*x) (m : x*y ∉ reach s f n) :
    Extendible f n s (x*y) := by
  refine ⟨m,?_⟩
  intro t v
  obtain ⟨r,z,c⟩ := e.2 t v
  obtain ⟨u,b,g⟩ := d.2 r (v.trans z)
  have j := z.trans b
  by_cases w : x*y ∈ u.here
  · exact ⟨u,j,w⟩
  have k := v.trans j
  have on : enabled u.here x y := ⟨b.extends_set c,g,q⟩
  have outside_now : ¬among (x,y) (reach u f n) := by
    rw [same_range a (k.sound a) h k.agree]
    exact fun y => y.elim e.1 d.1
  have same := (unseen_fresh (g := (x,y)) (k.sound a) (actors_also k.extends_set h)
    on w).mpr outside_now
  refine ⟨act u (x,y),j.trans ⟨[(x,y)],⟨⟨on,w,trivial⟩,rfl⟩,⟨same,trivial⟩⟩,?_⟩
  rw [grow_here (g := (x,y)) on w];exact mem_insert_self (x*y) u.here

theorem CanForm.realized (a : Made s) (h : enabled s.here f.1 f.2)
    (b : CanForm (reach s f n) (outside s f n) x) :
    ∃ t, Grow f n s t ∧ x ∈ t.here := by
  have z : Extendible f n s x := by
    apply b
    · intro p m
      obtain ⟨u,v⟩ := mem_sdiff.mp m
      exact ⟨v,fun t k => ⟨t,Grow.stay ..,k.extends_set u⟩⟩
    · exact fun _ _ => extend_both a h
  exact z.2 s (Grow.stay ..)

theorem silent_iff (a : Made s) (h : enabled s.here f.1 f.2) (b : x ∉ reach s f n) :
    (∃ l, Unnoticed f n s l ∧ x ∈ (sceneAfter s l).here) ↔
      CanForm (reach s f n) (outside s f n) x := by
  constructor
  · exact fun ⟨_,u,d⟩ => u.derivable a h b d
  · intro v
    obtain ⟨_,⟨l,⟨_,rfl⟩,u⟩,y⟩ := CanForm.realized a h v
    exact ⟨l,u,y⟩

end Composite.Ties.Return.Interval
