import Unfinished

/-!
# What if every local comparison could be asked?

A local menu may select any subset of the one-step successors of
one reachable state, including states off the recorded route. We prove
agreement on all pairs there. We also exhibit a separating comparison
across different menus. This last pair need not be jointly available.
-/
set_option autoImplicit false
namespace LocalMenus

open Intrinsic Intrinsic.System Possibility RouteRecord RouteOpportunity
open LastingReasons CommonOrigin Ongoing Fulfillment Unfinished DisclosedEnds EvidenceClosure

universe u
variable {S : Type u} {D : System S} (s : Sequence D)
    {f g : (S → Prop) → Prop} {x y u v : S} {i j : Nat}

def Same (D : System S) (a : S) (f g : (S → Prop) → Prop) :=
  ∀ z, D.Reach a z → ∀ x y, D.step z x → D.step z y →
    (Preserves (future D) f x y ↔ Preserves (future D) g x y)

/-- These families have a constant attainment pattern everywhere
below options rejected at the same time. -/
def Flat (f : (S → Prop) → Prop) :=
  ∀ i x y u v, s.reject i x → s.reject i y → D.Reach x u → D.Reach y v →
    Preserves (future D) f u v

theorem localOrder (all : Full s) (fit : ExplainsAll s f) (flat : Flat s f)
    (hx : D.step (s.atTime i) x) (hy : D.step (s.atTime i) y) :
    Preserves (future D) f x y ↔ x = s.atTime (i+1) ∨ y ≠ s.atTime (i+1) := by
  have read : Explains (Persistent D) (future D) (yes (log s (i+1))) (no (log s (i+1))) f :=
    fit (i+1)
  constructor
  · intro above
    by_cases h : x = s.atTime (i+1)
    · exact .inl h
    · exact .inr fun e => read.2.2 x y ⟨move s i,.head _,e.symm,all i x hx h⟩ above
  · intro ord
    by_cases h : x = s.atTime (i+1)
    · exact read.2.1 x y ⟨move s i,.head _,h.symm,hy⟩
    · exact flat i x y x y (all _ _ hx h) (all _ _ hy (ord.resolve_left h)) (.refl _) (.refl _)

theorem same (all : Full s) (one : ExplainsAll s f) (rows : Flat s f)
    (two : ExplainsAll s g) (cols : Flat s g) : Same D (s.atTime 0) f g := by
  intro z r x y zx zy
  rcases alternatives s all r with ⟨i,_,rfl⟩ | ⟨t,h,tz⟩
  · exact (localOrder s all one rows zx zy).trans (localOrder s all two cols zx zy).symm
  · obtain ⟨i,m⟩ := (unionIff s t).mp h
    exact ⟨fun _ => cols _ _ _ _ _ m m (tz.tail zx) (tz.tail zy),
      fun _ => rows _ _ _ _ _ m m (tz.tail zx) (tz.tail zy)⟩

/-- An alternative family consisting only of actual milestones. -/
def Stages (p : S → Prop) := ∃ i, p = D.Reach (s.atTime i)

theorem stageAt (sep : Separated s) (h : s.reject i x) (r : D.Reach x u) (j : Nat) :
    May D u (D.Reach (s.atTime j)) ↔ j ≤ i := by
  constructor
  · rintro ⟨v,uv,jv⟩
    exact Nat.le_of_not_lt fun lt =>
      sep i x h ⟨v,r.trans uv,(later s lt).trans jv⟩
  · intro le
    exact ⟨u,.refl _,((later s le).tail (s.available i x h)).trans r⟩

theorem stageFit (sep : Separated s) : ExplainsAll s (Stages s) := by
  apply reconstruct
  · rintro _ ⟨i,rfl⟩
    exact fun _ _ r h => h.trans r
  · rintro _ ⟨i,rfl⟩ n
    exact ⟨s.atTime (max n i),later s (Nat.le_max_left ..),later s (Nat.le_max_right ..)⟩
  · intro n x h
    exact ⟨_,⟨n+1,rfl⟩,sep n x h⟩

theorem stageFlat (sep : Separated s) : Flat s (Stages s) := by
  rintro i x y u v h k r t p ⟨j,rfl⟩
  exact fun hit => (stageAt s sep h r j).mpr ((stageAt s sep k t j).mp hit)

theorem below (sep : Separated s) (h : s.reject i x) (r : D.Reach x u)
    (c : Nat → Prop) : May D u (Exit s c) ↔ c i :=
  ⟨fun hit => (exitAt s sep h c).mp (RouteOpportunity.earlier D r _ hit),
    fun ci => ⟨u,.refl _,i,x,ci,h,r⟩⟩

theorem exitFlat (sep : Separated s) (c : Nat → Prop) :
    Flat s (fun p => p = Exit s c ∨ p = Exit s (fun i => ¬ c i)) := by
  rintro i x y u v h k r t p (rfl | rfl)
  · exact fun hit => (below s sep h r c).mpr ((below s sep k t c).mp hit)
  · exact fun hit => (below s sep h r (fun i => ¬ c i)).mpr
      ((below s sep k t (fun i => ¬ c i)).mp hit)

def Strict (D : System S) (f : (S → Prop) → Prop) (x y : S) :=
  Preserves (future D) f x y ∧ ¬ Preserves (future D) f y x

/-- The milestones strictly favor the later exit. -/
theorem longer (sep : Separated s) (r : s.reject i x) (t : s.reject j y) (lt : i < j) :
    Strict D (Stages s) y x := by
  constructor
  · rintro _ ⟨k,rfl⟩ hit
    exact (stageAt s sep t (.refl _) k).mpr
      (Nat.le_trans ((stageAt s sep r (.refl _) k).mp hit) (Nat.le_of_lt lt))
  · intro rev
    have hit := (stageAt s sep t (.refl _) j).mpr (Nat.le_refl _)
    exact Nat.not_le_of_lt lt ((stageAt s sep r (.refl _) j).mp (rev _ ⟨j,rfl⟩ hit))

/-- The two exit goals give a tie or incomparability. Neither result
can justify declaring the later option strictly better. -/
theorem noLonger (sep : Separated s) (c : Nat → Prop)
    (r : s.reject i x) (t : s.reject j y) :
    ¬ Strict D (fun p => p = Exit s c ∨ p = Exit s (fun n => ¬ c n)) y x := by
  rintro ⟨forward,neg⟩
  have one := fun h => (exitAt s sep t c).mp (forward _ (.inl rfl) ((exitAt s sep r c).mpr h))
  have other := fun h => (exitAt s sep t (fun n => ¬ c n)).mp
    (forward _ (.inr rfl) ((exitAt s sep r (fun n => ¬ c n)).mpr h))
  apply neg
  rintro p (rfl | rfl) hit
  · exact (exitAt s sep r c).mpr (Classical.byContradiction fun n =>
      other n ((exitAt s sep t c).mp hit))
  · exact (exitAt s sep r (fun n => ¬ c n)).mpr fun h =>
      (exitAt s sep t (fun n => ¬ c n)).mp hit (one h)

/-- A reachable menu on the original graph can never issue any of
these separating comparisons, even off the recorded route. -/
theorem noMenu (all : Full s) (sep : Separated s) (r : s.reject i x)
    (t : s.reject j y) (lt : i < j) :
    ¬ ∃ z, D.Reach (s.atTime 0) z ∧ D.step z x ∧ D.step z y := by
  rintro ⟨z,h,zx,zy⟩
  have strict := longer s sep r t lt
  rcases alternatives s all h with ⟨k,_,rfl⟩ | ⟨u,m,uz⟩
  · apply strict.2
    apply (localOrder s all (stageFit s sep) (stageFlat s sep) zx zy).mpr
    right
    intro eq
    exact never s sep (fun _ => True) (k+1) ⟨j,y,trivial,t,eq ▸ Reach.refl _⟩
  · obtain ⟨k,p⟩ := (unionIff s u).mp m
    exact strict.2 (stageFlat s sep _ _ _ _ _ p p (uz.tail zx) (uz.tail zy))

/-- All attainable one-step order data, including choices never made,
leave unresolved whether every end is met or none is. Comparing two
declined continuations from different times separates these two
accounts. Reachability of each endpoint is not power to offer the pair. -/
theorem indistinguishable (all : Full s) (sep : Separated s) (many : Repeated s) :
    ∃ f p q, p ≠ q ∧
      let g := fun r => r = p ∨ r = q
      ExplainsAll s f ∧ ExplainsAll s g ∧ Same D (s.atTime 0) f g ∧
      (∀ r, f r → ∃ n, r (s.atTime n)) ∧
      (∀ n, May D (s.atTime n) p ∧ May D (s.atTime n) q ∧
        ¬ p (s.atTime n) ∧ ¬ q (s.atTime n)) ∧
      ∀ i j x y, i < j → s.reject i x → s.reject j y →
        Strict D f y x ∧ ¬ Strict D g y x := by
  obtain ⟨c,_,_,ne,live,forever⟩ := two s sep many
  refine ⟨Stages s,Exit s c,Exit s (fun i => ¬ c i),ne,stageFit s sep,live,
    same s all (stageFit s sep) (stageFlat s sep) live (exitFlat s sep c),?_,forever,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,.refl _⟩
  · exact fun _ _ _ _ lt h k => ⟨longer s sep h k lt,noLonger s sep c h k⟩

#print axioms localOrder
#print axioms same
#print axioms stageAt
#print axioms stageFit
#print axioms stageFlat
#print axioms below
#print axioms exitFlat
#print axioms longer
#print axioms noLonger
#print axioms noMenu
#print axioms indistinguishable

end LocalMenus
