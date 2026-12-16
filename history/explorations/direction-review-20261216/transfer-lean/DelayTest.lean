import ReadingRoute

/-!
# Can one forever-unrealized end coexist with this evidence?

A single such end suffices to build an entire explanation of this
kind, without assuming that separately possible goals can be jointly
achieved. We only intersect it with goals already achieved on the run.
The observations are the signed comparisons in the actual prefixes.
-/
set_option autoImplicit false
namespace DelayTest

open Intrinsic Intrinsic.System Possibility RouteOpportunity CommonOrigin Ongoing
open Fulfillment ReadingRoute

universe u v
variable {S : Type u} {V : Type v} {D : System S} {p : S → Prop}
  {f : (S → Prop) → Prop} (s : Sequence D) (q : S → V)

def Outside := Clear D q (fun x => ∃ n, s.atTime n = x)

def SomeDelayed := ∃ f, Fits s q f ∧ ∃ p, f p ∧ Delayed s p

def AllDelayed := ∃ f, Fits s q f ∧ (∃ p, f p) ∧ ∀ p, f p → Delayed s p

def ForcedDelay := ∀ f, Fits s q f → ∃ p, f p ∧ Delayed s p

theorem off : Persistent D (Outside s q) ∧ Visible q (Outside s q) ∧ ¬ Hit s (Outside s q) :=
  let h := clear D q (fun x => ∃ n, s.atTime n = x)
  ⟨h.1,h.2.1,fun ⟨i,yes⟩ => h.2.2 _ yes ⟨i,rfl⟩⟩

theorem outsideMax (valid : Persistent D p) (seen : Visible q p) (no : ¬ Hit s p) :
    ∀ x, p x → Outside s q x := by
  apply largest valid seen
  exact fun _ h ⟨i,eq⟩ => no ⟨i,eq.symm ▸ h⟩

/-- The maximal delayed family includes every stable, visible goal
that remains possible but is never achieved. -/
def Pool (p : S → Prop) := Persistent D p ∧ Visible q p ∧ Delayed s p

theorem build (ok : Possible s q) (outside : Ready s (Outside s q)) :
    Fits s q (Pool s q) := by
  obtain ⟨f,fit⟩ := ok
  refine ⟨Unfinished.reconstruct s (fun _ h => h.1) (fun _ h => h.2.2.1) ?_,
    fun _ h => h.2.1⟩
  intro i x bad
  obtain ⟨p,_,v,r,l,d⟩ := reason s q fit ((unionIff s _).mpr ⟨i,bad⟩)
  by_cases done : Hit s p
  · obtain ⟨j,yes⟩ := done
    let g := fun t => p t ∧ Outside s q t
    have key := off s q
    refine ⟨g,⟨?_,?_,?_,?_⟩,?_⟩
    · exact fun _ _ h u => ⟨v h u.1,key.1 h u.2⟩
    · exact fun a h b eq => ⟨r a h.1 b eq,key.2.1 a h.2 b eq⟩
    · intro n
      obtain ⟨w,zw,hit⟩ := outside (max j n)
      exact ⟨w,(later s (Nat.le_max_right ..)).trans zw,
        v ((later s (Nat.le_max_left ..)).trans zw) yes,hit⟩
    · exact fun ⟨n,h⟩ => key.2.2 ⟨n,h.2⟩
    · exact fun ⟨t,u,h⟩ => d ⟨_,u,h.1⟩
  · exact ⟨p,⟨v,r,l,done⟩,d⟩

theorem someIff : SomeDelayed s q ↔ Possible s q ∧ Ready s (Outside s q) := by
  constructor
  · rintro ⟨f,ok,p,m,ready,no⟩
    refine ⟨⟨f,ok⟩,?_⟩
    intro n
    obtain ⟨t,r,h⟩ := ready n
    exact ⟨t,r,outsideMax s q ((readIff.mp (ok.1 0)).1 p m) (ok.2 p m) no t h⟩
  · rintro ⟨ok,live⟩
    have h := off s q
    exact ⟨Pool s q,build s q ok live,_,⟨h.1,h.2.1,live,h.2.2⟩,live,h.2.2⟩

theorem allIff : AllDelayed s q ↔ SomeDelayed s q := by
  constructor
  · exact fun ⟨f,h,⟨p,m⟩,each⟩ => ⟨f,h,p,m,each p m⟩
  · intro some
    obtain ⟨ok,live⟩ := (someIff s q).mp some
    have h := off s q
    exact ⟨Pool s q,build s q ok live,⟨_,h.1,h.2.1,live,h.2.2⟩,fun _ m => m.2.2⟩

/-- The same exclusion works against
all proposed families. Its particular witness may differ. Both sides
can hold even without a fit. Check Possible separately. -/
theorem forcedIff : ForcedDelay s q ↔
    ∃ x, Union (visit s) x ∧ ¬ Hit s (Avoid D q x) := by
  constructor
  · intro force
    apply Classical.byContradiction
    intro none
    have h : ∀ x, Union (visit s) x → Hit s (Avoid D q x) :=
      fun x m => Classical.byContradiction fun miss => none ⟨x,m,miss⟩
    obtain ⟨f,r,all⟩ := (achievedIff s q).mpr h
    obtain ⟨p,k,_,never⟩ := force f r
    exact never (all _ k)
  · rintro ⟨x,bad,no⟩ f ok
    obtain ⟨p,m,v,r,l,d⟩ := reason s q ok bad
    exact ⟨p,m,l,fun ⟨i,h⟩ => no ⟨i,largest v r (fun t pt xt => d ⟨t,xt,pt⟩) _ h⟩⟩

theorem offId (x : S) : Outside s id x ↔ ∀ i, ¬ D.Reach x (s.atTime i) := by
  constructor
  · exact fun h i r => (off s id).2.2 ⟨i,(off s id).1 r h⟩
  · intro no
    exact outsideMax s id (p := D.Reach x) (fun _ _ r w => w.trans r)
      (fun a h b eq => (show a = b from eq) ▸ h) (fun ⟨i,r⟩ => no i r) x (.refl _)

theorem bare (ok : Together (visit s)) : Possible s id := by
  obtain ⟨f,h⟩ := ok
  exact ⟨f,h,fun _ _ a u b eq => (show a = b from eq) ▸ u⟩

/-- No assumption that unchosen options are excluded, that a
rejection is immediately separated, or that any goal is achieved. -/
theorem recurring (ok : Together (visit s)) (many : Repeated s) : AllDelayed s id := by
  apply (allIff s id).mpr
  apply (someIff s id).mpr
  refine ⟨bare s ok,?_⟩
  intro n
  obtain ⟨i,r,x,h⟩ := many n
  refine ⟨x,(later s r).tail (s.available _ _ h),(offId s x).mpr ?_⟩
  intro j visit'
  apply jointIff.mp ok j x ((unionIff s x).mpr ⟨i,h⟩)
  exact fun t u => ⟨t,visit'.trans u,.refl _⟩

theorem repeatedIff (full : Full s) (ok : Together (visit s)) :
    AllDelayed s id ↔ Repeated s := by
  refine ⟨?_,recurring s ok⟩
  intro all
  obtain ⟨f,h,p,m,live,no⟩ := (allIff s id).mp all
  apply (Fulfillment.repeatedIff s).mpr
  rintro ⟨n,quiet⟩
  exact no (eventually s full quiet h.1 m (live 0))

#print axioms off
#print axioms outsideMax
#print axioms build
#print axioms someIff
#print axioms allIff
#print axioms forcedIff
#print axioms offId
#print axioms bare
#print axioms recurring
#print axioms repeatedIff

end DelayTest
