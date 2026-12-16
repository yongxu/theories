import LastingReasons

/-!
# Securing the old explanation may itself narrow what can happen

If two continuations settle earlier exclusions in opposite ways,
then *both* sacrifice previously possible consequences. No conclusion
here recommends making an old explanation impossible to overturn.
-/
set_option autoImplicit false
namespace ReasonFork

open Intrinsic Intrinsic.System Possibility RouteRecord RouteOpportunity
open RouteExtension LastingReasons DisclosedEnds EvidenceClosure

universe u
variable {S : Type u} {D : System S} {l ms ns : List (Move S)}
    {U : S → Prop} {a z t y : S}

theorem failure : ¬ Apart D U z ↔ ∃ y, D.Reach z y ∧ ¬ Open D U y := by
  rw [← foreverIff]
  constructor
  · exact fun h => Classical.byContradiction fun miss =>
      h fun y r => Classical.byContradiction fun n => miss ⟨y,r,n⟩
  · exact fun ⟨y,r,n⟩ all => n (all y r)

theorem cannotRejoin (h : Apart D U t) (bad : ¬ Open D U y) : ¬ D.Bounded t y :=
  fun ⟨_,ts,ys⟩ => bad (before ys (apartOpen (apartLater h ts)))

theorem narrowed (zt : D.Reach z t) (zy : D.Reach z y) (split : ¬ D.Bounded t y) :
    ¬ Keeps D z t ∧ ¬ Keeps D z y :=
  ⟨fun k => split (k y zy),
    fun k => let ⟨u,yu,tu⟩ := k t zt
             split ⟨u,tu,yu⟩⟩

/-- Neither destination can preserve all preceding possibilities. The
two particular missing goals are the upward closures of the opposite
destinations. The proof applies to *every* such pair. -/
theorem cost (run : Along D a l z) (seen : Seen D l)
    (left : Forward D z ms t) (right : Forward D z ns y)
    (safe : Secure D (ms ++ l) t) (refuted : ¬ Consistent D (ns ++ l)) :
    ¬ D.Bounded t y ∧ ¬ Keeps D z t ∧ ¬ Keeps D z y := by
  have stable := (secureIff (append run left.1) (seenAppend seen left.2.1)).mp safe
  rw [same left] at stable
  have split := cannotRejoin stable (fun h => refuted ((check run seen right).mpr h))
  exact ⟨split,narrowed (reached left.1) (reached right.1) split⟩

theorem canFail (run : Along D a l z) (seen : Seen D l) :
    ¬ Secure D l z ↔ ∃ ns y, Forward D z ns y ∧ ¬ Consistent D (ns ++ l) := by
  rw [secureIff run seen,failure]
  constructor
  · rintro ⟨y,r,h⟩
    obtain ⟨ns,right⟩ := realize r
    exact ⟨ns,y,right,fun c => h ((check run seen right).mp c)⟩
  · rintro ⟨ns,y,right,h⟩
    exact ⟨y,reached right.1,fun c => h ((check run seen right).mpr c)⟩

theorem forkIff (run : Along D a l z) (seen : Seen D l) :
    Single D l ∧ ¬ Secure D l z ↔
    ∃ ms ns t y, Forward D z ms t ∧ Forward D z ns y ∧
      Secure D (ms ++ l) t ∧ ¬ Consistent D (ns ++ l) ∧
      ¬ D.Bounded t y ∧ ¬ Keeps D z t ∧ ¬ Keeps D z y := by
  rw [secureLaterIff run seen,canFail run seen]
  constructor
  · rintro ⟨⟨ms,t,left,h⟩,⟨ns,y,right,n⟩⟩
    exact ⟨ms,ns,t,y,left,right,h,n,cost run seen left right h n⟩
  · rintro ⟨ms,ns,t,y,left,right,h,n,_⟩
    exact ⟨⟨ms,t,left,h⟩,⟨ns,y,right,n⟩⟩

/-- If explanations require several goals, no mere extension can make
the record immune. It may have failed already at the chosen destination. -/
theorem alwaysExposed (run : Along D a l z) (seen : Seen D l) :
    ¬ Single D l ↔ ∀ ms t, Forward D z ms t →
      ∃ ns y, Forward D t ns y ∧ ¬ Consistent D (ns ++ (ms ++ l)) := by
  rw [secureLaterIff run seen]
  constructor
  · intro none ms t f
    exact (canFail (append run f.1) (seenAppend seen f.2.1)).mp fun h => none ⟨ms,t,f,h⟩
  · rintro expose ⟨ms,t,f,h⟩
    exact (canFail (append run f.1) (seenAppend seen f.2.1)).mpr (expose ms t f) h

#print axioms failure
#print axioms cannotRejoin
#print axioms narrowed
#print axioms cost
#print axioms canFail
#print axioms forkIff
#print axioms alwaysExposed

end ReasonFork
