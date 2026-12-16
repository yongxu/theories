import RouteOpportunity

/-!
# An earlier exclusion can lose its last justification

Use additional *positive* comparisons along the same physical relation.
No new denial is needed for a contradiction. This file only quantifies
over continuations, without assuming they can be selected at will.
-/
set_option autoImplicit false
namespace RouteExtension

open Intrinsic Intrinsic.System Possibility RouteRecord RouteOpportunity
open EvidenceClosure DisclosedEnds

universe u
variable {S : Type u} {D : System S} {l ms : List (Move S)}
  {a z t y : S} {U : S → Prop}

/-- A possible further walk from z, with no fresh exclusions.
All original comparisons are retained when it is appended. -/
def Forward (D : System S) (z : S) (ms : List (Move S)) (t : S) :=
  Along D z ms t ∧ Seen D ms ∧ ∀ x, ¬ excluded ms x

def observe (D : System S) (s t : S) : Move S := ⟨s,t,D.step s,fun _ => False⟩

theorem empty (D : System S) (z : S) : Forward D z [] z :=
  ⟨.start,(fun _ m => nomatch m),fun _ ⟨_,_,m,_⟩ => nomatch m⟩

theorem observeNext (old : Forward D z ms t) (step : D.step t y) :
    Forward D z (observe D t y :: ms) y := by
  refine ⟨.next old.1 ⟨step,fun _ h => h,fun _ h => h.elim⟩,?_,?_⟩
  · intro c m
    cases m with
    | head => exact full step
    | tail _ k => exact old.2.1 c k
  · rintro x ⟨b,c,m,e,r⟩
    cases m with
    | head => exact r
    | tail _ k => exact old.2.2 x ⟨b,c,k,e,r⟩

theorem realize (r : D.Reach z t) : ∃ ms, Forward D z ms t := by
  induction r with
  | refl => exact ⟨[],empty _ _⟩
  | tail _ step ih =>
    obtain ⟨ms,f⟩ := ih
    exact ⟨_,observeNext f step⟩

theorem append (run : Along D a l z) (more : Along D z ms t) : Along D a (ms ++ l) t := by
  induction more with
  | start => exact run
  | next _ p ih => exact .next ih p

theorem seenAppend (old : Seen D l) (more : Seen D ms) : Seen D (ms ++ l) :=
  fun m h => (List.mem_append.mp h).elim (more m) (old m)

theorem same (f : Forward D z ms t) : excluded (ms ++ l) = excluded l := by
  funext x
  apply propext
  constructor
  · rintro ⟨b,c,m,e,r⟩
    rcases List.mem_append.mp m with k | k
    · exact (f.2.2 x ⟨b,c,k,e,r⟩).elim
    · exact ⟨b,c,k,e,r⟩
  · exact fun ⟨b,c,m,e,r⟩ => ⟨b,c,List.mem_append.mpr (.inr m),e,r⟩

theorem check (run : Along D a l z) (seen : Seen D l) (f : Forward D z ms t) :
    Consistent D (ms ++ l) ↔ Open D (excluded l) t := by
  rw [consistentIff (append run f.1) (seenAppend seen f.2.1),same f]

theorem before (r : D.Reach z t) (h : Open D U t) : Open D U z :=
  fun x m k => h x m fun b tb => k b (r.trans tb)

/-- If an explanation has become impossible, continuing to add
positive comparisons within the same dynamics cannot repair it. -/
theorem persistsFailure (run : Along D a l z) (seen : Seen D l) (f : Forward D z ms t)
    (bad : ¬ Consistent D l) : ¬ Consistent D (ms ++ l) :=
  fun good => bad ((consistentIff run seen).mpr
    (before (reached f.1) ((check run seen f).mp good)))

/-- Comparing a viable source with a proposed destination, a previously reachable continuation
becomes incompatible with the actual next state and with the rejected
alternative. Every continuation still reachable now can meet the latter. -/
theorem crossing (prior : Open D U z) (t : S) :
    ¬ Open D U t ↔ ∃ x, U x ∧ Keeps D t x ∧
      ∃ s, D.Reach z s ∧ ¬ D.Bounded x s ∧ ¬ D.Bounded t s := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    intro x old keep
    obtain ⟨s,r,n⟩ := available.mpr (prior x old)
    refine none ⟨x,old,keep,s,r,n,?_⟩
    rintro ⟨u,tu,su⟩
    obtain ⟨v,xv,uv⟩ := keep u tu
    exact n ⟨v,xv,su.trans uv⟩
  · exact fun ⟨x,h,k,_⟩ all => all x h k

/-- Any finite passage into failure has such a first physical step. -/
theorem first (prior : Open D U z) (r : D.Reach z y) (bad : ¬ Open D U y) :
    ∃ s t x, D.Reach z s ∧ D.step s t ∧ D.Reach t y ∧ Open D U s ∧
      U x ∧ Keeps D t x ∧ ∃ v, D.Reach s v ∧ ¬ D.Bounded x v ∧ ¬ D.Bounded t v := by
  induction r with
  | refl => exact (bad prior).elim
  | @tail s y r step ih =>
    by_cases good : Open D U s
    · obtain ⟨x,h,k,loss⟩ := (crossing good y).mp bad
      exact ⟨s,y,x,r,step,.refl _,good,h,k,loss⟩
    · obtain ⟨m,n,x,u,e,v,p,h,k,w⟩ := ih good
      exact ⟨m,n,x,u,e,v.tail step,p,h,k,w⟩

#print axioms empty
#print axioms observeNext
#print axioms realize
#print axioms append
#print axioms seenAppend
#print axioms same
#print axioms check
#print axioms before
#print axioms persistsFailure
#print axioms crossing
#print axioms first

end RouteExtension
