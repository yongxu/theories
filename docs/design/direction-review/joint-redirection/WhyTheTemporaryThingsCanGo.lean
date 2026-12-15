import WhenKnowingIsCostly

/-! We need not assume a way of withdrawing either temporary product. The ninth and tenth steps from the two starting items already determine their removal under simultaneous renaming. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

variable {R : Rule M}

theorem later {G : Type*} [Group G] [DecidableEq G] (law : Rule G)
    (s : State G) (L T : Script G)
    (seen : film law s (L ++ T) = film old s (L ++ T)) :
    film law (run s L) T = film old (run s L) T := by
  induction L generalizing s with
  | nil => exact seen
  | cons p L ih =>
    rcases p with ⟨x,y⟩
    simp only [List.cons_append,film,List.cons.injEq,alwaysOld] at seen
    have sub := seen.2
    rw [seen.1] at sub
    exact ih _ sub

theorem earlierDuplicates (eligible : plausible R) :
    ∀ t, R t (g,b) = false ∧ R t (f,d) = false := by
  let s := run source (making.take 8)
  have before : history false = making.take 8 ++
      (g,b)::(f,d)::(history false).drop 10 := by decide
  have film0 := eligible.2 false
  rw [before] at film0
  have part := later _ _ _ _ film0
  simp only [film,List.cons.injEq,alwaysOld] at part
  have gb : R s (g,b) = false := (sameStep _ _ _).mp part.1 (by unfold Concern.Arrangements.repeats; decide)
  have followup := part.2
  rw [part.1] at followup
  have fd : R (step s g b) (f,d) = false :=
    (sameStep _ _ _).mp followup.1 (by unfold Concern.Arrangements.repeats; decide)
  intro t
  have any (s : State M) (i j : M) : R s (i,j) = R t (i,j) := by
    simpa using eligible.1 s t 1 i j
  exact ⟨(any s g b).symm.trans gb,(any _ f d).symm.trans fd⟩

theorem clearBoth (eligible : plausible R) (t : State M) :
    R t (g,b) = false ∧ R t (h,d) = false ∧ R t (h,a) = false := by
  obtain ⟨gb,fd⟩ := earlierDuplicates eligible t
  rw [eligible.1 t t v f d,show v*f*v⁻¹=h by decide,show v*d*v⁻¹=d by decide] at fd
  refine ⟨gb,fd,?_⟩
  let x := key 4*f
  rw [eligible.1 t t x g b,show x*g*x⁻¹=h by decide,show x*b*x⁻¹=a by decide] at gb
  exact gb

theorem sameQuestion (R : Rule M) (rename : invariant R) (s : State M) :
    R s (b,d) = R bothPresent (a,h) := by
  let x := g*c
  rw [rename s bothPresent x b d,show x*b*x⁻¹=a by decide,show x*d*x⁻¹=h by decide]

/-- The answer refers to this specific next action, not to
the desirability of the item, or even whether it is still present later. -/
theorem theNextChoice (R : Rule M) :
    v ∈ applyRule R bothPresent (a,h) ↔ R bothPresent (a,h) = true := by
  have on : enabled bothPresent a h := by decide
  have now : v ∈ bothPresent := by decide
  simp [applyRule,on,show a*h=v by decide,now,step]
  split <;> simp_all

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
