import ResponsesUnderBothOutcomes

/-! A central issuer can name anyone. Its input can be any observation. It must decide before knowing which continuation occurs. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

variable {V : Type*}

theorem sameOptions (w u : Bool) (x : M) : ∃ y, outcomesOf w x = outcomesOf u y := by
  rw [enacted]
  by_cases hit : enabled (material w) x v
  · rw [decide_eq_true hit]
    by_cases safe : material w ⊆ step (material w) x v
    · rw [decide_eq_true safe]
      exact ⟨_,(reaches u).1.symm⟩
    rw [decide_eq_false safe]
    exact ⟨_,(reaches u).2.1.symm⟩
  have safe : material w ⊆ step (material w) x v := by rw [step,if_neg hit]
  rw [decide_eq_false hit,decide_eq_true safe]
  exact ⟨_,(reaches u).2.2.symm⟩

theorem matchBothWays (read : Bool → V) :
    Intrinsic.ForceMatches Trials.step (Trials.same read outcomesOf) :=
  Trials.answers.mpr (fun w u _ => sameOptions w u)

theorem ifAndOnlyIf (read : Bool → V) :
    Intrinsic.UniformFor Trials.step (Trials.same read outcomesOf) ↔ read false ≠ read true := by
  rw [Trials.action]
  constructor
  · intro all same
    obtain ⟨i,choose⟩ := all false (runner false)
    have one := (onlySafe false i).mp ((choose false rfl).symm.trans (reaches false).1)
    have two := (onlySafe true i).mp ((choose true same).symm.trans (reaches false).1)
    exact (by decide : runner false ≠ runner true) (one.symm.trans two)
  intro diff w x
  refine ⟨x,fun u same => ?_⟩
  have eq : w = u := by
    cases w <;> cases u
    · rfl
    · exact (diff same).elim
    · exact (diff same.symm).elim
    rfl
  rw [eq]

def see (direct left : Bool) :=
  heard (if left && !direct then hidden else via left) f

theorem fromItsOwnPast (direct : Bool) :
    Intrinsic.UniformFor Trials.step (Trials.same (see direct) outcomesOf) ↔ direct = true := by
  rw [ifAndOnlyIf]
  cases direct
  · exact iff_of_false (fun h => h (words.1.trans words.2.1.symm)) (by decide)
  have diff : heard stay f ≠ heard involved f := by rw [words.1,words.2.2.1];decide
  exact iff_of_true diff rfl

theorem finer (read : Bool → V) (same : read false = read true) :
    ¬Intrinsic.ForceMatches Trials.step
      (Trials.same read (fun w i b => (outcomesOf w i b, i))) := by
  intro all
  obtain ⟨j,eq⟩ := Trials.answers.mp all false true same (runner false)
  have ident := (Prod.mk.inj (congrFun eq true)).2
  subst j
  have ok : outcomesOf false (runner false) = outcomesOf true (runner false) := by
    funext b
    exact (Prod.mk.inj (congrFun eq b)).1
  exact (by decide : runner false ≠ runner true)
    ((onlySafe true _).mp (ok.symm.trans (reaches false).1))

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
