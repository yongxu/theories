import ChoiceAcrossTrials
import EitherSideCanAsk

/-! The assessed outcomes are those of the actual two attempts. A named first operand may be absent. On a miss the same fallback runs in either world. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

def material (left : Bool) := if left then afterBoth else intact
def scene (left withdraw : Bool) :=
  if withdraw then (material left).erase v else material left
def assess (t : State M) (x : M) : Bool × Bool × Bool :=
  let p := probeThenMake x v a h
  (firstRead t p, decide (t ⊆ finish t 1 p), decide (finish t 2 p = insert v t))
def outcomesOf (left : Bool) (x : M) (withdraw : Bool) := assess (scene left withdraw) x

def expected (hit safe : Bool) (withdraw : Bool) : Bool × Bool × Bool :=
  if withdraw then (false,true,true) else (hit,safe,hit)

theorem whenMissing {t : State M} (off : v ∉ t) (on : enabled t a h) (x : M) :
    assess t x = (false,true,true) := by
  have miss : ¬enabled t x v := fun q => off q.2.1
  have left : step t a h = insert v t := (exchanges off on (by decide)).1
  simp [assess,firstRead,probeThenMake,path,finish,run,miss,show step t x v = t from if_neg miss,left]

theorem whenPresent {t : State M} (here : v ∈ t) (on : enabled t a h) (x : M) :
    assess t x = (decide (enabled t x v),decide (t ⊆ step t x v),decide (enabled t x v)) := by
  by_cases hit : enabled t x v
  · simp [assess,firstRead,probeThenMake,path,finish,run,hit,Composite.undo,insert_eq_of_mem here]
  have bad : step t a h ≠ t := by
    intro e
    have q : v ∈ step t a h := e.symm ▸ here
    rw [step,if_pos on,show a*h = v by decide,target] at q
    exact q here
  simp [assess,firstRead,probeThenMake,path,finish,run,hit,show step t x v = t from if_neg hit,
    bad,insert_eq_of_mem here]

theorem enacted (w : Bool) (x : M) :
    outcomesOf w x = expected (decide (enabled (material w) x v))
        (decide (material w ⊆ step (material w) x v)) := by
  funext r
  cases r
  · exact whenPresent (t := material w) (by cases w <;> decide) (by cases w <;> decide) x
  exact whenMissing (t := (material w).erase v) (notMem_erase _ _) (by cases w <;> decide) x

theorem reaches (w : Bool) :
    outcomesOf w (runner w) = expected true true ∧
    outcomesOf w a = expected true false ∧
    outcomesOf w v = expected false true := by
  rw [enacted,enacted,enacted]
  have check : enabled (material w) (runner w) v ∧
      material w ⊆ step (material w) (runner w) v ∧
      enabled (material w) a v ∧ ¬material w ⊆ step (material w) a v ∧
      ¬enabled (material w) v v ∧ material w ⊆ step (material w) v v := by
    cases w <;> decide
  obtain ⟨p,q,r,s,o,t⟩ := check
  simp only [decide_eq_true p,decide_eq_true q,decide_eq_true r,decide_eq_false s,
    decide_eq_false o,decide_eq_true t,and_self]

theorem onlySafe (w : Bool) (x : M) :
    outcomesOf w x = expected true true ↔ x = runner w := by
  refine ⟨fun e => ?_,fun eq => eq.symm ▸ (reaches w).1⟩
  rw [enacted] at e
  have q := congrFun e false
  simp only [expected,Bool.false_eq_true,if_false,Prod.mk.injEq,decide_eq_true_eq] at q
  have only : eligible (material w) (material w) v = {runner w} := by
    cases w
    · exact changeOfPlace.1
    exact changeOfPlace.2.2.1
  rw [← mem_singleton (a := runner w) (b := x),← only]
  refine mem_filter.mpr ⟨q.1.1,q.1.2.2,fun h => ?_⟩
  have bad := q.2.1 h
  rw [step,if_pos q.1,target] at bad
  exact bad h

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
