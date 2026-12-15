import ThreeTimesOfReturn
import BothCanReturn
import WithholdingTheSecond

/-! C and Y can now return together. Sharing everything makes a different interruption unavoidable, whichever way the remaining calls are ordered. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

theorem sourcesOfV (u : Bool) :
    serving (afterTwo u) V = {if u then (T,U) else (D,P)} ∧
    serving together V = {(T,U),(D,P)} ∧ V ∉ together.here := by
  cases u <;> decide

theorem afterReplies :
    times together {C,Y} 2 2 10 ∧ times together {V} 1 3 10 ∧
    times together {C,Y,V} 3 5 10 :=
  ⟨readTimes beyond_both.1 (by decide),readTimes beyond_both.1 (by decide),
    readTimes beyond_both.1 (by decide)⟩

theorem beforeSharing (u : Bool) :
    times (afterTwo u) {V} 1 1 (if u then 7 else 6) ∧
    ¬∃ n, maySee (afterTwo u) {C,Y} n := by
  refine ⟨readTimes (order u).2.2.2 (by cases u <;> decide),?_⟩
  rintro ⟨n,h⟩
  exact (by cases u <;> decide : ¬ ({C,Y} : State G) ⊆ harvest (afterTwo u))
    ((whenTogether (order u).2.2.2).mp h).1

theorem inEveryOrder (l : Script G) (h : Complete together l) :
    SharedRun together together.calls l ∧
    (shareAfter together together.calls l).1 = sceneAfter together l ∧
    V ∈ (sceneAfter together l).here ∧ (l.map child).count V = 3 ∧
    Returns.interrupted together V l ∧ ¬Returns.interrupted together C l ∧ ¬Returns.interrupted together Y l := by
  have a := beyond_both.1
  refine ⟨(a.share_runs l).mpr h.1,congrArg Prod.fst (a.share_end h.1),?_⟩
  rw [(a.outcome h).1,completeCount a h,atRest a h,atRest a h,atRest a h]
  decide

theorem original (u : Bool) (l : Script G) (h : Complete (afterTwo u) l) :
    Responding (afterTwo u) (afterTwo u).calls l ∧
    V ∈ (sceneAfter (afterTwo u) l).here ∧ (l.map child).count V = 1 ∧
    ¬Returns.interrupted (afterTwo u) V l := by
  have a := (order u).2.2.2
  refine ⟨all_respond h.1,?_⟩
  rw [(a.outcome h).1,completeCount a h,atRest a h]
  cases u <;> decide

end Composite.Possibility.Four.Echo.Linked.Crossing
