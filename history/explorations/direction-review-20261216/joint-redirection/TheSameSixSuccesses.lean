import OnlyTheHits

/-! An attempted contact can spend its only turn before its other participant exists. A pair of actual histories found by the concern and causal-order investigations. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Pending

/-- False means the last contact has yet to take place. True means
it was tried earlier. Its effects are always computed from the stock. -/
def before (spent : Bool) : Script M :=
  making ++ if spent then arrange 4 5 0 2 else (arrange 4 5 0 5).take 6

def remaining (spent : Bool) : Script M :=
  if spent then [] else (arrange 4 5 0 5).drop 6

def now (spent : Bool) := run source (before spent)
def marks (spent : Bool) := bare source (before spent)
def words (spent : Bool) := hear source (fun _ => []) (before spent)

theorem order :
    before false ++ remaining false = making ++ arrange 4 5 0 5 ∧
    before true ++ remaining true = making ++ arrange 4 5 0 2 ∧
    remaining false = [(b,g)] ∧ remaining true = [] ∧
    before false = making ++ [(c,f),(f,d),(f,key 4),(f,key 4),(key 4,d),(key 4,d)] ∧
    before true = making ++ [(c,f),(f,d),(f,key 4),(b,g),(f,key 4),(key 4,d),(key 4,d)] := by decide

theorem happened :
    let t := run source (making ++ [(c,f),(f,d),(f,key 4)])
    b ∉ t ∧ g ∈ t ∧ ¬enabled t b g ∧ step t b g = t ∧
    b ∈ step t f (key 4) ∧ b ∈ now false ∧ enabled (now false) b g := by decide

theorem indistinguishable :
    Shared.actual source (before true) = Shared.actual source (before false) ∧
    Shared.actual source (before false) = before false ∧
    record source (before true) ≠ record source (before false) := by
  refine ⟨?_,by decide,by decide⟩
  rw [includingFailures,includingFailures]
  exact Concern.Pending.arrangements.2.2.2.2.2.symm

theorem identical :
    now true = now false ∧ marks true = marks false ∧ words true = words false := by
  have all (z : Bool) := actualRuns source (before z) (fun _ => fresh) (fun _ => [])
  have e := all true
  rw [indistinguishable.1] at e
  exact ⟨e.1.symm.trans (all false).1,e.2.1.symm.trans (all false).2.1,
    e.2.2.symm.trans (all false).2.2⟩

theorem readyHere (spent : Bool) : stays 4 (now spent) (marks spent) := by
  have h : stays 4 (now false) (marks false) := Concern.Pending.atCut
  cases spent
  · exact h
  rw [identical.1,identical.2.1]
  exact h

theorem stillMissing (spent : Bool) : u ∉ now spent ∧ words spent b = [] := by
  cases spent <;> decide

theorem available (spent : Bool) : active (now spent) (marks spent) (key 4) :=
  ⟨(readyHere spent).1.2.2,(solo (readyHere spent)).1⟩

end Pending

end JointDecision.Attempts.Futures.Handoff.Shared
