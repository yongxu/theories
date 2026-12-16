import ThreeInsteadOfTwo
import QuietAttempts
import Readiness
import SameSuccessfulPast

/-! Only successful attempts alter the material, the role history and the inherited message registers. A missed action can nevertheless have spent the last attempt in a schedule. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared

def record (s : State G) : Script G → List (Option (Call G))
  | [] => []
  | (i,j)::rest =>
    (if enabled s i j then some (i,j) else none) :: record (step s i j) rest

def actual (s : State G) (L : Script G) := (record s L).filterMap id

theorem includingFailures (s : State G) (L : Script G) :
    actual s L = Concern.Pending.contacts s L := by
  induction L generalizing s with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨i,j⟩ := c
    by_cases on : enabled s i j
    · simp only [actual,record,on,if_true,List.filterMap_cons,Concern.Pending.contacts]
      exact congrArg (List.cons (i,j)) (ih _)
    simp only [actual,record,on,if_false,List.filterMap_cons,Concern.Pending.contacts,
      show step s i j = s from if_neg on]
    exact ih s

theorem actualRuns (s : State G) (L : Script G) (μ : Field G) (w : G → Roles.Word) :
    run s (actual s L) = run s L ∧
    written s μ (actual s L) = written s μ L ∧
    Roles.hear s w (actual s L) = Roles.hear s w L := by
  have same := Concern.Pending.replay s L μ
  rw [← includingFailures] at same
  refine ⟨same.1,same.2,?_⟩
  clear same μ
  induction L generalizing s w with
  | nil => rfl
  | cons pair L ih =>
    obtain ⟨i,j⟩ := pair
    have advance (d : Script G) :
        Roles.hear s w ((i,j)::d) =
        Roles.hear (step s i j) (fun k => Roles.note s i j k (w k)) d := rfl
    by_cases on : enabled s i j
    · have eq : actual s ((i,j)::L) = (i,j) :: actual (step s i j) L := by
        simp [actual,record,on]
      rw [eq,advance,advance]
      exact ih _ _
    have unchanged : step s i j = s := if_neg on
    have eq : actual s ((i,j)::L) = actual s L := by simp [actual,record,on,unchanged]
    have no : (fun k => Roles.note s i j k (w k)) = w := by
      funext k; simp [Roles.note,on]
    rw [eq,advance,unchanged,no]
    exact ih _ _

end Handoff.Shared

end JointDecision.Attempts.Futures
