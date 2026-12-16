import FromEarlierEncounters
import ThreeLosses

/-! Test against the previous mechanism on the same material transitions.
Keeping only live incidence can help at one time and lose a way to
respond at another. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H}

/-- Without an open cut, a waiting edge or a call, not even a real
one-step intervention creates an invitation under this mechanism.
This does not bound what several later encounters could do. -/
theorem exhausted (a : s.cuts = ∅) (b : s.calls = ∅) (c : s.later = ∅) (e : Call H) :
    (act s e).calls = ∅ ∧ (act s e).later = ∅ ∧ forward s ∅ e = ∅ := by
  have k : joins s e = ∅ := by simp [joins,a]
  have u : (act s e).calls = ∅ ∧ (act s e).later = ∅ := by
    unfold act
    split
    · split
      · simp [cut,k,remove,b,c]
      · simp [born,b,c]
    · exact ⟨b,c⟩
  have sub := (fewer_each s ∅ e).trans (after_action (empty_subset _) e)
  rw [u.1,subset_empty] at sub
  exact ⟨u.1,u.2,sub⟩

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked
open Composite.Ties

theorem turns_around (d : Bool) :
    (Invitation.drop (late d) U).here = (absent d).here ∧
    Invitation.Stopped (Invitation.drop (late d) U) ∧
    Lit (absent d) (onLoss (linked d) ∅ U) (firstPair d) := by
  obtain ⟨m,h,_⟩ := no_one_starts d
  have p : onLoss (linked d) ∅ U = (remove (linked d) U).calls :=
    (ready_once d {(U,K)} (Finset.mem_singleton_self _)).1
  rw [(first_chance d).2.2.2.2.2.2.1] at p
  rw [m,exactly,p]
  exact ⟨by cases d <;> decide,h,by cases d <;> unfold Lit <;> decide⟩

theorem one_more (d b : Bool) :
    let e := firstPair d
    (complete d b).here = (result d).here ∧
    (withdrawU d b).here = (Ties.act (result d) e).here ∧
    Invitation.Open (withdrawU d b) J ∧ U ∈ (returnedU d b).here ∧
    (Ties.act (result d) e).calls = ∅ ∧
    U ∉ (Ties.act (result d) e).here := by
  obtain ⟨_,a,_,u,_⟩ := wake_and_return d b
  have g : (complete d b).here = (result d).here := (settled d b).1
  have same : (withdrawU d b).here = (Ties.act (result d) (firstPair d)).here := by
    simp only [withdrawU,Ties.matter,Invitation.meet,g]
  dsimp only
  rw [u,g]
  exact ⟨rfl,same,a,by cases d <;> decide,
    (exhausted (s := result d) rfl rfl rfl _).1,by cases d <;> decide⟩

end Composite.Possibility.Four.Echo.Linked
