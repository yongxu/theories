import ChangingTheRadius
import WhenNothingJoins

/-! Same length and direct record, opposite successful actions. During this interval all calls are marked, so each endpoint can also read its marks. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

def preceding (b : Bool) : Call G := if b then (T,U) else (U,A)
def afterOne (b : Bool) := Ties.act together (preceding b)
def directDP (s : Site) := Ties.view s (pair (D,P))
def answerDP (s : Site) (b : Bool) := if b then Ties.act s (D,P) else s

theorem realPredecessors (b : Bool) :
    SharedRun together together.calls [preceding b] ∧ VisiblePath together [preceding b] ∧
    shareAfter together together.calls [preceding b] = (afterOne b,(afterOne b).calls) ∧
    Ready (afterOne b) (D,P) ∧ directDP (afterOne b) = directDP together ∧
    (V ∈ (afterOne b).here ↔ b = true) ∧
    (V ∈ two (afterOne b) (D,P) ↔ b = true) ∧ V ∉ one (afterOne b) (D,P) := by
  have h : Ties.Local together [preceding b] := by
    cases b <;> simp only [Ties.Local] <;> decide
  refine ⟨(joint_outcome.1 _).mpr h,?_,joint_outcome.2.1 _ h,?_⟩
  · cases b <;> simp only [VisiblePath] <;> decide
  cases b <;> simp only [scene_eq] <;> decide

theorem mustChange (b choice : Bool) :
    V ∈ (answerDP (afterOne b) choice).here ↔ choice = !b := by
  cases b <;> cases choice <;> decide

/-- m can contain the time, all previous views through the common
prefix, and any prearranged plan. The action of the other pair is
not reported separately. -/
theorem stillOpposite {Memory : Type*} (m : Memory) (update : Memory → Site → Memory)
    (choose : Memory → Bool) :
    ¬ ∀ b, V ∈ (answerDP (afterOne b) (choose (update m (directDP (afterOne b))))).here := by
  intro succeeds
  have left := (mustChange true _).mp (succeeds true)
  have right := (mustChange false _).mp (succeeds false)
  rw [(realPredecessors true).2.2.2.2.1] at left
  rw [(realPredecessors false).2.2.2.2.1] at right
  exact Bool.false_ne_true (left.symm.trans right)

theorem fromTwoLayers (b : Bool) :
    V ∈ (answerDP (afterOne b) (decide (V ∉ two (afterOne b) (D,P)))).here := by
  rw [mustChange]
  cases b <;> decide

theorem releaseTest (u : Bool) (l : Script G) (f : Call G)
    (p : Ties.Local (retained u) l) (k : Ready (sceneAfter (retained u) l) f)
    (present : V ∈ (sceneAfter (retained u) l).here)
    (loss : V ∉ (Ties.act (sceneAfter (retained u) l) f).here) :
    let s := sceneAfter (retained u) l
    joins s f = ∅ ∧ (Ties.act s f).calls = s.calls ∧ (Ties.act s f).later = s.later :=
  (afterEveryLoss (.inr ⟨_,_,(kept u).1⟩) p k present loss).2

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
