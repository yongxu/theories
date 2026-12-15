import WhoCanWaitForTheNewArrival
import AfterLoss

/-! Different written offers may be indistinguishable even after every continuation. Drop precisely the pairs ruled out by the reachable material closure. This is a test on available pairs, not their priority. Keep the entire inherited register field. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open Intrinsic AfterChoice Composite.Possibility.Loss JointDecision.Residue

def practical (s : State G) (B : Notes G) (p : Call G) :=
  p ∈ B ∧ May s p.1 p.2

theorem withinReach (s : State G) (x y : G) : reaches s (step s x y) := by
  by_cases h : enabled s x y
  · exact ⟨[(x,y)],⟨h,trivial⟩,rfl⟩
  rw [step,if_neg h]
  exact Residue.same _

theorem keepOnlyPractical {B C : Notes G} (same : practical s B = practical s C)
    (x y : G) :
    practical (step s x y) (update s B x y) =
      practical (step s x y) (update s C x y) := by
  funext p
  apply propext
  by_cases eq : May (step s x y) p.1 p.2
  · have may := possible_before (withinReach s x y) eq
    have h : p ∈ B ↔ p ∈ C := by
      simpa [practical,may] using Iff.of_eq (congrFun same p)
    unfold practical update
    split
    · simp only [mem_filter,mem_erase,h]
    split
    · simp only [mem_filter,mem_insert,h]
    simp only [h]
  simp [practical,eq]

def view (t : Place G) := (t.stock,t.marks,practical t.stock t.records,t.agenda)

theorem visibleMove {t v : Place G} (same : view t = view v) (x y : G) (L : Script G) :
    view (use t x y L) = view (use v x y L) := by
  simp only [view,Prod.mk.injEq] at same
  obtain ⟨st,mm,notes,_⟩ := same
  rw [st] at notes
  simp only [view,use,st,mm,keepOnlyPractical notes]

theorem sameView : Matches (Next (G := G)) (fun t v => view t = view v) := by
  intro t v same w via
  have h := same
  simp only [view,Prod.mk.injEq] at h
  cases via with
  | planned head =>
    exact ⟨_,.planned (h.2.2.2.symm.trans head),visibleMove same _ _ _⟩
  | @returnOf x y debt on =>
    have actual : practical t.stock t.records (x,y) :=
      ⟨debt,t.stock,Residue.same _,on⟩
    rw [h.2.2.1] at actual
    have can : enabled v.stock x y := h.1 ▸ on
    refine ⟨_,.returnOf actual.1 can,?_⟩
    rw [h.2.2.2]
    exact visibleMove same _ _ _

/-- Matching preserves the observable results of every completed run,
without a bound on the length of a subsequent common list of attempts. -/
theorem allLater {t v : Place G} (same : view t = view v)
    (L : Script G) (w : Place G) (done : finishes {t with agenda := L} w) :
    ∃ z, finishes {v with agenda := L} z ∧ view w = view z := by
  let l := {t with agenda := L}
  let r := {v with agenda := L}
  have also : view l = view r := by
    simp only [view,Prod.mk.injEq] at same
    exact Prod.ext same.1 (Prod.ext same.2.1 (Prod.ext same.2.2.1 rfl))
  obtain ⟨z,h,eq⟩ := AfterChoice.follow (D := process l) sameView also done.1
  refine ⟨z,⟨apartRoot l r h,?_⟩,eq⟩
  intro a stepTaken
  obtain ⟨d,move,_⟩ := sameView (Eq.symm eq) stepTaken
  exact done.2 d move

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
