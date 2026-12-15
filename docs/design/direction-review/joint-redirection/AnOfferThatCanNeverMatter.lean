import WhoCanWaitForTheNewArrival

/-! Different written offers may be indistinguishable even after every continuation. Drop those which cannot activate under any future stock. Keep the entire inherited register field. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open Intrinsic AfterChoice

def practical (B : Notes G) := B.filter fun p => p.1*p.2 ≠ p.2*p.1

theorem keepOnlyPractical {B C : Notes G} (same : practical B = practical C)
    (s : State G) (x y : G) :
    practical (update s B x y) = practical (update s C x y) := by
  ext p
  by_cases eq : p.1*p.2 = p.2*p.1
  · simp [practical,eq]
  have h : p ∈ B ↔ p ∈ C := by
    simpa [practical,eq] using (show p ∈ practical B ↔ p ∈ practical C by rw [same])
  unfold practical update
  split
  · simp only [mem_filter,mem_erase,h]
  split
  · simp only [mem_filter,mem_insert,h]
  simp only [mem_filter,h]

def view (t : Place G) := (t.stock,t.marks,practical t.records,t.agenda)

theorem visibleMove {t v : Place G} (same : view t = view v) (x y : G) (L : Script G) :
    view (use t x y L) = view (use v x y L) := by
  simp only [view,Prod.mk.injEq] at same
  simp only [view,use,same.1,same.2.1,keepOnlyPractical same.2.2.1]

theorem sameView : Matches (Next (G := G)) (fun t v => view t = view v) := by
  intro t v same w via
  have h := same
  simp only [view,Prod.mk.injEq] at h
  cases via with
  | planned head =>
    exact ⟨_,.planned (h.2.2.2.symm.trans head),visibleMove same _ _ _⟩
  | @returnOf x y debt on =>
    have actual : (x,y) ∈ practical t.records := mem_filter.mpr ⟨debt,on.2.2⟩
    rw [h.2.2.1] at actual
    have can : enabled v.stock x y := h.1 ▸ on
    refine ⟨_,.returnOf (mem_filter.mp actual).1 can,?_⟩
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
