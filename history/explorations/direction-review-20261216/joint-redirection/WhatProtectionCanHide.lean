import TheShortestTests
import AnAbsenceOneCannotCheck

/-! Keeping everything in the initial stock can make every safe test uninformative, however many later contacts it allows. The comparison includes the full sequence of stocks and all local records. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

/-- The additional latitude affects duplicates on small stocks only. -/
def atMost (k : ℕ) (R : Rule G) : Rule G :=
  fun s p => decide (s.card ≤ k) && R s p

theorem smallSame (keep : P ⊆ s) (after : P ⊆ step s x y) (R : Rule G) :
    applyRule (atMost P.card R) s (x,y) = step s x y := by
  apply (sameStep _ _ _).mpr
  rintro ⟨on,here⟩
  have huge : ¬s.card ≤ P.card := by
    intro le
    have sub : s = P := (eq_of_subset_of_card_le keep le).symm
    exact notTheProduct on after keep (sub ▸ here)
  simp [atMost,huge]

theorem sameEverywhere (keep : safeguards old P s L) (R : Rule G) :
    film (atMost P.card R) s L = film old s L := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨x,y⟩ := p
    rw [safeguards,alwaysOld] at keep
    rw [film,film,alwaysOld,smallSame keep.1 (atStart keep.2),ih keep.2]

theorem noClue (keep : safe old s n p) (R : Rule G) :
    route (atMost s.card R) s n p = route old s n p := by
  suffices ∀ {P : State G}, safeguards old P s (route old s n p) →
      route (atMost P.card R) s n p = route old s n p from this keep
  clear keep
  induction n generalizing s p with
  | zero => intros; rfl
  | succ n ih =>
    cases p with
    | stop => intros; rfl
    | ask x y l r =>
      intro P keep
      rw [route,safeguards,alwaysOld] at keep
      rw [route,route,alwaysOld,smallSame keep.1 (atStart keep.2)]
      exact congrArg _ (ih keep.2)

theorem fullRecord (keep : safe old s n p) (R : Rule G) (reset : Bool) (μ : Field G) :
    let F := atMost s.card R
    let l := route F s n p
    l = route old s n p ∧ film F s l = film old s l ∧
      reads F s n p = reads old s n p ∧ tags F reset s μ l = written s μ l := by
  have same := noClue keep R
  have all := sameEverywhere keep R
  dsimp only
  unfold reads
  rw [same]
  exact ⟨rfl,all,fromFilm _ _ _ all,sameTags _ _ _ _ _ all⟩

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
