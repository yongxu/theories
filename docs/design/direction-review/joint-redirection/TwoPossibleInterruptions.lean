import OnlyOneFixedAbsence

/-! Choose the plan before knowing the law. Every execution can spare all but one item for its entire duration. No plan can name even one single exception in advance. Both the time and the number of items potentially exposed are exact. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

def tryWithE := askAgain e d u
def second (answers : List Bool) := decide (answers = [true,true,true])
def fixedStock := (bothPresent.erase u).erase d

theorem atTheSameSize {R : Rule M} (ok : admitted R) :
    R bothPresent (e,d) = R bothPresent (a,h) := by
  let x := g * key 4
  rw [ok.1 _ bothPresent rfl x e d,show x*e*x⁻¹=a by decide,show x*d*x⁻¹=h by decide]

theorem oneEach (R : Rule M) :
    (held R (bothPresent.erase u) bothPresent 3 tryWithE ∨
      held R (bothPresent.erase d) bothPresent 3 tryWithE) ∧
    alwaysLeft e (route R bothPresent 3 tryWithE) ∧
    reads R bothPresent 3 tryWithE = [true,R bothPresent (e,d),true] :=
  privateAnswer (by decide) (by decide) (by decide) (by decide) R

theorem fewer {G : Type*} [Group G] [DecidableEq G]
    {s P Q : State G} {R : Rule G} {L : Script G}
    (smaller : P ⊆ Q) (keep : safeguards R Q s L) : safeguards R P s L := by
  induction L generalizing s with
  | nil => exact Subset.trans smaller keep
  | cons z L ih => exact ⟨Subset.trans smaller keep.1,ih keep.2⟩

theorem works : keeping fixedStock 3 tryWithE second := by
  intro R ok
  obtain ⟨cases,_,report⟩ := oneEach R
  constructor
  · rcases cases with x | x
    · exact ⟨fewer (show fixedStock ⊆ bothPresent.erase u by decide) x.1,x.2⟩
    exact ⟨fewer (show fixedStock ⊆ bothPresent.erase d by decide) x.1,x.2⟩
  rw [report,atTheSameSize ok,theNextChoice]
  simp [second]

theorem exactPrice :
    fixedStock.card + 2 = bothPresent.card ∧ v ∈ fixedStock ∧
    keeping fixedStock 3 tryWithE second ∧
    ∀ P n p judge, keeping P n p judge → P.card ≤ fixedStock.card ∧ 3 ≤ n := by
  have size : fixedStock.card + 2 = bothPresent.card := by decide
  refine ⟨size,by decide,works,fun P n p judge ok => ?_⟩
  obtain ⟨price,time⟩ := risk ok
  exact ⟨by omega,time⟩

/-- Without any symmetry at all, the same three attempts can still
answer the question, but this time v itself is one of the two at risk. -/
theorem atSource (R : Rule M) :
    let p := askAgain a h v
    (held R (bothPresent.erase v) bothPresent 3 p ∨
      held R (bothPresent.erase h) bothPresent 3 p) ∧
    alwaysLeft a (route R bothPresent 3 p) ∧
    (second (reads R bothPresent 3 p) = true ↔ v ∈ applyRule R bothPresent (a,h)) := by
  obtain ⟨first,join,saw⟩ := privateAnswer (x := a) (y := h) (z := v) (s := bothPresent)
    (by decide) (by decide) (by decide) (by decide) R
  exact ⟨first,join,by simp [saw,second,theNextChoice]⟩

/-- Permitting a dependence on size already suffices to defeat
every plan safe on the old path, even with the entire film. -/
theorem allSafe {n : ℕ} {p : Plan M} (ok : safe old bothPresent n p)
    (reset : Bool) (μ : Shared.Field M) :
    let R : Rule M := atMost bothPresent.card involutiveLeft
    let l := route R bothPresent n p
    admitted R ∧ l = route old bothPresent n p ∧
    film R bothPresent l = film old bothPresent l ∧
    tags R reset bothPresent μ l = written bothPresent μ l ∧
    v ∈ applyRule R bothPresent (a,h) ∧ v ∉ applyRule old bothPresent (a,h) := by
  obtain ⟨same,eq,_,tagsEq⟩ := fullRecord ok involutiveLeft reset μ
  refine ⟨⟨?_,?_⟩,same,eq,tagsEq,by decide,by decide⟩
  · intro s t card r x y
    simp only [atMost,card,involutiveLeft,square]
  intro l
  apply lessOften _ (pastLeft l)
  exact fun _ _ h => ((Bool.and_eq_true _ _).mp h).2

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
