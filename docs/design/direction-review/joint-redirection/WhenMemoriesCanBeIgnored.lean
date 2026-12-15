import ChangingWhileStillOwed
import Matching

/-! For a specified question, when may two paths rejoin before they
stop? Match subsequent steps in both directions. The terminal record
may include more than is needed for the material answer. -/
set_option autoImplicit false
namespace JointDecision.AfterChoice
open Intrinsic
universe u v
variable {S : Type u} {A : Type v} {D : System S} {R : S → S → Prop}

theorem follow {x y z : S} (moves : Matches D.step R) (related : R x y)
    (way : D.Reach x z) : ∃ w, D.Reach y w ∧ R z w := by
  induction way with
  | refl => exact ⟨y,.refl _,related⟩
  | tail _ step ih =>
    obtain ⟨t,via,same⟩ := ih
    obtain ⟨w,next,eq⟩ := moves same step
    exact ⟨w,.tail via next,eq⟩

/-- Reachable forks can rejoin at different states whose further
steps match. Terminal observations determine exactly the required
equivalence at stops. -/
theorem matchingBeforeTheEnd (wf : WellFounded fun u v => D.step v u)
    (moves : Matches D.step R) (sym : ∀ a b, R a b → R b a) (read : S → A)
    (terminal : ∀ x y, (∀ z, ¬D.step x z) → (∀ z, ¬D.step y z) →
      (R x y ↔ read x = read y)) :
    finalAt D read D.root ↔
      ∀ x y z, D.Reach D.root x → D.step x y → D.step x z →
        ∃ a b, D.Reach y a ∧ D.Reach z b ∧ R a b := by
  rw [matching wf]
  constructor
  · intro ok x y z reach ys zs
    obtain ⟨a,b,ae,be,eq⟩ := ok x y z reach ys zs
    exact ⟨a,b,ae.1,be.1,(terminal _ _ ae.2 be.2).mpr eq⟩
  intro ok x y z reach ys zs
  obtain ⟨a,b,ay,bz,eq⟩ := ok x y z reach ys zs
  obtain ⟨v,hv⟩ := inevitable wf a
  obtain ⟨w,later,r⟩ := follow moves eq hv.1
  have halt : ∀ t, ¬D.step w t := by
    intro t go
    obtain ⟨k,st,_⟩ := moves (sym _ _ r) go
    exact hv.2 _ st
  exact ⟨v,w,fromBefore ay hv,⟨bz.trans later,halt⟩,(terminal _ _ hv.2 halt).mp r⟩

end JointDecision.AfterChoice

namespace JointDecision.Attempts.Futures.Handoff.Shared.Standing
open Composite Intrinsic AfterChoice
variable {G : Type*} [Group G] [DecidableEq G]

def presentWork (t : Place G) := (t.stock,t.records,t.agenda)
def materialAndOffers (t : Place G) := (t.stock,t.records)

theorem sameWork : Matches (Next (G := G)) (fun x y => presentWork x = presentWork y) := by
  intro t v h w step
  obtain ⟨s,μ,B,L⟩ := t
  obtain ⟨s',μ',B',L'⟩ := v
  simp only [presentWork,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  cases step with
  | planned top => exact ⟨_,.planned top,rfl⟩
  | returnOf debt can => exact ⟨_,.returnOf debt can,rfl⟩

/-- The old eight marks can be dropped when the only future
transitions are the pending offers and the fixed agenda. -/
theorem materialAgreement (t : Place G) :
    finalAt (process t) materialAndOffers t ↔
      ∀ x y z, (process t).Reach t x → Next x y → Next x z →
        ∃ a b, (process t).Reach y a ∧ (process t).Reach z b ∧ presentWork a = presentWork b := by
  refine matchingBeforeTheEnd (D := process t) termination sameWork (fun _ _ => Eq.symm)
    materialAndOffers ?_
  intro x y ex ey
  have l := ((stopped x).mp ex).1
  have r := ((stopped y).mp ey).1
  simp [presentWork,materialAndOffers,l,r]

end JointDecision.Attempts.Futures.Handoff.Shared.Standing
