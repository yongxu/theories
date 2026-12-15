import TwoWaysToSettle

/-! An exact test for independence of material at a last choice. The two contacts may share an active participant. What cannot be shared is a product with the other's participants. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open AfterChoice
variable {μ : Field G} {a b : G}

def coexist (x y a b : G) :=
  (x,y) ≠ (a,b) ∧ a ≠ x*y ∧ b ≠ x*y ∧ x ≠ a*b ∧ y ≠ a*b

instance (x y a b : G) : Decidable (coexist x y a b) := by
  unfold coexist; infer_instance

theorem afterOne (on : enabled s x y) (live : enabled s a b) :
    enabled (step s x y) a b ↔ a ≠ x*y ∧ b ≠ x*y := by
  refine ⟨fun later => ?_,fun h =>
    ⟨(notChanged s h.1).mpr live.1,(notChanged s h.2).mpr live.2.1,live.2.2⟩⟩
  have avoid (z : G) (old : z ∈ s) (new : z ∈ step s x y) : z ≠ x*y := by
    intro eq
    rw [step,if_pos on,eq,target] at new
    exact new (eq ▸ old)
  exact ⟨avoid _ live.1 later.1,avoid _ live.2.1 later.2.1⟩

theorem sameMaterial (on : enabled s x y) (live : enabled s a b) (μ : Field G) :
    (firstInvite s μ x y a b).stock = (firstAgenda s μ x y a b).stock ↔ coexist x y a b := by
  have first : (firstInvite s μ x y a b).stock = step (step s x y) a b := rfl
  have second : (firstAgenda s μ x y a b).stock =
      if (x,y) ≠ (a,b) ∧ enabled (step s a b) x y then step (step s a b) x y else step s a b := by
    simp only [firstAgenda,planFirst,use,lastTwo]
    split <;> rfl
  rw [first,second]
  constructor
  · intro eq
    split at eq
    next good =>
      have can : enabled (step s x y) a b := by
        by_contra no
        rw [show step (step s x y) a b = step s x y from if_neg no] at eq
        have undoBoth := congrArg (fun t => step t x y) eq
        simp only [Composite.undo] at undoBoth
        exact ((forced live).mp rfl).1 undoBoth.symm
      exact ⟨good.1,((afterOne on live).mp can).1,((afterOne on live).mp can).2,
        (afterOne live on).mp good.2⟩
    next no =>
      have undoBoth := congrArg (fun t => step t a b) eq
      simp only [Composite.undo] at undoBoth
      exact (((forced on).mp rfl).1 undoBoth).elim
  rintro ⟨ne,a0,b0,other⟩
  have l := (afterOne on live).mpr ⟨a0,b0⟩
  have r := (afterOne live on).mpr other
  rw [if_pos ⟨ne,r⟩,step,if_pos l,step,if_pos on,step,if_pos r,step,if_pos live,interchange]

theorem exactlyWhen (on : enabled s x y) (live : enabled s a b) (μ : Field G) :
    let t := lastTwo s μ x y a b
    finalAt (process t) Place.stock t ↔ coexist x y a b :=
  (atTheFork on live μ Place.stock).trans (sameMaterial on live μ)

theorem nothingLeft (on : enabled s x y) (live : enabled s a b)
    (ok : coexist x y a b) (μ : Field G) :
    (firstInvite s μ x y a b).records = ∅ ∧ (firstAgenda s μ x y a b).records = ∅ := by
  obtain ⟨ne,a0,b0,other⟩ := ok
  have l := (afterOne on live).mpr ⟨a0,b0⟩
  have r := (afterOne live on).mpr other
  constructor
  · exact emptyAgain fun _ => l
  have keep : update s {(x,y)} a b = {(x,y)} := by
    simp [update,live,other.2,Ne.symm ne]
  simp only [firstAgenda,planFirst,lastTwo,use,keep,if_pos (And.intro ne r),consumed r]

/-- Late forks that leave different memories can already rejoin for
any later prescribed list before either end is reached. -/
theorem rejoinForMaterial (on : enabled s x y) (live : enabled s a b) (μ : Field G) :
    let t := lastTwo s μ x y a b
    (∀ p q r, (process t).Reach t p → Next p q → Next p r →
        ∃ m n, (process t).Reach q m ∧ (process t).Reach r n ∧ presentWork m = presentWork n) ↔
      coexist x y a b := by
  intro t
  rw [← materialAgreement t]
  refine (atTheFork on live μ materialAndOffers).trans ?_
  simp only [materialAndOffers,Prod.mk.injEq,sameMaterial on live]
  exact ⟨And.left,fun good => ⟨good,(nothingLeft on live good μ).1.trans
      (nothingLeft on live good μ).2.symm⟩⟩

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
