import WaitingThroughTheRest

/-! One sender can leave the stock unchanged across orders and still change who can answer. Exactly when does this happen in the local record rule? -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open AfterChoice

variable {μ : Field G}

def flagAt (t : Place G) (a : G) := a ∈ t.stock ∧ live (t.marks a)

theorem firstMarks (on : enabled s x y) (next : enabled s x z)
    (ok : coexist x y x z) (μ : Field G) :
    (firstInvite s μ x y x z).marks = exchange (exchange μ x y) x z ∧
    (firstAgenda s μ x y x z).marks = exchange (exchange μ x z) x y := by
  have l := (afterOne on next).mpr ⟨ok.2.1,ok.2.2.1⟩
  have r := (afterOne next on).mpr ok.2.2.2
  simp only [firstInvite,firstAgenda,planFirst,one,lastTwo,use,if_pos (And.intro ok.1 r),
    tick,if_pos on,if_pos next,if_pos l,if_pos r,and_self]

theorem separate (on : enabled s x y) (next : enabled s x z)
    (ok : coexist x y x z) (μ : Field G) :
    let p := firstInvite s μ x y x z
    let q := firstAgenda s μ x y x z
    p.marks y = takeIn (μ x).sent (μ y) ∧ q.marks y = takeIn true (μ y) ∧
    p.marks z = takeIn true (μ z) ∧ q.marks z = takeIn (μ x).sent (μ z) ∧
    (∀ a, a ≠ y → a ≠ z → p.marks a = q.marks a) := by
  obtain ⟨l,r⟩ := firstMarks on next ok μ
  have ne : y ≠ z := fun e => ok.1 (by rw [e])
  have ly : y ≠ x := fun e => on.2.2 (by rw [e])
  have lz : z ≠ x := fun e => next.2.2 (by rw [e])
  dsimp only
  rw [l,r,untouched _ y ly ne ok.2.2.2.2,untouched _ z lz ne.symm ok.2.2.1,
    getSide μ on.2.2,getSide μ next.2.2,getSide _ on.2.2,getSide _ next.2.2,
    untouched _ y ly ne ok.2.2.2.2,untouched _ z lz ne.symm ok.2.2.1,sendSide,sendSide]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro a noY noZ
  by_cases h : a = x
  · simp only [h,sendSide]
  simp only [exchange,if_neg h,if_neg noY,if_neg noZ]
  split <;> split <;> rfl

/-- Only the two potential recipients can disagree on eligibility.
When one receives the very first message it blocks further offers
until it is replaced. A later message can instead enable it. -/
theorem whenRolesAgree (on : enabled s x y) (next : enabled s x z)
    (ok : coexist x y x z) (μ : Field G) :
    let t := lastTwo s μ x y x z
    finalAt (process t) flagAt t ↔ (μ x).sent ∨
      (live (takeIn true (μ y)) = false ∧ live (takeIn true (μ z)) = false) := by
  dsimp only
  rw [atTheFork on next]
  have st := (sameMaterial on next μ).mpr ok
  have yHere : y ∈ (firstInvite s μ x y x z).stock :=
    (notChanged _ ok.2.2.2.2).mpr (Composite.stay on).2.1
  have zHere : z ∈ (firstInvite s μ x y x z).stock :=
    (Composite.stay ((afterOne on next).mpr ⟨ok.2.1,ok.2.2.1⟩)).2.1
  obtain ⟨py,qy,pz,qz,others⟩ := separate on next ok μ
  have agree : ∀ a, a ≠ y → a ≠ z →
      flagAt (firstInvite s μ x y x z) a = flagAt (firstAgenda s μ x y x z) a := by
    intro a y0 z0
    simp only [flagAt,others a y0 z0,st]
  have atY : flagAt (firstInvite s μ x y x z) y = flagAt (firstAgenda s μ x y x z) y ↔
      live (takeIn (μ x).sent (μ y)) = live (takeIn true (μ y)) := by
    simp only [flagAt,py,qy,← st,yHere,true_and,eq_iff_iff]
    exact Bool.eq_iff_iff.symm
  have atZ : flagAt (firstInvite s μ x y x z) z = flagAt (firstAgenda s μ x y x z) z ↔
      live (takeIn (μ x).sent (μ z)) = live (takeIn true (μ z)) := by
    rw [eq_comm]
    simp only [flagAt,pz,qz,← st,zHere,true_and,eq_iff_iff]
    exact Bool.eq_iff_iff.symm
  constructor
  · intro h
    have l := atY.mp (congrFun h y)
    have r := atZ.mp (congrFun h z)
    cases sent : (μ x).sent
    · rw [sent] at l r
      exact .inr ⟨l.symm.trans (by simp [live,takeIn]),r.symm.trans (by simp [live,takeIn])⟩
    exact .inl rfl
  intro h
  funext a
  by_cases e : a = y
  · subst a
    apply atY.mpr
    rcases h with sent | no
    · rw [sent]
    cases (μ x).sent
    · rw [no.1]; simp [live,takeIn]
    rfl
  by_cases d : a = z
  · subst a
    apply atZ.mpr
    rcases h with sent | no
    · rw [sent]
    cases (μ x).sent
    · rw [no.2]; simp [live,takeIn]
    rfl
  exact agree _ e d

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
