import TheFirstPersonToHear

/-! For two initially possible contacts with interchangeable material outcomes, shared recipients, opposed roles and coincident products do not by themselves change the responding set. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open AfterChoice
variable {μ : Field G} {a b : G}

theorem samePastBit (μ : Field G) (no : a ≠ x) (other : a ≠ x*y) :
    (exchange μ x y a).sent = (μ a).sent := by
  rw [exchange,if_neg no]
  by_cases h : a = y
  · rw [if_pos h,h]; rfl
  rw [if_neg h,if_neg other]

theorem eitherOrder (m : Tag) (p q : Bool) :
    takeIn p (takeIn q m) = takeIn q (takeIn p m) := by
  cases p <;> cases q <;> rfl

theorem differentSenders (l : enabled s x y) (r : enabled s a b)
    (ok : coexist x y a b) (diff : x ≠ a) (μ : Field G) :
    exchange (exchange μ x y) a b = exchange (exchange μ a b) x y := by
  have ay := samePastBit μ diff.symm ok.2.1
  have xb := samePastBit μ diff ok.2.2.2.1
  funext q
  by_cases h : q = x
  · subst q
    rw [sendSide _ x y]
    by_cases v : x = b
    · subst b
      rw [getSide _ r.2.2,ay,sendSide,getSide _ r.2.2]
      rfl
    rw [untouched _ x diff v ok.2.2.2.1,sendSide,untouched _ x diff v ok.2.2.2.1]
  by_cases j : q = a
  · subst q
    rw [sendSide _ a b]
    by_cases v : a = y
    · subst y
      rw [getSide _ l.2.2,getSide _ l.2.2,xb,sendSide]
      rfl
    rw [untouched _ a diff.symm v ok.2.1,untouched _ a diff.symm v ok.2.1,sendSide]
  by_cases k : q = y
  · subst q
    rw [getSide _ l.2.2,xb]
    by_cases v : y = b
    · subst b
      rw [getSide _ r.2.2,ay,getSide _ l.2.2,getSide _ r.2.2,eitherOrder]
    rw [untouched _ y j v ok.2.2.2.2,getSide _ l.2.2,untouched _ y j v ok.2.2.2.2]
  by_cases f : q = b
  · subst q
    rw [getSide _ r.2.2,ay,untouched _ b h k ok.2.2.1,
      untouched _ b h k ok.2.2.1,getSide _ r.2.2]
  simp only [exchange,if_neg h,if_neg j,if_neg f,if_neg k]
  split <;> split <;> rfl

theorem allFlags (l : enabled s x y) (r : enabled s a b)
    (ok : coexist x y a b) (μ : Field G) :
    let t := lastTwo s μ x y a b
    finalAt (process t) flagAt t ↔ x ≠ a ∨ (μ x).sent ∨
      (live (takeIn true (μ y)) = false ∧ live (takeIn true (μ b)) = false) := by
  by_cases h : x = a
  · subst a
    simpa using whenRolesAgree l r ok μ
  refine iff_of_true ?_ (.inl h)
  dsimp only
  rw [atTheFork l r]
  have st := (sameMaterial l r μ).mpr ok
  have left := (afterOne l r).mpr ⟨ok.2.1,ok.2.2.1⟩
  have right := (afterOne r l).mpr ok.2.2.2
  have eq : (firstInvite s μ x y a b).marks = (firstAgenda s μ x y a b).marks := by
    simp only [firstInvite,firstAgenda,planFirst,one,lastTwo,use,if_pos (And.intro ok.1 right),
      tick,if_pos l,if_pos r,if_pos left,if_pos right]
    exact differentSenders l r ok h μ
  funext i
  simp only [flagAt,st,eq]

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
