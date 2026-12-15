import WhatTestingCosts
import WhatTheNewSpeakerCanDo

/-! Take the same adaptive plans and the same two contact laws. A safe observer who sees only contact or failure needs three attempts to tell, and four if the stocks must agree again. Lower bounds for arbitrary groups. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

def route (R : Rule G) (s : State G) : ℕ → Plan G → Script G
  | 0,_ | _,.stop => []
  | k+1,.ask a b yes no => (a,b) :: route R (applyRule R s (a,b)) k
      (if enabled s a b then yes else no)

def reads (R : Rule G) (s : State G) (k : ℕ) (p : Plan G) :=
  hits R s (route R s k p)

def leaves (R : Rule G) (s : State G) (k : ℕ) (p : Plan G) :=
  Concern.Arrangements.follow (applyRule R) s (route R s k p)

def safeguards (R : Rule G) (P s : State G) : Script G → Prop
  | [] => P ⊆ s
  | a::L => P ⊆ s ∧ safeguards R P (applyRule R s a) L

def safe (R : Rule G) (s : State G) (k : ℕ) (p : Plan G) :=
  safeguards R s s (route R s k p)

theorem alwaysOld (s : State G) (x y : G) :
    applyRule old s (x,y) = step s x y := by simp [applyRule,old]

theorem originalPlan (s : State G) (k : ℕ) (p : Plan G) :
    route old s k p = path s k p := by
  induction k generalizing s p with
  | zero => rfl
  | succ k ih =>
    cases p with
    | stop => rfl
    | ask a b yes no => rw [route,path,alwaysOld,ih]

theorem oldEnd (s : State G) (k : ℕ) (p : Plan G) :
    leaves old s k p = finish s k p := by
  rw [leaves,originalPlan,Concern.Arrangements.original]; rfl

theorem atStart (h : safeguards R P s L) : P ⊆ s := by
  cases L with
  | nil => exact h
  | cons i L => exact h.1

theorem firstStep (h : s ⊆ step s x y) (R : Rule G) :
    applyRule R s (x,y) = step s x y := by
  apply (Concern.Arrangements.sameStep ..).mpr
  rintro ⟨on,here⟩
  have next := h here
  rw [step,if_pos on,target] at next
  exact (next here).elim

theorem firstAgrees (h : safe old s (n+1) (.ask x y p q)) (R : Rule G) :
    applyRule R s (x,y) = applyRule old s (x,y) := by
  rw [safe,route,safeguards] at h
  have started := atStart h.2
  rw [alwaysOld] at started ⊢
  exact firstStep started R

theorem stillEnabled (R : Rule G) (s : State G) (x y : G) :
    enabled (applyRule R s (x,y)) x y ↔ enabled s x y := by
  by_cases h : enabled s x y
  · by_cases same : applyRule R s (x,y) = s
    · rw [same]
    unfold applyRule at same ⊢
    split
    · exact Iff.rfl
    exact iff_of_true (Composite.stay h) h
  simp [applyRule,h,step]

theorem alone (R : Rule G) (s : State G) (x y : G) (p q : Plan G) (k : ℕ) :
    reads R s (k+1) (.ask x y p q) = decide (enabled s x y) ::
      reads R (applyRule R s (x,y)) k (if enabled s x y then p else q) := by
  rw [reads,route,hits]; rfl

theorem inOne (F R : Rule G) (s : State G) (short : n ≤ 1) (p : Plan G) :
    reads F s n p = reads R s n p := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain rfl : n = 0 := by omega
    cases p <;> rfl

/-- Reverse the final step. A different reply implies a different
stock even *after* the step giving the reply. -/
theorem lastOne (short : n ≤ 1) (same : leaves F s n p = leaves R t n p) :
    reads F s n p = reads R t n p := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain rfl : n = 0 := by omega
    cases p with
    | stop => rfl
    | ask x y p q =>
      change applyRule F s (x,y) = applyRule R t (x,y) at same
      have yes : enabled s x y ↔ enabled t x y := by
        rw [← stillEnabled F,← stillEnabled R t x y,same]
      simp only [reads,route,hits,yes]

theorem lastTwo (short : n ≤ 2) (same : leaves F s n p = leaves R s n p) :
    reads F s n p = reads R s n p := by
  cases n with
  | zero => rfl
  | succ n =>
    cases p with
    | stop => rfl
    | ask x y p q =>
      rw [alone,alone]
      exact congrArg _ (lastOne (n := n) (p := if enabled s x y then p else q)
        (s := applyRule F s (x,y)) (t := applyRule R s (x,y)) (by omega) same)

theorem twoNotEnough (short : n ≤ 2) (ok : safe old s n p) (R : Rule G) :
    reads old s n p = reads R s n p := by
  cases n with
  | zero => rfl
  | succ n =>
    cases p with
    | stop => rfl
    | ask x y a b =>
      rw [alone,alone,firstAgrees ok R,inOne old R _ (by omega)]

theorem threeNotEnough (short : n ≤ 3) (ok : safe old s n p)
    (same : leaves old s n p = leaves R s n p) :
    reads old s n p = reads R s n p := by
  cases n with
  | zero => rfl
  | succ n =>
    cases p with
    | stop => rfl
    | ask x y a b =>
      rw [alone,alone,firstAgrees ok R]
      simp only [leaves,route,Concern.Arrangements.follow,firstAgrees ok R] at same
      exact congrArg _ (lastTwo (n := n) (p := if enabled s x y then a else b)
        (s := applyRule old s (x,y)) (F := old) (R := R) (by omega) same)

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
