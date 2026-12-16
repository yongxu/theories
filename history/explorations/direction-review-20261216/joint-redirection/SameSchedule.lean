import EarlierVote

/-!
Hold the offered slots fixed when comparing the two clocks. A shorter
schedule and overlapping acquisition have separate effects.
-/
set_option autoImplicit false
namespace JointDecision.Calendar
open RosterRevoke AfterDeparture Actuation OneWindow
open Concern.Reaction (Pulses diff)
open Division.Demo

theorem twoAvailable (cost due : Nat) :
    JointPoll.enoughTime parallel cost due ↔ cost+2 ≤ due := by
  constructor
  · intro yes
    obtain ⟨j,le,hit⟩ := yes true
    rw [totals] at hit
    have need : 2 ≤ j := by
      by_contra short
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with rfl | rfl <;> revert hit <;> decide
    omega
  · intro le t
    refine ⟨2,by omega,?_⟩
    rw [totals]
    cases t <;> decide

theorem threeAvailable (cost due : Nat) :
    JointPoll.enoughTime repeatVote cost due ↔ cost+3 ≤ due := by
  constructor
  · intro yes
    obtain ⟨j,le,hit⟩ := yes false
    rw [totals] at hit
    have need : 3 ≤ j := by
      by_contra short
      have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases h with rfl | rfl | rfl <;> revert hit <;> decide
    omega
  · intro le t
    refine ⟨3,by omega,?_⟩
    rw [totals]
    cases t <;> decide

theorem unchanged (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n)
    (p : Bool) (due : Nat) :
    let k := duration n z p
    let serial := achievable n z p due (Division.pay line m b)
    let together := available n z p due
    (serial parallel ↔ k+3 ≤ due) ∧ (together parallel ↔ k+2 ≤ due) ∧
    (serial repeatVote ↔ k+4 ≤ due) ∧ (together repeatVote ↔ k+3 ≤ due) := by
  intro k serial together
  have ne : a ≠ b := by decide
  have yes : Division.gain (Division.pay line m b a) (Division.pay line m b b) ≠ 0 := by
    intro zero
    have dvd := (Division.exact_two ne _).mp (once 1).2.1
    rw [zero,zero_dvd_iff] at dvd
    exact one_ne_zero dvd
  have serialTime (w) : serial w ↔ JointPoll.enoughTime w (k+1) due :=
    (AfterDeparture.criterion n z band p _ _ _).trans (and_iff_right yes)
  obtain ⟨_,_,par,rep⟩ := clocks n z band p due
  exact ⟨(serialTime _).trans (twoAvailable ..),par,
    (serialTime _).trans (threeAvailable ..),rep⟩

end JointDecision.Calendar
