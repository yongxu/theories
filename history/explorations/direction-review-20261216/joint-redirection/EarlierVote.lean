import Simultaneous
import AfterDeparture

/-!
Identical contacts and voting rights. A calendar opening after the
observation and one scheduled from the start can give opposite answers.
A second opportunity after the transfer can be enough.
-/
set_option autoImplicit false
namespace JointDecision.Calendar
open RosterRevoke AfterDeparture Actuation
open Concern.Reaction (Pulses diff)
open Division.Demo

def parallel (_ : Bool) : List Notice := [.arrived 1,.arrived 3,.tick]

def repeatVote : Bool → List Notice
  | false => [.arrived 1,.arrived 1,.arrived 3,.tick]
  | true => [.arrived 3,.arrived 1,.arrived 3,.tick]

theorem missed (cost due : Nat) : ¬ atSlots schedule cost due := by
  intro all
  obtain ⟨j,_,_,k,h,pos⟩ := all true
  cases j with
  | zero => simp [slots,offered] at h
  | succ j =>
    cases j with
    | zero => simp [slots,offered,schedule] at h;omega
    | succ j =>
      have eq : slots (schedule true) (j+2) = [(3,0),(1,1)] := by
        cases j <;> rfl
      rw [eq] at h
      simp at h
      omega

theorem concurrent (cost due : Nat) : atSlots parallel cost due ↔ cost + 2 ≤ due := by
  constructor
  · intro all
    obtain ⟨j,le,_,k,h,_⟩ := all true
    have enough : j ≥ 2 := by
      by_contra no
      have pair : j = 0 ∨ j = 1 := by omega
      rcases pair with rfl|rfl <;> simp [slots,parallel,offered] at h
    omega
  · intro h _
    exact ⟨2,by omega,⟨0,.head _,trivial⟩,⟨1,.tail _ (.head _),by decide⟩⟩

theorem again (cost due : Nat) : atSlots repeatVote cost due ↔ cost + 3 ≤ due := by
  constructor
  · intro all
    obtain ⟨j,le,_,k,h,_⟩ := all false
    have enough : j ≥ 3 := by
      by_contra no
      have cases' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases cases' with rfl|rfl|rfl <;> simp [slots,repeatVote,offered] at h
    omega
  · intro h t
    refine ⟨3,by omega,⟨1,?_,trivial⟩,⟨2,?_,by decide⟩⟩ <;>
      cases t <;> simp [slots,repeatVote,offered]

def available (n : Nat) (z : Pulses) (p : Bool) (due : Nat)
    (w : Bool → List Notice) :=
  ∃ L x f alt, deploy n z p alt (Division.pay line m b) a b w due L x f

theorem when (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n)
    (p : Bool) (due : Nat) (w : Bool → List Notice) :
    available n z p due w ↔ atSlots w (duration n z p) due := by
  obtain ⟨backup,ok⟩ := absolute n z band p
  have ne : a ≠ b := by decide
  have yes : Division.gain (Division.pay line m b a) (Division.pay line m b b) ≠ 0 := by
    intro zero
    have dvd := (Division.exact_two ne _).mp (once 1).2.1
    rw [zero,zero_dvd_iff] at dvd
    exact one_ne_zero dvd
  obtain ⟨up,down⟩ := ok I K Bool _ _ _ ne w due
  exact ⟨fun v => (down v).2,fun t => ⟨_,_,_,backup,up ⟨yes,t⟩⟩⟩

theorem clocks (n : Nat) (z : Pulses) (band : (diff z).natAbs < 2*n) (p : Bool) (due : Nat) :
    let k := duration n z p
    (achievable n z p due (Division.pay line m b) schedule ↔ k+4 ≤ due) ∧
    ¬ available n z p due schedule ∧
    (available n z p due parallel ↔ k+2 ≤ due) ∧
    (available n z p due repeatVote ↔ k+3 ≤ due) := by
  intro k
  refine ⟨(casesAfter n z band p due).2.2.2.2.2.1,?_,?_,?_⟩
  · exact mt (when n z band p due _).mp (missed _ _)
  · exact (when n z band p due _).trans (concurrent ..)
  · exact (when n z band p due _).trans (again ..)

end JointDecision.Calendar
