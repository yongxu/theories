import OnlyOneRun
import Collision

/-!
Interpreting a signed reading as the net of two opposing counts is
an additional realization, not a consequence of the division law.
No preferred encoding of zero or of either sign is fixed.
-/
set_option autoImplicit false
namespace JointDecision.Field.Currents
open Concern.Reaction Division

inductive Result | left | still | right

def shows : Result → ℤ → Prop
  | .left, z => 0 < z
  | .still, z => z = 0
  | .right, z => z < 0

theorem someResult (z : ℤ) : ∃ r, shows r z := by
  rcases lt_trichotomy 0 z with h|h|h
  · exact ⟨.left,h⟩
  · exact ⟨.still,h.symm⟩
  · exact ⟨.right,h⟩

def survives : Result → Pulses → Prop
  | .left, p => Left p
  | .still, p => Settles p ⟨0,0⟩
  | .right, p => Right p

theorem outcome (r : Result) (p : Pulses) : survives r p ↔ shows r (diff p) := by
  cases r with
  | left => exact left_iff _
  | right => exact right_iff _
  | still => simp [survives,terminal_iff,shows,diff]

theorem realize (x : ℤ) : ∃ p : Pulses, diff p = x :=
  ⟨⟨x.toNat,(-x).toNat⟩,by simp [diff];omega⟩

def inputs (a d : ℤ) (i : Bool) := if i then a else d
def net (v : Bool → ℤ) := v true - v false

theorem netInputs (a d : ℤ) : net (inputs a d) = a-d := rfl

/-- Put the incoming counts in the opposite orientation. Each pair
removal is an existing Collision.Settles event. -/
theorem oppose (p q : Pulses) :
    diff (Concern.Reaction.mix p (Concern.Reaction.swap q)) = diff p - diff q := by
  simp only [Concern.Reaction.mix,Concern.Reaction.swap,diff]; omega

open Four Raw.Four

def pair (x : ℤ) (w : H → ℤ) := inputs (now x w fromA) (now x w middle)

theorem started (x : ℤ) (w : H → ℤ) :
    net (pair x w) = x := by
  rw [pair,netInputs,(readings x w).1,(readings x w).2.2.2];ring

/-- One contact, with two numerical realizations. The net of the
physical reaction equals the new reading actually left at A. -/
theorem contact (x y : ℤ) (w : H → ℤ) {p q : Pulses}
    (a : diff p = now x w fromA) (d : diff q = adjust (now x w) middle y middle) :
    let combined := Concern.Reaction.mix p (Concern.Reaction.swap q)
    diff combined = Division.send after (adjust (now x w) middle y) middle fromA fromA ∧
      ∀ r, survives r combined ↔ shows r (x-y) := by
  have total : diff (Concern.Reaction.mix p (Concern.Reaction.swap q)) = x-y := by
    rw [oppose,a,d,adjust,spike,if_pos rfl,(readings x w).1,(readings x w).2.2.2];ring
  exact ⟨total.trans (revised x y w).symm,fun r => (outcome _ _).trans (by rw [total])⟩

/-- A discrepancy and a strict reversal are not the same event. -/
theorem reversal (x y : ℤ) (w : H → ℤ) {p q q' : Pulses}
    (a : diff p = now x w fromA) (d : diff q = now x w middle)
    (d' : diff q' = adjust (now x w) middle y middle) :
    Opposite (Concern.Reaction.mix p (Concern.Reaction.swap q)) (Concern.Reaction.mix p (Concern.Reaction.swap q')) ↔
      (0 < x ∧ x < y) ∨ (x < 0 ∧ y < x) := by
  have old : diff (Concern.Reaction.mix p (Concern.Reaction.swap q)) = x := by
    rw [oppose,a,d,(readings x w).1,(readings x w).2.2.2];ring
  have fresh := (contact x y w a d').1.trans (revised x y w)
  simp only [Opposite,left_iff,right_iff,old,fresh]
  omega

end JointDecision.Field.Currents
