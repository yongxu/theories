import OnDeparture

/-! A finite set of candidate parents, of arbitrary cardinality.
The inputs constrain fresh births and two products. We derive the
noncommutation used by the later contacts from the earlier ones. -/
namespace Composite.Ties.Return
open Finset Composite.Invitation.Rejoin
variable {H : Type*} [Group H]

structure Trial (H : Type*) where
  a : H
  b : H
  x : H
  v : H
  z : H
  k : H
  u : H
  d : Bool
  qs : Finset H

namespace Trial
variable (w : Trial H)
def first := place w.d w.x w.v
def last := place w.d w.x w.z
def answer := place w.d (w.x*w.k) w.z
def reply : Call H := (w.u,w.k)

variable [DecidableEq H]
def initial := insert w.a (insert w.b (insert w.v w.qs))
def pool := insert w.z (insert w.x w.initial)
def readyPool := insert w.u w.pool

/-- The unrestricted step between a and b, the two operations
with x in a fixed orientation, and a prior product with k.
The last equation says this k is a possible square root; it need
not be the only one. No active call or communication is supplied. -/
structure Valid : Prop where
  selected : w.k ∈ w.qs
  distinctA : w.a ∉ w.qs
  distinctB : w.b ∉ w.qs
  distinctV : w.v ∉ w.qs
  va : w.v ≠ w.a
  vb : w.v ≠ w.b
  freshX : w.x ∉ w.initial
  freshZ : w.z ∉ insert w.x w.initial
  freshU : w.u ∉ w.pool
  newParent : ∀ q ∈ w.qs, w.x*q ∉ w.readyPool
  firstAct : w.a*w.b ≠ w.b*w.a
  curve : w.x*w.v ≠ w.v*w.x
  vary : ∀ q ∈ w.qs, w.x*q ≠ q*w.x
  start : w.a*w.b = w.x
  enter : child w.first = w.z
  leave : child w.last = w.v
  parent : w.v*w.k = w.u
  later : w.u*w.k = w.x

variable {w} (h : Valid w)
include h

theorem Valid.involutive : w.x*w.x = 1 := twice_is_forced h.enter h.leave

theorem Valid.nontrivial (u : H) (hw : u*w.k = w.x) : u*w.k ≠ w.k*u := by
  intro m
  apply h.vary w.k h.selected
  calc
    w.x*w.k = (u*w.k)*w.k := by rw [hw]
    _ = (w.k*u)*w.k := by rw [m]
    _ = w.k*w.x := by rw [mul_assoc,hw]

theorem Valid.can_answer : w.u*w.k ≠ w.k*w.u := h.nontrivial _ h.later

theorem Valid.can_meet : w.v*w.k ≠ w.k*w.v := by
  intro m
  apply h.can_answer
  rw [← h.parent,← mul_assoc w.k,m]

theorem Valid.last_acts : w.x*w.z ≠ w.z*w.x := by
  have a := h.enter
  unfold first at a
  intro p
  rw [← a] at p
  cases d : w.d
  · rw [d] at p; change w.x*(w.v*w.x) = w.v*w.x*w.x at p
    exact h.curve (mul_right_cancel ((mul_assoc _ _ _).trans p))
  · rw [d] at p; change w.x*(w.x*w.v) = w.x*w.v*w.x at p
    exact h.curve (mul_left_cancel (p.trans (mul_assoc _ _ _)))

theorem Valid.returns : child w.answer = w.u :=
  (exactly_the_prior_product h.enter h.leave h.later).mpr h.parent

theorem Valid.competitive : (w.x*w.k)*w.z ≠ w.z*(w.x*w.k) := by
  obtain ⟨i,_,y,z⟩ := derived h.enter h.leave h.later h.parent
  let m := (square w.k)⁻¹
  have t : w.v = w.x*m := y
  have c : m*w.k = w.k*m := by simp [m,square,mul_assoc]
  have n : w.x*m ≠ m*w.x := by
    intro u
    apply h.curve
    rw [t,← mul_assoc w.x w.x m,i,one_mul,mul_assoc,← u,← mul_assoc,i,one_mul]
  intro p
  rw [z] at p
  cases d : w.d
  · rw [d] at p
    change w.x*w.k*(w.x*m*w.x) = w.x*m*w.x*(w.x*w.k) at p
    have q : w.k*(w.x*m*w.x) = m*w.k := by
      apply mul_left_cancel (a := w.x)
      have r : w.x*(w.x*w.k) = w.k := by rw [← mul_assoc,i,one_mul]
      simpa only [mul_assoc,r] using p
    rw [c] at q
    have k := mul_left_cancel q
    apply n
    calc
      w.x*m = (w.x*m*w.x)*w.x := by rw [mul_assoc (w.x*m),i,mul_one]
      _ = m*w.x := by rw [k]
  · rw [d] at p
    change w.x*w.k*m = m*(w.x*w.k) at p
    rw [mul_assoc,← c,← mul_assoc,← mul_assoc] at p
    exact n (mul_right_cancel p)

omit h [DecidableEq H] in
theorem orient {m : State H} {i j : H} (d : Bool)
    (hi : i ∈ m) (hj : j ∈ m) (n : i*j ≠ j*i) :
    enabled m (place d i j).1 (place d i j).2 := by
  cases d
  · exact ⟨hj,hi,Ne.symm n⟩
  · exact ⟨hi,hj,n⟩

end Trial
end Composite.Ties.Return
