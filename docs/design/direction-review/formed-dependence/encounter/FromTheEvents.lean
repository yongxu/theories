import SameSquare
import WhichEdge

/-! Recover the assumed training identities from the actual
interactions. All three displayed products below are material
constraints. No restriction on the number of competing callers
or on square roots in the group. -/
namespace Composite.Ties.Return
open Composite.Invitation.Rejoin
variable {H : Type*} [Group H] {x z v k u : H} {d : Bool}

def output (d : Bool) (x z q : H) := child (place d (x*q) z)

/-- x is an involution because two successive contacts with x
returned v, with the same orientation. -/
theorem twice_is_forced (a : child (place d x v) = z) (b : child (place d x z) = v) :
    x*x = 1 := by
  subst z
  cases d
  · change v*x*x = v at b
    apply mul_left_cancel (a := v)
    rwa [← mul_assoc,mul_one]
  · change x*(x*v) = v at b
    apply mul_right_cancel (b := v)
    rwa [mul_assoc,one_mul]

theorem same_action (d : Bool) (x k q : H) :
    output d x (signal x k d) q = deliver x k q d := rfl

/-- At fixed k, the contraction works iff the prospective lost
operand is itself what v and k can produce. No target predicate
or success bit enters the construction of the call. -/
theorem exactly_the_prior_product
    (a : child (place d x v) = z) (b : child (place d x z) = v) (c : u*k = x) :
    output d x z k = u ↔ v*k = u := by
  have i := twice_is_forced a b
  have m : u = need x k := eq_mul_inv_iff_mul_eq.mpr c
  have n : output d x (signal x k d) k = u := (meets_need i k d).trans m.symm
  have j : child (place d x (withdrawn x k)) = signal x k d := (times i k d).1
  have t : output d x z k = u ↔ z = signal x k d := by
    rw [← n]; cases d <;> simp [output,child,place]
  have v₁ : z = signal x k d ↔ v = withdrawn x k := by
    rw [← a,← j]; cases d <;> simp [place,child]
  have v₂ : withdrawn x k * k = u := by simp [withdrawn,square,m,need,mul_assoc]
  rw [t,v₁,← v₂,mul_left_inj]

/-- Two real products followed by the reversed change of v. -/
theorem derived (a : child (place d x v) = z) (b : child (place d x z) = v)
    (c : u*k = x) (p : v*k = u) :
    x*x = 1 ∧ u = need x k ∧ v = withdrawn x k ∧ z = signal x k d := by
  have i := twice_is_forced a b
  have y : u = need x k := eq_mul_inv_iff_mul_eq.mpr c
  have w : v = withdrawn x k := by
    apply mul_right_cancel (b := k)
    simp [p,y,withdrawn,square,need,mul_assoc]
  exact ⟨i,y,w,by rw [← a,w]; exact (times i k d).1⟩

/-- Recover the exact discrepancy faced by the earlier learner.
Candidate q's own test can pass while the later outcome fails. -/
theorem two_questions (a : child (place d x v) = z) (b : child (place d x z) = v)
    (c : u*k = x) (p : v*k = u) (q : H) :
    (output d x z q * q = x ↔ q*q = k*k) ∧ (output d x z q = u ↔ q = k) := by
  obtain ⟨i,m,_,j⟩ := derived a b c p
  rw [j,m,same_action]
  exact ⟨local_test i k q d,right_recipient i k q d⟩

/-- The receiver can act whenever the co-parent is actually the
one involved in the later loss. A second exact square root is no bar. -/
theorem determined_late (a : child (place d x v) = z) (b : child (place d x z) = v)
    (c : u*k = x) (p : v*k = u) (q : H) :
    output d x z q * k = x ↔ q = k := by
  rw [← (two_questions a b c p q).2,← c,mul_left_inj]

end Composite.Ties.Return
