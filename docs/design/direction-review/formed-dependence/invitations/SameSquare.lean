import NamingTwo

/-! The alphabet of the four-layer model is X,L,R,K. Here L,R
are the proposed operands, and q is the candidate's earlier parent K.
Identify exactly which ambiguity remains after a perfect local test. -/
namespace Composite.Invitation.Rejoin
variable {H : Type*} [Group H] {x k q z a b l r : H}

def need (x k : H) := x * k⁻¹
def square (k : H) := k*k
def signal (x k : H) (d : Bool) :=
  if d then (square k)⁻¹ else x * (square k)⁻¹ * x
def withdrawn (x k : H) := x * (square k)⁻¹

def propose (x k q : H) (d : Bool) := put d (x*q) (signal x k d)
def deliver (x k q : H) (d : Bool) :=
  (propose x k q d).1 * (propose x k q d).2

theorem next (x k : H) : need x k * k = x := by simp [need,mul_assoc]

theorem times (h : x*x = 1) (k : H) (d : Bool) :
    let v := withdrawn x k
    let z := signal x k d
    (put d x v).1 * (put d x v).2 = z ∧
    (put d x z).1 * (put d x z).2 = v := by
  cases d
  · simp [signal,put,withdrawn,mul_assoc,h]
  · simp [signal,put,withdrawn,← mul_assoc,h]

theorem meets_need (h : x*x = 1) (k : H) (d : Bool) : deliver x k k d = need x k := by
  cases d <;> simp only [deliver,propose,put,signal,need,square,if_true,Bool.false_eq_true,if_false]
  · rw [mul_assoc (x * _) x (x*k),← mul_assoc x x k,h,one_mul]
    simp [mul_assoc]
  · simp [mul_assoc]

/-- The future claimant k is fixed. Only its own child can produce
the operand it needs. This uses cancellation and does not use uniqueness
of square roots. -/
theorem right_recipient (h : x*x = 1) (k q : H) (d : Bool) :
    deliver x k q d = need x k ↔ q = k := by
  rw [← meets_need h k d]
  cases d <;> simp [deliver,propose,put]

theorem same_signal (x k q : H) (d : Bool) :
    signal x k d = signal x q d ↔ square k = square q := by
  cases d <;> simp [signal]

/-- Testing with the candidate's own earlier parent can only identify
the square of the future claimant, even though the actual recovery
needs the claimant. -/
theorem local_test (h : x*x = 1) (k q : H) (d : Bool) :
    deliver x k q d * q = x ↔ square q = square k := by
  rw [← eq_mul_inv_iff_mul_eq]
  change _ = need x q ↔ _
  rw [← meets_need h q d,eq_comm]
  rw [← same_signal x q k d]
  cases d <;> simp [deliver,propose,put]

theorem rotation (a b : H) : a*b = 1 ↔ b*a = 1 := by
  rw [mul_eq_one_iff_eq_inv,eq_comm,inv_eq_iff_eq_inv,mul_eq_one_iff_eq_inv]

theorem four_agree (x l r q : H) :
    (x*l*r*q = 1 ↔ l*r*q*x = 1) ∧
    (l*r*q*x = 1 ↔ r*q*x*l = 1) ∧
    (r*q*x*l = 1 ↔ q*x*l*r = 1) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_assoc] using rotation x (l*r*q)
  · simpa only [mul_assoc] using rotation l (r*q*x)
  · simpa only [mul_assoc] using rotation r (q*x*l)

theorem word (h : x*x = 1) (k q : H) (d : Bool) :
    let p := propose x k q d
    x*p.1*p.2*q = 1 ↔ square q = square k := by
  rw [← local_test h k q d]
  dsimp only [deliver]
  rw [mul_assoc x, mul_assoc x]
  constructor
  · intro e
    exact mul_left_cancel (e.trans h.symm)
  · intro e
    rw [e,h]

/-- LKRX, the program extracted from seed 7, cannot even be the
identity on the true partner in the second orientation. A high score
for that partner need not mean an exact identity. -/
theorem wrong_rotation (h : x*x = 1) (n : x*k ≠ k*x) :
    let p := propose x k k false
    p.1*k*p.2*x ≠ 1 := by
  dsimp only [propose,put,signal,Bool.false_eq_true,if_false]
  intro e
  have a : signal x k false * (k*(x*k)) = x := by
    apply mul_right_cancel (b := x)
    simpa only [mul_assoc,signal,Bool.false_eq_true,if_false,h] using e
  have b : signal x k false * ((x*k)*k) = x := by
    rw [← mul_assoc]
    exact (local_test h k k false).mpr rfl
  have t := mul_left_cancel (a.trans b.symm)
  rw [← mul_assoc] at t
  exact n (mul_right_cancel t.symm)

end Composite.Invitation.Rejoin
