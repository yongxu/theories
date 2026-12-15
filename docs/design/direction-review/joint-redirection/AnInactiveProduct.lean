import OnlyTheActualPartners

/-! If neither of two factors can carry a member of A outside A,
neither can their product when the factors actually interact.
This is the step needed to rule out a long chain of preparations
through elements commuting with the sought item. The local calculation
uses associativity and cancellation, without inverses. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Semigroup G] [IsCancelMul G] {A : State G} {x a b z : G}

def confined (A : State G) (a : G) :=
  ∀ x ∈ A, x*a ≠ a*x → x*a ∈ A ∧ a*x ∈ A

theorem confined.product (ha : confined A a) (hb : confined A b)
    (act : a*b ≠ b*a) : confined A (a*b) := by
  intro x m diff
  by_cases la : x*a = a*x
  · have rb : x*b ≠ b*x := fun e => diff (by
      rw [← mul_assoc,la,mul_assoc,e,mul_assoc])
    obtain ⟨l,r⟩ := hb x m rb
    have one : (x*b)*a ≠ a*(x*b) := by
      intro e
      rw [← mul_assoc a x b,← la,mul_assoc,mul_assoc] at e
      exact act (mul_left_cancel e.symm)
    have two : (b*x)*a ≠ a*(b*x) := by
      intro e
      rw [mul_assoc,la,← mul_assoc,← mul_assoc] at e
      exact act (mul_right_cancel e.symm)
    rw [← mul_assoc,la,mul_assoc,mul_assoc]
    exact ⟨(ha _ l one).2,(ha _ r two).2⟩
  obtain ⟨l,r⟩ := ha x m la
  by_cases rb : x*b = b*x
  · have one : (x*a)*b ≠ b*(x*a) := by
      intro e
      rw [← mul_assoc b x a,← rb,mul_assoc,mul_assoc] at e
      exact act (mul_left_cancel e)
    have two : (a*x)*b ≠ b*(a*x) := by
      intro e
      rw [mul_assoc,rb,← mul_assoc,← mul_assoc] at e
      exact act (mul_right_cancel e)
    rw [mul_assoc a b x,← rb,← mul_assoc,← mul_assoc]
    exact ⟨(hb _ l one).1,(hb _ r two).1⟩
  have v := (hb x m rb).2
  rw [← mul_assoc x a b,mul_assoc a b x] at diff ⊢
  by_cases mid : (x*a)*b = b*(x*a)
  · have ne : (b*x)*a ≠ a*(b*x) := by
      rw [mul_assoc b x a,← mid];exact diff
    rw [mid,← mul_assoc b x a]
    exact ha _ v ne
  by_cases mid' : (b*x)*a = a*(b*x)
  · rw [← mid',mul_assoc b x a]
    exact hb _ l mid
  exact ⟨(hb _ l mid).1,(ha _ v mid').2⟩

theorem staysSeparate (passive : a*z = z*a) (active : x*z ≠ z*x) :
    (x*a)*z ≠ z*(x*a) ∧ (a*x)*z ≠ z*(a*x) := by
  constructor
  · intro e
    rw [mul_assoc,passive,← mul_assoc,← mul_assoc] at e
    exact active (mul_right_cancel e)
  intro e
  rw [← mul_assoc z a x,← passive,mul_assoc,mul_assoc] at e
  exact active (mul_left_cancel e)

omit [IsCancelMul G] in
theorem passiveProduct (u : a*z = z*a) (v : b*z = z*b) : (a*b)*z = z*(a*b) := by
  rw [mul_assoc,v,← mul_assoc,u,mul_assoc]

end JointDecision.Attempts.Futures
