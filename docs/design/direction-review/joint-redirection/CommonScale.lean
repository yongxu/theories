import JointCurrents

/-! A simulation need not be assumed to be a function or to preserve
addition. The three outcomes force single values and subtraction on its
domain. When the domain includes a unit they force a positive integral
scale for every related pair. -/
set_option autoImplicit false
namespace JointDecision.Field.Currents
open Intrinsic.Formation
variable {B : ℤ → ℤ → Prop} {x y a b c : ℤ}

theorem step (h : Simulates rule rule B) (one : B x a) (two : B y b)
    {r : Result} (test : shows r (x-y)) : B (x-y) (a-b) ∧ shows r (a-b) := by
  have points : ∀ i, B (inputs x y i) (inputs a b i) := by
    rintro (_|_);exact two;exact one
  obtain ⟨v,⟨eq,holds⟩,link⟩ :=
    h r (inputs x y) (inputs a b) (x-y) ⟨rfl,test⟩ points
  change v = a-b at eq
  subst v; exact ⟨link,holds⟩

theorem subtract (h : Simulates rule rule B) (one : B x a) (two : B y b) :
    B (x-y) (a-b) := by
  obtain ⟨_,test⟩ := someResult (x-y)
  exact (step h one two test).1

theorem unique (h : Simulates rule rule B) (one : B x a) (two : B x b) : a = b :=
  sub_eq_zero.mp (step h one two (r := .still) (sub_self _)).2

theorem scalePos (h : Simulates rule rule B) (unit : B 1 c) : 0 < c := by
  have zero : B 0 0 := by simpa using subtract h unit unit
  have pos : 0 < c - 0 := (step h unit zero (r := .left) (by change (0 : ℤ) < 1-0;decide)).2
  omega

theorem scaleNat (h : Simulates rule rule B) (unit : B 1 c) (n : ℕ)
    (value : B n a) : a = c * n := by
  induction n generalizing a with
  | zero =>
    have z : B 0 0 := by simpa using subtract h unit unit
    simpa using unique h value z
  | succ n ih =>
    have old := subtract h value unit
    rw [Nat.cast_succ,add_sub_cancel_right] at old
    rw [Nat.cast_succ,mul_add,mul_one]
    exact sub_eq_iff_eq_add.mp (ih old)

theorem forced (h : Simulates rule rule B) (unit : B 1 c) (value : B x a) :
    a = c * x := by
  rcases le_total 0 x with nonneg|nonpos
  · have v := scaleNat h unit x.toNat (a := a) (by rwa [Int.toNat_of_nonneg nonneg])
    rwa [Int.toNat_of_nonneg nonneg] at v
  · have z : B 0 0 := by simpa using subtract h value value
    have neg := subtract h z value
    rw [zero_sub,zero_sub] at neg
    have pos : 0 ≤ -x := by omega
    have v := scaleNat h unit (-x).toNat (a := -a) (by rwa [Int.toNat_of_nonneg pos])
    rwa [Int.toNat_of_nonneg pos,mul_neg,neg_inj] at v

theorem scaled (pos : 0 < c) : Simulates rule rule (fun x y => y = c*x) := by
  rintro r f g z ⟨rfl,sign⟩ pairs
  have eq : net g = c * net f := by rw [net,net,pairs,pairs,mul_sub]
  refine ⟨_,⟨rfl,?_⟩,eq⟩
  rw [eq]
  cases r with
  | left => exact mul_pos pos sign
  | still => change net f = 0 at sign;change c * net f = 0;rw [sign,mul_zero]
  | right => exact mul_neg_of_pos_of_neg pos sign

end JointDecision.Field.Currents
