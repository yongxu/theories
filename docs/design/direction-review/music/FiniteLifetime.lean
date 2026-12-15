import ResonantChain
import Mathlib.Tactic.FieldSimp

/-! In the second run, put the same positive amplitude loss on all
three fast modes. The bound on the middle mode is now uniform in time.
No claim about the sharp threshold. -/
set_option autoImplicit false
noncomputable section
namespace Music.Chain
open Real Set

-- a+d now solves S' = -g S, S(0)=r.
def Leaky (r g T : ℝ) (x : Track) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T,
    HasDerivAt x.h (2*x.b t*x.c t - g*x.h t) t ∧
    HasDerivAt x.b (-x.h t*x.c t - g*x.b t) t ∧
    HasDerivAt x.c (r*exp (-g*t)*x.b t - x.c t) t

variable {r g T t e : ℝ} {x : Track}

private theorem shrinks (p : Leaky r g T x) (i : From x (-r) e)
    (hr : r ∈ Icc (3/4:ℝ) 1) (he : e ∈ Icc (0:ℝ) (1/8))
    (ht : t ∈ Icc (0:ℝ) T) :
    |x.h t| ≤ 3 * exp (-g*t) := by
  let U (u : ℝ) := (x.h u * exp (g*u))^2 + 2*(x.b u * exp (g*u))^2
  have law : U t = U 0 := by
    refine constant (f := U) ?_ ht
    intro u hu
    obtain ⟨a,b,_⟩ := p u hu
    have f := ((hasDerivAt_id' u).const_mul g).exp
    unfold U
    convert ((a.mul f).pow 2).add (((b.mul f).pow 2).const_mul 2) using 1
    simp only [Pi.mul_apply]
    ring
  simp only [U,i.1,i.2.1,mul_zero,exp_zero,mul_one,neg_sq] at law
  rw [neg_mul, exp_neg, ← div_eq_mul_inv,le_div_iff₀ (exp_pos _),
    ← abs_of_pos (exp_pos (g*t)) ,← abs_mul]
  have hh : (x.h t * exp (g*t))^2 ≤ 9 := by
    nlinarith [hr.1,hr.2,he.1,he.2,sq_nonneg (x.b t * exp (g*t))]
  rw [abs_le]
  constructor <;> nlinarith

private def power (x : Track) (t : ℝ) := x.b t^2 + x.c t^2
private def weight (g t : ℝ) := exp ((4/g)*exp (-g*t))

private theorem weighted (hg : 0 < g) (u : ℝ) :
    HasDerivAt (weight g) ((-4*exp (-g*u)) * weight g u) u := by
  unfold weight
  convert ((((hasDerivAt_id' u).const_mul (-g)).exp.const_mul (4/g)).exp) using 1
  field_simp

theorem Leaky.ceiling (p : Leaky r g T x) (i : From x (-r) e)
    (hr : r ∈ Icc (3/4:ℝ) 1) (he : e ∈ Icc (0:ℝ) (1/8)) (hg : 0 < g)
    (ht : t ∈ Icc (0:ℝ) T) :
    x.b t^2 + x.c t^2 ≤ e^2 * exp (4/g) := by
  have cap : power x t * weight g t ≤ power x 0 * weight g 0 := by
    refine falls (f := fun u => power x u * weight g u) ?_ ht
    intro u hu
    obtain ⟨_,db,dc⟩ := p u hu
    let v := exp (-g*u)
    have vv : 0 ≤ v := (exp_pos _).le
    obtain ⟨lo,hi⟩ := abs_le.mp (shrinks p i hr he hu)
    have low : 0 ≤ 4*v + (r*v - x.h u) := by
      change _ ≤ 3*v at hi
      linarith [mul_nonneg (show 0 ≤ r by linarith [hr.1]) vv]
    have up : 0 ≤ 4*v - (r*v - x.h u) := by
      change -(3*v) ≤ _ at lo
      nlinarith only [lo, mul_le_mul_of_nonneg_right hr.2 vv]
    let z := 2*(r*v-x.h u)*x.b u*x.c u - 2*g*x.b u^2 - 2*x.c u^2
    have dp : HasDerivAt (power x) z u := by
      unfold power z v
      convert (db.pow 2).add (dc.pow 2) using 1
      ring
    have bnd : z ≤ 4*v*power x u := by
      unfold z power
      nlinarith only [mul_nonneg low (sq_nonneg (x.b u - x.c u)),
        mul_nonneg up (sq_nonneg (x.b u + x.c u)),
        mul_nonneg hg.le (sq_nonneg (x.b u)),sq_nonneg (x.c u)]
    refine ⟨(z-4*v*power x u)*weight g u,?_,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bnd) (exp_pos _).le⟩
    convert dp.mul (weighted hg u) using 1
    unfold v
    ring
  have gw : 1 ≤ weight g t := one_le_exp (by positivity)
  have e0 : power x 0 * weight g 0 = e^2 * exp (4/g) := by
    simp [power,weight,i.2.1,i.2.2]
  rw [e0] at cap
  exact (le_mul_of_one_le_right (show 0 ≤ power x t by unfold power; positivity) gw).trans cap

theorem Leaky.tooSmall (p : Leaky r g T x) (i : From x (-r) e)
    (hr : r ∈ Icc (3/4:ℝ) 1) (he : e ∈ Icc (0:ℝ) (1/8)) (hg : 0 < g)
    (tiny : e^2 * exp (4/g) < 1/4) (ht : t ∈ Icc (0:ℝ) T) :
    |x.b t| < 1/2 := by
  have a := (p.ceiling i hr he hg ht).trans_lt tiny
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (x.c t)]

end Music.Chain
