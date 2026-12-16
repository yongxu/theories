import DarkRicci

/-! Give the alternative radiation a smooth, real amplitude, even at
the boundary of the two open halves. This is an algebraic Maxwell
stress. Its differential equations still have to be checked. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Dark
variable [FiniteDimensional ℝ V] (S : Sheet g)
  {e a b : V} (p : g.Basis3 e a b)

def extra (s : ℝ) := glow (2*(-s))

theorem extra_sq (s : ℝ) : extra s ^ 2 = change s := by
  rcases le_or_gt (-s) 0 with h|h
  · rw [extra,change,glow,expNegInvGlue.zero_of_nonpos h,
      expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two h)]
    norm_num
  simp only [extra,change,glow,expNegInvGlue,if_neg h.not_ge,
    if_neg (mul_pos zero_lt_two h).not_ge,sq,← Real.exp_add,mul_inv_rev]
  congr 1
  ring

theorem extra_smooth : ContDiff ℝ ∞ extra :=
  smooth.comp (contDiff_const.mul contDiff_neg)

def amp (x : W) := (alternative S).rate x * S.strength glow x +
  Real.sqrt ((alternative S).rate x * S.β x) * extra (S.α x)

theorem regular (i : x ∈ S.zone) : ContDiffAt ℝ ∞ (amp S) x := by
  have a := (alternative S).smooth i
  have h := mul_pos ((alternative S).pos x) (show 0 < S.β x from i)
  exact (a.mul ((smooth.comp S.alpha_smooth).contDiffAt.mul (S.delta_smooth i))).add
    (((a.mul S.beta_smooth.contDiffAt).sqrt h.ne').mul
      (extra_smooth.comp S.alpha_smooth).contDiffAt)

theorem same (i : x ∈ S.zone) (v : 0 ≤ S.α x) : amp S x = S.strength glow x := by
  have u : extra (S.α x) = 0 := expNegInvGlue.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos zero_le_two (neg_nonpos.mpr v))
  rw [amp,later S i v,u,mul_zero,add_zero,one_mul]

theorem amount (i : x ∈ S.zone) : amp S x ^ 2 = brightness S x := by
  rcases le_total 0 (S.α x) with h|h
  · rw [same S i h,brightness,later S i h,(after S h).2.2]
    ring
  have u := mul_pos ((alternative S).pos x) (show 0 < S.β x from i)
  rw [amp,brightness,(off S i h).2.2,mul_zero,zero_add,mul_pow,Real.sq_sqrt u.le,extra_sq]
  ring

theorem added (i : x ∈ S.zone) (h : S.α x < 0) : 0 < amp S x ^ 2 := by
  rw [amount S i,brightness,(off S i h.le).2.2]
  simpa only [sq,zero_mul,mul_zero,zero_add] using
    (show 0 < (alternative S).rate x * S.β x * change (S.α x) from mul_pos
      (mul_pos ((alternative S).pos x) (show 0 < S.β x from i)) (expNegInvGlue.pos_of_pos
        (neg_pos.mpr h)))

end Dark
end
end Radar.Optics
