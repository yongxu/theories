import PotentialData

/-! A radial profile family and its partial derivatives. This is
the candidate for comparison with a general smooth potential.
The transverse sections are flat. Mass.value is the signed
coefficient of 1/r in B. No positive total mass is asserted. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

structure Mass where
  value : ℝ → ℝ
  smooth : ContDiff ℝ ∞ value

namespace Mass
open PotentialData
variable (M : Mass) (Λ : ℝ)

def make : Potential where
  value z := M.value z.1 / z.2 + Λ/6*z.2^2
  smooth _ h := ((M.smooth.comp contDiff_fst).contDiffAt.div contDiffAt_snd h.ne').add
    (contDiffAt_const.mul (contDiffAt_snd.pow 2))

variable {s r : ℝ}

theorem dphase (s : ℝ) (h : 0 < r) :
    du (M.make Λ).value (s,r) = deriv M.value s / r := by
  have a := (section_deriv (((M.make Λ).smooth (s,r) h).differentiableAt (by simp))).1
  have d := (M.smooth.differentiable (by simp) s).hasDerivAt
  exact a.unique ((d.div_const r).add_const (Λ/6*r^2))

theorem dsize (s : ℝ) (h : 0 < r) :
    dr (M.make Λ).value (s,r) = -M.value s / r^2 + Λ/3*r := by
  have a := (section_deriv (((M.make Λ).smooth (s,r) h).differentiableAt (by simp))).2
  have d := hasDerivAt_id' r
  have e := (hasDerivAt_const r (M.value s)).div d h.ne'
  rw [a.unique (e.add ((d.pow 2).const_mul (Λ/6)))]
  ring

theorem dsize2 (s : ℝ) (h : 0 < r) :
    dr (dr (M.make Λ).value) (s,r) = 2*M.value s/r^3 + Λ/3 := by
  have a := (section_deriv (((M.make Λ).smooth_b (z := (s,r)) h).differentiableAt (by simp))).2
  have d := hasDerivAt_id' r
  have e := (hasDerivAt_const r (-M.value s)).div (d.pow 2) (pow_ne_zero _ h.ne')
  have j := (e.add (d.const_mul (Λ/3))).congr_of_eventuallyEq
    (show (fun z => dr (M.make Λ).value (s,z)) =ᶠ[𝓝 r]
        fun z => -M.value s/z^2 + Λ/3*z from
      (lt_mem_nhds h).mono fun _ hz => M.dsize Λ s hz)
  rw [a.unique j,Pi.pow_apply]
  field_simp
  ring

end Mass
end
end Radar.Optics
