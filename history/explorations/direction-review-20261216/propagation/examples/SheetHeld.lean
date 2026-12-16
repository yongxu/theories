import SampleUnits
import SheetPair

/-! A station at fixed radius and its actual unit velocity,
measured transverse curvature and energy on the two flashes. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {b : ℝ × V} (d : S.Second b)

def held (j t : ℝ) := (nearRate j t)⁻¹ • (S.l + Mass.amount j flashes t • S.k)

variable {j t : ℝ}

omit [FiniteDimensional ℝ V] in
theorem rate_square (p : 0 < j) (h : 0 ≤ t) :
    0 < nearRate j t ∧ nearRate j t ^ 2 = 2*Mass.amount j flashes t := by
  have a := mul_pos zero_lt_two (Mass.amount_pos p flashes h)
  exact ⟨Real.sqrt_pos.mpr a,Real.sq_sqrt a.le⟩

omit [FiniteDimensional ℝ V] in
theorem held_alpha (j t : ℝ) : S.α (S.held j t) = (nearRate j t)⁻¹ := by
  simp [held,S.kl,S.kk]

omit [FiniteDimensional ℝ V] in
theorem held_rider (p : 0 < j) (h : 0 ≤ t) : S.Rider (S.held j t) := by
  obtain ⟨a,b⟩ := rate_square p h
  constructor
  · rw [held,map_smul g.tensor,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
      S.velocity_sq,← mul_assoc,← sq,inv_pow,← b]
    exact inv_mul_cancel₀ (pow_ne_zero 2 a.ne')
  · rw [S.held_alpha]
    exact inv_pos.mpr a
  rw [held,map_smul]
  congr 1
  simp [S.axis_apply,S.ll,S.lk,S.kl,S.kk,add_comm]

theorem held_path (p : 0 < j) (h : 0 ≤ t) :
    HasDerivAt (S.station (fun _ => 1)) (nearRate j t •
      (S.frame (engine j)).vec (S.pointAt t 1) (S.held j t)) t := by
  rw [held,map_smul,smul_inv_smul₀ (rate_square p h).1.ne',
    S.vec _ (S.at_positive t zero_lt_one),S.value_here]
  simp only [map_add,map_smul,S.kl,S.kk,S.pk,S.pl,smul_zero,smul_eq_mul,
    div_one,mul_zero,add_zero,mul_one]
  convert S.trajectory (hasDerivAt_const t (1:ℝ)) using 1
  module

def snapshot (j t : ℝ) (b : W) : Sample :=
  S.read (engine j) (S.strength flashes) (S.pointAt t 1) (S.held j t) b

include d in
theorem rest_plane (p : 0 < j) (h : 0 ≤ t) :
    (S.snapshot j t b).plane = 2*Mass.amount j flashes t := by
  have i := S.at_positive t zero_lt_one
  rw [snapshot,((S.held_rider p h).sample (engine j) d _ i).2.2.1,
    S.actual _ d i,S.value_here,δ,S.at_radius]
  simp

theorem rest_power (p : 0 < j) (h : 0 ≤ t) :
    (S.snapshot j t b).energy = flashes t^2 / (2*Mass.amount j flashes t) := by
  change S.matter (S.strength flashes) (S.pointAt t 1) (S.held j t) (S.held j t) = _
  rw [S.observed,S.held_alpha,strength,δ,S.at_radius,S.at_phase,inv_pow,(rate_square p h).2]
  simp [div_eq_mul_inv]

include d in
theorem rest_fits (n : S.active = 2) (p : 0 < j) (h : 0 ≤ t) :
    (S.snapshot j t b).fits j 0 :=
  (((S.held_rider p h).local_test (engine j) d _ n (S.at_positive t zero_lt_one) j 0).mp
    ((S.coupled n p).gravity _ (S.at_positive t zero_lt_one))).1

end Sheet
end
end Radar.Optics
