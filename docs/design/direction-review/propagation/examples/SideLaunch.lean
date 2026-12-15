import NoBeam
import SheetRiders

/-! Two unit timelike velocities at one event. Neither the
radial speed nor the size of the transverse boost has to be
supplied to the receiver. The geometric alignment is explicit. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open Source Extra
variable {S : Sheet g} {m : Potential} {κ Λ : ℝ}
  {A : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {T : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "q" => (S.electric A)

variable {y : ℝ × V}
local notation "Y" => (S.raisedRic m)
local notation "G" => (S.baseRic m)
local notation "Z" => (S.sideRic m)
local notation "C" => (S.offset m A κ)
local notation "M" => (S.magnetic A)
local notation "N" => (Module.finrank ℝ (LinearMap.range S.P))

structure SideLaunch (S : Sheet g) (u v : W) : Prop where
  rider : S.Rider u
  first : 0 < u.1
  second : 0 < v.1
  unit : g.tensor v v = 1
  apart : 1 < g.tensor u v
  side : S.P v = v - g.tensor u v • u

omit [FiniteDimensional ℝ V] in
theorem prepare (one : S.k.1 = 1) (a : S.Rider u) : S.SideLaunch u (boost u S.a) := by
  have t : g.tensor u S.a = 0 := (g.tensor_symm _ _).trans a.polar
  have p : g.tensor S.a u = 0 := a.polar
  have f : g.tensor S.a S.a = -1 := S.aa
  have r : g.tensor u (boost u S.a) = 5/4 := by
    simp [boost,a.unit,t]
  have b : g.tensor (boost u S.a) (boost u S.a) = 1 := by
    simp only [boost,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,
      smul_eq_mul,a.unit,t,p,f]
    norm_num
  refine ⟨a,S.positive_time one a.unit a.forward,S.positive_time one b ?_,b,
    by rw [r]; norm_num,?_⟩
  · simp only [boost,map_add,map_smul,smul_eq_mul,S.ka]
    linarith only [a.forward]
  rw [r,boost,map_add,map_smul,map_smul,a.screen,S.pa]
  module

omit [FiniteDimensional ℝ V] in
theorem SideLaunch.factor (a : S.SideLaunch u v) :
    ∃ r : ℝ, 1 < r ∧ 2*r*g.tensor u v = r^2+1 := by
  let t := g.tensor u v
  have b : 0 < t^2 - 1 := by nlinarith only [show 1 < t from a.apart]
  refine ⟨t+Real.sqrt (t^2-1),lt_add_of_lt_of_nonneg a.apart (Real.sqrt_nonneg _),?_⟩
  change 2 * _ * t = _
  nlinarith only [Real.sq_sqrt b.le]

omit [FiniteDimensional ℝ V] in
theorem SideLaunch.slots (a : S.SideLaunch u v) :
    S.α v = g.tensor u v * S.α u ∧ S.β v = g.tensor u v * S.β u ∧
    S.H v v = 1 - g.tensor u v ^ 2 := by
  have e := S.kP v
  have s := S.lP v
  rw [a.side,map_sub,map_smul,smul_eq_mul] at e s
  refine ⟨sub_eq_zero.mp e,sub_eq_zero.mp s,?_⟩
  rw [S.h_apply,a.side,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,a.unit,pow_two]

end Sheet
end
end Radar.Optics
