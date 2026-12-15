import SheetCompass
import SheetTravel

/-! Three timelike observers meet at one event. Two move at
speed 3/5 in distinct directions in the first observer's rest
frame. The first observer may have any radial velocity. -/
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

structure Rider (v : W) : Prop where
  unit : g.tensor v v = 1
  forward : 0 < S.α v
  plane : S.axis v = v

def boost (v u : W) := (5/4:ℝ) • v + (3/4:ℝ) • u

theorem positive_time (one : S.k.1 = 1) (t : g.tensor v v = 1) (p : 0 < S.α v) :
    0 < v.1 := by
  by_contra! h
  have n : Future (-v) := (g.future_iff _).mpr ⟨neg_nonneg.mpr h,
    show 0 ≤ g.tensor (-v) (-v) from by simp [t]⟩
  have z := S.forward one _ n
  rw [map_neg] at z
  linarith

theorem center : S.Rider (S.l + (1/2:ℝ) • S.k) := by
  have r : g.tensor S.k S.l = 1 := S.kl
  have t : g.tensor S.l S.k = 1 := S.lk
  constructor
  · simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      r,t,S.axes.beam.1,S.axes.ll]
    norm_num
  · simp [S.kl,S.kk]
  simp [S.axis_apply,S.ll,S.lk,S.kl,S.kk,add_comm]

variable {S} {b : ℝ × V} (s : S.Rider v)
include s

theorem Rider.balance : 2*S.α v*S.β v = 1 := by
  have j : g.tensor (S.axis v) v = 1 := by rw [s.plane,s.unit]
  simp only [S.axis_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul] at j
  unfold α β at *
  linarith

theorem Rider.polar : S.pol v = 0 := by
  rw [← s.plane,S.axis_apply]
  simp [S.ak,S.al]

theorem Rider.screen : S.P v = 0 := by
  rw [← s.plane,S.axis_apply]
  simp [S.pk,S.pl]

theorem Rider.direction : S.α (S.turn v) = -S.α v ∧ S.β (S.turn v) = S.β v ∧
    g.tensor (S.turn v) (S.turn v) = -1 ∧ g.tensor (S.turn v) v = 0 := by
  have r : S.α (S.turn v) = -S.α v := by simp [S.turn_apply,S.kk,S.kl]
  have t : S.β (S.turn v) = S.β v := by simp [S.turn_apply,S.lk,S.ll]
  refine ⟨r,t,?_,?_⟩
  · rw [S.turn_read,r,t]
    linarith only [s.balance]
  rw [S.turn_read]
  ring

theorem Rider.side (d : S.Second b) : g.tensor v b = 0 := by
  rw [← s.plane,S.axis_apply]
  have p : g.tensor S.k b = 0 := d.first
  have q : g.tensor S.l b = 0 := d.last
  simp [p,q]

theorem Rider.front : S.Rider (boost v (S.turn v)) := by
  obtain ⟨a,b,c,d⟩ := s.direction
  constructor
  · simp only [boost,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,s.unit,c,d,g.tensor_symm v (S.turn v)]
    norm_num
  · simp only [boost,map_add,map_smul,smul_eq_mul,a]
    linarith [s.forward]
  have h : S.axis (S.turn v) = S.turn v := by rw [S.axis_apply,a,b,S.turn_apply];module
  simp only [boost,map_add,map_smul,s.plane,h]

end Sheet
end
end Radar.Optics
