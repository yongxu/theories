import TiltedDetector

/-! A detector can miss the new wave entirely if it reads only the
flux along the old axis. At the chosen event this flux is exactly
zero on both sides, yet the energy densities differ. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace SideWave
open Dark
variable (S : Sheet g) (o : ℝ × V) (d : ℝ) {e a b : V} (p : g.Basis3 e a b)

variable [FiniteDimensional ℝ V]

open ObserverFlux
local notation "O" => ((1,0) : ℝ × V)

theorem transverse (n : S.active = 2) (l : S.l.1 = 1/2) (k : S.k.1 = 1) (a : S.a.1 = 0) :
    let x := S.pointAt (-4) 1
    let o := x - (2:ℝ) • S.a
    let B := total S o 1
    let N := sight g O S.k
    let T := S.matter (S.strength glow) x
    Difference S p 1 x (gauge S o 1 p) B ∧
      T O N = 0 ∧ stress g (B x) O N = 0 ∧ T O O = 0 ∧ 0 < stress g (B x) O O := by
  let x := S.pointAt (-4) 1
  let o := x - (2:ℝ) • S.a
  have i : x ∈ S.zone := S.at_positive _ one_pos
  have z : S.α x = -4 := S.at_phase _ _
  have t : S.α x < 0 := by rw [z];norm_num
  have y : Y S o x = (2:ℝ) • S.a := by
    rw [Y,show x-o = (2:ℝ) • S.a from sub_sub_cancel _ _,
      map_smul,S.pa]
  have h : height S o x = 2 := by unfold o; rw [off_center];norm_num
  have q : phase S o 1 x < 0 := by
    rw [phase,z,show S.β x = 1 from S.at_radius _ _,h]
    norm_num
  have r := affected S o 1 p n one_pos i t (h.symm ▸ zero_lt_two) q
  have f : Future O := by simp [Future]
  have c := (r.reading O f g.clock_unit).2
  refine ⟨r,?_,?_,c⟩
  · exact neg_eq_zero.mp (((r.detect i f g.clock_unit).1).symm.trans c.1)
  have u : g.tensor (K S o x) S.k = 2 := (g.tensor_symm _ _).trans ((split S o x).trans h)
  have v : g.tensor (K S o x) O = 2 := by
    simp [Metric.tensor_apply,K,h,y,l,k,a]
    norm_num
  have j : g.tensor S.k O = 1 := by simp [Metric.tensor_apply,k]
  have b : g.tensor (K S o x) (sight g O S.k) = 0 := by
    rw [sight,j,inv_one,one_smul,map_sub,u,v,sub_self]
  change stress g (total S o 1 x) O (sight g O S.k) = 0
  rw [(early S o 1 i t).eq_of_nhds,energy,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,flux_apply,b,mul_zero,mul_zero]

end SideWave
end
end Radar.Optics
