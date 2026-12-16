import ChargedLaunch

/-! A local force experiment that needs one new launch
direction, but no trace over all directions. The tilt is
parameterized by the measured ratio of the two time axes. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Split
variable (P : Split g h) (B : ℝ) {r : ℝ} {d : Plane} {u : ℝ × V}

def tilt (u : W) (r : ℝ) (d : Plane) := P.both (r • u) d

theorem tilt_future (a : 0 < u.1) (b : 0 < r) (d : Plane) :
    0 < (P.tilt u r d).1 := by
  rw [← P.time]
  change 0 < (P.base (P.both (r • u) d)).1
  rw [P.base_both,Prod.smul_fst,smul_eq_mul]
  exact mul_pos b a

theorem tilt_unit (t : g.tensor u u = 1) (n : dot d d = r^2-1) :
    h.tensor (P.tilt u r d) (P.tilt u r d) = 1 := by
  rw [tilt,P.units,P.base_both,P.side_both,n,map_smul g.tensor,LinearMap.smul_apply,
    map_smul,smul_eq_mul,smul_eq_mul,t]
  ring

theorem tilt_ratio (t : g.tensor u u = 1) (r : ℝ) (d : Plane) :
    h.tensor (P.keep u) (P.tilt u r d) = r := by
  simp [keep,tilt,P.units,t,dot]

theorem tilt_read (A : Op) (n : dot d d = r^2-1) :
    electricSq h (P.addFlux A B) (P.tilt u r d) =
      r^2 * electricSq g A u + (r^2 - 1) * B^2 := by
  have z : dot (B • J d) (B • J d) = B^2 * dot d d := by
    simp [dot,rotate]
    ring
  simp only [electricSq,tilt,addFlux,P.units,P.block_apply,P.base_both,P.side_both,z,n,
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

variable [FiniteDimensional ℝ V] (M : Model U V) (μ : ℝ) (x : U)

theorem gain (t : g.tensor u u = 1) (n : dot d d = r^2-1) (m : 1 < r)
    (p : (P.extend M μ B).Probe (x,0) (P.keep u) 1)
    (q : (P.extend M μ B).Probe (x,0) (P.keep u) 0)
    (a : (P.extend M μ B).Probe (x,0) (P.tilt u r d) 1)
    (b : (P.extend M μ B).Probe (x,0) (P.tilt u r d) 0) :
    stress h ((P.extend M μ B).field (x,0)) (P.keep u) (P.keep u) -
      stress g (M.field x) u u =
    (Model.difference h a b - r^2 * Model.difference h p q) / (2*(r^2-1)) := by
  rw [Model.read_force,Model.read_force]
  let k := P.slice M μ B
  have e := k.energy x t
  have f := k.force x u
  change stress h (P.addFlux (M.field x) B) (P.keep u) (P.keep u) = _ at e
  change electricSq h (P.addFlux (M.field x) B) (P.keep u) = _ at f
  simp only [extend,e,f,P.tilt_read B _ n]
  apply (eq_div_iff (by nlinarith : 2*(r^2-1) ≠ 0)).mpr
  ring

end Split
end
end Radar.Optics.Extra
