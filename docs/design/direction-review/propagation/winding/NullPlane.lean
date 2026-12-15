import FlatCover

/-! A two-dimensional plane of Minkowski spacetime. Use null
coordinates u = time - position and v = time + position. The
unrestricted transverse directions remain part of the cover. -/
namespace Radar.Gradiometer.Cylinder
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d B : ℝ} (hd : 0 < d) (hB : 0 < B)

def point (e : V) (u v : ℝ) : W := ((u+v)/2,((v-u)/2) • e)

theorem add (u v w x : ℝ) :
    point e u v + point e w x = point e (u+w) (v+x) := by
  rw [point,point,point,Prod.mk_add_mk,← add_smul]
  congr 1
  · ring
  · congr 1
    ring

theorem sub (u v w x : ℝ) :
    point e u v - point e w x = point e (u-w) (v-x) := by
  rw [point,point,point,Prod.mk_sub_mk,← sub_smul]
  congr 1
  · ring
  · congr 1
    ring

include p in
theorem causal (u v : ℝ) : Future (point e u v) ↔ 0 ≤ u ∧ 0 ≤ v := by
  change ‖((v-u)/2) • e‖ ≤ (u+v)/2 ↔ _
  rw [norm_smul,size p,mul_one,Real.norm_eq_abs,abs_le]
  constructor <;> rintro ⟨i,j⟩ <;> constructor <;> linarith

include p in
theorem square (u v : ℝ) : g.tensor (point e u v) (point e u v) = u*v := by
  simp only [point,Metric.tensor_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,p.ee]
  ring

def space (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Ruler (ℝ × V) where
  region := univ
  opened := isOpen_univ
  connected := (convex_univ (𝕜 := ℝ)).isPreconnected
  rate _ := 1
  positive _ _ := one_pos
  smooth _ _ := contDiffAt_const

def translate (z : W) : Overlap (space V).flat.frame (space V).flat.frame where
  atPoint x := x+z
  inside _ _ := mem_univ _
  smooth _ _ := contDiffAt_id.add contDiffAt_const

theorem iso (g : Metric V) (z : W) : (translate z).Calibrated g := by
  have eq (x : W) : fderiv ℝ (translate z).atPoint x = ContinuousLinearMap.id ℝ (W) :=
    ((hasFDerivAt_id x).add_const z).fderiv
  constructor
  · intro x i v
    rw [eq,ContinuousLinearMap.id_apply,(space V).flat.future g i,
      (space V).flat.future g ((translate z).inside _ i)]
  · intro x i
    have h (v : W) : (translate z).matrix x v = v := by
      rw [Overlap.matrix,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,eq,
        ContinuousLinearMap.id_apply,(space V).flat.vec i,
        (space V).flat.back ((translate z).inside _ i)]
      simp [Ruler.flat]
    rw [Overlap.factor,h,g.clock_unit]

end
end Radar.Gradiometer.Cylinder
