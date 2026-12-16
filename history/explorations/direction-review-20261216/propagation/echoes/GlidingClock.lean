import FreeClocks

/-! Send an inertial clock from a specified event to a second
event with the specified proper time interval. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {A : Ruler (ℝ × V)} {x y : ℝ × V} {m : ℝ}
  (cv : Convex ℝ A.region) (i : x ∈ A.region) (j : y ∈ A.region)
  (pos : 0 < m) (fw : Future (y-x)) (len : g.tensor (y-x) (y-x) = m^2)

include cv i j pos in
theorem interpolates (s : ℝ) (h : s ∈ Icc (0:ℝ) m) :
    x + s • (m⁻¹ • (y-x)) ∈ A.region := by
  apply cv.segment_subset i j
  rw [segment_eq_image']
  refine ⟨s/m,⟨div_nonneg h.1 pos.le,(div_le_one pos).mpr h.2⟩,?_⟩
  simp only [div_eq_mul_inv,mul_smul]

def glide : Clock A.flat.frame p where
  duration := Icc 0 m
  interval := convex_Icc _ _
  pos s := x + s • (m⁻¹ • (y-x))
  vel _ := m⁻¹ • (y-x)
  inside := interpolates cv i j pos
  future _ _ := by
    rw [Future,Prod.smul_snd,Prod.smul_fst,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left fw (inv_pos.mpr pos).le
  normalized _ _ := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,len]
    field_simp
  time s h := by
    rw [A.flat.vec (interpolates cv i j pos _ h)]
    simpa [Ruler.flat] using (((hasDerivAt_id' s).smul_const (m⁻¹ • (y-x))).const_add x)

theorem glide_free : (glide p cv i j pos fw len).Free := by
  intro s h
  rw [A.flat_zero p ((glide p cv i j pos fw len).inside _ h),neg_zero]
  exact hasDerivAt_const _ _

theorem endpoints :
    (glide p cv i j pos fw len).pos 0 = x ∧ (glide p cv i j pos fw len).pos m = y := by
  simp only [glide,zero_smul,add_zero,smul_inv_smul₀ pos.ne']
  exact ⟨trivial,by abel⟩

end
end Radar.Gradiometer
