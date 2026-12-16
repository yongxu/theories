import ClockScale
import HandoffCode

/-! The transverse space of a light ray. An offset can be slid
along the ray at will. Ask only whether some slide is strictly
inside the future or the past cone. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

local notation "W" => ℝ × V
variable {z w : ℝ × V} (ee : g.dot e e = 1)

/-- No strictly timelike separation after any slide. -/
def Beside (e : V) (z : ℝ × V) :=
  ∀ t : ℝ, |z.1+t| ≤ ‖z.2 + t • e‖

def screen (e : V) : (ℝ × V) →ₗ[ℝ] V where
  toFun z := z.2 - z.1 • e
  map_add' x y := by simp [add_smul]; abel
  map_smul' a y := by simp [smul_sub,smul_smul]

theorem screen_apply (e : V) (z : ℝ × V) : screen e z = z.2 - z.1 • e := rfl

theorem split_ray (e : V) (z : ℝ × V) :
    z = (0,screen e z) + z.1 • ((1,e) : W) := by
  ext <;> simp [screen_apply]

theorem screen_iff : screen e z = screen e w ↔ ∃ t : ℝ, z = w + t • ((1,e) : W) := by
  constructor
  · intro h
    refine ⟨z.1-w.1,Prod.ext (by simp) ?_⟩
    change z.2 = w.2 + (z.1-w.1) • e
    rw [sub_smul]
    rw [screen_apply,screen_apply] at h
    rw [sub_eq_iff_eq_add.mp h]
    abel
  · rintro ⟨t,rfl⟩
    simp [screen_apply,add_smul]

include ee

theorem beside_iff : Beside e z ↔ g.tensor (1,e) z = 0 := by
  have exp (t : ℝ) :
      ‖z.2 + t • e‖^2 - |z.1+t|^2 = -g.tensor z z - 2*t*g.tensor (1,e) z := by
    rw [sq_abs,← g.square,tensor_apply,tensor_apply]
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,ee,
      g.sym z.2 e]
    ring
  have equiv (t : ℝ) :
      |z.1+t| ≤ ‖z.2 + t • e‖ ↔ 0 ≤ -g.tensor z z - 2*t*g.tensor (1,e) z := by
    rw [← exp,sub_nonneg]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).symm
  constructor
  · intro p
    by_contra h
    let r := (1-g.tensor z z)/(2*g.tensor (1,e) z)
    have m := (equiv r).mp (p r)
    have y : 2*r*g.tensor (1,e) z = 1-g.tensor z z := by
      unfold r
      field_simp
    linarith
  · intro h t
    have n := exp (-z.1)
    rw [h,add_neg_cancel,abs_zero] at n
    exact (equiv _).mpr (by rw [h]; linarith [sq_nonneg ‖z.2 + -z.1 • e‖])

theorem screen_perp (h : g.tensor (1,e) z = 0) : g.dot e (screen e z) = 0 := by
  rw [tensor_apply,one_mul,sub_eq_zero] at h
  rw [screen_apply,map_sub,map_smul,smul_eq_mul,ee,mul_one,h,sub_self]

theorem screen_metric (p : g.tensor (1,e) z = 0) (q : g.tensor (1,e) w = 0) :
    g.dot (screen e z) (screen e w) = -g.tensor z w := by
  rw [tensor_apply,one_mul,sub_eq_zero] at p q
  simp only [screen_apply,tensor_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,ee,g.sym z.2 e,← p,← q]
  ring

end
end Radar.Metric
