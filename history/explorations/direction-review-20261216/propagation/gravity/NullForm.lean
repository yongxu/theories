import Quadratic
import TimeIndex

/-! Pointwise null data and what they fail to determine.
All dimensions and both degenerate tests are covered. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

def tensor : Form (ℝ × V) where
  toFun x := {
    toFun := g.lorentz x
    map_add' := by intro y z; simp only [lorentz,Prod.fst_add,Prod.snd_add,map_add]; ring
    map_smul' := by
      intro s y
      simp only [lorentz,Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,RingHom.id_apply]
      ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change g.lorentz (x+y) z = g.lorentz x z + g.lorentz y z
    simp only [LinearMap.add_apply,lorentz,Prod.fst_add,Prod.snd_add,map_add]
    ring
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    change g.lorentz (c • x) y = c*g.lorentz x y
    simp only [LinearMap.smul_apply,lorentz,Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul]
    ring

theorem tensor_apply (x y : ℝ × V) : g.tensor x y = x.1*y.1-g.dot x.2 y.2 := rfl

theorem tensor_symm (x y : ℝ × V) : g.tensor x y = g.tensor y x := by
  rw [tensor_apply,tensor_apply,mul_comm,g.sym]

theorem clock_unit : g.tensor (1,0) (1,0) = 1 := by simp [tensor_apply]

theorem null (x : V) : g.tensor (‖x‖,x) (‖x‖,x) = 0 := by
  simp [tensor_apply,g.square,sq]

variable (Q : Form (ℝ × V))

theorem spatial_test (sym : ∀ x y, Q x y = Q y x) (x : V)
    (f : Q (‖x‖,x) (‖x‖,x) = 0) (b : Q (‖x‖,-x) (‖x‖,-x) = 0) :
    Q (1,0) (0,x) = 0 ∧ Q (0,x) (0,x) = -(‖x‖^2)*Q (1,0) (1,0) := by
  have eq : ((‖x‖,x):ℝ × V) = ‖x‖ • ((1,0):ℝ × V)+(0,x) := by ext <;> simp
  have op : ((‖x‖,-x):ℝ × V) = ‖x‖ • ((1,0):ℝ × V)-(0,x) := by ext <;> simp
  rw [eq] at f
  rw [op] at b
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,sym (0,x) (1,0)] at f b
  constructor
  · by_cases n : x = 0
    · subst x; exact map_zero (Q _)
    exact (mul_eq_zero.mp (show ‖x‖ * Q (1,0) (0,x) = 0 by linarith)).resolve_left
      (norm_ne_zero_iff.mpr n)
  · linarith

theorem null_determines (sym : ∀ x y, Q x y = Q y x)
    (rays : ∀ x : V, Q (‖x‖,x) (‖x‖,x) = 0) :
    Q = Q (1,0) (1,0) • g.tensor := by
  have h (x : V) := spatial_test Q sym x (rays x) (by simpa using rays (-x))
  have pair (x y : V) : Q (0,x) (0,y) = -g.dot x y * Q (1,0) (1,0) := by
    have r := (h (x+y)).2
    rw [show ((0,x+y):ℝ × V) = (0,x)+(0,y) by simp] at r
    simp only [map_add,LinearMap.add_apply,sym (0,y) (0,x),(h x).2,(h y).2] at r
    linarith [congrArg (fun t => t * Q (1,0) (1,0)) (g.polar x y)]
  have split (z : ℝ × V) : z = z.1 • ((1,0):ℝ × V) + (0,z.2) := by ext <;> simp
  apply LinearMap.ext
  intro z
  apply LinearMap.ext
  intro w
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,tensor_apply]
  conv_lhs => rw [split z,split w]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    sym (0,z.2) (1,0),(h w.2).1,(h z.2).1,pair z.2 w.2]
  ring

theorem ambiguity (c : ℝ) (pos : 0 < c) (z : ℝ × V) :
    Future z ↔ 0 ≤ z.1 ∧ 0 ≤ (c • g.tensor) z z := by
  rw [g.future_iff,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,
    mul_nonneg_iff_of_pos_left pos]
  rfl

end
end Radar.Metric
