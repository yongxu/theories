import Transverse

/-! Compare two orders on the *same* spatial test interval. We retain only the
spatial part of the difference. The time difference need not vanish. There is no stored word and
no label on an intermediate state. The finite identity below needs no
small-angle approximation. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

def area (u v x : V) := g.dot v x • u - g.dot u x • v

def record (s : ℝ) (u v x : V) :=
  (g.tilt u s (g.tilt v s (0,x))).2 - (g.tilt v s (g.tilt u s (0,x))).2

theorem swap (s : ℝ) (u v x : V) : g.record s v u x = -g.record s u v x := by
  rw [record,record,neg_sub]

theorem residue (s : ℝ) (u v x : V) :
    g.record s u v x = (4*s*s*(1+s*s*g.dot u v)) • g.area u v x := by
  simp only [record,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_smul,
    smul_eq_mul,g.sym v u,area]
  module

theorem line (s : ℝ) (u : V) (c : ℝ) (x : V) : g.record s u (c • u) x = 0 := by
  simp only [residue,area,map_smul,LinearMap.smul_apply,smul_eq_mul]
  module

theorem aligned (u v x : V) :
    g.area u v x = (‖u‖ * ‖g.residual (unit u) v‖) •
      g.area (unit u) (unit (g.residual (unit u) v)) x := by
  have eq (t z : V) (b : ℝ) : g.area t (z - b • t) x = g.area t z x := by
    simp only [area,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    module
  have mul (p q : V) (a b : ℝ) : (a*b) • g.area p q x = g.area (a • p) (b • q) x := by
    simp only [area,map_smul,LinearMap.smul_apply,smul_eq_mul]
    module
  rw [mul,recover,recover]
  have scale (p z : V) (b : ℝ) : g.area (b • p) z x = b • g.area p z x := by
    simp only [area,map_smul,LinearMap.smul_apply,smul_eq_mul]
    module
  have p := eq (unit u) v (g.dot (unit u) v)
  exact (show g.area u (g.residual (unit u) v) x = g.area u v x from by
    calc
      _ = ‖u‖ • g.area (unit u) (g.residual (unit u) v) x := by rw [← scale,recover]
      _ = ‖u‖ • g.area (unit u) v x := congrArg (fun w => ‖u‖ • w) p
      _ = _ := by rw [← scale,recover]).symm

theorem mirror_area {p u v : V} (unitP : g.dot p p = 1) (x : V) :
    g.mirror p (g.area u v x) =
      g.area (g.mirror p u) (g.mirror p v) (g.mirror p x) := by
  simp only [area,map_sub,map_smul,g.isometry unitP]

def Same (e : V) (F H : V → V) :=
  ∃ R, g.Turn e R ∧ ∀ x, R (F x) = H (R x)

def Regular (s : ℝ) (u : V) := s*s*g.dot u u < 1

/-- The only labelled spatial reference is a nonzero ray e. The
transverse plane of the inputs, the test's sign and all rotations are
defined on the measured space. No dimension bound occurs here. -/
def Survives := ∃ e u v : V, ∃ s : ℝ,
  e ≠ 0 ∧ g.dot e u = 0 ∧ g.dot e v = 0 ∧
  g.Regular s u ∧ g.Regular s v ∧
  ¬ g.Same e (g.record s u v) (g.record s v u)

theorem some_area {e u v : V} {s : ℝ}
    (survives : ¬g.Same e (g.record s u v) (g.record s v u)) : ∃ x, g.area u v x ≠ 0 := by
  by_contra! h
  apply survives
  exact ⟨_,.still,fun x => by rw [LinearMap.id_apply,LinearMap.id_apply,g.swap s u v x,residue,h,
    smul_zero,neg_zero]⟩

end
end Radar.Metric
