import Orientation

/-! A single future null input suffices. With no intermediate record
and only the spatial output retained, the two readings have a gap
uniform over all frame paths. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)


theorem cauchy_unit {a : V} (h : g.dot a a = 1) (x : V) : g.dot a x ≤ ‖x‖ := by
  have r : 0 ≤ g.dot (g.residual a x) (g.residual a x) := by
    rw [g.square]
    exact sq_nonneg _
  simp only [residual,map_sub,LinearMap.sub_apply,LinearMap.smul_apply,map_smul,
    smul_eq_mul,g.sym x a,g.square x,h] at r
  nlinarith [norm_nonneg x]

variable {g} {e a b : V}

theorem Basis3.forward (p : g.Basis3 e a b) :
    g.dot a (g.tilt a (1/2) (g.tilt b (1/2) (1,b))).2 = 9/4 := by
  simp [tilt,p.aa,p.bb,p.ab]
  norm_num

theorem Basis3.backward (p : g.Basis3 e a b) (f : g.Frame e) :
    g.dot (f.atTime 1 a) (g.tilt b (1/2) (g.tilt a (1/2) (1,f.atTime 1 b))).2 ≤ 2 := by
  let x := f.atTime 1 a
  let y := f.atTime 1 b
  have xy : g.dot x y = 0 := (f.iso 1 a b).trans p.ab
  have xa : g.dot x a = g.dot y b := by
    change g.dot (f.atTime 1 a) a = _
    rw [p.right_angle f]
    simp [y,g.sym b a,p.ab,p.aa]
  have xb : g.dot x b = -g.dot y a := by
    change g.dot (f.atTime 1 a) b = _
    rw [p.right_angle f]
    simp [y,p.ab,p.bb]
  have len : g.dot y a * g.dot y a + g.dot y b * g.dot y b = 1 :=
    (p.expand (y := y) (f.perp p.eb 1)).symm.trans ((f.iso 1 b b).trans p.bb)
  have low : -1 ≤ g.dot y a := by nlinarith [sq_nonneg (g.dot y b)]
  have up : g.dot y b ≤ 1 := by nlinarith [sq_nonneg (g.dot y a)]
  change g.dot x (g.tilt b (1/2) (g.tilt a (1/2) (1,y))).2 ≤ 2
  simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_smul,smul_eq_mul,
    p.aa,p.bb,g.sym b a,p.ab,xy,xa,xb,g.sym a y,g.sym b y]
  nlinarith [sq_nonneg (g.dot y a)]

theorem Basis3.single_gap (p : g.Basis3 e a b) (f : g.Frame e) :
    1/4 ≤ ‖f.atTime 1 (g.tilt a (1/2) (g.tilt b (1/2) (1,b))).2 -
      (g.tilt b (1/2) (g.tilt a (1/2) (1,f.atTime 1 b))).2‖ := by
  refine le_trans ?_ (g.cauchy_unit ((f.iso 1 a a).trans p.aa) _)
  rw [map_sub,f.iso,p.forward]
  linarith [p.backward f]

end
end Radar.Metric
