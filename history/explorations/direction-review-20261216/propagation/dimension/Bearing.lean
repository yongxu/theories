import SingleRecord

/-! Discard the magnitude of the outgoing spatial vector as well.
The input must change. For the earlier input b the two angular
predictions can be aligned. Here the input is −a. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)


def bearing (u v x : V) := unit (g.output u v x)

def ReadsBearing := ∃ e u v x : V,
  g.dot e e = 1 ∧ g.dot x x = 1 ∧ g.dot e x = 0 ∧
  g.dot e u = 0 ∧ g.dot e v = 0 ∧ g.dot u u < 1 ∧ g.dot v v < 1 ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ f : g.Frame e,
    δ ≤ ‖f.atTime 1 (g.bearing u v x) - g.bearing v u (f.atTime 1 x)‖

theorem light {x u v : V} (xx : g.dot x x = 1) (uu : g.dot u u < 1)
    (vv : g.dot v v < 1) :
    ‖g.output u v x‖ = (g.change u (g.change v (1,x))).1 := by
  have q : g.lorentz (1,x) (1,x) = 0 := by simp [lorentz,xx]
  have a := g.change_later uu (g.change_later vv
    ((g.future_iff (1,x)).mpr ⟨zero_le_one,q.ge⟩))
  have h := g.calibrated uu (g.change v (1,x))
  rw [g.calibrated vv,q,lorentz,g.square] at h
  have t := ((g.future_iff _).mp a).1
  rw [output]
  nlinarith [norm_nonneg (g.change u (g.change v (1,x))).2]

theorem half_light {x u v : V} (xx : g.dot x x = 1) (uu : g.dot u u = 1)
    (vv : g.dot v v = 1) :
    ‖g.output ((1/2:ℝ) • u) ((1/2:ℝ) • v) x‖ =
    16/9 * (g.tilt u (1/2) (g.tilt v (1/2) (1,x))).1 := by
  rw [g.light xx (by norm_num [map_smul,uu]) (by norm_num [map_smul,vv]),two_changes,
    Prod.smul_fst,smul_eq_mul,uu,vv]
  norm_num

variable {g} {e a b : V}

theorem Basis3.aim (p : g.Basis3 e a b) :
    g.dot b (g.bearing ((1/2:ℝ) • a) ((1/2:ℝ) • b) (-a)) = 12/13 := by
  rw [bearing,unit,map_smul,smul_eq_mul,
    g.half_light (by simp [p.aa]) p.aa p.bb]
  simp only [output,two_changes,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_snd,
    map_add,map_smul,map_neg,smul_eq_mul,g.sym b a,p.aa,p.bb,p.ab]
  norm_num

theorem Basis3.angle_bound (p : g.Basis3 e a b) (f : g.Frame e) :
    g.dot (f.atTime 1 b)
      (g.bearing ((1/2:ℝ) • b) ((1/2:ℝ) • a) (f.atTime 1 (-a))) ≤ 7/8 := by
  let x := f.atTime 1 b
  let y := f.atTime 1 (-a)
  have yy : g.dot y y = 1 := (f.iso 1 _ _).trans (by simp [p.aa])
  have xy : g.dot x y = 0 := (f.iso 1 _ _).trans (by simp [g.sym b a,p.ab])
  have xa : g.dot x a = g.dot y b := by
    change _ = g.dot (f.atTime 1 (-a)) b
    rw [map_neg,p.right_angle f]
    simp [x,p.ab,p.bb]
  have xb : g.dot x b = -g.dot y a := by
    change _ = -g.dot (f.atTime 1 (-a)) a
    rw [map_neg,p.right_angle f]
    simp [x,g.sym b a,p.ab,p.aa]
  have ye : g.dot y e = 0 := f.perp (by simp [p.ea]) 1
  have len := (p.expand (y := y) ye).symm.trans yy
  let w := g.output ((1/2:ℝ) • b) ((1/2:ℝ) • a) y
  have le : g.dot x w ≤ 7/8 * ‖w‖ := by
    unfold w
    rw [g.half_light yy p.bb p.aa]
    simp only [output,two_changes,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_snd,
      map_add,map_smul,smul_eq_mul,g.sym b a,p.aa,p.bb,p.ab,xy,xa,xb,g.sym a y,g.sym b y]
    nlinarith [sq_nonneg (g.dot y a + 1),sq_nonneg (g.dot y b - 3/11)]
  change g.dot x (unit w) ≤ _
  by_cases z : w = 0
  · norm_num [z,unit]
  rw [unit,map_smul,smul_eq_mul,inv_mul_le_iff₀ (norm_pos_iff.mpr z),mul_comm]
  exact le

theorem Basis3.angle_gap (p : g.Basis3 e a b) (f : g.Frame e) :
    5/104 ≤ ‖f.atTime 1 (g.bearing ((1/2:ℝ) • a) ((1/2:ℝ) • b) (-a)) -
      g.bearing ((1/2:ℝ) • b) ((1/2:ℝ) • a) (f.atTime 1 (-a))‖ := by
  refine le_trans ?_ (g.cauchy_unit ((f.iso 1 b b).trans p.bb) _)
  rw [map_sub,f.iso,p.aim]
  linarith [p.angle_bound f]

theorem bearing_iff : g.ReadsBearing ↔ g.Three := by
  constructor
  · rintro ⟨e,u,v,x,ee,_,_,eu,ev,_,_,δ,pos,gap⟩
    by_contra no
    have ne : e ≠ 0 := by intro he; simp [he] at ee
    obtain ⟨f,k⟩ := erased no ne eu ev
    have z : f.atTime 1 (g.output u v x) = g.output v u (f.atTime 1 x) :=
      congrArg Prod.snd (k (1,x))
    have len := f.iso 1 (g.output u v x) (g.output u v x)
    rw [z,g.square,g.square] at len
    have d : ‖g.output v u (f.atTime 1 x)‖ = ‖g.output u v x‖ := by
      nlinarith [norm_nonneg (g.output u v x),norm_nonneg (g.output v u (f.atTime 1 x))]
    have b := gap f
    rw [bearing,bearing,unit,unit,map_smul,z,d,sub_self,norm_zero] at b
    exact pos.not_ge b
  · rintro ⟨e,a,b,p⟩
    refine ⟨e,(1/2:ℝ) • a,(1/2:ℝ) • b,-a,p.ee,?_,?_,?_,?_,?_,?_,5/104,by norm_num,
      p.angle_gap⟩
    all_goals norm_num [map_smul,p.ea,p.eb,p.aa,p.bb]

end
end Radar.Metric
