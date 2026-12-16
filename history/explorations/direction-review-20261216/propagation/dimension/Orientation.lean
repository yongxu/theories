import ContinuousFrame

/-! A frame that fixes a single directed reference cannot change the
orientation of a complementary plane continuously. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

variable {g} {e a b : V}

theorem Basis3.expand (p : g.Basis3 e a b) {x y : V} (q : g.dot x e = 0) :
    g.dot x y = g.dot x a * g.dot y a + g.dot x b * g.dot y b := by
  have d := congrArg (fun v => g.dot v y) (p.plane q)
  simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,g.sym a y,g.sym b y] using d

theorem Frame.perp (f : g.Frame e) {v : V} (q : g.dot e v = 0) (t : ℝ) :
    g.dot (f.atTime t v) e = 0 := by
  have m := f.iso t v e
  rw [f.axis,g.sym v e,q] at m
  exact m

theorem Basis3.oriented (p : g.Basis3 e a b) (f : g.Frame e) :
    g.dot (f.atTime 1 a) a * g.dot (f.atTime 1 b) b -
      g.dot (f.atTime 1 a) b * g.dot (f.atTime 1 b) a = 1 := by
  let d (t : ℝ) := g.dot (f.atTime t a) a * g.dot (f.atTime t b) b -
      g.dot (f.atTime t a) b * g.dot (f.atTime t b) a
  have cd : Continuous d :=
    ((g.dot_cont (f.tracks a) continuous_const).mul
      (g.dot_cont (f.tracks b) continuous_const)).sub
      ((g.dot_cont (f.tracks a) continuous_const).mul (g.dot_cont (f.tracks b) continuous_const))
  have d0 : d 0 = 1 := by simp [d,f.start,p.aa,p.bb,p.ab]
  have unitD (t : ℝ) : d t ^ 2 = 1 := by
    let x := f.atTime t a
    let y := f.atTime t b
    have P : (g.dot x a * g.dot x a + g.dot x b * g.dot x b) = 1 :=
      (p.expand (y := x) (f.perp p.ea t)).symm.trans ((f.iso t a a).trans p.aa)
    have Q : (g.dot y a * g.dot y a + g.dot y b * g.dot y b) = 1 :=
      (p.expand (y := y) (f.perp p.eb t)).symm.trans ((f.iso t b b).trans p.bb)
    have Z : (g.dot x a * g.dot y a + g.dot x b * g.dot y b) = 0 :=
      (p.expand (y := y) (f.perp p.ea t)).symm.trans ((f.iso t a b).trans p.ab)
    calc
      _ = (g.dot x a * g.dot x a + g.dot x b * g.dot x b) *
          (g.dot y a * g.dot y a + g.dot y b * g.dot y b) -
          (g.dot x a * g.dot y a + g.dot x b * g.dot y b)^2 := by
        unfold d x y
        ring
      _ = _ := by rw [P,Q,Z]; norm_num
  have hpos : 0 < d 1 := by
    by_contra! neg
    obtain ⟨z,_,h⟩ := intermediate_value_Icc' (zero_le_one' ℝ) cd.continuousOn
      (show (0:ℝ) ∈ Set.Icc (d 1) (d 0) from ⟨neg,zero_le_one.trans d0.ge⟩)
    have e := unitD z
    rw [h] at e
    norm_num at e
  change d 1 = 1
  nlinarith [unitD 1]

theorem Basis3.right_angle (p : g.Basis3 e a b) (f : g.Frame e) :
    f.atTime 1 a = g.dot (f.atTime 1 b) b • a - g.dot (f.atTime 1 b) a • b := by
  let x := f.atTime 1 a
  let y := f.atTime 1 b
  have Y : g.dot y a * g.dot y a + g.dot y b * g.dot y b = 1 :=
    (p.expand (y := y) (f.perp p.eb 1)).symm.trans ((f.iso 1 b b).trans p.bb)
  have X : g.dot x x = 1 := (f.iso 1 a a).trans p.aa
  have A : g.dot x a * g.dot y b - g.dot x b * g.dot y a = 1 := p.oriented f
  let z := x - (g.dot y b • a - g.dot y a • b)
  have eq : g.dot z z = 0 := by
    simp only [z,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      g.sym a x,g.sym b x,g.sym b a,p.aa,p.bb,p.ab,X]
    linarith
  rw [g.square] at eq
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖z‖ = 0))

end
end Radar.Metric
