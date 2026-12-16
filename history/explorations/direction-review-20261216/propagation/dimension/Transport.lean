import TwoFrames

/-! Calibrated pairs preserve the entire bilinear form. A spatial
probe that remains spatial transports its own reflecting hyperplane
to the reflecting hyperplane of the image. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)


def compose (u v : V) (z : ℝ × V) := g.change u (g.change v z)

theorem change_add (u : V) (x y : ℝ × V) :
    g.change u (x+y) = g.change u x + g.change u y := by
  simp only [change,map_add,smul_add]

theorem change_mul (u : V) (x : ℝ × V) (k : ℝ) :
    g.change u (k • x) = k • g.change u x := by
  simp only [change,homogeneous,smul_comm k]

theorem shift (u v : V) (x y : ℝ × V) (k : ℝ) :
    g.compose u v (x + k • y) = g.compose u v x + k • g.compose u v y := by
  simp only [compose,change_add,change_mul]

theorem diagonal {u v : V} (p : g.dot u u < 1) (q : g.dot v v < 1) (z : ℝ × V) :
    g.lorentz (g.compose u v z) (g.compose u v z) = g.lorentz z z := by
  rw [compose,g.calibrated p,g.calibrated q]

theorem cross {u v : V} (p : g.dot u u < 1) (q : g.dot v v < 1) (z w : ℝ × V) :
    g.lorentz (g.compose u v z) (g.compose u v w) = g.lorentz z w := by
  have sum (x y : ℝ × V) : g.lorentz (x+y) (x+y) =
      g.lorentz x x + 2*g.lorentz x y + g.lorentz y y := by
    simp only [lorentz,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,g.sym y.2 x.2]
    ring
  have h := g.diagonal p q (z+w)
  have m : g.compose u v (z+w) = g.compose u v z + g.compose u v w := by
    simp only [compose,change_add]
  rw [m,sum,sum,g.diagonal p q,g.diagonal p q] at h
  linarith

theorem nonvanishing {u v x : V} (p : g.dot u u < 1) (q : g.dot v v < 1)
    (light : g.dot x x = 1) : g.output u v x ≠ 0 := by
  intro z
  have a := g.light light p q
  rw [z,norm_zero] at a
  have vanish : g.compose u v (1,x) = 0 := Prod.ext a.symm z
  have d := g.cross p q (1,x) (1,0)
  simp [vanish,lorentz] at d

theorem stays {u e : V} (p : g.dot u u < 1) (h : g.dot e u = 0) :
    g.change u (0,e) = (0,e) := by
  have k : 1 - g.dot u u ≠ 0 := ne_of_gt (sub_pos.mpr p)
  apply Prod.ext
  · simp [change,tilt,g.sym u e,h]
  · simp [change,tilt,g.sym u e,h,smul_smul,k]

theorem mirror_lift (x : V) (z : ℝ × V) :
    lift (g.mirror x) z = z + (2*g.lorentz (0,x) z) • ((0,x) : ℝ × V) := by
  apply Prod.ext
  · simp [lift]
  · simp only [lift,mirror_apply,Prod.snd_add,Prod.smul_snd,lorentz]
    module

theorem carry_mirror {u v x y : V} (p : g.dot u u < 1) (q : g.dot v v < 1)
    (h : g.compose u v (0,x) = (0,y)) (z : ℝ × V) :
    g.compose u v (lift (g.mirror x) z) = lift (g.mirror y) (g.compose u v z) := by
  have d := g.cross p q (0,x) z
  rw [h] at d
  rw [mirror_lift,mirror_lift,shift,h,d]

theorem spatial_probe {a b e : V}
    (aa : g.dot a a = 1) (bb : g.dot b b = 1) (ab : g.dot a b = 0)
    (ae : g.dot a e = 0) (be : g.dot b e = 0) (u v : V) :
    ∃ x, g.dot x x = 1 ∧ g.dot x e = 0 ∧ (g.compose u v (0,x)).1 = 0 := by
  by_cases z : (g.compose u v (0,a)).1 = 0
  · exact ⟨a,aa,ae,z⟩
  let r := -(g.compose u v (0,b)).1 / (g.compose u v (0,a)).1
  let y := b + r • a
  have ny : y ≠ 0 := by
    intro d
    have e := congrArg (fun x => g.dot b x) d
    simp [y,bb,g.sym b a,ab] at e
  have h : (g.compose u v (0,y)).1 = 0 := by
    rw [show ((0,y):ℝ × V) = (0,b) + r • ((0,a):ℝ × V) by simp [y,Prod.smul_mk],shift]
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,r,div_mul_cancel₀ _ z,add_neg_cancel]
  refine ⟨unit y,g.dot_unit ny,g.unit_normal (by simp [y,ae,be]),?_⟩
  rw [show ((0,unit y):ℝ × V) = ‖y‖⁻¹ • ((0,y):ℝ × V) by simp [unit,Prod.smul_mk]]
  have m (c : ℝ) : g.compose u v (c • ((0,y) : ℝ × V)) = c • g.compose u v (0,y) := by
    simp only [compose,change_mul]
  rw [m,Prod.smul_fst,h,smul_zero]

end
end Radar.Metric
