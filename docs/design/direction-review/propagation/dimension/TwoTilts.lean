import OrderCriterion

/-! A single final transformation, with the intermediate readings
discarded. Its spatial block has the opposite ordering as its adjoint.
The whole map is encoded by the sum, the oriented area and scalars
symmetric in the two inputs. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

def block (s : ℝ) (u v x : V) := (g.tilt u s (g.tilt v s (0,x))).2

def pairing (z w : ℝ × V) := z.1*w.1 + g.dot z.2 w.2

theorem self_adjoint (s : ℝ) (u : V) (z w : ℝ × V) :
    g.pairing (g.tilt u s z) w = g.pairing z (g.tilt u s w) := by
  simp only [pairing,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,g.sym z.2 u]
  ring

theorem adjoint (s : ℝ) (u v x y : V) :
    g.dot (g.block s u v x) y = g.dot x (g.block s v u y) := by
  have q : g.pairing (g.tilt u s (g.tilt v s (0,x))) (0,y) =
      g.pairing (0,x) (g.tilt v s (g.tilt u s (0,y))) := by
    rw [self_adjoint,self_adjoint]
  simpa [pairing,block] using q

theorem time_formula (s t : ℝ) (u v x : V) :
    (g.tilt u s (g.tilt v s (t,x))).1 =
      t * ((1+s*s*g.dot u u)*(1+s*s*g.dot v v)+4*s*s*g.dot u v) +
      2*s * ((1+s*s*g.dot u v) * g.dot (u+v) x - s*s * g.dot (g.area u v (u+v)) x) := by
  simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,area,map_add,map_sub,map_smul,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,g.sym v u]
  ring

theorem space_formula (s t : ℝ) (u v x : V) :
    (g.tilt u s (g.tilt v s (t,x))).2 =
      ((1-s*s*g.dot u u)*(1-s*s*g.dot v v)) • x +
      (2*s*s) • (g.dot (u+v) x • (u+v) + (1+s*s*g.dot u v) • g.area u v x +
        (s*s) • g.area u v (g.area u v x)) +
      (2*s*t) • ((1+s*s*g.dot u v) • (u+v) + (s*s) • g.area u v (u+v)) := by
  simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,area,map_add,map_sub,map_smul,
    LinearMap.add_apply,smul_eq_mul,g.sym v u]
  module

theorem area_neg (u v x : V) : g.area v u x = -g.area u v x := by rw [area,area,neg_sub]

theorem area_sum (u v x : V) : g.area (u+v) v x = g.area u v x := by
  simp only [area,map_add,LinearMap.add_apply]
  module

def lift (R : V →ₗ[ℝ] V) (z : ℝ × V) := (z.1,R z.2)

def Reorders (R : V →ₗ[ℝ] V) (s : ℝ) (u v : V) := ∀ z,
  lift R (g.tilt u s (g.tilt v s z)) = g.tilt v s (g.tilt u s (lift R z))

theorem exchange {u v : V} {R : V →ₗ[ℝ] V}
    (iso : ∀ x y, g.dot (R x) (R y) = g.dot x y)
    (fix : R (u+v) = u+v)
    (flip : ∀ x, R (g.area u v x) = -g.area u v (R x)) (s : ℝ) :
    g.Reorders R s u v := by
  rintro ⟨t,x⟩
  have d := iso (u+v) x
  have a := iso (g.area u v (u+v)) x
  rw [fix] at d
  rw [flip,fix] at a
  apply Prod.ext
  · simp only [lift,time_formula,g.sym v u,add_comm v u,area_neg g u v,d,a]
    ring
  · have plus : R u + R v = u + v := (map_add R u v).symm.trans fix
    simp only [lift,space_formula,g.sym v u,add_comm v u,area_neg g u v,map_add R,map_smul R,
      plus,flip,d]
    simp only [area,map_neg,neg_smul]
    module

end
end Radar.Metric
