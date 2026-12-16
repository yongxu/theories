import Quadratic
import Mathlib.Tactic.Module

/-! Converse. A polynomial family of maps, invertible up to positive
scale near zero, witnesses all infinitesimal drifts. It is constructed
only after the norm is known to be Euclidean. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

def tilt (v : V) (s : ℝ) : (ℝ × V) →+ (ℝ × V) where
  toFun z := ((1+s*s*g.dot v v)*z.1 + 2*s*g.dot v z.2,
    (1-s*s*g.dot v v) • z.2 + (2*s*z.1 + 2*s*s*g.dot v z.2) • v)
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
    apply Prod.ext
    · ring
    · module

theorem norm_rule (v : V) (s : ℝ) (z : ℝ × V) :
    g.lorentz (g.tilt v s z) (g.tilt v s z) =
      (1-s*s*g.dot v v)^2 * g.lorentz z z := by
  simp only [lorentz,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,g.sym z.2 v]
  ring

theorem inverse (v : V) (s : ℝ) (z : ℝ × V) :
    g.tilt v (-s) (g.tilt v s z) = (1-s*s*g.dot v v)^2 • z := by
  apply Prod.ext
  · simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_fst,map_add,map_smul,
      smul_eq_mul]
    ring
  · simp only [tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_snd,map_add,map_smul,
      smul_eq_mul]
    module

theorem later (v : V) (s : ℝ) (z : ℝ × V) (p : Future z) :
    0 ≤ (g.tilt v s z).1 := by
  have q := (g.future_iff z).mp p
  rcases q.1.eq_or_lt with h|h
  · have y : z.2 = 0 := norm_eq_zero.mp (le_antisymm (p.trans h.ge) (norm_nonneg _))
    simp [tilt,← h,y]
  · have e : z.1 * (g.tilt v s z).1 =
        g.lorentz z z + ‖z.2 + (s*z.1) • v‖^2 := by
      rw [← g.square]
      simp only [lorentz,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_smul,
        LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,g.sym z.2 v]
      ring
    exact nonneg_of_mul_nonneg_right (e.symm ▸ add_nonneg q.2 (sq_nonneg _)) h

def chart (v : V) (s : ℝ) : Chart V where
  act := g.tilt v s
  moves z p := (g.future_iff _).mpr ⟨g.later _ _ _ p,by
    rw [norm_rule]; exact mul_nonneg (sq_nonneg _) ((g.future_iff _).mp p).2⟩

theorem tilt_deriv (v : V) (z : ℝ × V) :
    HasDerivAt (fun s => g.tilt v s z)
      (2*g.dot v z.2,(2*z.1) • v) 0 := by
  have a := hasDerivAt_id' (0:ℝ)
  have b := hasDerivAt_const (0:ℝ) (1:ℝ)
  have c := (a.mul a).mul_const (g.dot v v)
  have d := a.const_mul 2
  have u := ((b.add c).mul_const z.1).add (d.mul_const (g.dot v z.2))
  have w := ((b.sub c).smul_const z.2).add
    (((d.mul_const z.1).add ((d.mul a).mul_const (g.dot v z.2))).smul_const v)
  simpa [tilt,Function.comp_def] using u.prodMk w

def boost (v : V) : Motion V where
  atTime := g.chart v
  start z := by simp [chart,tilt]
  slope z := (2*g.dot v z.2,(2*z.1) • v)
  smooth := g.tilt_deriv v

theorem boost_drift (v : V) : (g.boost v).drift = (2:ℝ) • v := by
  change (2*(1:ℝ)) • v = _
  rw [mul_one]

include g in
theorem mobile : Mobile V := by
  rw [Mobile,eq_top_iff]
  intro x _
  have e : (g.boost ((1/2:ℝ) • x)).drift = x := by
    rw [boost_drift,smul_smul]
    norm_num
  exact Submodule.subset_span ⟨_,e⟩

theorem exact_criterion : Mobile V ↔ Nonempty (Metric V) :=
  ⟨produces_metric,fun ⟨k⟩ => k.mobile⟩

end
end Radar.Metric
