import Straight

/-! Every future unit clock reading can be reached in exactly one
way without an extra turn, including the resting clock. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V) {v : V}

def standard (p : g.dot v v < 1) : Chart V where
  act := {
    toFun := g.change v
    map_zero' := by simp [change]
    map_add' := by intro x y; simp only [change,map_add,smul_add] }
  moves _ := g.change_later p

theorem standard_apply (p : g.dot v v < 1) (z : ℝ × V) :
    (g.standard p).act z = g.change v z := rfl

theorem back (p : g.dot v v < 1) (z : ℝ × V) :
    g.change (-v) (g.change v z) = z := by
  have d := (sub_pos.mpr p).ne'
  have neg : g.change (-v) (g.change v z) =
      (1-g.dot v v)⁻¹ • g.tilt v (-1) (g.change v z) := by
    simpa only [neg_one_smul,neg_mul_neg,one_mul] using g.change_scale (-1) v (g.change v z)
  rw [neg,change,g.homogeneous,g.inverse,one_mul,one_mul,sq,
    ← smul_smul,inv_smul_smul₀ d,inv_smul_smul₀ d]

theorem reflects (p : g.dot v v < 1) : (g.standard p).Reflects := by
  intro z h
  have q : g.dot (-v) (-v) < 1 := by simpa using p
  have k := g.change_later q h
  rwa [standard_apply,g.back p] at k

theorem standard_straight (p : g.dot v v < 1) : g.straight (g.standard p) := by
  have d := (sub_pos.mpr p).ne'
  refine ⟨g.reflects p,(g.calibrated p (1,0)).trans g.clock_unit,fun x => ?_⟩
  simp only [standard_apply,change,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_snd,
    Prod.smul_fst,one_mul,mul_one,mul_zero,map_zero,smul_zero,zero_add,add_zero]
  constructor
  · refine ⟨g.dot v x,?_⟩
    rw [smul_add,inv_smul_smul₀ d]
    module
  · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    convert sq_nonneg ((1-g.dot v v)⁻¹ * (2*g.dot v x)) using 1
    ring

theorem velocity {t : ℝ} {x : V} (future : Future (t,x))
    (unit : g.tensor (t,x) (t,x) = 1) :
    g.dot ((t+1)⁻¹ • x) ((t+1)⁻¹ • x) < 1 ∧
    g.change ((t+1)⁻¹ • x) (1,0) = (t,x) := by
  have h : 0 < t+1 := add_pos_of_nonneg_of_pos ((g.future_iff _).mp future).1 one_pos
  have q : t*t - g.dot x x = 1 := unit
  have eq : 1 - g.dot ((t+1)⁻¹ • x) ((t+1)⁻¹ • x) = 2/(t+1) := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    field_simp
    linarith
  refine ⟨sub_pos.mp (eq.symm ▸ div_pos two_pos h),?_⟩
  have val : g.dot ((t+1)⁻¹ • x) ((t+1)⁻¹ • x) = 1 - 2/(t+1) := by linarith
  apply Prod.ext
  · simp only [change,eq,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_fst,
      one_mul,mul_one,map_zero,mul_zero,add_zero,smul_eq_mul]
    rw [val]
    field_simp
    ring
  · simp only [change,eq,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_snd,
      one_mul,mul_one,map_zero,mul_zero,add_zero,smul_zero,zero_add,smul_smul]
    rw [show (2/(t+1))⁻¹ * (2*(t+1)⁻¹) = 1 by field_simp,one_smul]

theorem unique_straight (z : ℝ × V) (future : Future z) (unit : g.tensor z z = 1) :
    ∃ F : Chart V, g.straight F ∧ F.act (1,0) = z ∧
      ∀ H : Chart V, g.straight H → H.act (1,0) = z → ∀ y, H.act y = F.act y := by
  obtain ⟨p,tick⟩ := g.velocity (t := z.1) (x := z.2) future unit
  exact ⟨g.standard p,g.standard_straight p,tick,fun H h d =>
    h.unique (g.standard_straight p) (d.trans tick.symm)⟩

end
end Radar.Metric
