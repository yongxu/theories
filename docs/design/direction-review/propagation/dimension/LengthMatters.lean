import TwoFrames

/-! A counterexample to silently reading the first probe as a bearing.
For input b one can align the directions while their lengths differ. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)


theorem mirror_five {n : V} (h : g.dot n n = 5) (x : V) :
    g.mirror (unit n) x = x - (2*g.dot n x/5) • n := by
  have hsq : ‖n‖^2 = 5 := (g.square _).symm.trans h
  have nz : ‖n‖ ≠ 0 := by nlinarith
  rw [mirror_apply,unit,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_smul]
  congr 2
  field_simp
  rw [hsq]
  ring

variable {g} {a b e : V}

theorem Basis3.old_probe (p : g.Basis3 e a b) :
    ∃ R, g.Reach e R ∧
      R (g.bearing ((1/2:ℝ) • a) ((1/2:ℝ) • b) b) =
        g.bearing ((1/2:ℝ) • b) ((1/2:ℝ) • a) (R b) := by
  let n := (2:ℝ) • a + b
  have h : g.dot n n = 5 := by
    norm_num [n,map_add,map_smul,g.sym b a,p.ab,p.aa,p.bb]
  have ne : g.dot (unit n) e = 0 := g.unit_normal (by simp [n,g.sym a e,g.sym b e,p.ea,p.eb])
  have nz : n ≠ 0 := by intro eq; norm_num [eq] at h
  have r := pair_turn p.aa (g.dot_unit nz) ((g.sym _ _).trans p.ea) ne
  let R := g.pair a (unit n)
  have ra : R a = (3/5:ℝ) • a + (4/5:ℝ) • b := by
    simp only [R,pair,LinearMap.comp_apply,g.reversed p.aa,g.mirror_five h]
    simp only [n,map_neg,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,g.sym b a,p.aa,p.ab]
    module
  have rb : R b = (-4/5:ℝ) • a + (3/5:ℝ) • b := by
    simp only [R,pair,LinearMap.comp_apply,g.fixed p.ab,g.mirror_five h]
    simp only [n,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,p.ab,p.bb]
    module
  refine ⟨R,r.reach,?_⟩
  have unit' : g.dot (R b) (R b) = 1 := (r.preserves b b).trans p.bb
  rw [bearing,bearing,unit,unit,g.half_light p.bb p.aa p.bb,
    g.half_light unit' p.bb p.aa]
  simp only [rb,output,two_changes,tilt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_snd,
    map_add,map_smul,smul_eq_mul,ra,g.sym b a,p.aa,p.ab,p.bb]
  norm_num
  module

end
end Radar.Metric
