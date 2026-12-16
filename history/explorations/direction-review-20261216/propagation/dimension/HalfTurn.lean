import Reversal

/-! Halving and reversing a physical turn, without postulating any
coordinates. The same two half turns that cancel in one history can
add up to the prescribed turn in another. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)


theorem mirror_comm {u v : V} (h : g.dot u v = 0) (x : V) :
    g.mirror u (g.mirror v x) = g.mirror v (g.mirror u x) := by
  simp only [mirror_apply,map_sub,map_smul,g.sym v u,h]
  module

theorem mirror_neg (u x : V) : g.mirror (-u) x = g.mirror u x := by
  simp only [mirror_apply,map_neg,LinearMap.neg_apply]
  module

theorem mirror_transport {a : V} (aa : g.dot a a = 1) (b x : V) :
    g.mirror a (g.mirror b x) = g.mirror (g.mirror a b) (g.mirror a x) := by
  rw [g.mirror_apply b x,map_sub,map_smul,g.mirror_apply (g.mirror a b),g.isometry aa]

def pair (u v : V) := (g.mirror v).comp (g.mirror u)

variable {g} {e u v : V}

theorem pair_turn (uu : g.dot u u = 1) (vv : g.dot v v = 1)
    (ue : g.dot u e = 0) (ve : g.dot v e = 0) : g.Turn e (g.pair u v) :=
  .pair .still _ _ uu vv ue ve

theorem bisects (uu : g.dot u u = 1) (vv : g.dot v v = 1) (nz : u+v ≠ 0) :
    g.mirror (unit (u+v)) u = -v := by
  have length : 2 * g.dot (u+v) u = ‖u+v‖^2 := by
    rw [← g.square]
    simp only [map_add,LinearMap.add_apply,uu,vv,g.sym v u]
    ring
  have k : 2 * (‖u+v‖⁻¹ * g.dot (u+v) u) * ‖u+v‖⁻¹ = 1 := by
    have pos := norm_ne_zero_iff.mpr nz
    field_simp
    linarith
  rw [mirror_apply,unit,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_smul,k,one_smul]
  abel

theorem halves (uu : g.dot u u = 1) (vv : g.dot v v = 1) (nz : u+v ≠ 0) (x : V) :
    let m := g.mirror (unit (u+v))
    m (g.mirror u (m (g.mirror u x))) = g.mirror v (g.mirror u x) := by
  dsimp only
  rw [g.mirror_transport (g.dot_unit nz) u,bisects uu vv nz,g.mirror_neg,g.twice (g.dot_unit nz)]

theorem spare_normal (h : ¬g.Three) (ne : e ≠ 0)
    (ue : g.dot u e = 0) (ve : g.dot v e = 0) (z : ∃ x, g.area u v x ≠ 0) :
    ∃ w, g.dot w w = 1 ∧ g.dot w e = 0 ∧ g.dot w u = 0 ∧ g.dot w v = 0 := by
  have p := extract ne ((g.sym _ _).trans ue) ((g.sym _ _).trans ve) z
  obtain ⟨w,ww,we,wu,wv⟩ := p.spare h
  refine ⟨w,ww,from_axis we,from_axis wu,?_⟩
  have a := from_axis wv
  rwa [residual,map_sub,map_smul,wu,smul_zero,sub_zero] at a

theorem trivial_pair (uu : g.dot u u = 1) (vv : g.dot v v = 1)
    (z : ∀ x, g.area u v x = 0) (x : V) : g.mirror v (g.mirror u x) = x := by
  have eq := z v
  rw [area,vv,one_smul,sub_eq_zero] at eq
  let c := g.dot u v
  have cc : c * c = 1 := by
    have t : g.dot (c • v) (c • v) = 1 := by rw [← show u = c • v from eq,uu]
    simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul,vv,mul_one] using t
  have a : g.mirror u x = g.mirror v x := by
    rw [show u = c • v from eq,mirror_apply,mirror_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,smul_smul]
    rw [show (2*(c*g.dot v x))*c = 2*g.dot v x by
      rw [show (2*(c*g.dot v x))*c = (c*c)*(2*g.dot v x) from by ring,cc,one_mul]]
  rw [a,g.twice vv]

end
end Radar.Metric
