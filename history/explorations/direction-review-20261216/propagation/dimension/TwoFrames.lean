import TurnPaths
import Bearing

/-! Which calibration readings survive if handedness is unavailable? -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)


theorem mirror_point {a b e : V} (aa : g.dot a a = 1) (bb : g.dot b b = 1)
    (ab : g.dot a b = 0) (ae : g.dot a e = 0) (be : g.dot b e = 0) (x : V) :
    ∃ P, g.Reach e P ∧ P x = g.mirror b x := by
  by_cases off : g.dot b x = 0
  · exact ⟨_,(Turn.still (g := g) (e := e)).reach,(g.fixed off).symm⟩
  let z := g.area a b x
  have nz : z ≠ 0 := by
    intro h
    have t := congrArg (fun y => g.dot a y) h
    simp [z,area,aa,ab,off] at t
  have ze : g.dot z e = 0 := by simp [z,area,ae,be]
  have zx : g.dot z x = 0 := by
    simp only [z,area,map_sub,map_smul,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
    ring
  have r := (pair_turn (g.dot_unit nz) bb (g.unit_normal ze) be).reach
  exact ⟨_,r,congrArg (g.mirror b) (g.fixed (g.unit_normal zx))⟩

theorem exchange_options {e u v : V} (ne : e ≠ 0) (eu : g.dot e u = 0)
    (ev : g.dot e v = 0) :
    g.Reorders LinearMap.id 1 u v ∨
    ∃ a b, g.dot a a = 1 ∧ g.dot b b = 1 ∧ g.dot a b = 0 ∧ g.dot a e = 0 ∧
      g.dot b e = 0 ∧ g.Reorders (g.mirror b) 1 u v := by
  by_cases d : ∃ x, g.area (u+v) v x ≠ 0
  · let a := unit (u+v)
    let b := unit (g.residual (unit (u+v)) v)
    have p : g.Triad (unit e) a b := extract ne (by rw [map_add,eu,ev,add_zero]) ev d
    have ae : g.dot a e = 0 := from_axis ((g.sym _ _).trans p.ea)
    have be : g.dot b e = 0 := from_axis ((g.sym _ _).trans p.eb)
    have fix : g.mirror b (u+v) = u+v := g.fixed (from_axis ((g.sym _ _).trans p.ab))
    have flip (x : V) : g.mirror b (g.area u v x) = -g.area u v (g.mirror b x) := by
      rw [← area_sum,← g.area_sum u v (g.mirror b x),g.aligned (u+v) v x,g.aligned (u+v) v]
      change g.mirror b (_ • g.area a b x) = -(_ • g.area a b _)
      rw [map_smul,right_flip p.bb p.ab,smul_neg]
    exact .inr ⟨a,b,p.aa,p.bb,p.ab,ae,be,g.exchange (g.isometry p.bb) fix flip 1⟩
  · push Not at d
    have blank (x : V) : g.area u v x = 0 := (g.area_sum u v x).symm.trans (d x)
    exact .inl (g.exchange (fun _ _ => rfl) rfl (fun x => by simp [blank]) 1)

/-- With the same receiver frame, even timing, length and the unsigned
angle between input and output together do not resolve a single probe. -/
theorem unsigned {e u v : V} (ne : e ≠ 0) (eu : g.dot e u = 0)
    (ev : g.dot e v = 0) (z : ℝ × V) : ∃ P, g.Reach e P ∧
    let y := g.change u (g.change v z)
    let w := g.change v (g.change u (lift P z))
    y.1 = w.1 ∧ ‖y.2‖ = ‖w.2‖ ∧ g.dot z.2 y.2 = g.dot (P z.2) w.2 := by
  rcases g.exchange_options ne eu ev with r|⟨a,b,aa,bb,ab,ae,be,r⟩
  · refine ⟨_,Turn.still.reach,?_⟩
    have d := g.exchange_changes r z
    rw [← d]
    exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨P,m,k⟩ := g.mirror_point aa bb ab ae be z.2
    refine ⟨P,m,?_⟩
    have eq : lift P z = lift (g.mirror b) z := by rw [lift,lift,k]
    rw [eq,← g.exchange_changes r,k]
    dsimp only [lift]
    refine ⟨rfl,?_,(g.isometry bb _ _).symm⟩
    have len (x : V) : ‖x‖ = ‖g.mirror b x‖ := by
      have t := g.isometry bb x x
      rw [g.square,g.square] at t
      nlinarith [norm_nonneg x,norm_nonneg (g.mirror b x)]
    exact len _

end
end Radar.Metric
