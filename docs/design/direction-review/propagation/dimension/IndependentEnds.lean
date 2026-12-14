import Transport
import LengthMatters

/-! Even infinitely many probes cannot resolve the order if the two
ends have independent, unrecorded, but fixed reference settings. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)


theorem free_ends {e u v : V} (ne : e ≠ 0) (eu : g.dot e u = 0)
    (ev : g.dot e v = 0) (uu : g.dot u u < 1) (vv : g.dot v v < 1) :
    ∃ P Q, g.Reach e P ∧ g.Reach e Q ∧ ∀ z : ℝ × V,
      lift Q (g.compose u v z) = g.compose v u (lift P z) := by
  rcases g.exchange_options ne eu ev with r|⟨a,b,aa,bb,ab,ae,be,r⟩
  · exact ⟨_,_,Turn.still.reach,Turn.still.reach,g.exchange_changes r⟩
  · have h := g.exchange_changes r
    obtain ⟨x,xx,xe,zero⟩ := g.spatial_probe aa bb ab ae be u v
    let y := (g.compose u v (0,x)).2
    have liftX : g.compose u v (0,x) = (0,y) := Prod.ext zero rfl
    have yy := g.diagonal uu vv (0,x)
    rw [liftX,lorentz,lorentz,xx] at yy
    have same : g.compose u v (0,e) = (0,e) := by rw [compose,g.stays vv ev,g.stays uu eu]
    have ye := g.cross uu vv (0,x) (0,e)
    rw [same,liftX,lorentz,lorentz,xe] at ye
    have yn : g.dot y y = 1 := by simpa using yy
    have orth : g.dot y e = 0 := by simpa using ye
    refine ⟨_,_,(pair_turn xx bb xe be).reach,(pair_turn yn bb orth be).reach,fun z => ?_⟩
    change lift (g.mirror b) (lift (g.mirror y) (g.compose u v z)) =
      g.compose v u (lift (g.mirror b) (lift (g.mirror x) z))
    rw [← g.carry_mirror uu vv liftX]
    exact h _

theorem frame_witness {e : V} {R : V →ₗ[ℝ] V} (h : g.Reach e R) :
    ∃ f : g.Frame e, f.atTime 1 = R := by
  obtain ⟨f,_,_,_,rfl⟩ := h
  exact ⟨f,rfl⟩

end
end Radar.Metric
