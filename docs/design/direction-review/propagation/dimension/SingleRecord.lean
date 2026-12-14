import OneProbe
import Calibrated

/-! One future null input, two calibrated transverse changes of frame,
one final spatial reading. Every trial uses the same reorientation on
the input and the output. Neither the number of dimensions nor a
chosen orientation is part of the test. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)


def output (u v x : V) := (g.change u (g.change v (1,x))).2

def ReadsOrder := ∃ e u v x : V,
  g.dot e e = 1 ∧ g.dot x x = 1 ∧ g.dot e x = 0 ∧
  g.dot e u = 0 ∧ g.dot e v = 0 ∧ g.dot u u < 1 ∧ g.dot v v < 1 ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ f : g.Frame e,
    δ ≤ ‖f.atTime 1 (g.output u v x) - g.output v u (f.atTime 1 x)‖

variable {g} {e a b : V}

theorem Basis3.calibrated_gap (p : g.Basis3 e a b) (f : g.Frame e) :
    4/9 ≤ ‖f.atTime 1 (g.output ((1/2:ℝ) • a) ((1/2:ℝ) • b) b) -
      g.output ((1/2:ℝ) • b) ((1/2:ℝ) • a) (f.atTime 1 b)‖ := by
  simp only [output,two_changes,Prod.smul_snd,map_smul,p.aa,p.bb,← smul_sub,norm_smul,
    Real.norm_eq_abs]
  norm_num
  linarith [p.single_gap f]

theorem reads_order (h : g.Three) : g.ReadsOrder := by
  obtain ⟨e,a,b,p⟩ := h
  refine ⟨e,(1/2:ℝ) • a,(1/2:ℝ) • b,b,p.ee,p.bb,p.eb,?_,?_,?_,?_,4/9,by norm_num,
    p.calibrated_gap⟩
  all_goals norm_num [map_smul,p.ea,p.eb,p.aa,p.bb]

/-- In every other dimension one path works simultaneously on *all*
inputs, for the full spacetime map. -/
theorem erased (h : ¬g.Three) {u v : V} (ne : e ≠ 0) (eu : g.dot e u = 0)
    (ev : g.dot e v = 0) : ∃ f : g.Frame e, ∀ z,
    lift (f.atTime 1) (g.change u (g.change v z)) =
      g.change v (g.change u (lift (f.atTime 1) z)) := by
  obtain ⟨f,d⟩ := other_dimensions h ne eu ev
  exact ⟨f,g.exchange_changes (d 1)⟩

theorem single_iff : g.ReadsOrder ↔ g.Three := by
  refine ⟨?_,reads_order⟩
  rintro ⟨e,u,v,x,ee,_,_,eu,ev,_,_,δ,pos,gap⟩
  by_contra no
  have ne : e ≠ 0 := by intro he; simp [he] at ee
  obtain ⟨f,k⟩ := erased no ne eu ev
  have z : f.atTime 1 (g.output u v x) = g.output v u (f.atTime 1 x) :=
    congrArg Prod.snd (k (1,x))
  have b := gap f
  rw [z,sub_self,norm_zero] at b
  exact pos.not_ge b

end
end Radar.Metric
