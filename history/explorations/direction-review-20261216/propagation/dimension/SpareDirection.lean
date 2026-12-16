import OrderRecord

/-! A spare direction makes one orientation reversal in the probed
plane into an allowed turn. Without two independent transverse inputs
there was no order record in the first place. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

structure Triad (e a b : V) : Prop where
  ee : g.dot e e = 1
  aa : g.dot a a = 1
  bb : g.dot b b = 1
  ea : g.dot e a = 0
  eb : g.dot e b = 0
  ab : g.dot a b = 0

structure Basis3 (e a b : V) : Prop extends g.Triad e a b where
  covers : ∀ x, x = g.dot e x • e + g.dot a x • a + g.dot b x • b

def Three := ∃ e a b, g.Basis3 e a b

variable {g} {e a b u v : V}

theorem Triad.complete (p : g.Triad e a b)
    (no : ∀ w, g.dot e w = 0 → g.dot a w = 0 → g.dot b w = 0 → w = 0) :
    g.Basis3 e a b := by
  refine ⟨p,fun x => sub_eq_zero.mp (no _ ?_ ?_ ?_)⟩
  · simp [map_add,p.ee,p.ea,p.eb]
  · simp [map_add,p.aa,g.sym a e,p.ea,p.ab]
  · simp [map_add,p.bb,g.sym b e,g.sym b a,p.eb,p.ab]

/-- Reflection in the first direction alone negates this area. -/
theorem turn_over (p : g.dot a a = 1) (q : g.dot a b = 0) (x : V) :
    g.mirror a (g.area a b x) = -g.area a b (g.mirror a x) := by
  rw [g.mirror_area p,g.reversed p,g.fixed q]
  simp only [area,map_neg,LinearMap.neg_apply]
  module

theorem spares (p : g.dot a a = 1) (q : g.dot a b = 0)
    {w : V} (ww : g.dot w w = 1) (wa : g.dot w a = 0) (wb : g.dot w b = 0) (x : V) :
    g.mirror w (g.mirror a (g.area a b x)) =
      -g.area a b (g.mirror w (g.mirror a x)) := by
  rw [turn_over p q,map_neg,g.mirror_area ww,g.fixed wa,g.fixed wb]

/-- Any two independent transverse probes determine a candidate triad.
The record itself tells us that they were independent. -/
theorem extract (ne : e ≠ 0) (hu : g.dot e u = 0) (hv : g.dot e v = 0)
    (h : ∃ x, g.area u v x ≠ 0) :
    g.Triad (unit e) (unit u) (unit (g.residual (unit u) v)) := by
  obtain ⟨x,d⟩ := h
  rw [aligned] at d
  have nu : u ≠ 0 := by
    intro eq
    exact d (by rw [eq,norm_zero,zero_mul,zero_smul])
  have nw : g.residual (unit u) v ≠ 0 := by
    intro eq
    exact d (by rw [eq,norm_zero,mul_zero,zero_smul])
  have a := g.dot_unit nu
  refine ⟨g.dot_unit ne,a,g.dot_unit nw,g.unit_right (g.unit_normal hu),?_,
    g.unit_right (g.ortho a _)⟩
  apply g.unit_right
  apply g.unit_normal
  rw [residual,map_sub,map_smul,hv,g.unit_right hu,smul_zero,sub_zero]

theorem forces_three (h : g.Survives) : g.Three := by
  obtain ⟨e,u,v,s,ne,hu,hv,_,_,d⟩ := h
  have p := extract ne hu hv (g.some_area d)
  let a := unit u
  let b := unit (g.residual (unit u) v)
  refine ⟨unit e,a,b,p.complete ?_⟩
  intro w we wa wb
  apply Classical.byContradiction
  intro nw
  have ew : g.dot (unit w) e = 0 := by
    have z : g.dot w (unit e) = 0 := (g.sym _ _).trans we
    have m := g.unit_normal z
    rw [← recover e,map_smul,m,smul_zero]
  have ae : g.dot a e = 0 := g.unit_normal ((g.sym _ _).trans hu)
  have m := g.dot_unit nw
  have t : g.Turn e ((g.mirror (unit w)).comp ((g.mirror a).comp LinearMap.id)) :=
    .pair .still _ _ p.aa m ae ew
  have s1 : g.dot (unit w) a = 0 := g.unit_normal ((g.sym _ _).trans wa)
  have s2 : g.dot (unit w) b = 0 := g.unit_normal ((g.sym _ _).trans wb)
  apply d
  refine ⟨_,t,fun x => ?_⟩
  simp only [LinearMap.comp_apply,LinearMap.id_apply]
  rw [g.swap s u v,g.residue,g.residue,g.aligned u v x,g.aligned u v]
  unfold a
  simp only [map_smul,spares p.aa p.ab m s1 s2,smul_neg]

end
end Radar.Metric
