import ContinuousFrame

/-! Any two transverse tilts can be exchanged in a different dimension
by a single continuous change of the apparatus, simultaneously on all
probes. Their individual strengths may differ. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

variable {g} {e b w u v : V}

theorem from_axis {x y : V} (h : g.dot x (unit y) = 0) : g.dot x y = 0 := by
  rw [← recover y,map_smul,h,smul_zero]

theorem Triad.spare {a : V} (p : g.Triad e a b) (h : ¬g.Three) :
    ∃ w, g.dot w w = 1 ∧ g.dot w e = 0 ∧ g.dot w a = 0 ∧ g.dot w b = 0 := by
  by_contra! q
  refine h ⟨_,_,_,p.complete ?_⟩
  intro z ze za zb
  by_contra nz
  exact q (unit z) (g.dot_unit nz)
    (g.unit_normal ((g.sym _ _).trans ze)) (g.unit_normal ((g.sym _ _).trans za))
    (g.unit_normal ((g.sym _ _).trans zb))

theorem right_flip {a : V} (bb : g.dot b b = 1) (ab : g.dot a b = 0) (x : V) :
    g.mirror b (g.area a b x) = -g.area a b (g.mirror b x) := by
  rw [g.area_neg b a,map_neg,turn_over bb ((g.sym _ _).trans ab),g.area_neg b a]

theorem turn_exchange (h : ¬g.Three) (n : e ≠ 0) (eu : g.dot e u = 0)
    (ev : g.dot e v = 0) :
    ∃ f : g.Frame e, f.atTime 1 u = u ∧
      ∀ x, f.atTime 1 (g.area u v x) = -g.area u v (f.atTime 1 x) := by
  by_cases z : ∃ x, g.area u v x ≠ 0
  · let a := unit u
    let b := unit (g.residual (unit u) v)
    have p : g.Triad (unit e) a b := extract n eu ev z
    obtain ⟨w,ww,we,wa,wb⟩ := p.spare h
    have be : g.dot b e = 0 := from_axis ((g.sym _ _).trans p.eb)
    obtain ⟨f,endpt⟩ := half_turn p.bb ww be (from_axis we) wb
    refine ⟨f,?_,fun x => ?_⟩
    · rw [endpt,g.fixed (show g.dot b u = 0 from from_axis ((g.sym _ _).trans p.ab)),
        g.fixed (from_axis wa)]
    · rw [endpt,endpt,g.aligned u v x,g.aligned u v]
      change g.mirror w (g.mirror b (_ • g.area a b x)) = -(_ • g.area a b _)
      rw [map_smul,map_smul,right_flip p.bb p.ab,map_neg,g.mirror_area ww,g.fixed wa,
        g.fixed wb,smul_neg]
  · push Not at z
    exact ⟨Frame.still g e,rfl,fun x => by rw [z,z,map_zero,neg_zero]⟩

theorem other_dimensions (h : ¬g.Three) (n : e ≠ 0) (eu : g.dot e u = 0)
    (ev : g.dot e v = 0) : ∃ f : g.Frame e, ∀ s, g.Reorders (f.atTime 1) s u v := by
  obtain ⟨f,k,rev⟩ := turn_exchange h n (show g.dot e (u+v) = 0 by
    rw [map_add,eu,ev,add_zero]) ev
  refine ⟨f,fun s => g.exchange (f.iso 1) k (fun x => ?_) s⟩
  simpa only [area_sum] using rev x

end
end Radar.Metric
