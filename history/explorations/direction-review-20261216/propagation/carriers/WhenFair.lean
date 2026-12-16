import FairExposure

/-! The unbiased additive exposure exists exactly when
the asymptotic drift can be removed by clock offsets. It assigns
a positive cost to a unit wait. Counting packets is different. -/
namespace Relay.Travel
noncomputable section
open Set Filter Topology Radar Radar.Carrier
variable {G H V : Type*} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Travel G} {a : G →+ V} {x y : G} {k l : ℕ}

theorem Fair.reciprocal {w : ℕ → G → ℝ} (b : D.Fair w) : D.gauge.Reciprocal := by
  have u (z : G) : D.gauge.drift z = -b.serial.offset z := by
    have e := b.measured (x := z) le_rfl
    rw [b.serial.formula (x := z) le_rfl,b.rest,nsmul_eq_mul,mul_one,exposure] at e
    linarith only [e]
  rw [D.gauge.reciprocal_iff]
  intro x y
  rw [u,u,u,map_add,neg_add]

theorem fair_iff (D : Travel G) : (∃ w, D.Fair w) ↔ D.gauge.Reciprocal :=
  ⟨fun ⟨_,b⟩ => b.reciprocal,fun p => ⟨_,D.exposure_fair p⟩⟩

theorem not_per_packet (D : Travel G) : ¬ D.Joins (fun _ _ => (1:ℝ)) := by
  intro h
  have p := h.wait 2
  norm_num at p

end
end Relay.Travel
