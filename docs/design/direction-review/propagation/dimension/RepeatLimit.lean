import RepeatedDates

/-! For either test, a single success recurs at every sufficiently
large multiplier. A failure is a statement about all multipliers. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

theorem repeat_limit {f : ℕ → ℝ} {b t : ℝ} {p : ℕ → Prop}
    (eq : ∀ m, p m ↔ f m < m*t)
    (lo : ∀ m : ℕ, 0 < m → b ≤ f m / m)
    (tend : Tendsto (fun m : ℕ => f m / m) atTop (𝓝 b)) :
    ((∃ m : ℕ, 0 < m ∧ p m) ↔ b < t) ∧
    (b < t → ∀ᶠ m in atTop, p m) := by
  have d (h : b < t) : ∀ᶠ m in atTop, p m := by
    filter_upwards [eventually_gt_atTop (0:ℕ),tend.eventually (gt_mem_nhds h)] with m i k
    exact (eq m).mpr ((div_lt_iff₀' (Nat.cast_pos.mpr i)).mp k)
  refine ⟨⟨?_,fun h => ((eventually_gt_atTop (0:ℕ)).and (d h)).exists⟩,d⟩
  rintro ⟨m,i,q⟩
  exact (lo m i).trans_lt ((div_lt_iff₀' (Nat.cast_pos.mpr i)).mpr ((eq _).mp q))

theorem forward_cost (X Y : ℤ × G) :
    (M.DirectTest X Y ↔ M.clock.rate (Y.2-X.2) < (Y.1:ℝ)-X.1) ∧
    (M.DirectTest X Y → ∀ᶠ m in atTop, M.SendsBefore X Y m) := by
  have r := repeat_limit (M.send_bill X Y)
    (fun _ p => M.clock.no_larger _ p) (M.clock.limit _)
  exact ⟨r.1,r.2 ∘ r.1.mp⟩

theorem round_cost (X Y : ℤ × G) :
    (M.RoundTest X Y ↔ M.clock.gauge.radar.time (Y.2-X.2) < (Y.1:ℝ)-X.1) ∧
    (M.RoundTest X Y → ∀ᶠ m in atTop, M.ReturnsBefore X Y m) := by
  let z := Y.2-X.2
  let f (m) := M.clock.bill z m + M.clock.bill (-z) m
  let b := M.clock.rate z + M.clock.rate (-z)
  have u : Tendsto (fun m : ℕ => f m / m) atTop (𝓝 b) := by
    simp only [f,add_div]
    exact (M.clock.limit _).add (M.clock.limit _)
  have r := repeat_limit (f := f) (M.return_bill X Y)
    (fun _ p => by
      simp only [f,add_div]
      exact add_le_add (M.clock.no_larger z p) (M.clock.no_larger (-z) p)) u
  change (M.RoundTest X Y ↔ b/2 < (Y.1:ℝ)-X.1) ∧ _
  rw [div_lt_iff₀' zero_lt_two]
  exact ⟨r.1,r.2 ∘ r.1.mp⟩

end
end Relay.Medium
