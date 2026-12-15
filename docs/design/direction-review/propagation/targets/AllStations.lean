import SlowNear

/-! The final correction to a prescribed target is negligible
precisely when all changes at vanishing scaled distance are
negligible. No restriction on the shape of the unit ball. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
    (M : Medium L P) {a : G →+ V} {N : ℕ → ℕ} {X : ℕ → G} {v : V} {t : ℝ}

namespace Travel
variable (D : Travel G)

omit [NormedSpace ℝ V] in
theorem excess (size : ∀ x, ‖a x‖ = D.gauge.radar.time x)
    (sync : D.gauge.Reciprocal) {C : ℝ}
    (bound : ∀ x, (D.ticks x:ℝ) ≤ C*(1+‖a x‖)) (x y : G) :
    (D.ticks x:ℝ) - D.gauge.drift x ≤
      (D.ticks y:ℝ) - D.gauge.drift y + C + (C+1)*‖a x-a y‖ := by
  have q := (Nat.cast_le (α := ℝ)).mpr (D.join (x-y) y)
  rw [sub_add_cancel,Nat.cast_add] at q
  have d : D.gauge.drift x - D.gauge.drift y = D.gauge.drift (x-y) :=
    (map_sub (D.gauge.offset sync) _ _).symm
  rw [← map_sub]
  linarith only [q,d,(abs_le.mp (D.drift_size size (x-y))).1,bound (x-y)]

theorem controlled_pays (size : ∀ x, ‖a x‖ = D.gauge.radar.time x)
    (sync : D.gauge.Reciprocal) (full : Submodule.span ℝ (range a) = ⊤)
    (control : D.Controlled a) (large : Tendsto N atTop atTop)
    (pos : Near a N X v) (h : ‖v‖ ≤ t) : D.Pays N X t := by
  obtain ⟨C,c,u⟩ := control
  intro ε e
  let δ := ε/(2*C+4)
  have den : 0 < 2*C+4 := by positivity
  have q : 0 < δ := div_pos e den
  have eq : ε = δ*(2*C+4) := (div_mul_cancel₀ _ den.ne').symm
  obtain ⟨b,d⟩ := exists_nat_gt (C/δ)
  filter_upwards [pos δ q,large.eventually (D.every_scale a sync full size h 0 q),
    large.eventually (eventually_ge_atTop b)] with n i w p
  obtain ⟨y,j,m⟩ := w
  rw [Nat.cast_zero,add_zero] at m
  have slack := (div_lt_iff₀ q).mp (d.trans_le (Nat.cast_le.mpr p))
  have close : ‖a (X n)-a y‖ ≤ 2*(N n:ℝ)*δ := by
    have le := norm_sub_le (a (X n) - (N n:ℝ) • v) (a y - (N n:ℝ) • v)
    rw [sub_sub_sub_cancel_right] at le
    linarith only [le,i,j]
  rw [eq]
  linarith only [slack,m,D.excess size sync u (X n) y,
    mul_le_mul_of_nonneg_left close (show 0 ≤ C+1 by positivity)]

end Travel

namespace Medium
variable {M}

theorem targets_iff (comp : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (full : Submodule.span ℝ (range a) = ⊤) (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x) :
    M.AllTargets a ↔ M.clock.Controlled a := by
  refine ⟨fun h => h.nearby.bound size,?_⟩
  intro c N large X v atSite t
  constructor
  · intro h
    apply (M.clock.region sync a full size _ _).mp
    apply (M.common_region comp a _ _).mp
    intro r ε e
    obtain ⟨n,⟨i,j⟩,m⟩ :=
      (((atSite ε e).and (h ε e)).and (large.eventually (eventually_gt_atTop r))).exists
    exact ⟨N n,X n,m,i,j⟩
  · intro h
    exact (pay_iff comp sync large).mpr (M.clock.controlled_pays size sync full c large atSite h)

theorem nearby_iff (comp : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (full : Submodule.span ℝ (range a) = ⊤) (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x) :
    M.Nearby a ↔ M.AllTargets a :=
  ⟨fun h => (targets_iff comp sync full size).mpr (h.bound size),AllTargets.nearby⟩

end Medium
end
end Relay
