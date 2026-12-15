import DeliveryChords
import Timetables

/-! The negative observation is stable at every sufficiently large
scale and every pair of ports. The margin can depend on the two
chosen events. No uniform bound across a whole row is inferred. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
    (M : Medium L P) {a : G →+ V} {N : ℕ → ℕ} {X : ℕ → G} {v : V} {t : ℝ}
namespace Medium
variable {M} {X Y : Appointment G} {x y : ℝ × V}

/-- A fixed positive fraction of the scale remains missing. -/
def TooSoon (_M : Medium L P) (N : ℕ → ℕ) (X Y : Appointment G) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ i j k,
    Delivers L k (P (X.site n) i) (P (Y.site n) j) →
      (Y.date n:ℝ) - X.date n + N n*ε < k

theorem TooSoon.denies (u : M.TooSoon N X Y) : ¬ M.Timely N X Y := by
  obtain ⟨ε,e,h⟩ := u
  intro r
  obtain ⟨n,i,j⟩ := (h.and (r ε e)).exists
  obtain ⟨k,f,l⟩ := j M.ref M.ref
  exact (i _ _ k f).not_ge l

theorem Placed.late (p : M.Placed a N X x) (q : M.Placed a N Y y)
    (sync : M.clock.gauge.Reciprocal) (comp : Comparable L P)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x) (large : Tendsto N atTop atTop)
    (bad : ¬ Radar.Future (y-x)) : M.TooSoon N X Y := by
  have t : (y-x).1 < ‖(y-x).2‖ := lt_of_not_ge bad
  let ε := (‖(y-x).2‖ - (y-x).1) / 4
  have e : 0 < ε := by unfold ε; linarith
  have eq : ‖(y-x).2‖ = (y-x).1 + 4*ε := by unfold ε; ring
  obtain ⟨r,k⟩ := comp
  obtain ⟨b,l⟩ := exists_nat_gt ((r:ℝ)/ε)
  refine ⟨ε,e,?_⟩
  filter_upwards [p.displacement q ε e,p.schedule q e,large.eventually
    (eventually_ge_atTop b)] with n pos date' date
  have slack := (div_lt_iff₀ e).mp (l.trans_le (Nat.cast_le.mpr date))
  intro i j u f
  let z := Y.site n - X.site n
  have bnd := (Nat.cast_le (α := ℝ)).mpr
    ((M.sends _ _ _).mp (k _ _ _ _ M.ref M.ref u f))
  rw [Nat.cast_add] at bnd
  have lo := M.clock.no_larger z (n := 1) (by decide)
  simp only [Travel.bill,one_smul,Nat.cast_one,div_one] at lo
  have rate : M.clock.rate z = ‖a z‖ +
      (M.clock.gauge.drift (Y.site n) - M.clock.gauge.drift (X.site n)) := by
    rw [size]
    refine (M.clock.gauge.split z).trans ?_
    exact congrArg (_ + ·) (map_sub (M.clock.gauge.offset sync) _ _)
  have d := (abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt pos)).1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),eq] at d
  have h := (abs_lt.mp date').2
  unfold stamp at h
  rw [rate] at lo
  unfold z at lo
  linarith only [slack,bnd,lo,d,h,Nat.cast_nonneg (α := ℝ) r]

theorem Placed.excluded (p : M.Placed a N X x) (q : M.Placed a N Y y)
    (sync : M.clock.gauge.Reciprocal) (comp : Comparable L P)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x) (large : Tendsto N atTop atTop)
    (all : M.AllTargets a) :
    (¬ M.Timely N X Y) ↔ M.TooSoon N X Y := by
  rw [p.signal q sync all large]
  exact ⟨p.late q sync comp size large,fun h k =>
    h.denies ((p.signal q sync all large).mpr k)⟩

end Medium
end
end Relay
