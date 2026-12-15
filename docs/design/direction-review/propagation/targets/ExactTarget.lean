import EveryScale

/-! Do we really reach a specified moving station? The target at
each scale is fixed before choosing a protocol. Scales need not
increase at a prescribed speed. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]

def Near (a : G →+ V) (N : ℕ → ℕ) (X : ℕ → G) (v : V) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖a (X n) - (N n:ℝ) • v‖ < N n * ε

namespace Travel
variable (D : Travel G)

def Controlled (a : G →+ V) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (D.ticks x:ℝ) ≤ C*(1+‖a x‖)

def Pays (N : ℕ → ℕ) (X : ℕ → G) (t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (D.ticks (X n):ℝ) - D.gauge.drift (X n) ≤ N n * (t+ε)

omit [NormedSpace ℝ V] in
theorem drift_size {a : G →+ V} (size : ∀ x, ‖a x‖ = D.gauge.radar.time x) (x : G) :
    |D.gauge.drift x| ≤ ‖a x‖ := by
  rw [size,abs_le,Gauge.drift,Gauge.radar]
  constructor <;> linarith [D.gauge.pos x,D.gauge.pos (-x)]

end Travel

variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
    (M : Medium L P) {a : G →+ V} {N : ℕ → ℕ} {X : ℕ → G} {v : V} {t : ℝ}

namespace Medium

def Exact (N : ℕ → ℕ) (X : ℕ → G) (t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y i j,
    ∃ k, Delivers L k (P y i) (P (y+X n) j) ∧
      (k:ℝ) - (M.clock.gauge.drift (y+X n) - M.clock.gauge.drift y) ≤ N n * (t+ε)

def AllTargets (a : G →+ V) :=
  ∀ N, Tendsto N atTop atTop →
    ∀ X v, Near a N X v → ∀ t, M.Exact N X t ↔ ‖v‖ ≤ t

def Nearby (a : G →+ V) :=
  ∀ N, Tendsto N atTop atTop → ∀ X, Near a N X 0 → M.Exact N X 0

variable {M}

theorem Exact.pays (h : M.Exact N X t) : M.clock.Pays N X t := by
  intro ε e
  filter_upwards [h ε e] with n i
  obtain ⟨k,j,l⟩ := i 0 M.ref M.ref
  rw [zero_add] at j l
  have m := (Nat.cast_le (α := ℝ)).mpr ((duration_le (M.reach (X n))).mpr j)
  have z : M.clock.gauge.drift 0 = 0 := by simp [Gauge.drift]
  rw [z,sub_zero] at l
  exact (sub_le_sub_right m _).trans l

theorem pay_iff (comp : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (large : Tendsto N atTop atTop) : M.Exact N X t ↔ M.clock.Pays N X t := by
  refine ⟨Exact.pays,?_⟩
  intro h ε e
  obtain ⟨r,q⟩ := comp
  obtain ⟨b,d⟩ := exists_nat_gt ((r:ℝ)/(ε/2))
  filter_upwards [h (ε/2) (half_pos e),large.eventually (eventually_ge_atTop b)]
    with n i p
  have spare := (div_lt_iff₀ (half_pos e)).mp (d.trans_le (Nat.cast_le.mpr p))
  intro y a j
  have u := M.translate (fastest (M.reach (X n))) y
  rw [add_zero] at u
  refine ⟨M.clock.ticks (X n)+r,q _ _ _ _ _ _ _ u,?_⟩
  rw [Nat.cast_add,M.clock.gauge.reciprocal_iff.mp sync,add_sub_cancel_left]
  linarith

end Medium
end
end Relay
