import AllStations

/-! Appointments specify actual sites and integer clock readings at
each scale. Timely delivery compares the protocol length directly
with the two raw timestamps, before any clock correction. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Appointment (G : Type*) where
  site : ℕ → G
  date : ℕ → ℤ

variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
    (M : Medium L P) (a : G →+ V) (N : ℕ → ℕ)

namespace Medium

def stamp (X : Appointment G) (i : ℕ) :=
  (X.date i:ℝ) - M.clock.gauge.drift (X.site i)

def Placed (X : Appointment G) (x : ℝ × V) :=
  Near a N X.site x.2 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    |M.stamp X n - (N n:ℝ)*x.1| < N n*ε

def Timely (_M : Medium L P) (N : ℕ → ℕ) (X Y : Appointment G) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
  ∀ i j, ∃ k, Delivers L k (P (X.site n) i) (P (Y.site n) j) ∧
    (k:ℝ) ≤ (Y.date n:ℝ) - X.date n + N n*ε

variable {M a N} {X Y : Appointment G} {x y : ℝ × V}
    (u : M.Placed a N X x) (v : M.Placed a N Y y)

include u v

theorem Placed.displacement : Near a N (fun n => Y.site n-X.site n) (y-x).2 := by
  intro ε e
  filter_upwards [u.1 (ε/2) (half_pos e),v.1 (ε/2) (half_pos e)] with n i j
  have h := norm_sub_le (a (Y.site n) - (N n:ℝ) • y.2) (a (X.site n) - (N n:ℝ) • x.2)
  rw [sub_sub_sub_comm,← smul_sub,← map_sub] at h
  change ‖a (Y.site n-X.site n) - (N n:ℝ) • (y.2-x.2)‖ < _
  linarith

theorem Placed.schedule {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, |M.stamp Y n - M.stamp X n - (N n:ℝ)*(y-x).1| < N n*ε := by
  filter_upwards [u.2 (ε/2) (half_pos e),v.2 (ε/2) (half_pos e)] with n i j
  rw [abs_lt] at i j
  rw [abs_lt]
  change _ < _ - (N n:ℝ)*(y.1-x.1) ∧ _ - (N n:ℝ)*(y.1-x.1) < _
  constructor <;> linarith

theorem Placed.timing (sync : M.clock.gauge.Reciprocal) :
    M.Timely N X Y ↔ M.Exact N (fun i => Y.site i-X.site i) (y-x).1 := by
  have shift (n : ℕ) (z : G) :
      M.clock.gauge.drift (z+(Y.site n-X.site n)) - M.clock.gauge.drift z =
      M.clock.gauge.drift (Y.site n) - M.clock.gauge.drift (X.site n) := by
    rw [M.clock.gauge.reciprocal_iff.mp sync,add_sub_cancel_left]
    exact map_sub (M.clock.gauge.offset sync) _ _
  constructor
  · intro h ε e
    filter_upwards [h (ε/2) (half_pos e),u.schedule v (half_pos e)] with n b r
    intro z i j
    obtain ⟨k,p,d⟩ := b i j
    have q := M.translate p (z-X.site n)
    rw [sub_add_cancel,show z-X.site n+Y.site n=z+(Y.site n-X.site n) by abel] at q
    refine ⟨k,q,?_⟩
    rw [shift]
    rw [abs_lt] at r
    unfold stamp at r
    linarith only [r.2,d]
  · intro h ε e
    filter_upwards [h (ε/2) (half_pos e),u.schedule v (half_pos e)] with n b r
    intro i j
    obtain ⟨k,p,d⟩ := b (X.site n) i j
    rw [add_sub_cancel] at p d
    rw [abs_lt] at r
    unfold stamp at r
    exact ⟨k,p,by linarith only [r.1,d]⟩

theorem Placed.signal (sync : M.clock.gauge.Reciprocal) (all : M.AllTargets a)
    (large : Tendsto N atTop atTop) : M.Timely N X Y ↔ Radar.Future (y-x) :=
  (u.timing v sync).trans (all N large _ _ (u.displacement v) _)

end Medium
end
end Relay
