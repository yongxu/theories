import MixAppointments

/-! Earliest macroscopic readings are taken against the original
protocol tests. Two outbound and two return deliveries at the
endpoints already bound every intervening instantaneous echo. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
    (M : Medium L P) (a : G →+ V) (N : ℕ → ℕ)

namespace Medium

def Earliest (M : Medium L P) (N : ℕ → ℕ) (X : Appointment G) (R : Stations G) (t : ℝ) :=
  t ∈ R.window ∧ M.Timely N X (R.visit t) ∧
    ∀ u ∈ R.window, u < t → ¬ M.Timely N X (R.visit u)

def Reply (M : Medium L P) (N : ℕ → ℕ) (C R : Stations G) (s j : ℝ) :=
  s ∈ C.window ∧ ∃ r, M.Earliest N (C.visit s) R r ∧ M.Earliest N (R.visit r) C j

variable {M N a} {C R : Stations G} {s t u v j k : ℝ}

theorem Earliest.le {X : Appointment G} (h : M.Earliest N X R t)
    (i : u ∈ R.window) (d : M.Timely N X (R.visit u)) : t ≤ u :=
  le_of_not_gt fun m => h.2.2 u i m d

theorem Reply.below_chord (f : M.ConvexDelivery N C R)
    (b : M.ConvexDelivery N R C) (wait : M.Waits N R)
    (first : M.Reply N C R s j) (last : M.Reply N C R t k)
    {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (one : α+β = 1)
    (middle : M.Reply N C R (α*s+β*t) v) : v ≤ α*j+β*k := by
  obtain ⟨i,x,p,q⟩ := first
  obtain ⟨l,y,r,w⟩ := last
  obtain ⟨_,z,m,n⟩ := middle
  have a : α*x+β*y ∈ R.window := R.interval p.1 r.1 ha hb one
  have c : α*j+β*k ∈ C.window := C.interval q.1 w.1 ha hb one
  have early := m.le a (f i l p.1 r.1 p.2.1 r.2.1 ha hb one)
  have ready := wait m.1 a early
  exact n.le c (ready.then_send (b p.1 r.1 q.1 w.1 q.2.1 w.2.1 ha hb one))

theorem Reply.no_peak (sync : M.clock.gauge.Reciprocal) (all : M.AllTargets a)
    (large : Tendsto N atTop atTop) (left : M.AffineRow a N C) (right : M.AffineRow a N R)
    (first : M.Reply N C R s j) (middle : M.Reply N C R u v) (last : M.Reply N C R t k)
    (su : s < u) (ut : u < t) : v-u ≤ max (j-s) (k-t) := by
  let α := (t-u)/(t-s)
  let β := (u-s)/(t-s)
  have pos := sub_pos.mpr (su.trans ut)
  have f : 0 ≤ α := div_nonneg (sub_nonneg.mpr ut.le) pos.le
  have g : 0 ≤ β := div_nonneg (sub_nonneg.mpr su.le) pos.le
  have h : α+β = 1 := by unfold α β; field_simp; ring
  have x : α*s+β*t = u := by unfold α β; field_simp; ring
  have z := Reply.below_chord (left.convex sync all large right)
    (right.convex sync all large left) (right.waits sync all large) first last
    f g h (by rwa [x] : M.Reply N C R (α*s+β*t) v)
  have l := mul_le_mul_of_nonneg_left (le_max_left (j-s) (k-t)) f
  have r := mul_le_mul_of_nonneg_left (le_max_right (j-s) (k-t)) g
  have m := congrArg (fun x => x * max (j-s) (k-t)) h
  dsimp only at m
  linarith only [x,z,l,r,m]

end Medium
end
end Relay
