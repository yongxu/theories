import Mathlib.Analysis.Convex.Basic
import Appointments

/-! Actual station labels and integer dates approximate any intended
event in the span. The placements are chosen per event. This does
not assert the existence of an apparatus following them unaided. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
    (M : Medium L P) (a : G →+ V) (N : ℕ → ℕ)
open Radar

namespace Medium

theorem place (large : Tendsto N atTop atTop) (full : Submodule.span ℝ (range a) = ⊤)
    (x : ℝ × V) : ∃ X, M.Placed a N X x := by
  obtain ⟨C,_,h⟩ := tracks a full x.2
  choose y p using fun n => h (N n)
  let date := fun n => (N n:ℝ)*x.1 + M.clock.gauge.drift (y n)
  let X : Appointment G := ⟨y,fun n => ⌊date n⌋⟩
  refine ⟨X,?_,?_⟩
  · intro ε e
    obtain ⟨b,q⟩ := exists_nat_gt (C/ε)
    filter_upwards [large.eventually (eventually_ge_atTop b)] with n m
    exact (p n).trans_lt ((div_lt_iff₀ e).mp (q.trans_le (Nat.cast_le.mpr m)))
  · intro ε e
    obtain ⟨b,q⟩ := exists_nat_gt (1/ε)
    filter_upwards [large.eventually (eventually_ge_atTop b)] with n m
    apply lt_trans _ ((div_lt_iff₀ e).mp (q.trans_le (Nat.cast_le.mpr m)))
    have v : M.stamp X n - (N n:ℝ)*x.1 = (⌊date n⌋:ℝ) - date n := by
      unfold stamp X date
      dsimp only
      ring
    rw [v,abs_lt]
    constructor <;> linarith [Int.floor_le (date n),Int.lt_floor_add_one (date n)]

variable {M N}

theorem Timely.then_send {X Y Z : Appointment G}
    (p : M.Timely N X Y) (q : M.Timely N Y Z) : M.Timely N X Z := by
  intro ε e
  filter_upwards [p (ε/2) (half_pos e),q (ε/2) (half_pos e)] with n i j
  intro r s
  obtain ⟨k,u,d⟩ := i r M.ref
  obtain ⟨l,v,f⟩ := j M.ref s
  exact ⟨k+l,u.serial v,by rw [Nat.cast_add]; linarith⟩

end Medium

structure Stations (G : Type*) where
  window : Set ℝ
  interval : Convex ℝ window
  visit : ℝ → Appointment G

namespace Medium
variable {a}

/-- A statement about the limiting positions and timestamps of
a row of appointments. No metric or clock normalization occurs. -/
def AffineRow (M : Medium L P) (a : G →+ V) (N : ℕ → ℕ) (C : Stations G) :=
  ∃ o v : ℝ × V, Future v ∧ ∀ r ∈ C.window, M.Placed a N (C.visit r) (o+r • v)

theorem row_exists (M : Medium L P) {N : ℕ → ℕ} (large : Tendsto N atTop atTop)
    (full : Submodule.span ℝ (range a) = ⊤)
    (o v : ℝ × V) (f : Future v) :
    ∃ C, M.AffineRow a N C ∧ C.window = univ ∧
      ∀ s, M.Placed a N (C.visit s) (o+s • v) := by
  choose X k using fun s : ℝ => M.place a N large full (o+s • v)
  exact ⟨⟨univ,convex_univ,X⟩,⟨o,v,f,fun s _ => k s⟩,rfl,k⟩

end Medium
end
end Relay
