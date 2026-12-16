import IntegerDates
import Mathlib.Tactic.Module

/-! Stable delivery between two affine rows is jointly convex in
the two displayed times. This uses neither boosts nor a dimension
assumption. -/
namespace Relay
noncomputable section
open Filter Topology Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
    (M : Medium L P) (a : G →+ V) (N : ℕ → ℕ)
open Radar
namespace Medium
variable {M N a} {C R : Stations G} {s t u v j k : ℝ}
  (sync : M.clock.gauge.Reciprocal) (all : M.AllTargets a) (large : Tendsto N atTop atTop)

private theorem mix {α β : ℝ} (one : α+β = 1) (s t : ℝ) (x y : ℝ × V) :
    x + (α*s+β*t) • y = α • (x+s • y) + β • (x+t • y) := by
  rw [show α = 1-β by linarith]
  module

def ConvexDelivery (M : Medium L P) (N : ℕ → ℕ) (C R : Stations G) :=
  ∀ {s t u v : ℝ}, s ∈ C.window → t ∈ C.window → u ∈ R.window → v ∈ R.window →
    M.Timely N (C.visit s) (R.visit u) → M.Timely N (C.visit t) (R.visit v) →
    ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → α+β = 1 →
      M.Timely N (C.visit (α*s+β*t)) (R.visit (α*u+β*v))

def Waits (M : Medium L P) (N : ℕ → ℕ) (R : Stations G) :=
  ∀ {s t : ℝ}, s ∈ R.window → t ∈ R.window → s ≤ t → M.Timely N (R.visit s) (R.visit t)

include sync all large

theorem AffineRow.waits (h : M.AffineRow a N R) : M.Waits N R := by
  obtain ⟨x,y,f,p⟩ := h
  intro s t i j e
  apply ((p _ i).signal (p _ j) sync all large).mpr
  rw [add_sub_add_left_eq_sub,← sub_smul]
  exact Future.stretch (sub_nonneg.mpr e) f

theorem AffineRow.convex (c : M.AffineRow a N C) (r : M.AffineRow a N R) :
    M.ConvexDelivery N C R := by
  obtain ⟨x,y,_,p⟩ := c
  obtain ⟨z,w,_,q⟩ := r
  intro s t u v i j m n h k α β b d e
  have l := ((p _ i).signal (q _ m) sync all large).mp h
  have o := ((p _ j).signal (q _ n) sync all large).mp k
  have f : α*s+β*t ∈ C.window := C.interval i j b d e
  have g : α*u+β*v ∈ R.window := R.interval m n b d e
  apply ((p _ f).signal (q _ g) sync all large).mpr
  rw [mix e u v z w,mix e s t x y,add_sub_add_comm,← smul_sub,← smul_sub]
  exact Future.mix b d l o

end Medium
end
end Relay
