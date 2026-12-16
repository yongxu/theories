import SheetAxes

/-! Discarding a spatial component can make a lightlike vector
timelike. It never makes a causal vector spacelike or reverses time. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Axes
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {h : Metric U}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Metric Z}
  (X : Axes g) (Y : Axes h) (L : Axes f)

theorem discard (v : W) : g.tensor v v ≤ h.tensor (X.send Y v) (X.send Y v) := by
  let w := Y.send X (X.send Y v)
  have a : g.tensor w v = h.tensor (X.send Y v) (X.send Y v) := Y.paired X _ _
  have b : g.tensor v w = g.tensor w v := g.tensor_symm _ _
  have c : g.tensor w w = g.tensor w v := by
    unfold w
    rw [Y.paired X,Y.compose X,X.compose Y,Y.paired X]
  have n : g.tensor (v-w) (v-w) ≤ 0 := by
    have t : (v-w).1 = 0 := sub_self _
    rw [Metric.tensor_apply,t,zero_mul,g.square]
    exact sub_nonpos.mpr (sq_nonneg _)
  simp only [map_sub,LinearMap.sub_apply] at n
  linarith

theorem safe {v : W} (p : Future v) : Future (X.send Y v) := by
  obtain ⟨a,b⟩ := (g.future_iff _).mp p
  exact (h.future_iff _).mpr ⟨a,le_trans b (X.discard Y v)⟩

theorem pull (v : W) (z : ℝ × U) :
    h.tensor z (X.send Y v) = g.tensor (Y.send X z) v := by
  rw [h.tensor_symm,X.paired Y,g.tensor_symm]

theorem wave (v : W) : Y.patch.α (X.send Y v) = X.patch.α v := by
  rw [Sheet.α,X.pull Y,Y.k X,Sheet.α]

theorem radius (v : W) : Y.patch.β (X.send Y v) = X.patch.β v := by
  rw [Sheet.β,X.pull Y,Y.l X,Sheet.β]

theorem pol (v : W) : Y.patch.pol (X.send Y v) = X.patch.pol v := by
  change h.tensor (0,Y.a) (X.send Y v) = g.tensor (0,X.a) v
  rw [X.pull Y,Y.one X]

theorem plane (v : W) : X.send Y (X.patch.P v) = Y.patch.P (X.send Y v) := by
  change X.send Y (Sheet.planeOp g (0,X.a) (0,X.b) v) =
    Sheet.planeOp h (0,Y.a) (0,Y.b) (X.send Y v)
  simp only [Sheet.plane_apply,map_sub,map_neg,map_smul,X.one Y,X.other Y,X.pull Y,
    Y.one X,Y.other X]

end Axes
end
end Radar.Optics
