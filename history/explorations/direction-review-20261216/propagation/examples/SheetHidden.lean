import SheetSpare
import SheetPair

/-! Every larger finite-dimensional spatial laboratory admits the
same solution on the common events. This includes the full causal
reachability relation between those events, even via detours. -/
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

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] (m : Potential)

variable (j : ℝ)

def Hidden := ∃ d, Y.Normal d ∧
  (h.tensor (1,d) (1,d) = 0 ∧ Future (1,d) ∧ (1,d) ∉ Set.range (X.send Y)) ∧
  ∀ x, Y.patch.α (0,d) = 0 ∧ Y.patch.β (0,d) = 0 ∧ Y.patch.L m x (0,d) = 0

structure Agreement (F : ℝ → ℝ) : Prop where
  return_map : ∀ x, Y.send X (X.send Y x) = x
  origin : ∀ s r, X.send Y (X.patch.pointAt s r) = Y.patch.pointAt s r
  paths : ∀ x v, Y.reachable m (X.send Y x) (X.send Y v) ↔ X.reachable m x v
  metric : ∀ x ∈ X.patch.zone, ∀ u v,
    (Y.patch.frame m).metricAt h (X.send Y x) (X.send Y u) (X.send Y v) =
    (X.patch.frame m).metricAt g x u v
  field : ∀ x v, X.send Y (X.patch.emitter (X.patch.strength F) x v) =
    Y.patch.emitter (Y.patch.strength F) (X.send Y x) (X.send Y v)
  stress : ∀ x u v,
    Maxwell.stress h (Y.patch.emitter (Y.patch.strength F) (X.send Y x))
      (X.send Y u) (X.send Y v) =
    Maxwell.stress g (X.patch.emitter (X.patch.strength F) x) u v
  connection : ∀ x u v, X.send Y (X.patch.Ω m x u v) =
    Y.patch.Ω m (X.send Y x) (X.send Y u) (X.send Y v)
  curvature : ∀ x ∈ X.patch.zone, ∀ u v w, X.send Y (X.patch.curvature m x u v w) =
    Y.patch.curvature m (X.send Y x) (X.send Y u) (X.send Y v) (X.send Y w)
  trace : ∀ x v w, Y.patch.ric m (X.send Y x) (X.send Y v) (X.send Y w) =
    X.patch.ric m x v w

theorem agree (p : X.Complete) (F : ℝ → ℝ) : X.Agreement Y m F := by
  refine ⟨X.undo Y p,?_,X.routes Y m p,fun _ i => X.time Y m p i,X.electric Y F,
    X.transport Y F,X.connect Y m p,fun _ i => X.tidal Y m p i,X.ricci Y m p⟩
  intro s r
  simp only [Sheet.pointAt,map_add,map_smul,X.k Y,X.l Y]

open Sheet Module

theorem indistinguishable (pos : 0 < j) (g : Metric V) (h : Metric U)
    (n : finrank ℝ V = 3) (z : 3 < finrank ℝ U) :
    ∃ X : Axes g, ∃ Y : Axes h, X.patch.Run j ∧ Y.patch.Run j ∧ X.patch.Full ∧
      ¬ Y.patch.Full ∧ X.Agreement Y (engine j) flashes ∧ X.Hidden Y (engine j) := by
  obtain ⟨e,a,b,p⟩ := Metric.of_rank (g := g) n
  let X : Axes g := ⟨e,a,b,p.toTriad⟩
  obtain ⟨Y⟩ := available h z.le
  obtain ⟨d,u⟩ := Y.spare z
  have a : X.patch.active = 2 := two_active X.ortho
  have b : Y.patch.active = 2 := two_active Y.ortho
  refine ⟨X,Y,trip X.ortho pos,trip Y.ortho pos,(X.patch.all_four a).mpr ?_,?_,
    X.agree Y _ p flashes,d,u,X.extra Y u,Y.fixed u _⟩
  · rw [finrank_prod,finrank_self,n]
  rw [Y.patch.all_four b,finrank_prod,finrank_self]
  omega

end Axes
end
end Radar.Optics
