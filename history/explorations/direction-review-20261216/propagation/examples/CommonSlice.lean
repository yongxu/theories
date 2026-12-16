import ExtraPaths
import ExtraField

/-! The comparison is on the entire common laboratory. It
keeps the metric, transfer and fields, including their action on
common inputs. The stress has a separately tracked metric term. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Slice (M : Model U V) (g : Metric V) (N : Model X Z) (h : Metric Z) (extra : ℝ) where
  point : U →L[ℝ] X
  axis : (ℝ × V) →L[ℝ] (ℝ × Z)
  injective : Function.Injective point
  inside : ∀ x, point x ∈ N.frame.region ↔ x ∈ M.frame.region
  paths : ∀ x y, N.frame.Reaches h (point x) (point y) ↔ M.frame.Reaches g x y
  metric : ∀ u v, h.tensor (axis u) (axis v) = g.tensor u v
  time : ∀ u, (axis u).1 = u.1
  back : ∀ x v, N.frame.back (point x) (point v) = axis (M.frame.back x v)
  field : ∀ x v, N.field (point x) (axis v) = axis (M.field x v)
  transport : ∀ x v w, N.Ω (point x) (axis v) (axis w) = axis (M.Ω x v w)
  tide : ∀ x v w u, N.tide (point x) (axis v) (axis w) (axis u) = axis (M.tide x v w u)
  ricci : ∀ x v, N.Y (point x) (axis v) = axis (M.Y x v)
  source : ∀ x v w, stress h (N.field (point x)) (axis v) (axis w) =
    stress g (M.field x) v w + extra*g.tensor v w

namespace Slice
variable {M : Model U V} {N : Model X Z} {r : ℝ} (a : Slice M g N h r)

def self (M : Model U V) (g : Metric V) : Slice M g M g 0 where
  point := ContinuousLinearMap.id ℝ _
  axis := ContinuousLinearMap.id ℝ _
  injective := fun _ _ e => e
  inside _ := Iff.rfl
  paths _ _ := Iff.rfl
  metric _ _ := rfl
  time _ := rfl
  back _ _ := rfl
  field _ _ := rfl
  transport _ _ _ := rfl
  tide _ _ _ _ := rfl
  ricci _ _ := rfl
  source _ _ _ := by simp

def trans {Y T : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {k : Metric T} {C : Model Y T} {s : ℝ}
    (b : Slice N h C k s) : Slice M g C k (r+s) where
  point := b.point.comp a.point
  axis := b.axis.comp a.axis
  injective := b.injective.comp a.injective
  inside _ := (b.inside _).trans (a.inside _)
  paths _ _ := (b.paths _ _).trans (a.paths _ _)
  metric _ _ := (b.metric _ _).trans (a.metric _ _)
  time _ := (b.time _).trans (a.time _)
  back _ _ := (b.back _ _).trans (congrArg b.axis (a.back _ _))
  field _ _ := (b.field _ _).trans (congrArg b.axis (a.field _ _))
  transport _ _ _ := (b.transport _ _ _).trans (congrArg b.axis (a.transport _ _ _))
  tide _ _ _ _ := (b.tide _ _ _ _).trans (congrArg b.axis (a.tide _ _ _ _))
  ricci _ _ := (b.ricci _ _).trans (congrArg b.axis (a.ricci _ _))
  source x v w := by
    simp only [ContinuousLinearMap.comp_apply,b.source,a.source,a.metric]
    ring

theorem clocks (x v w : U) :
    N.frame.metricAt h (a.point x) (a.point v) (a.point w) = M.frame.metricAt g x v w := by
  rw [LocalFrame.metric_read,a.back,a.back,a.metric]
  rfl

theorem force (x : U) (v : W) :
    electricSq h (N.field (a.point x)) (a.axis v) = electricSq g (M.field x) v := by
  rw [electricSq,a.field,a.metric,electricSq]

theorem tidal (x : U) (v w : W) :
    h.tensor (N.Y (a.point x) (a.axis v)) (a.axis w) = g.tensor (M.Y x v) w := by
  rw [a.ricci,a.metric]

theorem light (x : U) {v : ℝ × V} (k : g.tensor v v = 0) :
    stress h (N.field (a.point x)) (a.axis v) (a.axis v) = stress g (M.field x) v v := by
  rw [a.source,k,mul_zero,add_zero]

theorem energy (x : U) {v : ℝ × V} (t : g.tensor v v = 1) :
    stress h (N.field (a.point x)) (a.axis v) (a.axis v) = stress g (M.field x) v v + r := by
  rw [a.source,t,mul_one]

end Slice

def Split.slice [FiniteDimensional ℝ V] (P : Split g h) (M : Model U V) (μ B : ℝ) :
    Slice M g (P.extend M μ B) h (B^2/2) where
  point := ContinuousLinearMap.inl ℝ U Plane
  axis := P.read.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (W) Plane)
  injective := fun _ _ e => congrArg Prod.fst e
  inside x := ⟨fun i => i.1,fun i => ⟨i,origin μ⟩⟩
  paths x y := P.routes M.frame μ x y (origin μ)
  metric u v := P.visible u v
  time u := (P.time (P.both u 0)).symm.trans (congrArg Prod.fst (P.base_both u 0))
  back x u := by
    change P.both (M.frame.back x u) ((cap μ).back 0 0) = P.both (M.frame.back x u) 0
    rw [map_zero]
  field x u := by
    change P.addFlux (M.field x) B (P.both u 0) = P.both (M.field x u) 0
    simp only [Split.addFlux,P.block_apply,P.base_both,P.side_both,map_zero]
  transport x u v := by
    change (P.extend M μ B).Ω (x,0) (P.both u 0) (P.both v 0) = P.both _ 0
    simp [Split.extend,turn]
  tide x v w u := by
    change (P.extend M μ B).tide (x,0) (P.both v 0) (P.both w 0) (P.both u 0) = P.both _ 0
    simp [Split.extend,P.block_apply]
  ricci x u := by
    change P.addRic (M.Y x) μ (P.both u 0) = P.both _ 0
    simp [Split.addRic,P.block_apply]
  source x u v := by
    change stress h (P.addFlux (M.field x) B) (P.both u 0) (P.both v 0) = _
    simp [P.lifted_energy,dot]

end
end Radar.Optics.Extra
