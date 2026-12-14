import RoundTrip
import ClockExtension
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.LinearAlgebra.Span.Basic

/-! Build a normed real space out of repeatable displacements. A zero
round-trip rate between distinct sites identifies them at this scale.
The real span is a mathematical extension, not a claim that every one
of its points is an actual station. -/
namespace Relay.Gauge
noncomputable section
open Set BoundedContinuousFunction
variable {G : Type*} [AddCommGroup G] (p : Gauge G)

theorem clock_test (t : ℝ) (x : G) :
    p.time x ≤ t ↔ ∀ f : G →+ ℝ, (∀ y, f y ≤ p.time y) → f x ≤ t := by
  constructor
  · exact fun h _ b => (b _).trans h
  · intro h
    obtain ⟨f,b,e⟩ := p.support x
    exact e ▸ h f b

structure Reading (p : Gauge G) where
  value : G →+ ℝ
  bound : ∀ x, value x ≤ p.radar.time x

instance : TopologicalSpace p.Reading := ⊥
instance : DiscreteTopology p.Reading := ⟨rfl⟩

theorem sandwich (r : p.Reading) (x : G) : ‖r.value x‖ ≤ p.radar.time x := by
  have l := r.bound (-x)
  rw [map_neg,p.even] at l
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith,r.bound x⟩

def display : G →+ (p.Reading →ᵇ ℝ) where
  toFun x := ofNormedAddCommGroupDiscrete (fun r => r.value x)
    (p.radar.time x) (fun r => p.sandwich r x)
  map_zero' := BoundedContinuousFunction.ext fun r => map_zero r.value
  map_add' x y := BoundedContinuousFunction.ext fun r => map_add r.value x y

theorem size_display (x : G) : ‖p.display x‖ = p.radar.time x := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le (p.radar.pos x)).mpr
    (fun r => p.sandwich r x)) ?_
  obtain ⟨f,h,e⟩ := p.radar.support x
  have b : ‖f x‖ ≤ ‖p.display x‖ := (p.display x).norm_coe_le_norm ⟨f,h⟩
  rw [Real.norm_eq_abs,e,abs_of_nonneg (p.radar.pos _)] at b
  exact b

def plane := Submodule.span ℝ (range p.display)
abbrev Space := ↥p.plane

def place : G →+ p.Space :=
  p.display.codRestrict p.plane fun x => Submodule.subset_span (mem_range_self x)

theorem size (x : G) : ‖p.place x‖ = p.radar.time x := p.size_display x

theorem full : Submodule.span ℝ (range p.place) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := p.plane.subtype) Subtype.val_injective
  rw [Submodule.map_span,← range_comp,Submodule.map_subtype_top]
  rfl

theorem collapse (x y : G) : p.place x = p.place y ↔ p.radar.time (x-y) = 0 := by
  rw [← p.size,map_sub]
  have q : ‖p.place x - p.place y‖ = 0 ↔ p.place x - p.place y = 0 :=
    @norm_eq_zero p.Space _ (p.place x - p.place y)
  exact (q.trans (@sub_eq_zero p.Space _ (p.place x) (p.place y))).symm

theorem separation : Function.Injective p.place ↔ ∀ x, x ≠ 0 → 0 < p.radar.time x := by
  constructor
  · intro h x n
    rw [← p.size]
    have a : p.place x ≠ 0 := fun e => n (h (e.trans (map_zero p.place).symm))
    exact (@norm_pos_iff p.Space _ (p.place x)).mpr a
  · intro h x y eq
    have b := (p.collapse _ _).mp eq
    exact sub_eq_zero.mp (by
      by_contra a
      exact (h _ a).ne' b)

theorem before_iff (recip : p.Reciprocal) (a b : ℝ × G) :
    p.Before a b ↔ ‖p.place b.2 - p.place a.2‖ ≤ p.stamp b - p.stamp a := by
  rw [p.order recip,← map_sub p.place,p.size]

end
end Relay.Gauge
