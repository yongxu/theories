import CausalPieces
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A scalar function need only increase on the order interval
for its endpoints to be comparable by that reading. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

theorem order_scalar {f : U → ℝ} (path : F.Reaches g x y)
    (diff : ∀ w ∈ F.region, DifferentiableAt ℝ f w)
    (up : ∀ z, F.Reaches g x z → F.Reaches g z y →
      ∀ v, F.causal g z v → 0 ≤ fderiv ℝ f z v) : f x ≤ f y := by
  induction path with
  | join h k a b =>
    exact (a fun z u v => up z u (.join v k)).trans (b fun z u v => up z (.join h u) v)
  | segment c d i r h =>
    have df (t) (j : t ∈ Icc (0:ℝ) 1) :
        HasDerivAt (f ∘ c) (fderiv ℝ f (c t) (d t)) t :=
      (diff _ (i t j)).hasFDerivAt.comp_hasDerivAt _ (r t j)
    have z : MonotoneOn (f ∘ c) (Icc (0:ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun _ j => (df _ j).continuousAt.continuousWithinAt)
        (fun _ j => (df _ (interior_subset j)).differentiableAt.differentiableWithinAt)
      intro t q
      have j := interior_subset q
      rw [(df _ j).deriv]
      exact up _ (piece i r h le_rfl j.1 j.2) (piece i r h j.1 j.2 le_rfl) _ (h t j)
    exact z (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

/-- A scalar time function with local control of ordinary chart displacement.
No lower bound uniform over the chart is needed. -/
structure TimeControl (F : LocalFrame U (W)) (g : Metric V) (τ : U → ℝ) : Prop where
  diff : ∀ x ∈ F.region, DifferentiableAt ℝ τ x
  bounds : ∀ x ∈ F.region, ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝 x, ∀ v,
    F.causal g z v → ‖v‖ ≤ L * fderiv ℝ τ z v

namespace TimeControl
variable {τ : U → ℝ} (h : F.TimeControl g τ)
include h
theorem ordered (path : F.Reaches g x y) : τ x ≤ τ y := by
  refine order_scalar path h.diff ?_
  intro z i _ v a
  obtain ⟨L,b,d⟩ := h.bounds z (endpoints i).2
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (d.self_of_nhds v a)) b

end TimeControl
end
end Radar.LocalFrame
