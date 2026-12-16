import RateSystem

/-! Turn smooth coefficients on the old frame into a continuous
operator on the full state space. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame.Units
variable (A : Units F)

open ContinuousLinearMap
local notation "J" => ℝ × (ℝ × V)

include p in
theorem joint {B : U → (J) →L[ℝ] (J)}
    (h : ∀ u, ContDiffAt ℝ ∞ (fun y => B y u) x) :
    ContDiffAt ℝ ∞ B x := by
  let j := inr ℝ ℝ (W)
  let t := fst ℝ ℝ (W)
  let w := snd ℝ ℝ (W)
  have a : ContDiffAt ℝ ∞ (fun y => (B y).comp j) x :=
    p.clm_smooth fun v => h (j v)
  have b : ContDiffAt ℝ ∞ (fun y => t.smulRight (B y (1,0))) x :=
    ((smulRightL ℝ (J) (J)) t).contDiff.contDiffAt.comp x (h _)
  convert b.add (a.clm_comp (contDiffAt_const (c := w))) using 1
  funext y
  apply ContinuousLinearMap.ext
  rintro ⟨r,v⟩
  change B y (r,v) = r • B y (1,0) + B y (0,v)
  rw [← map_smul,← map_add]
  simp

theorem regular_system (i : x ∈ F.region) (v : U) :
    ContDiffAt ℝ ∞ (system F p v) x := joint p (smooth_action p i v)

end LocalFrame.Units
end
end Radar
