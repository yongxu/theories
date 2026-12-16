import SheetHidden

/-! A causal clock reading may increase no faster than elapsed
proper time. Projecting a detour cannot decrease the available
proper time. The argument includes strict timelike reachability. -/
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


def clockTest (strict : Bool) (x v : (ℝ × V) × ℝ) :=
  (X.patch.frame m).causal g x.1 v.1 ∧ 0 ≤ v.2 ∧
  v.2^2 ≤ (X.patch.frame m).metricAt g x.1 v.1 v.1 ∧
  (strict = true → 0 < (X.patch.frame m).metricAt g x.1 v.1 v.1)

def timed (strict : Bool) (x v : (ℝ × V) × ℝ) :=
  LocalFrame.Joined {z | z.1 ∈ X.patch.zone} (X.clockTest m strict) x v

def sendTime : ((ℝ × V) × ℝ) →ₗ[ℝ] ((ℝ × U) × ℝ) :=
  (X.send Y).prodMap LinearMap.id

theorem no_loss (p : x ∈ X.patch.zone) (v : W) :
    (X.patch.frame m).metricAt g x v v ≤
    (Y.patch.frame m).metricAt h (X.send Y x) (X.send Y v) (X.send Y v) := by
  rw [LocalFrame.metric_read,LocalFrame.metric_read,← X.back Y m p]
  exact X.discard Y _

theorem carry (strict : Bool) {x v : (ℝ × V) × ℝ}
    (p : X.timed m strict x v) : Y.timed m strict (X.sendTime Y x) (X.sendTime Y v) := by
  induction p with
  | join _ _ r s => exact LocalFrame.Joined.join r s
  | segment c d i a b =>
    refine LocalFrame.Joined.segment (X.sendTime Y ∘ c) (X.sendTime Y ∘ d)
      (fun t j => (X.inside Y _).mpr (i t j)) ?_ ?_
    · intro t j
      exact (X.sendTime Y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (a t j)
    intro t j
    have j₀ : (c t).1 ∈ X.patch.zone := i t j
    have r := X.no_loss Y m j₀ (d t).1
    obtain ⟨u,k,w,z⟩ := b t j
    refine ⟨?_,k,w.trans r,fun e => (z e).trans_le r⟩
    change (Y.patch.frame m).causal h (X.send Y (c t).1) (X.send Y (d t).1)
    rw [LocalFrame.causal_iff,← X.back Y m j₀]
    exact X.safe Y (((X.patch.frame m).causal_iff g _ _).mp u)

theorem all_bounds (c : X.Complete) (strict : Bool) (x v : W) (T : ℝ) :
    Y.timed m strict (X.send Y x,0) (X.send Y v,T) ↔ X.timed m strict (x,0) (v,T) := by
  refine ⟨fun p => ?_,fun p => X.carry Y m strict p⟩
  have r := Y.carry X m strict p
  change X.timed m strict (Y.send X (X.send Y x),0) (Y.send X (X.send Y v),T) at r
  rwa [X.undo Y c,X.undo Y c] at r

end Axes
end
end Radar.Optics
