import AlignedRicci
import NineGaps
import BeamStress

/-! The directional tests alone force the aligned part of
Ricci. A cosmological term and stress conservation are not
needed for this comparison. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame
open Maxwell

theorem ray_tests (i : x ∈ F.region) {k : W} {j κ : ℝ} {T : Field U V}
    (test : (F.patch p).Nine e a b (F.ricci p) T κ)
    (source : ∀ u v, T x u v = j * g.tensor k u * g.tensor k v) :
    F.AlongRay p x k (κ * j) := by
  let Q := F.ricci p x - κ • T x
  have sym (u v : W) : Q u v = Q v u := by
    simp only [Q,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,source,
      F.ricci_sym p i u v]
    ring
  have flight (z : Fin 9) : Q (Metric.rays e a b z) (Metric.rays e a b z) = 0 :=
    sub_eq_zero.mpr (test x i z)
  have h := (p.nine Q sym).mp flight
  refine ⟨Q (1,0) (1,0),?_⟩
  intro u v
  have t := LinearMap.congr_fun (LinearMap.congr_fun h u) v
  simp only [Q,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,source] at t ⊢
  linarith only [t]

end LocalFrame
end
end Radar
