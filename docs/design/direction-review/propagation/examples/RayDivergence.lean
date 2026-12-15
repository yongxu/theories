import TraceBalance

/-! For a fixed null direction in the moving frame, geodesic up
to a change of parameter, the divergence of aligned radiation
has only one independent component. No brightness derivative
is needed for the transverse components. -/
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
variable {T : Field U V} {k : ℝ × V} {r : U → ℝ}
  (h : ∀ y ∈ F.region, ∀ u v, T y u v = r y * g.tensor k u * g.tensor k v)
include h

theorem side_cov (i : x ∈ F.region) (u v : W) (hv : g.tensor k v = 0) :
    (F.patch p).cov T x u u v = -(r x * g.tensor k u * g.tensor k (F.omega p x u v)) := by
  have a : F.D u (fun y => T y u v) x = 0 := by
    rw [F.D_congr i (g := fun _ => (0:ℝ)) (by intro y j;rw [h y j,hv,mul_zero])]
    simp [D]
  change F.D u (fun y => T y u v) x - T x (F.omega p x u u) v - T x u (F.omega p x u v) = _
  rw [a,h x i,h x i,hv,mul_zero,sub_zero,zero_sub]

theorem side_div (i : x ∈ F.region) (geo : ∃ c : ℝ, F.omega p x k k = c • k)
    (v : W) (hv : g.tensor k v = 0) :
    (F.patch p).div e a b T x v = 0 := by
  obtain ⟨c,t⟩ := geo
  have zero := F.metric p x k k v
  rw [t,map_smul,LinearMap.smul_apply,smul_eq_mul,hv,mul_zero,zero_add] at zero
  have u := congrArg (fun z => g.tensor k (F.omega p x z v)) (p.resolve k)
  simp only [Metric.raised,map_sub,map_smul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,zero] at u
  rw [Patch.div,side_cov p h i _ v hv,side_cov p h i _ v hv,side_cov p h i _ v hv,
    side_cov p h i _ v hv]
  linear_combination -r x * u

end LocalFrame
end
end Radar
