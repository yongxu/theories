import UnusedAxis

/-! Differentiate the forced eigenvector relation and take
the trace of the actual Maxwell derivative on k. The expansion
rank enters through P. The magnetic part has zero contribution. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open Source Extra
variable {S : Sheet g} {m : Potential} {κ Λ : ℝ}
  {A : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {T : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "q" => (S.electric A)

omit [FiniteDimensional ℝ V] in
theorem radial_parallel (S : Sheet g) (m : Potential) (x v : W) :
    S.Ω m x S.k v = 0 := by
  simp [Ω,S.kk,S.pk,S.h_k]

theorem Interacts.radial_column (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (d : Read (S.frame m) (S.Ω m x) g x A T) (v : W) :
    T S.k v = ((S.frame m).D v q x) • S.k + S.δ x • (q x • S.P v - A x (S.P v)) := by
  have r := S.levi m i
  have e := (S.frame m).D_congr i (f := fun y => A y S.k) (g := fun y => q y • S.k)
    (fun _ t => h.aligned t) v
  have b := S.point m (h.smooth i) v
  have c := S.point m ((h.smooth i).smul_const S.k) v
  have a : S.Ω m x v (q x • S.k) = q x • S.Ω m x v S.k := map_smul (rotation r v) _ _
  rw [(Source.raise r (h.free x i).2.1).mp d v S.k,e,c.unique (b.smul_const S.k),
    h.aligned i,a,S.Ωk,S.L_apply,map_add,map_smul,map_smul,h.aligned i]
  module

theorem projected_trace (S : Sheet g) (a : Skew g B) :
    trace ℝ (W) (B.comp S.P) = 0 := by
  have e : adj g S.P = S.P := by
    apply LinearMap.ext
    intro u
    apply g.nondegenerate
    intro v
    rw [Source.adjoint,S.sym]
  have b := paired_trace a S.P
  rw [e] at b
  linarith only [b]

theorem Interacts.radial_rate (h : S.Interacts m A κ) (i : x ∈ S.zone) :
    (S.frame m).D S.k q x = -S.active * S.δ x * q x := by
  obtain ⟨s,_,T,d,_,a⟩ := h.free x i
  have e : T S.k = (S.dq m q x).smulRight S.k +
      S.δ x • (q x • S.P - (A x).comp S.P) :=
    LinearMap.ext (h.radial_column i d)
  have z := a S.k
  rw [e,map_add,trace_smulRight,map_smul,map_sub,map_smul,S.projected_trace s,
    smul_eq_mul,smul_eq_mul,← Sheet.active] at z
  change S.dq m q x S.k = _
  linarith only [z]

end Sheet
end
end Radar.Optics
