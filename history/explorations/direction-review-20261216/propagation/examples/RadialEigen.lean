import AxisOrthogonal

/-! The radial light direction has zero Ricci response
in the whole family. Positivity of the coupling forces it to
be an eigendirection of the field. -/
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
theorem raised_k (S : Sheet g) (m : Potential) (x : W) :
    S.raisedRic m x S.k = S.baseRic m x • S.k := by
  simp [raisedRic,S.axis_apply,S.kk,S.lk,S.pk]

omit [FiniteDimensional ℝ V] in
theorem raised_a (S : Sheet g) (m : Potential) (x : W) :
    S.raisedRic m x S.a = S.sideRic m x • S.a := by
  simp [raisedRic,S.axis_apply,S.ka,S.la,S.pa]

theorem Interacts.shift (h : S.Interacts m A κ) (i : x ∈ S.zone) :
    ∃ e : ℝ, S.raisedRic m x = κ • (A x).comp (A x) + e • LinearMap.id := by
  have s (v w : W) : g.tensor (S.raisedRic m x v) w = g.tensor (S.raisedRic m x w) v := by
    rw [S.lower_Ric,S.lower_Ric,S.contracted,S.contracted,S.h_sym v w]
    ring
  have u : g.tensor ((1,0) : W) (1,0) = 1 := by simp [Metric.tensor_apply]
  exact ⟨_,(h.rays x i).shift s (h.free x i).1 u⟩

theorem Interacts.aligned (h : S.Interacts m A κ) (i : x ∈ S.zone) :
    A x S.k = q x • S.k := by
  have s := (h.free x i).1
  apply along_k (S := S)
  · exact (g.tensor_symm _ _).trans (s.diagonal S.k)
  obtain ⟨e,b⟩ := h.shift i
  have t := S.kk
  unfold α at t
  have a := congrArg (fun L : (Op) => g.tensor (L S.k) S.k) b
  simp only [S.raised_k,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.id_apply,map_add,map_smul,smul_eq_mul,t,
    s (A x S.k),mul_zero,add_zero] at a
  exact neg_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_left h.positive.ne')

theorem Interacts.screen (h : S.Interacts m A κ) (i : x ∈ S.zone) (a : S.α v = 0) :
    S.α (A x v) = 0 := by
  change g.tensor S.k (A x v) = 0
  rw [g.tensor_symm,(h.free x i).1.swap,h.aligned i,map_smul,LinearMap.smul_apply]
  rw [α] at a
  simp [a]

theorem Interacts.central (h : S.Interacts m A κ) (i : x ∈ S.zone) :
    A x (A x S.k) = (q x)^2 • S.k := by
  rw [h.aligned i,map_smul,h.aligned i,smul_smul,pow_two]

end Sheet
end
end Radar.Optics
