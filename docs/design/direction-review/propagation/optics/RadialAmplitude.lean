import SignalLabel
import RadialFront
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Propagation of amplitude down a generator. It suffices
to see a nonzero field at one endpoint. The differential equation
also holds through a putative zero of the field. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

variable [FiniteDimensional ℝ V]

theorem intensity_deriv (h : x.2 ≠ 0) (w : Outward g r F x)
    (d : Gradient g r x b) :
    HasDerivAt (fun s : ℝ => intensity g F (x+s • ray x))
      (-2*‖x.2‖⁻¹ * intensity g F x) 0 := by
  obtain ⟨P,p,c,_⟩ := rules w.here.1 d
  have r := (inner_rate g (p (ray x) O) (p (ray x) O)).neg
  convert r using 1
  simp only [intensity,zero_smul,add_zero,g.tensor_symm (F x O)]
  by_cases n : F x = 0
  · simp [n]
  have m := lit_front w n (rate g h)
  have z := m.closed_rate p c ((g.tensor_symm _ _).trans (m.here.cross O))
  rw [right_angle m,map_smul,smul_eq_mul] at z
  rw [z]
  ring

omit [FiniteDimensional ℝ V] in
theorem on_radius (e : V) (one : ‖e‖ = 1) (h : 0 < t) :
    ‖(t • ((1,e):W)).2‖ = t := by simp [norm_smul,one,abs_of_pos h]

omit [FiniteDimensional ℝ V] in
theorem shift {f : W → ℝ} {d : ℝ} (a : HasDerivAt (fun s : ℝ => f (t • k + s • k)) d 0) :
    HasDerivAt (fun s : ℝ => f (s • k)) d t := by
  have h : HasDerivAt (fun s : ℝ => f (t • k + s • k)) d (t-t) := by simpa using a
  have m := h.comp (h := fun s : ℝ => s-t) t ((hasDerivAt_id' t).sub_const t)
  simpa [Function.comp_def,← add_smul] using m

def Path (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (t : ℝ) :=
  Outward g r F (t • ((1,e):W)) ∧ ∃ b, Gradient g r (t • ((1,e):W)) b

def flow (g : Metric V) (F : W → (Op)) (e : V) (t : ℝ) :=
  t^2 * intensity g F (t • ((1,e):W))

theorem Path.deriv (m : Path g r F e t) (one : ‖e‖ = 1) (h : 0 < t) :
    HasDerivAt (flow g F e) 0 t := by
  obtain ⟨w,b,d⟩ := m
  have u := on_radius e one h
  have i := intensity_deriv (norm_ne_zero_iff.mp (u.trans_ne h.ne')) w d
  rw [along e one h,u] at i
  have a := shift i
  convert ((hasDerivAt_id' t).pow 2).mul a using 1
  norm_num
  have j := h.ne'
  field_simp
  ring

omit [FiniteDimensional ℝ V] in
theorem flat_on {A : ℝ → ℝ} (lt : t ≤ T) (m : ∀ s ∈ Icc t T, HasDerivAt A 0 s) :
    A T = A t := by
  rcases lt.eq_or_lt with p|p
  · rw [p]
  obtain ⟨y,_,q⟩ := exists_hasDerivAt_eq_slope A (fun _ => 0) p
    (fun _ i => (m _ i).continuousAt.continuousWithinAt)
    (fun _ i => m _ (Ioo_subset_Icc_self i))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp q.symm).resolve_right (sub_pos.mpr p).ne')

theorem transport (one : ‖e‖ = 1) (h : 0 < t) (le : t ≤ T)
    (w : ∀ s ∈ Icc t T, Path g r F e s) : flow g F e T = flow g F e t :=
  flat_on le fun _ i => (w _ i).deriv one (h.trans_le i.1)

end Cone
end
end Radar.Maxwell
