import RadialEigen

/-! One scalar accounts for the difference between raised
Ricci and the square of the field. Extract it on the null pair.
It need not be constant, unlike the cosmological term. -/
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

def offset (S : Sheet g) (m : Potential) (A : W → (Op)) (κ : ℝ) (x : W) :=
  S.baseRic m x - κ * (S.electric A x)^2
local notation "Y" => (S.raisedRic m)
local notation "G" => (S.baseRic m)
local notation "Z" => (S.sideRic m)
local notation "C" => (S.offset m A κ)

theorem Interacts.decompose (h : S.Interacts m A κ) (i : x ∈ S.zone) :
    Y x = κ • (A x).comp (A x) + C x • LinearMap.id := by
  obtain ⟨e,b⟩ := h.shift i
  have a := congrArg (fun L : (Op) => S.β (L S.k)) b
  simp only [S.raised_k,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.id_apply,h.central i,map_add,map_smul,smul_eq_mul,
    S.lk,mul_one] at a
  rw [show C x = e from by unfold offset; linarith only [a]]
  exact b

theorem Interacts.commute (h : S.Interacts m A κ) (i : x ∈ S.zone) (v : W) :
    Y x (A x v) = A x (Y x v) := by
  rw [h.decompose i]
  simp only [LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul]

end Sheet
end
end Radar.Optics
