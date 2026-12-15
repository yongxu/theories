import GeometricRate

/-! Determine the curvature trace coefficient independently.
A constant scalar curvature hides changes of that coefficient
in the same way as a constant field invariant. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Source
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : LocalFrame U (ℝ × V)} {z : U}
  {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {A B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {H : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "COp" => (ℝ × V) →L[ℝ] (ℝ × V)

variable {f : U → ℝ} {κ : ℝ}

variable {Γ : U → (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {S : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

local notation "O" => ((1,0) : ℝ × V)

variable {r : g.Resolution} {Y : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

def geometry (α : ℝ) (Y : U → (Op)) : U → (Op) :=
  mix 1 Y (fun z => -α * trace ℝ (W) (Y z))

omit [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ V] in
theorem geometry_pair (g : Metric V) (α : ℝ) (Y : U → (Op)) (z : U) (v w : W) :
    g.tensor (geometry α Y z v) w =
      g.tensor (Y z v) w - α * trace ℝ (W) (Y z) * g.tensor v w := by
  simp only [geometry,mix,one_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_add,map_smul,smul_eq_mul]
  ring

theorem Raised.local_test (h : Raised F r Y) (i : z ∈ F.region) (l : Levi F g z Ω) (α : ℝ) :
    Conserved F Ω g z (geometry α Y) ↔
      ∀ v, (1 - 2*α) * F.D v (fun y => trace ℝ (W) (Y y)) z = 0 := by
  have c := h.columns i
  obtain ⟨P,m,b⟩ := h.bianchi i l
  have q := varying_trace c
  rw [geometry,conserved_mix l c m (q.const_mul (-α))]
  apply forall_congr'
  intro v
  have a : F.D v (fun y => -α * trace ℝ (W) (Y y)) z =
      -α * F.D v (fun y => trace ℝ (W) (Y y)) z :=
    DFunLike.congr_fun (q.hasFDerivAt.const_mul (-α)).fderiv (F.vec z v)
  rw [a,b]
  constructor <;> intro t <;> linarith only [t]

theorem Raised.conserved (h : Raised F r Y) (i : z ∈ F.region) (l : Levi F g z Ω) :
    Conserved F Ω g z (geometry (1/2) Y) := by
  rw [h.local_test i l]
  intro v
  norm_num

theorem Raised.all_choices (h : Raised F r Y)
    (l : ∀ z ∈ F.region, Levi F g z (Γ z)) (α : ℝ) :
    (∀ z ∈ F.region, Conserved F (Γ z) g z (geometry α Y)) ↔
      α = 1/2 ∨ ∃ k, ∀ z ∈ F.region, trace ℝ (W) (Y z) = k := by
  let s (z : U) := trace ℝ (W) (Y z)
  have d (z : U) (i : z ∈ F.region) : DifferentiableAt ℝ s z := varying_trace (h.columns i)
  have e := combine 1 0 d d
  simp only [one_mul,zero_mul,add_zero] at e
  rw [← e]
  constructor
  · intro c
    by_cases q : α = 1/2
    · exact Or.inl q
    exact Or.inr (fun z i v => (mul_eq_zero.mp ((h.local_test i (l z i) α).mp
      (c z i) v)).resolve_left (by intro b;apply q;linarith))
  rintro (rfl|a) z i
  · exact h.conserved i (l z i)
  exact (h.local_test i (l z i) α).mpr (fun v => mul_eq_zero_of_right _ (a z i v))

end Source
end
end Radar.Optics
