import IsotropicChange

/-! No coefficient has been put into the scalar term.
Closure, absence of current and the measured field fix its
derivative when the full tensor is conserved. -/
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

def Conserved (F : LocalFrame U (ℝ × V)) (Ω : W → W → W) (g : Metric V)
    (z : U) (H : U → (Op)) :=
  Columns H z ∧ ∃ P, Read F Ω g z H P ∧ Silent P

theorem conserved_mix (l : Levi F g z Ω) (h : Columns H z) (m : Change F Ω z H P)
    (d : DifferentiableAt ℝ f z) :
    Conserved F Ω g z (mix κ H f) ↔ ∀ v, κ * trace ℝ (W) (P v) + F.D v f z = 0 := by
  have b := smooth_mix κ h d
  have r := (raise l b).mpr (change_mix l κ h m d)
  constructor
  · rintro ⟨_,_,w,e⟩ v
    rw [← trace_mixed,← w.unique r]
    exact e v
  intro a
  exact ⟨b,_,r,fun v => (trace_mixed F z κ P f v).trans (a v)⟩

theorem vacuum_rate (i : z ∈ F.region) (l : Levi F g z Ω)
    (c : ∀ y ∈ F.region, Skew g (H y)) (h : Vacuum F Ω g z H) :
    ∃ P, Change F Ω z (square H) P ∧
      ∀ v, F.D v (invariant H) z = 4 * trace ℝ (W) (P v) := by
  obtain ⟨s,b,P,r,t,a⟩ := h
  have m := (raise l b).mp r
  refine ⟨_,product b m,fun v => ?_⟩
  rw [divergence a]
  exact invariant_rate l b m s (signed i c r) t v

theorem conserved_iff (i : z ∈ F.region) (l : Levi F g z Ω)
    (c : ∀ y ∈ F.region, Skew g (H y)) (h : Vacuum F Ω g z H)
    (d : DifferentiableAt ℝ f z) :
    Conserved F Ω g z (mix κ (square H) f) ↔
      ∀ v, κ * F.D v (invariant H) z + 4 * F.D v f z = 0 := by
  obtain ⟨P,m,r⟩ := vacuum_rate i l c h
  rw [conserved_mix l (square_diff h.2.1) m d]
  apply forall_congr'
  intro v
  rw [r]
  constructor <;> intro b <;> linarith

end Source
end
end Radar.Optics
