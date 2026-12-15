import NullEinstein
import VaryingField

/-! Fix the full geometry and the field. A successful fit on
a varying field determines both constants of the normalized law,
even if neither was specified before the experiment. -/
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

variable {r : g.Resolution} {Y : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)} {y : U}

omit [FiniteDimensional ℝ V] in
theorem fixed_constant {t a : ℝ} (m : LocalLaw g B A κ t) (n : LocalLaw g B A κ a) :
    t = a := by
  have h := m O O
  have e := n O O
  have f : g.tensor O O = 1 := by simp [Metric.tensor_apply]
  rw [f,mul_one] at h e
  linarith only [h,e]

theorem Raised.fit (h : Raised F r Y)
    (l : ∀ z ∈ F.region, Levi F g z (Γ z))
    (m : ∀ z ∈ F.region, Vacuum F (Γ z) g z H)
    (i : z ∈ F.region) (j : y ∈ F.region) (o : invariant H z ≠ invariant H y) :
    (∃ c, ∀ p ∈ F.region, RayBalance g (Y p) (H p) c) ↔
      ∃! a : ℝ × ℝ, ∀ p ∈ F.region, LocalLaw g (Y p) (H p) a.1 a.2 := by
  constructor
  · rintro ⟨c,b⟩
    obtain ⟨u,_,v,_,w⟩ := read_coupling l m i j o
    obtain ⟨Λ,t⟩ := (h.equation l m c).mp b
    refine ⟨(c,Λ),t,?_⟩
    rintro ⟨e,k⟩ a
    have f := (h.equation l m e).mpr ⟨k,a⟩
    have p := (w Y e f).trans (w Y c b).symm
    subst e
    exact Prod.ext rfl (fixed_constant (a z i) (t z i))
  rintro ⟨a,d,_⟩
  exact ⟨a.1,(h.equation l m _).mpr ⟨a.2,d⟩⟩

end Source
end
end Radar.Optics
