import ReadPolarization
import LightFlux
import ShapeTest

/-! Replace a whole tensor ansatz by a single directional
energy reading at each nearby event. The polarization used in
the shape test is the electric direction in the actual frame. -/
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

variable [FiniteDimensional ℝ V] {K : (ℝ × V) → ℝ × V} {L : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
local notation "O" => ((1,0) : ℝ × V)

open Metric

omit [FiniteDimensional ℝ V] in
theorem frame_field (g : Metric V) (c : ℝ) (A : (Op)) (u v : W) :
    g.tensor (((c^2)⁻¹ • A : Op) u) v = g.tensor (A (c⁻¹ • u)) (c⁻¹ • v) := by
  simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,← inv_pow]
  ring

omit [FiniteDimensional ℝ V] in
theorem stress_changes (g : Metric V) (c : ℝ) (A : (Op)) (v w : W) :
    stress g (c • A) v w = c^2 * stress g A v w := by
  have i : (c • A).comp (c • A) = c^2 • A.comp A := by
    apply LinearMap.ext
    intro u
    rw [comp_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,smul_smul,sq]
    rfl
  simp only [stress,i,LinearMap.sub_apply,LinearMap.smul_apply,comp_apply,map_smul,smul_eq_mul]
  ring

theorem actual_flux (h : 0 < r x) (w : Skew g (F x))
    (u : g.tensor k O = 1) (n : g.tensor k k = 0) :
    stress g (raised r F x) O k = 0 ↔ Along g k (F x) := by
  rw [raised,stress_changes,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero
    (pow_ne_zero _ h.ne'))),light_flux w u n]

def Lit (g : Metric V) (r : (ℝ × V) → ℝ) (F : (ℝ × V) → (Op)) (x k : W) :=
  FreeAt g r F x ∧ g.tensor k O = 1 ∧ g.tensor k k = 0 ∧ stress g (raised r F x) O k = 0

theorem lit_front (p : ∀ᶠ y in 𝓝 x, Lit g r F y (K y)) (z : F x ≠ 0)
    (v : ∀ u, HasDerivAt (fun t : ℝ => K (x+t • u)) (L u) 0) :
    Front g F x K L := by
  refine ⟨z,?_,v⟩
  filter_upwards [p] with y h
  obtain ⟨f,t,m,a⟩ := h
  exact (actual_flux f.1 f.2.1 t m).mp a

omit [FiniteDimensional ℝ V] in
theorem read_electric (h : 0 < r x) :
    unit (raised r F x O).2 = direction F x := by
  rw [raised,LinearMap.smul_apply,Prod.smul_snd,normalize _ (by positivity : 0 < (r x^2)⁻¹)]
  rfl

theorem from_energy (p : ∀ᶠ y in 𝓝 x, Lit g r F y (K y)) (z : F x ≠ 0)
    (v : ∀ u, HasDerivAt (fun t : ℝ => K (x+t • u)) (L u) 0) (d : Gradient g r x b) :
    let a := unit (raised r F x O).2
    let U := expansion g b (K x) L
    g.dot a (U a) ≠ 0 →
      (g.HalfBound (K x).2 a U ↔ Module.finrank ℝ (W) = 4) := by
  dsimp only
  rw [read_electric d.1]
  exact (lit_front p z v).shape_test p.self_of_nhds.1 d

end
end Radar.Maxwell
