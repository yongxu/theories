import OrdinaryField
import BeamStress

/-! A null electromagnetic field in a neighbourhood. Direction,
strength and polarization may all vary. K is normalized by one
observer, leaving no choice of longitudinal scale. Maxwell's
differential equations at the event will be imposed separately. -/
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

variable [FiniteDimensional ℝ V]
local notation "O" => ((1,0) : ℝ × V)

def Along (g : Metric V) (k : W) (A : (Op)) :=
  g.tensor k O = 1 ∧ g.tensor k k = 0 ∧ Mode g k A

structure Front (g : Metric V) (F : (ℝ × V) → (Op)) (x : W)
    (K : (ℝ × V) → ℝ × V) (L : (Op)) : Prop where
  live : F x ≠ 0
  rays : ∀ᶠ y in 𝓝 x, Along g (K y) (F y)
  rate : ∀ u, HasDerivAt (fun t : ℝ => K (x+t • u)) (L u) 0

theorem Along.cross (d : Along g k A) (v : W) : g.tensor (A v) k = 0 := by
  rw [d.2.2.1,(transverse d.2.2.1).mp d.2.2.2.2,map_zero,neg_zero]

theorem Along.value (d : Along g k A) (v : W) :
    A v = g.tensor k v • A O - g.tensor (A O) v • k :=
  LinearMap.congr_fun (d.2.2.form d.1) v

theorem Along.negative (d : Along g k A) (n : A ≠ 0) : g.tensor (A O) (A O) < 0 := by
  have z : A O ≠ 0 := by
    intro h
    apply n
    rw [d.2.2.form d.1,h]
    ext v <;> simp [polar_apply]
  have t : (A O).1 = 0 := by
    simpa [Metric.tensor_apply] using d.2.2.1.diagonal O
  have q : (A O).2 ≠ 0 := fun h => z (Prod.ext t h)
  rw [Metric.tensor_apply,t,g.square]
  nlinarith [norm_pos_iff.mpr q]

omit [FiniteDimensional ℝ V] in
theorem on_line {U : (ℝ × V) → Prop} (d : ∀ᶠ y in 𝓝 x, U y) (u : W) :
    ∀ᶠ t : ℝ in 𝓝 0, U (x+t • u) := by
  have c : ContinuousAt (fun t : ℝ => x+t • u) 0 := by fun_prop
  exact c.eventually (by simpa using d)

theorem inner_rate {f h : ℝ → W} {v w : W} (g : Metric V)
    (d : HasDerivAt f v 0) (q : HasDerivAt h w 0) :
    HasDerivAt (fun s => g.tensor (f s) (h s))
      (g.tensor v (h 0) + g.tensor (f 0) w) 0 := by
  let A : (W) →ₗ[ℝ] (W) →L[ℝ] ℝ := {
    toFun := fun y => (g.tensor y).toContinuousLinearMap
    map_add' := by
      intro i j
      apply ContinuousLinearMap.ext
      intro k
      exact LinearMap.congr_fun (map_add g.tensor i j) k
    map_smul' := by
      intro t i
      apply ContinuousLinearMap.ext
      intro j
      exact LinearMap.congr_fun (map_smul g.tensor t i) j }
  exact (A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d).clm_apply q

end
end Radar.Maxwell
