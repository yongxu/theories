import FluxReading

/-! Energy density bounds the signed outward flux along a unit
sight direction. Strict inequality detects an oblique component. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace ObserverFlux
local notation "O" => ((1,0) : ℝ × V)
variable [FiniteDimensional ℝ V] {k : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

theorem normalized (w : Skew g A) (n : g.tensor k k = 0)
    (r : g.tensor k O = 1) : 0 ≤ stress g A O k := by
  let B := A - polar g k (A O)
  have z : trace ℝ (W) (B.comp B) ≤ 0 := by
    by_contra! pos
    have e : B = 0 := by
      apply no_magnetism (g := g)
      · intro y l
        unfold B
        rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub g.tensor,
          LinearMap.sub_apply,map_sub,w,(polar_skew g k (A O)) y l]
        ring
      · simp only [B,LinearMap.sub_apply,polar_apply,r,w.diagonal,one_smul,zero_smul]
        simp
      exact pos.le
    simp [e] at pos
  have b : trace ℝ (W) (B.comp B) = _ := deficit w r n
  rw [b] at z
  linarith [sq_nonneg (g.tensor k (A O))]

theorem dominates (s : Skew g A) (nonzero : k ≠ 0) (n : g.tensor k k = 0)
    (f : Future v) (t : g.tensor v v = 1) :
    -stress g A v (sight g v k) ≤ stress g A v v := by
  have h := freq_ne nonzero n f t
  obtain ⟨M,r,d⟩ := rest g f t
  let a := (g.tensor k v)⁻¹ • k
  have e : g.tensor (M.symm a) (M.symm a) = 0 := by
    rw [← d,LinearEquiv.apply_symm_apply]
    simp [a,n]
  have b : g.tensor (M.symm a) O = 1 := by
    rw [← d,LinearEquiv.apply_symm_apply,r]
    simp [a,h]
  have l := normalized (skew M d s) e b
  rw [carry M d,r,LinearEquiv.apply_symm_apply] at l
  change -stress g A v (a - v) ≤ _
  rw [map_sub,neg_sub]
  exact sub_le_self _ l

end ObserverFlux
end
end Radar.Optics
