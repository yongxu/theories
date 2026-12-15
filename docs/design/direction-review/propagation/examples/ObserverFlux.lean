import RestView
import RecognizeWave

/-! One scalar comparison for a prescribed light ray and an arbitrary
unit observer. No a priori nullness of the electromagnetic field. -/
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

theorem rest_aligned (s : Skew g A) (nonzero : k ≠ 0) (n : g.tensor k k = 0)
    (t : stress g A O k = 0) :
    ∃ j, ∀ u v, stress g A u v = j * g.tensor k u * g.tensor k v := by
  have freq : g.tensor k O ≠ 0 := by
    intro z
    exact n.not_lt (g.oriented.index_one (show Future O by simp [Future])
      (show 0 < g.tensor O O by rw [g.clock_unit];exact one_pos)
      ((g.tensor_symm _ _).trans z) nonzero)
  have h : Pure g (fun _ : ℝ => k) (fun _ => A) 0 := ⟨s,freq,n,t⟩
  let a := extract g (fun _ : ℝ => k) (fun _ => A) 0
  have e : g.tensor k a = 0 := h.recognize.1
  have b : A = polar g k a := h.recognize.2
  refine ⟨-g.tensor a a,fun u v => ?_⟩
  rw [b,stress_apply (polar_skew _ _ _),polar_square g n,e]
  simp only [polar_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,g.tensor_symm a k,n,e]
  ring

theorem test (s : Skew g A) (nonzero : k ≠ 0) (n : g.tensor k k = 0)
    (f : Future v) (t : g.tensor v v = 1) :
    stress g A v k = 0 ↔ ∃ j, ∀ a b, stress g A a b = j * g.tensor k a * g.tensor k b := by
  constructor
  · intro h
    obtain ⟨M,r,d⟩ := rest g f t
    have a : M.symm k ≠ 0 := by simpa
    have b : g.tensor (M.symm k) (M.symm k) = 0 := by
      rw [← d,LinearEquiv.apply_symm_apply,n]
    have e : stress g (M.symm.conj A) O (M.symm k) = 0 := by
      rw [carry M d,r,LinearEquiv.apply_symm_apply,h]
    obtain ⟨j,u⟩ := rest_aligned (skew M d s) a b e
    refine ⟨j,fun l m => ?_⟩
    have c := u (M.symm l) (M.symm m)
    rwa [carry M d,← d,← d (M.symm k) (M.symm m),LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at c
  rintro ⟨j,h⟩
  rw [h,n,mul_zero]

end ObserverFlux
end
end Radar.Optics
