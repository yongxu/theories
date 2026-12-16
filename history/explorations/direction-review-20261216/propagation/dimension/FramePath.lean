import SmallChanges
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finitely many active directions per apparatus path. Compactness is
needed only on its unit sphere. A path can be replaced locally by
operations with no antipodal vector. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

open Filter Set Topology

def Reach (e : V) (P : V →ₗ[ℝ] V) :=
  ∃ (f : g.Frame e) (U : Submodule ℝ V), FiniteDimensional ℝ U ∧
    (∀ t x, f.atTime t x - x ∈ U) ∧ f.atTime 1 = P

variable {g} {e : V} {P : V →ₗ[ℝ] V}

theorem Frame.length (f : g.Frame e) (t : ℝ) (x : V) : ‖f.atTime t x‖ = ‖x‖ := by
  have h := f.iso t x x
  rw [g.square,g.square] at h
  nlinarith [norm_nonneg x,norm_nonneg (f.atTime t x)]

theorem Frame.nearby (f : g.Frame e) (U : Submodule ℝ V) [FiniteDimensional ℝ U]
    (support : ∀ t x, f.atTime t x - x ∈ U) (s : ℝ) :
    ∀ᶠ t in 𝓝 s, ∀ x, f.atTime t x = -f.atTime s x → x = 0 := by
  obtain ⟨T,_,fin,net⟩ := (isCompact_sphere (0 : U) 1).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/2)
  have good : ∀ᶠ t in 𝓝 s, ∀ y ∈ T, ‖f.atTime t y.val - f.atTime s y.val‖ < 1 := by
    rw [fin.eventually_all]
    intro y _
    exact ((f.tracks y.val).sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [good] with t close x rev
  by_contra nx
  have xu : x ∈ U := by
    have b := U.add_mem (support t x) (support s x)
    rw [rev] at b
    convert U.smul_mem (-1/2 : ℝ) b using 1
    module
  have unit_norm : ‖unit x‖ = 1 := by
    rw [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx)
  let u : U := ⟨unit x,U.smul_mem _ xu⟩
  have hu : u ∈ Metric.sphere (0:U) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact unit_norm
  obtain ⟨y,h⟩ := mem_iUnion.mp (net hu)
  obtain ⟨hy,near⟩ := mem_iUnion.mp h
  rw [Metric.mem_ball,dist_eq_norm] at near
  have e : ‖unit x - y.val‖ < 1/2 := near
  have b (z : ℝ) : ‖f.atTime z (unit x) - f.atTime z y.val‖ < 1/2 := by
    rw [← map_sub,f.length]
    exact e
  have r : f.atTime t (unit x) = -f.atTime s (unit x) := by
    rw [unit,map_smul,map_smul,rev,smul_neg]
  have a : ‖f.atTime t (unit x) - f.atTime s (unit x)‖ = 2 := by
    rw [r,show -f.atTime s (unit x) - f.atTime s (unit x) =
        -(f.atTime s (unit x) + f.atTime s (unit x)) by abel,norm_neg,← two_smul ℝ,norm_smul,f.length,unit_norm]
    norm_num
  have m := dist_triangle (f.atTime t (unit x)) (f.atTime t y.val) (f.atTime s (unit x))
  have n := dist_triangle (f.atTime t y.val) (f.atTime s y.val) (f.atTime s (unit x))
  simp only [dist_eq_norm] at m n
  rw [norm_sub_rev (f.atTime s y.val)] at n
  linarith [b s,b t,close y hy]

theorem Reach.turn (h : g.Reach e P) : g.Turn e P := by
  obtain ⟨f,U,finite,sub,rfl⟩ := h
  let A := {t | g.Turn e (f.atTime t)}
  have localEq (s : ℝ) : ∀ᶠ t in 𝓝 s, t ∈ A ↔ s ∈ A := by
    filter_upwards [f.nearby U sub s] with t c
    exact ⟨fun p => transfer p (f.iso s) (f.axis s) (sub t) (sub s)
      (fun x z => c x (by rw [z,neg_neg])),
      fun p => transfer p (f.iso t) (f.axis t) (sub s) (sub t) c⟩
  have both : IsClopen A := by
    constructor
    · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
      exact fun s h => (localEq s).mono (fun _ b => fun p => h (b.mp p))
    · rw [isOpen_iff_mem_nhds]
      exact fun s h => (localEq s).mono (fun _ b => b.mpr h)
  have rest : (0:ℝ) ∈ A := by
    show g.Turn e (f.atTime 0)
    rw [show f.atTime 0 = LinearMap.id from LinearMap.ext f.start]
    exact .still
  exact (show (1:ℝ) ∈ A from (both.eq_univ ⟨_,rest⟩).symm ▸ Set.mem_univ _)

end
end Radar.Metric
