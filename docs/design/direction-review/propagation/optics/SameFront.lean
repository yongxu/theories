import CurvedTest
import RecognizeWave

/-! Consistency checks on the physical interpretation. A generator
remains on a single front and the counter never takes the square root
of a negative energy on the modeled pulse. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {k l a u v : ℝ × V} {L M : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {θ : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {x : U}
  {F : LocalFrame U (ℝ × V)} {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {K A : U → ℝ × V} {s : U → ℝ}

open Maxwell.Cone
variable {X Y : ℝ → U} {C B H N : ℝ → ℝ} {t z : ℝ} {y : U}

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem PulseAt.nonneg (p : PulseAt F g s K A x Ω L M) : 0 ≤ level g A x := by
  have n := p.null.self_of_nhds
  have t := p.side.self_of_nhds
  have r : (K x).1 ≠ 0 := by
    intro e
    have z : (K x).2 = 0 := by
      rw [Metric.tensor_apply,g.square,e,zero_mul,zero_sub,neg_eq_zero,sq_eq_zero_iff,
        norm_eq_zero] at n
      exact n
    obtain ⟨l,h⟩ := p.regular
    rw [Metric.tensor_apply,e,z,map_zero,LinearMap.zero_apply,zero_mul,sub_zero] at h
    exact zero_ne_one h
  let b := (A x).1/(K x).1
  let v := A x - b • K x
  have h : v.1 = 0 := by
    change (A x).1 - b*(K x).1 = 0
    unfold b
    rw [div_mul_cancel₀ _ r,sub_self]
  have eq : g.tensor v v = g.tensor (A x) (A x) := by
    simp [v,g.tensor_symm (A x) (K x),t,n]
  rw [level,← eq,Metric.tensor_apply,h,zero_mul,zero_sub,neg_neg,g.square]
  exact sq_nonneg _

theorem PulseAt.energy_nonneg (p : PulseAt F g s K A x Ω L M) (v : W) :
    0 ≤ energy g K A x v := by rw [p.power];exact mul_nonneg p.nonneg (sq_nonneg _)

omit [FiniteDimensional ℝ V] in
theorem Channel.same_front (p : Channel F g s K A x y) : s x = s y := by
  obtain ⟨γ,rfl,rfl,c,d,z⟩ := p
  have q (t) (i : t ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ s (γ t) := by
    obtain ⟨_,_,_,_,h,_⟩ := d t i
    exact h.phase.1.differentiableAt (by simp)
  have a (t) (i : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (s ∘ γ) 0 t := by
    have j := Ioo_subset_Icc_self i
    obtain ⟨b,w⟩ := z _ i
    obtain ⟨_,_,_,_,h,_⟩ := d t j
    have e := (q t j).hasFDerivAt.comp_hasDerivAt t w
    rw [map_smul,← LocalFrame.D,h.phase.2.self_of_nhds,h.null.self_of_nhds,smul_zero] at e
    exact e
  have b : ContinuousOn (s ∘ γ) (Icc 0 1) := fun t i =>
    (q t i).continuousAt.comp_continuousWithinAt (c t i)
  obtain ⟨_,_,w⟩ := exists_hasDerivAt_eq_slope (s ∘ γ) (fun _ => 0) zero_lt_one b a
  simp only [Function.comp_apply,sub_zero,div_one] at w
  exact (sub_eq_zero.mp w.symm).symm

end
end Radar.Optics
