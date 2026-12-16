import CurvedPulse
import TwoGates

/-! A receiver uses its own clock. The phase parameter is only
used in the proof. Corresponding events at the two receivers must
be connected along a generator, with no preferred affine speed. -/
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

def Channel (F : LocalFrame U (ℝ × V)) (g : Metric V) (s : U → ℝ) (K A : U → W)
    (x y : U) :=
  ∃ γ : ℝ → U, γ 0 = x ∧ γ 1 = y ∧ ContinuousOn γ (Icc 0 1) ∧
    (∀ t ∈ Icc (0:ℝ) 1, OpenBeam F g s K A (γ t)) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, ∃ c : ℝ, HasDerivAt γ (c • F.vec (γ t) (K (γ t))) t

structure Detector (F : LocalFrame U (ℝ × V)) (g : Metric V) (s : U → ℝ) (K A : U → W)
    (X : ℝ → U) (C B : ℝ → ℝ) : Prop where
  encounters : ∀ t ∈ Ioo (0:ℝ) 1, s (X t) = t
  clock : ContinuousOn C (Icc 0 1)
  record : ContinuousOn B (Icc 0 1)
  reads : ∀ t ∈ Ioo (0:ℝ) 1, ∃ (c : ℝ) (v : W), 0 < c ∧ 0 < v.1 ∧ g.tensor v v = 1 ∧
    HasDerivAt X (c • F.vec (X t) v) t ∧ HasDerivAt C c t ∧
    HasDerivAt B (c * Real.sqrt (energy g K A (X t) v)) t

variable [FiniteDimensional ℝ V]

theorem Channel.equal (p : Channel F g s K A x y)
    (other : Module.finrank ℝ (W) ≠ 4) : level g A x = level g A y := by
  obtain ⟨γ,rfl,rfl,c,d,z⟩ := p
  have h (i) (e : i ∈ Ioo (0:ℝ) 1) : HasDerivAt (level g A ∘ γ) 0 i := by
    obtain ⟨b,w⟩ := z i e
    obtain ⟨f,r⟩ := (d i (Ioo_subset_Icc_self e)).propagates other
    have q := f.hasFDerivAt.comp_hasDerivAt i w
    rw [map_smul,← LocalFrame.D,r,smul_zero] at q
    exact q
  have k : ContinuousOn (level g A ∘ γ) (Icc 0 1) := fun t i =>
    (((d t i).propagates other).1.continuousAt.comp_continuousWithinAt (c t i))
  obtain ⟨_,_,w⟩ := exists_hasDerivAt_eq_slope (level g A ∘ γ) (fun _ => 0) zero_lt_one k h
  simp only [Function.comp_apply,sub_zero,div_one] at w
  exact (sub_eq_zero.mp w.symm).symm

omit [FiniteDimensional ℝ V] in
theorem normalized (h : Fronts F g s K (X t)) (p : ∀ u ∈ Ioo (0:ℝ) 1, s (X u) = u)
    (i : t ∈ Ioo (0:ℝ) 1) {c : ℝ} (d : HasDerivAt X (c • F.vec (X t) v) t) :
    c * g.tensor (K (X t)) v = 1 := by
  have r := (h.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t d
  rw [map_smul,smul_eq_mul,← LocalFrame.D,h.2.self_of_nhds] at r
  exact r.unique ((hasDerivAt_id' t).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds i] with z j using p z j))

theorem magnitude (h : PulseAt F g s K A x Ω L M) {c : ℝ} (m : 0 < c)
    (d : c*g.tensor (K x) v = 1) :
    c * Real.sqrt (energy g K A x v) = Real.sqrt (level g A x) := by
  rw [h.power,← Real.sqrt_sq m.le,← Real.sqrt_mul (sq_nonneg _),mul_left_comm,← mul_pow,d,
    one_pow,mul_one]

omit [FiniteDimensional ℝ V] in
theorem Detector.ticks (p : Detector F g s K A X C B) : StrictMonoOn C (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.clock
  rw [interior_Icc]
  intro z i
  obtain ⟨c,_,m,_,_,_,d,_⟩ := p.reads z i
  rw [d.deriv]
  exact m

omit [FiniteDimensional ℝ V] in
theorem Detector.elapsed (p : Detector F g s K A X C B) : C 0 < C 1 :=
  p.ticks (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

end
end Radar.Optics
