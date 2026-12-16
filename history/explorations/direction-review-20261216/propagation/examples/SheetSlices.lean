import SheetRates

/-! Propagate a first order constraint over whole constant-phase
slices of this open half space. No regularity at radius zero
is needed. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

def pointAt (s r : ℝ) := s • S.l + r • S.k

omit [FiniteDimensional ℝ V] in
theorem at_phase (s r : ℝ) : S.α (S.pointAt s r) = s := by
  simp [pointAt,S.kl,S.kk]

omit [FiniteDimensional ℝ V] in
theorem at_radius (s r : ℝ) : S.β (S.pointAt s r) = r := by
  simp [pointAt,S.ll,S.lk]

omit [FiniteDimensional ℝ V] in
theorem at_coord (s r : ℝ) : S.coord (S.pointAt s r) = (s,r) := by
  rw [coord,S.at_phase,S.at_radius]

omit [FiniteDimensional ℝ V] in
theorem at_positive (s : ℝ) {r : ℝ} (b : 0 < r) : S.pointAt s r ∈ S.zone :=
  by simpa only [zone,Set.mem_setOf_eq,S.at_radius] using b

def sectionAt (Q : W → ℝ) (s : ℝ) := Q (S.pointAt s 1)

omit [FiniteDimensional ℝ V] in
theorem section_diff {Q : (ℝ × V) → ℝ} (h : ∀ z ∈ S.zone, DifferentiableAt ℝ Q z) :
    Differentiable ℝ (S.sectionAt Q) := by
  intro s
  have d : DifferentiableAt ℝ (fun y : ℝ => S.pointAt y 1) s :=
    (differentiableAt_id.smul_const S.l).add_const _
  exact (h _ (S.at_positive s one_pos)).comp s d

theorem on_slices {Q : (ℝ × V) → ℝ}
    (h : ∀ z ∈ S.zone, DifferentiableAt ℝ Q z ∧
      ∀ v, S.α v = 0 → (S.frame m).D v Q z = 0)
    (i : x ∈ S.zone) : Q x = S.sectionAt Q (S.α x) := by
  let y := S.pointAt (S.α x) 1
  have a : y ∈ S.zone := S.at_positive _ one_pos
  let γ := fun t : ℝ => y+t • (x-y)
  have inside (t : ℝ) (q : t ∈ Icc (0:ℝ) 1) : γ t ∈ S.zone :=
    (convex_halfSpace_gt (𝕜 := ℝ) S.β.isLinear 0).add_smul_sub_mem a i q
  have e (t : ℝ) (q : t ∈ Icc (0:ℝ) 1) : HasDerivAt (Q ∘ γ) 0 t := by
    have j : HasDerivAt γ (x-y) t := by
      simpa [γ] using (((hasDerivAt_id' t).smul_const (x-y)).const_add y)
    obtain ⟨z,r⟩ := h _ (inside t q)
    have eq : S.α ((S.frame m).back (γ t) (x-y)) = 0 := by
      rw [S.back m (inside t q)]
      simp [S.kP,y,S.at_phase]
    have b := r _ eq
    rw [LocalFrame.D,LocalFrame.onto] at b
    exact b ▸ z.hasFDerivAt.comp_hasDerivAt t j
  obtain ⟨_,_,d⟩ := exists_hasDerivAt_eq_slope (Q ∘ γ) (fun _ => 0) zero_lt_one
    (fun t q => (e t q).continuousAt.continuousWithinAt)
    (fun t q => e t (Ioo_subset_Icc_self q))
  have e₀ : γ 0 = y := by simp [γ]
  have e₁ : γ 1 = x := by unfold γ; module
  simp only [Function.comp_apply,e₀,e₁,sub_zero,div_one] at d
  exact sub_eq_zero.mp d.symm

end Sheet
end
end Radar.Optics
