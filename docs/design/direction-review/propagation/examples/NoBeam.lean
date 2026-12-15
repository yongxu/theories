import SeparatePowers

/-! Sideways force in the expanding space precludes a
radiative contribution to the radial reading. In particular,
a null wave cannot fake a nonzero magnetic reading. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open Source Extra
variable {S : Sheet g} {m : Potential} {κ Λ : ℝ}
  {A : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {T : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "q" => (S.electric A)

variable {y : ℝ × V}
local notation "Y" => (S.raisedRic m)
local notation "G" => (S.baseRic m)
local notation "Z" => (S.sideRic m)
local notation "C" => (S.offset m A κ)
local notation "M" => (S.magnetic A)
local notation "N" => (Module.finrank ℝ (LinearMap.range S.P))

omit [FiniteDimensional ℝ V] in
theorem l_component (S : Sheet g) (s : Skew g B) :
    S.α (B S.l) = - S.β (B S.k) := by
  rw [α,β,g.tensor_symm S.k,s.swap,g.tensor_symm (B S.k)]

omit [FiniteDimensional ℝ V] in
theorem raised_l (S : Sheet g) (m : Potential) (x : W) :
    S.raisedRic m x S.l = S.beamRic m x • S.k + S.baseRic m x • S.l := by
  simp [raisedRic,S.axis_apply,S.kl,S.ll,S.pl]

theorem Interacts.l_image (h : S.Interacts m A κ) (i : x ∈ S.zone) :
    S.beamRic m x = -κ * g.tensor (A x S.l) (A x S.l) := by
  have e := h.diagonal i S.l
  have t := S.ll
  have a := S.kl
  unfold α at a
  unfold β at t
  rw [S.raised_l,map_add,LinearMap.add_apply,map_smul,map_smul,
    LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,t,a] at e
  linarith only [e]

theorem Interacts.beam_zero (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (b : M x ≠ 0) : S.beamRic m x = 0 := by
  have s := (h.free x i).1
  have z : S.β (A x S.l) = 0 := (g.tensor_symm _ _).trans (s.diagonal _)
  have l : S.α (A x S.l) = -q x := S.l_component s
  by_cases a : q x = 0
  · have f : S.Full := by
      by_contra n
      apply b
      have e := h.hidden_balance n i
      rw [a] at e
      change -imageSquare g A S.a x = 0
      linarith
    have ne : Z x ≠ G x := by
      rw [h.active i,offset,a]
      intro t
      have c : κ * imageSquare g A S.a x = 0 := by
        unfold imageSquare
        linarith
      exact b (neg_eq_zero.mpr ((mul_eq_zero.mp c).resolve_left h.positive.ne'))
    have u := congrArg S.P (h.commute i S.l)
    rw [S.raised_l] at u
    simp only [raisedRic,LinearMap.add_apply,LinearMap.smul_apply,smulRight_apply,
      S.axis_apply,map_add,map_smul,S.pk,S.pl,S.proj,h.aligned i,
      smul_zero,zero_add,add_zero] at u
    have p : S.P (A x S.l) = 0 :=
      (smul_eq_zero.mp (by rw [sub_smul,u,sub_self] :
        (Z x - G x) • S.P (A x S.l) = 0)).resolve_left (sub_ne_zero.mpr ne)
    have t := f (A x S.l)
    simp only [visible,LinearMap.add_apply,S.axis_apply,z,l,a,neg_zero,p,
      zero_smul,add_zero] at t
    rw [h.l_image i,t.symm,map_zero,mul_zero]
  have u : g.tensor (Y x S.l) (A x S.l) = 0 := by
    have c : g.tensor (Y x (A x S.l)) S.l = g.tensor (Y x S.l) (A x S.l) := by
      rw [S.lower_Ric,S.lower_Ric,S.contracted,S.contracted,S.h_sym _ S.l]
      ring
    rw [h.commute i,s (Y x S.l) S.l] at c
    linarith only [c]
  unfold α at l
  unfold β at z
  rw [S.raised_l,map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,l,z,mul_zero,add_zero] at u
  exact (mul_eq_zero.mp u).resolve_right (neg_ne_zero.mpr a)

end Sheet
end
end Radar.Optics
