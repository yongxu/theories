import RayOffset

/-! If expansion does not cover the whole transverse
space, fix any nonzero missing direction once for the whole
region. It receives no tidal response from Ricci. -/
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

local notation "Y" => (S.raisedRic m)
local notation "Z" => (S.sideRic m)
local notation "C" => (S.offset m A κ)

structure Passive (S : Sheet g) (w : W) : Prop where
  first : S.α w = 0
  second : S.β w = 0
  missing : S.P w = 0
  norm : g.tensor w w < 0

omit [FiniteDimensional ℝ V] in
theorem absent (n : ¬ S.Full) : ∃ w, S.Passive w := by
  obtain ⟨v,a⟩ := not_forall.mp n
  let w := v - S.visible v
  have u : S.α w = 0 := by simp [w,visible,S.axis_apply,S.kP,S.kk,S.kl]
  have b : S.β w = 0 := by simp [w,visible,S.axis_apply,S.lP,S.lk,S.ll]
  have f : w ≠ 0 := sub_ne_zero.mpr (Ne.symm a)
  exact ⟨w,u,b,by simp [w,visible,S.axis_apply,S.pk,S.pl,S.proj],
    normal_strict u b f⟩

omit [FiniteDimensional ℝ V] in
theorem Passive.quiet (n : S.Passive w) (m : Potential) (x : W) :
    S.raisedRic m x w = 0 := by
  simp [raisedRic,S.axis_apply,n.first,n.second,n.missing]

theorem active_pos (S : Sheet g) : 0 < S.active := by
  rw [S.active_rank,Nat.cast_pos]
  have a : S.a ≠ 0 := by
    intro h
    have t := S.aa
    rw [h,map_zero] at t
    norm_num at t
  haveI : Nontrivial (LinearMap.range S.P) :=
    ⟨⟨⟨S.a,S.a,S.pa⟩,0,fun h => a (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

theorem Interacts.diagonal (h : S.Interacts m A κ) (i : x ∈ S.zone) (v : W) :
    g.tensor (Y x v) v = -κ * g.tensor (A x v) (A x v) + C x * g.tensor v v := by
  rw [h.decompose i]
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.id_apply,map_add,map_smul,smul_eq_mul,(h.free x i).1 (A x v)]
  ring

theorem Interacts.active (h : S.Interacts m A κ) (i : x ∈ S.zone) :
    Z x = C x + κ * g.tensor (A x S.a) (A x S.a) := by
  have e := h.diagonal i S.a
  have a := S.aa
  unfold pol at a
  rw [S.raised_a,map_smul,LinearMap.smul_apply,smul_eq_mul,a] at e
  linarith

theorem Interacts.passive (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (n : S.Passive w) : C x = κ * g.tensor (A x w) (A x w) / g.tensor w w := by
  have e := h.diagonal i w
  rw [n.quiet,map_zero,LinearMap.zero_apply] at e
  rw [eq_div_iff n.norm.ne]
  linarith

end Sheet
end
end Radar.Optics
