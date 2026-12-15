import SheetRates

/-! Obtain the frame bracket by differentiation. The derivative
of the profile itself cancels from the antisymmetric part. -/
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

def Δ (x u : W) := -S.δ x*S.R m x u
def Γ (x u : W) := -S.J m x*S.α u - (S.c m x + S.b m x)*S.R m x u

theorem c_smooth (h : x ∈ S.zone) : ContDiffAt ℝ ∞ (S.c m) x :=
  (S.delta_smooth h).neg.mul (S.B_smooth m h)

theorem D_c (h : x ∈ S.zone) (u : W) :
    (S.frame m).D u (S.c m) x = S.Γ m x u := by
  have a := S.point m ((S.B_smooth m h).differentiableAt (by simp)) u
  have d := S.point m ((S.delta_smooth h).differentiableAt (by simp)) u
  have z := S.point m ((S.c_smooth m h).differentiableAt (by simp)) u
  rw [z.unique (d.neg.mul a),S.D_B m h,S.D_delta m h]
  simp only [Pi.neg_apply,zero_smul,add_zero,Γ,J,← S.scaled,c]
  ring

theorem D_vec (h : x ∈ S.zone) (u v : W) :
    (S.frame m).D u (S.frame m).vec x v =
      (-((S.frame m).D u (S.B m) x) * S.α v) • S.k + S.Δ m x u • S.P v := by
  have k := S.point m ((S.B_smooth m h).differentiableAt (by simp)) u
  have d := S.point m ((S.delta_smooth h).differentiableAt (by simp)) u
  have s : ContDiffAt ℝ ∞ (S.frame m).vec x := (S.frame m).smooth _ h
  have a := S.point m ((s.clm_apply (contDiffAt_const (c := v))).differentiableAt (by simp)) u
  have z := (((k.mul_const (S.α v)).smul_const S.k).const_sub v).add
    ((d.sub_const 1).smul_const (S.P v))
  have i := a.unique (z.congr_of_eventuallyEq (by
    have c : ContinuousAt (fun t : ℝ => x+t • (S.frame m).vec x u) 0 := by fun_prop
    filter_upwards [c.eventually (by simpa using S.open_zone.mem_nhds h :
      ∀ᶠ y in 𝓝 (x+(0:ℝ) • (S.frame m).vec x u), y ∈ S.zone)] with _ j using S.vec m j v))
  rw [(S.frame m).D_fixed s,S.D_delta m h] at i
  rw [i,Δ]
  module

theorem moving_basis (h : x ∈ S.zone) (u v : W) :
    (S.frame m).back x ((S.frame m).D u (S.frame m).vec x v) =
    (-((S.frame m).D u (S.B m) x) * S.α v) • S.k - S.R m x u • S.P v := by
  have k : (S.frame m).back x S.k = S.k := by
    rw [S.back m h]
    simp [S.kk,S.pk]
  have q : (S.frame m).back x (S.P v) = S.β x • S.P v := by
    rw [S.back m h,S.kP,S.proj]
    module
  have f : S.Δ m x u * S.β x = -S.R m x u := by
    rw [Δ]
    linear_combination -(S.R m x u) * S.cancels h
  rw [S.D_vec m h,map_add,map_smul,k,map_smul,q,smul_smul,f,neg_smul,sub_eq_add_neg]

theorem bracket (h : x ∈ S.zone) (u v : W) :
    (S.frame m).bracket x u v =
      (S.b m x * (S.α u*S.β v - S.β u*S.α v)) • S.k -
        S.R m x u • S.P v + S.R m x v • S.P u := by
  rw [LocalFrame.bracket,map_sub,S.moving_basis m h,S.moving_basis m h,
    S.D_B m h,S.D_B m h,speed,speed]
  module

end Sheet
end
end Radar.Optics
