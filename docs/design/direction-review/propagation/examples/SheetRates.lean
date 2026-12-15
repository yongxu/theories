import SheetFrame

/-! Differentiate the two metric coefficients in the measured
frame. The two independent partial derivatives enter separately. -/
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

def R (x : W) := S.δ x • S.β + S.c m x • S.α
def Z (x : W) := S.δ x • S.l + S.c m x • S.k
def speed (x u : W) := S.β u - S.B m x * S.α u

omit [FiniteDimensional ℝ V] in
theorem R_apply (x u : W) : S.R m x u = S.δ x*S.β u + S.c m x*S.α u := rfl

omit [FiniteDimensional ℝ V] in
theorem scaled (x u : W) : S.δ x * S.speed m x u = S.R m x u := by
  rw [speed,S.R_apply,c]
  ring

theorem D_phase (h : x ∈ S.zone) (u : W) : (S.frame m).D u S.α x = S.α u := by
  have d : HasFDerivAt S.α S.α.toContinuousLinearMap x := S.α.toContinuousLinearMap.hasFDerivAt
  rw [LocalFrame.D,d.fderiv,S.vec m h,coe_toContinuousLinearMap']
  simp [S.kk,S.kP]

theorem D_radius (h : x ∈ S.zone) (u : W) :
    (S.frame m).D u S.β x = S.speed m x u := by
  have d : HasFDerivAt S.β S.β.toContinuousLinearMap x := S.β.toContinuousLinearMap.hasFDerivAt
  rw [LocalFrame.D,d.fderiv,S.vec m h,coe_toContinuousLinearMap']
  simp [S.lk,S.lP,speed]

theorem point {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : (ℝ × V) → Y}
    (d : DifferentiableAt ℝ f x) (u : W) :
    HasDerivAt (fun t : ℝ => f (x+t • (S.frame m).vec x u)) ((S.frame m).D u f x) 0 := by
  have a : HasDerivAt (fun t : ℝ => x+t • (S.frame m).vec x u) ((S.frame m).vec x u) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const ((S.frame m).vec x u)).const_add x)
  exact d.hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp)

theorem D_delta (h : x ∈ S.zone) (u : W) :
    (S.frame m).D u S.δ x = -S.δ x * S.R m x u := by
  have d := S.point m (S.beta_smooth.differentiable (by simp) x) u
  have t := S.point m ((S.delta_smooth h).differentiableAt (by simp)) u
  rw [t.unique (d.inv (by simpa using (show 0 < S.β x from h).ne')),
    S.D_radius m h,← S.scaled]
  simp only [zero_smul,add_zero,δ]
  ring

theorem D_profile {f : ℝ → ℝ} (a : DifferentiableAt ℝ f (S.α x)) (h : x ∈ S.zone) (u : W) :
    (S.frame m).D u (fun y => f (S.α y)) x = deriv f (S.α x) * S.α u := by
  have d := S.alpha_smooth.differentiable (by simp) x
  have k := a.hasDerivAt.comp_of_eq 0 (S.point m d u) (by simp)
  have v := S.point m (a.comp x d) u
  rw [← S.D_phase m h u]
  exact v.unique k

open PotentialData

theorem D_coord {F : ℝ × ℝ → ℝ} (h : x ∈ S.zone) (d : DifferentiableAt ℝ F (S.coord x))
    (u : W) :
    (S.frame m).D u (fun y => F (S.coord y)) x =
      du F (S.coord x) * S.α u + dr F (S.coord x) * S.speed m x u := by
  have a := S.alpha_smooth.differentiable (by simp) x
  have b := S.beta_smooth.differentiable (by simp) x
  have j := (S.point m a u).prodMk (S.point m b u)
  have k := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 j (by simp [coord])
  rw [S.D_phase m h,S.D_radius m h,PotentialData.split] at k
  exact (S.point m (d.comp x (a.prodMk b)) u).unique k

theorem D_B (h : x ∈ S.zone) (u : W) :
    (S.frame m).D u (S.B m) x =
      du m.value (S.coord x) * S.α u + S.b m x * S.speed m x u :=
  S.D_coord m h ((m.smooth (S.coord x) h).differentiableAt (by simp)) u

def slope (x u : W) :=
  du (dr m.value) (S.coord x) * S.α u + S.bb m x * S.speed m x u

theorem D_b (h : x ∈ S.zone) (u : W) :
    (S.frame m).D u (S.b m) x = S.slope m x u :=
  S.D_coord m h ((m.smooth_b (z := S.coord x) h).differentiableAt (by simp)) u

end Sheet
end
end Radar.Optics
