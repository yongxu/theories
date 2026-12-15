import SmoothConnection

/-! The curvature on constant frame vectors, including the bracket
correction when the frame is not a coordinate frame. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {P : Sort*} [Metric.Resolves g P] (p : P)
  {x : U}

def riem (x : U) (u v w : W) : W :=
  F.D u (F.omega p) x v w - F.D v (F.omega p) x u w +
  F.omega p x u (F.omega p x v w) - F.omega p x v (F.omega p x u w) -
  F.omega p x (F.bracket x u v) w

theorem smooth_riem (h : x ∈ F.region) (u v w : W) :
    ContDiffAt ℝ ∞ (fun y => F.riem p y u v w) x := by
  have s := F.smooth_omega p h
  have d (i j k : W) :
      ContDiffAt ℝ ∞ (fun y => F.D i (F.omega p) y j k) x :=
    ((F.smooth_D h i s).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have c (i j k : W) :
      ContDiffAt ℝ ∞ (fun y => F.omega p y i (F.omega p y j k)) x :=
    (s.clm_apply contDiffAt_const).clm_apply
      ((s.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  exact ((((d u v w).sub (d v u w)).add (c u v w)).sub (c v u w)).sub
    ((s.clm_apply (F.smooth_bracket h u v)).clm_apply contDiffAt_const)

theorem skew (x : U) (u v w : W) : F.riem p x u v w = -F.riem p x v u w := by
  rw [riem,riem,F.bracket_skew x v u,map_neg,ContinuousLinearMap.neg_apply]
  abel

theorem first_add (x : U) (u v w z : W) :
    F.riem p x (u+v) w z = F.riem p x u w z + F.riem p x v w z := by
  simp only [riem,D,bracket_add,map_add,ContinuousLinearMap.add_apply]
  abel

theorem first_smul (x : U) (r : ℝ) (u v w : W) :
    F.riem p x (r • u) v w = r • F.riem p x u v w := by
  simp only [riem,D,bracket_smul,map_smul,ContinuousLinearMap.smul_apply,smul_add,smul_sub]

theorem second_add (x : U) (u v w z : W) :
    F.riem p x u (v+w) z = F.riem p x u v z + F.riem p x u w z := by
  rw [F.skew,F.first_add,F.skew p x u v,F.skew p x u w,neg_add]

theorem second_smul (x : U) (r : ℝ) (u v w : W) :
    F.riem p x u (r • v) w = r • F.riem p x u v w := by
  rw [F.skew,F.first_smul,F.skew p x u v,smul_neg]

theorem third_add (x : U) (u v w z : W) :
    F.riem p x u v (w+z) = F.riem p x u v w + F.riem p x u v z := by
  simp only [riem,map_add]
  abel

theorem third_smul (x : U) (r : ℝ) (u v w : W) :
    F.riem p x u v (r • w) = r • F.riem p x u v w := by
  simp only [riem,map_smul,smul_add,smul_sub]

theorem first_bianchi (h : x ∈ F.region) (u v w : W) :
    F.riem p x u v w + F.riem p x v w u + F.riem p x w u v = 0 := by
  have expand (i j k : W) :
      F.changeBracket x i j k =
      F.D i (F.omega p) x j k - F.D i (F.omega p) x k j +
      (F.omega p x i (F.omega p x j k) - F.omega p x i (F.omega p x k j) -
        F.omega p x (F.bracket x j k) i) := by
    have s := F.smooth_omega p h
    have d (r t : W) : ContDiffAt ℝ ∞ (fun y => F.omega p y r t) x :=
      (s.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    rw [changeBracket,← F.torsion p x i (F.bracket x j k)]
    have eq (y : U) : F.bracket y j k = F.omega p y j k - F.omega p y k j :=
      (F.torsion p _ _ _).symm
    rw [show (fun y => F.bracket y j k) =
      (fun y => F.omega p y j k - F.omega p y k j) from funext eq,
      F.D_sub (d _ _) (d _ _),F.omega_deriv p h,F.omega_deriv p h]
    rw [← map_sub,F.torsion p x j k]
  have J := F.jacobi h u v w
  rw [expand,expand,expand] at J
  refine Eq.trans ?_ J
  unfold riem
  abel

end
end Radar.LocalFrame
