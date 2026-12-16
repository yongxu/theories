import FrameCurvature

/-! Product rule for the derivative of the reconstructed curvature.
The bracket varies along the frame as well. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {P : Sort*} [Metric.Resolves g P] (p : P)
  {x : U}

theorem product_connection (h : x ∈ F.region) (u v w z : W) :
    F.D u (fun y => F.omega p y v (F.omega p y w z)) x =
      F.D u (F.omega p) x v (F.omega p x w z) +
      F.omega p x v (F.D u (F.omega p) x w z) := by
  have s := F.smooth_omega p h
  rw [F.D_apply (s.clm_apply (contDiffAt_const (c := v)))
    ((s.clm_apply (contDiffAt_const (c := w))).clm_apply (contDiffAt_const (c := z))),
    F.D_fixed s,F.omega_deriv p h]

theorem product_bracket (h : x ∈ F.region) (u v w z : W) :
    F.D u (fun y => F.omega p y (F.bracket y v w) z) x =
      F.D u (F.omega p) x (F.bracket x v w) z +
      F.omega p x (F.D u (fun y => F.bracket y v w) x) z := by
  have s := F.smooth_omega p h
  have t := F.smooth_bracket h v w
  rw [F.D_fixed (s.clm_apply t),F.D_apply s t,ContinuousLinearMap.add_apply]

theorem D_riem (h : x ∈ F.region) (u v w z : W) :
    F.D u (fun y => F.riem p y v w z) x =
      F.D u (F.D v (F.omega p)) x w z - F.D u (F.D w (F.omega p)) x v z +
      (F.D u (F.omega p) x v (F.omega p x w z) +
       F.omega p x v (F.D u (F.omega p) x w z)) -
      (F.D u (F.omega p) x w (F.omega p x v z) +
       F.omega p x w (F.D u (F.omega p) x v z)) -
      (F.D u (F.omega p) x (F.bracket x v w) z +
       F.omega p x (F.D u (fun y => F.bracket y v w) x) z) := by
  have s := F.smooth_omega p h
  have d (i j k : W) :
      ContDiffAt ℝ ∞ (fun y => F.D i (F.omega p) y j k) x :=
    ((F.smooth_D h i s).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have c (i j k : W) :
      ContDiffAt ℝ ∞ (fun y => F.omega p y i (F.omega p y j k)) x :=
    (s.clm_apply contDiffAt_const).clm_apply
      ((s.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have m := (d v w z).sub (d w v z)
  have n := m.add (c v w z)
  have l := n.sub (c w v z)
  have b := (s.clm_apply (F.smooth_bracket h v w)).clm_apply (contDiffAt_const (c := z))
  have dd (i j k : W) : F.D u (fun y => F.D i (F.omega p) y j k) x =
      F.D u (F.D i (F.omega p)) x j k := by
    rw [F.D_fixed ((F.smooth_D h i s).clm_apply contDiffAt_const),
      F.D_fixed (F.smooth_D h i s)]
  unfold riem
  rw [F.D_sub l b,F.D_sub n (c w v z),F.D_add m (c v w z),F.D_sub (d v w z) (d w v z),
    dd,dd,F.product_connection p h,F.product_connection p h,F.product_bracket p h]

def nabla (x : U) (u v w z : W) : W :=
  F.D u (fun y => F.riem p y v w z) x + F.omega p x u (F.riem p x v w z) -
    F.riem p x v w (F.omega p x u z) - F.riem p x (F.omega p x u v) w z -
    F.riem p x v (F.omega p x u w) z

def exterior (x : U) (u v w z : W) : W :=
  F.D u (fun y => F.riem p y v w z) x + F.omega p x u (F.riem p x v w z) -
    F.riem p x v w (F.omega p x u z) - F.riem p x (F.bracket x u v) w z

theorem convert_nabla (x : U) (u v w z : W) :
    F.nabla p x u v w z = F.exterior p x u v w z +
      F.riem p x (F.omega p x u w) v z - F.riem p x (F.omega p x v u) w z := by
  have m := F.first_add p x (F.bracket x u v) (F.omega p x v u) w z
  rw [show F.bracket x u v + F.omega p x v u = F.omega p x u v from
    (sub_eq_iff_eq_add.mp (F.torsion p x u v)).symm] at m
  rw [nabla,exterior,m,F.skew p x v (F.omega p x u w)]
  abel

end
end Radar.LocalFrame
