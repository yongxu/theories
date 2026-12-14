import FrameCurvature

/-! Allow tangent vectors to vary from event to event. The Lie
bracket is calculated before any connection is used. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : U} {X Y Z : U → ℝ × V}

def lie (X Y : U → W) (x : U) : W :=
  F.D (X x) Y x - F.D (Y x) X x + F.bracket x (X x) (Y x)

theorem ordinary_bracket (h : x ∈ F.region)
    (a : ContDiffAt ℝ ∞ X x) (b : ContDiffAt ℝ ∞ Y x) :
    F.vec x (F.lie X Y x) =
      F.D (X x) (fun y => F.vec y (Y y)) x - F.D (Y x) (fun y => F.vec y (X y)) x := by
  have s : ContDiffAt ℝ ∞ F.vec x := F.smooth _ h
  rw [lie,map_add,map_sub,F.bracket_eq,F.D_apply s b,F.D_apply s a]
  abel

def covariant (X Y : U → W) (x : U) := F.D (X x) Y x + F.omega p x (X x) (Y x)

theorem torsion_action (X Y : U → W) (x : U) :
    F.covariant p X Y x - F.covariant p Y X x = F.lie X Y x := by
  rw [covariant,covariant,lie,← F.torsion p x (X x) (Y x)]
  abel

theorem vary_direction (h : x ∈ F.region) (c : ContDiffAt ℝ ∞ Z x) :
    ContDiffAt ℝ ∞ (fun y => (fderiv ℝ Z y).comp (F.vec y)) x :=
  (c.fderiv_right (m := ∞) (by simp)).clm_comp (F.smooth _ h)

theorem smooth_covariant (h : x ∈ F.region)
    (a : ContDiffAt ℝ ∞ X x) (b : ContDiffAt ℝ ∞ Y x) :
    ContDiffAt ℝ ∞ (F.covariant p X Y) x :=
  ((F.vary_direction h b).clm_apply a).add (((F.smooth_omega p h).clm_apply a).clm_apply b)

theorem D_direction (h : x ∈ F.region) (b : ContDiffAt ℝ ∞ Y x)
    (c : ContDiffAt ℝ ∞ Z x) (u : W) :
    F.D u (fun y => F.D (Y y) Z y) x =
      F.D u (F.D (Y x) Z) x + F.D (F.D u Y x) Z x := by
  have s := F.vary_direction h c
  have fixed := F.D_fixed s u (Y x)
  have q := F.D_apply s b u
  rw [← fixed] at q
  exact q

theorem D_covariant (h : x ∈ F.region) (b : ContDiffAt ℝ ∞ Y x)
    (c : ContDiffAt ℝ ∞ Z x) (u : W) :
    F.D u (F.covariant p Y Z) x =
      F.D u (F.D (Y x) Z) x + F.D (F.D u Y x) Z x +
      (F.D u (F.omega p) x (Y x) (Z x) + F.omega p x (F.D u Y x) (Z x) +
        F.omega p x (Y x) (F.D u Z x)) := by
  have s := F.smooth_omega p h
  have m := F.D_add ((F.vary_direction h c).clm_apply b) ((s.clm_apply b).clm_apply c) u
  have t := F.D_apply (s.clm_apply b) c u
  rw [F.D_apply s b,ContinuousLinearMap.add_apply] at t
  rw [t] at m
  exact m.trans (congrArg (· + _) (F.D_direction h b c u))

theorem commutator_covariant (h : x ∈ F.region)
    (a : ContDiffAt ℝ ∞ X x) (b : ContDiffAt ℝ ∞ Y x) (c : ContDiffAt ℝ ∞ Z x) :
    F.covariant p X (F.covariant p Y Z) x - F.covariant p Y (F.covariant p X Z) x -
      F.covariant p (F.lie X Y) Z x = F.riem p x (X x) (Y x) (Z x) := by
  change F.D (X x) (F.covariant p Y Z) x + F.omega p x (X x) (F.covariant p Y Z x) -
    (F.D (Y x) (F.covariant p X Z) x + F.omega p x (Y x) (F.covariant p X Z x)) -
    F.covariant p (F.lie X Y) Z x = _
  rw [F.D_covariant p h b c,F.D_covariant p h a c]
  have t := F.commutator h c (X x) (Y x)
  rw [sub_eq_iff_eq_add] at t
  rw [t]
  simp only [covariant,lie,riem,D,map_add,map_sub,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
  abel

end
end Radar.LocalFrame
