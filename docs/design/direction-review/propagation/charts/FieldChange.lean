import ConnectionChange

/-! Pull back a constant vector using the adjoint on each tangent
space. This works even if two distinct events have the same image.
Lie brackets of related fields need no calibration. -/
namespace Radar.Overlap
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  (C : Overlap F H) {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)
variable {X Y : U → ℝ × V} {A B : Z → ℝ × V}

theorem related (h : x ∈ F.region)
    (sx : ContDiffAt ℝ ∞ Y x) (sy : ContDiffAt ℝ ∞ B (C.atPoint x))
    (b : ∀ y ∈ F.region, B (C.atPoint y) = C.matrix y (Y y)) (u : W) :
    H.D (C.matrix x u) B (C.atPoint x) =
      F.D u C.matrix x (Y x) + C.matrix x (F.D u Y x) := by
  have eq := F.D_congr h (f := fun y => B (C.atPoint y)) (g := fun y => C.matrix y (Y y)) b u
  rwa [C.chain h sy,F.D_apply (C.regular h) sx] at eq

theorem lie (h : x ∈ F.region)
    (sx : ContDiffAt ℝ ∞ X x) (sy : ContDiffAt ℝ ∞ Y x)
    (sa : ContDiffAt ℝ ∞ A (C.atPoint x)) (sb : ContDiffAt ℝ ∞ B (C.atPoint x))
    (a : ∀ y ∈ F.region, A (C.atPoint y) = C.matrix y (X y))
    (b : ∀ y ∈ F.region, B (C.atPoint y) = C.matrix y (Y y)) :
    H.lie A B (C.atPoint x) = C.matrix x (F.lie X Y x) := by
  rw [LocalFrame.lie,LocalFrame.lie,a x h,b x h,C.related h sx sa a,C.related h sy sb b,
    map_add,map_sub,C.bracket h]
  abel

def pull (_p : g.Basis3 e a b) (u : W) (x : U) : W :=
  Metric.raised e a b ((g.tensor u).comp (C.matrix x).toLinearMap)

theorem smooth_pull (h : x ∈ F.region) (u : W) :
    ContDiffAt ℝ ∞ (C.pull p u) x := by
  have s (v : W) : ContDiffAt ℝ ∞ (fun y => g.tensor u (C.matrix y v) • v) x :=
    (p.linear_smooth (g.tensor u) ((C.regular h).clm_apply contDiffAt_const)).smul contDiffAt_const
  exact (((s (1,0)).sub (s (0,e))).sub (s (0,a))).sub (s (0,b))

namespace Calibrated
variable {C} (c : C.Calibrated g)
include c

theorem undo (h : x ∈ F.region) (u : W) :
    C.pull p (C.matrix x u) x = u := by
  apply g.nondegenerate
  intro v
  rw [pull,p.lower]
  exact c.iso h u v

theorem pull_at (h : x ∈ F.region) (u : W) : C.matrix x (C.pull p u x) = u := by
  obtain ⟨v,rfl⟩ := c.surjective p h u
  rw [c.undo p h]

theorem cov_change (h : x ∈ F.region)
    (sx : ContDiffAt ℝ ∞ Y x) (sy : ContDiffAt ℝ ∞ B (C.atPoint x))
    (a : A (C.atPoint x) = C.matrix x (X x))
    (b : ∀ y ∈ F.region, B (C.atPoint y) = C.matrix y (Y y)) :
    H.covariant q A B (C.atPoint x) = C.matrix x (F.covariant p X Y x) := by
  rw [LocalFrame.covariant,LocalFrame.covariant,a,b x h,C.related h sx sy b,map_add,
    c.transform p q h]
  abel

theorem twice (h : x ∈ F.region) (u v w : W) :
    H.covariant q (fun _ => u) (H.covariant q (fun _ => v) (fun _ => w)) (C.atPoint x) =
    C.matrix x (F.covariant p (C.pull p u) (F.covariant p (C.pull p v) (C.pull p w)) x) := by
  apply c.cov_change p q h
  · exact F.smooth_covariant p h (C.smooth_pull p h v) (C.smooth_pull p h w)
  · exact H.smooth_covariant q (C.inside _ h) contDiffAt_const contDiffAt_const
  · exact (c.pull_at p h u).symm
  · intro y hy
    exact c.cov_change p q hy (C.smooth_pull p hy w) contDiffAt_const
      (c.pull_at p hy v).symm (fun _ t => (c.pull_at p t w).symm)

end Calibrated
end
end Radar.Overlap
