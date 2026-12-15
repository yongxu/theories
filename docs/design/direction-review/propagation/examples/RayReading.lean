import RayRest
import ConeSource

/-! Transport the local scalar through the isometry of the
normalized frames. Both the value and the derivative are read
on the actual target. No conservation assumption enters here. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace Overlap.Calibrated
variable {C : Overlap F H} (c : C.Calibrated g)
  {T : Field Z V} {κ : ℝ} {k t : ℝ × V} {r : U → ℝ}
  (light : (H.patch q).Nine l m n (H.ricci q) T κ)
  (align : ∀ y ∈ F.region, ∀ u v, T (C.atPoint y) (C.matrix y u) (C.matrix y v) =
    r y * g.tensor k u * g.tensor k v)
  (kk : g.tensor k k = 0) (tk : g.tensor t k = 1)
include c p light align kk tk

theorem ray_reading (i : x ∈ F.region) :
    H.remainder q T κ (C.atPoint x) = F.ricci p x t k := by
  have h (v w) : T (C.atPoint x) v w =
      r x * g.tensor (C.matrix x k) v * g.tensor (C.matrix x k) w := by
    obtain ⟨s,rfl⟩ := c.surjective p i v
    obtain ⟨u,rfl⟩ := c.surjective p i w
    rw [c.iso i,c.iso i]
    exact align x i s u
  obtain ⟨z,a⟩ := LocalFrame.ray_tests q (C.inside x i) light h
  rw [LocalFrame.remainder_ray q ((c.iso i k k).trans kk) h a,← c.ricci p q i,
    a,c.iso i,c.iso i,c.iso i,tk,kk,mul_zero,add_zero,mul_one]

theorem ray_derivative (smooth : (H.patch q).Smooth T)
    (sym : ∀ y ∈ H.region, ∀ u v, T y u v = T y v u) (i : x ∈ F.region) (v : W) :
    F.D v (fun y => F.ricci p y t k) x =
    κ * (H.patch q).div l m n T (C.atPoint x) (C.matrix x v) := by
  have a := LocalFrame.differentiable_remainder q smooth κ (C.inside _ i)
  have eq (y) (j : y ∈ F.region) := c.ray_reading p q light align kk tk j
  rw [← F.D_congr i eq,← LocalFrame.balance_derivative q smooth sym light (C.inside x i),
    LocalFrame.D,LocalFrame.D,C.link]
  exact DFunLike.congr_fun (a.hasFDerivAt.comp x
    ((C.smooth _ i).differentiableAt (by simp)).hasFDerivAt).fderiv (F.vec x v)

end Overlap.Calibrated
end
end Radar
