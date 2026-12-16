import CurvatureChange

/-! An intrinsic test at one event. Ricci is nonzero, yet every
infinitesimal curvature image belongs to its kernel. This is
unchanged under a relabeling, even allowing nonzero changes in
the two numerical scales. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame

def ImageInKernel (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b) (x : U) :=
  (∃ v w, F.ricci p x v w ≠ 0) ∧
  ∀ u v w z, F.ricci p x (F.riem p x u v w) z = 0

theorem ImageInKernel.transfer {y : Z} (s : F.ImageInKernel p x)
    {M : (ℝ × V) →ₗ[ℝ] (ℝ × V)} (onto : Function.Surjective M)
    {c d : ℝ} (pos : c ≠ 0)
    (r : ∀ v w, H.ricci q y (M v) (M w) = c * F.ricci p x v w)
    (u : ∀ v w z, H.riem q y (M v) (M w) (M z) = d • M (F.riem p x v w z)) :
    H.ImageInKernel q y := by
  obtain ⟨⟨v,w,k⟩,h⟩ := s
  constructor
  · exact ⟨M v,M w,by rw [r];exact mul_ne_zero pos k⟩
  intro a b i j
  obtain ⟨a,rfl⟩ := onto a
  obtain ⟨b,rfl⟩ := onto b
  obtain ⟨i,rfl⟩ := onto i
  obtain ⟨j,rfl⟩ := onto j
  rw [u,map_smul,LinearMap.smul_apply,r,h,mul_zero,smul_zero]

theorem ImageInKernel.transport (s : F.ImageInKernel p x)
    {C : Overlap F H} (c : C.Calibrated g) (i : x ∈ F.region) :
    H.ImageInKernel q (C.atPoint x) := by
  apply s.transfer p q (M := (C.matrix x).toLinearMap) (c.surjective p i)
    (d := 1) one_ne_zero
  · intro v w
    rw [one_mul]
    exact c.ricci p q i v w
  intro v w z
  rw [one_smul]
  exact c.curvature p q i v w z

end LocalFrame
end
end Radar
