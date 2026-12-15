import KernelScale
import TiltedKernel

/-! Even the entire later half, all causal comparisons and both
source-free field equations leave a choice at each earlier event.
The choice affects an intrinsic curvature test as well as energy. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace SideWave
open Dark
variable (S : Sheet g) (o : ℝ × V) (d : ℝ) {e a b : V} (p : g.Basis3 e a b)

variable [FiniteDimensional ℝ V]

structure Difference (S : Sheet g) (p : g.Basis3 e a b) (d : ℝ) (x : W)
    (A : (S.frame start).Units) (B : W → (Op)) : Prop where
  first : Electrovac (S.frame start) p (S.emitter (S.strength glow)) 2 0
  second : Electrovac A.frame p B 2 0
  paths : ∀ y z, LocalFrame.Joined S.zone ((S.frame start).causal g) y z ↔
      LocalFrame.Joined S.zone (A.frame.causal g) y z
  same : ∀ y ∈ S.zone, -d < S.α y →
    ∀ᶠ u in 𝓝 y, u ∈ S.zone ∧ A.frame.vec u = (S.frame start).vec u ∧
      B u = S.emitter (S.strength glow) u
  differs : A.compare.factor g x < 1
  oblique : 0 < stress g (B x) S.k S.k
  reading : ∀ v, Future v → g.tensor v v = 1 →
    (∃ c : ℝ, 0 < c ∧ v = c • A.compare.matrix x v) ∧
    S.matter (S.strength glow) x v v = 0 ∧ 0 < stress g (B x) v v
  intrinsic : A.frame.ImageInKernel p x ∧ ∀ y ∈ S.zone, ¬ (S.frame start).ImageInKernel p y

theorem affected (n : S.active = 2) (delay : 0 < d) (i : x ∈ S.zone)
    (neg : S.α x < 0) (h : 0 < height S o x) (t : phase S o d x < 0) :
    Difference S p d x (gauge S o d p) (total S o d) := by
  have z := different S o d p i neg t (show Future ((1,0) : W) by simp [Future]) g.clock_unit
  exact ⟨original S p n,alternative_solution S o d p delay n,(gauge S o d p).paths g,
    fun _ j => common_region S o d p j,z.1,crosses S o d i neg t h,
    fun _ f u => (different S o d p i neg t f u).2,
    added_test S o d p n i neg t,fun _ j => original_excludes S p n j⟩

theorem at_any (n : S.active = 2) (delay : 0 < d)
    (i : x ∈ S.zone) (before : S.α x < -d) :
    ∃ o, Difference S p d x (gauge S o d p) (total S o d) := by
  obtain ⟨o,h,t⟩ := aim S d i before
  exact ⟨o,affected S o d p n delay i (before.trans (neg_neg_of_pos delay)) h t⟩

variable {S p d} {A : (S.frame start).Units} {B : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

theorem Difference.no_relabel (h : Difference S p d x A B) (i : x ∈ S.zone)
    (C : Overlap A.frame (S.frame start)) (c : C.SameCones g) (r : ℝ) :
    ¬ ∀ y ∈ S.zone, C.factor g y = r :=
  fun scale => h.intrinsic.2 _ (C.inside _ i) (h.intrinsic.1.similar p p c i scale)

end SideWave
end
end Radar.Optics
