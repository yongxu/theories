import TiltedSeam
import TiltedCurvature
import Electrovac

/-! Compute Einstein's equation on both open pieces. The same
coupling and the same zero cosmological constant work throughout. -/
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

theorem original (n : S.active = 2) :
    Electrovac (S.frame start) p (S.emitter (S.strength glow)) 2 0 := by
  have a := solution S n
  refine ⟨?_,?_⟩
  · intro y i
    have e : axesAt (S.frame start) p y = S.Ω start y := funext fun u =>
      funext fun v => S.match_omega start p i u v
    rw [e]
    exact a.free y i
  exact (S.equation start p _ _ _).mpr (by simpa only [mul_one] using a.gravity)

theorem replacing (i : x ∈ S.zone) (t : 0 < phase S o d x) :
    let A := gauge S o d p
    A.frame.vec x = (S.frame start).vec x ∧
    axesAt A.frame p x = axesAt (S.frame start) p x := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    rw [LocalFrame.Units.vec,untouched S o d p i t.le,one_smul]
  funext u v
  rw [axesAt,axesAt,(gauge S o d p).omega p i,untouched S o d p i t.le,
    (still S o d p i t).self_of_nhds]
  simp

theorem gravity (delay : 0 < d) (n : S.active = 2) :
    let A := gauge S o d p
    (A.frame.patch p).Einstein e a b (A.frame.ricci p)
      (fun y => stress g (total S o d y)) 2 0 := by
  dsimp only
  intro y i
  dsimp only
  rcases lt_or_ge (S.α y) 0 with neg|pos
  · rw [(early S o d i neg).eq_of_nhds,energy,half_early S o d p n i neg]
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,ricci_early S o d p n i neg,flux_apply]
    ring
  have r := lt_of_lt_of_le (add_pos_of_pos_of_nonneg delay pos) (delayed S o d i)
  have e := same_ricci S o d p i r
  rw [(late S o d p r).eq_of_nhds,Patch.halfTrace,e]
  exact (original S p n).gravity y i

end SideWave
end
end Radar.Optics
