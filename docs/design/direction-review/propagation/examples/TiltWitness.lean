import VelocityEcho
import TiltRead

/-! An unknown launch. Its Lorentz products with four
common future unit velocities can certify the entire common
projection. Its product with only the clock cannot do that. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)

namespace Split
variable (P : Split g h)

variable {u : ℝ × V} {v : ℝ × Z} {e a b : V} {r : ℝ}

def oblique (e : V) : W := (5/4,(3/4:ℝ) • e)

theorem normalized (t : g.dot e e = 1) :
    g.tensor (oblique e) (oblique e) = 1 ∧ 0 < (oblique e).1 := by
  simp [oblique,Metric.tensor_apply,t]
  norm_num

def agrees (u : W) (v : L) (r : ℝ) (y : W) :=
  h.tensor v (P.keep y) = r * g.tensor u y

theorem paired (v : L) (y : W) :
    h.tensor v (P.keep y) = g.tensor (P.base v) y := by
  simp [P.units,keep,dot]

theorem check_four (t : g.Basis3 e a b) :
    (P.agrees u v r (1,0) ∧ P.agrees u v r (oblique e) ∧
     P.agrees u v r (oblique a) ∧ P.agrees u v r (oblique b)) ↔
       P.base v = r • u := by
  simp only [agrees,P.paired]
  constructor
  · rintro ⟨d,i,j,k⟩
    let A := g.tensor (P.base v)
    let B := g.tensor (r • u)
    have s (y) : B y = r * g.tensor u y := by simp [B]
    have z : A (1,0) = B (1,0) := d.trans (s _).symm
    have f (w : V) (h : A (oblique w) = r * g.tensor u (oblique w)) :
        A (0,w) = B (0,w) := by
      have q := h.trans (s _).symm
      have y : oblique w = (5/4:ℝ) • ((1,0) : W) + (3/4:ℝ) • ((0,w) : W) := by
        ext <;> simp [oblique]
      rw [y,map_add,map_add,map_smul,map_smul,map_smul,map_smul,z] at q
      simp only [smul_eq_mul] at q
      linarith
    apply g.nondegenerate
    intro w
    change A w = B w
    rw [t.expand_four w]
    simp only [map_add,map_smul,z,f _ i,f _ j,f _ k]
  intro m
  simp [m]

theorem tilted (w : P.base v = r • u) (t : g.tensor u u = 1) (n : h.tensor v v = 1) :
    ∃ d, dot d d = r^2 - 1 ∧ v = P.tilt u r d := by
  refine ⟨P.side v,?_,?_⟩
  · rw [P.units,w,map_smul g.tensor,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,t] at n
    linarith
  rw [tilt,← w,P.both_parts]

theorem clock_alone (t : g.dot e e = 1) :
    let v := P.keep (oblique e)
    h.tensor v v = 1 ∧ 0 < v.1 ∧ P.agrees (1,0) v (5/4) (1,0) ∧
      ¬P.agrees (1,0) v (5/4) (oblique e) := by
  have m := normalized t
  dsimp only
  refine ⟨(P.visible _ _).trans m.1,?_,?_,?_⟩
  · rw [← P.time]
    change 0 < (P.base (P.keep (oblique e))).1
    rw [keep,P.base_both]
    exact m.2
  · rw [agrees,P.visible,g.clock_unit]
    simp [oblique,Metric.tensor_apply]
  rw [agrees,P.visible,m.1]
  norm_num [oblique,Metric.tensor_apply]

end Split
end
end Radar.Optics.Extra
