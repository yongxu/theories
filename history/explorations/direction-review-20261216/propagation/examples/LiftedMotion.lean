import ConfinedMotion
import RepeatedPairs

/-! Any accessible motion lifts. Conversely, a motion started
in the common slice with tangent velocity and tangent controls
stays there and comes from a base motion. The latter property
composes, including for an already enlarged laboratory. -/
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
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Slice
variable {X Y T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {k : Metric T} {M : Model U V} {N : Model X Z} {L' : Model Y T} {r s : ℝ}
  (d : Slice M g N h r)

theorem lift {I : Set ℝ} {e : ℝ → ℝ} {a v : ℝ → ℝ × V} {c : ℝ → U}
    (p : Motion M I e a c v) :
    Motion N I e (d.axis ∘ a) (d.point ∘ c) (d.axis ∘ v) := by
  refine ⟨fun t i => (d.inside _).mpr (p.inside t i),fun t i => ?_,fun t i => ?_⟩
  · have b := d.point.hasFDerivAt.comp_hasDerivAt t (p.moves t i)
    have m := d.back (c t) (M.frame.vec (c t) (v t))
    rw [M.frame.retract] at m
    simp only [Function.comp_apply,← m,N.frame.onto]
    exact b
  have b := d.axis.hasFDerivAt.comp_hasDerivAt t (p.force t i)
  rw [map_sub,map_add,map_smul] at b
  simp only [Function.comp_apply,d.field,d.transport]
  exact b

def Trapped :=
  ∀ (I : Set ℝ), IsOpen I → IsPreconnected I → ∀ t ∈ I,
  ∀ (e : ℝ → ℝ) (a : ℝ → W) (c : ℝ → X) (v : ℝ → L),
  Motion N I e (d.axis ∘ a) c v → c t ∈ range d.point → v t ∈ range d.axis →
  ∃ f w, Motion M I e a f w ∧ EqOn (d.point ∘ f) c I ∧ EqOn (d.axis ∘ w) v I

theorem trapped_self (M : Model U V) (g : Metric V) : (self M g).Trapped :=
  fun _ _ _ _ _ _ _ c v p _ _ => ⟨c,v,p,fun _ _ => rfl,fun _ _ => rfl⟩

variable {d}

theorem Trapped.trans {b : Slice N h L' k s} (p : d.Trapped) (q : b.Trapped) :
    (d.trans b).Trapped := by
  rintro I o j t i e a c v m ⟨x,f⟩ ⟨u,l⟩
  obtain ⟨y,z,n,hc,hv⟩ := q I o j t i e (d.axis ∘ a) c v m ⟨d.point x,f⟩ ⟨d.axis u,l⟩
  have w : Function.Injective b.axis := by
    intro v w e
    apply h.nondegenerate
    intro a
    rw [← b.metric,← b.metric w,e]
  obtain ⟨F,H,dF,sF,sH⟩ := p I o j t i e a y z n
    ⟨x,b.injective (f.trans (hc i).symm)⟩ ⟨u,w (l.trans (hv i).symm)⟩
  exact ⟨F,H,dF,fun _ r => (congrArg b.point (sF r)).trans (hc r),
    fun _ r => (congrArg b.axis (sH r)).trans (hv r)⟩

end Slice

theorem Split.trapped [FiniteDimensional ℝ V] (P : Split g h) (M : Model U V) (μ B : ℝ) :
    (P.slice M μ B).Trapped := by
  rintro I o j t i e a c v m ⟨x,hx⟩ ⟨u,hu⟩
  have w : P.side (v t) = 0 := by rw [← hu];exact P.side_both u 0
  have z : (c t).2 = 0 := by rw [← hx];rfl
  refine ⟨_,_,P.projected_motion M μ B m,fun r k => ?_,fun r k => ?_⟩
  · change ((c r).1,(0:Plane)) = c r
    rw [← (P.confined M μ B m o j i w k).2.trans z]
  change P.both (P.base (v r)) 0 = v r
  rw [← (P.confined M μ B m o j i w k).1,P.both_parts]

theorem World.trapped (A : World) (μ B : ℝ) (n : ℕ) :
    ∃ d : Slice A.model A.geom (A.pairs μ B n).model (A.pairs μ B n).geom (n*(B^2/2)),
      d.Trapped := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact ⟨_,Slice.trapped_self _ _⟩
  | succ n ih =>
    obtain ⟨d,t⟩ := ih
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ⟨_,t.trans ((extraPair (A.pairs μ B n).Space).trapped _ μ B)⟩

end
end Radar.Optics.Extra
