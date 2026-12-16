import CurvatureChange
import FieldLaw

/-! Changing coordinates, the time axis and the measuring directions
together preserves the equation. The integration constant agrees
where two descriptions apply to the same nonempty patch. -/
namespace Radar.Overlap.Calibrated
noncomputable section
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {C : Overlap F H} {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n) (c : C.Calibrated g)
include c

theorem scalar (h : x ∈ F.region) :
    Patch.halfTrace l m n (H.ricci q) (C.atPoint x) =
      Patch.halfTrace e a b (F.ricci p) x := by
  obtain ⟨A,d⟩ := p.raise_map (F.ricci p x)
  obtain ⟨B,t⟩ := q.raise_map (H.ricci q (C.atPoint x))
  have eq (u : W) : B (C.matrix x u) = C.matrix x (A u) := by
    apply g.nondegenerate
    intro y
    obtain ⟨v,rfl⟩ := c.surjective p h y
    rw [t,c.iso h,d,c.ricci p q h]
  have z := c.trace_invariant p h A B eq
  rw [q.trace,p.trace] at z
  simp only [t,d] at z
  exact congrArg (fun a : ℝ => (1/2:ℝ)*a) z

variable {R : Field U V} {T : Field Z V} {κ Λ : ℝ}

theorem at_point (h : x ∈ F.region)
    (source : ∀ u v, T (C.atPoint x) (C.matrix x u) (C.matrix x v) = R x u v) :
    (H.ricci q (C.atPoint x) - Patch.halfTrace l m n (H.ricci q) (C.atPoint x) • g.tensor +
      Λ • g.tensor = κ • T (C.atPoint x)) ↔
    (F.ricci p x - Patch.halfTrace e a b (F.ricci p) x • g.tensor +
      Λ • g.tensor = κ • R x) := by
  rw [c.scalar p q h]
  constructor
  · intro eq
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    have z := LinearMap.congr_fun (LinearMap.congr_fun eq (C.matrix x u)) (C.matrix x v)
    simpa only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      c.ricci p q h,c.iso h,source] using z
  · intro eq
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := c.surjective p h y
    obtain ⟨v,rfl⟩ := c.surjective p h z
    simpa only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      c.ricci p q h,c.iso h,source] using LinearMap.congr_fun (LinearMap.congr_fun eq u) v

theorem pullback (source : ∀ y ∈ F.region, ∀ u v,
      T (C.atPoint y) (C.matrix y u) (C.matrix y v) = R y u v)
    (law : (H.patch q).Einstein l m n (H.ricci q) T κ Λ) :
    (F.patch p).Einstein e a b (F.ricci p) R κ Λ :=
  fun y h => (c.at_point p q h (source y h)).mp (law _ (C.inside _ h))

theorem same_constant {Λ' : ℝ} (live : F.region.Nonempty)
    (source : ∀ y ∈ F.region, ∀ u v,
      T (C.atPoint y) (C.matrix y u) (C.matrix y v) = R y u v)
    (left : (F.patch p).Einstein e a b (F.ricci p) R κ Λ)
    (right : (H.patch q).Einstein l m n (H.ricci q) T κ Λ') :
    Λ = Λ' :=
  (F.patch p).unique_constant live left (c.pullback p q source right)

end
end Radar.Overlap.Calibrated
