import BounceTest
import LiftedMotion

/-! Transfer the actual worldline and all round-trip
questions, including signals allowed to leave the laboratory.
A laboratory already containing one new pair still has
indistinguishable extensions. -/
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

open Model

namespace Slice
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {M : Model U V} {N : Model X Z} {s : ℝ} {x : U} {u : ℝ × V} {e : ℝ}
  (d : Slice M g N h s)

def copy (p : M.Probe x u e) : N.Probe (d.point x) (d.axis u) e where
  domain := p.domain
  opened := p.opened
  connected := p.connected
  now := p.now
  path := d.point ∘ p.path
  speed := d.axis ∘ p.speed
  start := by rw [Function.comp_apply,p.start]
  initial := by rw [Function.comp_apply,p.initial]
  moves := by
    have b := d.lift p.moves
    have z : d.axis ∘ (0 : ℝ → W) = 0 := by funext t; simp
    rwa [z] at b

theorem answers (p : M.Probe x u 1) (q : M.Probe x u 0) (σ : ℝ → ℝ) :
    test (d.copy p) (d.copy q) h σ = test p q g σ := by
  funext a t
  apply propext
  constructor
  · rintro ⟨i,j,_,⟨w,y,rfl⟩,b,c⟩
    exact ⟨i,j,p.path w,⟨w,y,rfl⟩,(d.paths _ _).mp b,(d.paths _ _).mp c⟩
  rintro ⟨i,j,_,⟨w,y,rfl⟩,b,c⟩
  exact ⟨i,j,d.point (p.path w),⟨w,y,rfl⟩,(d.paths _ _).mpr b,(d.paths _ _).mpr c⟩

variable {d}
theorem Trapped.reflect (v : d.Trapped) (p : N.Probe (d.point x) (d.axis u) e) :
    ∃ q : M.Probe x u e, q.domain = p.domain ∧
      EqOn (d.point ∘ q.path) p.path p.domain ∧ EqOn (d.axis ∘ q.speed) p.speed p.domain := by
  have z : d.axis ∘ (0 : ℝ → W) = 0 := by funext t; simp
  obtain ⟨f,w,m,b,c⟩ := v _ p.opened p.connected _ p.now (fun _ => e) 0 p.path p.speed
    (by rw [z];exact p.moves) ⟨x,p.start.symm⟩ ⟨u,p.initial.symm⟩
  have j : w 0 = u := by
    have k : d.axis (w 0) = d.axis u := (c p.now).trans p.initial
    apply g.nondegenerate
    intro y
    rw [← d.metric,k,d.metric]
  exact ⟨⟨p.domain,p.opened,p.connected,p.now,f,w,d.injective ((b p.now).trans p.start),
    j,m⟩,rfl,b,c⟩

end Slice

namespace World
variable (A : World)

theorem continue_pairs (μ B : ℝ) (m n : ℕ) :
    A.pairs μ B (m+n) = (A.pairs μ B m).pairs μ B n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,pairs,ih,pairs]

theorem after_one (μ B : ℝ) (n : ℕ) :
    ∃ d : Slice (A.add μ B).model (A.add μ B).geom
      (A.pairs μ B (1+n)).model (A.pairs μ B (1+n)).geom (n*(B^2/2)), d.Trapped := by
  rw [continue_pairs]
  exact (A.add μ B).trapped μ B n

end World
end
end Radar.Optics.Extra
