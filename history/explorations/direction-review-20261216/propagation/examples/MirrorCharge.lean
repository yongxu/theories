import BounceTest

/-! Compare two mirrors of one unknown specific charge.
The effective field below only rewrites the probe equation.
The source of the geometry is kept fixed. -/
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

namespace Model
variable {M : Model U V} {x : U} {u : ℝ × V} {e : ℝ}

open LocalFrame Radiation

variable {v : ℝ × V}

private def effective (M : Model U V) (d : ℝ) : Model U V :=
  { M with field := fun x => d • M.field x }

private def recode {f d : ℝ} (p : M.Probe x u e) (b : f*d = e) :
    (effective M d).Probe x u f where
  domain := p.domain
  opened := p.opened
  connected := p.connected
  now := p.now
  path := p.path
  speed := p.speed
  start := p.start
  initial := p.initial
  moves := ⟨p.moves.inside,p.moves.moves,fun t h => by
    simp only [effective,LinearMap.smul_apply,smul_smul,b]
    exact p.moves.force t h⟩

variable (p : M.Probe x u e) (q : M.Probe x u 0)

def chargeTest (g : Metric V) (σ : ℝ → ℝ) :=
  Echo (M.frame.Reaches g) (q.path ∘ σ) (σ ⁻¹' q.domain) p.track

theorem by_charge [FiniteDimensional ℝ V] {σ : ℝ → ℝ} {k z : ℝ}
    (a : M.Compatible g) (b : M.frame.Tight g)
    (t : g.tensor u u = 1) (h : 0 < u.1) (c : Jet σ 0 k z) (w : 0 < k) :
    Reads (chargeTest p q g σ) ((k*|e|)^2 * electricSq g (M.field x) u) := by
  have i : (effective M e).Compatible g :=
    ⟨fun y j => (a.field y j).scale e,a.metric⟩
  have r := echo_reading (recode p (one_mul e)) (recode q (zero_mul e)) i b t h c w
  change Reads (chargeTest p q g σ) (k^2 * electricSq g (e • M.field x) u) at r
  have z' : k^2 * electricSq g (e • M.field x) u =
      (k*|e|)^2 * electricSq g (M.field x) u := by
    simp only [electricSq,LinearMap.smul_apply,map_smul,smul_eq_mul,mul_pow,sq_abs]
    ring
  rwa [z'] at r

end Model
end
end Radar.Optics.Extra
