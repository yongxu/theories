import CrossClock
import MirrorCharge
import LocalRatios

/-! A station reuses the very same clocks for echo and
one-way comparisons. Each mirror is a free test particle,
with the same nonzero specific charge within one station. -/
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

structure Trials (M : Model U V) (x : U) (u v : W) (e : ℝ) where
  clock : M.Probe x u 0
  other : M.Probe x v 0
  mirror : M.Probe x u e
  tilted : M.Probe x v e

namespace Trials
variable {σ τ : ℝ → ℝ} {k z l y r : ℝ} {R : LocalRatios}
variable (P : Trials M x u v e)

def Reports (g : Metric V) (σ τ : ℝ → ℝ) (R : LocalRatios) :=
  Reads (chargeTest P.mirror P.clock g σ) R.radial ∧
  Reads (chargeTest P.tilted P.other g τ) R.tilted ∧
  Cut (crossTest P.clock P.other g σ τ) R.across ∧
  Cut (crossTest P.other P.clock g τ σ) R.back

theorem Reports.unique {P : Trials M x u v e} {T : LocalRatios}
    (a : P.Reports g σ τ R) (b : P.Reports g σ τ T) : R = T := by
  have c := a.1.unique b.1
  have d := a.2.1.unique b.2.1
  have f := a.2.2.1.unique b.2.2.1
  have i := a.2.2.2.unique b.2.2.2
  cases R
  cases T
  rw [LocalRatios.mk.injEq]
  exact ⟨c,d,f,i⟩

theorem result [FiniteDimensional ℝ V] (b : M.Compatible g) (j : M.frame.Tight g)
    (s : g.tensor u u = 1) (w : 0 < u.1) (t : g.tensor v v = 1) (n : 0 < v.1)
    (o : 1 < g.tensor u v) (h : 1 < r) (d : 2*r*g.tensor u v = r^2+1)
    (c : Jet σ 0 k z) (i : Jet τ 0 l y) (m : 0 < k) (u' : 0 < l) (f : e ≠ 0) :
    ∃ R, P.Reports g σ τ R ∧ R.Evaluates (g.tensor u v) (electricSq g (M.field x) u)
      (electricSq g (M.field x) v) := by
  have A := by_charge P.mirror P.clock b j s w c m
  have B := by_charge P.tilted P.other b j t n i u'
  have C := cross_cut P.clock P.other b j s w t n o h d c i m u'
  have D := cross_cut P.other P.clock b j t n s w (by rw [g.tensor_symm];exact o) h
    (by rw [g.tensor_symm];exact d) i c u' m
  have a := abs_pos.mpr f
  refine ⟨⟨_,_,_,_⟩,⟨A,B,C,D⟩,k*|e|,l*|e|,r,mul_pos m a,mul_pos u' a,h,d,rfl,rfl,?_,?_⟩
  · change r*k/l*(l*|e|) = _
    rw [← mul_assoc,div_mul_cancel₀ _ u'.ne',mul_assoc]
  change r*l/k*(k*|e|) = _
  rw [← mul_assoc,div_mul_cancel₀ _ m.ne',mul_assoc]

end Trials

end Model
end
end Radar.Optics.Extra
