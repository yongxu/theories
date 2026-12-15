import SignalCut
import ClockRooms

/-! At label t on the first clock, send to the second.
The cutoff for reception by a*t gives a product of speed
shift and clock rates. The two clocks may drift independently. -/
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

variable {σ τ : ℝ → ℝ} {k z l y r : ℝ} {f : ℝ}
variable (p : M.Probe x u e) (q : M.Probe x v f)

def crossTest (g : Metric V) (σ τ : ℝ → ℝ) (a t : ℝ) :=
  σ t ∈ p.domain ∧ τ (a*t) ∈ q.domain ∧
  M.frame.Reaches g (p.path (σ t)) (q.path (τ (a*t)))

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem cross_leg (c : Jet σ 0 k z) (d : Jet τ 0 l y) (b : 0 < k) (a : ℝ) :
    LimitRay M.frame x (fun r => r⁻¹)
      (p.path ∘ σ) (fun t => q.path (τ (a*t))) (k • ((a*l/k) • v - u)) := by
  have w : HasDerivAt (fun t => q.path (τ (a*t))) (a • l • M.frame.vec x v) 0 := by
    have n := (q.jet.clock d).slope
    have i : HasDerivAt (fun t : ℝ => a*t) a 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul a
    exact (show HasDerivAt (q.path ∘ τ) _ (a*0) by rw [mul_zero];exact n).scomp 0 i
  refine ⟨?_,(p.jet.clock c).tend,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r h using inv_pos.mpr h
  · simpa only [mul_zero,d.starts,q.start] using
      w.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [smul_sub,smul_smul,mul_div_cancel₀ _ b.ne']
  simpa only [zero_add,mul_zero,c.starts,d.starts,Function.comp_apply,p.start,q.start,sub_self,
    sub_zero,Pi.sub_apply,map_smul,map_sub,smul_smul] using
      (w.sub (p.jet.clock c).slope).tendsto_slope_zero_right

theorem cross_cut (b : M.Compatible g) (j : M.frame.Tight g)
    (s : g.tensor u u = 1) (w : 0 < u.1) (t : g.tensor v v = 1) (n : 0 < v.1)
    (o : 1 < g.tensor u v) (h : 1 < r) (d : 2*r*g.tensor u v = r^2+1)
    (c : Jet σ 0 k z) (i : Jet τ 0 l y) (m : 0 < k) (u' : 0 < l) :
    Cut (crossTest p q g σ τ) (r*k/l) := by
  have e : x ∈ M.frame.region := by simpa only [p.start] using p.moves.inside 0 p.now
  refine ⟨div_pos (mul_pos (zero_lt_one.trans h) m) u',fun a pos => ?_⟩
  have A := cross_leg p q c i m a
  have B := cut_sign (a := a*l/k) s t n o h d
  have P := p.sends b s w c m
  constructor
  · intro z'
    have Y := (CausalCuts.rescale_pos pos).eventually (q.sends b t n i u')
    have X := A.arrives g e (by
      rw [slack_scale _ m.le]
      exact mul_pos m (B.1 ((lt_div_iff₀ m).mpr ((div_lt_iff₀ u').mp z'))))
    filter_upwards [P,Y,X] with _ low high path using ⟨low.1,high.1,path⟩
  intro z'
  have X := A.misses j e (P.mono fun _ v' => v'.2) (by
    rw [slack_scale _ m.le]
    exact mul_neg_of_pos_of_neg m (B.2 ((div_lt_iff₀ m).mpr ((lt_div_iff₀ u').mp z'))))
  exact X.mono fun _ bad r => bad r.2.2

end Model
end
end Radar.Optics.Extra
