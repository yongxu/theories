import RadarRatio
import ClockRooms

/-! A repeated deadline on one clock detects each Lorentz
product, with no readout or synchronization on the reflector.
No rate matching between runs is needed here. -/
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

open LocalFrame
variable {v : ℝ × V} {f : ℝ} (p : M.Probe x u e) (q : M.Probe x v f)

def ratioTest (g : Metric V) (σ : ℝ → ℝ) :=
  Ratio (M.frame.Reaches g) (q.path ∘ σ) (σ ⁻¹' q.domain) p.track

variable [FiniteDimensional ℝ V] {σ : ℝ → ℝ} {k z : ℝ}
theorem relative (d : M.Compatible g) (h : M.frame.Tight g)
    (t : g.tensor u u = 1) (l : 0 < u.1) (s : g.tensor v v = 1) (m : 0 < v.1)
    (c : Jet σ 0 k z) (n : 0 < k) :
    Relative (ratioTest p q g σ) (g.tensor u v) := by
  have i : x ∈ M.frame.region := by simpa only [p.start] using p.moves.inside 0 p.now
  refine ⟨relative_lower t l s m,fun a r => ?_⟩
  have b := CausalCuts.rescale_pos (zero_lt_one.trans r)
  have A := ratio_sign t l s r
  have B := ratio_sign s m t r
  rw [g.tensor_symm v u] at B
  have w := p.sends d t l c n
  have y := q.sends d s m c n
  have j := first_leg p q c a
  have v' := first_leg q p c a
  constructor
  · intro k'
    have P := j.arrives g i (by rw [slack_scale _ n.le];exact mul_pos n (A.1 k'))
    have Q := v'.arrives g i (by rw [slack_scale _ n.le];exact mul_pos n (B.1 k'))
    filter_upwards [y,b.eventually (b.eventually y),b.eventually w,b.eventually (c.forward n),
      P,b.eventually Q] with t low high mid pos out ret
    exact ⟨low.1,high.1,_,⟨σ (a*t),⟨mid.1,pos.le⟩,rfl⟩,out,ret⟩
  intro k'
  have P := j.misses h i (y.mono fun _ z => z.2)
    (by rw [slack_scale _ n.le];exact mul_neg_of_pos_of_neg n (A.2 k'))
  have Q := v'.misses h i (w.mono fun _ z => z.2)
    (by rw [slack_scale _ n.le];exact mul_neg_of_pos_of_neg n (B.2 k'))
  filter_upwards [b.eventually w,P,b.eventually Q] with r mid f j
  rintro ⟨_,_,_,⟨u,⟨u',_⟩,rfl⟩,k₁,k₂⟩
  rcases le_total u (σ (a*r)) with z|z
  · exact f (k₁.join (p.route d t l u' mid.1 z))
  exact j ((p.route d t l mid.1 u' z).join k₂)

end Model
end
end Radar.Optics.Extra
