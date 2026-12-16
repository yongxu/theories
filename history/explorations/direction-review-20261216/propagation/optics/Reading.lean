import Gram
import FluxInput
import Increments
import HeatBalance

/-! Construct the experiment, including heat as a local integral.
This is a postulated physical conversion of stress to heat. No
assumption on the heat-area gap occurs in this construction. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {g : Metric V} {e a b : V} {p : g.Basis3 e a b}
  {x : U} {k : ℝ × V}
open Horizon
namespace Bundle
variable (P : F.Bundle p x k) (T : Field U V) (α : ℝ)

def density (s : ℝ) := s * (-α * P.ray.stress T s * P.area s)

def heat (s : ℝ) := ∫ t in (0:ℝ)..s, P.density T α t

variable {T α}
  (h : x ∈ F.region) (one : k.1 = 1) (smooth : (F.patch p).Smooth T) (pos : 0 < α)

include h one smooth in
theorem transfer (α : ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (P.heat T α) (P.density T α s) s := by
  apply increments
  filter_upwards [P.ray.regular h smooth,(P.focus h one).locally_continuous] with s u v
  exact continuousAt_id.mul ((continuousAt_const.mul u).mul v)

def record : Experiment where
  area := P.area
  stress := P.ray.stress T
  heat := P.heat T α
  acceleration := α
  live := by rw [P.initial]; exact zero_lt_one
  positive := pos
  cont := (P.ray.regular h smooth).self_of_nhds
  transport := P.transfer h one smooth α

/-- The observed difference depends on the indicated values and
constants alone. The proofs of regularity do not enter the formula. -/
def gap (P : F.Bundle p x k) (T : Field U V) (α : ℝ) (K : Constants) (s : ℝ) :=
  ((P.heat T α s - P.heat T α 0) -
    K.thermal * α * K.entropy * (P.area s-P.area 0)) / s^2

variable (K : Constants) {s : ℕ → ℝ} (past : Tendsto s atTop (𝓝[<] (0:ℝ)))

include h one smooth pos in
theorem limit : Tendsto (P.gap T α K) (𝓝[<] (0:ℝ))
    (𝓝 (α/2 * (K.thermal * K.entropy * F.ricci p x k k - T x k k))) := by
  have d := K.coefficient (P.record h one smooth pos) (P.focus h one)
  change Tendsto (P.gap T α K) (𝓝[<] (0:ℝ))
    (𝓝 (α*P.area 0/2 * (K.thermal*K.entropy*F.ricci p x k k - P.ray.stress T 0))) at d
  simpa only [P.initial,mul_one,P.ray.source] using d

include h one smooth pos past in
theorem balance :
    Tendsto (fun n => P.gap T α K (s n)) atTop (𝓝 0) ↔
    F.ricci p x k k = K.coupling * T x k k := by
  rw [← P.ray.source T]
  exact K.balance_iff (P.record h one smooth pos) (P.focus h one) past

end Bundle

end
end Radar.LocalFrame
