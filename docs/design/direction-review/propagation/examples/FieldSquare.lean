import FrameChange

/-! Two effects of differentiating the square.
Both factors contribute to its trace. Only one contributes to
its divergence for a source-free field. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Source
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : LocalFrame U (ℝ × V)} {z : U}
  {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {A B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {H : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "COp" => (ℝ × V) →L[ℝ] (ℝ × V)

def square (H : U → (Op)) (z : U) : Op := (H z).comp (H z)

def rate (A : Op) (P : W → (Op)) (v : W) : Op := P (A v) + A.comp (P v)

def invariant (H : U → (Op)) (z : U) := trace ℝ (W) (square H z)

theorem square_diff (h : Columns H z) : Columns (square H) z := by
  intro v
  exact (continuous_columns h).clm_apply (h v)

theorem product (h : Columns H z) (m : Change F Ω z H P) :
    Change F Ω z (square H) (rate (H z) P) := by
  intro u v
  change P (H z v) u + H z (P v u) =
    F.D u (fun y => H y (H y v)) z + Ω u (H z (H z v)) - H z (H z (Ω u v))
  rw [moving F h (h v),m,m,column F h]
  simp only [map_sub,map_add]
  abel

omit [FiniteDimensional ℝ V] in
theorem divergence (a : Silent P) (A : Op) (v : W) :
    trace ℝ (W) (rate A P v) = trace ℝ (W) (A.comp (P v)) := by
  rw [rate,map_add,a,zero_add]

theorem invariant_rate (l : Levi F g z Ω) (h : Columns H z) (m : Change F Ω z H P)
    (s : Skew g (H z)) (a : Alternates g P) (c : Closed g P) (u : W) :
    F.D u (invariant H) z = 4 * trace ℝ (W) ((H z).comp (P u)) := by
  let B := along g P u
  have e (v : W) : (B.comp (H z) + (H z).comp B) v = rate (H z) P v u := by
    simp only [B,LinearMap.add_apply,LinearMap.comp_apply,exchange a c,rate]
  unfold invariant
  rw [through_trace l (square_diff h) (product h m) e,map_add,
    trace_comp_comm' (H z) B]
  dsimp only [B]
  rw [paired_double s]
  ring

end Source
end
end Radar.Optics
