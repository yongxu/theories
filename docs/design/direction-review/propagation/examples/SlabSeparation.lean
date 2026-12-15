import SlabPaths
import BoundaryRead

/-! For either solution any causal path implies a flat
nonspacelike separation. Within the convex slab this condition
and time orientation also suffice. All calculations are exact. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "axisA" => ((0,a) : ℝ × V)

variable [FiniteDimensional ℝ V]

include p in
theorem path_iff {x y : ℝ × V} (i : x ∈ interval g K) (j : y ∈ interval g K) :
    (model g K d).frame.Reaches g x y ↔
      0 ≤ (y-x).1 ∧ 0 ≤ g.tensor (y-x) (y-x) := by
  refine Iff.trans ?_ (g.future_iff (y-x))
  have c : Convex ℝ (model g K d).region :=
    (convex_halfSpace_gt (𝕜 := ℝ) (g.tensor K).isLinear _).inter
      (convex_halfSpace_lt (𝕜 := ℝ) (g.tensor K).isLinear _)
  exact ⟨fun h => Gradiometer.needed p (A := model g K d) h,
    fun h => Gradiometer.segment_signal c i j h g⟩

def square (s x y : ℝ) :=
  (x-y) * (elapsed s x - elapsed s y + x^3/3) - x^4/4

def delay (s x y : ℝ) :=
  (x-y + (elapsed s x - elapsed s y) + x^3/3)/2

omit [FiniteDimensional ℝ V] in
theorem time_gap (e a : V) (s x y : ℝ) :
    (point e a s 1 x - point e a s 0 y).1 = delay s x y := by
  simp [point,shift,delay]
  ring

include p
omit [FiniteDimensional ℝ V] in
theorem form (k l m : ℝ) :
    let v := k • O + l • K + m • axisA
    g.tensor v v = k^2 + 2*k*l - m^2 := by
  have h := beam_axes p.ee p.ea p.aa
  have b : g.tensor K O = 1 := by simp [Metric.tensor_apply]
  have c : g.tensor axisA O = 0 := by simp [Metric.tensor_apply]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,g.clock_unit,
    b,c,g.tensor_symm O K,g.tensor_symm O axisA,g.tensor_symm axisA K,h.1,h.2.1,h.2.2]
  ring

omit [FiniteDimensional ℝ V] in
theorem event_gap (s x y : ℝ) :
    g.tensor (point e a s 1 x - point e a s 0 y) (point e a s 1 x - point e a s 0 y) =
      square s x y := by
  have eq : point e a s 1 x - point e a s 0 y =
      (x-y) • O + (shift s 1 x-shift s 0 y) • K + (x^2/2) • axisA := by
    unfold point
    module
  rw [eq,form p]
  unfold square shift
  ring

theorem out_iff (i : r ∈ slab) (j : w ∈ slab) :
    (model g K d).frame.Reaches g (point e a s 0 w) (point e a s 1 r) ↔
      0 ≤ delay s r w ∧ 0 ≤ square s r w := by
  rw [path_iff p d (inside p s 0 j) (inside p s 1 i),event_gap p,time_gap]

theorem back_iff (i : r ∈ slab) (j : w ∈ slab) :
    (model g K d).frame.Reaches g (point e a s 1 r) (point e a s 0 w) ↔
      delay s r w ≤ 0 ∧ 0 ≤ square s r w := by
  rw [path_iff p d (inside p s 1 i) (inside p s 0 j),
    ← neg_sub (point e a s 1 r),map_neg g.tensor,LinearMap.neg_apply,map_neg,neg_neg,
    Prod.fst_neg,neg_nonneg,event_gap p,time_gap]

end
end Radar.Radiation.Signal
