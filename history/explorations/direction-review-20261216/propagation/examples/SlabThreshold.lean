import SlabWindow

/-! The leading response of the two worldlines is identical.
Thus even their entire quadratic threshold, not just the field
at the launch, misses a difference seen at finite time. -/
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
local notation "A" => ((0,a) : ℝ × V)

variable [FiniteDimensional ℝ V]

theorem tight : (scene p d).frame.Tight g := by
  let B := ContinuousLinearMap.fst ℝ ℝ V
  have h : (model g K d).frame.TimeControl g B := by
    refine ⟨fun _ _ => B.differentiableAt,fun x i => ⟨1,one_pos,?_⟩⟩
    filter_upwards [(model g K d).opened.mem_nhds i] with y j v z
    rw [one_mul,B.hasFDerivAt.fderiv]
    exact (LocalFrame.simple_norm (((model g K d).future g j _).mp z)).le
  exact h.tight

theorem electric : electricSq g ((scene p d).field 0) O = 1 := by
  have k : g.tensor K O = 1 := by simp [Metric.tensor_apply]
  have z : g.tensor A O = 0 := by simp [Metric.tensor_apply]
  have h := beam_axes p.ee p.ea p.aa
  simp [electricSq,scene,raised,field,factor,polar_apply,k,z,h.2.2]

open Model

theorem threshold {σ : ℝ → ℝ} {k : ℝ} (h : Jet σ 0 k z) (b : 0 < k) :
    Reads (test (flight p d 1) (flight p d 0) g σ) (k^2) := by
  have j := echo_reading (flight p d 1) (flight p d 0) (compatible p d) (tight p d)
    g.clock_unit one_pos h b
  rwa [electric p d,mul_one] at j

theorem on_edge :
    test (flight p d 1) (flight p d 0) g id (1/2) (1/4) ↔ s = -1 := by
  change viaProbe g (flight p d 1) (flight p d 0) (Jet.offset (-(1/2)) (1/4))
    (Jet.offset (1/2) (1/4)) ↔ _
  exact verdict p d (by norm_num [Jet.offset,Window])

end
end Radar.Radiation.Signal
