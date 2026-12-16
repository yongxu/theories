import SlabDynamics
import ProbeContinuation

/-! The polynomial parameterization is forced on every
probe as long as both motions exist. We will need only a short
closed part for a finite two-sided experimental prediction. -/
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

theorem ready : (scene p d).Ready := by
  intro x i u
  have k : ContDiffAt ℝ 1 (fun y : W × W => (model g K d).rate y.1) (x,u) :=
    (((model g K d).smooth _ i).comp (f := Prod.fst) (x,u) contDiffAt_fst).of_le (by simp)
  have l : ContDiffAt ℝ 1 (fun y : W × W => polar g K A y.2) (x,u) :=
    (polar g K A).toContinuousLinearMap.contDiff.contDiffAt.comp
      (f := Prod.snd) (x,u) contDiffAt_snd
  have r : ContDiffAt ℝ 1 (fun y : W × W => (model g K d).frame.omega p y.1) (x,u) :=
    (((model g K d).frame.smooth_omega p i).comp (f := Prod.fst) (x,u)
      contDiffAt_fst).of_le (by simp)
  refine ⟨?_,(r.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd⟩
  simp only [scene,raised,field,LinearMap.smul_apply,← inv_pow]
  exact (k.pow 2).smul l

theorem forced {z : ℝ} (f : (scene p d).Probe 0 O z)
    (j : 0 ≤ t) (i : t ∈ f.domain) (m : t ∈ duration s) :
    f.path t = point e a s z (readAt s t) :=
  f.same_path (flight p d z) (ready p d) j i m

theorem match_point {z : ℝ} (f : (scene p d).Probe 0 O z)
    (h : 0 ≤ elapsed s r) (i : elapsed s r ∈ f.domain) (m : r ∈ slab) :
    f.path (elapsed s r) = point e a s z r := by
  rw [forced p d f h i (clock_inside d m),read_back d]

theorem stable {z : ℝ} (f : (scene p d).Probe 0 O z)
    {a b : ℝ} (i : a ∈ f.domain) (j : b ∈ f.domain) (m : a ≤ b) :
    (model g K d).frame.Reaches g (f.path a) (f.path b) :=
  f.route (compatible p d) g.clock_unit one_pos i j m

end
end Radar.Radiation.Signal
