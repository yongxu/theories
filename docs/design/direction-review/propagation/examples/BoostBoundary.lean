import OnePrecision
import Mathlib.Data.Real.Sqrt

/-! Expose a perturbation which can reverse the
otherwise reliable result. The sign changes at a scale just
beyond 2t. The equality case for the next term is left open. -/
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

variable [FiniteDimensional ℝ V] {c : ℝ} (hc : 1 < c) {x y : ℝ × V}
local notation "send" => (signalOrder g e d)
local notation "Pth" => (flight p d 1)
local notation "Qth" => (flight p d 0)
local notation "Lab" => (marked p d 0)
local notation "Red" => (marked p d 1)
local notation "Blue" => (guide e c s '' Ioo 0 1)

open Menu

theorem tuned (k : ℝ) (j : k ≠ level s) :
    ∀ᶠ t in 𝓝[>] 0, ∃ c > (1:ℝ), c^2 = 2-s*(2*t+k*t^2) ∧
      timedRoutes p d t c ∧
      ((PPBfirst p d t c ↔ s = 1) ↔ k < level s) ∧
      ((BPfirst p d t c ↔ s = -1) ↔ k < level s) := by
  have l : Continuous (fun t => 2+k*t) := by fun_prop
  have y : ∀ᶠ t in 𝓝 (0:ℝ), 1 < 2+k*t ∧ 2+k*t < 3 :=
    l.continuousAt.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ) < 2+k*0)
      (by norm_num : (2:ℝ)+k*0 < 3))
  filter_upwards [precision p d k,y.filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3)] with t m a i
  have l : 0 < 2*t+k*t^2 := by nlinarith [mul_pos i.1 (one_pos.trans a.1)]
  have u : 2*t+k*t^2 < 3*t := by nlinarith [mul_lt_mul_of_pos_right a.2 i.1]
  let M := 2-s*(2*t+k*t^2)
  have r : |M-2| ≤ 3*t := by
    unfold M
    rcases sq_eq_one_iff.mp d with b|b <;> rw [b,abs_le] <;> constructor <;> linarith
  have v : 1 < M := by linarith [(abs_le.mp r).1,i.2]
  let c := Real.sqrt M
  have e : c^2 = M := Real.sq_sqrt (one_pos.trans v).le
  have b : 1 < c := by nlinarith [Real.sqrt_nonneg M,show c = Real.sqrt M by rfl]
  obtain ⟨q,h⟩ := m c b (by rwa [e])
  have w : Menu.gap (c^2) s t + k*t^2 = 0 := by
    rw [e]
    unfold Menu.gap M
    linear_combination -(2*t+k*t^2)*d
  refine ⟨c,b,e,q,?_⟩
  rw [PPBfirst,BPfirst,observed_iff p d q.1 q.2,observed_iff p d q.2 q.1]
  rcases lt_or_gt_of_ne j with j|j
  · have z := h.1 j w.ge
    rcases sq_eq_one_iff.mp d with rfl|rfl <;>
      constructor <;> refine iff_of_true ?_ j <;> constructor <;> intro <;> linarith
  have z := h.2 j w.le
  rcases sq_eq_one_iff.mp d with rfl|rfl <;> constructor <;>
    refine iff_of_false ?_ j.not_gt <;> intro b <;> obtain ⟨a,f⟩ := b <;>
    first | linarith [a (by linarith)] | linarith [f (by linarith)]

end
end Radar.Radiation.Signal
