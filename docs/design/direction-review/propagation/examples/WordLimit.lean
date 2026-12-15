import CriticalBoost
import LoopGrowth

/-! Divide a return time by its leading dilation.
Each route has its own exact quadratic and cubic coefficients.
This formula makes no smoothness assumption on the reflected
signals beyond the observed early expansion. -/
namespace Radar.Radiation.Signal.Menu
noncomputable section
open Filter Topology Set Polynomial

def arrivalOf (F : ℝ → ℝ) (M : ℝ) : List Bool → ℝ → ℝ
  | [] => id
  | false :: w => arrivalOf F M w ∘ F
  | true :: w => fun t => arrivalOf F M w (M*t)

def readWord (F : ℝ → ℝ) (M : ℝ) (w : List Bool) (t : ℝ) :=
  arrivalOf F M w t / M^(depth w)

def third (s M : ℝ) (w : List Bool) := weight M w ^ 2 + s*weight (M^2) w

variable {M s : ℝ} {F : ℝ → ℝ}
variable (i : 1 < M) (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s)))
include i h

theorem word_limit (w : List Bool) :
    Tendsto (correctionAt (readWord F M w) (weight M w)) (𝓝[>] 0)
      (𝓝 (third s M w)) := by
  induction w with
  | nil =>
    have a : correctionAt (readWord F M []) (weight M []) = fun _ => 0 := by
      funext x
      simp [correctionAt,readWord,arrivalOf,weight,code,depth]
    rw [a,show third s M [] = 0 by simp [third,weight,code]]
    exact tendsto_const_nhds
  | cons c w ih =>
    cases c with
    | false =>
      have k := joined ih h
      have l : third s M (false::w) = third s M w + 2*weight M w * 1 + (1+s) := by
        simp only [third,weight,code,map_add,map_one]
        ring
      rw [l,show weight M (false::w) = weight M w+1 by simp [weight,code]]
      exact k
    | true =>
      have e : readWord F M (true::w) = (fun t => readWord F M w (M*t)/M) := by
        funext t
        rw [readWord,arrivalOf,depth,pow_succ,div_mul_eq_div_div,readWord]
      have l : third s M (true::w) = third s M w * M^2 := by
        simp only [third,weight,code,map_mul,aeval_X]
        ring
      rw [l,e,show weight M (true::w) = weight M w*M by simp [weight,code]]
      exact scaled (one_pos.trans i) ih

theorem word_small (w : List Bool) :
    Tendsto (arrivalOf F M w) (𝓝[>] 0) (𝓝[>] 0) := by
  have a := one_pos.trans i
  have z := maps_right (word_limit i h w)
  apply ((Expansion.forward (pow_pos a (depth w))).comp z).congr'
  exact .of_forall fun t => mul_div_cancel₀ (arrivalOf F M w t) (pow_pos a (depth w)).ne'

theorem word_linear (w : List Bool) :
    Tendsto (fun t => arrivalOf F M w t / t) (𝓝[>] 0) (𝓝 (M^(depth w))) := by
  have k := (norm_limit (word_limit i h w)).const_mul (M^(depth w))
  rw [mul_one] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with t j
  have e := reform (readWord F M w) (weight M w) (show 0 < t from j)
  have a := pow_pos (one_pos.trans i) (depth w)
  have b : 0 < t := j
  apply (eq_div_iff b.ne').mpr
  rw [mul_right_comm]
  change M ^ depth w * t * normalized (readWord F M w) (weight M w) t = _
  rw [mul_assoc,← e,readWord,mul_div_cancel₀ _ a.ne']

end
end Radar.Radiation.Signal.Menu
