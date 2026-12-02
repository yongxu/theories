import MultiLevelCodes.Core
import MultiLevelCodes.Learning
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Multi-Level Optimal Communication & Symbol Evolution Dynamics (`MultiLevelCodes.Dynamics`)

3 December 2026 (Row `MC1`). Mathlib `L2` quantitative and strategic dynamics layer extending
`MultiLevelCodes.Core`:

1. **Real Semantic Decoupling Critical Rate (`real_decoupling_critical_rate`):**
   - Exact continuous critical cross-community coupling rate
     `critLambdaR := (semInit - surfInit) / (driftLoss - decoupledStep)`
     separating the surface-bound phase (`crossFreq < critLambdaR`) from the semantically
     decoupled phase (`critLambdaR < crossFreq`), plus `real_zero_drift_always_favors_surface`.
2. **Logarithmic Bit Separation (`flat_hierarchy_log_bits_vs_compositional`):**
   - Base-2 bit complexity `log2 (((m + 1) ^ k : Nat) : ℝ) = (k : ℝ) * log2 ((m + 1 : Nat) : ℝ)`
     exceeds every finite bit allowance `B` and constant compositional grammar bit overhead
     `log2 (m + 1) + opBits` for sufficiently deep hierarchies `k`.
3. **Continuous Crawford–Sobel (1982) Strategic Cheap-Talk Ceiling (`crawford_sobel_*`):**
   - Closed-form partition recursion (`crawford_sobel_closed_form`), sharp ceiling
     `2 * b * N * (N - 1) < 1` (`crawford_sobel_partition_ceiling`), exact babbling collapse at
     `1 / 4 ≤ b` (`crawford_sobel_quarter_bias_forces_babbling`), and constructive 2-interval
     informative equilibrium with strictly lower receiver quadratic error when `0 < b < 1 / 4`
     (`crawford_sobel_two_interval_exists`).
-/

namespace MultiLevelCodes.Dynamics

/-! ## Section 1: Real Decoupling Critical Rate -/

def surfaceBurdenR (surfInit crossFreq driftLoss : ℝ) : ℝ :=
  surfInit + crossFreq * driftLoss

def decoupledBurdenR (semInit crossFreq decoupledStep : ℝ) : ℝ :=
  semInit + crossFreq * decoupledStep

noncomputable def critLambdaR (surfInit semInit driftLoss decoupledStep : ℝ) : ℝ :=
  (semInit - surfInit) / (driftLoss - decoupledStep)

/-- **Exact Continuous Decoupling Phase Boundary (`real_decoupling_critical_rate`):**
When `surfInit < semInit` and `decoupledStep < driftLoss`, `critLambdaR > 0`, and the decoupled
protocol strictly improves on the surface-bound protocol iff `critLambdaR < crossFreq` (and
conversely for `crossFreq < critLambdaR`). -/
theorem real_decoupling_critical_rate
    {surfInit semInit crossFreq driftLoss decoupledStep : ℝ}
    (hInit : surfInit < semInit) (hDrift : decoupledStep < driftLoss) :
    0 < critLambdaR surfInit semInit driftLoss decoupledStep ∧
    (decoupledBurdenR semInit crossFreq decoupledStep < surfaceBurdenR surfInit crossFreq driftLoss ↔
      critLambdaR surfInit semInit driftLoss decoupledStep < crossFreq) ∧
    (surfaceBurdenR surfInit crossFreq driftLoss < decoupledBurdenR semInit crossFreq decoupledStep ↔
      crossFreq < critLambdaR surfInit semInit driftLoss decoupledStep) := by
  have hDiffPos : 0 < driftLoss - decoupledStep := sub_pos.mpr hDrift
  have hInitPos : 0 < semInit - surfInit := sub_pos.mpr hInit
  have hCritPos : 0 < critLambdaR surfInit semInit driftLoss decoupledStep :=
    div_pos hInitPos hDiffPos
  refine ⟨hCritPos, ?_, ?_⟩
  · unfold decoupledBurdenR surfaceBurdenR critLambdaR
    rw [div_lt_iff₀ hDiffPos]
    constructor <;> intro h <;> linarith
  · unfold decoupledBurdenR surfaceBurdenR critLambdaR
    rw [lt_div_iff₀ hDiffPos]
    constructor <;> intro h <;> linarith

/-- **Continuous Zero-Drift / Assimilation Regime (`real_zero_drift_always_favors_surface`):**
When `driftLoss ≤ decoupledStep`, `0 ≤ crossFreq`, and `surfInit < semInit`, surface-bound coding
strictly dominates at every interaction rate `crossFreq`. -/
theorem real_zero_drift_always_favors_surface
    {surfInit semInit crossFreq driftLoss decoupledStep : ℝ}
    (hInit : surfInit < semInit) (hFreq : 0 ≤ crossFreq) (hNoDrift : driftLoss ≤ decoupledStep) :
    surfaceBurdenR surfInit crossFreq driftLoss < decoupledBurdenR semInit crossFreq decoupledStep := by
  unfold surfaceBurdenR decoupledBurdenR
  have hMul : crossFreq * driftLoss ≤ crossFreq * decoupledStep :=
    mul_le_mul_of_nonneg_left hNoDrift hFreq
  linarith

/-! ## Section 2: Logarithmic Bit Complexity Separation -/

noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

theorem log2_pow_nat (m k : Nat) :
    log2 (((m + 1) ^ k : Nat) : ℝ) = (k : ℝ) * log2 ((m + 1 : Nat) : ℝ) := by
  unfold log2
  have hCast : (((m + 1) ^ k : Nat) : ℝ) = ((m + 1 : Nat) : ℝ) ^ k := by push_cast; rfl
  rw [hCast, Real.log_pow, mul_div_assoc]

theorem log2_ge_one_of_ge_two (m : Nat) (hm : 1 ≤ m) :
    1 ≤ log2 ((m + 1 : Nat) : ℝ) := by
  unfold log2
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBaseGe : (2 : ℝ) ≤ ((m + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
  have hLogGe : Real.log 2 ≤ Real.log ((m + 1 : Nat) : ℝ) := Real.log_le_log (by norm_num) hBaseGe
  exact (one_le_div hLog2Pos).mpr hLogGe

/-- **Logarithmic Bit Separation (`flat_hierarchy_log_bits_vs_compositional`):**
For any non-trivial branching (`1 ≤ m`), any fixed bit allowance `B : ℝ`, and any constant
compositional grammar bit overhead `opBits : ℝ`, there exists a hierarchy depth `k : Nat` where a
flat exact code exceeds both `B` and the compositional code's constant bit complexity. -/
theorem flat_hierarchy_log_bits_vs_compositional
    (m : Nat) (hm : 1 ≤ m) (B opBits : ℝ) :
    ∃ k : Nat,
      B < log2 (((m + 1) ^ k : Nat) : ℝ) ∧
      log2 ((m + 1 : Nat) : ℝ) + opBits < log2 (((m + 1) ^ k : Nat) : ℝ) := by
  have hUnit : 1 ≤ log2 ((m + 1 : Nat) : ℝ) := log2_ge_one_of_ge_two m hm
  let target : ℝ := max B (log2 ((m + 1 : Nat) : ℝ) + opBits)
  obtain ⟨k, hk⟩ := exists_nat_gt target
  refine ⟨k, ?_, ?_⟩
  · have hTk : B < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    have hkPos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hScale : (k : ℝ) ≤ (k : ℝ) * log2 ((m + 1 : Nat) : ℝ) :=
      le_mul_of_one_le_right hkPos hUnit
    rw [log2_pow_nat]
    exact lt_of_lt_of_le hTk hScale
  · have hTk : log2 ((m + 1 : Nat) : ℝ) + opBits < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hkPos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hScale : (k : ℝ) ≤ (k : ℝ) * log2 ((m + 1 : Nat) : ℝ) :=
      le_mul_of_one_le_right hkPos hUnit
    rw [log2_pow_nat]
    exact lt_of_lt_of_le hTk hScale

theorem log2_two_eq_one : log2 2 = 1 := by
  unfold log2
  have hNe : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  exact div_self hNe

/-- Concrete logarithmic bit witness at `m = 1, opBits = 2, k = 4`: `3 < 4` bits. -/
theorem log_bits_concrete_witness :
    log2 ((1 + 1 : Nat) : ℝ) + 2 < log2 (((1 + 1) ^ 4 : Nat) : ℝ) := by
  rw [log2_pow_nat]
  have hBase : ((1 + 1 : Nat) : ℝ) = 2 := by norm_num
  rw [hBase, log2_two_eq_one]
  norm_num

/-! ## Section 3: Exact Crawford–Sobel (1982) Continuous Quadratic Cheap-Talk Ceiling -/

/-- Monotone Crawford–Sobel interval partition `0 = a 0 < a 1 < ... < a N = 1` under sender bias
`b > 0` satisfying the interior quadratic indifference condition. -/
structure CSPartition (b : ℝ) (N : Nat) (a : Nat → ℝ) where
  hb : 0 < b
  h0 : a 0 = 0
  hN : a N = 1
  hMono : ∀ i, i < N → a i < a (i + 1)
  hIndiff : ∀ i, i + 2 ≤ N → a (i + 2) - a (i + 1) = (a (i + 1) - a i) + 4 * b

/-- **Crawford–Sobel Closed-Form Partition Formula (`crawford_sobel_closed_form`):**
Every boundary `a k` (`k ≤ N`) satisfies `a k = k * a 1 + 2 * b * k * (k - 1)`. -/
theorem crawford_sobel_closed_form {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : CSPartition b N a) :
    ∀ k, k ≤ N → a k = (k : ℝ) * a 1 + 2 * b * (k : ℝ) * ((k : ℝ) - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkN
    cases k with
    | zero =>
      rw [P.h0]
      simp
    | succ k' =>
      cases k' with
      | zero =>
        simp
      | succ i =>
        have hiN : i ≤ N := Nat.le_trans (Nat.le_add_right i 2) hkN
        have hi1N : i + 1 ≤ N := Nat.le_trans (Nat.le_succ (i + 1)) hkN
        have hI : a i = (i : ℝ) * a 1 + 2 * b * (i : ℝ) * ((i : ℝ) - 1) :=
          ih i (Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_succ_self (i + 1))) hiN
        have hI1 : a (i + 1) = ((i + 1 : Nat) : ℝ) * a 1 + 2 * b * ((i + 1 : Nat) : ℝ) * (((i + 1 : Nat) : ℝ) - 1) :=
          ih (i + 1) (Nat.lt_succ_self (i + 1)) hi1N
        have hStep := P.hIndiff i hkN
        have hEq : a (i + 2) = 2 * a (i + 1) - a i + 4 * b := by linarith
        rw [hEq, hI1, hI]
        push_cast
        ring

/-- **Crawford–Sobel Partition Ceiling (`crawford_sobel_partition_ceiling`):**
Any `N`-interval partition (`1 ≤ N`) satisfies `2 * b * N * (N - 1) < 1`. -/
theorem crawford_sobel_partition_ceiling {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : CSPartition b N a) (hN : 1 ≤ N) :
    2 * b * (N : ℝ) * ((N : ℝ) - 1) < 1 := by
  have hClosed := crawford_sobel_closed_form P N (le_refl N)
  rw [P.hN] at hClosed
  have hA1Pos : 0 < a 1 := by
    have h0lt := P.hMono 0 hN
    rwa [P.h0] at h0lt
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMulPos : 0 < (N : ℝ) * a 1 := mul_pos hNPos hA1Pos
  linarith

/-- **Quarter-Bias Babbling Collapse (`crawford_sobel_quarter_bias_forces_babbling`):**
Whenever `1 / 4 ≤ b`, NO informative (`2 ≤ N`) Crawford–Sobel partition exists: only babbling
(`N = 1`) survives. -/
theorem crawford_sobel_quarter_bias_forces_babbling {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (hb : (1 : ℝ) / 4 ≤ b) (hN : 2 ≤ N) (P : CSPartition b N a) : False := by
  have hCeil := crawford_sobel_partition_ceiling P (Nat.le_trans (by decide) hN)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have h1 : (1 : ℝ) / 2 ≤ 2 * b := by linarith
  have h2 : (1 : ℝ) ≤ 2 * b * (N : ℝ) := by nlinarith
  have hProd : 1 ≤ 2 * b * (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  linarith

/-- Explicit 2-interval partition boundary function for `0 < b < 1 / 4`. -/
noncomputable def twoIntervalBoundary (b : ℝ) : Nat → ℝ
  | 0 => 0
  | 1 => (1 : ℝ) / 2 - 2 * b
  | _ => 1

/-- **Constructive 2-Interval Informative Equilibrium Below `1 / 4`
(`crawford_sobel_two_interval_exists`):**
For `0 < b < 1 / 4`, `twoIntervalBoundary b` is a valid 2-interval `CSPartition b 2`, and achieves
strictly smaller receiver mean-squared error `((a 1)^3 + (1 - a 1)^3) / 12 < 1 / 12` than
uninformative babbling (`1 / 12`). -/
theorem crawford_sobel_two_interval_exists {b : ℝ} (hbPos : 0 < b) (hbLt : b < (1 : ℝ) / 4) :
    Nonempty (CSPartition b 2 (twoIntervalBoundary b)) ∧
    ((twoIntervalBoundary b 1) ^ 3 + (1 - twoIntervalBoundary b 1) ^ 3) / 12 < (1 : ℝ) / 12 := by
  refine ⟨⟨⟨hbPos, rfl, rfl, ?_, ?_⟩⟩, ?_⟩
  · intro i hi
    match i with
    | 0 =>
      dsimp only [twoIntervalBoundary]
      linarith
    | 1 =>
      dsimp only [twoIntervalBoundary]
      linarith
    | _ + 2 => exact absurd hi (by omega)
  · intro i hi
    match i with
    | 0 =>
      dsimp only [twoIntervalBoundary]
      ring
    | _ + 1 => exact absurd hi (by omega)
  · dsimp only [twoIntervalBoundary]
    have hGap : 0 < 1 - (((1 : ℝ) / 2 - 2 * b) ^ 3 + (1 - ((1 : ℝ) / 2 - 2 * b)) ^ 3) := by
      have hId : 1 - (((1 : ℝ) / 2 - 2 * b) ^ 3 + (1 - ((1 : ℝ) / 2 - 2 * b)) ^ 3) =
          12 * ((1 : ℝ) / 4 - b) * ((1 : ℝ) / 4 + b) := by ring
      rw [hId]
      have h1 : 0 < (1 : ℝ) / 4 - b := sub_pos.mpr hbLt
      have h2 : 0 < (1 : ℝ) / 4 + b := by linarith
      positivity
    linarith

/-! ## Section 4: Equilibrium Bridge for `twoIntervalBoundary` & Threshold-Probe Effective Bias -/

/-- Receiver posterior-mean actions for the 2-interval partition `[0, a₁]` and `[a₁, 1]`. -/
noncomputable def twoIntervalAction (b : ℝ) : Bool → ℝ
  | false => twoIntervalBoundary b 1 / 2
  | true => (twoIntervalBoundary b 1 + 1) / 2

/-- Antiderivative `∫ (x - a)^2 dx = (x - a)^3 / 3` giving exact Uniform quadratic MSE over intervals. -/
noncomputable def quadAntideriv (a x : ℝ) : ℝ :=
  (x - a) ^ 3 / 3

/-- Exact uniform quadratic loss decomposition on `[u, v]`: midpoint deviation plus intrinsic
interval variance `(v - u)^3 / 12`. -/
theorem quadIntervalLoss_eq_midpoint_plus_variance (a u v : ℝ) :
    quadAntideriv a v - quadAntideriv a u =
      (v - u) * ((u + v) / 2 - a) ^ 2 + (v - u) ^ 3 / 12 := by
  dsimp only [quadAntideriv]
  ring

/-- Receiver posterior mean `a = (u + v) / 2` uniquely minimizes uniform quadratic loss on `[u, v]`
and achieves `(v - u)^3 / 12`. -/
theorem twoInterval_receiver_best_response {b : ℝ} (hbPos : 0 < b) (hbLt : b < (1 : ℝ) / 4) :
    let a1 := twoIntervalBoundary b 1
    (∀ a : ℝ,
      quadAntideriv (twoIntervalAction b false) a1 - quadAntideriv (twoIntervalAction b false) 0 ≤
        quadAntideriv a a1 - quadAntideriv a 0) ∧
    (∀ a : ℝ,
      quadAntideriv (twoIntervalAction b true) 1 - quadAntideriv (twoIntervalAction b true) a1 ≤
        quadAntideriv a 1 - quadAntideriv a a1) ∧
    ((quadAntideriv (twoIntervalAction b false) a1 - quadAntideriv (twoIntervalAction b false) 0) +
      (quadAntideriv (twoIntervalAction b true) 1 - quadAntideriv (twoIntervalAction b true) a1) =
      (a1 ^ 3 + (1 - a1) ^ 3) / 12) := by
  dsimp only [twoIntervalAction]
  have ha1Pos : 0 < twoIntervalBoundary b 1 := by
    dsimp only [twoIntervalBoundary]
    linarith
  have hSubPos : 0 < 1 - twoIntervalBoundary b 1 := by
    dsimp only [twoIntervalBoundary]
    linarith
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · rw [quadIntervalLoss_eq_midpoint_plus_variance _ 0 (twoIntervalBoundary b 1),
        quadIntervalLoss_eq_midpoint_plus_variance _ 0 (twoIntervalBoundary b 1)]
    have hZ : (0 + twoIntervalBoundary b 1) / 2 - twoIntervalBoundary b 1 / 2 = 0 := by ring
    rw [hZ]
    have hSq : 0 ≤ (twoIntervalBoundary b 1 - 0) * ((0 + twoIntervalBoundary b 1) / 2 - a) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt ha1Pos)) (sq_nonneg _)
    linarith
  · rw [quadIntervalLoss_eq_midpoint_plus_variance _ (twoIntervalBoundary b 1) 1,
        quadIntervalLoss_eq_midpoint_plus_variance _ (twoIntervalBoundary b 1) 1]
    have hZ : (twoIntervalBoundary b 1 + 1) / 2 - (twoIntervalBoundary b 1 + 1) / 2 = 0 := by ring
    rw [hZ]
    have hSq : 0 ≤ (1 - twoIntervalBoundary b 1) * ((twoIntervalBoundary b 1 + 1) / 2 - a) ^ 2 :=
      mul_nonneg (le_of_lt hSubPos) (sq_nonneg _)
    linarith
  · rw [quadIntervalLoss_eq_midpoint_plus_variance _ 0 (twoIntervalBoundary b 1),
        quadIntervalLoss_eq_midpoint_plus_variance _ (twoIntervalBoundary b 1) 1]
    ring

/-- Sender quadratic loss `(a - (s + b))^2` in the Uniform[0,1] Crawford–Sobel game. -/
noncomputable def senderQuadLoss (b s a : ℝ) : ℝ :=
  (a - (s + b)) ^ 2

/-- **Sender Incentive Compatibility of `twoIntervalBoundary`:**
With `a₀ = a₁ / 2` and `a₁' = (a₁ + 1) / 2`, the sender is exactly indifferent at `s = a₁`, strictly
prefers `false` on `s < a₁`, and strictly prefers `true` on `a₁ < s`. -/
theorem twoInterval_sender_incentive_compatible (b s : ℝ) :
    senderQuadLoss b s (twoIntervalAction b false) - senderQuadLoss b s (twoIntervalAction b true) =
      s - twoIntervalBoundary b 1 ∧
    (s = twoIntervalBoundary b 1 →
      senderQuadLoss b s (twoIntervalAction b false) = senderQuadLoss b s (twoIntervalAction b true)) ∧
    (s < twoIntervalBoundary b 1 →
      senderQuadLoss b s (twoIntervalAction b false) < senderQuadLoss b s (twoIntervalAction b true)) ∧
    (twoIntervalBoundary b 1 < s →
      senderQuadLoss b s (twoIntervalAction b true) < senderQuadLoss b s (twoIntervalAction b false)) := by
  have hDiff :
      senderQuadLoss b s (twoIntervalAction b false) - senderQuadLoss b s (twoIntervalAction b true) =
        s - twoIntervalBoundary b 1 := by
    dsimp only [senderQuadLoss, twoIntervalAction, twoIntervalBoundary]
    ring
  refine ⟨hDiff, fun hEq => ?_, fun hLt => ?_, fun hGt => ?_⟩
  · linarith
  · linarith
  · linarith

/-- Penalized sender objective `L_probe(s, a, b, pEff) = (a - (s + b))^2 + pEff * (a - s)` in the
non-negative bias regime (`s ≤ a`). -/
noncomputable def probedSenderLoss (s a b pEff : ℝ) : ℝ :=
  (a - (s + b)) ^ 2 + pEff * (a - s)

/-- **Effective-Bias Completing-the-Square Identity (`probed_quadratic_loss_effective_bias`):**
In expectation against penalty weight `pEff = probe_prob * probe_penalty`, penalized quadratic loss
shifts effective bias linearly to `b_eff = b - pEff / 2`. Once `2 * b ≤ pEff`, truthful action `a = s`
minimizes loss across `s ≤ a`; and `b_eff` crosses below `1 / 4` iff `2 * (b - 1 / 4) < pEff`. -/
theorem probed_quadratic_loss_effective_bias (s a b pEff : ℝ) :
    probedSenderLoss s a b pEff =
      (a - (s + (b - pEff / 2))) ^ 2 + (pEff * b - pEff ^ 2 / 4) := by
  dsimp only [probedSenderLoss]
  ring

theorem probed_truthful_once_double_bias (s a b pEff : ℝ)
    (hGe : s ≤ a) (hThreshold : 2 * b ≤ pEff) :
    probedSenderLoss s s b pEff ≤ probedSenderLoss s a b pEff := by
  rw [probed_quadratic_loss_effective_bias s s b pEff,
      probed_quadratic_loss_effective_bias s a b pEff]
  have h1 : 0 ≤ a - s := sub_nonneg.mpr hGe
  have h2 : 0 ≤ pEff / 2 - b := by linarith
  have hZero : (s - (s + (b - pEff / 2))) ^ 2 = (pEff / 2 - b) ^ 2 := by ring
  have hPos : a - (s + (b - pEff / 2)) = (a - s) + (pEff / 2 - b) := by ring
  rw [hZero, hPos]
  nlinarith

theorem probed_effective_bias_below_quarter_iff (b pEff : ℝ) :
    b - pEff / 2 < (1 : ℝ) / 4 ↔ 2 * (b - (1 : ℝ) / 4) < pEff := by
  constructor <;> intro h <;> linarith

/-- Symmetric absolute-deviation probed sender loss matching `mc4_core.py` (`(a - (s + b))^2 + pEff * |a - s|`). -/
noncomputable def probedAbsSenderLoss (s a b pEff : ℝ) : ℝ :=
  (a - (s + b)) ^ 2 + pEff * |a - s|

/-- **Global Truthful Weak Optimality Under Absolute Probes (`probed_abs_truthful_global_min`):**
For ALL `a : ℝ` (both `s ≤ a` and `a < s`), when `0 ≤ b`, `0 ≤ pEff`, and `2 * b ≤ pEff`, truthful
action `a = s` weakly minimizes `probedAbsSenderLoss` (`probedAbsSenderLoss s s b pEff ≤ probedAbsSenderLoss s a b pEff`). -/
theorem probed_abs_truthful_global_min (s a b pEff : ℝ)
    (hb : 0 ≤ b) (hp : 0 ≤ pEff) (hThreshold : 2 * b ≤ pEff) :
    probedAbsSenderLoss s s b pEff ≤ probedAbsSenderLoss s a b pEff := by
  dsimp only [probedAbsSenderLoss]
  rw [sub_self, abs_zero, mul_zero, add_zero]
  rcases le_or_gt s a with hGe | hLt
  · have hEqAbs : |a - s| = a - s := abs_of_nonneg (sub_nonneg.mpr hGe)
    rw [hEqAbs]
    have hBase := probed_truthful_once_double_bias s a b pEff hGe hThreshold
    dsimp only [probedSenderLoss] at hBase
    have hZ : (s - (s + b)) ^ 2 + pEff * (s - s) = (s - (s + b)) ^ 2 := by ring
    linarith
  · have hEqAbs : |a - s| = -(a - s) := abs_of_neg (sub_neg.mpr hLt)
    rw [hEqAbs]
    have hDiffPos : 0 < s - a := sub_pos.mpr hLt
    have hAlg :
        (a - (s + b)) ^ 2 + pEff * (s - a) - (s - (s + b)) ^ 2 =
          (s - a) ^ 2 + (2 * b + pEff) * (s - a) := by ring
    have hLin : 0 ≤ (2 * b + pEff) * (s - a) := mul_nonneg (by linarith) (le_of_lt hDiffPos)
    have hSq : 0 ≤ (s - a) ^ 2 := sq_nonneg _
    linarith

/-! ## Section 5: Monotone `N`-Interval Partition Equilibria ↔ `CSPartition` -/

/-- Posterior-mean action of cell `i` (`[a i, a (i + 1)]`) under Uniform[0, 1]. -/
noncomputable def cellMidpoint (a : Nat → ℝ) (i : Nat) : ℝ :=
  (a i + a (i + 1)) / 2

/-- **General `N`-Interval Receiver Posterior-Mean Optimality (`csPartition_receiver_best_response`):**
For ANY `CSPartition b N a` and ANY cell `i < N`, `cellMidpoint a i` weakly minimizes Uniform[0, 1]
quadratic loss over `[a i, a (i + 1)]`, achieving exact **integrated cell loss**
`(a (i + 1) - a i)^3 / 12` (corresponding to conditional cell MSE `(a (i + 1) - a i)^2 / 12`). -/
theorem csPartition_receiver_best_response {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : CSPartition b N a) (i : Nat) (hi : i < N) :
    (∀ act : ℝ,
      quadAntideriv (cellMidpoint a i) (a (i + 1)) - quadAntideriv (cellMidpoint a i) (a i) ≤
        quadAntideriv act (a (i + 1)) - quadAntideriv act (a i)) ∧
    quadAntideriv (cellMidpoint a i) (a (i + 1)) - quadAntideriv (cellMidpoint a i) (a i) =
      (a (i + 1) - a i) ^ 3 / 12 := by
  have hDiff : 0 ≤ a (i + 1) - a i := sub_nonneg.mpr (le_of_lt (P.hMono i hi))
  refine ⟨fun act => ?_, ?_⟩
  · rw [quadIntervalLoss_eq_midpoint_plus_variance (cellMidpoint a i) (a i) (a (i + 1)),
        quadIntervalLoss_eq_midpoint_plus_variance act (a i) (a (i + 1))]
    have hZ : (a i + a (i + 1)) / 2 - cellMidpoint a i = 0 := by
      dsimp only [cellMidpoint]
      ring
    rw [hZ]
    have hSq : 0 ≤ (a (i + 1) - a i) * ((a i + a (i + 1)) / 2 - act) ^ 2 :=
      mul_nonneg hDiff (sq_nonneg _)
    linarith
  · rw [quadIntervalLoss_eq_midpoint_plus_variance (cellMidpoint a i) (a i) (a (i + 1))]
    dsimp only [cellMidpoint]
    ring

/-- **General `N`-Interval Sender Incentive Compatibility (`csPartition_sender_incentive_compatible`):**
For ANY `CSPartition b N a` and ANY interior boundary `a (i + 1)` (`i + 2 ≤ N`),
`senderQuadLoss b s (cellMidpoint a i) - senderQuadLoss b s (cellMidpoint a (i + 1)) = (a (i + 2) - a i) * (s - a (i + 1))`,
so every type strictly prefers its own interval cell and interior boundaries are exact indifference points. -/
theorem csPartition_sender_incentive_compatible {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : CSPartition b N a) (i : Nat) (hi : i + 2 ≤ N) (s : ℝ) :
    senderQuadLoss b s (cellMidpoint a i) - senderQuadLoss b s (cellMidpoint a (i + 1)) =
      (a (i + 2) - a i) * (s - a (i + 1)) ∧
    (s = a (i + 1) →
      senderQuadLoss b s (cellMidpoint a i) = senderQuadLoss b s (cellMidpoint a (i + 1))) ∧
    (s < a (i + 1) →
      senderQuadLoss b s (cellMidpoint a i) < senderQuadLoss b s (cellMidpoint a (i + 1))) ∧
    (a (i + 1) < s →
      senderQuadLoss b s (cellMidpoint a (i + 1)) < senderQuadLoss b s (cellMidpoint a i)) := by
  have hStep := P.hIndiff i hi
  have hAlg :
      senderQuadLoss b s (cellMidpoint a i) - senderQuadLoss b s (cellMidpoint a (i + 1)) -
        (a (i + 2) - a i) * (s - a (i + 1)) =
        -((a (i + 2) - a i) / 4) * ((a (i + 2) - a (i + 1)) - ((a (i + 1) - a i) + 4 * b)) := by
    dsimp only [senderQuadLoss, cellMidpoint]
    rw [show i + 1 + 1 = i + 2 from rfl]
    ring
  have hId :
      senderQuadLoss b s (cellMidpoint a i) - senderQuadLoss b s (cellMidpoint a (i + 1)) =
        (a (i + 2) - a i) * (s - a (i + 1)) := by
    linear_combination hAlg - ((a (i + 2) - a i) / 4) * hStep
  have hGapPos : 0 < a (i + 2) - a i := by
    have h1 : a i < a (i + 1) := P.hMono i (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self i)) hi)
    have h2 : a (i + 1) < a (i + 2) := P.hMono (i + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (i + 1)) hi)
    linarith
  refine ⟨hId, fun hEq => ?_, fun hLt => ?_, fun hGt => ?_⟩
  · have hZ : senderQuadLoss b s (cellMidpoint a i) - senderQuadLoss b s (cellMidpoint a (i + 1)) = 0 := by
      rw [hId, hEq, sub_self, mul_zero]
    exact sub_eq_zero.mp hZ
  · have hNeg : (a (i + 2) - a i) * (s - a (i + 1)) < 0 :=
      mul_neg_of_pos_of_neg hGapPos (sub_neg.mpr hLt)
    linarith
  · have hPos : 0 < (a (i + 2) - a i) * (s - a (i + 1)) :=
      mul_pos hGapPos (sub_pos.mpr hGt)
    linarith

/-- **Converse Bayes–Nash Equilibrium → `CSPartition` Bridge (`monotone_equilibrium_implies_csPartition`):**
Any strictly increasing Uniform[0, 1] boundary sequence `0 = a 0 < ... < a N = 1` whose interior
boundaries satisfy sender indifference between adjacent posterior midpoints `cellMidpoint a i` and
`cellMidpoint a (i + 1)` necessarily obeys the `4 * b` difference equation and forms a `CSPartition`. -/
theorem monotone_equilibrium_implies_csPartition {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (hb : 0 < b) (h0 : a 0 = 0) (hN : a N = 1)
    (hMono : ∀ i, i < N → a i < a (i + 1))
    (hIndiffEq : ∀ i, i + 2 ≤ N →
      senderQuadLoss b (a (i + 1)) (cellMidpoint a i) =
        senderQuadLoss b (a (i + 1)) (cellMidpoint a (i + 1))) :
    Nonempty (CSPartition b N a) := by
  refine ⟨⟨hb, h0, hN, hMono, ?_⟩⟩
  intro i hi
  have h1 : a i < a (i + 1) := hMono i (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self i)) hi)
  have h2 : a (i + 1) < a (i + 2) := hMono (i + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (i + 1)) hi)
  have hGapNe : a (i + 2) - a i ≠ 0 := ne_of_gt (by linarith)
  have hZero :
      senderQuadLoss b (a (i + 1)) (cellMidpoint a i) -
        senderQuadLoss b (a (i + 1)) (cellMidpoint a (i + 1)) = 0 :=
    sub_eq_zero.mpr (hIndiffEq i hi)
  have hProd : (a (i + 2) - a i) * ((a (i + 2) - a (i + 1)) - ((a (i + 1) - a i) + 4 * b)) = 0 := by
    have hAlg :
        (a (i + 2) - a i) * ((a (i + 2) - a (i + 1)) - ((a (i + 1) - a i) + 4 * b)) =
          -4 * (senderQuadLoss b (a (i + 1)) (cellMidpoint a i) -
            senderQuadLoss b (a (i + 1)) (cellMidpoint a (i + 1))) := by
      dsimp only [senderQuadLoss, cellMidpoint]
      rw [show i + 1 + 1 = i + 2 from rfl]
      ring
    linarith
  rcases mul_eq_zero.mp hProd with hL | hR
  · exact absurd hL hGapNe
  · linarith

/-- **General Monotone Equilibrium Quarter-Bias Babbling (`monotone_equilibrium_quarter_bias_babbling`):**
Direct corollary uniting equilibrium indifference and `crawford_sobel_quarter_bias_forces_babbling`:
NO monotone Uniform[0, 1] cheap-talk interval equilibrium with `2 ≤ N` exists whenever `1 / 4 ≤ b`. -/
theorem monotone_equilibrium_quarter_bias_babbling {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (hb : (1 : ℝ) / 4 ≤ b) (hN : 2 ≤ N)
    (h0 : a 0 = 0) (hN1 : a N = 1)
    (hMono : ∀ i, i < N → a i < a (i + 1))
    (hIndiffEq : ∀ i, i + 2 ≤ N →
      senderQuadLoss b (a (i + 1)) (cellMidpoint a i) =
        senderQuadLoss b (a (i + 1)) (cellMidpoint a (i + 1))) :
    False :=
  have ⟨P⟩ := monotone_equilibrium_implies_csPartition
    (lt_of_lt_of_le (by norm_num) hb) h0 hN1 hMono hIndiffEq
  crawford_sobel_quarter_bias_forces_babbling hb hN P

theorem csPartition_mono_le {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : CSPartition b N a) : ∀ {m n : Nat}, m ≤ n → n ≤ N → a m ≤ a n
  | m, 0, hmn, _ => by
    have hm0 : m = 0 := Nat.le_zero.mp hmn
    rw [hm0]
  | m, n + 1, hmn, hnN => by
    rcases Nat.eq_or_lt_of_le hmn with rfl | hLt
    · exact le_refl _
    · have hmn' : m ≤ n := Nat.le_of_lt_succ hLt
      have hStep : a n < a (n + 1) := P.hMono n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hnN)
      exact le_trans (csPartition_mono_le P hmn' (Nat.le_trans (Nat.le_succ n) hnN)) (le_of_lt hStep)

theorem csPartition_sender_step_right {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : CSPartition b N a) {i : Nat} (s : ℝ) :
    ∀ k, i ≤ k → k < N → s ≤ a (i + 1) →
      senderQuadLoss b s (cellMidpoint a i) ≤ senderQuadLoss b s (cellMidpoint a k)
  | 0, hik, _, _ => by
    have hi0 : i = 0 := Nat.le_zero.mp hik
    rw [hi0]
  | k + 1, hik, hkN, hs => by
    rcases Nat.eq_or_lt_of_le hik with rfl | hLt
    · exact le_refl _
    · have hik' : i ≤ k := Nat.le_of_lt_succ hLt
      have hkN0 : k < N := Nat.lt_trans (Nat.lt_succ_self k) hkN
      have ih := csPartition_sender_step_right P s k hik' hkN0 hs
      have hLeIndiff : a (i + 1) ≤ a (k + 1) :=
        csPartition_mono_le P (Nat.succ_le_succ hik') (le_of_lt hkN)
      have hsLe : s ≤ a (k + 1) := le_trans hs hLeIndiff
      have hIC := csPartition_sender_incentive_compatible P k hkN s
      have hStepLe : senderQuadLoss b s (cellMidpoint a k) ≤ senderQuadLoss b s (cellMidpoint a (k + 1)) := by
        rcases eq_or_lt_of_le hsLe with hEq | hStrict
        · exact le_of_eq (hIC.2.1 hEq)
        · exact le_of_lt (hIC.2.2.1 hStrict)
      exact le_trans ih hStepLe

theorem csPartition_sender_step_left {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : CSPartition b N a) {j : Nat} (s : ℝ) :
    ∀ i, j ≤ i → i < N → a i ≤ s →
      senderQuadLoss b s (cellMidpoint a i) ≤ senderQuadLoss b s (cellMidpoint a j)
  | 0, hji, _, _ => by
    have hj0 : j = 0 := Nat.le_zero.mp hji
    rw [hj0]
  | k + 1, hji, hkN, hs => by
    rcases Nat.eq_or_lt_of_le hji with rfl | hLt
    · exact le_refl _
    · have hjk : j ≤ k := Nat.le_of_lt_succ hLt
      have hkN0 : k < N := Nat.lt_trans (Nat.lt_succ_self k) hkN
      have haMono : a k < a (k + 1) := P.hMono k hkN0
      have ih := csPartition_sender_step_left P s k hjk hkN0 (le_trans (le_of_lt haMono) hs)
      have hIC := csPartition_sender_incentive_compatible P k hkN s
      have hStepLe : senderQuadLoss b s (cellMidpoint a (k + 1)) ≤ senderQuadLoss b s (cellMidpoint a k) := by
        rcases eq_or_lt_of_le hs with hEq | hStrict
        · exact le_of_eq (hIC.2.1 hEq.symm).symm
        · exact le_of_lt (hIC.2.2.2 hStrict)
      exact le_trans hStepLe ih

/-- **All-Cell Global Sender Incentive Compatibility (`csPartition_sender_all_cells_best`):**
Any type `s ∈ [a i, a (i + 1)]` weakly prefers `cellMidpoint a i` over EVERY cell `j < N`
(both left `j ≤ i` and right `i ≤ j`), strengthening adjacent indifference to all-message deviations. -/
theorem csPartition_sender_all_cells_best {b : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : CSPartition b N a) (i : Nat) (hi : i < N) (s : ℝ)
    (hLow : a i ≤ s) (hHigh : s ≤ a (i + 1)) :
    ∀ j, j < N → senderQuadLoss b s (cellMidpoint a i) ≤ senderQuadLoss b s (cellMidpoint a j) := by
  intro j hjN
  rcases le_or_gt i j with hij | hji
  · exact csPartition_sender_step_right P s j hij hjN hHigh
  · exact csPartition_sender_step_left P s i (le_of_lt hji) hi hLow

/-! ## Section 6: Geometric Survival Decay, 3-Regime Probes, & Grid Knife-Edge (Row MC5) -/

/-- Single-generation miss probability `(m / (m + 1)) ^ N` of missing a given atom under `N`
i.i.d. uniform draws from an `m + 1`-symbol alphabet. -/
noncomputable def singleGenMissProb (m N : Nat) : ℝ :=
  ((m : ℝ) / ((m + 1 : Nat) : ℝ)) ^ N

/-- `T`-generation survival probability `(1 - singleGenMissProb m N) ^ T` for one atom under
unstructured generational sampling. -/
noncomputable def randomSurvivalProb (m N T : Nat) : ℝ :=
  (1 - singleGenMissProb m N) ^ T

theorem singleGenMissProb_pos_and_lt_one {m N : Nat} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    0 < singleGenMissProb m N ∧ singleGenMissProb m N < 1 := by
  unfold singleGenMissProb
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hDenPos : (0 : ℝ) < ((m + 1 : Nat) : ℝ) := by positivity
  have hmLt : (m : ℝ) < ((m + 1 : Nat) : ℝ) := by
    push_cast
    linarith
  have hqPos : 0 < (m : ℝ) / ((m + 1 : Nat) : ℝ) := div_pos hmPos hDenPos
  have hqLt : (m : ℝ) / ((m + 1 : Nat) : ℝ) < 1 := (div_lt_one hDenPos).mpr hmLt
  have hNne : N ≠ 0 := Nat.ne_of_gt hN
  exact ⟨pow_pos hqPos N, pow_lt_one₀ (le_of_lt hqPos) hqLt hNne⟩

/-- **Geometric Survival Decay of Unstructured Random Sampling
(`random_sampling_survival_decays_geometrically`):**
For any non-trivial atomic inventory (`1 ≤ m`) and any fixed per-generation sample count
(`1 ≤ N`), random survival `(1 - singleGenMissProb m N) ^ T`:
1. Remains strictly positive for every finite `T`;
2. Strictly decays every generation (`S (T + 1) < S T`);
3. Drops below EVERY tolerance `ε > 0` for all `T ≥ T₀`, contrasting with the `O(1)`-in-`T` explicit
   primer `atomicExemplars m` of size `m + 1` (`sampled_iterated_learning_survives_forever`). -/
theorem random_sampling_survival_decays_geometrically {m N : Nat} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (∀ T : Nat, 0 < randomSurvivalProb m N T) ∧
    (∀ T : Nat, randomSurvivalProb m N (T + 1) < randomSurvivalProb m N T) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : Nat, ∀ T : Nat, T₀ ≤ T → randomSurvivalProb m N T < ε) := by
  obtain ⟨hpPos, hpLt⟩ := singleGenMissProb_pos_and_lt_one hm hN
  have hrPos : 0 < 1 - singleGenMissProb m N := sub_pos.mpr hpLt
  have hrLt : 1 - singleGenMissProb m N < 1 := sub_lt_self 1 hpPos
  refine ⟨fun T => pow_pos hrPos T, fun T => ?_, fun ε hε => ?_⟩
  · unfold randomSurvivalProb
    rw [pow_succ]
    calc
      (1 - singleGenMissProb m N) ^ T * (1 - singleGenMissProb m N)
          < (1 - singleGenMissProb m N) ^ T * 1 :=
        mul_lt_mul_of_pos_left hrLt (pow_pos hrPos T)
      _ = (1 - singleGenMissProb m N) ^ T := mul_one _
  · obtain ⟨T₀, hT₀⟩ := exists_pow_lt_of_lt_one hε hrLt
    refine ⟨T₀, fun T hT => ?_⟩
    unfold randomSurvivalProb
    exact lt_of_le_of_lt
      (pow_le_pow_of_le_one (le_of_lt hrPos) (le_of_lt hrLt) hT)
      hT₀

/-- Concrete `MC3` (`m = 2, N = 9`) witness contrasting decaying random survival against exact `3`-atom
explicit primer coverage `(atomicExemplars 2).length = 3`. -/
theorem random_sampling_vs_primer_separation :
    0 < singleGenMissProb 2 9 ∧
    randomSurvivalProb 2 9 1 < 1 ∧
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : Nat, ∀ T : Nat, T₀ ≤ T → randomSurvivalProb 2 9 T < ε) ∧
    (MultiLevelCodes.Learning.atomicExemplars 2).length = 3 :=
  ⟨(singleGenMissProb_pos_and_lt_one (by decide) (by decide)).1,
   by
     have hDec := (random_sampling_survival_decays_geometrically (m := 2) (N := 9)
       (by decide) (by decide)).2.1 0
     have hZero : randomSurvivalProb 2 9 0 = 1 := by
       unfold randomSurvivalProb
       simp
     rwa [hZero] at hDec,
   (random_sampling_survival_decays_geometrically (m := 2) (N := 9) (by decide) (by decide)).2.2,
   MultiLevelCodes.Learning.atomicExemplars_length 2⟩

/-! ## Section 6: Exact Three-Regime Probed Crawford–Sobel Partition Theorem (Row MC4) -/

/-- Exact full absolute-value probed sender objective
`L_S(s, a) = (a - (s + b))^2 + κ * |a - s|` (`κ = probe_prob * probe_penalty ≥ 0`). -/
noncomputable def absProbedSenderLoss (b κ s a : ℝ) : ℝ :=
  (a - (s + b)) ^ 2 + κ * |a - s|

/-- Monotone `N`-interval equilibrium partition `0 = a 0 < a 1 < ... < a N = 1` under sender
bias `b > 0` and probe strength `κ ≥ 0` satisfying interior boundary indifference for `absProbedSenderLoss`. -/
structure ProbedCSPartition (b κ : ℝ) (N : Nat) (a : Nat → ℝ) where
  hb : 0 < b
  hκ : 0 ≤ κ
  h0 : a 0 = 0
  hN : a N = 1
  hMono : ∀ i, i < N → a i < a (i + 1)
  hIndiff : ∀ i, i + 2 ≤ N →
    absProbedSenderLoss b κ (a (i + 1)) ((a i + a (i + 1)) / 2) =
    absProbedSenderLoss b κ (a (i + 1)) ((a (i + 1) + a (i + 2)) / 2)

/-- **Exact Probed Indifference Recursion (`probed_cs_indifference_step`):**
At any interior boundary `a (i + 1)`, with left width `ΔL = a (i + 1) - a i > 0` and right width
`ΔR = a (i + 2) - a (i + 1) > 0`, exact indifference gives
`ΔR ^ 2 + 2 * (κ - 2 * b) * ΔR = ΔL ^ 2 + 2 * (κ + 2 * b) * ΔL`. -/
theorem probed_cs_indifference_step {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : ProbedCSPartition b κ N a) {i : Nat} (hi : i + 2 ≤ N) :
    (a (i + 2) - a (i + 1)) ^ 2 + 2 * (κ - 2 * b) * (a (i + 2) - a (i + 1)) =
    (a (i + 1) - a i) ^ 2 + 2 * (κ + 2 * b) * (a (i + 1) - a i) := by
  have hi1 : i < N := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ i)) hi
  have hi2 : i + 1 < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self (i + 1)) hi
  have hMonoL : a i < a (i + 1) := P.hMono i hi1
  have hMonoR : a (i + 1) < a (i + 2) := P.hMono (i + 1) hi2
  have hNeg : (a i + a (i + 1)) / 2 - a (i + 1) < 0 := by linarith
  have hPos : 0 < (a (i + 1) + a (i + 2)) / 2 - a (i + 1) := by linarith
  have hInd := P.hIndiff i hi
  unfold absProbedSenderLoss at hInd
  rw [abs_of_neg hNeg, abs_of_pos hPos] at hInd
  linarith

/-- **Sub-Threshold Step-Width Inflation (`probed_cs_step_gap_ge`):**
Whenever `κ < 2 * b`, each successive interval width grows by at least `4 * b - 2 * κ > 0`. -/
theorem probed_cs_step_gap_ge {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : ProbedCSPartition b κ N a) (_hκLt : κ < 2 * b) {i : Nat} (hi : i + 2 ≤ N) :
    4 * b - 2 * κ ≤ (a (i + 2) - a (i + 1)) - (a (i + 1) - a i) := by
  set dL : ℝ := a (i + 1) - a i
  set dR : ℝ := a (i + 2) - a (i + 1)
  have hi1 : i < N := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ i)) hi
  have hi2 : i + 1 < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self (i + 1)) hi
  have hdLPos : 0 < dL := sub_pos.mpr (P.hMono i hi1)
  have hdRPos : 0 < dR := sub_pos.mpr (P.hMono (i + 1) hi2)
  have hStep := probed_cs_indifference_step P hi
  change dR ^ 2 + 2 * (κ - 2 * b) * dR = dL ^ 2 + 2 * (κ + 2 * b) * dL at hStep
  have hFactor : (dR - (dL + (4 * b - 2 * κ))) * (dR + dL) = 4 * κ * dL := by
    calc
      (dR - (dL + (4 * b - 2 * κ))) * (dR + dL)
          = (dR ^ 2 + 2 * (κ - 2 * b) * dR) - (dL ^ 2 + 2 * (κ + 2 * b) * dL) + 4 * κ * dL := by
        ring
      _ = 4 * κ * dL := by rw [hStep]; ring
  have hSumPos : 0 < dR + dL := add_pos hdRPos hdLPos
  have hRhsNonneg : 0 ≤ 4 * κ * dL := by
    have h4 : 0 ≤ 4 * κ := mul_nonneg (by norm_num) P.hκ
    exact mul_nonneg h4 (le_of_lt hdLPos)
  have hDiffNonneg : 0 ≤ dR - (dL + (4 * b - 2 * κ)) := by
    by_contra hNeg
    have hNeg' : dR - (dL + (4 * b - 2 * κ)) < 0 := lt_of_not_ge hNeg
    have hProdNeg : (dR - (dL + (4 * b - 2 * κ))) * (dR + dL) < 0 :=
      mul_neg_of_neg_of_pos hNeg' hSumPos
    linarith
  linarith

theorem probed_cs_step_diff_ge {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : ProbedCSPartition b κ N a) (hκLt : κ < 2 * b) :
    ∀ i : Nat, i + 1 ≤ N → a 1 + (4 * b - 2 * κ) * (i : ℝ) ≤ a (i + 1) - a i
  | 0, _ => by
    rw [P.h0]
    simp
  | i + 1, hi => by
    have hiPrev : i + 1 ≤ N := Nat.le_trans (Nat.le_succ (i + 1)) hi
    have hPrev := probed_cs_step_diff_ge P hκLt i hiPrev
    have hGap := probed_cs_step_gap_ge P hκLt hi
    push_cast
    linarith

theorem probed_cs_boundary_lower_bound {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : ProbedCSPartition b κ N a) (hκLt : κ < 2 * b) :
    ∀ k : Nat, k ≤ N →
      (k : ℝ) * a 1 + (2 * b - κ) * (k : ℝ) * ((k : ℝ) - 1) ≤ a k
  | 0, _ => by
    rw [P.h0]
    simp
  | k + 1, hk => by
    have hkPrev : k ≤ N := Nat.le_trans (Nat.le_succ k) hk
    have hPrev := probed_cs_boundary_lower_bound P hκLt k hkPrev
    have hDiff := probed_cs_step_diff_ge P hκLt k hk
    push_cast
    linarith

/-- **Sub-Threshold Finite Resolution Ceiling (`probed_below_two_bias_caps_resolution`):**
Whenever `κ < 2 * b`, EVERY `N`-interval probed equilibrium (`1 ≤ N`) satisfies
`(2 * b - κ) * N * (N - 1) < 1`. In particular, probing below `2 * b` caps resolution strictly
below the full partition count even when it breaks total babbling. -/
theorem probed_below_two_bias_caps_resolution {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (P : ProbedCSPartition b κ N a) (hκLt : κ < 2 * b) (hN : 1 ≤ N) :
    (2 * b - κ) * (N : ℝ) * ((N : ℝ) - 1) < 1 := by
  have hBnd := probed_cs_boundary_lower_bound P hκLt N (le_refl N)
  rw [P.hN] at hBnd
  have hA1Pos : 0 < a 1 := by
    have h0lt := P.hMono 0 hN
    rwa [P.h0] at h0lt
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMulPos : 0 < (N : ℝ) * a 1 := mul_pos hNPos hA1Pos
  linarith

/-- Concrete `MC3` (`P-C3`) impossibility proof: at `b = 7 / 20 = 0.35`, `κ = 1 / 4 = 0.25`,
`(2 * b - κ) = 9 / 20`, so NO `ProbedCSPartition` with `3 ≤ N` exists (exact ceiling `N ≤ 2`). -/
theorem probed_mc3_point_caps_at_two {N : Nat} {a : Nat → ℝ}
    (hN : 3 ≤ N) (P : ProbedCSPartition ((7 : ℝ) / 20) ((1 : ℝ) / 4) N a) : False := by
  have hCeil := probed_below_two_bias_caps_resolution P (by norm_num) (Nat.le_trans (by decide) hN)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : (2 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hProd : (27 : ℝ) / 10 ≤ ((2 * ((7 : ℝ) / 20) - (1 : ℝ) / 4) * (N : ℝ) * ((N : ℝ) - 1)) := by
    nlinarith
  linarith

/-- **Regime 1: Complete Babbling Collapse (`probed_collapse_below_escape_threshold`):**
Whenever `κ ≤ 2 * b - 1 / 2`, NO informative (`2 ≤ N`) `ProbedCSPartition` exists: only babbling
(`N = 1`) survives. -/
theorem probed_collapse_below_escape_threshold {b κ : ℝ} {N : Nat} {a : Nat → ℝ}
    (hCollapse : κ ≤ 2 * b - (1 : ℝ) / 2) (hN : 2 ≤ N) (P : ProbedCSPartition b κ N a) : False := by
  have hκLt : κ < 2 * b := by linarith
  have hCeil := probed_below_two_bias_caps_resolution P hκLt (Nat.le_trans (by decide) hN)
  have hHalf : (1 : ℝ) / 2 ≤ 2 * b - κ := by linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have h1 : (1 : ℝ) ≤ (2 * b - κ) * (N : ℝ) := by nlinarith
  have hProd : 1 ≤ (2 * b - κ) * (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  linarith

/-- Explicit closed-form 2-interval boundary for probed Crawford–Sobel equilibria:
`a₁ = 1 / 2 - 2 * b / (1 + 2 * κ)`. -/
noncomputable def probedTwoIntervalBoundary (b κ : ℝ) : Nat → ℝ
  | 0 => 0
  | 1 => (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ)
  | _ => 1

/-- **Regime 2: Exact Closed-Form 2-Interval Equilibrium (`probed_two_interval_exact_equilibrium`):**
Whenever `0 < b`, `0 ≤ κ`, and `2 * b - 1 / 2 < κ`, `probedTwoIntervalBoundary b κ` is a valid
`ProbedCSPartition b κ 2`, yields strictly smaller MSE than babbling (`1 / 12`), and at
`(b, κ) = (0.35, 0.25)` equals `a₁ = 1 / 30` with uniform MSE `271 / 3600 ≈ 0.075278`. -/
theorem probed_two_interval_exact_equilibrium {b κ : ℝ}
    (hb : 0 < b) (hκ : 0 ≤ κ) (hEscape : 2 * b - (1 : ℝ) / 2 < κ) :
    Nonempty (ProbedCSPartition b κ 2 (probedTwoIntervalBoundary b κ)) ∧
    ((probedTwoIntervalBoundary b κ 1) ^ 3 + (1 - probedTwoIntervalBoundary b κ 1) ^ 3) / 12 < (1 : ℝ) / 12 := by
  have hDenPos : 0 < 1 + 2 * κ := by linarith
  have hDenNe : 1 + 2 * κ ≠ 0 := ne_of_gt hDenPos
  have hA1Pos : 0 < (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ) := by
    have hNum : 0 < (1 + 2 * κ) - 4 * b := by linarith
    have hId : (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ) = ((1 + 2 * κ) - 4 * b) / (2 * (1 + 2 * κ)) := by
      field_simp
      ring
    rw [hId]
    exact div_pos hNum (by linarith)
  have hA1LtHalf : (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ) < (1 : ℝ) / 2 := by
    have hDivPos : 0 < 2 * b / (1 + 2 * κ) := div_pos (by linarith) hDenPos
    linarith
  have hA1LtOne : (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ) < 1 := by linarith
  refine ⟨⟨⟨hb, hκ, rfl, rfl, ?_, ?_⟩⟩, ?_⟩
  · intro i hi
    match i with
    | 0 =>
      dsimp only [probedTwoIntervalBoundary]
      exact hA1Pos
    | 1 =>
      dsimp only [probedTwoIntervalBoundary]
      exact hA1LtOne
    | _ + 2 => exact absurd hi (by omega)
  · intro i hi
    match i with
    | 0 =>
      dsimp only [probedTwoIntervalBoundary, absProbedSenderLoss]
      have hNeg : (0 + ((1 : ℝ) / 2 - 2 * b / (1 + 2 * κ))) / 2 - ((1 : ℝ) / 2 - 2 * b / (1 + 2 * κ)) < 0 := by
        linarith
      have hPos : 0 < (((1 : ℝ) / 2 - 2 * b / (1 + 2 * κ)) + 1) / 2 - ((1 : ℝ) / 2 - 2 * b / (1 + 2 * κ)) := by
        linarith
      rw [abs_of_neg hNeg, abs_of_pos hPos]
      field_simp
      ring
    | _ + 1 => exact absurd hi (by omega)
  · dsimp only [probedTwoIntervalBoundary]
    set a1 : ℝ := (1 : ℝ) / 2 - 2 * b / (1 + 2 * κ)
    have hGap : 0 < 1 - (a1 ^ 3 + (1 - a1) ^ 3) := by
      have hId : 1 - (a1 ^ 3 + (1 - a1) ^ 3) = 3 * a1 * (1 - a1) := by ring
      rw [hId]
      have h1m : 0 < 1 - a1 := sub_pos.mpr hA1LtOne
      positivity
    linarith

theorem probed_mc3_two_interval_numbers :
    probedTwoIntervalBoundary ((7 : ℝ) / 20) ((1 : ℝ) / 4) 1 = (1 : ℝ) / 30 ∧
    ((probedTwoIntervalBoundary ((7 : ℝ) / 20) ((1 : ℝ) / 4) 1) ^ 3 +
      (1 - probedTwoIntervalBoundary ((7 : ℝ) / 20) ((1 : ℝ) / 4) 1) ^ 3) / 12 = (271 : ℝ) / 3600 := by
  dsimp only [probedTwoIntervalBoundary]
  constructor <;> norm_num

/-- **Regime 3: Strict Global Truthfulness at `2 * b ≤ κ`
(`probed_strict_global_truthful_of_ge_two_bias`):**
Handling BOTH upward (`s < a`) and downward (`a < s`) deviations via the full absolute-value penalty
`κ * |a - s|`: whenever `0 ≤ b` and `2 * b ≤ κ`, truthful revelation `a = s` strictly dominates EVERY
deviation `a ≠ s` (`absProbedSenderLoss b κ s s < absProbedSenderLoss b κ s a`). -/
theorem probed_strict_global_truthful_of_ge_two_bias {b κ : ℝ}
    (hb : 0 ≤ b) (hThresh : 2 * b ≤ κ) :
    ∀ s a : ℝ, a ≠ s → absProbedSenderLoss b κ s s < absProbedSenderLoss b κ s a := by
  intro s a hNe
  unfold absProbedSenderLoss
  have hSelf : (s - (s + b)) ^ 2 + κ * |s - s| = b ^ 2 := by
    simp
  rw [hSelf]
  rcases lt_or_gt_of_ne hNe with hLt | hGt
  · have hNeg : a - s < 0 := sub_neg.mpr hLt
    have hdPos : 0 < s - a := sub_pos.mpr hLt
    rw [abs_of_neg hNeg]
    have hExp : (a - (s + b)) ^ 2 + κ * -(a - s) - b ^ 2 =
        (s - a) ^ 2 + (κ + 2 * b) * (s - a) := by ring
    have hNonneg : 0 ≤ (κ + 2 * b) * (s - a) := by linarith [mul_nonneg (by linarith : 0 ≤ κ + 2 * b) (le_of_lt hdPos)]
    have hSq : 0 < (s - a) ^ 2 := sq_pos_of_pos hdPos
    linarith
  · have hPos : 0 < a - s := sub_pos.mpr hGt
    rw [abs_of_pos hPos]
    have hExp : (a - (s + b)) ^ 2 + κ * (a - s) - b ^ 2 =
        (a - s) ^ 2 + (κ - 2 * b) * (a - s) := by ring
    have hNonneg : 0 ≤ (κ - 2 * b) * (a - s) := mul_nonneg (sub_nonneg.mpr hThresh) (le_of_lt hPos)
    have hSq : 0 < (a - s) ^ 2 := sq_pos_of_pos hPos
    linarith

/-- **Exact Necessary & Sufficient Probe Threshold (`probed_global_truthful_iff`):**
For `0 ≤ b` and `0 ≤ κ`, global truthfulness (`∀ s a, L_S(s, s) ≤ L_S(s, a)`) holds if and only if
`2 * b ≤ κ`. For any `κ < 2 * b`, deviation `a = b - κ / 2 > 0` at `s = 0` strictly beats truth. -/
theorem probed_global_truthful_iff {b κ : ℝ} (hb : 0 ≤ b) (_hκ : 0 ≤ κ) :
    (∀ s a : ℝ, absProbedSenderLoss b κ s s ≤ absProbedSenderLoss b κ s a) ↔ 2 * b ≤ κ := by
  refine ⟨fun hAll => ?_, fun hGe s a => ?_⟩
  · by_contra hLt
    have hκLt : κ < 2 * b := lt_of_not_ge hLt
    have hW := hAll 0 (b - κ / 2)
    unfold absProbedSenderLoss at hW
    have hPos : 0 < b - κ / 2 - 0 := by linarith
    rw [abs_of_pos hPos] at hW
    have hSelf : (0 - (0 + b)) ^ 2 + κ * |0 - 0| = b ^ 2 := by simp
    rw [hSelf] at hW
    have hDiff : ((b - κ / 2) - (0 + b)) ^ 2 + κ * (b - κ / 2 - 0) - b ^ 2 = -((b - κ / 2) ^ 2) := by
      ring
    have hSqPos : 0 < (b - κ / 2) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  · by_cases hEq : a = s
    · subst hEq; exact le_rfl
    · exact le_of_lt (probed_strict_global_truthful_of_ge_two_bias hb hGe s a hEq)

/-! ## Section 7: Discrete `G`-Point Uniform Grid Knife-Edge Theorem (Row MC4) -/

/-- Uniform midpoint grid state `s_i = (i + 1/2) / G` (`0 ≤ i < G`). -/
noncomputable def gridPoint (G i : Nat) : ℝ :=
  ((i : ℝ) + (1 : ℝ) / 2) / (G : ℝ)

/-- Receiver posterior mean `k / (2G)` of the left prefix block `{0, ..., k - 1}`. -/
noncomputable def gridLeftMean (G k : Nat) : ℝ :=
  (k : ℝ) / (2 * (G : ℝ))

/-- Receiver posterior mean `(k + G) / (2G)` of the right suffix block `{k, ..., G - 1}`. -/
noncomputable def gridRightMean (G k : Nat) : ℝ :=
  ((k : ℝ) + (G : ℝ)) / (2 * (G : ℝ))

theorem grid_left_block_sum_eq {G : Nat} (hG : G ≠ 0) :
    ∀ k : Nat, (∑ i ∈ Finset.range k, gridPoint G i) = (k : ℝ) * gridLeftMean G k
  | 0 => by simp [gridLeftMean]
  | k + 1 => by
    have ih := grid_left_block_sum_eq hG k
    rw [Finset.sum_range_succ, ih]
    unfold gridPoint gridLeftMean
    have hGNe : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG
    push_cast
    field_simp
    ring

theorem grid_right_block_sum_eq {G k : Nat} (hG : G ≠ 0) (hk : k ≤ G) :
    (∑ i ∈ Finset.Ico k G, gridPoint G i) = ((G : ℝ) - (k : ℝ)) * gridRightMean G k := by
  rw [Finset.sum_Ico_eq_sub _ hk, grid_left_block_sum_eq hG G, grid_left_block_sum_eq hG k]
  unfold gridLeftMean gridRightMean
  have hGNe : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG
  field_simp
  ring

/-- **Discrete `G`-Point Uniform Grid Knife-Edge Theorem (`finite_grid_quarter_bias_knife_edge`):**
Explains `MC3` (`P-C2` at `G = 100, b = 0.25 -> active = 1.60` vs. `b = 0.35 -> 1.00`):
For ANY discrete `G`-point midpoint grid (`2 ≤ G`) partitioned at split `k` (`1 ≤ k < G`):
1. Sender at boundary point `s_{k-1}` weakly prefers the left cluster iff
   `b ≤ 1 / 4 - (k - 1) / (2 * G)`;
2. At `k = 1` and exact `b = 1 / 4`, point `s_0` is in an EXACT tie between `{0}` and `{1, ..., G-1}`
   while every `s_i` (`1 ≤ i < G`) strictly prefers the right cluster;
3. For ALL `1 / 4 < b` and EVERY non-trivial split `1 ≤ k < G`, `s_{k-1}` strictly defects rightward,
   forcing complete collapse of every discrete 2-cluster partition. -/
theorem finite_grid_quarter_bias_knife_edge {G : Nat} (hG : 2 ≤ G) :
    (∀ b : ℝ, ∀ k : Nat, 1 ≤ k → k < G →
      (senderQuadLoss b (gridPoint G (k - 1)) (gridLeftMean G k) ≤
        senderQuadLoss b (gridPoint G (k - 1)) (gridRightMean G k) ↔
       b ≤ (1 : ℝ) / 4 - ((k - 1 : Nat) : ℝ) / (2 * (G : ℝ)))) ∧
    (senderQuadLoss ((1 : ℝ) / 4) (gridPoint G 0) (gridLeftMean G 1) =
        senderQuadLoss ((1 : ℝ) / 4) (gridPoint G 0) (gridRightMean G 1) ∧
      (∀ i : Nat, 1 ≤ i →
        senderQuadLoss ((1 : ℝ) / 4) (gridPoint G i) (gridRightMean G 1) <
          senderQuadLoss ((1 : ℝ) / 4) (gridPoint G i) (gridLeftMean G 1))) ∧
    (∀ b : ℝ, (1 : ℝ) / 4 < b → ∀ k : Nat, 1 ≤ k → k < G →
      senderQuadLoss b (gridPoint G (k - 1)) (gridRightMean G k) <
        senderQuadLoss b (gridPoint G (k - 1)) (gridLeftMean G k)) := by
  have hGNe : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDiffId : ∀ b : ℝ, ∀ k : Nat, 1 ≤ k →
      senderQuadLoss b (gridPoint G (k - 1)) (gridLeftMean G k) -
        senderQuadLoss b (gridPoint G (k - 1)) (gridRightMean G k) =
      b - ((1 : ℝ) / 4 - ((k - 1 : Nat) : ℝ) / (2 * (G : ℝ))) := by
    intro b k hk
    unfold senderQuadLoss gridPoint gridLeftMean gridRightMean
    have hCast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]
      norm_num
    rw [hCast]
    field_simp
    ring
  refine ⟨fun b k hk _ => ?_, ⟨?_, fun i hi => ?_⟩, fun b hb k hk hkG => ?_⟩
  · have hEq := hDiffId b k hk
    constructor <;> intro h <;> linarith
  · have hEq := hDiffId ((1 : ℝ) / 4) 1 (le_refl 1)
    have hK0 : gridPoint G (1 - 1) = gridPoint G 0 := rfl
    have hZ : ((1 - 1 : Nat) : ℝ) = 0 := by norm_num
    rw [hK0, hZ, zero_div] at hEq
    linarith
  · unfold senderQuadLoss gridPoint gridLeftMean gridRightMean
    have hGPos : (0 : ℝ) < (G : ℝ) := by positivity
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hGap :
        (((1 : ℝ) / (2 * (G : ℝ)) - (((i : ℝ) + (1 : ℝ) / 2) / (G : ℝ) + (1 : ℝ) / 4)) ^ 2) -
        (((1 + (G : ℝ)) / (2 * (G : ℝ)) - (((i : ℝ) + (1 : ℝ) / 2) / (G : ℝ) + (1 : ℝ) / 4)) ^ 2) =
        (i : ℝ) / (G : ℝ) := by
      field_simp
      ring
    have hPos : 0 < (i : ℝ) / (G : ℝ) := div_pos (by linarith) hGPos
    push_cast at *
    linarith
  · have hEq := hDiffId b k hk
    have hNonneg : 0 ≤ ((k - 1 : Nat) : ℝ) / (2 * (G : ℝ)) := by positivity
    linarith

end MultiLevelCodes.Dynamics
