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


end MultiLevelCodes.Dynamics
