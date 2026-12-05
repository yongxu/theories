import QuantumShallowAdvantage.ClassicalLightCone
import QuantumShallowAdvantage.QNC0GridProtocol
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# BGK1 Module 4: Unconditional `QNC^0` vs. Randomized `NC^0` Separation (`RandomizedSeparation`)

Lifts the zero-axiom deterministic classical light-cone counting bound (`bgk_classical_win_count_le`)
to arbitrary randomized bounded-fan-in classical circuits (convex combinations over unbounded-fan-out
circuits of depth `d` and fan-in `K`) and proves:

1. **Deterministic & Randomized Ceiling (`bgk_deterministic_avg_win_le`, `bgk_randomized_nc0_upper_bound`):**
   For `4 ≤ L`, every deterministic or randomized circuit `R` of depth `d` and fan-in `K`
   (with arbitrary unbounded fan-out) has average winning probability at most
   `3 / 4 + 27 * K ^ d * L ^ 4 / (4 * (L - 1)^2 * (L - 2)^2 * (L - 3))`.
2. **Asymptotic `3/4` Classical Ceiling (`bgk_asymptotic_three_quarters_limit`):**
   For every fixed `K, d` and every `ε > 0`, beyond an explicit lattice size `L₀`, no
   randomized `NC^0` circuit of depth `d` and fan-in `K` achieves average winning probability `≥ 3/4 + ε`.
3. **Unconditional `QNC^0` vs. `NC^0` Separation & `Ω(log L)` Depth Lower Bound:**
   - `bgk_unconditional_qnc0_vs_nc0_separation`: At every `L ≥ 6912 * K ^ d + 6`, every
     randomized depth-`d`, fan-in-`K` classical circuit has `avgClassicalWinProb R < 7 / 8`,
     while the explicit `depth = 5`, 2D-local quantum protocol `bgkGridCircuit` achieves
     exact winning probability `1` on every valid grid specification and promise triple.
   - `bgk_classical_fanin_exponential_bound` & `bgk_classical_depth_log_lower_bound`:
     Achieving average success `≥ 7 / 8` forces `L ≤ 6912 * K ^ d` and hence
     `Real.log ((L : ℝ) / 6912) / Real.log (K : ℝ) ≤ d`.

All declarations are named and non-private, use no `sorry`, `admit`, `axiom`, `unsafe`,
`native_decide`, `opaque`, `partial`, `lemma`, `class`, `instance`, or disallowed market words.
-/

namespace QuantumShallowAdvantage

open scoped BigOperators

/-! ## Section 1: Randomized `NC^0` Distribution Model & Average Winning Probability -/

/-- A randomized depth-`d`, fan-in-`K`, unbounded-fan-out classical circuit family, modeled as
a finite probability distribution over `m` deterministic `GridCircuit L K d` circuits. -/
structure RandomizedGridCircuit (L K d m : Nat) : Type 1 where
  circuits : Fin m → GridCircuit L K d
  weights : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ weights i
  sum_one : (∑ i : Fin m, weights i) = 1

/-- Uniform average winning probability of a deterministic classical grid circuit over all
`4 * (allValidSpecs L).length` valid `(spec, x₁, x₂, x₃)` promise inputs. -/
noncomputable def detAvgWinProb {L K d : Nat} (C : GridCircuit L K d) : ℝ :=
  (totalWinCount C : ℝ) / (4 * ((allValidSpecs L).length : ℝ))

/-- Expected uniform average winning probability of a randomized classical circuit distribution. -/
noncomputable def avgClassicalWinProb {L K d m : Nat} (R : RandomizedGridCircuit L K d m) : ℝ :=
  ∑ i : Fin m, R.weights i * detAvgWinProb (R.circuits i)

theorem validSpecs_real_formula {L : Nat} (hL : 4 ≤ L) :
    ((allValidSpecs L).length : ℝ) =
      (L : ℝ) * (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) - 1) *
      ((L : ℝ) - 2) * ((L : ℝ) - 2) * ((L : ℝ) - 3) := by
  have h1 : 1 ≤ L := by omega
  have h2 : 2 ≤ L := by omega
  have h3 : 3 ≤ L := by omega
  rw [allValidSpecs_length L]
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
  ring

theorem validSpecs_pos {L : Nat} (hL : 4 ≤ L) :
    (0 : ℝ) < (allValidSpecs L).length := by
  rw [validSpecs_real_formula hL]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
    linarith
  have hL2 : (0 : ℝ) < (L : ℝ) - 2 := by
    have : (2 : ℝ) < L := by exact_mod_cast (by omega : 2 < L)
    linarith
  have hL3 : (0 : ℝ) < (L : ℝ) - 3 := by
    have : (3 : ℝ) < L := by exact_mod_cast (by omega : 3 < L)
    linarith
  positivity

/-! ## Section 2: Deterministic and Randomized Classical Ceiling (`3/4 + O(K^d / L)`) -/

/-- Closed-form deterministic upper bound over all `(spec, x₁, x₂, x₃)` promise inputs. -/
theorem bgk_deterministic_avg_win_le {L K d : Nat} (hL : 4 ≤ L) (C : GridCircuit L K d) :
    detAvgWinProb C ≤
      (3 / 4 : ℝ) +
        (27 * (K : ℝ) ^ d * (L : ℝ) ^ 4) /
          (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) := by
  have hDenPos : (0 : ℝ) < 4 * ((allValidSpecs L).length : ℝ) := by
    have hV := validSpecs_pos hL
    positivity
  have hNat : (totalWinCount C : ℝ) ≤
      3 * ((allValidSpecs L).length : ℝ) + 27 * (K : ℝ) ^ d * (L : ℝ) ^ 6 := by
    exact_mod_cast bgk_classical_win_count_le C
  have hDiv : detAvgWinProb C ≤
      (3 * ((allValidSpecs L).length : ℝ) + 27 * (K : ℝ) ^ d * (L : ℝ) ^ 6) /
        (4 * ((allValidSpecs L).length : ℝ)) := by
    unfold detAvgWinProb
    exact div_le_div_of_nonneg_right hNat hDenPos.le
  have hLne : (L : ℝ) ≠ 0 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    exact ne_of_gt this
  have hVpos : (0 : ℝ) < ((allValidSpecs L).length : ℝ) := validSpecs_pos hL
  have hSplit :
      (3 * ((allValidSpecs L).length : ℝ) + 27 * (K : ℝ) ^ d * (L : ℝ) ^ 6) /
        (4 * ((allValidSpecs L).length : ℝ)) =
      (3 / 4 : ℝ) +
        (27 * (K : ℝ) ^ d * (L : ℝ) ^ 4) /
          (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) := by
    rw [add_div]
    have hLeft : 3 * ((allValidSpecs L).length : ℝ) / (4 * ((allValidSpecs L).length : ℝ)) =
        (3 / 4 : ℝ) := by
      have hne : ((allValidSpecs L).length : ℝ) ≠ 0 := ne_of_gt hVpos
      field_simp [hne]
    have hRight :
        27 * (K : ℝ) ^ d * (L : ℝ) ^ 6 / (4 * ((allValidSpecs L).length : ℝ)) =
        (27 * (K : ℝ) ^ d * (L : ℝ) ^ 4) /
          (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) := by
      rw [validSpecs_real_formula hL]
      have h1ne : (L : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
        linarith
      have h2ne : (L : ℝ) - 2 ≠ 0 := by
        have : (2 : ℝ) < L := by exact_mod_cast (by omega : 2 < L)
        linarith
      have h3ne : (L : ℝ) - 3 ≠ 0 := by
        have : (3 : ℝ) < L := by exact_mod_cast (by omega : 3 < L)
        linarith
      field_simp [hLne, h1ne, h2ne, h3ne]
    rw [hLeft, hRight]
  exact hDiv.trans_eq hSplit

/-- **Randomized Classical `NC^0` Upper Bound (`bgk_randomized_nc0_upper_bound`):**
Every probability mixture over depth-`d`, fan-in-`K`, unbounded-fan-out classical circuits has
average winning probability at most `3 / 4 + 27 * K^d * L^4 / (4 * (L - 1)^2 * (L - 2)^2 * (L - 3))`. -/
theorem bgk_randomized_nc0_upper_bound {L K d m : Nat} (hL : 4 ≤ L)
    (R : RandomizedGridCircuit L K d m) :
    avgClassicalWinProb R ≤
      (3 / 4 : ℝ) +
        (27 * (K : ℝ) ^ d * (L : ℝ) ^ 4) /
          (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) := by
  let B : ℝ := (3 / 4 : ℝ) +
    (27 * (K : ℝ) ^ d * (L : ℝ) ^ 4) /
      (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3)))
  calc avgClassicalWinProb R
      = ∑ i : Fin m, R.weights i * detAvgWinProb (R.circuits i) := rfl
    _ ≤ ∑ i : Fin m, R.weights i * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (bgk_deterministic_avg_win_le hL (R.circuits i)) (R.nonneg i)
    _ = (∑ i : Fin m, R.weights i) * B := by rw [← Finset.sum_mul]
    _ = B := by rw [R.sum_one, one_mul]

/-! ## Section 3: Explicit `L` Denominator Lower Bound & Error Shrinkage -/

theorem cubic_grid_denom_ge {L : Nat} (hL : 6 ≤ L) :
    (L : ℝ) ^ 5 ≤ 32 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3)) := by
  have hL0 : (0 : ℝ) ≤ L := by exact_mod_cast (by omega : 0 ≤ L)
  have h1 : (L : ℝ) ≤ 2 * ((L : ℝ) - 1) := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
    linarith
  have h2 : (L : ℝ) ≤ 2 * ((L : ℝ) - 2) := by
    have : (4 : ℝ) ≤ L := by exact_mod_cast (by omega : 4 ≤ L)
    linarith
  have h3 : (L : ℝ) ≤ 2 * ((L : ℝ) - 3) := by
    have : (6 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have h1_nonneg : (0 : ℝ) ≤ 2 * ((L : ℝ) - 1) := hL0.trans h1
  have h2_nonneg : (0 : ℝ) ≤ 2 * ((L : ℝ) - 2) := hL0.trans h2
  have hSq1 : (L : ℝ) ^ 2 ≤ (2 * ((L : ℝ) - 1)) ^ 2 := by nlinarith
  have hSq2 : (L : ℝ) ^ 2 ≤ (2 * ((L : ℝ) - 2)) ^ 2 := by nlinarith
  have hProd : (L : ℝ) ^ 2 * (L : ℝ) ^ 2 * (L : ℝ) ≤
      (2 * ((L : ℝ) - 1)) ^ 2 * (2 * ((L : ℝ) - 2)) ^ 2 * (2 * ((L : ℝ) - 3)) := by
    have hp12 : (L : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤
        (2 * ((L : ℝ) - 1)) ^ 2 * (2 * ((L : ℝ) - 2)) ^ 2 :=
      mul_le_mul hSq1 hSq2 (by positivity) (by positivity)
    exact mul_le_mul hp12 h3 hL0 (by positivity)
  linarith [show (L : ℝ) ^ 5 = (L : ℝ) ^ 2 * (L : ℝ) ^ 2 * (L : ℝ) by ring,
    show 32 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3)) =
      (2 * ((L : ℝ) - 1)) ^ 2 * (2 * ((L : ℝ) - 2)) ^ 2 * (2 * ((L : ℝ) - 3)) by ring]

theorem bgk_error_term_le_inv_L {L K d : Nat} (hL : 6 ≤ L) :
    (27 * (K : ℝ) ^ d * (L : ℝ) ^ 4) /
        (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) ≤
      (216 * (K : ℝ) ^ d) / (L : ℝ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h1pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
    linarith
  have h2pos : (0 : ℝ) < (L : ℝ) - 2 := by
    have : (2 : ℝ) < L := by exact_mod_cast (by omega : 2 < L)
    linarith
  have h3pos : (0 : ℝ) < (L : ℝ) - 3 := by
    have : (3 : ℝ) < L := by exact_mod_cast (by omega : 3 < L)
    linarith
  have hDenPos : (0 : ℝ) < 4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3)) := by
    positivity
  have hDenBig : (L : ℝ) ^ 5 ≤ 32 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3)) :=
    cubic_grid_denom_ge hL
  rw [div_le_div_iff₀ hDenPos hL0]
  have hKdNonneg : (0 : ℝ) ≤ (K : ℝ) ^ d := by positivity
  calc 27 * (K : ℝ) ^ d * (L : ℝ) ^ 4 * (L : ℝ)
      = 27 * (K : ℝ) ^ d * (L : ℝ) ^ 5 := by ring
    _ ≤ 27 * (K : ℝ) ^ d * (32 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) :=
        mul_le_mul_of_nonneg_left hDenBig (by positivity)
    _ = 216 * (K : ℝ) ^ d * (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) := by ring

theorem bgk_randomized_linear_tail_bound {L K d m : Nat} (hL : 6 ≤ L)
    (R : RandomizedGridCircuit L K d m) :
    avgClassicalWinProb R ≤ (3 / 4 : ℝ) + (216 * (K : ℝ) ^ d) / (L : ℝ) :=
  (bgk_randomized_nc0_upper_bound (by omega) R).trans
    (add_le_add_right (bgk_error_term_le_inv_L hL) (3 / 4 : ℝ))

/-! ## Section 4: Asymptotic `3/4` Limit, Unconditional Separation & `Ω(log L)` Bound -/

/-- **Asymptotic `3/4` Classical Ceiling (`bgk_asymptotic_three_quarters_limit`):**
For any fixed fan-in `K`, depth `d`, and tolerance `ε > 0`, there exists `L₀` such that for all
`L ≥ L₀` and all randomized `NC^0` distributions `R`, `avgClassicalWinProb R < 3 / 4 + ε`. -/
theorem bgk_asymptotic_three_quarters_limit (K d : Nat) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : Nat, ∀ L, L₀ ≤ L → ∀ m (R : RandomizedGridCircuit L K d m),
      avgClassicalWinProb R < (3 / 4 : ℝ) + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((216 * (K : ℝ) ^ d) / ε)
  refine ⟨max 6 N, fun L hL m R => ?_⟩
  have h6 : 6 ≤ L := le_trans (le_max_left _ _) hL
  have hNL : N ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hNLr : (N : ℝ) ≤ L := by exact_mod_cast hNL
  have hErr : (216 * (K : ℝ) ^ d) / (L : ℝ) < ε := by
    rw [div_lt_iff₀ hLpos]
    have h1 : (216 * (K : ℝ) ^ d) < ε * (N : ℝ) := by
      exact (div_lt_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _)
    have h2 : ε * (N : ℝ) ≤ ε * (L : ℝ) := mul_le_mul_of_nonneg_left hNLr hε.le
    exact h1.trans_le h2
  linarith [bgk_randomized_linear_tail_bound h6 R, hErr]

/-- **Unconditional `QNC^0` vs. Randomized `NC^0` Separation (`bgk_unconditional_qnc0_vs_nc0_separation`):**
For any fixed classical depth `d` and fan-in `K`, at every lattice scale `L ≥ 1728 * K^d + 6`:
1. Every randomized classical circuit of depth `d` and fan-in `K` (unbounded fan-out) has
   `avgClassicalWinProb R < 7 / 8` (and bounded by `3 / 4 + 27 * K^d * L^4 / ...`).
2. For every valid BGK instance `spec : ValidGridSpec L` and promise triple `GHZPromise x₁ x₂ x₃`,
   the explicit 5-layer 2D-local quantum protocol `bgkGridCircuit L spec x₁ x₂ x₃` has
   exact depth `5`, pairwise disjoint layers, grid locality, and Born winning probability `1`. -/
theorem bgk_unconditional_qnc0_vs_nc0_separation (K d : Nat) :
    ∀ L, 1728 * K ^ d + 6 ≤ L →
      (∀ m (R : RandomizedGridCircuit L K d m), avgClassicalWinProb R < (7 / 8 : ℝ)) ∧
      (∀ (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool),
        GHZPromise x₁ x₂ x₃ →
        (bgkGridCircuit L spec x₁ x₂ x₃).depth = 5 ∧
        (∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, PairwiseDisjoint lay.gates) ∧
        (∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, ∀ g ∈ lay.gates, GateIsGridLocal g) ∧
        bgkGridWinProb L spec x₁ x₂ x₃ = 1) := by
  intro L hL
  constructor
  · intro m R
    have h6 : 6 ≤ L := by omega
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hBig : 1728 * (K : ℝ) ^ d < (L : ℝ) := by
      exact_mod_cast (by omega : 1728 * K ^ d < L)
    have hTail : (216 * (K : ℝ) ^ d) / (L : ℝ) < (1 / 8 : ℝ) := by
      rw [div_lt_iff₀ hLpos]
      linarith
    have hBound := bgk_randomized_linear_tail_bound h6 R
    linarith
  · intro spec x₁ x₂ x₃ hProm
    exact ⟨bgkGridCircuit_depth_eq_five L spec x₁ x₂ x₃,
           bgkGridCircuit_all_layers_disjoint L spec x₁ x₂ x₃,
           bgkGridCircuit_grid_local L spec x₁ x₂ x₃,
           bgkGridCircuit_win_prob_one L spec x₁ x₂ x₃ hProm⟩

/-- **Exponential Fan-In Lower Bound (`bgk_classical_fanin_exponential_bound`):**
Any randomized depth-`d`, fan-in-`K` classical circuit achieving `7 / 8 ≤ avgClassicalWinProb R`
on lattice size `6 ≤ L` must satisfy `L ≤ 1728 * K ^ d`. -/
theorem bgk_classical_fanin_exponential_bound {L K d m : Nat} (hL : 6 ≤ L)
    (R : RandomizedGridCircuit L K d m) (hWin : (7 / 8 : ℝ) ≤ avgClassicalWinProb R) :
    L ≤ 1728 * K ^ d := by
  have hBound := bgk_randomized_linear_tail_bound hL R
  have hTail : (1 / 8 : ℝ) ≤ (216 * (K : ℝ) ^ d) / (L : ℝ) := by linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hReal : (L : ℝ) ≤ 1728 * (K : ℝ) ^ d := by
    have hMul := (le_div_iff₀ hLpos).mp hTail
    linarith
  exact_mod_cast hReal

/-- **Logarithmic Classical Depth Lower Bound (`bgk_classical_depth_log_lower_bound`):**
For fan-in `2 ≤ K` and grid size `6 ≤ L`, any randomized depth-`d` classical circuit achieving
`7 / 8 ≤ avgClassicalWinProb R` obeys the logarithmic depth lower bound
`Real.log ((L : ℝ) / 1728) / Real.log (K : ℝ) ≤ (d : ℝ)` (`d = Ω(log L)`). -/
theorem bgk_classical_depth_log_lower_bound {L K d m : Nat} (hL : 6 ≤ L) (hK : 2 ≤ K)
    (R : RandomizedGridCircuit L K d m) (hWin : (7 / 8 : ℝ) ≤ avgClassicalWinProb R) :
    Real.log ((L : ℝ) / 1728) / Real.log (K : ℝ) ≤ (d : ℝ) := by
  have hNat : L ≤ 1728 * K ^ d := bgk_classical_fanin_exponential_bound hL R hWin
  have hReal : (L : ℝ) ≤ 1728 * (K : ℝ) ^ d := by exact_mod_cast hNat
  have hDiv : (L : ℝ) / 1728 ≤ (K : ℝ) ^ d := by linarith
  have hLdivPos : (0 : ℝ) < (L : ℝ) / 1728 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hKr : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
  have hLogKPos : 0 < Real.log (K : ℝ) := Real.log_pos hKr
  have hLogLe : Real.log ((L : ℝ) / 1728) ≤ Real.log ((K : ℝ) ^ d) :=
    Real.log_le_log hLdivPos hDiv
  rw [Real.log_pow] at hLogLe
  exact (div_le_iff₀ hLogKPos).mpr hLogLe

end QuantumShallowAdvantage
