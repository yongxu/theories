import RealDynamics.FrobeniusResidual
import Mathlib.Tactic

/-!
# Primitive 2: Non-Orthogonal Superposition & Cross-Task Interference (`NeuralCognitiveDynamics.SuperpositionInterference`)

Continuous finite-dimensional Euclidean geometry (`Mathlib`, standard 3 axioms, reusing
`PassThrough.eucDot` / `PassThrough.eucSqNorm` / `PassThrough.eucNorm` from
`RealDynamics.FrobeniusResidual`) unifying Transformer residual-stream superposition (`M > d`)
and continual-learning cross-task gradient conflict (`TESTS.md` `EM1` leakage wall):
1. **Dictionary Coherence & Superposition Interference Bound (`superposition_interference_bound`):**
   For any `M` unit-norm atoms `D : Fin M → (Fin d → ℝ)` with mutual coherence `μ`, the linear
   readout error `|⟨D i, ∑ j, a j • D j⟩ - a i|` is bounded by `μ * ∑_{j ≠ i} |a j|`.
2. **`k`-Sparse Recovery & Linear-Readout Separation (`sparse_superposition_interference_bound`,
   `sparse_linear_readout_separates`):**
   When at most `k` distractors are active with amplitude `≤ B`, interference is at most `μ * k * B`,
   yielding exact linear threshold separation at `τ / 2` whenever `2 * δ < τ`.
3. **Cross-Task Gradient Interference & `EM1` Leakage Wall (`cross_task_interference_update_bound`,
   `nonorthogonal_em1_leakage_wall`):**
   Task-2 updates perturb task-1 readouts by at most `|η| * μ * ∑_{j ≠ i} |g j|`, yet any nonzero
   overlap `⟨D i, D j⟩ ≠ 0` forces strictly nonzero leakage whenever feature `j` updates.
4. **Superposition Aliasing Blindness Wall (`superposition_aliasing_blindness_wall`):**
   Explicit `d = 2, M = 3` unit-norm rational dictionary witness where `(6/5, 0, 0)` and
   `(0, 1, 1)` collapse to the identical residual vector `(6/5, 0)`, blinding every residual-only
   probe.
-/

namespace NeuralCognitiveDynamics.Superposition

open scoped BigOperators
open PassThrough

/-! ## §1. Coherent Dictionaries & Superposition Interference Bounds -/

/-- Unit-norm dictionary `D : Fin M → (Fin d → ℝ)` with pairwise coherence bounded by `μ`. -/
def IsCoherentDictionary {M d : ℕ} (D : Fin M → (Fin d → ℝ)) (μ : ℝ) : Prop :=
  (∀ i : Fin M, eucSqNorm (D i) = 1) ∧
  (∀ i j : Fin M, i ≠ j → |eucDot (D i) (D j)| ≤ μ)

/-- Linear superposition of `M` feature activations `a : Fin M → ℝ` into `Fin d → ℝ`. -/
def superpose {M d : ℕ} (D : Fin M → (Fin d → ℝ)) (a : Fin M → ℝ) : Fin d → ℝ :=
  ∑ j : Fin M, a j • D j

theorem eucDot_sum_right {M d : ℕ} (x : Fin d → ℝ) (v : Fin M → (Fin d → ℝ)) :
    eucDot x (∑ j : Fin M, v j) = ∑ j : Fin M, eucDot x (v j) := by
  unfold eucDot
  have hApp : ∀ i : Fin d, (∑ j : Fin M, v j) i = ∑ j : Fin M, v j i := by
    intro i
    simp [Finset.sum_apply]
  calc ∑ i : Fin d, x i * (∑ j : Fin M, v j) i
      = ∑ i : Fin d, x i * ∑ j : Fin M, v j i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hApp i]
    _ = ∑ i : Fin d, ∑ j : Fin M, x i * v j i := by
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin M, ∑ i : Fin d, x i * v j i := Finset.sum_comm

theorem eucDot_superpose {M d : ℕ} (D : Fin M → (Fin d → ℝ)) (a : Fin M → ℝ) (i : Fin M) :
    eucDot (D i) (superpose D a) =
      a i * eucSqNorm (D i) +
        ∑ j ∈ Finset.univ.erase i, a j * eucDot (D i) (D j) := by
  unfold superpose
  rw [eucDot_sum_right]
  have hTerm : ∀ j : Fin M, eucDot (D i) (a j • D j) = a j * eucDot (D i) (D j) :=
    fun j => eucDot_smul_right (a j) (D i) (D j)
  rw [Finset.sum_congr rfl fun j _ => hTerm j]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rfl

/-- **Coherence Interference Bound (`superposition_interference_bound`):**
Under unit-norm dictionary `D` with pairwise coherence `≤ μ` (`0 ≤ μ`), the linear readout
`eucDot (D i) (superpose D a)` differs from true activation `a i` by at most `μ * ∑_{j ≠ i} |a j|`. -/
theorem superposition_interference_bound {M d : ℕ}
    (D : Fin M → (Fin d → ℝ)) (μ : ℝ) (hCoh : IsCoherentDictionary D μ)
    (a : Fin M → ℝ) (i : Fin M) :
    |eucDot (D i) (superpose D a) - a i| ≤
      μ * ∑ j ∈ Finset.univ.erase i, |a j| := by
  have hDec := eucDot_superpose D a i
  rw [hCoh.1 i, mul_one] at hDec
  have hDiff : eucDot (D i) (superpose D a) - a i =
      ∑ j ∈ Finset.univ.erase i, a j * eucDot (D i) (D j) := by
    linarith
  rw [hDiff]
  calc |∑ j ∈ Finset.univ.erase i, a j * eucDot (D i) (D j)|
      ≤ ∑ j ∈ Finset.univ.erase i, |a j * eucDot (D i) (D j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.erase i, |a j| * |eucDot (D i) (D j)| := by
        refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, |a j| * μ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        exact mul_le_mul_of_nonneg_left (hCoh.2 i j hne.symm) (abs_nonneg _)
    _ = (∑ j ∈ Finset.univ.erase i, |a j|) * μ := (Finset.sum_mul _ _ _).symm
    _ = μ * ∑ j ∈ Finset.univ.erase i, |a j| := mul_comm _ _

/-- **`k`-Sparse Interference Bound (`sparse_superposition_interference_bound`):**
If `a` is supported on `S : Finset (Fin M)` with `∀ j ∈ S, |a j| ≤ B` and at most `k`
off-target features in `S.erase i`, readout interference is at most `μ * (k : ℝ) * B`. -/
theorem sparse_superposition_interference_bound {M d k : ℕ}
    (D : Fin M → (Fin d → ℝ)) (μ B : ℝ) (hμ : 0 ≤ μ) (hB : 0 ≤ B)
    (hCoh : IsCoherentDictionary D μ)
    (S : Finset (Fin M)) (a : Fin M → ℝ)
    (hSupp : ∀ j, j ∉ S → a j = 0) (hAmp : ∀ j ∈ S, |a j| ≤ B)
    (i : Fin M) (hCard : (S.erase i).card ≤ k) :
    |eucDot (D i) (superpose D a) - a i| ≤ μ * (k : ℝ) * B := by
  have hBase := superposition_interference_bound D μ hCoh a i
  have hSumSub : ∑ j ∈ Finset.univ.erase i, |a j| = ∑ j ∈ S.erase i, |a j| := by
    have hSub : S.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ S)
    refine (Finset.sum_subset hSub ?_).symm
    intro j _ hjNot
    have hjNotS : j ∉ S := by
      intro hjS
      have hjU := Finset.mem_erase.mp ‹j ∈ Finset.univ.erase i›
      exact hjNot (Finset.mem_erase.mpr ⟨hjU.1, hjS⟩)
    rw [hSupp j hjNotS, abs_zero]
  have hSumLe : ∑ j ∈ S.erase i, |a j| ≤ (k : ℝ) * B := by
    calc ∑ j ∈ S.erase i, |a j|
        ≤ ∑ _j ∈ S.erase i, B := Finset.sum_le_sum fun j hj => hAmp j (Finset.mem_of_mem_erase hj)
      _ = ((S.erase i).card : ℝ) * B := by simp [nsmul_eq_mul]
      _ ≤ (k : ℝ) * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) hB
  have hMul : μ * ∑ j ∈ Finset.univ.erase i, |a j| ≤ μ * ((k : ℝ) * B) := by
    rw [hSumSub]
    exact mul_le_mul_of_nonneg_left hSumLe hμ
  linarith

/-- **Linear-Readout Separation Under Bounded Interference (`sparse_linear_readout_separates`):**
If off-target interference is at most `δ` with `2 * δ < τ`, then the linear probe `eucDot (D i)`
strictly separates active (`τ ≤ a_pos i`) from inactive (`a_neg i = 0`) states at threshold `τ / 2`. -/
theorem sparse_linear_readout_separates {M d : ℕ}
    (D : Fin M → (Fin d → ℝ)) (μ τ δ : ℝ) (hCoh : IsCoherentDictionary D μ)
    (i : Fin M) (a_pos a_neg : Fin M → ℝ)
    (hActive : τ ≤ a_pos i) (hInactive : a_neg i = 0)
    (hIntPos : μ * ∑ j ∈ Finset.univ.erase i, |a_pos j| ≤ δ)
    (hIntNeg : μ * ∑ j ∈ Finset.univ.erase i, |a_neg j| ≤ δ)
    (hMargin : 2 * δ < τ) :
    eucDot (D i) (superpose D a_neg) < τ / 2 ∧
    τ / 2 < eucDot (D i) (superpose D a_pos) := by
  have hBPos := le_trans (superposition_interference_bound D μ hCoh a_pos i) hIntPos
  have hBNeg := le_trans (superposition_interference_bound D μ hCoh a_neg i) hIntNeg
  have hNegAbs := abs_le.mp hBNeg
  have hPosAbs := abs_le.mp hBPos
  rw [hInactive, sub_zero] at hNegAbs
  refine ⟨by linarith, by linarith⟩

/-! ## §2. Cross-Task Gradient Conflict & `EM1` Non-Orthogonal Leakage Wall -/

/-- **Cross-Task Update Readout Drift (`cross_task_interference_update_bound`):**
Under gradient update `w' = w - η • superpose D g` with zero component on task-1 feature `i`
(`g i = 0`), the drift on task-1's linear readout is bounded by `|η| * μ * ∑_{j ≠ i} |g j|`. -/
theorem cross_task_interference_update_bound {M d : ℕ}
    (D : Fin M → (Fin d → ℝ)) (μ η : ℝ) (hCoh : IsCoherentDictionary D μ)
    (w : Fin d → ℝ) (g : Fin M → ℝ) (i : Fin M) (hg : g i = 0) :
    |eucDot (D i) (w - η • superpose D g) - eucDot (D i) w| ≤
      |η| * μ * ∑ j ∈ Finset.univ.erase i, |g j| := by
  have hDiff : eucDot (D i) (w - η • superpose D g) - eucDot (D i) w =
      (-η) * eucDot (D i) (superpose D g) := by
    rw [eucDot_sub_right, eucDot_smul_right]
    ring
  have hBase := superposition_interference_bound D μ hCoh g i
  rw [hg, sub_zero] at hBase
  rw [hDiff, abs_mul, abs_neg]
  have hMul := mul_le_mul_of_nonneg_left hBase (abs_nonneg η)
  linarith

/-- **`EM1` Non-Orthogonal Leakage Wall (`nonorthogonal_em1_leakage_wall`):**
Whenever two features `i ≠ j` have nonzero overlap `eucDot (D i) (D j) ≠ 0`, any nonzero step
`η ≠ 0` along feature `j` (`c ≠ 0`) strictly perturbs feature `i`'s readout, breaking orthogonal
task invariance (`ProbabilisticLearning.UpdatesKeepFree` requires orthogonality). -/
theorem nonorthogonal_em1_leakage_wall {M d : ℕ}
    (D : Fin M → (Fin d → ℝ)) {i j : Fin M}
    (hOverlap : eucDot (D i) (D j) ≠ 0)
    (w : Fin d → ℝ) {η c : ℝ} (hη : η ≠ 0) (hc : c ≠ 0) :
    let g : Fin M → ℝ := fun m => if m = j then c else 0
    eucDot (D i) (w - η • superpose D g) ≠ eucDot (D i) w := by
  intro g hEq
  have hSup : superpose D g = c • D j := by
    unfold superpose
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hRest : ∑ m ∈ Finset.univ.erase j, g m • D m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hne : m ≠ j := (Finset.mem_erase.mp hm).1
      simp [g, hne]
    rw [hRest, add_zero]
    simp [g]
  rw [hSup, eucDot_sub_right, eucDot_smul_right, eucDot_smul_right] at hEq
  have hProd : η * (c * eucDot (D i) (D j)) = 0 := by linarith
  rcases mul_eq_zero.mp hProd with h1 | h2
  · exact hη h1
  · rcases mul_eq_zero.mp h2 with h2a | h2b
    · exact hc h2a
    · exact hOverlap h2b

/-! ## §3. Continuous Residual-Stream Aliasing Blindness Wall -/

/-- Explicit `d = 2, M = 3` unit-norm dictionary `(1,0), (3/5, 4/5), (3/5, -4/5)`. -/
noncomputable def aliasDict : Fin 3 → (Fin 2 → ℝ)
  | 0 => ![1, 0]
  | 1 => ![3 / 5, 4 / 5]
  | 2 => ![3 / 5, -4 / 5]

/-- Target-active feature code `(6/5, 0, 0)`. -/
noncomputable def aliasActiveCode : Fin 3 → ℝ := ![6 / 5, 0, 0]

/-- Target-inactive distractor code `(0, 1, 1)`. -/
def aliasDistractorCode : Fin 3 → ℝ := ![0, 1, 1]

/-- **Superposition Aliasing Blindness Wall (`superposition_aliasing_blindness_wall`):**
`aliasDict` is a coherent unit-norm dictionary (`μ = 3/5`) in `ℝ²` (`d = 2 < M = 3`), yet
`aliasActiveCode` (`a 0 = 6/5 > 0`) and `aliasDistractorCode` (`a 0 = 0`) project to the exact
same residual vector `(6/5, 0)`. Hence NO downstream probe reading only the residual vector
can separate target presence from distractor superposition. -/
theorem superposition_aliasing_blindness_wall :
    IsCoherentDictionary aliasDict (3 / 5) ∧
    (0 < aliasActiveCode 0 ∧ aliasDistractorCode 0 = 0) ∧
    superpose aliasDict aliasActiveCode = superpose aliasDict aliasDistractorCode ∧
    (∀ probe : (Fin 2 → ℝ) → Prop,
      probe (superpose aliasDict aliasActiveCode) ↔
        probe (superpose aliasDict aliasDistractorCode)) := by
  have hNorm : ∀ i : Fin 3, eucSqNorm (aliasDict i) = 1 := by
    intro i
    fin_cases i <;> simp [eucSqNorm, eucDot, aliasDict, Fin.sum_univ_two] <;> norm_num
  have hCoh : ∀ i j : Fin 3, i ≠ j → |eucDot (aliasDict i) (aliasDict j)| ≤ 3 / 5 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [eucDot, aliasDict, Fin.sum_univ_two]; try norm_num)
  have hEq : superpose aliasDict aliasActiveCode = superpose aliasDict aliasDistractorCode := by
    funext k
    fin_cases k <;>
      simp [superpose, aliasDict, aliasActiveCode, aliasDistractorCode, Fin.sum_univ_three] <;>
      norm_num
  refine ⟨⟨hNorm, hCoh⟩, ⟨by simp [aliasActiveCode], by simp [aliasDistractorCode]⟩,
    hEq, fun probe => by rw [hEq]⟩

end NeuralCognitiveDynamics.Superposition
