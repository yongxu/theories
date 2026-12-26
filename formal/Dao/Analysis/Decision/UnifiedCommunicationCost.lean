import Dao.Analysis.Decision.ListenerLoss
import Dao.Analysis.Decision.LearningCost
import Dao.Analysis.Decision.BelievableWords
import Dao.Analysis.Decision.InformationGap

/-!
# Three communication cost bounds

**Main theorem.** `compositionalExactChannelLossBound`: pairs zero-gap single-step loss decomposition with a compositional spelling prior whose cumulative expected surprise stays bounded by cumulative undecided loss plus `length * Real.log (2 * R)`.

Puts results of four modules side by side in three theorems, with one example. The parts of each
theorem are separate statements; no single law covers them, whatever the module name suggests:

1. `compositionalExactChannelLossBound`: combines `ListenerLoss.threeParts`,
   `InformationGap.gapZeroIffSame`, `LearningCost.totalLoss`, and
   `LearningCost.shortRulesCostLittle`. When an observation channel has zero information gap
   (preserving all finite continuations), single-step loss equals `undecided + misread`; and over a
   nonempty finite family of rules spelled in `R` shared roots, there exists a fixed prior under
   which cumulative expected surprise over any horizon `n` is at most
   `cumulative undecided + (spell i).length * Real.log (2 * R)`.
2. `strategicConflictTotalLossFloor`: combines `ListenerLoss.threeParts`,
   `ListenerLoss.misreadNonneg`, `BelievableWords.believableIff`,
   `BelievableWords.contentionSilences`, and `BelievableWords.fewWordsLeaveAGap`. At the exact
   Crawford-Sobel word cap (`g * N * (N - 1) < d` and `¬ g * (N + 1) * N < d`), `N` words are
   believable and `N + 1` are not. Separately, and whatever the conflict, every `N`-word channel
   pays at least `undecided + (mutualInfo - Real.log N) + misread`, giving a strictly
   positive irreducible floor above `undecided` whenever `Real.log N < mutualInfo` and the listener
   rules out nothing possible (even at zero misreading).
3. `compositionalVsUnstructuredLearningSeparation`: compares the number `k * Real.log (2 * R)` with
   `R ^ k * Real.log 2`, the cost of a uniform prior over `2 ^ (R ^ k)` binary tables. The first is
   strictly smaller whenever `(R ≥ 2 ∧ k ≥ 3) ∨ (R ≥ 3 ∧ k ≥ 2)`. Includes
   one example, `outsideSpellingClassExceedsBound`: the speaker always says `true`, and every rule
   in the listener's class gives `true` the same probability `ε` with `0 < ε < 1`. Then cumulative
   misreading is `n * (-Real.log ε)` and eventually exceeds any fixed bound.

-/

namespace Dao.Analysis.Decision.UnifiedCommunicationCost

open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Coding
open Dao.Analysis.Probability.Recovery
open Dao.Analysis.Decision.InformationGap
open Dao.Analysis.Decision.ListenerLoss
open Dao.Analysis.Decision.LearningCost
open Dao.Analysis.Decision.SequentialDetection
open Dao.Analysis.Decision.BelievableWords
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.Observation
open Classical

noncomputable section

/-! ## 1. Compositional Exact-Channel Loss Bound -/

/-- **Theorem 1 (`compositionalExactChannelLossBound`):**
Joins exact-channel loss decomposition (`ListenerLoss.threeParts` + `InformationGap.gapZeroIffSame`)
with sequential Bayesian compositional learning (`LearningCost.shortRulesCostLittle` +
`LearningCost.totalLoss`).

1. For any finite source `μ`, target rule `P`, channel `K`, and listener `q`, zero `gap` removes
   the forgotten term completely: `loss = undecided + misread`.
2. For deterministic continuation tests, zero `gap` across all finite tests is equivalent to
   preserving `Continuation.Same` on every positive-mass fiber.
3. For any nonempty finite rule family `I` with injective non-empty spellings over `R` shared
   roots, there is a single fixed prior `w` (depending only on spellings) such that for every rule
   family realization `S : I → Rule Z`, true index `i : I`, and horizon `n : ℕ`:
   cumulative expected surprise `≤` cumulative `undecided` + `(spell i).length * Real.log (2 * R)`. -/
theorem compositionalExactChannelLossBound
    {X Y Z I A C : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Nonempty I]
    {R : ℕ} {spell : I → List (Fin R)}
    (distinct : Function.Injective spell) (some_ : ∀ i, spell i ≠ [])
    (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X Y) (q : FinKernel Y Z)
    (step : X → A → X) (ask : C → X → Prop) :
    (gap μ P K = 0 → loss μ P K q = undecided μ P + misread μ P K q) ∧
    ((∀ k, gap μ (fun x => diracDist (decide (after step ask k x))) K = 0) ↔
      ∀ y x t, 0 < μ.w x → 0 < (K x).w y → 0 < μ.w t → 0 < (K t).w y →
        Same step ask x t) ∧
    ∃ w : FinDist I, ∀ (S : I → Rule Z) (i : I) (n : ℕ),
      ∑ t ∈ Finset.range n, treeExp (S i) (fun h => surprise (S i h) (expects w S h)) [] t ≤
        ∑ t ∈ Finset.range n, treeExp (S i) (fun h => shannonEntropy (S i h)) [] t +
          (spell i).length * Real.log (2 * R) := by
  refine ⟨?_, gapZeroIffSame μ K step ask, ?_⟩
  · intro hZero
    rw [threeParts, hZero, add_zero]
  · obtain ⟨w, hBound⟩ := shortRulesCostLittle (Z := Z) distinct some_
    refine ⟨w, fun S i n => ?_⟩
    have split (t : ℕ) :
        treeExp (S i) (fun h => surprise (S i h) (expects w S h)) [] t =
          treeExp (S i) (fun h => shannonEntropy (S i h)) [] t +
            treeExp (S i) (fun h => klDiv (S i h) (expects w S h)) [] t := by
      simp only [surpriseEq]
      exact treeExpAdd _ _ _ _ _
    have hLearn := hBound S i n
    rw [misreading] at hLearn
    rw [Finset.sum_congr rfl fun t _ => split t, Finset.sum_add_distrib]
    linarith

/-! ## 2. Strategic Conflict Total-Loss Floor -/

/-- **Theorem 2 (`strategicConflictTotalLossFloor`):**
Joins `BelievableWords.believableIff`, `BelievableWords.fewWordsLeaveAGap`,
`ListenerLoss.threeParts`, and `ListenerLoss.misreadNonneg` at the exact Crawford-Sobel word cap.

When `d > 0`, `g ≥ 0`, `N > 0`, `N` words are believable (`g * (N * (N - 1)) < d`), and `N + 1`
words are not (`¬ g * ((N + 1) * N) < d`):
1. `N` believable words exist and no `N + 1` believable words exist;
2. Every `N`-word channel `K` and listener `q` over any finite source `(μ, P)` satisfies
   `undecided μ P + (mutualInfo (jointOfKernel μ P) - Real.log N) + misread μ P K q ≤ loss μ P K q`;
3. If `q` rules out no possible outcome and `Real.log N < mutualInfo (jointOfKernel μ P)`, then
   the loss strictly exceeds `undecided μ P` even if `misread = 0`. -/
theorem strategicConflictTotalLossFloor
    {X Z : Type*} [Fintype X] [Fintype Z]
    {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) {N : ℕ} (hN : 0 < N)
    (hCap : g * ((N : ℝ) * ((N : ℝ) - 1)) < d)
    (hNoMore : ¬ g * (((N + 1 : ℕ) : ℝ) * (N : ℝ)) < d)
    (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X (Fin N)) (q : FinKernel (Fin N) Z) :
    (∃ x a, Believable d g N x a) ∧
    (¬ ∃ x a, Believable d g (N + 1) x a) ∧
    undecided μ P + (mutualInfo (jointOfKernel μ P) - Real.log N) + misread μ P K q ≤
      loss μ P K q ∧
    ((∀ y, AbsCont (posterior μ P K y) (q y)) →
      Real.log N < mutualInfo (jointOfKernel μ P) →
      undecided μ P < loss μ P K q) := by
  have hExists : ∃ x a, Believable d g N x a := (believableIff hd hg hN).mpr hCap
  have hNotSucc : ¬ ∃ x a, Believable d g (N + 1) x a := by
    intro hEx
    have hLt := (believableIff hd hg (Nat.succ_pos N)).mp hEx
    push_cast at hLt
    have hEq : g * (((N : ℝ) + 1) * ((N : ℝ) + 1 - 1)) = g * (((N + 1 : ℕ) : ℝ) * (N : ℝ)) := by
      push_cast; ring
    exact hNoMore (hEq ▸ hLt)
  have hGapFloor : mutualInfo (jointOfKernel μ P) - Real.log N ≤ gap μ P K :=
    fewWordsLeaveAGap μ P K
  have hSplit := threeParts μ P K q
  have hLossFloor : undecided μ P + (mutualInfo (jointOfKernel μ P) - Real.log N) +
      misread μ P K q ≤ loss μ P K q := by linarith
  refine ⟨hExists, hNotSucc, hLossFloor, ?_⟩
  intro hAbs hMI
  have hMis : 0 ≤ misread μ P K q := misreadNonneg hAbs
  linarith

/-- Contention corollary: when `d ≤ 2 * g`, only `N = 1` believable word survives
(`BelievableWords.contentionSilences`), forcing `Real.log 1 = 0` so the full mutual information
appears as an irreducible loss floor above `undecided`. -/
theorem contentionForcesFullInfoGap
    {X Z : Type*} [Fintype X] [Fintype Z]
    {d g : ℝ} (hd : 0 < d) (hc : d ≤ 2 * g) {N : ℕ} {x a : ℕ → ℝ}
    (hBel : Believable d g N x a)
    (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X (Fin N)) (q : FinKernel (Fin N) Z) :
    N = 1 ∧
    undecided μ P + mutualInfo (jointOfKernel μ P) + misread μ P K q ≤ loss μ P K q := by
  have hOne : N = 1 := contentionSilences hd hc hBel
  have hGap := fewWordsLeaveAGap μ P K
  have hLogZero : Real.log (N : ℝ) = 0 := by rw [hOne, Nat.cast_one, Real.log_one]
  rw [hLogZero, sub_zero] at hGap
  have hSplit := threeParts μ P K q
  exact ⟨hOne, by linarith⟩

/-! ## 3. Quantitative Compositional vs Unstructured Learning Separation & Boundary -/

private theorem twoMulLeTwoPow (R : ℕ) (hR : 1 ≤ R) : 2 * R ≤ 2 ^ R := by
  induction R with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => norm_num
    | succ r' =>
      have h1 := ih (by omega)
      have h2 : 2 ≤ 2 ^ (r' + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]
      omega

private theorem mulLtPowOfGeTwo (R k : ℕ) (hRk : (2 ≤ R ∧ 3 ≤ k) ∨ (3 ≤ R ∧ 2 ≤ k)) :
    R * k < R ^ k := by
  rcases hRk with ⟨hR, hk⟩ | ⟨hR, hk⟩
  · induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk3 : 3 ≤ k'
      · have hStep := ih hk3
        rw [pow_succ]
        calc R * (k' + 1) = R * k' + R := by ring
          _ < R * k' + R * k' := by nlinarith
          _ ≤ R ^ k' * 2 := by nlinarith
          _ ≤ R ^ k' * R := Nat.mul_le_mul_left _ hR
      · have hkEq : k' = 2 := by omega
        subst hkEq
        have h4 : 4 ≤ R * R := Nat.mul_le_mul hR hR
        calc R * 3 = R * 3 := rfl
          _ < R * 4 := by omega
          _ ≤ R * (R * R) := Nat.mul_le_mul_left R h4
          _ = R ^ 3 := by ring
  · induction k with
    | zero => omega
    | succ k' ih =>
      by_cases hk2 : 2 ≤ k'
      · have hStep := ih hk2
        rw [pow_succ]
        calc R * (k' + 1) = R * k' + R := by ring
          _ < R * k' + R * k' := by nlinarith
          _ ≤ R ^ k' * 2 := by nlinarith
          _ ≤ R ^ k' * R := Nat.mul_le_mul_left _ (by omega)
      · have hkEq : k' = 1 := by omega
        subst hkEq
        calc R * (1 + 1) = R * 2 := rfl
          _ < R * R := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          _ = R ^ (1 + 1) := by ring

/-- **Theorem 3 (`compositionalVsUnstructuredLearningSeparation`):**
Compares two expressions. No learner appears in the statement, and no lower bound on what learning
an unstructured table must cost is proved.
1. Under the uniform prior on `2 ^ (R ^ k)` tables, minus the log of each weight is
   `(R : ℝ) ^ k * Real.log 2`.
2. If `(R ≥ 2 ∧ k ≥ 3)` or `(R ≥ 3 ∧ k ≥ 2)`, then `(2 * R) ^ k < 2 ^ (R ^ k)` and
   `k * Real.log (2 * R) < (R : ℝ) ^ k * Real.log 2`. The left side of the last inequality has the
   form of the spelling bound in Theorem 1 for spellings of length `k`. -/
theorem compositionalVsUnstructuredLearningSeparation (R k : ℕ)
    (hRk : (2 ≤ R ∧ 3 ≤ k) ∨ (3 ≤ R ∧ 2 ≤ k)) :
    let tableCount := 2 ^ (R ^ k)
    (∀ i : Fin tableCount,
      -Real.log ((uniformDist (Fin tableCount)).w i) = (R : ℝ) ^ k * Real.log 2) ∧
    (2 * R) ^ k < tableCount ∧
    (k : ℝ) * Real.log (2 * R) < (R : ℝ) ^ k * Real.log 2 := by
  intro tableCount
  have hR1 : 1 ≤ R := by rcases hRk with ⟨hR, _⟩ | ⟨hR, _⟩ <;> omega
  have hCard : (2 * R) ^ k < tableCount := by
    have hBase : (2 * R) ^ k ≤ (2 ^ R) ^ k := Nat.pow_le_pow_left (twoMulLeTwoPow R hR1) k
    rw [← pow_mul] at hBase
    have hExp : R * k < R ^ k := mulLtPowOfGeTwo R k hRk
    have hStrict : 2 ^ (R * k) < 2 ^ (R ^ k) := Nat.pow_lt_pow_right (by norm_num) hExp
    exact Nat.lt_of_le_of_lt hBase hStrict
  have hUnif : ∀ i : Fin tableCount,
      -Real.log ((uniformDist (Fin tableCount)).w i) = (R : ℝ) ^ k * Real.log 2 := by
    intro i
    change -Real.log ((Fintype.card (Fin tableCount) : ℝ)⁻¹) = _
    rw [Fintype.card_fin, Real.log_inv, neg_neg]
    change Real.log (((2 ^ (R ^ k) : ℕ) : ℝ)) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow]
  have hLogSep : (k : ℝ) * Real.log (2 * R) < (R : ℝ) ^ k * Real.log 2 := by
    have hCast : (((2 * R) ^ k : ℕ) : ℝ) < (tableCount : ℝ) := by exact_mod_cast hCard
    have hLog := Real.log_lt_log (by exact_mod_cast Nat.pow_pos (by omega : 0 < 2 * R)) hCast
    change Real.log (((2 * R) ^ k : ℕ) : ℝ) < Real.log (((2 ^ (R ^ k) : ℕ) : ℝ)) at hLog
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow, Real.log_pow,
      Nat.cast_pow] at hLog
    exact hLog
  exact ⟨hUnif, hCard, hLogSep⟩

/-- **One example outside the class (`outsideSpellingClassExceedsBound`):**
Here the speaker's rule is not in the listener's class, and the bound of
`LearningCost.shortRulesCostLittle` fails.

Suppose the speaker follows the deterministic rule `S_true _ = diracDist true` over `Bool`, while
every rule `S i` in the listener's finite spelling class predicts `true` with probability `ε`
(`0 < ε < 1`). Then for every prior `w`, the mixture always predicts `true` with probability `ε`,
so cumulative expected KL divergence over `n` steps equals `n * (-Real.log ε)` exactly — strictly
exceeding ANY fixed bound `B` (including `k * Real.log (2 * R)`) for sufficiently large `n`. -/
theorem outsideSpellingClassExceedsBound {I : Type*} [Fintype I]
    (w : FinDist I) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (B : ℝ) :
    let S_true : Rule Bool := fun _ => diracDist true
    let S : I → Rule Bool := fun _ _ =>
      { w := fun b => if b then ε else 1 - ε
        nonneg := fun b => by cases b <;> simp <;> linarith
        sumEqOne := by simp }
    (∀ n : ℕ,
      ∑ t ∈ Finset.range n, treeExp S_true (fun h => klDiv (S_true h) (expects w S h)) [] t =
        (n : ℝ) * (-Real.log ε)) ∧
    ∃ n : ℕ, B < ∑ t ∈ Finset.range n,
      treeExp S_true (fun h => klDiv (S_true h) (expects w S h)) [] t := by
  intro S_true S
  have hMixTrue : ∀ h : List Bool, (expects w S h).w true = ε := by
    intro h
    change ∑ i, (belief w S h).w i * ε = ε
    rw [← Finset.sum_mul, (belief w S h).sumEqOne, one_mul]
  have hKL : ∀ h : List Bool, klDiv (S_true h) (expects w S h) = -Real.log ε := by
    intro h
    unfold klDiv klDivFinset
    simp only [Fintype.sum_bool, S_true, diracDist, ite_true, Bool.false_eq_true, ite_false,
      zero_mul, add_zero, one_mul, Real.log_one, zero_sub, hMixTrue h]
  have hTreeConst : ∀ (n : ℕ) (h : List Bool),
      treeExp S_true (fun _ => -Real.log ε) h n = -Real.log ε := by
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih =>
      intro h
      rw [treeExpSucc]
      simp only [ih, ← Finset.sum_mul, (S_true h).sumEqOne, one_mul]
  have hExact : ∀ n : ℕ,
      ∑ t ∈ Finset.range n, treeExp S_true (fun h => klDiv (S_true h) (expects w S h)) [] t =
        (n : ℝ) * (-Real.log ε) := by
    intro n
    simp_rw [hKL, hTreeConst]
    simp
  have hRatePos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε1)
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (-Real.log ε))
  refine ⟨hExact, n, ?_⟩
  rw [hExact n]
  exact (div_lt_iff₀ hRatePos).mp hn

end

end Dao.Analysis.Decision.UnifiedCommunicationCost
