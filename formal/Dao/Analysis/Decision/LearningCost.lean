import Dao.Analysis.Decision.ListenerLoss
import Dao.Analysis.Decision.SequentialDetection

/-!
# What does it cost to learn a rule one can already spell?

**Main theorem.** `misreadingIsBounded`: cumulative expected KL misreading of a Bayes-mixture listener against any true rule `i` with positive prior weight never exceeds `-Real.log (w.w i)`.

A speaker follows one fixed rule: what comes next, given everything so far. A listener can spell a
finite family of rules and gives each a weight before the talk starts. At each step the listener
expects the weighted mix, hears what comes, and re-weighs the rules by Bayes.

* `misreadingBecomesBelief`: everything misread up to any point, on average, is exactly what belief
  in the speaker's rule has gained by then.
* `misreadingIsBounded`: so all the misreading there will ever be is at most `-log` of the weight the
  rule had at the start, however long the talk goes on.
* `shortRulesCostLittle`: there are starting weights, fixed before any rule is given a meaning, under
  which a rule whose spelling is `k` roots long, over `R` shared roots, costs at most `k · log (2R)`
  in all, on average. Repeats of a root count. The `2` pays for knowing where a spelling ends.
* `totalLoss`: a listener who keeps the whole record pays what the rule leaves open at each step,
  given what was said so far, and beyond that no more than the cost of learning. What the talk never
  said is counted in the first part too, so this does not say that nothing was left out.

Limits. The speaker's rule never changes and is among those the listener can spell. The family is
finite, and different rules have different spellings. The bound needs the starting weights that go
with it; a listener who gave the speaker's rule a tiny weight can misread far more. Nothing here says where the roots come from, and
re-weighing every rule may take far more work than any listener can do. The bound for a mixture is
classical (Solomonoff; Hutter, arXiv:cs/0311014).
-/

namespace Dao.Analysis.Decision.LearningCost

open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Coding
open Dao.Analysis.Probability.Recovery
open Dao.Analysis.Decision.SequentialDetection
open Dao.Analysis.Decision.ListenerLoss

noncomputable section

variable {I Z : Type*} [Fintype I] [Fintype Z]

/-- What is expected of a sum is the sum of what is expected. -/
theorem treeExpAdd (K : List Z → FinDist Z) (f g : List Z → ℝ) (h : List Z) (n : ℕ) :
    treeExp K (fun h => f h + g h) h n = treeExp K f h n + treeExp K g h n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [treeExpSucc, ih, mul_add, Finset.sum_add_distrib]

/-- What comes next, given everything so far, latest first. -/
abbrev Rule (Z : Type*) [Fintype Z] := List Z → FinDist Z

/-- The weight each rule has after what was heard: Bayes' rule, one step at a time. -/
def belief (w : FinDist I) (S : I → Rule Z) : List Z → FinDist I
  | [] => w
  | z :: h => bayesRecover (belief w S h) (fun i => S i h) z

/-- What the listener expects next: the rules' forecasts, mixed by present belief. -/
def expects (w : FinDist I) (S : I → Rule Z) : Rule Z :=
  fun h => pushKernel (fun i => S i h) (belief w S h)

variable {w : FinDist I} {S : I → Rule Z} {i : I} {h : List Z}

/-- What a rule with some weight can bring is never ruled out by the listener. -/
theorem possibleIsExpected (hi : 0 < (belief w S h).w i) {z : Z} (hz : 0 < (S i h).w z) :
    0 < (expects w S h).w z :=
  (mul_pos hi hz).trans_le (Finset.single_le_sum
    (fun a _ => mul_nonneg ((belief w S h).nonneg a) ((S a h).nonneg z)) (Finset.mem_univ i))

/-- After one more step, a rule's weight grows by how much better it forecast than the mix did. -/
theorem beliefStep (hi : 0 < (belief w S h).w i) {z : Z} (hz : 0 < (S i h).w z) :
    (belief w S (z :: h)).w i = (belief w S h).w i * (S i h).w z / (expects w S h).w z :=
  bayesRecoverOfPos _ _ (possibleIsExpected hi hz) i

/-- **In one step, what is misread is what belief in the speaker's rule gains.** -/
theorem oneStep (hi : 0 < (belief w S h).w i) :
    klDiv (S i h) (expects w S h) + ∑ z, (S i h).w z * -Real.log ((belief w S (z :: h)).w i) =
      -Real.log ((belief w S h).w i) := by
  rw [← one_mul (-Real.log ((belief w S h).w i)), ← (S i h).sumEqOne, Finset.sum_mul, klDiv,
    klDivFinset, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases ((S i h).nonneg z).eq_or_lt with hz | hz
  · rw [← hz]; simp
  have hq := possibleIsExpected hi hz
  rw [beliefStep hi hz, Real.log_div (mul_pos hi hz).ne' hq.ne', Real.log_mul hi.ne' hz.ne']
  ring

/-- **Everything misread turns into belief in the speaker's rule.** From any point on, the average
total misreading over `n` steps plus `-log` of the belief reached equals `-log` of the belief now. -/
theorem misreadingBecomesBelief (n : ℕ) : ∀ h : List Z, 0 < (belief w S h).w i →
    ∑ t ∈ Finset.range n, treeExp (S i) (fun h => klDiv (S i h) (expects w S h)) h t +
      treeExp (S i) (fun h => -Real.log ((belief w S h).w i)) h n =
        -Real.log ((belief w S h).w i) := by
  induction n with
  | zero => intro h _; simp [treeExpZero]
  | succ n ih =>
    intro h hi
    simp only [Finset.sum_range_succ', treeExpZero, treeExpSucc]
    rw [Finset.sum_comm, add_right_comm, ← Finset.sum_add_distrib, add_comm, ← oneStep hi]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases ((S i h).nonneg z).eq_or_lt with hz | hz
    · rw [← hz]; simp
    rw [← Finset.mul_sum, ← mul_add, ih (z :: h)]
    rw [beliefStep hi hz]
    exact div_pos (mul_pos hi hz) (possibleIsExpected hi hz)

/-- Average misreading in all, over `n` steps from the start. -/
def misreading (w : FinDist I) (S : I → Rule Z) (i : I) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, treeExp (S i) (fun h => klDiv (S i h) (expects w S h)) [] t

/-- **All the misreading there will ever be is paid once**, by the weight the rule had at the
start. The bound does not grow with the length of the talk. -/
theorem misreadingIsBounded (hi : 0 < w.w i) (n : ℕ) :
    misreading w S i n ≤ -Real.log (w.w i) := by
  have account := misreadingBecomesBelief (S := S) n [] hi
  have most (h : List Z) : (belief w S h).w i ≤ 1 := (belief w S h).sumEqOne ▸
    Finset.single_le_sum (fun a _ => (belief w S h).nonneg a) (Finset.mem_univ i)
  have rest : 0 ≤ treeExp (S i) (fun h => -Real.log ((belief w S h).w i)) [] n :=
    treeExpNonneg _ (fun h => neg_nonneg.mpr
      (Real.log_nonpos ((belief w S h).nonneg i) (most h))) _ _
  change misreading w S i n + _ = -Real.log (w.w i) at account
  linarith

/-! ## Weights that favour short spellings -/

/-- **Different spellings weigh at most `1` together** when a spelling of length `k` gets the weight
`(2R)⁻ᵏ`. -/
theorem spellingsFit {R : ℕ} {spell : I → List (Fin R)} (distinct : Function.Injective spell)
    (some_ : ∀ i, spell i ≠ []) : ∑ i, ((2 * R : ℝ)⁻¹) ^ (spell i).length ≤ 1 := by
  classical
  rcases isEmpty_or_nonempty I with _ | ⟨⟨i₀⟩⟩
  · simp
  have hR : (0 : ℝ) < R := by
    rcases R with _ | R
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr fun a => a.elim0) (some_ i₀)
    · positivity
  let most := Finset.univ.sup fun i => (spell i).length
  have inside : ∀ i ∈ Finset.univ, (spell i).length ∈ Finset.Icc 1 most := fun i _ =>
    Finset.mem_Icc.mpr ⟨List.length_pos_iff.mpr (some_ i),
      Finset.le_sup (f := fun i => (spell i).length) (Finset.mem_univ i)⟩
  rw [← Finset.sum_fiberwise_of_maps_to inside]
  have row : ∀ k ∈ Finset.Icc 1 most,
      ∑ i with (spell i).length = k, ((2 * R : ℝ)⁻¹) ^ (spell i).length ≤ (1 / 2 : ℝ) ^ k := by
    intro k _
    have few : (Finset.univ.filter fun i => (spell i).length = k).card ≤ R ^ k := by
      rw [← Fintype.card_subtype]
      calc Fintype.card {i // (spell i).length = k}
          ≤ Fintype.card (List.Vector (Fin R) k) :=
            Fintype.card_le_of_injective (fun i => ⟨spell i.1, i.2⟩) fun i j same =>
              Subtype.ext (distinct (congrArg Subtype.val same))
        _ = R ^ k := by rw [card_vector, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
      nsmul_eq_mul]
    calc ((Finset.univ.filter fun i => (spell i).length = k).card : ℝ) * ((2 * R : ℝ)⁻¹) ^ k
        ≤ (R : ℝ) ^ k * ((2 * R : ℝ)⁻¹) ^ k := by
          gcongr; exact_mod_cast few
      _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; congr 1; field_simp
  refine (Finset.sum_le_sum row).trans ?_
  have halves : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k = 1 - (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring
  rw [halves]
  linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) most]

/-- **A rule that is short in shared roots is cheap to learn.** The starting weights depend only on
the spellings. Whatever the spellings then mean, a rule whose spelling is `k` roots long, over `R`
shared roots, is misread by at most `k · log (2R)` in all, on average. -/
theorem shortRulesCostLittle [Nonempty I] {R : ℕ} {spell : I → List (Fin R)}
    (distinct : Function.Injective spell) (some_ : ∀ i, spell i ≠ []) :
    ∃ w : FinDist I, ∀ (S : I → Rule Z) (i : I) (n : ℕ),
      misreading w S i n ≤ (spell i).length * Real.log (2 * R) := by
  have hR : (0 : ℝ) < 2 * R := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rcases R with _ | R
    · exact absurd (List.eq_nil_iff_forall_not_mem.mpr fun a => a.elim0) (some_ i)
    · positivity
  have share (i : I) : 0 < ((2 * R : ℝ)⁻¹) ^ (spell i).length := pow_pos (inv_pos.mpr hR) _
  have all : 0 < ∑ i, ((2 * R : ℝ)⁻¹) ^ (spell i).length :=
    Finset.sum_pos (fun i _ => share i) Finset.univ_nonempty
  refine ⟨⟨fun i => ((2 * R : ℝ)⁻¹) ^ (spell i).length / ∑ i, ((2 * R : ℝ)⁻¹) ^ (spell i).length,
    fun i => (div_pos (share i) all).le, by rw [← Finset.sum_div, div_self all.ne']⟩,
    fun S i n => (misreadingIsBounded (div_pos (share i) all) n).trans ?_⟩
  have enough := Real.log_le_log (share i)
    ((le_div_iff₀ all).mpr (mul_le_of_le_one_right (share i).le (spellingsFit distinct some_)))
  rw [Real.log_pow, Real.log_inv] at enough
  change -Real.log (((2 * R : ℝ)⁻¹) ^ (spell i).length / _) ≤ _
  linarith

/-- **A listener who keeps the whole record pays only for what the rule leaves open and for learning.**
What is open is counted given what was said so far, so it includes anything the talk never said. -/
theorem totalLoss (hi : 0 < w.w i) (n : ℕ) :
    ∑ t ∈ Finset.range n, treeExp (S i) (fun h => surprise (S i h) (expects w S h)) [] t ≤
      ∑ t ∈ Finset.range n, treeExp (S i) (fun h => shannonEntropy (S i h)) [] t
        - Real.log (w.w i) := by
  have split (t : ℕ) : treeExp (S i) (fun h => surprise (S i h) (expects w S h)) [] t =
      treeExp (S i) (fun h => shannonEntropy (S i h)) [] t +
        treeExp (S i) (fun h => klDiv (S i h) (expects w S h)) [] t := by
    simp only [surpriseEq]
    exact treeExpAdd _ _ _ _ _
  have learning := misreadingIsBounded (S := S) hi n
  rw [misreading] at learning
  rw [Finset.sum_congr rfl fun t _ => split t, Finset.sum_add_distrib]
  linarith

end

end Dao.Analysis.Decision.LearningCost
