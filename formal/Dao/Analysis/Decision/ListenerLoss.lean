import Dao.Analysis.Decision.InformationGap

/-!
# What does a listener get wrong, and which part can the listener see?

**Main theorem.** `threeParts`: a listener's expected log loss decomposes exactly into irreducible source uncertainty (`undecided`), channel loss (`gap`), and belief mismatch (`misread`).

A source `x` is drawn from `μ`. What follows is drawn from `P x`. A message is drawn from `K x`. A
listener who gets message `y` expects what follows to be drawn from `q y`. The loss is the average
surprise at what does follow, in nats.

`threeParts` splits the loss exactly:
* undecided: what even the whole source leaves open;
* forgotten: what the source settled and the message left out, which is `InformationGap.gap`;
* misread: how far the listener's expectation is from what the message really says.

The last part can be read from the joint distribution of messages and what followed them. That a
longer record lets the listener remove it is not proved here. The first two parts cannot be told
apart from that distribution: `sameRecordSameSum` and `cannotTellApart`. So a
listener who has only the messages and what followed cannot find out whether the world was open or
the words were poor. That takes another look at the source, or someone who kept the difference.

Limits. The split is for average surprise under a given source, message and listener, all finite.
`misreadNonneg` needs a listener who rules out nothing possible. A related result with another setting
is `FutureEvidence.sameDelivery`: a record of deliveries does not show at which stage the loss came
in. `FutureEvidence.lossSplit` divides a different loss, the evidence between two hypotheses.
-/

namespace Dao.Analysis.Decision.ListenerLoss

open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Coding
open Dao.Analysis.Probability.Recovery
open Dao.Analysis.Decision.InformationGap
open Classical

noncomputable section

variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]

/-! ## The three parts -/

/-- Average surprise when `p` is what happens and `q` is what was expected. -/
def surprise (p q : FinDist Z) : ℝ := reward (fun z => -Real.log (q.w z)) p

/-- **Surprise is what was open plus what was mistaken.** -/
theorem surpriseEq (p q : FinDist Z) : surprise p q = shannonEntropy p + klDiv p q := by
  simp only [surprise, reward, shannonEntropy, klDiv, klDivFinset, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- The listener's average surprise at what follows. -/
def loss (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X Y) (q : FinKernel Y Z) : ℝ :=
  ∑ y, ∑ x, μ.w x * (K x).w y * surprise (P x) (q y)

/-- What even the whole source leaves open. -/
def undecided (μ : FinDist X) (P : FinKernel X Z) : ℝ := ∑ x, μ.w x * shannonEntropy (P x)

/-- How far the listener's expectation is from what the message says about what follows. -/
def misread (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X Y) (q : FinKernel Y Z) : ℝ :=
  ∑ y, (pushKernel K μ).w y * klDiv (posterior μ P K y) (q y)

variable (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X Y)

/-- **The loss depends on the source only through the messages and what follows each of them.** -/
theorem lossFromRecord (q : FinKernel Y Z) :
    loss μ P K q = ∑ y, (pushKernel K μ).w y * surprise (posterior μ P K y) (q y) :=
  Finset.sum_congr rfl fun y _ => (rewardJoint μ P K _ y).symm

/-- **From the messages and what follows them, only the sum of the first two parts can be read.** -/
theorem recordShowsTheSum : undecided μ P + gap μ P K =
    ∑ y, (pushKernel K μ).w y * shannonEntropy (posterior μ P K y) := by
  have open_ := sumJoint μ K fun x => shannonEntropy (P x)
  have split (y : Y) := rewardJoint μ P K (fun z => -Real.log ((posterior μ P K y).w z)) y
  unfold undecided gap
  rw [← open_, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have own : shannonEntropy (posterior μ P K y) = surprise (posterior μ P K y) (posterior μ P K y) := by
    rw [surpriseEq, klDivSelf, add_zero]
  rw [own, surprise, split, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add, ← surpriseEq, surprise]

/-- **A listener's loss is what was undecided, plus what was forgotten, plus what was misread.** -/
theorem threeParts (q : FinKernel Y Z) :
    loss μ P K q = undecided μ P + gap μ P K + misread μ P K q := by
  rw [lossFromRecord, recordShowsTheSum, misread, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by rw [surpriseEq, mul_add]

variable {μ P K}

/-- **Misreading never helps**, for a listener who rules out nothing possible. -/
theorem misreadNonneg {q : FinKernel Y Z} (h : ∀ y, AbsCont (posterior μ P K y) (q y)) :
    0 ≤ misread μ P K q :=
  Finset.sum_nonneg fun y _ => mul_nonneg ((pushKernel K μ).nonneg y) (klDivNonneg _ _ (h y))

/-! ## The listener cannot tell the first two apart -/

/-- **The same record gives the same sum**, whatever the source behind it. -/
theorem sameRecordSameSum {X' : Type*} [Fintype X'] {μ' : FinDist X'} {P' : FinKernel X' Z}
    {K' : FinKernel X' Y} (messages : pushKernel K μ = pushKernel K' μ')
    (after : posterior μ P K = posterior μ' P' K') :
    undecided μ P + gap μ P K = undecided μ' P' + gap μ' P' K' := by
  rw [recordShowsTheSum, recordShowsTheSum, messages, after]

/-- **The same record can hide opposite faults.** One word is always said and an even chance
follows. In one world nothing more was to be known and the word left out nothing. In the other the
source had settled everything and the word left out all of it. -/
theorem cannotTellApart : ∃ (μ : FinDist Bool) (K : FinKernel Bool Unit)
    (undecidedWorld settledWorld : FinKernel Bool Bool),
    posterior μ undecidedWorld K = posterior μ settledWorld K ∧
    (undecided μ undecidedWorld = Real.log 2 ∧ gap μ undecidedWorld K = 0) ∧
    (undecided μ settledWorld = 0 ∧ gap μ settledWorld K = Real.log 2) := by
  let μ : FinDist Bool := uniformDist Bool
  let K : FinKernel Bool Unit := fun _ => diracDist ()
  let P₁ : FinKernel Bool Bool := fun _ => uniformDist Bool
  let P₂ : FinKernel Bool Bool := diracDist
  have one : (pushKernel K μ).w () = 1 := by simpa using (pushKernel K μ).sumEqOne
  have even (P : FinKernel Bool Bool) (h : ∀ z, ∑ x, (P x).w z = 1) (y : Unit) :
      posterior μ P K y = uniformDist Bool := by
    refine FinDist.ext fun z => ?_
    have joint := posteriorJointIdentity μ P K () z
    rw [one, one_mul] at joint
    rw [joint]
    have := h z
    simp only [Fintype.sum_bool] at this ⊢
    simp only [μ, K, uniformDist, diracDist, Fintype.card_bool, if_true]
    push_cast
    linarith
  have h1 := even P₁ fun z => by simp [P₁, uniformDist]
  have h2 := even P₂ fun z => by cases z <;> simp [P₂, diracDist]
  have entropy : shannonEntropy (uniformDist Bool) = Real.log 2 := by
    rw [shannonEntropyUniformDist, Fintype.card_bool]; norm_num
  have sure (x : Bool) : shannonEntropy (diracDist x) = 0 := by
    cases x <;> simp [shannonEntropy, diracDist]
  have u1 : undecided μ P₁ = Real.log 2 := by
    simp only [undecided, P₁, entropy, ← Finset.sum_mul, μ.sumEqOne, one_mul]
  have u2 : undecided μ P₂ = 0 := by simp only [undecided, P₂, sure, mul_zero, Finset.sum_const_zero]
  have s1 := recordShowsTheSum μ P₁ K
  have s2 := recordShowsTheSum μ P₂ K
  simp only [h1, entropy, ← Finset.sum_mul, (pushKernel K μ).sumEqOne, one_mul] at s1
  simp only [h2, entropy, ← Finset.sum_mul, (pushKernel K μ).sumEqOne, one_mul] at s2
  exact ⟨μ, K, P₁, P₂, funext fun y => (h1 y).trans (h2 y).symm, ⟨u1, by linarith⟩,
    ⟨u2, by linarith⟩⟩

/-! ## What is forgotten depends on the question, and adds up when a message is retold -/

variable (μ P K)

/-- **A coarser question never makes the same message forget more.** -/
theorem coarserQuestionForgetsLess (f : Z → V) :
    gap μ (fun x => pushMap f (P x)) K ≤ gap μ P K := by
  have after (y : Y) : posterior μ (fun x => pushMap f (P x)) K y = pushMap f (posterior μ P K y) := by
    refine FinDist.ext fun v => ?_
    change ∑ x, (bayesRecover μ K y).w x * ∑ z, (if f z = v then (P x).w z else 0) =
      ∑ z, if f z = v then ∑ x, (bayesRecover μ K y).w x * (P x).w z else 0
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  unfold gap
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · rw [← hx]; simp
  rcases ((K x).nonneg y).eq_or_lt with hxy | hxy
  · rw [← hxy]; simp
  rw [after y]
  exact mul_le_mul_of_nonneg_left (klDivPushMapLe f _ _ (sourceAbsCont μ P K hx hxy))
    (mul_pos hx hxy).le

/-- **Retelling adds.** What a chain of two tellers forgets is what the first forgot, plus what the
second forgot of the rest. -/
theorem retellingAdds (L : FinKernel Y V) :
    gap μ P (compKernel K L) = gap μ P K + gap (pushKernel K μ) (posterior μ P K) L := by
  have same : jointOfKernel (pushKernel (compKernel K L) μ) (posterior μ P (compKernel K L)) =
      jointOfKernel (pushKernel L (pushKernel K μ))
        (posterior (pushKernel K μ) (posterior μ P K) L) := by
    refine FinDist.ext fun p => ?_
    change (pushKernel (compKernel K L) μ).w p.1 * (posterior μ P (compKernel K L) p.1).w p.2 =
      (pushKernel L (pushKernel K μ)).w p.1 *
        (posterior (pushKernel K μ) (posterior μ P K) L p.1).w p.2
    rw [posteriorJointIdentity, posteriorJointIdentity]
    have first (y : Y) : (pushKernel K μ).w y * (L y).w p.1 * (posterior μ P K y).w p.2 =
        ∑ x, μ.w x * (K x).w y * (P x).w p.2 * (L y).w p.1 := by
      rw [mul_right_comm, posteriorJointIdentity, Finset.sum_mul]
    simp_rw [first]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    change μ.w x * (∑ y, (K x).w y * (L y).w p.1) * (P x).w p.2 = _
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [gapEqInformationLoss, gapEqInformationLoss, gapEqInformationLoss, same]
  ring

end

end Dao.Analysis.Decision.ListenerLoss
