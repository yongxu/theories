import ProbabilityCore.FiniteProbKrylov
import DecisionSufficiency

/-!
Finite planning with death as missing transition mass. This file imports
the archived Krylov theorem verbatim (see check_survival_decisions.sh).
The observation K is made once, before the plan. There are no observations
or policy changes within a word. No claim of identifying the model from logs.
-/

namespace SurvivalDecisions

open Dao.Analysis.Probability InformationGap DecisionSufficiency FiniteKrylov

variable {S A Y : Type} [Fintype S] [Fintype Y]

structure World (S A : Type) [Fintype S] where
  step : A → S → S → ℝ
  pos : ∀ a x t, 0 ≤ step a x t
  sub : ∀ a x, ∑ t, step a x t ≤ 1

variable (W : World S A) (μ : FinDist S) (K : FinKernel S Y)

theorem bounds (w : List A) (x : S) :
    0 ≤ survVec W.step w x ∧ survVec W.step w x ≤ 1 := by
  induction w generalizing x with
  | nil => change (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1; exact ⟨zero_le_one,le_rfl⟩
  | cons a w ih =>
    change 0 ≤ ∑ t, W.step a x t * survVec W.step w t ∧
      ∑ t, W.step a x t * survVec W.step w t ≤ 1
    exact ⟨Finset.sum_nonneg (fun t _ => mul_nonneg (W.pos a x t) (ih t).1),
      le_trans (Finset.sum_le_sum fun t _ =>
        mul_le_of_le_one_right (W.pos a x t) (ih t).2) (W.sub a x)⟩

noncomputable def outcome (w : List A) (x : S) : FinDist Bool :=
  bernDist (survVec W.step w x) (bounds W w x).1 (bounds W w x).2

theorem sameLaw (w : List A) (x t : S) :
    outcome W w x = outcome W w t ↔ survVec W.step w x = survVec W.step w t := by
  constructor
  · exact fun h => congrArg (fun p : FinDist Bool => p.w true) h
  · intro h
    refine FinDist.ext (fun z => ?_)
    simp only [outcome, bernDist, h]

/-- For finite A this requires finitely many tests. Rates and prices are
model quantities, not samples. -/
def ShortTests (n : ℕ) : Prop :=
  ∀ w : List A, w.length ≤ n → ∀ z x t,
    Ticket μ (outcome W w) K z (((outcome W w x).w z + (outcome W w t).w z) / 2)

/-- An independent exact lumping permits the smaller dimension of the quotient.
The observation channel K need not itself be deterministic or lumpable. -/
theorem byQuotient {O : Type} [Fintype O] (f : S → O)
    (h : FiberLumpable f W.step) :
    ShortTests W μ K (Fintype.card O - 1) ↔ ∀ w, gap μ (outcome W w) K = 0 := by
  constructor
  · intro check w
    rw [gapZeroIff]
    intro y x t hx hxy ht hty
    apply (sameLaw _ _ _ _).mpr
    apply (survival_indistinguishable_iff_le_obs_pred f W.step h x t).mpr _ w
    intro v le
    exact (sameLaw _ _ _ _).mp
      ((midpointIff μ (outcome W v) K).mp (check v le) y x t hx hxy ht hty)
  · exact fun keep w _ => (gapZeroIffTickets μ (outcome W w) K).mp (keep w)

theorem finiteIff :
    ShortTests W μ K (Fintype.card S - 1) ↔ ∀ w, gap μ (outcome W w) K = 0 := by
  apply byQuotient W μ K id
  intro a x t h o
  change x = t at h
  rw [h]

theorem allPricesIff :
    ShortTests W μ K (Fintype.card S - 1) ↔ ∀ w u v, Keeps μ (outcome W w) K u v :=
  (finiteIff W μ K).trans (forall_congr' fun w => gapZeroIffAllPairs μ (outcome W w) K)

/-- After a message, choose from a finite nonempty menu of possibly
different words with arbitrary outcome-dependent rewards. The choice is
optimal simultaneously at all supported states that can send that message. -/
theorem plans {I : Type} [Fintype I] [Nonempty I] (run : I → List A)
    (reward : I → Bool → ℝ) (check : ShortTests W μ K (Fintype.card S - 1)) :
    let score := fun x i => ∑ z, (outcome W (run i) x).w z * reward i z
    ∃ d : Y → I, ∀ y x, 0 < μ.w x → 0 < (K x).w y →
      ∀ i, score x i ≤ score x (d y) := by
  intro score
  let r := fun (y : Y) (i : I) =>
    ∑ z, (posterior μ (outcome W (run i)) K y).w z * reward i z
  have best (y : Y) : ∃ i, ∀ j, r y j ≤ r y i := by
    obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (r y) Finset.univ_nonempty
    exact ⟨i,fun j => h j (Finset.mem_univ _)⟩
  choose d opt using best
  refine ⟨d, fun y x hx hxy i => ?_⟩
  have atSource (j : I) : r y j = score x j := by
    have keep := (gapZeroIff μ (outcome W (run j)) K).mp ((finiteIff W μ K).mp check _)
    simp only [r,score,posteriorOfPreserved μ _ K keep hx hxy]
  rw [← atSource i, ← atSource (d y)]
  exact opt y i

#print axioms bounds
#print axioms byQuotient
#print axioms finiteIff
#print axioms allPricesIff
#print axioms plans

end SurvivalDecisions
