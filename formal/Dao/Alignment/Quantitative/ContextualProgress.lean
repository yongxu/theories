import Dao.Alignment.Theory.ContextualChoice
import Dao.Analysis.Decision.UpperSets

/-!
# Can an inquiry guarantee progress without identifying the situation?

**Main theorem.** `progressIff`: Exact necessary and sufficient condition for an inquiry to guarantee a common improving action across surviving hypotheses.

Each row supplies its own ordered outcomes and laws before and after an act.
The same act must serve every surviving row. We compare expectations within
each row, so neither the outcomes nor the score scales have to match across rows.

Which rows to include, which improvements to require, and whether the laws
describe the consequences of acting are inputs. As in `ContextualChoice`,
asking changes only the list of possibilities, leaving the laws fixed.
-/

namespace Dao.Alignment.Quantitative.ContextualProgress

open Dao.Alignment.ContextualChoice Dao.Alignment.LastChance Dao.Alignment.InquiryBoundary
open Dao.Analysis.Probability.Divergences Dao.Analysis.Decision.UpperSets

variable {H Q R A : Type*} {X : H → Type*} [∀ h, Fintype (X h)] [∀ h, PartialOrder (X h)]
  (replies : H → Q → List R) (μ : ∀ h, FinDist (X h)) (ν : ∀ h, A → FinDist (X h))
  (priority : H → Prop)

/-- All monotone evaluations must be protected. On rows designated in advance,
every strictly monotone evaluation must improve. Priority may be empty. -/
def table : Table H Q R A where
  replies := replies
  works h a :=
    (∀ f : X h → ℝ, Monotone f → expect (μ h) f ≤ expect (ν h a) f) ∧
    (priority h → ∀ f : X h → ℝ, StrictMono f → expect (μ h) f < expect (ν h a) f)

/-- For every nonempty group, seek one act that lowers no upper set's
probability in any row and changes the law in each priority row. Failing
that, some question available throughout the group must eliminate at least
one row on every possible reply. -/
theorem progressIff [DecidableEq R] (xs : List H) (live : Live xs) :
    let T := table replies μ ν priority
    within (process T) (Ready T) (xs.length - 1) xs ↔
      ∀ ys, Inside ys xs → Live ys →
        (∃ a, ∀ h ∈ ys,
          (∀ U, IsUpperSet U → mass (μ h) U ≤ mass (ν h a) U) ∧
          (priority h → μ h ≠ ν h a)) ∨
        ∃ q, Available T ys q ∧ ¬ Shared T ys q := by
  intro T
  have row (h : H) (a : A) : T.works h a ↔
      (∀ U, IsUpperSet U → mass (μ h) U ≤ mass (ν h a) U) ∧
      (priority h → μ h ≠ ν h a) := by
    simp only [T, table, expectLeIff, expectLtIff]
    exact ⟨fun ⟨weak, strict⟩ => ⟨weak, fun p => (strict p).2⟩,
      fun ⟨weak, changed⟩ => ⟨weak, fun p => ⟨weak, changed p⟩⟩⟩
  refine Iff.trans (b := Criterion T xs)
    ⟨fun ok => necessary T xs (reachesOfWithin ok), bounded T xs live⟩ ?_
  simp only [Criterion, Ready, row]

end Dao.Alignment.Quantitative.ContextualProgress
