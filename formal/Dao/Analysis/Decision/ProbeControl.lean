import Dao.Core.Communication.ProbeCycle
import Dao.Analysis.Decision.ActionValue

/-!
# Noisy readings and actual completion on the integer line

**Main theorem.** `optimum`: the maximum exact-completion probability over all control strategies equals `(1 + tvDist (P false) (P true)) / 2`.

The observation schedule is fixed in advance. The channel may have memory:
its input is the entire vector at the sampled ticks, and its output is any
finite report. No assumption of independent noise is needed. At tick 2k+1
one of two additive writes must be selected, after the last allowed reading.
Success is equality on the whole line, evaluated before any later update.
-/

namespace Dao.Analysis.Decision.ProbeControl

open Dao.Analysis.Probability.Divergences Dao.Analysis.Decision.ActionValue
open Dao.Core.Communication.ProbeCycle
open scoped Classical

variable {Y Z : Type*} [Fintype Y] [Fintype Z] {m : ℕ}

/-- Windows close after tick 2k+1, including that tick. -/
abbrev Schedule (k m : ℕ) := Fin m → Fin (2*k+2)

abbrev Ports (m : ℕ) := Fin m → Bool × Bool

def sample {k : ℕ} (t : Schedule k m) (b : Bool) : Ports m :=
  fun i => (trace b (t i).val (-3), trace b (t i).val 4)

/-- The apparatus sees neither the initial phase nor any other site. -/
def reports {k : ℕ} (t : Schedule k m) (K : FinKernel (Ports m) Y) : FinKernel Bool Y :=
  fun b => K (sample t b)

/-- Physical probability of exact completion, with equally likely chains. -/
noncomputable def completed (k : ℕ) (P : FinKernel Bool Y) (d : Y → Bool) : ℝ :=
  (∑ y, ((if Success false k (d y) then (P false).w y else 0) +
    (if Success true k (d y) then (P true).w y else 0))) / 2

theorem completedEq (k : ℕ) (P : FinKernel Bool Y) (d : Y → Bool) :
    completed k P d = success (P false) (P true) d := by
  unfold completed success score
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  cases h : d y <;> simp [successIff]

/-- A maximum over all rules using the delivered report, with a witness. -/
theorem optimum (k : ℕ) (P : FinKernel Bool Y) :
    IsGreatest (Set.range (completed k P)) ((1 + tvDist (P false) (P true)) / 2) := by
  constructor
  · exact ⟨choose (P false).w (P true).w, (completedEq _ _ _).trans (successChoose _ _)⟩
  · rintro _ ⟨d, rfl⟩
    exact (completedEq _ _ _).trans_le (successLe _ _ d)

/-- Post-processing loses no achievable completion probability iff no conflicting
strict preferences can lead to the same delivered message. -/
theorem transferIff (k : ℕ) (P : FinKernel Bool Y) (K : FinKernel Y Z) :
    IsGreatest (Set.range (completed k (compKernel P K)))
      ((1 + tvDist (P false) (P true)) / 2) ↔ noConflict K (P false).w (P true).w := by
  rw [← tvDistEqIff]
  have h := optimum k (compKernel P K)
  unfold compKernel at *
  constructor
  · intro h'
    linarith [h.unique h']
  · intro he
    rwa [he] at h

/-- Even the best joint processing of any number of even samples is blind. -/
theorem evenBlind {k : ℕ} (t : Schedule k m) (K : FinKernel (Ports m) Y)
    (he : ∀ i, ∃ j, (t i).val = 2*j) :
    IsGreatest (Set.range (completed k (reports t K))) (1/2) := by
  have e : sample t false = sample t true := by
    funext i
    obtain ⟨j, hj⟩ := he i
    simp [sample, hj, readEven, gapDark]
  have h := optimum k (reports t K)
  unfold reports at *
  rw [e, tvDistSelf, add_zero] at h
  exact h

/-- Odd samples carry the same phase into the joint channel. This does not
claim that sampling the same physical trace gives fresh noise. -/
theorem oddOptimum {k : ℕ} (t : Schedule k m) (K : FinKernel (Ports m) Y)
    (ho : ∀ i, ∃ j, (t i).val = 2*j+1) :
    IsGreatest (Set.range (completed k (reports t K)))
      ((1 + tvDist (K fun _ => (false, false)) (K fun _ => (true, false))) / 2) := by
  have e (b : Bool) : sample t b = fun _ => (b, false) := by
    funext i
    obtain ⟨j, hj⟩ := ho i
    simp [sample, hj, readOdd, gapDark]
  simpa only [reports, e] using optimum k (reports t K)

/-! A different decision after handoff. Take as given the two-placement
payoff table: waiting loses L at the far placement only, intervening costs
c at either placement. Here true denotes far, with prior probability q.
This theorem prices the table, not the physical premise about later damage. -/

noncomputable def waitPay (q L : ℝ) (far : Bool) : ℝ :=
  if far then -(q * L) else 0

noncomputable def actPay (q c : ℝ) (far : Bool) : ℝ :=
  if far then -(q * c) else -((1-q) * c)

/-- Price of replacing full placement information by a noisy, timely report.
For a single constant message this is min(q(L-c), (1-q)c). -/
theorem placementLoss (K : FinKernel Bool Y) {q L c : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : 0 ≤ c) (hL : c ≤ L) :
    value (waitPay q L) (actPay q c) -
      value (through K (waitPay q L)) (through K (actPay q c)) =
        ∑ y, min (q * (L-c) * (K true).w y) ((1-q) * c * (K false).w y) := by
  have fine : value (waitPay q L) (actPay q c) = -(q*c) := by
    have hn := mul_nonneg (sub_nonneg.mpr hq') hc
    simp [value, waitPay, actPay, max_eq_right
      (neg_le_neg (mul_le_mul_of_nonneg_left hL hq)), max_eq_left (neg_nonpos.mpr hn)]
  have split : value (waitPay q L) (actPay q c) = ∑ y, -(q*c) * (K true).w y := by
    rw [fine, ← Finset.mul_sum, (K true).sumEqOne, mul_one]
  rw [split, value, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [through, Fintype.sum_bool, waitPay, actPay, ↓reduceIte, Bool.false_eq_true]
  simp only [max_def, min_def]
  split_ifs <;> linarith

end Dao.Analysis.Decision.ProbeControl
