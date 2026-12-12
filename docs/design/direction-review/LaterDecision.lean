import RecordCost

/-!
# One later decision displays the entire loss of the smaller menu

Scores for a true origin and a received word may be any numbers in
[0,1], including the expected rewards of a randomized decision after
that word. A single reduced-menu simulator controls the loss for all
such rewards. Conversely a single binary decision witnesses this
whole loss even if the simulator is chosen specifically for it.
-/

namespace LaterDecision

open Dao.Analysis.Probability Dao.Analysis.ActionValue GapProbe Method
open TransferError NoisyTrials DelayDecision LampRecords
noncomputable section

abbrev Reward := Method → Word → ℝ
def bounded (r : Reward) := ∀ i w, 0 ≤ r i w ∧ r i w ≤ 1
def mean (μ : FinDist Word) (f : Word → ℝ) := ∑ w, μ.w w * f w
def worth (μ : Method → FinDist Word) (r : Reward) :=
  (mean (μ reverse) (r reverse) + mean (μ delay) (r delay) +
    mean (μ hold) (r hold) + mean (μ pass) (r pass)) / 4

variable {q : ℝ} {p : Plan} {r : Reward}

def loss (h : Rate q) (p : Plan) (s : Scheme) (r : Reward) :=
  worth (NoisyTrials.report h p) r - worth (output h s) r

private theorem gap (μ ν : FinDist Word) {f : Word → ℝ} (a : ∀ w, 0 ≤ f w ∧ f w ≤ 1) :
    mean μ f - mean ν f ≤ tvDist μ ν := by
  have one (w) : μ.w w * f w - ν.w w * f w ≤ max (μ.w w) (ν.w w) - ν.w w := by
    rw [← sub_mul]
    rcases le_total (μ.w w) (ν.w w) with l|l
    · rw [max_eq_right l,sub_self]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) (a w).1
    · rw [max_eq_left l]
      exact mul_le_of_le_one_right (sub_nonneg.mpr l) (a w).2
  have v := Finset.sum_le_sum (s := Finset.univ) (fun w _ => one w)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,ν.sumEqOne] at v
  change mean μ f - mean ν f ≤ value μ.w ν.w - 1 at v
  rw [valueEq] at v
  linarith only [v]

theorem upper (h : Rate q) (p : Plan) (s : Scheme) (v : bounded r) :
    loss h p s r ≤ error h p s := by
  have k (i) := gap (NoisyTrials.report h p i) (output h s i) (v i)
  unfold loss worth error cost
  linarith only [k reverse,k delay,k hold,k pass]

def scale (q : ℝ) := max q (high q)

def ask (q : ℝ) (side : Bool) (word : Word) : Reward := fun i w =>
  if w = word then (if i = delay then q/scale q else 0)
  else if i = left side then mid q/scale q
  else if i = right side then high q/scale q
  else 0

private theorem pos (h : Rate q) : 0 < scale q :=
  lt_of_lt_of_le (pow_pos (show 0 < 1-q by linarith [h.2]) 2) (le_max_right _ _)

theorem allowed (h : Rate q) (side : Bool) (word : Word) : bounded (ask q side word) := by
  have v := pos h
  have a := h.1
  have b : 0 ≤ high q := sq_nonneg _
  have c : 0 ≤ mid q := mul_nonneg a (by linarith [h.2])
  have d : q ≤ scale q := le_max_left _ _
  have e : high q ≤ scale q := le_max_right _ _
  have g : mid q ≤ scale q := le_trans (mul_le_of_le_one_right a (by linarith)) d
  intro i w
  unfold ask
  split_ifs <;> constructor <;>
    first | norm_num1; done | exact div_nonneg (by assumption) v.le |
      exact (div_le_one v).mpr (by assumption)

private theorem two (μ : FinDist Word) (a b : ℝ) (z : Word) :
    mean μ (fun w => if w = z then a else b) = b + μ.w z*(a-b) := by
  have term (w : Word) : μ.w w * (if w = z then a else b) =
      μ.w w * b + (if w = z then μ.w w * (a-b) else 0) := by
    split <;> ring
  unfold mean
  simp only [term,Finset.sum_add_distrib,← Finset.sum_mul,μ.sumEqOne,one_mul]
  simp

private theorem evaluate (μ : Method → FinDist Word) (q : ℝ) (side : Bool) (z : Word) :
    worth μ (ask q side z) =
      (mid q + high q + q * (μ delay).w z - mid q * (μ (left side)).w z -
        high q * (μ (right side)).w z) / (4*scale q) := by
  unfold worth
  have apply (i : Method) : mean (μ i) (ask q side z i) =
      (let b := if i = left side then mid q/scale q else
        if i = right side then high q/scale q else 0
       b + (μ i).w z*((if i = delay then q/scale q else 0)-b)) := two _ _ _ _
  rw [apply,apply,apply,apply]
  cases side <;> simp [left,right,show reverse ≠ delay by decide,
      show reverse ≠ pass by decide,show pass ≠ reverse by decide,show pass ≠ delay by decide,
      show delay ≠ reverse by decide,show delay ≠ pass by decide,show hold ≠ delay by decide,
      show hold ≠ reverse by decide,show hold ≠ pass by decide] <;> ring

theorem exposes (h : Rate q) {side : Bool} {z : Word} (k : witness p q side z)
    (s : Scheme) : price q ≤ loss h p s (ask q side z) := by
  obtain ⟨a,b,c⟩ := k
  unfold loss
  rw [evaluate,evaluate,← sub_div]
  simp only [NoisyTrials.report,a,b,c]
  rw [le_div_iff₀ (mul_pos (by norm_num) (pos h))]
  have ident : price q * (4*scale q) = q*high q - mid q * mid q - high q * low q := by
    unfold price scale high low mid
    rcases le_total q ((1-q)^2) with i|i
    · rw [max_eq_right i,min_eq_left i]; ring
    · rw [max_eq_left i,min_eq_right i]; ring
  rw [ident]
  linarith only [restriction h s z side]

theorem sharp (h : Rate q) (k : tree p ∈ RecordCost.missing) :
    (∃ s, ∀ r, bounded r → loss h p s r ≤ price q) ∧
    ∃ side z, bounded (ask q side z) ∧ ∀ s, price q ≤ loss h p s (ask q side z) := by
  obtain ⟨i,t,b,rfl⟩ := RecordCost.casesOf k
  obtain ⟨s,e⟩ := (Replacement.exact h i t b).1
  exact ⟨⟨s,fun _ a => (upper h _ _ a).trans e.le⟩,
    ⟨i,_,allowed h _ _,exposes h (TurnRecord.violates q i t b)⟩⟩

#print axioms upper
#print axioms allowed
#print axioms exposes
#print axioms sharp

end
end LaterDecision
