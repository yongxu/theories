import PaidStep
import Information

/-!
A bounded-information experiment with changing feasible continuations.
The rule tested at horizon t can be a plan of actual future operations.
Different horizons test different extensions of one fixed prefix policy.
No independence of the records conditional on survival is used.
-/
namespace Correction
open Dao.Analysis.Probability Filter Topology
noncomputable section
open Classical

variable {I H R : Type} [Fintype H]

/-- Termination is recorded separately. Neither a correct nor an incorrect
decision is attributed to a party who did not reach the decision. -/
def mark (b : H → Prop) : Option H → ℝ
  | none => 0
  | some z => if b z then 1 else 0

def mass (p : FinDist (Option H)) (b : H → Prop) :=
  ∑ z, p.w z * mark b z

theorem massNonneg (p : FinDist (Option H)) (b : H → Prop) : 0 ≤ mass p b := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg (p.nonneg x)
  cases x with
  | none => simp [mark]
  | some z => by_cases h : b z <;> simp [mark, h]

/-- Change of measure on any event of living records, including events
defined by what can still be done after the record. -/
theorem transfer (p q : FinDist (Option H)) (ac : AbsCont p q) (b : H → Prop)
    (β : ℝ) (pos : 0 < β) :
    β * mass p b ≤ klDiv p q + (Real.exp β - 1) * mass q b := by
  have dv := donskerVaradhanBound q p (mark b) pos ac
  change mass p b ≤ (1 / β) * Real.log (partitionFn q (mark b) β) + _ at dv
  have z : partitionFn q (mark b) β = 1 + (Real.exp β - 1) * mass q b := by
    calc
      _ = ∑ x, (q.w x + (Real.exp β - 1) * (q.w x * mark b x)) := by
        apply Finset.sum_congr rfl
        intro x _
        cases x with
        | none => simp [mark]
        | some h =>
          by_cases hh : b h <;> simp [mark, hh]
          ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, q.sumEqOne]; rfl
  have logBound := Real.log_le_sub_one_of_pos (partitionFnPos q (mark b) β)
  have clear := mul_le_mul_of_nonneg_left dv pos.le
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_one_div_cancel pos.ne',
    one_mul, one_mul] at clear
  linarith

def Wrong (ok : I → H → R → Prop) (d : H → R) (i : I) (z : H) :=
  ¬ ok i z (d z)

variable [Fintype I]

theorem cover (p : FinDist (Option H)) (ok : I → H → R → Prop) (d : H → R) :
    mass p (Blocked ok) ≤ ∑ j, mass p (Wrong ok d j) := by
  unfold mass
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg _)
  cases x with
  | none => simp [mark]
  | some z =>
    have nn (j : I) (_ : j ∈ Finset.univ) : 0 ≤ mark (Wrong ok d j) (some z) := by
      by_cases h : Wrong ok d j z <;> simp [mark, h]
    by_cases h : Blocked ok z
    · have bad : ∃ j, Wrong ok d j z := by
        by_contra! good
        exact h ⟨d z, fun i => not_not.mp (good i)⟩
      obtain ⟨j, miss⟩ := bad
      have v := Finset.single_le_sum nn (Finset.mem_univ j)
      exact le_trans (by simp [mark, h, miss]) v
    · rw [mark, if_neg h]
      exact Finset.sum_nonneg nn

omit [Fintype I] in
/-- One rule suffices on every record without a conflict. Selecting it
can require choice, even though the number of worlds is finite. -/
theorem chooseCommon [Nonempty R] (ok : I → H → R → Prop) :
    ∃ d : H → R, ∀ (p : FinDist (Option H)) i,
      mass p (Wrong ok d i) ≤ mass p (Blocked ok) := by
  have point (z : H) : ∃ a, ¬Blocked ok z → ∀ i, ok i z a := by
    by_cases h : Blocked ok z
    · exact ⟨Classical.arbitrary R, fun n => absurd h n⟩
    · obtain ⟨a, ha⟩ := not_not.mp h
      exact ⟨a, fun _ => ha⟩
  choose d rule using point
  refine ⟨d, fun p i => Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg x)⟩
  cases x with
  | none => exact le_rfl
  | some z =>
    by_cases h : Blocked ok z
    · by_cases w : Wrong ok d i z <;> simp [mark, h, w]
    · simp [mark, h, Wrong, rule z h i]

namespace Experiment
variable {A : Type} {Z : ℕ → Type} [∀ n, Fintype (Z n)] {e : Experiment I A Z}
  {c : I → I → ℝ}

/-- A finite bound, in terms of the actual additional probability of
termination from i and the error under each alternative j. -/
theorem obstruction (cost : ∀ i j, e.Budget i j (c i j)) (i : I) (n : ℕ)
    (ok : I → Z n → R → Prop) (d : Z n → R) (β : ℝ) (pos : 0 < β) :
    β * mass (e.records i n) (Blocked ok) ≤
      ∑ j, (klDiv (e.initial i) (e.initial j) + c i j * (e.lost i n - e.lost i 0) +
        (Real.exp β - 1) * mass (e.records j n) (Wrong ok d j)) := by
  refine (mul_le_mul_of_nonneg_left (cover _ _ d) pos.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (cost i j).information n
  exact (transfer _ _ h.1 _ β pos).trans (add_le_add_left h.2 _)

omit [Fintype I] in
private theorem vanishes {i j : I} {k : ℝ} (cost : e.Budget i j k)
    (b : ∀ n, Z n → Prop)
    (small : Tendsto (fun n => mass (e.records j n) (b n)) atTop (𝓝 0)) :
    Tendsto (fun n => mass (e.records i n) (b n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun _ =>
    lt_of_lt_of_le ha (massNonneg ..)), ?_⟩
  intro a ha
  let K := klDiv (e.initial i) (e.initial j) + k
  have nn : 0 ≤ K := add_nonneg (klDivNonneg _ _ cost.initialAC) cost.nonneg
  let β := (K+1) / a
  have pos : 0 < β := div_pos (by linarith) ha
  have eq : β * a = K+1 := div_mul_cancel₀ _ ha.ne'
  have later := tendsto_order.mp (small.const_mul (Real.exp β - 1)) |>.2 1 (by simp)
  apply later.mono
  intro n hn
  have t := transfer _ _ (cost.information n).1 (b n) β pos
  have u : klDiv (e.records i n) (e.records j n) ≤ K := cost.uniform n
  apply (mul_lt_mul_iff_right₀ pos).mp
  rw [eq]
  linarith

/-- Exact criterion for the chosen experiment. The feasible menus may
depend on the full history, the date and the world. The directional
bounds are required for all ordered pairs. No rate of survival is
claimed. To read the result conditionally, require survival bounded
away from zero separately in every world. -/
theorem possibleIff {D : ℕ → Type} [∀ n, Nonempty (D n)]
    (cost : ∀ i j, e.Budget i j (c i j)) (ok : ∀ n, I → Z n → D n → Prop) :
    (∃ d : ∀ n, Z n → D n, ∀ i,
      Tendsto (fun n => mass (e.records i n) (Wrong (ok n) (d n) i)) atTop (𝓝 0)) ↔
    ∀ i, Tendsto (fun n => mass (e.records i n) (Blocked (ok n))) atTop (𝓝 0) := by
  constructor
  · rintro ⟨d, won⟩ i
    have small (j : I) := vanishes (cost i j)
      (fun n => Wrong (ok n) (d n) j) (won j)
    refine squeeze_zero (fun _ => massNonneg ..)
      (fun n => cover (e.records i n) (ok n) (d n)) ?_
    simpa using tendsto_finsetSum Finset.univ (fun j _ => small j)
  · intro small
    choose d good using fun n => chooseCommon (ok n)
    exact ⟨d, fun i => squeeze_zero (fun _ => massNonneg ..)
      (fun n => good n _ i) (small i)⟩

end Experiment
end

#print axioms massNonneg
#print axioms transfer
#print axioms cover
#print axioms chooseCommon
#print axioms Experiment.obstruction
#print axioms Experiment.possibleIff

end Correction
