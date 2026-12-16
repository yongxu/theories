import Dao.Core.LocalRegeneration
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repeated local departures from period two require sustained drive

The trace is completely arbitrary. A defect is a site at which the next
recorded state differs from the unforced four-neighbour step, regardless
of why. No assumptions on support, source of defects or independence.
We compare simultaneous changes two steps apart with defects one step
apart. The distance weight is relative to the site of interest.

Inspired by ThresholdDescent and the summable symmetric weights in
Tamuz & Tessler, arXiv:1307.4035, Theorem 1.5. No novelty claim.
-/

namespace DrivenLine
open Dao.Core.LocalRegeneration
noncomputable section

def mass (i : ℤ) : ℝ := (4/5 : ℝ)^i.natAbs
theorem pos (i : ℤ) : 0 < mass i := by unfold mass; positivity

theorem summ : Summable mass := by
  have h := summable_geometric_of_lt_one (r := (4/5 : ℝ)) (by norm_num) (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [mass] using h

theorem total : ∑' i, mass i = 9 := by
  have h := summable_geometric_of_lt_one (r := (4/5 : ℝ)) (by norm_num) (by norm_num)
  have e := tsum_geometric_of_lt_one (r := (4/5 : ℝ)) (by norm_num) (by norm_num)
  rw [← tsum_nat_add_neg_add_one summ]
  simp only [mass, Int.natAbs_neg, Int.natAbs_natCast, ← Int.natCast_succ, pow_succ]
  rw [h.tsum_add (h.mul_right _), h.tsum_mul_right, e]
  norm_num

/-- An edge has the same weight when viewed from either endpoint. -/
def edge (i d : ℤ) := 8 * min (mass i) (mass (i+d))

theorem edgeBounds (i d : ℤ) (hd : d.natAbs ≤ 2) :
    5 * mass i ≤ edge i d ∧ edge i d ≤ 8 * mass i := by
  have hi := pos i
  have h : mass i * (4/5 : ℝ)^2 ≤ mass (i+d) := by
    unfold mass
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((Int.natAbs_add_le i d).trans (by omega))
  unfold edge
  rcases le_total (mass i) (mass (i+d)) with a|a
  · rw [min_eq_left a]; constructor <;> linarith
  · rw [min_eq_right a]; constructor <;> linarith

def vote (b : State) (i d : ℤ) : ℝ := if b (i+d) then edge i d else 0
def score (b : State) (i : ℤ) :=
  vote b i (-2) + vote b i (-1) + vote b i 1 + vote b i 2

theorem scores (b : State) (i : ℤ) :
    0 ≤ score b i ∧ score b i ≤ 32 * mass i ∧
    (if step b i then 10 * mass i ≤ score b i else score b i ≤ 8 * mass i) := by
  have m := pos i
  have two := edgeBounds i (-2) (by decide)
  have one := edgeBounds i (-1) (by decide)
  have a := edgeBounds i 1 (by decide)
  have z := edgeBounds i 2 (by decide)
  simp only [score, vote, step, sub_eq_add_neg]
  cases b (i + -2) <;> cases b (i + -1) <;> cases b (i+1) <;> cases b (i+2) <;>
    norm_num [fire] <;> repeat' apply And.intro
  all_goals linarith

def term (a b : State) (d i : ℤ) : ℝ := if a i then vote b i d else 0

theorem termSum (a b : State) (d : ℤ) (hd : d.natAbs ≤ 2) :
    Summable (term a b d) := by
  have h (i : ℤ) : 0 ≤ term a b d i ∧ term a b d i ≤ 8 * mass i := by
    have r := edgeBounds i d hd
    have m := pos i
    unfold term vote
    split <;> try split
    all_goals constructor <;> linarith
  exact Summable.of_nonneg_of_le (fun i => (h i).1) (fun i => (h i).2) (summ.mul_left 8)

theorem flip (a b : State) (d : ℤ) :
    ∑' i, term a b d i = ∑' i, term b a (-d) i := by
  rw [← (Equiv.addRight d).tsum_eq (term b a (-d))]
  refine tsum_congr fun i => ?_
  simp only [Equiv.coe_addRight, term, vote, edge, add_neg_cancel_right]
  rw [min_comm]
  cases a i <;> cases b (i+d) <;> rfl

def price (a : State) (i : ℤ) : ℝ := if a i then 9 * mass i else 0
def link (a b : State) (i : ℤ) :=
  term a b (-2) i + term a b (-1) i + term a b 1 i + term a b 2 i
def cell (a b : State) (i : ℤ) := price a i + price b i - link a b i
def energy (a b : State) := ∑' i, cell a b i

theorem form (a b : State) (i : ℤ) :
    cell a b i = price b i + (if a i then 9 * mass i - score b i else 0) := by
  unfold cell price link term score
  cases a i <;> simp; ring

theorem pSum (a : State) : Summable (price a) := by
  apply Summable.of_nonneg_of_le _ _ (summ.mul_left 9)
  all_goals intro i; have m := pos i; unfold price; split <;> linarith

theorem lSum (a b : State) : Summable (link a b) :=
  (((termSum a b (-2) (by decide)).add (termSum a b (-1) (by decide))).add
    (termSum a b 1 (by decide))).add (termSum a b 2 (by decide))

theorem cSum (a b : State) : Summable (cell a b) :=
  ((pSum a).add (pSum b)).sub (lSum a b)

theorem expanded (a b : State) :
    energy a b = (∑' i, price a i) + (∑' i, price b i) -
    ((∑' i, term a b (-2) i) + (∑' i, term a b (-1) i) +
     (∑' i, term a b 1 i) + (∑' i, term a b 2 i)) := by
  have x := termSum a b (-2) (by decide)
  have y := termSum a b (-1) (by decide)
  have z := termSum a b 1 (by decide)
  have w := termSum a b 2 (by decide)
  unfold energy cell
  rw [((pSum a).add (pSum b)).tsum_sub (lSum a b), (pSum a).tsum_add (pSum b)]
  unfold link
  rw [((x.add y).add z).tsum_add w, (x.add y).tsum_add z, x.tsum_add y]

theorem symmetry (a b : State) : energy a b = energy b a := by
  rw [expanded, expanded, flip a b (-2), flip a b (-1), flip a b 1, flip a b 2]
  simp only [neg_neg]
  ring

theorem bounds (a b : State) : -207 ≤ energy a b ∧ energy a b ≤ 162 := by
  have h (i : ℤ) : -23 * mass i ≤ cell a b i ∧ cell a b i ≤ 18 * mass i := by
    have m := pos i
    obtain ⟨l,u,_⟩ := scores b i
    rw [form]
    unfold price
    cases a i <;> cases b i <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith
  have lo := (summ.mul_left (-23)).tsum_le_tsum (fun i => (h i).1) (cSum a b)
  have hi := (cSum a b).tsum_le_tsum (fun i => (h i).2) (summ.mul_left 18)
  rw [summ.tsum_mul_left, total] at lo hi
  unfold energy
  constructor <;> linarith

def diff (a c : State) (i : ℤ) : ℝ := if a i = c i then 0 else mass i
def change (a c : State) := ∑' i, diff a c i

theorem dSum (a c : State) : Summable (diff a c) := by
  apply Summable.of_nonneg_of_le _ _ summ
  all_goals intro i; have m := pos i; unfold diff; split <;> linarith

theorem localCost (a b c : State) (i : ℤ) :
    diff a c i ≤ cell a b i - cell c b i + 24 * diff (step b) c i := by
  have m := pos i
  obtain ⟨l,u,f⟩ := scores b i
  rw [form, form]
  unfold diff
  cases h : step b i <;> rw [h] at f <;>
    cases a i <;> cases c i <;> simp at f ⊢ <;> linarith

theorem cost (a b c : State) :
    change a c ≤ energy a b - energy b c + 24 * change (step b) c := by
  rw [symmetry b c]
  have s := (cSum a b).sub (cSum c b)
  have e := dSum (step b) c
  have h := (dSum a c).tsum_le_tsum (localCost a b c) (s.add (e.mul_left 24))
  rw [s.tsum_add (e.mul_left 24), (cSum a b).tsum_sub (cSum c b), e.tsum_mul_left] at h
  exact h

variable (x : ℕ → State)

/-- Compare t and t+2 for t = 0,...,n-1. The first two frames are free. -/
def drift (n : ℕ) := ∑ t ∈ Finset.range n, change (x t) (x (t+2))
def drive (n : ℕ) := ∑ t ∈ Finset.range n, change (step (x (t+1))) (x (t+2))

theorem balance (n : ℕ) :
    drift x n ≤ energy (x 0) (x 1) - energy (x n) (x (n+1)) + 24 * drive x n := by
  unfold drift drive
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith only [ih, cost (x n) (x (n+1)) (x (n+2))]

/-- Quantitative bound on the entire line, for any trace. -/
theorem budget (n : ℕ) : drift x n ≤ 369 + 24 * drive x n := by
  linarith only [balance x n, (bounds (x 0) (x 1)).2, (bounds (x n) (x (n+1))).1]

theorem single (a b : State) (i : ℤ) : diff a b i ≤ change a b := by
  apply (dSum a b).le_tsum
  intro j _
  unfold diff
  split
  · exact le_rfl
  · exact (pos j).le

theorem atOrigin (n : ℕ) :
    (∑ t ∈ Finset.range n, if x t 0 = x (t+2) 0 then (0 : ℝ) else 1)
      ≤ 369 + 24 * drive x n := by
  refine le_trans ?_ (budget x n)
  apply Finset.sum_le_sum
  intro t _
  simpa [diff, mass] using single (x t) (x (t+2)) 0

theorem monotoneDrift : Monotone (drift x) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold drift
  rw [Finset.sum_range_succ]
  apply le_add_of_nonneg_right
  exact tsum_nonneg fun i => by unfold diff; split; exact le_rfl; exact (pos i).le

/-- A fixed position settles to period dividing two when the total
distance-weighted defect is bounded, even with infinitely many defects.
The last change need not be uniformly early. -/
theorem eventual (h : ∃ B : ℝ, ∀ n, drive x n ≤ B) (i : ℤ) :
    ∃ N : ℕ, ∀ t ≥ N, x (t+2) i = x t i := by
  classical
  obtain ⟨B,hB⟩ := h
  by_contra bad
  push Not at bad
  have grow (k : ℕ) : ∃ t, (k : ℝ) * mass i ≤ drift x t := by
    induction k with
    | zero => exact ⟨0, by simp [drift]⟩
    | succ k ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨t,st,f⟩ := bad s
      have m := hs.trans (monotoneDrift x st)
      have d := single (x t) (x (t+2)) i
      rw [diff, if_neg (Ne.symm f)] at d
      refine ⟨t+1, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      unfold drift at m ⊢
      rw [Finset.sum_range_succ]
      exact add_le_add m d
  obtain ⟨k,hk⟩ := exists_nat_gt ((369 + 24 * B) / mass i)
  obtain ⟨t,ht⟩ := grow k
  have big := (div_lt_iff₀ (pos i)).mp hk
  linarith only [big,ht,budget x t,hB t]

theorem unforced (law : ∀ t, x (t+1) = step (x t)) (i : ℤ) :
    ∃ N : ℕ, ∀ t ≥ N, x (t+2) i = x t i := by
  apply eventual x _ i
  refine ⟨0, fun n => ?_⟩
  have e (t : ℕ) : change (step (x (t+1))) (x (t+2)) = 0 := by
    rw [law (t+1)]
    simp [change, diff]
  simp [drive, e]

/-- Any later reader of a fixed finite window, with no clock or extra
memory, eventually agrees with its own answer two steps earlier. -/
theorem finiteReader (h : ∃ B : ℝ, ∀ n, drive x n ≤ B)
    (W : Finset ℤ) {Y : Type*} (read : State → Y)
    (locality : ∀ a b : State, (∀ i ∈ W, a i = b i) → read a = read b) :
    ∃ N : ℕ, ∀ t ≥ N, read (x (t+2)) = read (x t) := by
  classical
  choose cutoff settled using eventual x h
  refine ⟨W.sup cutoff, fun t ht => locality _ _ ?_⟩
  intro i hi
  exact settled i t (le_trans (Finset.le_sup (f := cutoff) hi) ht)

/-- Counterexample to the converse. Holding one isolated light on
costs at least one unit per transition, yet nothing changes. -/
def pinned (_ : ℕ) : State := sites [0]

theorem noConverse (n : ℕ) :
    drift pinned n = 0 ∧ (n : ℝ) ≤ drive pinned n := by
  constructor
  · simp [drift, pinned, change, diff]
  · have one : (1 : ℝ) ≤ change (step (sites [0])) (sites [0]) := by
      have atZero : step (sites [0]) 0 ≠ sites [0] 0 := by decide
      have g := single (step (sites [0])) (sites [0]) 0
      rw [diff, if_neg atZero] at g
      simpa [mass] using g
    calc
      (n : ℝ) = ∑ _t ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ drive pinned n := Finset.sum_le_sum fun _ _ => one

#print axioms balance
#print axioms budget
#print axioms atOrigin
#print axioms eventual
#print axioms unforced
#print axioms finiteReader
#print axioms noConverse

end
end DrivenLine
