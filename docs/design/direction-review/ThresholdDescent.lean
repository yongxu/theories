import Dao.Core.LocalRegeneration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Two-step descent for synchronous integer thresholds

Symmetry and the integer margin of the threshold suffice for descent.
The four-neighbour line supplies the numerical energy bounds. A finite
window records the actual states, without changing the dynamics at its ends.
-/

namespace ThresholdDescent

open Dao.Core.LocalRegeneration

section Network

variable {α : Type*} (w : Finset α) (K : α → α → Int) (θ : α → Int)

def bit (b : Bool) : Int := if b then 1 else 0

def votes (b : α → Bool) (i : α) : Int :=
  ∑ j ∈ w, K i j * bit (b j)

def interaction (a b : α → Bool) : Int :=
  ∑ i ∈ w, bit (a i) * votes w K b i

def charge (a : α → Bool) : Int :=
  ∑ i ∈ w, bit (a i) * (2 * θ i - 1)

def energy (a b : α → Bool) : Int :=
  charge w θ a + charge w θ b - 2 * interaction w K a b

theorem interactionSymm (sym : ∀ i j, K i j = K j i) (a b : α → Bool) :
    interaction w K a b = interaction w K b a := by
  simp only [interaction, votes, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [sym i j]
  cases a i <;> cases b j <;> simp [bit]

/-- Losing one unit of energy for each changed bit needs no positive-weight
assumption. The integer threshold makes each pointwise minimizer unique. -/
theorem descent (sym : ∀ i j, K i j = K j i) (a b c : α → Bool)
    (next : ∀ i ∈ w, c i = true ↔ θ i ≤ votes w K b i) :
    (∑ i ∈ w, if c i = a i then (0 : Int) else 1) ≤
      energy w K θ a b - energy w K θ b c := by
  have localSum :
      (∑ i ∈ w, if c i = a i then (0 : Int) else 1) ≤
        (charge w θ a - 2 * interaction w K a b) -
        (charge w θ c - 2 * interaction w K c b) := by
    simp only [charge, interaction, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := next i hi
    cases ha : a i <;> cases hc : c i <;> simp [bit, hc] at h ⊢ <;> omega
  unfold energy
  rw [interactionSymm w K sym b c]
  omega

end Network

def four (i j : Int) : Int :=
  (if i - 2 = j then 1 else 0) + (if i - 1 = j then 1 else 0) +
  (if i + 1 = j then 1 else 0) + (if i + 2 = j then 1 else 0)

theorem fourSymm (i j : Int) : four i j = four j i := by
  unfold four
  simp only [show i - 2 = j ↔ j + 2 = i by omega, show i - 1 = j ↔ j + 1 = i by omega,
    show i + 1 = j ↔ j - 1 = i by omega, show i + 2 = j ↔ j - 2 = i by omega]
  omega

variable (w : Finset Int)

def Inside (s : State) : Prop := ∀ i, s i = true → i ∈ w

theorem fourVotes (s : State) (hs : Inside w s) (i : Int) :
    votes w four s i = bit (s (i - 2)) + bit (s (i - 1)) +
      bit (s (i + 1)) + bit (s (i + 2)) := by
  have pick (k : Int) : (∑ j ∈ w, if k = j then bit (s j) else 0) = bit (s k) := by
    rw [Finset.sum_ite_eq]
    by_cases hk : k ∈ w
    · rw [if_pos hk]
    · have dark : s k = false := Bool.eq_false_iff.mpr fun h => hk (hs k h)
      rw [if_neg hk, dark]
      rfl
  simp only [votes, four, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, pick]

theorem fourStep (s : State) (hs : Inside w s) (i : Int) :
    step s i = true ↔ 2 ≤ votes w four s i := by
  rw [fourVotes w s hs]
  unfold step
  cases s (i - 2) <;> cases s (i - 1) <;> cases s (i + 1) <;> cases s (i + 2) <;> decide

abbrev lineEnergy := energy w four (fun _ => 2)

private theorem halfBounds (a b : State) (hb : Inside w b) :
    -(w.card : Int) ≤ charge w (fun _ => 2) a - interaction w four a b ∧
    charge w (fun _ => 2) a - interaction w four a b ≤ 3 * (w.card : Int) := by
  have low (v : Bool) : 0 ≤ bit v := by cases v <;> decide
  have high (v : Bool) : bit v ≤ 1 := by cases v <;> decide
  have bounds (i : Int) :
      let d := bit (a i) * (2 * 2 - 1) - bit (a i) * votes w four b i
      (-1 ≤ d ∧ d ≤ 3) := by
    have lim (j : Int) := And.intro (low (b j)) (high (b j))
    have := lim (i - 2)
    have h1 := lim (i - 1)
    have h2 := lim (i + 1)
    have h3 := lim (i + 2)
    rw [fourVotes w b hb]
    cases a i <;> simp only [bit, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul] at *
      <;> omega
  unfold charge interaction
  rw [← Finset.sum_sub_distrib]
  constructor
  · have h := Finset.sum_le_sum (s := w) fun i _ => (bounds i).1
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] using h
  · have h := Finset.sum_le_sum (s := w) fun i _ => (bounds i).2
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm (w.card : Int) 3] using h

theorem energyBounds (a b : State) (ha : Inside w a) (hb : Inside w b) :
    -2 * (w.card : Int) ≤ lineEnergy w a b ∧ lineEnergy w a b ≤ 6 * (w.card : Int) := by
  have ab := halfBounds w a b hb
  have ba := halfBounds w b a ha
  rw [interactionSymm w four fourSymm b a] at ba
  unfold lineEnergy energy
  omega

theorem strictDrop (a b : State) (ha : Inside w a) (hb : Inside w b)
    (hc : Inside w (step b)) (hne : ¬ Same (step b) a) :
    lineEnergy w b (step b) < lineEnergy w a b := by
  obtain ⟨i, hi⟩ := not_forall.mp hne
  have mem : i ∈ w := by
    cases h : step b i with
    | true => exact hc i h
    | false =>
      apply ha i
      cases ha' : a i with
      | false => exact (hi (h.trans ha'.symm)).elim
      | true => rfl
  have pos : (∑ j ∈ w, (0 : Int)) < ∑ j ∈ w, if step b j = a j then (0 : Int) else 1 := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, mem, ?_⟩
    · split <;> decide
    · rw [if_neg hi]
      decide
  rw [Finset.sum_const_zero] at pos
  exact sub_pos.mp (pos.trans_le
    (descent w four (fun _ => 2) fourSymm a b (step b) fun j _ => fourStep w b hb j))

/-- A bounded prefix already forces a repeated state on the whole line.
No wrapping, truncation or prescribed exterior update is used. -/
theorem boundedRepeat (s : State) (w : Finset Int)
    (h : ∀ t : Nat, t ≤ 8 * w.card + 2 → ∀ i, evolve s t i = true → i ∈ w) :
    ∃ t : Nat, t ≤ 8 * w.card ∧ Same (evolve s (t+2)) (evolve s t) := by
  by_contra none
  let E (t : Nat) := lineEnergy w (evolve s t) (evolve s (t+1))
  have drop (t : Nat) (ht : t ≤ 8 * w.card) : E (t+1) < E t := by
    exact strictDrop w (evolve s t) (evolve s (t+1)) (h t (by omega))
      (h (t+1) (by omega)) (h (t+2) (by omega)) (fun e => none ⟨t, ht, e⟩)
  have total (t : Nat) (ht : t ≤ 8 * w.card + 1) : E t + t ≤ E 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have := drop t (by omega)
      have prev := ih (by omega)
      omega
  have bounds (t : Nat) (ht : t ≤ 8 * w.card + 1) :
      -2 * (w.card : Int) ≤ E t ∧ E t ≤ 6 * (w.card : Int) :=
    energyBounds w _ _ (h t (by omega)) (h (t+1) (by omega))
  have top := (bounds 0 (by omega)).2
  have bottom := (bounds (8 * w.card + 1) (by omega)).1
  have loss := total (8 * w.card + 1) (by omega)
  omega

#print axioms descent
#print axioms energyBounds
#print axioms boundedRepeat

end ThresholdDescent
