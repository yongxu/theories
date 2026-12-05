import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# WKST1 Module 2: Parity Halving, Relaxed Parity Halving, and the Locality Wall (`WKSTSeparation`)

**Phase-1 status: pure text, not yet compiled (no Lean run has touched this file).**

Watts–Kothari–Schaeffer–Tal (STOC 2019, arXiv:1906.08890) separate constant-depth quantum
circuits from `AC^0` through the Parity Halving Problem (`PHP`: on even-weight `x`, output `y`
with `|y| ≡ |x|/2 (mod 2)`) and its Relaxed version on a graph (`RPHP`: output `(y, d)` such that
some `z` with `z_u ⊕ z_w = d_e` on every edge has `|y| ≡ |x|/2 + ⟨z, x⟩ (mod 2)`). This module
proves, over Mathlib's `ℂ` and `ZMod 2`:

1. **Quantum exactness by complement pairing (`stateAmp_ne_zero_wins`):** for every set `C` of
   assignments closed under complement, the unnormalized amplitude of outcome `y` after
   `∑_{z ∈ C} |z⟩`, `S^{x_v}` on every vertex and `H^{⊗V}` vanishes unless some `z ∈ C` satisfies
   the relaxed relation. Instances: the cat state (`php_cat_exact`, with exact amplitude
   `php_cat_amp_eq` and Born normalization `php_cat_born_total`) and the poor man's cat state of any
   graph (`rphp_quantum_exact`).
2. **Separated-set bias wall (`slice_php_bias_bound`):** on every slice (inputs agreeing with `z`
   outside an alive set `A`), if no output reads two coordinates of `S ⊆ A`, then
   `|W - L| · (√2)^{|S|} ≤ 2^{|A|}`; the plain `n`-player game is the case `D j = {j}`.
3. **Greedy separated sets (`exists_separated_large`):** locality `ℓ` with `m` outputs gives
   `|A| ≤ 2 |S| (ℓ ⌊2 m ℓ / |A|⌋ + 1)`.
4. **Local (`NC^0`) ceiling (`php_local_success_le`):** success on the slice is at most
   `1/2 + 1/(√2)^{|S|}` for such an `S`.
5. **`RPHP → PHP` reduction (`rphp_reduction_correct`, `reduction_readsOnly`,
   `reduction_locality`) and `RPHP` local ceiling (`rphp_local_success_le`):** extra outputs
   `x_v ∧ d_e` along routing walks; locality grows by one and the output count by the total walk
   length, so low-diameter routing (the grid) keeps the ceiling nontrivial.
6. **Sharpness wall (`php_pair_gates_solve`):** `C(n,2)` locality-2 AND gates solve `PHP` exactly,
   so the output count `m` must enter the ceiling.

What is not proved here (Rule 2): the gate-level layout of the poor man's cat circuit on a 2D grid
(the amplitude `stateAmp` is the sum-over-paths formula for the stated gate sequence, checked by
statevector simulation in `experiments/quantum-ac0-lab/`), Born normalization for general graphs,
the comb-grid routing instance, and anything about `AC^0` (see `AC0SwitchingWall`).
-/

namespace QuantumAC0Advantage

open Complex Finset
open scoped BigOperators

noncomputable section

/-! ## 0. Weights, parities, and vectors -/

/-- Hamming weight of a Boolean vector. -/
def hw {ι : Type*} [Fintype ι] (x : ι → Bool) : ℕ :=
  (univ.filter fun i => x i = true).card

/-- Boolean indicator as a natural number. -/
def bv (b : Bool) : ℕ := if b then 1 else 0

/-- Boolean indicator in `ZMod 2`. -/
def zb (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Coordinatewise AND. -/
def andVec {ι : Type*} (x z : ι → Bool) : ι → Bool := fun i => x i && z i

/-- Coordinatewise complement. -/
def complVec {ι : Type*} (z : ι → Bool) : ι → Bool := fun i => !z i

/-- Parity Halving win predicate: `|y| ≡ |x| / 2 (mod 2)`. -/
abbrev PHPWins {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → Bool) (y : κ → Bool) : Prop :=
  hw y % 2 = (hw x / 2) % 2

theorem hw_eq_sum {ι : Type*} [Fintype ι] (x : ι → Bool) : hw x = ∑ i, bv (x i) := by
  unfold hw bv
  rw [Finset.card_filter]

theorem hw_cast_zmod {ι : Type*} [Fintype ι] (x : ι → Bool) :
    ((hw x : ℕ) : ZMod 2) = ∑ i, zb (x i) := by
  rw [hw_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bv zb
  cases x i <;> simp

theorem zb_xor (a b : Bool) : zb (xor a b) = zb a + zb b := by
  cases a <;> cases b <;> decide

theorem zb_and (a b : Bool) : zb (a && b) = zb a * zb b := by
  cases a <;> cases b <;> decide

theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

theorem hw_and_add_and_compl {ι : Type*} [Fintype ι] (x z : ι → Bool) :
    hw (andVec x z) + hw (andVec x (complVec z)) = hw x := by
  rw [hw_eq_sum, hw_eq_sum, hw_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold andVec complVec bv
  cases x i <;> cases z i <;> rfl

theorem neg_one_pow_hw {ι : Type*} [Fintype ι] (x : ι → Bool) :
    (-1 : ℂ) ^ hw x = ∏ i, (-1 : ℂ) ^ bv (x i) := by
  rw [Finset.prod_pow_eq_pow_sum, hw_eq_sum]

theorem I_pow_hw {ι : Type*} [Fintype ι] (x : ι → Bool) :
    I ^ hw x = ∏ i, I ^ bv (x i) := by
  rw [Finset.prod_pow_eq_pow_sum, hw_eq_sum]

/-! ## 1. Quantum exactness by complement pairing -/

/-- The phase identity behind complement pairing: if `a + a' = 2k`, `b + b' = h` and `k + a + h` is
odd, then `I^a (-1)^b + I^{a'} (-1)^{b'} = 0`. -/
theorem pair_phase_cancel (a a' b b' k h : ℕ) (hA : a + a' = 2 * k) (hB : b + b' = h)
    (hodd : (k + a + h) % 2 = 1) :
    I ^ a * (-1 : ℂ) ^ b + I ^ a' * (-1 : ℂ) ^ b' = 0 := by
  have h1 : I ^ a * I ^ a' = (-1 : ℂ) ^ k := by
    rw [← pow_add, hA, pow_mul, I_sq]
  have h2 : I ^ a * I ^ a = (-1 : ℂ) ^ a := by
    rw [← pow_add, ← two_mul, pow_mul, I_sq]
  have hm : (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hA' : I ^ a' = (-1 : ℂ) ^ k * (-1 : ℂ) ^ a * I ^ a := by
    linear_combination (I ^ a * (-1 : ℂ) ^ a) * h1 - (I ^ a' * (-1 : ℂ) ^ a) * h2 - I ^ a' * hm
  have hy : (-1 : ℂ) ^ b * (-1 : ℂ) ^ b' = (-1 : ℂ) ^ h := by
    rw [← pow_add, hB]
  have hb : (-1 : ℂ) ^ b * (-1 : ℂ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hB' : (-1 : ℂ) ^ b' = (-1 : ℂ) ^ b * (-1 : ℂ) ^ h := by
    linear_combination (-1 : ℂ) ^ b * hy - (-1 : ℂ) ^ b' * hb
  have hneg : (-1 : ℂ) ^ k * (-1 : ℂ) ^ a * (-1 : ℂ) ^ h = -1 := by
    rw [← pow_add, ← pow_add]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
  rw [hA', hB']
  linear_combination (I ^ a * (-1 : ℂ) ^ b) * hneg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unnormalized amplitude of outcome `y` after preparing `∑_{z ∈ C} |z⟩`, applying `S^{x_v}` on every
vertex and `H^{⊗V}`: `∑_{z ∈ C} I^{|x ∧ z|} (-1)^{|y ∧ z|}`. -/
def stateAmp (C : Finset (V → Bool)) (x y : V → Bool) : ℂ :=
  ∑ z ∈ C, I ^ hw (andVec x z) * (-1 : ℂ) ^ hw (andVec y z)

/-- Closure of a set of assignments under complement. -/
def ComplClosed (C : Finset (V → Bool)) : Prop :=
  ∀ z ∈ C, complVec z ∈ C

omit [DecidableEq V] in
/-- **Complement pairing (`stateAmp_ne_zero_wins`):** for complement-closed `C` and even `|x|`, a
nonzero amplitude at `y` forces some `z ∈ C` with `|y| ≡ |x|/2 + |x ∧ z| (mod 2)`. -/
theorem stateAmp_ne_zero_wins [Nonempty V] (C : Finset (V → Bool)) (hC : ComplClosed C)
    (x y : V → Bool) (hx : hw x % 2 = 0) (hne : stateAmp C x y ≠ 0) :
    ∃ z ∈ C, hw y % 2 = (hw x / 2 + hw (andVec x z)) % 2 := by
  by_contra hcon
  push Not at hcon
  apply hne
  unfold stateAmp
  refine Finset.sum_involution (fun z _ => complVec z) ?_ ?_ ?_ ?_
  · intro z hz
    have hk : hw x = 2 * (hw x / 2) := by omega
    have hodd : (hw x / 2 + hw (andVec x z) + hw y) % 2 = 1 := by
      have := hcon z hz
      omega
    exact pair_phase_cancel _ _ _ _ (hw x / 2) (hw y)
      ((hw_and_add_and_compl x z).trans hk) (hw_and_add_and_compl y z) hodd
  · intro z _ _ heq
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv := congrFun heq v
    unfold complVec at hv
    cases hzv : z v <;> simp [hzv] at hv
  · intro z hz
    exact hC z hz
  · intro z _
    funext v
    simp [complVec]

/-- The cat state `|0…0⟩ + |1…1⟩` as a set of assignments. -/
def catSet : Finset (V → Bool) := {fun _ => false, fun _ => true}

omit [DecidableEq V] in
theorem catSet_complClosed : ComplClosed (catSet : Finset (V → Bool)) := by
  intro z hz
  simp only [catSet, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl
  · right
    funext v
    simp [complVec]
  · left
    funext v
    simp [complVec]

omit [DecidableEq V] in
theorem hw_and_false (x : V → Bool) : hw (andVec x fun _ => false) = 0 := by
  unfold hw andVec
  simp

omit [Fintype V] [DecidableEq V] in
theorem andVec_true (x : V → Bool) : andVec x (fun _ => true) = x := by
  funext v
  simp [andVec]

omit [DecidableEq V] in
/-- **Cat-state PHP exactness (`php_cat_exact`):** every outcome with nonzero amplitude wins `PHP`. -/
theorem php_cat_exact [Nonempty V] (x y : V → Bool) (hx : hw x % 2 = 0)
    (hne : stateAmp catSet x y ≠ 0) : PHPWins x y := by
  obtain ⟨z, hz, hrel⟩ := stateAmp_ne_zero_wins catSet catSet_complClosed x y hx hne
  simp only [catSet, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · rw [hw_and_false, Nat.add_zero] at hrel
    exact hrel
  · rw [andVec_true] at hrel
    show hw y % 2 = (hw x / 2) % 2
    omega

omit [DecidableEq V] in
/-- **Exact cat-state amplitude (`php_cat_amp_eq`):** `1 + I^{|x|} (-1)^{|y|}`. -/
theorem php_cat_amp_eq [Nonempty V] (x y : V → Bool) :
    stateAmp catSet x y = 1 + I ^ hw x * (-1 : ℂ) ^ hw y := by
  have hne : (fun _ : V => false) ≠ (fun _ => true) := by
    intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    exact Bool.false_ne_true (congrFun h v)
  unfold stateAmp catSet
  rw [Finset.sum_pair hne, hw_and_false, hw_and_false, andVec_true, andVec_true]
  simp

/-- Signed count over a slice-free cube: `∑_y (-1)^{|y|} = 0` when `V` is nonempty. -/
theorem sum_neg_one_pow_hw [Nonempty V] : ∑ y : V → Bool, (-1 : ℂ) ^ hw y = 0 := by
  have hprod : ∏ _v : V, ∑ b ∈ (univ : Finset Bool), (-1 : ℂ) ^ bv b =
      ∑ y ∈ Fintype.piFinset (fun _ : V => (univ : Finset Bool)), ∏ v, (-1 : ℂ) ^ bv (y v) :=
    Finset.prod_univ_sum (fun _ => (univ : Finset Bool)) (fun _ b => (-1 : ℂ) ^ bv b)
  rw [Fintype.piFinset_univ] at hprod
  have hzero : ∑ b ∈ (univ : Finset Bool), (-1 : ℂ) ^ bv b = 0 := by
    simp [bv]
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [Finset.prod_eq_zero (Finset.mem_univ v) hzero] at hprod
  simp_rw [neg_one_pow_hw]
  exact hprod.symm

/-- Exactly half of all Boolean vectors have each parity. -/
theorem parity_count [Nonempty V] (r : ℕ) (hr : r < 2) :
    2 * ((univ : Finset (V → Bool)).filter fun y => hw y % 2 = r).card = 2 ^ Fintype.card V := by
  set Ev := ((univ : Finset (V → Bool)).filter fun y => hw y % 2 = 0).card with hEv
  set Od := ((univ : Finset (V → Bool)).filter fun y => ¬ hw y % 2 = 0).card with hOd
  have htot : Ev + Od = 2 ^ Fintype.card V := by
    rw [hEv, hOd, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool]
  have hsigned : ((Ev : ℂ) - (Od : ℂ)) = 0 := by
    rw [← sum_neg_one_pow_hw (V := V)]
    have : ∀ y : V → Bool, (-1 : ℂ) ^ hw y =
        (if hw y % 2 = 0 then (1 : ℂ) else 0) - (if ¬ hw y % 2 = 0 then (1 : ℂ) else 0) := by
      intro y
      rcases Nat.even_or_odd (hw y) with he | ho
      · rw [Even.neg_one_pow he, if_pos (Nat.even_iff.mp he), if_neg (by simp [Nat.even_iff.mp he])]
        ring
      · rw [Odd.neg_one_pow ho, if_neg (by rw [Nat.odd_iff.mp ho]; norm_num),
          if_pos (by rw [Nat.odd_iff.mp ho]; norm_num)]
        ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hEO : Ev = Od := by
    have : (Ev : ℂ) = (Od : ℂ) := by linear_combination hsigned
    exact_mod_cast this
  interval_cases r
  · rw [← hEv]; omega
  · have hfilt : ((univ : Finset (V → Bool)).filter fun y => hw y % 2 = 1) =
        ((univ : Finset (V → Bool)).filter fun y => ¬ hw y % 2 = 0) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, ← hOd]
    omega

/-- **Cat-state Born normalization (`php_cat_born_total`):** the squared amplitudes of winning
outcomes add up to the normalization `2^{|V|+1}` (so the Born probability of winning is `1`),
and every losing outcome has amplitude `0`. -/
theorem php_cat_born_total [Nonempty V] (x : V → Bool) (hx : hw x % 2 = 0) :
    (∑ y ∈ (univ : Finset (V → Bool)).filter (fun y => PHPWins x y),
        normSq (stateAmp catSet x y)) = 2 ^ (Fintype.card V + 1) ∧
      ∀ y, ¬ PHPWins x y → stateAmp catSet x y = 0 := by
  have hk : hw x = 2 * (hw x / 2) := by omega
  have hI : I ^ hw x = (-1 : ℂ) ^ (hw x / 2) := by
    rw [hk, pow_mul, I_sq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have hamp : ∀ y, stateAmp catSet x y = 1 + (-1 : ℂ) ^ (hw x / 2 + hw y) := by
    intro y
    rw [php_cat_amp_eq, hI, pow_add]
  refine ⟨?_, ?_⟩
  · have hwin : ∀ y ∈ (univ : Finset (V → Bool)).filter (fun y => PHPWins x y),
        normSq (stateAmp catSet x y) = 4 := by
      intro y hy
      have hy' : hw y % 2 = (hw x / 2) % 2 := (Finset.mem_filter.mp hy).2
      have heven : Even (hw x / 2 + hw y) := Nat.even_iff.mpr (by omega)
      rw [hamp, Even.neg_one_pow heven]
      norm_num [normSq_apply]
    rw [Finset.sum_congr rfl hwin, Finset.sum_const, nsmul_eq_mul]
    have hcount := parity_count (V := V) ((hw x / 2) % 2) (Nat.mod_lt _ (by norm_num))
    have hfilt : ((univ : Finset (V → Bool)).filter fun y => PHPWins x y) =
        ((univ : Finset (V → Bool)).filter fun y => hw y % 2 = (hw x / 2) % 2) := rfl
    rw [hfilt]
    have hc : (((univ : Finset (V → Bool)).filter fun y => hw y % 2 = (hw x / 2) % 2).card : ℝ) * 2 =
        2 ^ Fintype.card V := by
      exact_mod_cast (by rw [mul_comm]; exact hcount)
    rw [pow_succ]
    linarith
  · intro y hy
    have hodd : Odd (hw x / 2 + hw y) := Nat.odd_iff.mpr (by unfold PHPWins at hy; omega)
    rw [hamp, Odd.neg_one_pow hodd]
    ring

/-! ## 2. Relaxed Parity Halving on a graph (poor man's cat state) -/

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Assignments consistent with edge outcomes `d`: `z u ⊕ z w = d e` on every edge `e = (u, w)`. -/
def consistentSet (ends : E → V × V) (d : E → Bool) : Finset (V → Bool) :=
  univ.filter fun z => ∀ e, xor (z (ends e).1) (z (ends e).2) = d e

/-- Relaxed Parity Halving win predicate (WKST Problem 2). -/
abbrev RPHPWins (ends : E → V × V) (x : V → Bool) (d : E → Bool) (y : V → Bool) : Prop :=
  ∃ z ∈ consistentSet ends d, hw y % 2 = (hw x / 2 + hw (andVec x z)) % 2

omit [DecidableEq E] in
theorem consistentSet_complClosed (ends : E → V × V) (d : E → Bool) :
    ComplClosed (consistentSet ends d) := by
  intro z hz
  simp only [consistentSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  intro e
  rw [← hz e]
  unfold complVec
  cases z (ends e).1 <;> cases z (ends e).2 <;> rfl

omit [DecidableEq E] in
/-- **Poor man's cat exactness (`rphp_quantum_exact`):** after `|+⟩^V`, edge-parity measurement with
outcome `d` (post-measurement support `consistentSet ends d`), `S^{x_v}` and `H^{⊗V}`, every outcome
with nonzero amplitude wins `RPHP`, on every graph. -/
theorem rphp_quantum_exact [Nonempty V] (ends : E → V × V) (d : E → Bool) (x y : V → Bool)
    (hx : hw x % 2 = 0) (hne : stateAmp (consistentSet ends d) x y ≠ 0) :
    RPHPWins ends x d y :=
  stateAmp_ne_zero_wins _ (consistentSet_complClosed ends d) x y hx hne

/-! ## 3. Slices and the separated-set bias wall -/

/-- Output `j` of `F` reads only coordinates in `D j`, for inputs inside `T`. -/
def ReadsOnlyOn {ι : Type*} (F : (V → Bool) → ι → Bool) (D : ι → Finset V)
    (T : Finset (V → Bool)) : Prop :=
  ∀ j, ∀ x ∈ T, ∀ x' ∈ T, (∀ i ∈ D j, x i = x' i) → F x j = F x' j

/-- No output reads two distinct coordinates of `S`. -/
def Separated {ι : Type*} (D : ι → Finset V) (S : Finset V) : Prop :=
  ∀ j, ∀ a ∈ S, ∀ b ∈ S, a ∈ D j → b ∈ D j → a = b

/-- Slice: inputs agreeing with `z` outside the alive set `A`. -/
def slice (A : Finset V) (z : V → Bool) : Finset (V → Bool) :=
  Fintype.piFinset fun i => if i ∈ A then (univ : Finset Bool) else {z i}

theorem mem_slice {A : Finset V} {z x : V → Bool} : x ∈ slice A z ↔ ∀ i, i ∉ A → x i = z i := by
  unfold slice
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ A <;> simp [h]

theorem card_slice (A : Finset V) (z : V → Bool) : (slice A z).card = 2 ^ A.card := by
  unfold slice
  rw [Fintype.card_piFinset]
  have : ∀ i, ((if i ∈ A then (univ : Finset Bool) else {z i}).card) = if i ∈ A then 2 else 1 := by
    intro i
    by_cases h : i ∈ A <;> simp [h]
  simp_rw [this]
  rw [Fintype.prod_ite_mem, Finset.prod_const]

theorem slice_univ (z : V → Bool) : slice (univ : Finset V) z = univ := by
  ext x
  simp [mem_slice]

/-- Splitting a product by owners of a separated set. -/
theorem prod_split_by_owner {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*} [CommMonoid M]
    (D : ι → Finset V) (S : Finset V) (hsep : Separated D S) (g : ι → M) :
    ∏ j, g j = (∏ i ∈ S, ∏ j ∈ univ.filter (fun j => i ∈ D j), g j) *
      ∏ j ∈ univ.filter (fun j => ∀ i ∈ S, i ∉ D j), g j := by
  have hdisj : (S : Set V).PairwiseDisjoint fun i => univ.filter (fun j => i ∈ D j) := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun j hja hjb => hab ?_
    exact hsep j a ha b hb (Finset.mem_filter.mp hja).2 (Finset.mem_filter.mp hjb).2
  rw [← Finset.prod_biUnion hdisj, ← Finset.prod_union]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _
      by_cases h : ∃ i ∈ S, i ∈ D j
      · exact Or.inl h
      · push Not at h
        exact Or.inr h
    · intro _
      trivial
  · refine Finset.disjoint_left.mpr fun j hj hfree => ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hj hfree
    obtain ⟨i, hi, hij⟩ := hj
    exact hfree i hi hij

theorem norm_pm_add_I_pm (s t : ℂ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ‖s + I * t‖ = Real.sqrt 2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    rw [Complex.norm_eq_sqrt_sq_add_sq] <;> norm_num

theorem norm_neg_one_pow (k : ℕ) : ‖(-1 : ℂ) ^ k‖ = 1 := by
  rw [norm_pow, norm_neg, norm_one, one_pow]

theorem norm_I_pow (k : ℕ) : ‖I ^ k‖ = 1 := by
  rw [norm_pow, Complex.norm_I, one_pow]

/-- **Sub-slice phase product (`subslice_norm`):** on the sub-slice `slice S w ⊆ T`, if outputs read
only `D` on `T` and `S` is separated, then `∑ I^{|x|} (-1)^{|F x|}` has norm exactly `(√2)^{|S|}`. -/
theorem subslice_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (V → Bool) → ι → Bool)
    (D : ι → Finset V) (T : Finset (V → Bool)) (S : Finset V) (w : V → Bool)
    (hsub : slice S w ⊆ T) (hread : ReadsOnlyOn F D T) (hsep : Separated D S) :
    ‖∑ x ∈ slice S w, I ^ hw x * (-1 : ℂ) ^ hw (F x)‖ = Real.sqrt 2 ^ S.card := by
  -- per-owner signs and the free-output constant
  let σ : V → Bool → ℂ := fun i b =>
    ∏ j ∈ univ.filter (fun j => i ∈ D j), (-1 : ℂ) ^ bv (F (Function.update w i b) j)
  let cw : ℂ := ∏ j ∈ univ.filter (fun j => ∀ i ∈ S, i ∉ D j), (-1 : ℂ) ^ bv (F w j)
  let ψ : V → Bool → ℂ := fun i b => I ^ bv b * (if i ∈ S then σ i b else 1)
  have hw_mem : w ∈ slice S w := mem_slice.mpr fun _ _ => rfl
  have hupd_mem : ∀ i ∈ S, ∀ b, Function.update w i b ∈ slice S w := by
    intro i hi b
    refine mem_slice.mpr fun i' hi' => ?_
    have hne : i' ≠ i := fun h => hi' (h ▸ hi)
    rw [Function.update_of_ne hne]
  have hterm : ∀ x ∈ slice S w, I ^ hw x * (-1 : ℂ) ^ hw (F x) = cw * ∏ i, ψ i (x i) := by
    intro x hx
    have hxout := mem_slice.mp hx
    have howned : ∀ i ∈ S, ∀ j ∈ univ.filter (fun j => i ∈ D j),
        F x j = F (Function.update w i (x i)) j := by
      intro i hi j hj
      have hij := (Finset.mem_filter.mp hj).2
      refine hread j x (hsub hx) _ (hsub (hupd_mem i hi (x i))) fun i' hi' => ?_
      by_cases h : i' = i
      · subst h
        rw [Function.update_self]
      · have hi'S : i' ∉ S := fun hs => h (hsep j i' hs i hi hi' hij)
        rw [Function.update_of_ne h, hxout i' hi'S]
    have hfree : ∀ j ∈ univ.filter (fun j => ∀ i ∈ S, i ∉ D j), F x j = F w j := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      refine hread j x (hsub hx) w (hsub hw_mem) fun i' hi' => ?_
      have hi'S : i' ∉ S := fun hs => hj' i' hs hi'
      exact hxout i' hi'S
    rw [neg_one_pow_hw (F x), prod_split_by_owner D S hsep, I_pow_hw]
    have hS : ∏ i ∈ S, ∏ j ∈ univ.filter (fun j => i ∈ D j), (-1 : ℂ) ^ bv (F x j) =
        ∏ i, (if i ∈ S then σ i (x i) else 1) := by
      rw [Fintype.prod_ite_mem]
      refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j hj => ?_
      rw [howned i hi j hj]
    have hC : ∏ j ∈ univ.filter (fun j => ∀ i ∈ S, i ∉ D j), (-1 : ℂ) ^ bv (F x j) = cw :=
      Finset.prod_congr rfl fun j hj => by rw [hfree j hj]
    rw [hS, hC]
    simp only [ψ]
    rw [Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  unfold slice
  rw [← Finset.prod_univ_sum, norm_mul]
  have hcw : ‖cw‖ = 1 := by
    simp only [cw]
    rw [Complex.norm_prod]
    exact Finset.prod_eq_one fun j _ => norm_neg_one_pow _
  have hσ : ∀ i b, σ i b = 1 ∨ σ i b = -1 := by
    intro i b
    simp only [σ]
    rw [Finset.prod_pow_eq_pow_sum]
    exact neg_one_pow_eq_or ℂ _
  have hfactor : ∀ i, ‖∑ b ∈ (if i ∈ S then (univ : Finset Bool) else {w i}), ψ i b‖ =
      if i ∈ S then Real.sqrt 2 else 1 := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi, Fintype.sum_bool]
      have ht : ψ i true = I * σ i true := by
        show I ^ bv true * (if i ∈ S then σ i true else 1) = I * σ i true
        rw [if_pos hi]
        show I ^ 1 * σ i true = I * σ i true
        rw [pow_one]
      have hf : ψ i false = σ i false := by
        show I ^ bv false * (if i ∈ S then σ i false else 1) = σ i false
        rw [if_pos hi]
        show I ^ 0 * σ i false = σ i false
        rw [pow_zero, one_mul]
      rw [ht, hf, add_comm]
      exact norm_pm_add_I_pm _ _ (hσ i false) (hσ i true)
    · rw [if_neg hi, if_neg hi, Finset.sum_singleton]
      simp only [ψ, if_neg hi, mul_one]
      exact norm_I_pow _
  rw [hcw, one_mul, Complex.norm_prod]
  simp_rw [hfactor]
  rw [Fintype.prod_ite_mem, Finset.prod_const]

/-- **Separated-set bias wall on a slice (`slice_signal_norm_le`):** `‖∑_{x ∈ slice A z} I^{|x|}(-1)^{|F x|}‖ · (√2)^{|S|} ≤ 2^{|A|}`. -/
theorem slice_signal_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (V → Bool) → ι → Bool)
    (D : ι → Finset V) (A : Finset V) (z : V → Bool) (S : Finset V) (hSA : S ⊆ A)
    (hread : ReadsOnlyOn F D (slice A z)) (hsep : Separated D S) :
    ‖∑ x ∈ slice A z, I ^ hw x * (-1 : ℂ) ^ hw (F x)‖ * Real.sqrt 2 ^ S.card ≤ 2 ^ A.card := by
  let proj : (V → Bool) → (V → Bool) := fun x i => if i ∈ S then false else x i
  let W := (slice A z).image proj
  have hmaps : ∀ x ∈ slice A z, proj x ∈ W := fun x hx => Finset.mem_image_of_mem proj hx
  have hfiber : ∀ w ∈ W, (slice A z).filter (fun x => proj x = w) = slice S w := by
    intro w hw
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hw
    ext x
    simp only [Finset.mem_filter, mem_slice]
    constructor
    · rintro ⟨_, hpx⟩ i hi
      have := congrFun hpx i
      simp only [proj, if_neg hi] at this
      simp only [proj, if_neg hi]
      exact this
    · intro hx
      refine ⟨fun i hiA => ?_, ?_⟩
      · have hiS : i ∉ S := fun h => hiA (hSA h)
        rw [hx i hiS]
        simp only [proj, if_neg hiS]
        exact (mem_slice.mp hx₀) i hiA
      · funext i
        by_cases hiS : i ∈ S
        · simp only [proj, if_pos hiS]
        · simp only [proj, if_neg hiS]
          rw [hx i hiS]
          simp only [proj, if_neg hiS]
  have hsubW : ∀ w ∈ W, slice S w ⊆ slice A z := by
    intro w hw
    rw [← hfiber w hw]
    exact Finset.filter_subset _ _
  have hsplit := Finset.sum_fiberwise_of_maps_to hmaps
    (fun x => I ^ hw x * (-1 : ℂ) ^ hw (F x))
  have hcount : W.card * 2 ^ S.card = 2 ^ A.card := by
    rw [← card_slice A z, Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.sum_congr rfl fun w hw => by rw [hfiber w hw, card_slice]]
    rw [Finset.sum_const, smul_eq_mul]
  have hnorm : ‖∑ x ∈ slice A z, I ^ hw x * (-1 : ℂ) ^ hw (F x)‖ ≤
      (W.card : ℝ) * Real.sqrt 2 ^ S.card := by
    rw [← hsplit]
    calc ‖∑ w ∈ W, ∑ x ∈ (slice A z).filter (fun x => proj x = w), I ^ hw x * (-1 : ℂ) ^ hw (F x)‖
        ≤ ∑ w ∈ W, ‖∑ x ∈ (slice A z).filter (fun x => proj x = w), I ^ hw x * (-1 : ℂ) ^ hw (F x)‖ :=
          norm_sum_le _ _
      _ = ∑ _w ∈ W, Real.sqrt 2 ^ S.card := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [hfiber w hw]
          exact subslice_norm F D (slice A z) S w (hsubW w hw) hread hsep
      _ = (W.card : ℝ) * Real.sqrt 2 ^ S.card := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsq : Real.sqrt 2 ^ S.card * Real.sqrt 2 ^ S.card = (2 : ℝ) ^ S.card := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have hpos : 0 ≤ Real.sqrt 2 ^ S.card := pow_nonneg (Real.sqrt_nonneg 2) _
  calc ‖∑ x ∈ slice A z, I ^ hw x * (-1 : ℂ) ^ hw (F x)‖ * Real.sqrt 2 ^ S.card
      ≤ (W.card : ℝ) * Real.sqrt 2 ^ S.card * Real.sqrt 2 ^ S.card :=
        mul_le_mul_of_nonneg_right hnorm hpos
    _ = (W.card : ℝ) * 2 ^ S.card := by rw [mul_assoc, hsq]
    _ = 2 ^ A.card := by exact_mod_cast hcount

/-- Wins of `F` on even-weight inputs of `T`. -/
def winCount {ι : Type*} [Fintype ι] (F : (V → Bool) → ι → Bool) (T : Finset (V → Bool)) : ℕ :=
  (T.filter fun x => hw x % 2 = 0 ∧ PHPWins x (F x)).card

/-- Losses of `F` on even-weight inputs of `T`. -/
def loseCount {ι : Type*} [Fintype ι] (F : (V → Bool) → ι → Bool) (T : Finset (V → Bool)) : ℕ :=
  (T.filter fun x => hw x % 2 = 0 ∧ ¬ PHPWins x (F x)).card

omit [DecidableEq V] in
/-- The real part of `I^{|x|} (-1)^{|y|}` is `±1` on even `|x|` (win / loss) and `0` on odd `|x|`. -/
theorem php_signal_re {ι : Type*} [Fintype ι] (x : V → Bool) (y : ι → Bool) :
    (I ^ hw x * (-1 : ℂ) ^ hw y).re =
      (if hw x % 2 = 0 ∧ PHPWins x y then 1 else 0) -
        (if hw x % 2 = 0 ∧ ¬ PHPWins x y then 1 else 0) := by
  rcases Nat.even_or_odd (hw x) with he | ho
  · have hx0 : hw x % 2 = 0 := Nat.even_iff.mp he
    have hk : hw x = 2 * (hw x / 2) := by omega
    have hI : I ^ hw x = (-1 : ℂ) ^ (hw x / 2) := by
      rw [hk, pow_mul, I_sq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [hI, ← pow_add]
    by_cases hwin : PHPWins x y
    · have heven : Even (hw x / 2 + hw y) := Nat.even_iff.mpr (by unfold PHPWins at hwin; omega)
      rw [Even.neg_one_pow heven, if_pos ⟨hx0, hwin⟩, if_neg (fun h => h.2 hwin)]
      simp
    · have hodd : Odd (hw x / 2 + hw y) := Nat.odd_iff.mpr (by unfold PHPWins at hwin; omega)
      rw [Odd.neg_one_pow hodd, if_neg (fun h => hwin h.2), if_pos ⟨hx0, hwin⟩]
      simp
  · have hx1 : hw x % 2 = 1 := Nat.odd_iff.mp ho
    have hk : hw x = 2 * (hw x / 2) + 1 := by omega
    have hI : I ^ hw x = (-1 : ℂ) ^ (hw x / 2) * I := by
      conv_lhs => rw [hk]
      rw [pow_succ, pow_mul, I_sq]
    rw [hI, if_neg (by omega), if_neg (by omega)]
    rcases neg_one_pow_eq_or ℂ (hw x / 2) with h1 | h1 <;>
      rcases neg_one_pow_eq_or ℂ (hw y) with h2 | h2 <;> rw [h1, h2] <;> simp

/-- **Bias wall (`slice_php_bias_bound`):** `|W - L| · (√2)^{|S|} ≤ 2^{|A|}` on every slice. -/
theorem slice_php_bias_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (V → Bool) → ι → Bool)
    (D : ι → Finset V) (A : Finset V) (z : V → Bool) (S : Finset V) (hSA : S ⊆ A)
    (hread : ReadsOnlyOn F D (slice A z)) (hsep : Separated D S) :
    |(winCount F (slice A z) : ℝ) - (loseCount F (slice A z) : ℝ)| * Real.sqrt 2 ^ S.card ≤
      2 ^ A.card := by
  have hre : (winCount F (slice A z) : ℝ) - (loseCount F (slice A z) : ℝ) =
      (∑ x ∈ slice A z, I ^ hw x * (-1 : ℂ) ^ hw (F x)).re := by
    rw [Complex.re_sum]
    simp_rw [php_signal_re]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    rfl
  rw [hre]
  calc |(∑ x ∈ slice A z, I ^ hw x * (-1 : ℂ) ^ hw (F x)).re| * Real.sqrt 2 ^ S.card
      ≤ ‖∑ x ∈ slice A z, I ^ hw x * (-1 : ℂ) ^ hw (F x)‖ * Real.sqrt 2 ^ S.card :=
        mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg (Real.sqrt_nonneg 2) _)
    _ ≤ 2 ^ A.card := slice_signal_norm_le F D A z S hSA hread hsep

/-- Even-weight inputs of a slice with a nonempty alive set: exactly `2^{|A| - 1}`. -/
theorem slice_even_count (A : Finset V) (hA : A.Nonempty) (z : V → Bool) :
    2 * ((slice A z).filter fun x => hw x % 2 = 0).card = 2 ^ A.card := by
  set Ev := ((slice A z).filter fun x => hw x % 2 = 0).card with hEv
  set Od := ((slice A z).filter fun x => ¬ hw x % 2 = 0).card with hOd
  have htot : Ev + Od = 2 ^ A.card := by
    rw [hEv, hOd, Finset.card_filter_add_card_filter_not, card_slice]
  have hsigned : ∑ x ∈ slice A z, (-1 : ℂ) ^ hw x = 0 := by
    simp_rw [neg_one_pow_hw]
    unfold slice
    rw [← Finset.prod_univ_sum (fun i => if i ∈ A then (univ : Finset Bool) else {z i})
      (fun _ b => (-1 : ℂ) ^ bv b)]
    obtain ⟨a, ha⟩ := hA
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    show ∑ b ∈ (if a ∈ A then (univ : Finset Bool) else {z a}), (-1 : ℂ) ^ bv b = 0
    rw [if_pos ha]
    simp [bv]
  have hEO : (Ev : ℂ) - (Od : ℂ) = 0 := by
    rw [← hsigned]
    have : ∀ x : V → Bool, (-1 : ℂ) ^ hw x =
        (if hw x % 2 = 0 then (1 : ℂ) else 0) - (if ¬ hw x % 2 = 0 then (1 : ℂ) else 0) := by
      intro x
      rcases Nat.even_or_odd (hw x) with he | ho
      · rw [Even.neg_one_pow he, if_pos (Nat.even_iff.mp he), if_neg (by simp [Nat.even_iff.mp he])]
        ring
      · rw [Odd.neg_one_pow ho, if_neg (by rw [Nat.odd_iff.mp ho]; norm_num),
          if_pos (by rw [Nat.odd_iff.mp ho]; norm_num)]
        ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have : (Ev : ℂ) = (Od : ℂ) := by linear_combination hEO
  have hEq : Ev = Od := by exact_mod_cast this
  omega

omit [DecidableEq V] in
theorem win_add_lose {ι : Type*} [Fintype ι] (F : (V → Bool) → ι → Bool) (T : Finset (V → Bool)) :
    winCount F T + loseCount F T = (T.filter fun x => hw x % 2 = 0).card := by
  unfold winCount loseCount
  rw [← Finset.filter_filter, ← Finset.filter_filter]
  exact Finset.card_filter_add_card_filter_not _

/-- **Success ceiling on a slice (`slice_php_success_le`):** `W / 2^{|A|-1} ≤ 1/2 + 1/(√2)^{|S|}`. -/
theorem slice_php_success_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (V → Bool) → ι → Bool)
    (D : ι → Finset V) (A : Finset V) (hA : A.Nonempty) (z : V → Bool) (S : Finset V)
    (hSA : S ⊆ A) (hread : ReadsOnlyOn F D (slice A z)) (hsep : Separated D S) :
    (winCount F (slice A z) : ℝ) / 2 ^ (A.card - 1) ≤ 1 / 2 + 1 / Real.sqrt 2 ^ S.card := by
  have hbias := slice_php_bias_bound F D A z S hSA hread hsep
  have heven := slice_even_count A hA z
  have hsum := win_add_lose F (slice A z)
  have hcardA : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hM : (2 : ℝ) * 2 ^ (A.card - 1) = 2 ^ A.card := by
    rw [← pow_succ']
    congr 1
    omega
  have hWL : (winCount F (slice A z) : ℝ) + (loseCount F (slice A z) : ℝ) = 2 ^ (A.card - 1) := by
    have h1 : ((winCount F (slice A z) + loseCount F (slice A z) : ℕ) : ℝ) * 2 = 2 ^ A.card := by
      rw [hsum]
      exact_mod_cast (by rw [mul_comm]; exact heven)
    push_cast at h1
    linarith
  have hs : 0 < Real.sqrt 2 ^ S.card := pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
  have hMpos : (0 : ℝ) < 2 ^ (A.card - 1) := by positivity
  have hdiff : (winCount F (slice A z) : ℝ) - (loseCount F (slice A z) : ℝ) ≤
      2 ^ A.card / Real.sqrt 2 ^ S.card := by
    rw [le_div_iff₀ hs]
    exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hs.le) hbias
  rw [div_le_iff₀ hMpos]
  have hrhs : (1 / 2 + 1 / Real.sqrt 2 ^ S.card) * 2 ^ (A.card - 1) =
      2 ^ (A.card - 1) / 2 + 2 ^ A.card / (2 * Real.sqrt 2 ^ S.card) := by
    rw [← hM]
    field_simp
  rw [hrhs]
  have : 2 ^ A.card / (2 * Real.sqrt 2 ^ S.card) = (2 ^ A.card / Real.sqrt 2 ^ S.card) / 2 := by
    field_simp
  rw [this]
  linarith

/-! ## 4. Greedy separated sets from locality -/

omit [Fintype V] in
/-- Greedy independent set under a symmetric relation of bounded degree. -/
theorem greedy_independent (R : V → V → Prop) [DecidableRel R] (hsymm : ∀ a b, R a b → R b a)
    (Δ : ℕ) : ∀ U : Finset V, (∀ v ∈ U, (U.filter fun w => w ≠ v ∧ R v w).card ≤ Δ) →
      ∃ S ⊆ U, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ R a b) ∧ U.card ≤ S.card * (Δ + 1) := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hdeg
    rcases U.eq_empty_or_nonempty with hU | ⟨v, hv⟩
    · refine ⟨∅, Finset.empty_subset _, by simp, by simp [hU]⟩
    · let N := U.filter fun w => w ≠ v ∧ R v w
      let U' := (U.erase v) \ N
      have hU'sub : U' ⊆ U := fun w hw =>
        Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw).1
      have hvU' : v ∉ U' := fun h => by
        simp [U', Finset.mem_sdiff, Finset.mem_erase] at h
      have hssub : U' ⊂ U := Finset.ssubset_iff_subset_ne.mpr
        ⟨hU'sub, fun h => hvU' (h ▸ hv)⟩
      have hdeg' : ∀ w ∈ U', (U'.filter fun w' => w' ≠ w ∧ R w w').card ≤ Δ := fun w hw =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hU'sub)) (hdeg w (hU'sub hw))
      obtain ⟨S', hS'U', hind, hcard⟩ := ih U' hssub hdeg'
      have hvS' : v ∉ S' := fun h => hvU' (hS'U' h)
      refine ⟨insert v S', Finset.insert_subset hv (hS'U'.trans hU'sub), ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · intro hR
            obtain ⟨hbE, hbN⟩ := Finset.mem_sdiff.mp (hS'U' hb')
            exact hbN (Finset.mem_filter.mpr
              ⟨Finset.mem_of_mem_erase hbE, Finset.ne_of_mem_erase hbE, hR⟩)
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · intro hR
            obtain ⟨haE, haN⟩ := Finset.mem_sdiff.mp (hS'U' ha')
            exact haN (Finset.mem_filter.mpr
              ⟨Finset.mem_of_mem_erase haE, Finset.ne_of_mem_erase haE, hsymm _ _ hR⟩)
          · exact hind a ha' b hb' hab
      · have hcover : U ⊆ U' ∪ insert v N := by
          intro w hw
          by_cases hwv : w = v
          · exact Finset.mem_union_right _ (hwv ▸ Finset.mem_insert_self v N)
          · by_cases hwN : w ∈ N
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hwN)
            · exact Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwv, hw⟩, hwN⟩)
        have h1 := Finset.card_le_card hcover
        have h2 := Finset.card_union_le U' (insert v N)
        have h3 := Finset.card_insert_le v N
        have h4 : N.card ≤ Δ := hdeg v hv
        rw [Finset.card_insert_of_notMem hvS']
        nlinarith

/-- **Greedy separated set (`exists_separated_large`, WKST Prop. 9):** if every output reads at most
`ℓ` coordinates, every nonempty alive set `A` contains a separated `S` with
`|A| ≤ 2 |S| (ℓ ⌊2 m ℓ / |A|⌋ + 1)`, `m` the number of outputs. -/
theorem exists_separated_large {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → Finset V) (ℓ : ℕ)
    (hℓ : ∀ j, (D j).card ≤ ℓ) (A : Finset V) (hA : A.Nonempty) :
    ∃ S ⊆ A, Separated D S ∧
      A.card ≤ 2 * S.card * (ℓ * (2 * Fintype.card ι * ℓ / A.card) + 1) := by
  set n := A.card with hn
  set m := Fintype.card ι with hm
  have hnpos : 0 < n := Finset.card_pos.mpr hA
  let r : V → ℕ := fun i => (univ.filter fun j => i ∈ D j).card
  have hsum : ∑ i ∈ A, r i ≤ m * ℓ := by
    calc ∑ i ∈ A, r i ≤ ∑ i, r i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => Nat.zero_le _
      _ = ∑ j, (D j).card := by
          simp only [r, Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ∑ _j : ι, ℓ := Finset.sum_le_sum fun j _ => hℓ j
      _ = m * ℓ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let U := A.filter fun i => n * r i ≤ 2 * m * ℓ
  let B := A.filter fun i => ¬ n * r i ≤ 2 * m * ℓ
  have hUB : U.card + B.card = n := Finset.card_filter_add_card_filter_not _
  have hBsum : B.card * (2 * m * ℓ + 1) ≤ n * (m * ℓ) := by
    calc B.card * (2 * m * ℓ + 1) = ∑ _i ∈ B, (2 * m * ℓ + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ B, n * r i := Finset.sum_le_sum fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          omega
      _ ≤ ∑ i ∈ A, n * r i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ = n * ∑ i ∈ A, r i := by rw [Finset.mul_sum]
      _ ≤ n * (m * ℓ) := Nat.mul_le_mul_left _ hsum
  have hU : n ≤ 2 * U.card := by
    rcases Nat.eq_zero_or_pos (m * ℓ) with h0 | hpos
    · have : B.card = 0 := by
        have h' : B.card * (2 * m * ℓ + 1) ≤ 0 := by
          calc B.card * (2 * m * ℓ + 1) ≤ n * (m * ℓ) := hBsum
            _ = 0 := by rw [h0, Nat.mul_zero]
        have hmul : 2 * m * ℓ = 2 * (m * ℓ) := by ring
        rw [hmul, h0] at h'
        omega
      omega
    · have h2B : 2 * B.card * (m * ℓ) ≤ n * (m * ℓ) := by
        have hmul : B.card * (2 * m * ℓ + 1) = 2 * B.card * (m * ℓ) + B.card := by ring
        rw [hmul] at hBsum
        omega
      have := Nat.le_of_mul_le_mul_right h2B hpos
      omega
  let Δ := ℓ * (2 * m * ℓ / n)
  have hdeg : ∀ v ∈ U, (U.filter fun w => w ≠ v ∧ ∃ j, v ∈ D j ∧ w ∈ D j).card ≤ Δ := by
    intro v hv
    have hvr : r v ≤ 2 * m * ℓ / n := by
      rw [Nat.le_div_iff_mul_le hnpos]
      have := (Finset.mem_filter.mp hv).2
      linarith
    have hsubset : (U.filter fun w => w ≠ v ∧ ∃ j, v ∈ D j ∧ w ∈ D j) ⊆
        (univ.filter fun j => v ∈ D j).biUnion D := by
      intro w hw
      obtain ⟨j, hvj, hwj⟩ := (Finset.mem_filter.mp hw).2.2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩, hwj⟩
    calc (U.filter fun w => w ≠ v ∧ ∃ j, v ∈ D j ∧ w ∈ D j).card
        ≤ ((univ.filter fun j => v ∈ D j).biUnion D).card := Finset.card_le_card hsubset
      _ ≤ ∑ j ∈ univ.filter (fun j => v ∈ D j), (D j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ univ.filter (fun j => v ∈ D j), ℓ := Finset.sum_le_sum fun j _ => hℓ j
      _ = r v * ℓ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * m * ℓ / n) * ℓ := Nat.mul_le_mul_right _ hvr
      _ = Δ := by rw [Nat.mul_comm]
  obtain ⟨S, hSU, hind, hcard⟩ := greedy_independent (fun a b => ∃ j, a ∈ D j ∧ b ∈ D j)
    (fun a b ⟨j, ha, hb⟩ => ⟨j, hb, ha⟩) Δ U hdeg
  refine ⟨S, hSU.trans (Finset.filter_subset _ _), ?_, ?_⟩
  · intro j a ha b hb haj hbj
    by_contra hab
    exact hind a ha b hb hab ⟨j, haj, hbj⟩
  · calc n ≤ 2 * U.card := hU
      _ ≤ 2 * (S.card * (Δ + 1)) := Nat.mul_le_mul_left _ hcard
      _ = 2 * S.card * (ℓ * (2 * m * ℓ / n) + 1) := by ring

/-- **Local (`NC^0`) ceiling (`php_local_success_le`, WKST Thm. 10 on a slice):** if every output
reads at most `ℓ` coordinates on the slice, success is at most `1/2 + 1/(√2)^{|S|}` for a separated
`S ⊆ A` with `|A| ≤ 2 |S| (ℓ ⌊2 m ℓ / |A|⌋ + 1)`. -/
theorem php_local_success_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (V → Bool) → ι → Bool)
    (D : ι → Finset V) (ℓ : ℕ) (hℓ : ∀ j, (D j).card ≤ ℓ) (A : Finset V) (hA : A.Nonempty)
    (z : V → Bool) (hread : ReadsOnlyOn F D (slice A z)) :
    ∃ S ⊆ A, A.card ≤ 2 * S.card * (ℓ * (2 * Fintype.card ι * ℓ / A.card) + 1) ∧
      (winCount F (slice A z) : ℝ) / 2 ^ (A.card - 1) ≤ 1 / 2 + 1 / Real.sqrt 2 ^ S.card := by
  obtain ⟨S, hSA, hsep, hsize⟩ := exists_separated_large D ℓ hℓ A hA
  exact ⟨S, hSA, hsize, slice_php_success_le F D A hA z S hSA hread hsep⟩

/-! ## 5. The `RPHP → PHP` reduction and the `RPHP` local ceiling -/

/-- Walks in the graph `ends : E → V × V` (edges usable in either orientation). -/
inductive IsWalk (ends : E → V × V) : V → List E → V → Prop
  | nil (v : V) : IsWalk ends v [] v
  | cons {u w v : V} (e : E) (p : List E) (he : ends e = (u, w) ∨ ends e = (w, u))
      (hp : IsWalk ends w p v) : IsWalk ends u (e :: p) v

omit [DecidableEq E] in
/-- **Telescoping along walks (`walk_telescope`):** a consistent `z` changes along a walk by the
parity of the edge outcomes it crosses. -/
theorem walk_telescope (ends : E → V × V) (d : E → Bool) (z : V → Bool)
    (hz : z ∈ consistentSet ends d) :
    ∀ {u : V} {p : List E} {v : V}, IsWalk ends u p v →
      zb (z v) = zb (z u) + (p.map fun e => zb (d e)).sum
  | _, _, _, .nil _ => by simp
  | u, _, v, .cons (w := w) e p he hp => by
    have ih := walk_telescope ends d z hz hp
    have hedge := (Finset.mem_filter.mp hz).2 e
    have hed : zb (d e) = zb (z u) + zb (z w) := by
      rcases he with h | h
      · rw [h] at hedge
        rw [← hedge, zb_xor]
      · rw [h] at hedge
        rw [← hedge, zb_xor, add_comm]
    have hself := zmod_two_add_self (zb (z u))
    rw [List.map_cons, List.sum_cons]
    linear_combination ih - hed - hself

/-- Routing data: a root and a walk from the root to every vertex. -/
structure Routing (ends : E → V × V) where
  root : V
  path : V → List E
  walk : ∀ v, IsWalk ends root (path v) v

/-- Index of the reduction's extra outputs: one per (vertex, step of its routing walk). -/
abbrev ExtraIdx {ends : E → V × V} (R : Routing ends) : Type _ :=
  Σ v : V, Fin (R.path v).length

/-- Reduction output: `y_v`, and `x_v ∧ d_e` for each edge `e` on the walk to `v` (WKST Thm. 20). -/
def reductionOutput {ends : E → V × V} (R : Routing ends) (y x : V → Bool) (d : E → Bool) :
    V ⊕ ExtraIdx R → Bool
  | Sum.inl v => y v
  | Sum.inr ⟨v, k⟩ => x v && d ((R.path v)[k.1])

omit [DecidableEq E] in
/-- **Reduction correctness (`rphp_reduction_correct`):** every `RPHP` win becomes a `PHP` win of the
reduction output. -/
theorem rphp_reduction_correct {ends : E → V × V} (R : Routing ends) (x y : V → Bool) (d : E → Bool)
    (hx : hw x % 2 = 0) (hwin : RPHPWins ends x d y) :
    PHPWins x (reductionOutput R y x d) := by
  obtain ⟨z, hz, hrel⟩ := hwin
  unfold PHPWins
  rw [← ZMod.natCast_eq_natCast_iff'] at hrel ⊢
  have hx0 : ((hw x : ℕ) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff (hw x) 2).mpr (Nat.dvd_of_mod_eq_zero hx)
  -- hw of the reduction output splits into `y` and the extra AND outputs
  have hsplit : ((hw (reductionOutput R y x d) : ℕ) : ZMod 2) =
      ((hw y : ℕ) : ZMod 2) + ∑ v, ∑ k : Fin (R.path v).length, zb (x v) * zb (d ((R.path v)[k.1])) := by
    rw [hw_cast_zmod, Fintype.sum_sum_type, hw_cast_zmod, Fintype.sum_sigma]
    simp only [reductionOutput, zb_and]
  -- `|x ∧ z|` telescopes along the routing walks
  have hinner : ((hw (andVec x z) : ℕ) : ZMod 2) =
      ∑ v, ∑ k : Fin (R.path v).length, zb (x v) * zb (d ((R.path v)[k.1])) := by
    rw [hw_cast_zmod]
    have hstep : ∀ v, zb (andVec x z v) =
        zb (x v) * zb (z R.root) + ∑ k : Fin (R.path v).length, zb (x v) * zb (d ((R.path v)[k.1])) := by
      intro v
      rw [show andVec x z v = (x v && z v) from rfl, zb_and, walk_telescope ends d z hz (R.walk v), mul_add, ← Finset.mul_sum,
        Fin.sum_univ_fun_getElem (R.path v) (fun e => zb (d e))]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hw_cast_zmod, hx0, zero_mul, zero_add]
  -- hrel : |y| = |x|/2 + Σ, so |out| = |y| + Σ = |x|/2 + Σ + Σ = |x|/2 in `ZMod 2`
  rw [Nat.cast_add, hinner] at hrel
  rw [hsplit, hrel]
  have hself := zmod_two_add_self
    (∑ v, ∑ k : Fin (R.path v).length, zb (x v) * zb (d ((R.path v)[k.1])))
  linear_combination hself

/-- Read sets of the reduction outputs. -/
def reductionReads {ends : E → V × V} (R : Routing ends) (DY : V → Finset V) (DD : E → Finset V) :
    V ⊕ ExtraIdx R → Finset V
  | Sum.inl v => DY v
  | Sum.inr ⟨v, k⟩ => insert v (DD ((R.path v)[k.1]))

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem reduction_readsOnly {ends : E → V × V} (R : Routing ends) (Y : (V → Bool) → V → Bool)
    (Dd : (V → Bool) → E → Bool) (DY : V → Finset V) (DD : E → Finset V) (T : Finset (V → Bool))
    (hY : ReadsOnlyOn Y DY T) (hD : ReadsOnlyOn Dd DD T) :
    ReadsOnlyOn (fun x => reductionOutput R (Y x) x (Dd x)) (reductionReads R DY DD) T := by
  rintro (v | ⟨v, k⟩) x hx x' hx' hagree
  · exact hY v x hx x' hx' hagree
  · simp only [reductionOutput]
    simp only [reductionReads] at hagree
    rw [hagree v (Finset.mem_insert_self _ _),
      hD _ x hx x' hx' fun i hi => hagree i (Finset.mem_insert_of_mem hi)]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem reduction_locality {ends : E → V × V} (R : Routing ends) (DY : V → Finset V)
    (DD : E → Finset V) (ℓ : ℕ) (hY : ∀ v, (DY v).card ≤ ℓ) (hD : ∀ e, (DD e).card ≤ ℓ) :
    ∀ j, (reductionReads R DY DD j).card ≤ ℓ + 1 := by
  rintro (v | ⟨v, k⟩)
  · exact le_trans (hY v) (Nat.le_succ ℓ)
  · exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (hD _))

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem card_reduction_outputs {ends : E → V × V} (R : Routing ends) :
    Fintype.card (V ⊕ ExtraIdx R) = Fintype.card V + ∑ v, (R.path v).length := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp

/-- `RPHP` wins of a solver `(Y, Dd)` on even-weight inputs. -/
def rphpWinCount (ends : E → V × V) (Y : (V → Bool) → V → Bool) (Dd : (V → Bool) → E → Bool) : ℕ :=
  ((univ : Finset (V → Bool)).filter fun x => hw x % 2 = 0 ∧ RPHPWins ends x (Dd x) (Y x)).card

omit [DecidableEq E] in
/-- **`RPHP` local ceiling (`rphp_local_success_le`, WKST Thm. 20 for local solvers):** if `Y` and
`Dd` read at most `ℓ` coordinates per output, then for some separated `S` with
`|V| ≤ 2 |S| ((ℓ+1) ⌊2 m' (ℓ+1) / |V|⌋ + 1)`, `m' = |V| + ∑_v |walk v|`, the `RPHP` success is at most
`1/2 + 1/(√2)^{|S|}`. -/
theorem rphp_local_success_le [Nonempty V] {ends : E → V × V} (R : Routing ends)
    (Y : (V → Bool) → V → Bool) (Dd : (V → Bool) → E → Bool) (DY : V → Finset V)
    (DD : E → Finset V) (ℓ : ℕ) (hYr : ReadsOnlyOn Y DY univ) (hDr : ReadsOnlyOn Dd DD univ)
    (hY : ∀ v, (DY v).card ≤ ℓ) (hD : ∀ e, (DD e).card ≤ ℓ) :
    ∃ S : Finset V, Fintype.card V ≤ 2 * S.card *
        ((ℓ + 1) * (2 * (Fintype.card V + ∑ v, (R.path v).length) * (ℓ + 1) / Fintype.card V) + 1) ∧
      (rphpWinCount ends Y Dd : ℝ) / 2 ^ (Fintype.card V - 1) ≤ 1 / 2 + 1 / Real.sqrt 2 ^ S.card := by
  have hA : (univ : Finset V).Nonempty := Finset.univ_nonempty
  have hread := reduction_readsOnly R Y Dd DY DD univ hYr hDr
  rw [← slice_univ (fun _ => false)] at hread
  obtain ⟨S, _, hsize, hsucc⟩ := php_local_success_le (fun x => reductionOutput R (Y x) x (Dd x))
    (reductionReads R DY DD) (ℓ + 1) (reduction_locality R DY DD ℓ hY hD) univ hA (fun _ => false) hread
  rw [card_reduction_outputs, Finset.card_univ] at hsize
  rw [Finset.card_univ, slice_univ] at hsucc
  refine ⟨S, hsize, le_trans ?_ hsucc⟩
  have hle : rphpWinCount ends Y Dd ≤ winCount (fun x => reductionOutput R (Y x) x (Dd x)) univ := by
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨hx0, hwin⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, rphp_reduction_correct R x (Y x) (Dd x) hx0 hwin⟩
  have hpos : (0 : ℝ) < 2 ^ (Fintype.card V - 1) := by positivity
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hpos.le

/-! ## 6. Sharpness wall: quadratically many pair gates solve `PHP` exactly -/

/-- Pair-gate outputs, indexed by `2`-element subsets: `y_s = ⋀_{i ∈ s} x_i`. -/
def pairGates (x : V → Bool) : {s : Finset V // s.card = 2} → Bool :=
  fun s => decide (∀ i ∈ s.1, x i = true)

/-- **Sharpness (`php_pair_gates_solve`):** the `C(|V|, 2)` locality-`2` pair gates output a string
whose weight is `C(|x|, 2) ≡ |x|/2 (mod 2)` on even `|x|`, so they solve `PHP` with certainty;
any `PHP` ceiling must therefore depend on the number of outputs. -/
theorem php_pair_gates_solve (x : V → Bool) (hx : hw x % 2 = 0) : PHPWins x (pairGates x) := by
  let supp := (univ : Finset V).filter fun i => x i = true
  have hsupp : supp.card = hw x := rfl
  have hcount : hw (pairGates x) = (supp.powersetCard 2).card := by
    unfold hw
    refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      simp only [pairGates, decide_eq_true_eq] at hs'
      refine Finset.mem_powersetCard.mpr ⟨fun i hi => ?_, s.2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs' i hi⟩
    · intro s₁ _ s₂ _ h
      exact Subtype.ext h
    · intro t ht
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
      refine ⟨⟨t, hcard⟩, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [pairGates, decide_eq_true_eq]
      exact fun i hi => (Finset.mem_filter.mp (hsub hi)).2
  unfold PHPWins
  rw [hcount, Finset.card_powersetCard, hsupp, Nat.choose_two_right]
  obtain ⟨k, hk⟩ : ∃ k, hw x = 2 * k := ⟨hw x / 2, by omega⟩
  rw [hk]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp
  · have h1 : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
      rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [h1, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), Nat.mul_mod]
    have h2 : (2 * k - 1) % 2 = 1 := by omega
    rw [h2, Nat.mul_one, Nat.mod_mod]

end

end QuantumAC0Advantage
