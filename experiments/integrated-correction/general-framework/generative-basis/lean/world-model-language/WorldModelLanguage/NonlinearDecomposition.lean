import Init
import Becoming.Kernel.Modal
import WorldModelLanguage.NeuralToLanguage

/-!
# Nonlinear Decomposition (`X元` Parity-$k$ Break) & 3-Regime Discrete Grokking

AI-written zero-axiom (`import Init`, `Becoming.Kernel.Modal`, `WorldModelLanguage.NeuralToLanguage`;
`[]` axiom profile, `0` `sorry`) formalization answering `EX7_H3` across two parts:

1. **Part A — Parity-$k$ Nonlinear Entanglement Wall & $O(\log k)$ `X元` Decomposition:**
   - Signed Boolean encoding `sgn`, 3-bit parity `parity3`, and arbitrary-length `parityList`.
   - Exact integer Walsh-correlation annihilation for all affine (`affine_zero_corr_parity3`)
     and degree-$\le 2$ quadratic (`quadratic_zero_corr_parity3`) readouts over `Bool³`.
   - Complete impossibility of degree-$\le 2$ threshold separation
     (`quadratic_cannot_separate_parity3`) and direct reduction to
     `Becoming.Kernel.Modal.agree_refutes_closed_cert` (`parity3_degree2_refutes_closed_cert`).
   - Constructive 1-symbol `X元` intermediate code `z₁ = xor x₁ x₂` solving `parity3` in two
     degree-$\le 2$ steps (`intermediate_symbol_solves_parity3`, `xor_realized_by_quad`), and
     balanced binary `ParityTree` exactness (`parity_tree_exact`) with exponential leaf capacity
     bound `leafCount ≤ 2 ^ depth` (`parity_tree_leaf_bound`).
2. **Part B — Scaled-Integer 3-Regime Grokking Phase Transition:**
   - Discrete two-basin landscape `GrokkingLandscape` (`memState`, `genState`, `zeroState`)
     tracking `fitLoss`, `l2Norm`, `barrier`, `decay λ`, `stepSize η`, and `collapseThreshold`.
   - Sharp 3-regime theorem separation:
     - `subcritical_trapped_in_memorization` (`λ * (wMem - wGen) ≤ barrier`),
     - `supercritical_groks_to_generalizer` (`barrier < λ * (wMem - wGen)` and `λ < collapseThreshold`),
     - `over_decay_collapses_representation` (`collapseThreshold ≤ λ`),
     - `grokking_three_regime_sandwich` (explicit concrete inhabited witness of all 3 regimes).

Not proved and outside this module (Rule 2 limitations): continuous gradient-flow SDEs, real-valued
neural weight trajectories, empirical transformer grokking curves, and parity-$k$ circuit depth
lower bounds beyond degree-$\le 2$ Walsh polynomials and binary `ParityTree` decomposition.
-/

namespace WorldModelLanguage.NonlinearDecomposition

open WorldModelLanguage.MetaPolarity
open WorldModelLanguage.NeuralToLanguage

/-! ## Part 0: Zero-Axiom `Int` & `Nat` Helpers -/

theorem int_one_mul : ∀ a : Int, (1 : Int) * a = a
  | Int.ofNat n => by
    change Int.ofNat (1 * n) = Int.ofNat n
    rw [Nat.one_mul]
  | Int.negSucc k => by
    change Int.negOfNat (1 * (k + 1)) = Int.negSucc k
    rw [Nat.one_mul]
    rfl

theorem int_neg_one_mul (a : Int) : (-1 : Int) * a = -a := by
  rw [int_neg_mul, int_one_mul]

theorem int_zero_mul (a : Int) : (0 : Int) * a = 0 := by
  rw [int_mul_comm, int_mul_zero]

theorem int_mul_one (a : Int) : a * (1 : Int) = a := by
  rw [int_mul_comm, int_one_mul]

theorem int_nonneg_of_lt {a : Int} (h : 0 < a) : 0 ≤ a :=
  int_le_of_lt h

theorem int_one_le_of_pos {a : Int} (h : 0 < a) : (1 : Int) ≤ a := by
  change (0 : Int) + 1 ≤ a at h
  rw [int_zero_add] at h
  exact h

theorem int_nonneg_neg_of_le_zero {a : Int} (h : a ≤ 0) : 0 ≤ -a := by
  have t := int_neg_le_neg h
  rw [Int.neg_zero] at t
  exact t

theorem int_le_neg_one_of_pos {a : Int} (h : 0 < a) : -a ≤ -1 :=
  int_neg_le_neg (int_one_le_of_pos h)

theorem int_not_one_le_zero : ¬ ((1 : Int) ≤ 0) :=
  fun h => Bool.noConfusion (intBle_of_le h)

theorem int_le_zero_of_intBlt_false {a : Int} (h : intBlt 0 a = false) : a ≤ 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact int_le_refl 0
    | succ k =>
      have hPos : (0 : Int) < Int.ofNat (k + 1) :=
        intBle_to_le (rfl : intBle (0 + 1 : Int) (Int.ofNat (k + 1)) = true)
      have hTrue : intBlt 0 (Int.ofNat (k + 1)) = true := intBle_of_le hPos
      rw [hTrue] at h
      exact absurd h Bool.noConfusion
  | negSucc k =>
    exact intBle_to_le (rfl : intBle (Int.negSucc k) 0 = true)

theorem int_not_lt_of_le {a b : Int} (h : a ≤ b) : ¬ (b < a) := by
  intro hLt
  have hB : intBle a b = true := intBle_of_le h
  have hF : intBle a b = false := intBle_neg_of_lt hLt
  rw [hB] at hF
  exact Bool.noConfusion hF

theorem int_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have t := int_add_le_add ha hb
  rw [int_zero_add] at t
  exact t

theorem int_add_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have t := int_add_le_add ha hb
  rw [int_zero_add] at t
  exact t

theorem int_add_ge_one_left {a b : Int} (ha : (1 : Int) ≤ a) (hb : 0 ≤ b) : (1 : Int) ≤ a + b := by
  have t := int_add_le_add ha hb
  rw [int_add_zero] at t
  exact t

theorem int_add_ge_one_right {a b : Int} (ha : 0 ≤ a) (hb : (1 : Int) ≤ b) : (1 : Int) ≤ a + b := by
  have t := int_add_le_add ha hb
  rw [int_zero_add] at t
  exact t

theorem int_add_le_neg_one_left {a b : Int} (ha : a ≤ -1) (hb : b ≤ 0) : a + b ≤ -1 := by
  have t := int_add_le_add ha hb
  rw [int_add_zero] at t
  exact t

theorem int_add_le_neg_one_right {a b : Int} (ha : a ≤ 0) (hb : b ≤ -1) : a + b ≤ -1 := by
  have t := int_add_le_add ha hb
  rw [int_zero_add] at t
  exact t

theorem nat_pow2_mono : ∀ {d₁ d₂ : Nat}, d₁ ≤ d₂ → 2 ^ d₁ ≤ 2 ^ d₂
  | d₁, d₂, h => by
    induction h with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      have hStep : 2 ^ m ≤ 2 ^ (m + 1) := by
        change 2 ^ m ≤ 2 ^ m * 2
        have hMul : 2 ^ m * 1 ≤ 2 ^ m * 2 := Nat.mul_le_mul_left (2 ^ m) (Nat.le_succ 1)
        rw [Nat.mul_one] at hMul
        exact hMul
      exact Nat.le_trans ih hStep

theorem nat_pow2_succ (d : Nat) : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by
  change 2 ^ d + 2 ^ d = 2 ^ d * 2
  rw [Nat.mul_succ, Nat.mul_one]

theorem list_length_append {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => by
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [list_length_append xs ys, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

theorem nat_add_le_add_right_c {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
  | 0 => h
  | c + 1 => Nat.succ_le_succ (nat_add_le_add_right_c h c)

theorem nat_add_le_add_both {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := nat_add_le_add_right_c hab c
  have h2 : c + b ≤ d + b := nat_add_le_add_right_c hcd b
  rw [Nat.add_comm c b, Nat.add_comm d b] at h2
  exact Nat.le_trans h1 h2

def natMax (a b : Nat) : Nat :=
  cond (Nat.ble a b) b a

theorem natMax_le_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b with
  | true => exact nat_le_of_ble_eq_true a b h
  | false => exact Nat.le_refl a

theorem natMax_le_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    cases hAB : Nat.ble b a with
    | true => exact nat_le_of_ble_eq_true b a hAB
    | false =>
      have hNot : ¬ (a ≤ b) := fun hLe => by
        have hT := nat_ble_eq_true_of_le hLe
        rw [hT] at h
        exact Bool.noConfusion h
      have hNotBA : ¬ (b ≤ a) := fun hLe => by
        have hT := nat_ble_eq_true_of_le hLe
        rw [hT] at hAB
        exact Bool.noConfusion hAB
      exact absurd (Nat.le_total a b) (fun hTot => Or.elim hTot hNot hNotBA)

/-! ## Part A: Parity-$k$ Nonlinear Entanglement Wall & $O(\log k)$ `X元` Decomposition -/

/-- Signed Boolean value: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : Int :=
  cond b 1 (-1)

/-- Exhaustive total Boolean XOR (`[]` axioms, no wildcards). -/
def xorBool : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

theorem xorBool_assoc : ∀ a b c : Bool, xorBool (xorBool a b) c = xorBool a (xorBool b c) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> rfl

theorem xorBool_false_left : ∀ b : Bool, xorBool false b = b := by
  intro b; cases b <;> rfl

/-- Three-bit parity over `Bool × Bool × Bool`. -/
def parity3 (x : Bool × Bool × Bool) : Bool :=
  xorBool (xorBool x.1 x.2.1) x.2.2

/-- Arbitrary-length list parity (`parityList`). -/
def parityList : List Bool → Bool
  | [] => false
  | b :: bs => xorBool b (parityList bs)

theorem parityList_append (xs ys : List Bool) :
    parityList (xs ++ ys) = xorBool (parityList xs) (parityList ys) := by
  induction xs with
  | nil =>
    change parityList ys = xorBool false (parityList ys)
    exact (xorBool_false_left (parityList ys)).symm
  | cons b bs ih =>
    change xorBool b (parityList (bs ++ ys)) = xorBool (xorBool b (parityList bs)) (parityList ys)
    rw [ih, xorBool_assoc]

/-- Canonical 8-element enumeration of `Bool × Bool × Bool`. -/
def allBool3 : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true),
   (false, true, false),  (false, true, true),
   (true, false, false),  (true, false, true),
   (true, true, false),   (true, true, true)]

theorem mem_allBool3 (x : Bool × Bool × Bool) : x ∈ allBool3 := by
  cases x with
  | mk a bc =>
    cases bc with
    | mk b c =>
      cases a <;> cases b <;> cases c <;>
        first
        | exact List.Mem.head _
        | exact List.Mem.tail _ (List.Mem.head _)
        | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
        | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
        | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

/-- Finite `Int` summation over a list without `propext`. -/
def sumListInt {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumListInt f xs

theorem sumListInt_congr {α : Type} {f g : α → Int} (h : ∀ x, f x = g x) :
    ∀ xs : List α, sumListInt f xs = sumListInt g xs
  | [] => rfl
  | x :: xs => by
    change f x + sumListInt f xs = g x + sumListInt g xs
    rw [h x, sumListInt_congr h xs]

theorem sumListInt_add {α : Type} (f g : α → Int) :
    ∀ xs : List α, sumListInt (fun x => f x + g x) xs = sumListInt f xs + sumListInt g xs
  | [] => rfl
  | x :: xs => by
    change (f x + g x) + sumListInt (fun y => f y + g y) xs =
      (f x + sumListInt f xs) + (g x + sumListInt g xs)
    rw [sumListInt_add f g xs]
    rw [int_add_assoc (f x) (g x) (sumListInt f xs + sumListInt g xs)]
    rw [← int_add_assoc (g x) (sumListInt f xs) (sumListInt g xs)]
    rw [int_add_comm (g x) (sumListInt f xs)]
    rw [int_add_assoc (sumListInt f xs) (g x) (sumListInt g xs)]
    rw [← int_add_assoc (f x) (sumListInt f xs) (g x + sumListInt g xs)]

theorem sumListInt_mul_left {α : Type} (c : Int) (f : α → Int) :
    ∀ xs : List α, sumListInt (fun x => c * f x) xs = c * sumListInt f xs
  | [] => (int_mul_zero c).symm
  | x :: xs => by
    change c * f x + sumListInt (fun y => c * f y) xs = c * (f x + sumListInt f xs)
    rw [sumListInt_mul_left c f xs, int_mul_add]

theorem sumListInt_nonneg {α : Type} (f : α → Int) (hNN : ∀ x, 0 ≤ f x) :
    ∀ xs : List α, 0 ≤ sumListInt f xs
  | [] => int_le_refl 0
  | x :: xs => int_add_nonneg (hNN x) (sumListInt_nonneg f hNN xs)

theorem sumListInt_nonpos {α : Type} (f : α → Int) (hNP : ∀ x, f x ≤ 0) :
    ∀ xs : List α, sumListInt f xs ≤ 0
  | [] => int_le_refl 0
  | x :: xs => int_add_nonpos (hNP x) (sumListInt_nonpos f hNP xs)

theorem sumListInt_pos_of_mem {α : Type} (f : α → Int) (hNN : ∀ x, 0 ≤ f x) :
    ∀ {xs : List α} {w : α}, w ∈ xs → (1 : Int) ≤ f w → (1 : Int) ≤ sumListInt f xs
  | [], _, hMem, _ => absurd hMem (fun h => nomatch h)
  | x :: xs, _, hMem, hw => by
    cases hMem with
    | head _ => exact int_add_ge_one_left hw (sumListInt_nonneg f hNN xs)
    | tail _ hTail => exact int_add_ge_one_right (hNN x) (sumListInt_pos_of_mem f hNN hTail hw)

theorem sumListInt_neg_of_mem {α : Type} (f : α → Int) (hNP : ∀ x, f x ≤ 0) :
    ∀ {xs : List α} {w : α}, w ∈ xs → f w ≤ -1 → sumListInt f xs ≤ -1
  | [], _, hMem, _ => absurd hMem (fun h => nomatch h)
  | x :: xs, _, hMem, hw => by
    cases hMem with
    | head _ => exact int_add_le_neg_one_left hw (sumListInt_nonpos f hNP xs)
    | tail _ hTail => exact int_add_le_neg_one_right (hNP x) (sumListInt_neg_of_mem f hNP hTail hw)

/-- Sum over all 8 triples in `Bool × Bool × Bool`. -/
def sumBool3 (g : Bool × Bool × Bool → Int) : Int :=
  sumListInt g allBool3

/-- Degree-$\le 2$ polynomial coefficients over signed inputs `Bool × Bool × Bool`. -/
structure QuadCoeffs where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c12 : Int
  c13 : Int
  c23 : Int

def poly2 (C : QuadCoeffs) (x : Bool × Bool × Bool) : Int :=
  C.c0 + C.c1 * sgn x.1 + C.c2 * sgn x.2.1 + C.c3 * sgn x.2.2 +
    C.c12 * (sgn x.1 * sgn x.2.1) + C.c13 * (sgn x.1 * sgn x.2.2) +
    C.c23 * (sgn x.2.1 * sgn x.2.2)

def affinePoly (c0 c1 c2 c3 : Int) (x : Bool × Bool × Bool) : Int :=
  c0 + c1 * sgn x.1 + c2 * sgn x.2.1 + c3 * sgn x.2.2

theorem basis_zero_const : sumBool3 (fun x => sgn (parity3 x) * (1 : Int)) = 0 := rfl
theorem basis_zero_x1    : sumBool3 (fun x => sgn (parity3 x) * sgn x.1) = 0 := rfl
theorem basis_zero_x2    : sumBool3 (fun x => sgn (parity3 x) * sgn x.2.1) = 0 := rfl
theorem basis_zero_x3    : sumBool3 (fun x => sgn (parity3 x) * sgn x.2.2) = 0 := rfl
theorem basis_zero_x12   : sumBool3 (fun x => sgn (parity3 x) * (sgn x.1 * sgn x.2.1)) = 0 := rfl
theorem basis_zero_x13   : sumBool3 (fun x => sgn (parity3 x) * (sgn x.1 * sgn x.2.2)) = 0 := rfl
theorem basis_zero_x23   : sumBool3 (fun x => sgn (parity3 x) * (sgn x.2.1 * sgn x.2.2)) = 0 := rfl

theorem sumBool3_parity_scale (c : Int) (m : Bool × Bool × Bool → Int)
    (hm : sumBool3 (fun x => sgn (parity3 x) * m x) = 0) :
    sumBool3 (fun x => sgn (parity3 x) * (c * m x)) = 0 := by
  unfold sumBool3
  rw [sumListInt_congr (fun x => by
    rw [← int_mul_assoc, int_mul_comm (sgn (parity3 x)) c, int_mul_assoc]) allBool3]
  rw [sumListInt_mul_left]
  change c * sumBool3 (fun x => sgn (parity3 x) * m x) = 0
  rw [hm, int_mul_zero]

/-- **Degree-$\le 2$ zero Walsh correlation (`quadratic_zero_corr_parity3`):**
every degree-$\le 2$ polynomial `poly2 C` over `(Bool × Bool × Bool)` has exact zero
integer correlation with `sgn (parity3 x)`. -/
theorem quadratic_zero_corr_parity3 (C : QuadCoeffs) :
    sumBool3 (fun x => sgn (parity3 x) * poly2 C x) = 0 := by
  unfold sumBool3
  rw [sumListInt_congr (g := fun x =>
      sgn (parity3 x) * (C.c0 * 1) +
        sgn (parity3 x) * (C.c1 * sgn x.1) +
        sgn (parity3 x) * (C.c2 * sgn x.2.1) +
        sgn (parity3 x) * (C.c3 * sgn x.2.2) +
        sgn (parity3 x) * (C.c12 * (sgn x.1 * sgn x.2.1)) +
        sgn (parity3 x) * (C.c13 * (sgn x.1 * sgn x.2.2)) +
        sgn (parity3 x) * (C.c23 * (sgn x.2.1 * sgn x.2.2))) (fun x => by
    unfold poly2
    rw [int_mul_add, int_mul_add, int_mul_add, int_mul_add, int_mul_add, int_mul_add, int_mul_one C.c0]) allBool3]
  rw [sumListInt_add, sumListInt_add, sumListInt_add, sumListInt_add, sumListInt_add, sumListInt_add]
  change
    sumBool3 (fun x => sgn (parity3 x) * (C.c0 * 1)) +
      sumBool3 (fun x => sgn (parity3 x) * (C.c1 * sgn x.1)) +
      sumBool3 (fun x => sgn (parity3 x) * (C.c2 * sgn x.2.1)) +
      sumBool3 (fun x => sgn (parity3 x) * (C.c3 * sgn x.2.2)) +
      sumBool3 (fun x => sgn (parity3 x) * (C.c12 * (sgn x.1 * sgn x.2.1))) +
      sumBool3 (fun x => sgn (parity3 x) * (C.c13 * (sgn x.1 * sgn x.2.2))) +
      sumBool3 (fun x => sgn (parity3 x) * (C.c23 * (sgn x.2.1 * sgn x.2.2))) = 0
  rw [sumBool3_parity_scale C.c0 _ basis_zero_const,
      sumBool3_parity_scale C.c1 _ basis_zero_x1,
      sumBool3_parity_scale C.c2 _ basis_zero_x2,
      sumBool3_parity_scale C.c3 _ basis_zero_x3,
      sumBool3_parity_scale C.c12 _ basis_zero_x12,
      sumBool3_parity_scale C.c13 _ basis_zero_x13,
      sumBool3_parity_scale C.c23 _ basis_zero_x23]
  rfl

/-- **Affine zero Walsh correlation (`affine_zero_corr_parity3`):**
every affine linear readout `c₀ + c₁ sgn(x₁) + c₂ sgn(x₂) + c₃ sgn(x₃)` has exact zero
integer correlation with `parity3`. -/
theorem affine_zero_corr_parity3 (c0 c1 c2 c3 : Int) :
    sumBool3 (fun x => sgn (parity3 x) * affinePoly c0 c1 c2 c3 x) = 0 := by
  unfold sumBool3
  rw [sumListInt_congr (fun x => by
    change sgn (parity3 x) * affinePoly c0 c1 c2 c3 x =
      sgn (parity3 x) * poly2 ⟨c0, c1, c2, c3, 0, 0, 0⟩ x
    unfold affinePoly poly2
    rw [int_zero_mul, int_zero_mul, int_zero_mul, int_add_zero, int_add_zero, int_add_zero]) allBool3]
  exact quadratic_zero_corr_parity3 ⟨c0, c1, c2, c3, 0, 0, 0⟩

theorem sgn_parity_mul_nonneg_of_sep (f : Bool × Bool × Bool → Int)
    (hTrue : ∀ x, parity3 x = true → 0 < f x)
    (hFalse : ∀ x, parity3 x = false → f x ≤ 0) :
    ∀ x, 0 ≤ sgn (parity3 x) * f x := by
  intro x
  cases hP : parity3 x with
  | true =>
    change 0 ≤ (1 : Int) * f x
    rw [int_one_mul]
    exact int_nonneg_of_lt (hTrue x hP)
  | false =>
    change 0 ≤ (-1 : Int) * f x
    rw [int_neg_one_mul]
    exact int_nonneg_neg_of_le_zero (hFalse x hP)

theorem sgn_parity_mul_nonpos_of_anti (f : Bool × Bool × Bool → Int)
    (hTrue : ∀ x, parity3 x = true → f x ≤ 0)
    (hFalse : ∀ x, parity3 x = false → 0 < f x) :
    ∀ x, sgn (parity3 x) * f x ≤ 0 := by
  intro x
  cases hP : parity3 x with
  | true =>
    change (1 : Int) * f x ≤ 0
    rw [int_one_mul]
    exact hTrue x hP
  | false =>
    change (-1 : Int) * f x ≤ 0
    rw [int_neg_one_mul]
    exact int_le_of_lt (int_le_trans (int_le_neg_one_of_pos (hFalse x hP)) (intBle_to_le (rfl : intBle (-1 : Int) 0 = true)) |> fun h => by
      have t : -f x < 0 := by
        change -f x + 1 ≤ 0
        have u := int_le_neg_one_of_pos (hFalse x hP)
        have v := int_add_le_add_right u 1
        rw [int_add_comm (-1 : Int) 1, int_add_right_neg] at v
        exact v
      exact t)

theorem quad_cannot_satisfy_parity_signs (C : QuadCoeffs)
    (hTrue : ∀ x, parity3 x = true → 0 < poly2 C x)
    (hFalse : ∀ x, parity3 x = false → poly2 C x ≤ 0) : False := by
  have hNN : ∀ x, 0 ≤ sgn (parity3 x) * poly2 C x :=
    sgn_parity_mul_nonneg_of_sep (poly2 C) hTrue hFalse
  have hPos : (1 : Int) ≤ sgn (parity3 (true, true, true)) * poly2 C (true, true, true) := by
    change (1 : Int) ≤ (1 : Int) * poly2 C (true, true, true)
    rw [int_one_mul]
    exact int_one_le_of_pos (hTrue (true, true, true) rfl)
  have hSumPos : (1 : Int) ≤ sumBool3 (fun x => sgn (parity3 x) * poly2 C x) :=
    sumListInt_pos_of_mem _ hNN (mem_allBool3 (true, true, true)) hPos
  rw [quadratic_zero_corr_parity3 C] at hSumPos
  exact int_not_one_le_zero hSumPos

theorem quad_cannot_satisfy_antiparity_signs (C : QuadCoeffs)
    (hTrue : ∀ x, parity3 x = true → poly2 C x ≤ 0)
    (hFalse : ∀ x, parity3 x = false → 0 < poly2 C x) : False := by
  have hNP : ∀ x, sgn (parity3 x) * poly2 C x ≤ 0 :=
    sgn_parity_mul_nonpos_of_anti (poly2 C) hTrue hFalse
  have hNeg : sgn (parity3 (false, false, false)) * poly2 C (false, false, false) ≤ -1 := by
    change (-1 : Int) * poly2 C (false, false, false) ≤ -1
    rw [int_neg_one_mul]
    exact int_le_neg_one_of_pos (hFalse (false, false, false) rfl)
  have hSumNeg : sumBool3 (fun x => sgn (parity3 x) * poly2 C x) ≤ -1 :=
    sumListInt_neg_of_mem _ hNP (mem_allBool3 (false, false, false)) hNeg
  rw [quadratic_zero_corr_parity3 C] at hSumNeg
  have hPos : (1 : Int) ≤ 0 := by
    have t := int_neg_le_neg hSumNeg
    rw [Int.neg_zero] at t
    exact t
  exact int_not_one_le_zero hPos

/-- **No degree-$\le 2$ threshold separation of `parity3` (`quadratic_cannot_separate_parity3`):**
no `C : QuadCoeffs` satisfies `∀ x, (0 < poly2 C x) ↔ parity3 x = true`. -/
theorem quadratic_cannot_separate_parity3 (C : QuadCoeffs) :
    ¬ (∀ x : Bool × Bool × Bool, (0 < poly2 C x) ↔ parity3 x = true) := by
  intro hSep
  have hTrue : ∀ x, parity3 x = true → 0 < poly2 C x := fun x hx => (hSep x).mpr hx
  have hFalse : ∀ x, parity3 x = false → poly2 C x ≤ 0 := by
    intro x hx
    cases hBlt : intBlt 0 (poly2 C x) with
    | false => exact int_le_zero_of_intBlt_false hBlt
    | true =>
      have hPos : 0 < poly2 C x := intBlt_to_lt hBlt
      have hPTrue : parity3 x = true := (hSep x).mp hPos
      rw [hx] at hPTrue
      exact absurd hPTrue Bool.noConfusion
  exact quad_cannot_satisfy_parity_signs C hTrue hFalse

/-- Threshold-bucket indistinguishability induced by a degree-$\le 2$ readout `poly2 C`. -/
def quadAgree (C : QuadCoeffs) (x y : Bool × Bool × Bool) : Prop :=
  intBlt 0 (poly2 C x) = intBlt 0 (poly2 C y)

theorem quadAgree_pair_exists (C : QuadCoeffs) :
    ∃ u₁ u₂ : Bool × Bool × Bool,
      quadAgree C u₁ u₂ ∧ parity3 u₁ = true ∧ parity3 u₂ = false := by
  let b := fun x => intBlt 0 (poly2 C x)
  have hFalseCase :
      ∀ {x : Bool × Bool × Bool}, b x = false → poly2 C x ≤ 0 := fun hx =>
    int_le_zero_of_intBlt_false hx
  have hTrueCase :
      ∀ {x : Bool × Bool × Bool}, b x = true → 0 < poly2 C x := fun hx =>
    intBlt_to_lt hx
  cases ht0 : b (true, true, true) with
  | true =>
    cases hf0 : b (false, false, false) with
    | true => exact ⟨(true, true, true), (false, false, false), Eq.trans ht0 hf0.symm, rfl, rfl⟩
    | false =>
      cases ht1 : b (false, false, true) with
      | false => exact ⟨(false, false, true), (false, false, false), Eq.trans ht1 hf0.symm, rfl, rfl⟩
      | true =>
        cases ht2 : b (false, true, false) with
        | false => exact ⟨(false, true, false), (false, false, false), Eq.trans ht2 hf0.symm, rfl, rfl⟩
        | true =>
          cases ht3 : b (true, false, false) with
          | false => exact ⟨(true, false, false), (false, false, false), Eq.trans ht3 hf0.symm, rfl, rfl⟩
          | true =>
            cases hf1 : b (false, true, true) with
            | true => exact ⟨(true, true, true), (false, true, true), Eq.trans ht0 hf1.symm, rfl, rfl⟩
            | false =>
              cases hf2 : b (true, false, true) with
              | true => exact ⟨(true, true, true), (true, false, true), Eq.trans ht0 hf2.symm, rfl, rfl⟩
              | false =>
                cases hf3 : b (true, true, false) with
                | true => exact ⟨(true, true, true), (true, true, false), Eq.trans ht0 hf3.symm, rfl, rfl⟩
                | false =>
                  have hPos : ∀ x, parity3 x = true → 0 < poly2 C x := by
                    intro x hx
                    cases x with | mk x1 x23 => cases x23 with | mk x2 x3 =>
                      cases x1 <;> cases x2 <;> cases x3
                      · exact absurd hx Bool.noConfusion
                      · exact hTrueCase ht1
                      · exact hTrueCase ht2
                      · exact absurd hx Bool.noConfusion
                      · exact hTrueCase ht3
                      · exact absurd hx Bool.noConfusion
                      · exact absurd hx Bool.noConfusion
                      · exact hTrueCase ht0
                  have hNon : ∀ x, parity3 x = false → poly2 C x ≤ 0 := by
                    intro x hx
                    cases x with | mk x1 x23 => cases x23 with | mk x2 x3 =>
                      cases x1 <;> cases x2 <;> cases x3
                      · exact hFalseCase hf0
                      · exact absurd hx Bool.noConfusion
                      · exact absurd hx Bool.noConfusion
                      · exact hFalseCase hf1
                      · exact absurd hx Bool.noConfusion
                      · exact hFalseCase hf2
                      · exact hFalseCase hf3
                      · exact absurd hx Bool.noConfusion
                  exact False.elim (quad_cannot_satisfy_parity_signs C hPos hNon)
  | false =>
    cases hf0 : b (false, false, false) with
    | false => exact ⟨(true, true, true), (false, false, false), Eq.trans ht0 hf0.symm, rfl, rfl⟩
    | true =>
      cases ht1 : b (false, false, true) with
      | true => exact ⟨(false, false, true), (false, false, false), Eq.trans ht1 hf0.symm, rfl, rfl⟩
      | false =>
        cases ht2 : b (false, true, false) with
        | true => exact ⟨(false, true, false), (false, false, false), Eq.trans ht2 hf0.symm, rfl, rfl⟩
        | false =>
          cases ht3 : b (true, false, false) with
          | true => exact ⟨(true, false, false), (false, false, false), Eq.trans ht3 hf0.symm, rfl, rfl⟩
          | false =>
            cases hf1 : b (false, true, true) with
            | false => exact ⟨(true, true, true), (false, true, true), Eq.trans ht0 hf1.symm, rfl, rfl⟩
            | true =>
              cases hf2 : b (true, false, true) with
              | false => exact ⟨(true, true, true), (true, false, true), Eq.trans ht0 hf2.symm, rfl, rfl⟩
              | true =>
                cases hf3 : b (true, true, false) with
                | false => exact ⟨(true, true, true), (true, true, false), Eq.trans ht0 hf3.symm, rfl, rfl⟩
                | true =>
                  have hNon : ∀ x, parity3 x = true → poly2 C x ≤ 0 := by
                    intro x hx
                    cases x with | mk x1 x23 => cases x23 with | mk x2 x3 =>
                      cases x1 <;> cases x2 <;> cases x3
                      · exact absurd hx Bool.noConfusion
                      · exact hFalseCase ht1
                      · exact hFalseCase ht2
                      · exact absurd hx Bool.noConfusion
                      · exact hFalseCase ht3
                      · exact absurd hx Bool.noConfusion
                      · exact absurd hx Bool.noConfusion
                      · exact hFalseCase ht0
                  have hPos : ∀ x, parity3 x = false → 0 < poly2 C x := by
                    intro x hx
                    cases x with | mk x1 x23 => cases x23 with | mk x2 x3 =>
                      cases x1 <;> cases x2 <;> cases x3
                      · exact hTrueCase hf0
                      · exact absurd hx Bool.noConfusion
                      · exact absurd hx Bool.noConfusion
                      · exact hTrueCase hf1
                      · exact absurd hx Bool.noConfusion
                      · exact hTrueCase hf2
                      · exact hTrueCase hf3
                      · exact absurd hx Bool.noConfusion
                  exact False.elim (quad_cannot_satisfy_antiparity_signs C hNon hPos)

/-- **Kernel-Modal fold (`parity3_degree2_refutes_closed_cert`):**
connects every degree-$\le 2$ readout `poly2 C` directly via proof term to
`Becoming.Kernel.Modal.agree_refutes_closed_cert`: `poly2 C` induces an opposite-parity
agreement pair `(u₁, u₂)` under `quadAgree C`, refuting every `quadAgree C`-closed
certificate `cert`. -/
theorem parity3_degree2_refutes_closed_cert (C : QuadCoeffs) :
    ∃ u₁ u₂ : Bool × Bool × Bool,
      (parity3 u₁ = true ∧ parity3 u₂ = false) ∧
      ∀ cert : (Bool × Bool × Bool) → Prop,
        Becoming.Kernel.Modal.Closed (quadAgree C) cert →
        ((∀ u, cert u → parity3 u = true) → ¬ cert u₁) ∧
        ((∀ u, parity3 u = true → cert u) → cert u₂) := by
  rcases quadAgree_pair_exists C with ⟨u₁, u₂, hAgree, hYes, hNoBool⟩
  have hNo : ¬ (parity3 u₂ = true) := by
    intro hT
    rw [hNoBool] at hT
    exact Bool.noConfusion hT
  refine ⟨u₁, u₂, ⟨hYes, hNoBool⟩, ?_⟩
  intro cert hClosed
  have hRef := Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := quadAgree C) (PropU := fun u => parity3 u = true)
    hAgree hYes hNo cert hClosed
  exact ⟨hRef.1, hRef.2.1⟩

/-! ### Constructive Intermediate Symbol `X元` & Balanced `ParityTree` Decomposition -/

/-- One intermediate `X元` symbol `z₁ = xor x₁ x₂`. -/
def z1Sym (x : Bool × Bool × Bool) : Bool :=
  xorBool x.1 x.2.1

/-- Two-step parity decomposition via intermediate symbol `z₁`. -/
def parity3Decomp (x : Bool × Bool × Bool) : Bool :=
  xorBool (z1Sym x) x.2.2

theorem intermediate_symbol_solves_parity3 (x : Bool × Bool × Bool) :
    parity3Decomp x = parity3 x := rfl

/-- Pure degree-2 quadratic form realizing 2-bit XOR via strict positivity. -/
def xorQuad (a b : Bool) : Int :=
  -(sgn a * sgn b)

theorem xor_realized_by_quad (a b : Bool) :
    (0 < xorQuad a b) ↔ xorBool a b = true := by
  cases a <;> cases b
  · exact ⟨fun h => absurd h (int_not_lt_of_le (intBle_to_le (rfl : intBle (-1 : Int) 0 = true))),
           fun h => Bool.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => intBle_to_le (rfl : intBle (0 + 1 : Int) 1 = true)⟩
  · exact ⟨fun _ => rfl, fun _ => intBle_to_le (rfl : intBle (0 + 1 : Int) 1 = true)⟩
  · exact ⟨fun h => absurd h (int_not_lt_of_le (intBle_to_le (rfl : intBle (-1 : Int) 0 = true))),
           fun h => Bool.noConfusion h⟩

/-- Binary `X元` composition tree over arbitrary Boolean leaf lists. -/
inductive ParityTree where
  | leaf : Bool → ParityTree
  | node : ParityTree → ParityTree → ParityTree

def evalTree : ParityTree → Bool
  | .leaf b => b
  | .node l r => xorBool (evalTree l) (evalTree r)

def treeLeaves : ParityTree → List Bool
  | .leaf b => [b]
  | .node l r => treeLeaves l ++ treeLeaves r

def treeDepth : ParityTree → Nat
  | .leaf _ => 0
  | .node l r => natMax (treeDepth l) (treeDepth r) + 1

/-- **Exact hierarchical composition (`parity_tree_exact`):**
evaluating any `ParityTree` computes the exact global list parity `parityList (treeLeaves t)`. -/
theorem parity_tree_exact (t : ParityTree) :
    evalTree t = parityList (treeLeaves t) := by
  induction t with
  | leaf b =>
    change b = xorBool b false
    cases b <;> rfl
  | node l r ihl ihr =>
    change xorBool (evalTree l) (evalTree r) = parityList (treeLeaves l ++ treeLeaves r)
    rw [parityList_append, ihl, ihr]

/-- **Exponential depth compression (`parity_tree_leaf_bound`):**
every binary `ParityTree` of depth `d` handles up to `2 ^ d` input bits (`leafCount ≤ 2 ^ d`). -/
theorem parity_tree_leaf_bound (t : ParityTree) :
    (treeLeaves t).length ≤ 2 ^ treeDepth t := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | node l r ihl ihr =>
    change (treeLeaves l ++ treeLeaves r).length ≤ 2 ^ (natMax (treeDepth l) (treeDepth r) + 1)
    rw [list_length_append, ← nat_pow2_succ]
    have hl : (treeLeaves l).length ≤ 2 ^ natMax (treeDepth l) (treeDepth r) :=
      Nat.le_trans ihl (nat_pow2_mono (natMax_le_left _ _))
    have hr : (treeLeaves r).length ≤ 2 ^ natMax (treeDepth l) (treeDepth r) :=
      Nat.le_trans ihr (nat_pow2_mono (natMax_le_right _ _))
    exact nat_add_le_add_both hl hr

/-! ## Part B: Scaled-Integer 3-Regime Grokking Phase Transition -/

/-- Three discrete basins of a two-basin grokking landscape. -/
inductive GrokBasin where
  | memState
  | genState
  | zeroState

/-- Scaled-integer landscape parameters capturing memorization norm `wMem`, generalization
norm `wGen < wMem`, transition `barrier`, weight decay `decay`, discrete step `stepSize`, and
representation-collapse ceiling `collapseThreshold`. -/
structure GrokkingLandscape where
  wMem : Nat
  wGen : Nat
  barrier : Nat
  decay : Nat
  stepSize : Nat
  collapseThreshold : Nat
  hGenLtMem : wGen < wMem

def fitLoss : GrokBasin → Nat
  | .memState => 0
  | .genState => 0
  | .zeroState => 1

def l2Norm (L : GrokkingLandscape) : GrokBasin → Nat
  | .memState => L.wMem
  | .genState => L.wGen
  | .zeroState => 0

def passesID (s : GrokBasin) : Bool :=
  Nat.beq (fitLoss s) 0

def passesOOD : GrokBasin → Bool
  | .memState => false
  | .genState => true
  | .zeroState => false

/-- Single discrete landscape step from basin `s`:
- if `collapseThreshold ≤ decay`, decays into `zeroState` (`fitLoss = 1`, ID fails);
- else if `barrier < decay * (wMem - wGen)`, `memState` crosses into `genState`;
- else `memState` stays trapped in memorization (`genState` remains absorbing below collapse). -/
def grokStep (L : GrokkingLandscape) (s : GrokBasin) : GrokBasin :=
  cond (Nat.ble L.collapseThreshold L.decay) .zeroState
    (match s with
     | .zeroState => .zeroState
     | .genState => .genState
     | .memState =>
       cond (Nat.ble (L.barrier + 1) (L.decay * (L.wMem - L.wGen))) .genState .memState)

/-- Trajectory initialized in memorized solution `memState`. -/
def grokRun (L : GrokkingLandscape) : Nat → GrokBasin
  | 0 => .memState
  | t + 1 => grokStep L (grokRun L t)

/-- **Regime 1 — Subcritical memorization trap (`subcritical_trapped_in_memorization`):**
when `decay * (wMem - wGen) ≤ barrier` and `decay < collapseThreshold`, the trajectory stays
trapped in `memState` (`passesOOD = false`) for every `t : Nat`. -/
theorem subcritical_trapped_in_memorization (L : GrokkingLandscape)
    (hSub : L.decay * (L.wMem - L.wGen) ≤ L.barrier)
    (hBelow : L.decay < L.collapseThreshold) :
    ∀ t : Nat, grokRun L t = .memState ∧ passesOOD (grokRun L t) = false := by
  have hNotCollapse : Nat.ble L.collapseThreshold L.decay = false := by
    cases hB : Nat.ble L.collapseThreshold L.decay with
    | false => rfl
    | true =>
      exact absurd (Nat.le_trans hBelow (nat_le_of_ble_eq_true _ _ hB)) (Nat.not_succ_le_self L.decay)
  have hNotCross : Nat.ble (L.barrier + 1) (L.decay * (L.wMem - L.wGen)) = false := by
    cases hB : Nat.ble (L.barrier + 1) (L.decay * (L.wMem - L.wGen)) with
    | false => rfl
    | true =>
      have hCross : L.barrier + 1 ≤ L.decay * (L.wMem - L.wGen) := nat_le_of_ble_eq_true _ _ hB
      exact absurd (Nat.le_trans hCross hSub) (Nat.not_succ_le_self L.barrier)
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    change grokStep L (grokRun L t) = .memState ∧ passesOOD (grokStep L (grokRun L t)) = false
    rw [ih.1]
    unfold grokStep
    rw [hNotCollapse, hNotCross]
    exact ⟨rfl, rfl⟩

/-- **Regime 2 — Supercritical grokking transition (`supercritical_groks_to_generalizer`):**
when `barrier < decay * (wMem - wGen)` and `decay < collapseThreshold`, the trajectory crosses
the barrier and locks into `genState` (`passesOOD = true`, `l2Norm = wGen < wMem`) for all `1 ≤ t`. -/
theorem supercritical_groks_to_generalizer (L : GrokkingLandscape)
    (hSuper : L.barrier < L.decay * (L.wMem - L.wGen))
    (hBelow : L.decay < L.collapseThreshold) :
    ∀ t : Nat, 1 ≤ t → grokRun L t = .genState ∧ passesOOD (grokRun L t) = true := by
  have hNotCollapse : Nat.ble L.collapseThreshold L.decay = false := by
    cases hB : Nat.ble L.collapseThreshold L.decay with
    | false => rfl
    | true =>
      exact absurd (Nat.le_trans hBelow (nat_le_of_ble_eq_true _ _ hB)) (Nat.not_succ_le_self L.decay)
  have hCross : Nat.ble (L.barrier + 1) (L.decay * (L.wMem - L.wGen)) = true :=
    nat_ble_eq_true_of_le hSuper
  intro t ht
  cases t with
  | zero => exact absurd ht (Nat.not_succ_le_zero 0)
  | succ k =>
    induction k with
    | zero =>
      change grokStep L .memState = .genState ∧ passesOOD (grokStep L .memState) = true
      unfold grokStep
      rw [hNotCollapse, hCross]
      exact ⟨rfl, rfl⟩
    | succ m ih =>
      have hPrev : grokRun L (m + 1) = .genState := (ih (Nat.le_add_left 1 m)).1
      change grokStep L (grokRun L (m + 1)) = .genState ∧ passesOOD (grokStep L (grokRun L (m + 1))) = true
      rw [hPrev]
      unfold grokStep
      rw [hNotCollapse]
      exact ⟨rfl, rfl⟩

/-- **Regime 3 — Over-decay representation collapse (`over_decay_collapses_representation`):**
when `collapseThreshold ≤ decay`, the trajectory collapses to `zeroState` with strictly
positive fit error (`0 < fitLoss`) for all `1 ≤ t`. -/
theorem over_decay_collapses_representation (L : GrokkingLandscape)
    (hOver : L.collapseThreshold ≤ L.decay) :
    ∀ t : Nat, 1 ≤ t → grokRun L t = .zeroState ∧ 0 < fitLoss (grokRun L t) := by
  have hCol : Nat.ble L.collapseThreshold L.decay = true := nat_ble_eq_true_of_le hOver
  intro t ht
  cases t with
  | zero => exact absurd ht (Nat.not_succ_le_zero 0)
  | succ k =>
    change grokStep L (grokRun L k) = .zeroState ∧ 0 < fitLoss (grokStep L (grokRun L k))
    unfold grokStep
    rw [hCol]
    exact ⟨rfl, Nat.le_refl 1⟩

/-- Concrete three-regime separation witness bundle (`grokking_three_regime_sandwich`). -/
structure ThreeRegimeWitness where
  subLandscape : GrokkingLandscape
  superLandscape : GrokkingLandscape
  overLandscape : GrokkingLandscape
  sub_trapped : ∀ t, grokRun subLandscape t = .memState ∧ passesOOD (grokRun subLandscape t) = false
  super_groks : ∀ t, 1 ≤ t → grokRun superLandscape t = .genState ∧ passesOOD (grokRun superLandscape t) = true
  over_collapses : ∀ t, 1 ≤ t → grokRun overLandscape t = .zeroState ∧ 0 < fitLoss (grokRun overLandscape t)

/-- Concrete inhabited witness of all three grokking regimes (`decay = 1 | 2 | 5` with fixed
`wMem = 5, wGen = 2, barrier = 4, collapseThreshold = 5`). -/
theorem grokking_three_regime_sandwich : Nonempty ThreeRegimeWitness := by
  let Lsub : GrokkingLandscape := ⟨5, 2, 4, 1, 1, 5, nat_le_of_ble_eq_true 3 5 rfl⟩
  let Lsup : GrokkingLandscape := ⟨5, 2, 4, 2, 1, 5, nat_le_of_ble_eq_true 3 5 rfl⟩
  let Lovr : GrokkingLandscape := ⟨5, 2, 4, 5, 1, 5, nat_le_of_ble_eq_true 3 5 rfl⟩
  exact ⟨⟨Lsub, Lsup, Lovr,
    subcritical_trapped_in_memorization Lsub
      (nat_le_of_ble_eq_true 3 4 rfl) (nat_le_of_ble_eq_true 2 5 rfl),
    supercritical_groks_to_generalizer Lsup
      (nat_le_of_ble_eq_true 5 6 rfl) (nat_le_of_ble_eq_true 3 5 rfl),
    over_decay_collapses_representation Lovr (Nat.le_refl 5)⟩⟩

end WorldModelLanguage.NonlinearDecomposition

