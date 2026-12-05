import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.Kernel.FiniteCounting
import Becoming.Typicality

/-!
# Computational Causal Asymmetry, Search-to-Decision Self-Reduction, and Open-Ended Novelty (`ComputationalArrow.CausalAsymmetry`)

Row CB2, Layer `L1` (`0` axioms `[]`, `Init` and `Std` dependencies, zero Mathlib, zero `UniversalKernel`).
Formalizes the discrete, constructive combinatorial core of the **Second Arrow of Time**
(computational causal asymmetry vs. static complexity collapse and open-ended diagonal unfolding):

1. **Concrete Bitstring Space, Polynomial Bounds, and Resource-Bounded Function Class (`allBits`,
   `PolyBound`, `PolyFamily`, `PolyLenFamily`):**
   - `allBits n` reuses `Becoming.Typicality.courses n` with exact count `2 ^ n`
     (`allBits_length`), duplicate-freeness (upper-layer `allBits_distinct`), and exact length membership
     (`mem_allBits_iff_length`).
   - `PolyBound T` (`∃ c d, ∀ n, T n ≤ c * n ^ d + c`) is closed under constants, identity,
     addition, multiplication, and composition (`polyBound_const`, `polyBound_id`, `polyBound_add`,
     `polyBound_mul`, `polyBound_comp`), and strictly excludes `2 ^ n` (`exp_not_polyBound`).
   - `PolyFamily` packages polynomial bitstring maps and binary Boolean verifiers closed under
     identity, composition, preimage verification, and polynomial-length `findWitness` prefix
     loops; inhabited non-vacuously by the proper subclass `PolyLenFamily`
     (`expPad_not_in_polyLenFamily`) which constructively satisfies `DecisionCollapse` via
     `brutePrefixOracle` (`polyLenFamily_decisionCollapse`).
2. **Constructive Search-to-Decision Self-Reduction (`findWitness`,
   `search_from_decision_prefix`, `decisionCollapse_implies_searchCollapse`):**
   - Pure structural recursion bit-by-bit (`0` axioms, zero `Classical.choice`) converting any
     valid `PrefixSat` oracle into an exact length-matched witness finder.
3. **Collapse of Worst-Case & Average-Case One-Way Causal Asymmetry (`P = NP ⇒ ¬∃ OWF`) &
   Information-Erasure Wall:**
   - `CausalForwardMap PF` includes length-preserving maps and clock-bounded length-reflecting maps, forming a compositional algebra (`CausalForwardMap.id`,
     `CausalForwardMap.comp`).
   - `prefix_oracle_inverts_forward_map`, `collapse_kills_worst_case_owf`, and
     `collapse_kills_average_case_owf` prove that static decision/search collapse eliminates BOTH
     worst-case and finite-uniform average-case one-way causal asymmetry (`hitsCount = 2 ^ n`).
   - Concrete witnesses (`bitFlipCausalMap`, `eraseHeadCausalMap`) and the information-erasure
     wall (`merged_forward_refutes_exact_inverse`, `erasure_not_uniquely_recoverable`,
     `eraseHead_preimage_recoverable_but_not_unique`) routed directly through
     `Becoming.Kernel.Modal.merged_reads_alike` show that even when preimage search collapses,
     genuine many-to-one erasure prevents unique backward recovery.
4. **Fixed-generator seed recovery:** `collapse_inverts_kt_seed_poly` and `collapse_inverts_kt_seed`
   recover prescribed-length seeds at fixed fuel. The separate upper-layer `DescriptionBridge`
   joins to upstream description counting without importing its larger closure into L1.
5. **Contrast Theorem — Open-Ended Diagonal Novelty Survives Static Collapse
   (`open_unfolding_survives_static_collapse`, `static_collapse_compatible_with_open_unfolding`):**
   - Joined directly to `Becoming.Kernel.Diagonal.Unfolds`, `unfolding`, `gap_unsaid`,
     `Unfolds.never_returns`, and `Becoming.Kernel.FiniteCounting.indexed_stock_unheld`.
   - Proves that even in a world where `StaticCollapse` holds (killing all worst-case and
     average-case one-way causal maps), diagonal unfolding never closes, never returns to an
     earlier scope, and cannot be covered by any finite stock of decoders; exhibited constructively
     by `PolyLenFamily` alongside `Becoming.Kernel.Diagonal.unfolding`.
-/

namespace ComputationalArrow.CausalAsymmetry

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.Kernel.FiniteCounting

/-! ## 1. Bitstring Space, Polynomial Bounds, and Resource-Bounded Function Class -/

/-- All `2 ^ n` bitstrings of length `n`, reusing `Becoming.Typicality.courses`. -/
def allBits (n : Nat) : List (List Bool) :=
  Becoming.Typicality.courses n

/-- There are exactly `2 ^ n` bitstrings of length `n`. -/
theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n :=
  Becoming.Typicality.courses_length n

/-- Membership in `allBits n` is exact equality of length with `n`. -/
theorem mem_allBits_iff_length {n : Nat} (w : List Bool) :
    w ∈ allBits n ↔ w.length = n :=
  Becoming.Typicality.mem_courses_iff

/-! ### Zero-axiom `Nat` exponentiation helpers for `PolyBound` -/

/-- Any positive base raised to any exponent stays positive (`0` axioms). -/
theorem pow_pos_of_pos {a : Nat} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => Nat.succ_pos 0
  | k + 1 => Nat.mul_pos (pow_pos_of_pos ha k) ha

/-- Exponentiation is monotone in its base (`0` axioms). -/
theorem pow_le_pow_base {a b : Nat} (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_le_pow_base hab k) hab

/-- For every `n : Nat` and `d₁ ≤ d₂`, `n ^ d₁ ≤ n ^ d₂ + 1` (handles `n = 0` cleanly, `0` axioms). -/
theorem pow_le_pow_exp_add_one (n : Nat) {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    n ^ d₁ ≤ n ^ d₂ + 1 :=
  match n with
  | 0 =>
    match d₁ with
    | 0 => Nat.le_add_left 1 (0 ^ d₂)
    | _ + 1 => Nat.zero_le (0 ^ d₂ + 1)
  | m + 1 =>
    Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos m) hd) (Nat.le_succ _)

/-- Power of a power equals power of the product (`0` axioms). -/
theorem pow_mul_nat (a b : Nat) : ∀ c : Nat, (a ^ b) ^ c = a ^ (b * c)
  | 0 => rfl
  | c + 1 =>
    (congrArg (· * a ^ b) (pow_mul_nat a b c)).trans
      ((Becoming.Naturals.pow_add a (b * c) b).symm.trans
        (congrArg (a ^ ·) (Nat.mul_succ b c).symm))

/-- One raised to any exponent is one (`0` axioms). -/
theorem one_pow_nat : ∀ m : Nat, 1 ^ m = 1
  | 0 => rfl
  | m + 1 => (congrArg (· * 1) (one_pow_nat m)).trans (Nat.mul_one 1)

/-- Elementary `0`-axiom bound `(x + 1) ^ k ≤ 2 ^ k * (x ^ k + 1)` for all `x, k : Nat`. -/
theorem succ_pow_le_two_pow_mul : ∀ (x k : Nat), (x + 1) ^ k ≤ 2 ^ k * (x ^ k + 1)
  | 0, k =>
    have hPos : 1 ≤ 2 ^ k := Becoming.Naturals.two_pow_pos k
    have hGe1 : 1 ≤ 0 ^ k + 1 := Nat.succ_le_succ (Nat.zero_le (0 ^ k))
    Nat.le_trans (Nat.le_of_eq (one_pow_nat k))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 1).symm) (Nat.mul_le_mul hPos hGe1))
  | y + 1, k =>
    have hDouble : (y + 1) + 1 ≤ 2 * (y + 1) :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le y)) (y + 1))
        (Nat.le_of_eq (Becoming.Naturals.two_mul (y + 1)).symm)
    Nat.le_trans (pow_le_pow_base hDouble k)
      (Nat.le_trans (Nat.le_of_eq (Becoming.Naturals.mul_pow_eq 2 (y + 1) k))
        (Nat.mul_le_mul_left (2 ^ k) (Nat.le_succ ((y + 1) ^ k))))

/-- For every `s ≥ 2`, `2 * s ≤ 2 ^ s` (`0` axioms). -/
theorem two_mul_le_two_pow : ∀ s : Nat, 2 ≤ s → 2 * s ≤ 2 ^ s
  | 0, h => absurd h (Nat.not_succ_le_zero 1)
  | 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero 0)
  | 2, _ => Nat.le_refl 4
  | s + 3, _ =>
    have ih : 2 * (s + 2) ≤ 2 ^ (s + 2) := two_mul_le_two_pow (s + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le s)))
    have hTwoLe : 2 ≤ 2 ^ (s + 2) :=
      Nat.le_trans (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
        (Nat.le_of_eq (rfl : 4 = 2 * 2)))
        (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le s)))) ih)
    have hStep : 2 * (s + 3) = 2 * (s + 2) + 2 := Nat.mul_succ 2 (s + 2)
    have hPow : 2 ^ (s + 3) = 2 ^ (s + 2) + 2 ^ (s + 2) := (Nat.mul_succ _ 1).trans (congrArg (· + 2 ^ (s + 2)) (Nat.mul_one _))
    Nat.le_trans (Nat.le_of_eq hStep)
      (Nat.le_trans (Nat.add_le_add ih hTwoLe) (Nat.le_of_eq hPow.symm))

/-- Polynomial upper bound on a `Nat → Nat` schedule: `∃ c d, ∀ n, T n ≤ c * n ^ d + c`. -/
def PolyBound (T : Nat → Nat) : Prop :=
  ∃ c d, ∀ n, T n ≤ c * n ^ d + c

/-- Any schedule pointwise bounded by a `PolyBound` schedule is itself `PolyBound`. -/
theorem polyBound_mono {T₁ T₂ : Nat → Nat}
    (hle : ∀ n, T₁ n ≤ T₂ n) (hT₂ : PolyBound T₂) : PolyBound T₁ :=
  match hT₂ with
  | ⟨c, d, hB⟩ => ⟨c, d, fun n => Nat.le_trans (hle n) (hB n)⟩

/-- Every constant schedule is `PolyBound`. -/
theorem polyBound_const (k : Nat) : PolyBound (fun _ => k) :=
  ⟨k, 0, fun _ => Nat.le_add_left k (k * 1)⟩

/-- The identity schedule `fun n => n` is `PolyBound`. -/
theorem polyBound_id : PolyBound (fun n => n) :=
  ⟨1, 1, fun n =>
    have h1 : 1 * n ^ 1 = n := (Nat.one_mul (n ^ 1)).trans (Nat.one_mul n)
    Nat.le_trans (Nat.le_of_eq h1.symm) (Nat.le_succ (1 * n ^ 1))⟩

/-- Pointwise sum of two `PolyBound` schedules is `PolyBound`. -/
theorem polyBound_add {T₁ T₂ : Nat → Nat} (h₁ : PolyBound T₁) (h₂ : PolyBound T₂) :
    PolyBound (fun n => T₁ n + T₂ n) :=
  match h₁, h₂ with
  | ⟨c₁, d₁, hB₁⟩, ⟨c₂, d₂, hB₂⟩ =>
    ⟨2 * (c₁ + c₂), d₁ + d₂, fun n =>
      have hp₁ : n ^ d₁ ≤ n ^ (d₁ + d₂) + 1 := pow_le_pow_exp_add_one n (Nat.le_add_right d₁ d₂)
      have hp₂ : n ^ d₂ ≤ n ^ (d₁ + d₂) + 1 := pow_le_pow_exp_add_one n (Nat.le_add_left d₂ d₁)
      have hStep₁ : T₁ n ≤ c₁ * n ^ (d₁ + d₂) + (c₁ + c₁) :=
        Nat.le_trans (hB₁ n)
          (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left c₁ hp₁) c₁)
            (Nat.le_of_eq ((congrArg (· + c₁)
              ((Becoming.CoreHelpers.mul_add_nat c₁ (n ^ (d₁ + d₂)) 1).trans
                (congrArg (c₁ * n ^ (d₁ + d₂) + ·) (Nat.mul_one c₁)))).trans
              (Nat.add_assoc (c₁ * n ^ (d₁ + d₂)) c₁ c₁))))
      have hStep₂ : T₂ n ≤ c₂ * n ^ (d₁ + d₂) + (c₂ + c₂) :=
        Nat.le_trans (hB₂ n)
          (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left c₂ hp₂) c₂)
            (Nat.le_of_eq ((congrArg (· + c₂)
              ((Becoming.CoreHelpers.mul_add_nat c₂ (n ^ (d₁ + d₂)) 1).trans
                (congrArg (c₂ * n ^ (d₁ + d₂) + ·) (Nat.mul_one c₂)))).trans
              (Nat.add_assoc (c₂ * n ^ (d₁ + d₂)) c₂ c₂))))
      have hSum : T₁ n + T₂ n ≤ (c₁ + c₂) * n ^ (d₁ + d₂) + 2 * (c₁ + c₂) :=
        Nat.le_trans (Nat.add_le_add hStep₁ hStep₂)
          (Nat.le_of_eq
            ((Nat.add_add_add_comm (c₁ * n ^ (d₁ + d₂)) (c₁ + c₁) (c₂ * n ^ (d₁ + d₂)) (c₂ + c₂)).trans
              (Becoming.Naturals.add_congr
                (Becoming.add_mul_split c₁ c₂ (n ^ (d₁ + d₂))).symm
                ((Nat.add_add_add_comm c₁ c₁ c₂ c₂).trans
                  (Becoming.Naturals.two_mul (c₁ + c₂)).symm))))
      Nat.le_trans hSum
        (Nat.add_le_add_right
          (Nat.mul_le_mul_right (n ^ (d₁ + d₂))
            (Nat.le_trans (Nat.le_add_right (c₁ + c₂) (c₁ + c₂))
              (Nat.le_of_eq (Becoming.Naturals.two_mul (c₁ + c₂)).symm)))
          (2 * (c₁ + c₂)))⟩

/-- Pointwise product of two `PolyBound` schedules is `PolyBound`. -/
theorem polyBound_mul {T₁ T₂ : Nat → Nat} (h₁ : PolyBound T₁) (h₂ : PolyBound T₂) :
    PolyBound (fun n => T₁ n * T₂ n) :=
  match h₁, h₂ with
  | ⟨c₁, d₁, hB₁⟩, ⟨c₂, d₂, hB₂⟩ =>
    ⟨3 * (c₁ * c₂), d₁ + d₂, fun n =>
      have hp₁ : n ^ d₁ ≤ n ^ (d₁ + d₂) + 1 := pow_le_pow_exp_add_one n (Nat.le_add_right d₁ d₂)
      have hp₂ : n ^ d₂ ≤ n ^ (d₁ + d₂) + 1 := pow_le_pow_exp_add_one n (Nat.le_add_left d₂ d₁)
      have hExp : (c₁ * n ^ d₁ + c₁) * (c₂ * n ^ d₂ + c₂) =
          (c₁ * c₂) * n ^ (d₁ + d₂) + ((c₁ * c₂) * n ^ d₁ + ((c₁ * c₂) * n ^ d₂ + (c₁ * c₂))) := by
        have e1 : (c₁ * n ^ d₁ + c₁) * (c₂ * n ^ d₂ + c₂) =
            (c₁ * n ^ d₁) * (c₂ * n ^ d₂ + c₂) + c₁ * (c₂ * n ^ d₂ + c₂) :=
          Becoming.add_mul_split (c₁ * n ^ d₁) c₁ (c₂ * n ^ d₂ + c₂)
        have e2 : (c₁ * n ^ d₁) * (c₂ * n ^ d₂ + c₂) =
            (c₁ * n ^ d₁) * (c₂ * n ^ d₂) + (c₁ * n ^ d₁) * c₂ :=
          Becoming.CoreHelpers.mul_add_nat (c₁ * n ^ d₁) (c₂ * n ^ d₂) c₂
        have e3 : c₁ * (c₂ * n ^ d₂ + c₂) = c₁ * (c₂ * n ^ d₂) + c₁ * c₂ :=
          Becoming.CoreHelpers.mul_add_nat c₁ (c₂ * n ^ d₂) c₂
        have e4 : (c₁ * n ^ d₁) * (c₂ * n ^ d₂) = (c₁ * c₂) * n ^ (d₁ + d₂) :=
          (Becoming.Naturals.mul_mul_mul_comm c₁ (n ^ d₁) c₂ (n ^ d₂)).trans
            (congrArg ((c₁ * c₂) * ·) (Becoming.Naturals.pow_add n d₁ d₂).symm)
        have e5 : (c₁ * n ^ d₁) * c₂ = (c₁ * c₂) * n ^ d₁ :=
          Becoming.Naturals.mul_right_comm c₁ (n ^ d₁) c₂
        have e6 : c₁ * (c₂ * n ^ d₂) = (c₁ * c₂) * n ^ d₂ :=
          (Becoming.mul_assoc_nat c₁ c₂ (n ^ d₂)).symm
        calc (c₁ * n ^ d₁ + c₁) * (c₂ * n ^ d₂ + c₂)
            = ((c₁ * n ^ d₁) * (c₂ * n ^ d₂) + (c₁ * n ^ d₁) * c₂) +
              (c₁ * (c₂ * n ^ d₂) + c₁ * c₂) := by rw [e1, e2, e3]
          _ = ((c₁ * c₂) * n ^ (d₁ + d₂) + (c₁ * c₂) * n ^ d₁) +
              ((c₁ * c₂) * n ^ d₂ + c₁ * c₂) := by rw [e4, e5, e6]
          _ = (c₁ * c₂) * n ^ (d₁ + d₂) +
              ((c₁ * c₂) * n ^ d₁ + ((c₁ * c₂) * n ^ d₂ + c₁ * c₂)) :=
              Nat.add_assoc _ _ _
      have hMid :
          (c₁ * c₂) * n ^ (d₁ + d₂) + ((c₁ * c₂) * n ^ d₁ + ((c₁ * c₂) * n ^ d₂ + (c₁ * c₂))) ≤
          3 * (c₁ * c₂) * n ^ (d₁ + d₂) + 3 * (c₁ * c₂) := by
        let k := c₁ * c₂
        let p := n ^ (d₁ + d₂)
        have h3k : 3 * k = k + (k + k) :=
          (Nat.succ_mul 2 k).trans
            ((congrArg (· + k) (Becoming.Naturals.two_mul k)).trans (Nat.add_assoc k k k))
        have h3kp : 3 * k * p = k * p + (k * p + k * p) :=
          (congrArg (· * p) h3k).trans
            ((Becoming.add_mul_split k (k + k) p).trans
              (congrArg (k * p + ·) (Becoming.add_mul_split k k p)))
        have h1 : k * n ^ d₁ ≤ k * p + k :=
          Nat.le_trans (Nat.mul_le_mul_left k hp₁)
            (Nat.le_of_eq ((Becoming.CoreHelpers.mul_add_nat k p 1).trans
              (congrArg (k * p + ·) (Nat.mul_one k))))
        have h2 : k * n ^ d₂ ≤ k * p + k :=
          Nat.le_trans (Nat.mul_le_mul_left k hp₂)
            (Nat.le_of_eq ((Becoming.CoreHelpers.mul_add_nat k p 1).trans
              (congrArg (k * p + ·) (Nat.mul_one k))))
        have hStep :
            k * p + (k * n ^ d₁ + (k * n ^ d₂ + k)) ≤
            k * p + ((k * p + k) + ((k * p + k) + k)) :=
          Nat.add_le_add_left (Nat.add_le_add h1 (Nat.add_le_add_right h2 k)) (k * p)
        have hRearr :
            k * p + ((k * p + k) + ((k * p + k) + k)) =
            (k * p + (k * p + k * p)) + (k + (k + k)) := by
          calc k * p + ((k * p + k) + ((k * p + k) + k))
              = k * p + ((k * p + k) + (k * p + (k + k))) :=
                congrArg (fun z => k * p + ((k * p + k) + z)) (Nat.add_assoc (k * p) k k)
            _ = k * p + ((k * p + k * p) + (k + (k + k))) :=
                congrArg (k * p + ·) (Nat.add_add_add_comm (k * p) k (k * p) (k + k))
            _ = (k * p + (k * p + k * p)) + (k + (k + k)) :=
                (Nat.add_assoc (k * p) (k * p + k * p) (k + (k + k))).symm
        exact Nat.le_trans hStep
          (Nat.le_of_eq (hRearr.trans (Becoming.Naturals.add_congr h3kp.symm h3k.symm)))
      Nat.le_trans (Nat.mul_le_mul (hB₁ n) (hB₂ n)) (Nat.le_trans (Nat.le_of_eq hExp) hMid)⟩

/-- Composition of two `PolyBound` schedules is `PolyBound`. -/
theorem polyBound_comp {T₁ T₂ : Nat → Nat} (h₁ : PolyBound T₁) (h₂ : PolyBound T₂) :
    PolyBound (fun n => T₁ (T₂ n)) :=
  match h₁, h₂ with
  | ⟨c₁, d₁, hB₁⟩, ⟨c₂, d₂, hB₂⟩ =>
    let coeff := c₁ * (c₂ ^ d₁ * 2 ^ d₁) + c₁
    ⟨coeff, d₂ * d₁, fun n =>
      have hFactor : c₂ * n ^ d₂ + c₂ = c₂ * (n ^ d₂ + 1) :=
        ((congrArg (c₂ * n ^ d₂ + ·) (Nat.mul_one c₂).symm).trans
          (Becoming.CoreHelpers.mul_add_nat c₂ (n ^ d₂) 1).symm)
      have hPow1 : (T₂ n) ^ d₁ ≤ (c₂ * (n ^ d₂ + 1)) ^ d₁ :=
        pow_le_pow_base (Nat.le_trans (hB₂ n) (Nat.le_of_eq hFactor)) d₁
      have hPow2 : (c₂ * (n ^ d₂ + 1)) ^ d₁ ≤ (c₂ ^ d₁ * 2 ^ d₁) * (n ^ (d₂ * d₁) + 1) :=
        Nat.le_trans (Nat.le_of_eq (Becoming.Naturals.mul_pow_eq c₂ (n ^ d₂ + 1) d₁))
          (Nat.le_trans
            (Nat.mul_le_mul_left (c₂ ^ d₁) (succ_pow_le_two_pow_mul (n ^ d₂) d₁))
            (Nat.le_of_eq
              ((Becoming.mul_assoc_nat (c₂ ^ d₁) (2 ^ d₁) ((n ^ d₂) ^ d₁ + 1)).symm.trans
                (congrArg ((c₂ ^ d₁ * 2 ^ d₁) * ·)
                  (congrArg (· + 1) (pow_mul_nat n d₂ d₁))))))
      have hMul : c₁ * (T₂ n) ^ d₁ + c₁ ≤
          c₁ * (c₂ ^ d₁ * 2 ^ d₁) * n ^ (d₂ * d₁) + (c₁ * (c₂ ^ d₁ * 2 ^ d₁) + c₁) :=
        Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left c₁ (Nat.le_trans hPow1 hPow2)) c₁)
          (Nat.le_of_eq
            ((congrArg (· + c₁)
              ((Becoming.mul_assoc_nat c₁ (c₂ ^ d₁ * 2 ^ d₁) (n ^ (d₂ * d₁) + 1)).symm.trans
                ((Becoming.CoreHelpers.mul_add_nat (c₁ * (c₂ ^ d₁ * 2 ^ d₁)) (n ^ (d₂ * d₁)) 1).trans
                  (congrArg ((c₁ * (c₂ ^ d₁ * 2 ^ d₁)) * n ^ (d₂ * d₁) + ·)
                    (Nat.mul_one (c₁ * (c₂ ^ d₁ * 2 ^ d₁))))))).trans
              (Nat.add_assoc _ _ _)))
      Nat.le_trans (hB₁ (T₂ n))
        (Nat.le_trans hMul
          (Nat.add_le_add_right
            (Nat.mul_le_mul_right (n ^ (d₂ * d₁)) (Nat.le_add_right (c₁ * (c₂ ^ d₁ * 2 ^ d₁)) c₁))
            coeff))⟩

/-- Exponential growth `fun n => 2 ^ n` is strictly NOT polynomially bounded (`0` axioms). -/
theorem exp_not_polyBound : ¬ PolyBound (fun n => 2 ^ n) := by
  intro ⟨c, d, hB⟩
  let a := c + c + 1
  let s := a + d + 2
  let n := (d + 1) * 2 ^ s
  have h2sPos : 0 < 2 ^ s := Becoming.Naturals.two_pow_pos s
  have hnPos : 0 < n := Nat.mul_pos (Nat.succ_pos d) h2sPos
  have hndPos : 0 < n ^ d := pow_pos_of_pos hnPos d
  have hPolyLt : c * n ^ d + c < a * n ^ d := by
    have h1 : c * n ^ d + c ≤ (c + c) * n ^ d :=
      Nat.le_trans
        (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_one c).symm)
          (Nat.mul_le_mul_left c hndPos)) (c * n ^ d))
        (Nat.le_of_eq (Becoming.add_mul_split c c (n ^ d)).symm)
    have h2 : (c + c) * n ^ d < a * n ^ d :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_comm (c + c) (n ^ d)))
        (Nat.lt_of_lt_of_le
          (Becoming.Naturals.mul_lt_mul_of_pos hndPos (Nat.lt_succ_self (c + c)))
          (Nat.le_of_eq (Nat.mul_comm (n ^ d) a)))
    exact Nat.lt_of_le_of_lt h1 h2
  have haLtPow : a < 2 ^ s :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right a d) (Nat.le_add_right (a + d) 2))
      (Becoming.Naturals.lt_two_pow s)
  have hdLtPow : d + 1 < 2 ^ s :=
    have hd1 : d + 1 ≤ s :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le 1)) d)
        (Nat.le_trans (Nat.le_add_left (d + 2) a) (Nat.le_of_eq (Nat.add_assoc a d 2).symm))
    Nat.lt_of_le_of_lt hd1 (Becoming.Naturals.lt_two_pow s)
  have hnLtPow : n < 2 ^ (2 * s) :=
    Nat.lt_of_lt_of_le
      (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_comm (d + 1) (2 ^ s)))
        (Nat.lt_of_lt_of_le
          (Becoming.Naturals.mul_lt_mul_of_pos h2sPos hdLtPow)
          (Nat.le_of_eq (Nat.mul_comm (2 ^ s) (2 ^ s)))))
      (Nat.le_of_eq ((Becoming.Naturals.pow_add 2 s s).symm.trans
        (congrArg (2 ^ ·) (Becoming.Naturals.two_mul s).symm)))
  have hAnLt : a * n ^ d < 2 ^ (s + 2 * s * d) := by
    have hPowLe : n ^ d ≤ (2 ^ (2 * s)) ^ d := pow_le_pow_base (Nat.le_of_lt hnLtPow) d
    have h1 : a * n ^ d < 2 ^ s * n ^ d :=
      Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_comm a (n ^ d)))
        (Nat.lt_of_lt_of_le
          (Becoming.Naturals.mul_lt_mul_of_pos hndPos haLtPow)
          (Nat.le_of_eq (Nat.mul_comm (n ^ d) (2 ^ s))))
    have h2 : 2 ^ s * n ^ d ≤ 2 ^ (s + 2 * s * d) :=
      Nat.le_trans (Nat.mul_le_mul_left (2 ^ s) hPowLe)
        (Nat.le_of_eq ((congrArg (2 ^ s * ·) (pow_mul_nat 2 (2 * s) d)).trans
          (Becoming.Naturals.pow_add 2 s (2 * s * d)).symm))
    exact Nat.lt_of_lt_of_le h1 h2
  have hExpLe : s + 2 * s * d ≤ n := by
    have hsGe2 : 2 ≤ s := Nat.le_add_left 2 (a + d)
    have h2sLe : 2 * s ≤ 2 ^ s := two_mul_le_two_pow s hsGe2
    have h1 : s + 2 * s * d ≤ 2 * s + 2 * s * d :=
      Nat.add_le_add_right
        (Nat.le_trans (Nat.le_add_right s s) (Nat.le_of_eq (Becoming.Naturals.two_mul s).symm))
        (2 * s * d)
    have h2 : 2 * s + 2 * s * d = (d + 1) * (2 * s) :=
      (Nat.add_comm (2 * s) (2 * s * d)).trans
        ((Nat.mul_succ (2 * s) d).symm.trans (Nat.mul_comm (2 * s) (d + 1)))
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) (Nat.mul_le_mul_left (d + 1) h2sLe))
  have hFinal : c * n ^ d + c < 2 ^ n :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hPolyLt hAnLt) (Nat.pow_le_pow_right (Nat.succ_pos 1) hExpLe)
  exact Nat.lt_irrefl (2 ^ n) (Nat.lt_of_le_of_lt (hB n) hFinal)

/-! ### Constructive bit-by-bit self-reduction (`findWitness`) -/

/-- Single greedy self-reduction step: appends `true` when `oracle (pref ++ [true]) = true`,
otherwise appends `false`. -/
def extendBit (oracle : List Bool → Bool) (pref : List Bool) : List Bool :=
  match oracle (pref ++ [true]) with
  | true => pref ++ [true]
  | false => pref ++ [false]

/-- Length of `extendBit oracle pref` is always `pref.length + 1`. -/
theorem extendBit_length (oracle : List Bool → Bool) (pref : List Bool) :
    (extendBit oracle pref).length = pref.length + 1 := by
  show (match oracle (pref ++ [true]) with
    | true => pref ++ [true]
    | false => pref ++ [false]).length = pref.length + 1
  cases oracle (pref ++ [true]) with
  | true => exact Becoming.ListTests.length_append pref [true]
  | false => exact Becoming.ListTests.length_append pref [false]

/-- Constructive bit-by-bit self-reduction: starting from `pref`, appends `remaining` bits,
choosing `true` whenever `oracle (pref ++ [true]) = true` and `false` otherwise. -/
def findWitness (oracle : List Bool → Bool) (remaining : Nat) (pref : List Bool) : List Bool :=
  Nat.rec (motive := fun _ => List Bool → List Bool)
    (fun p => p)
    (fun _ ih p => ih (extendBit oracle p))
    remaining pref

/-- `findWitness oracle k pref` always outputs a bitstring of exact length `pref.length + k`. -/
theorem findWitness_length (oracle : List Bool → Bool) :
    ∀ (k : Nat) (pref : List Bool), (findWitness oracle k pref).length = pref.length + k
  | 0, pref => (Nat.add_zero pref.length).symm
  | k + 1, pref =>
    (findWitness_length oracle k (extendBit oracle pref)).trans
      ((congrArg (· + k) (extendBit_length oracle pref)).trans
        ((Nat.add_assoc pref.length 1 k).trans (congrArg (pref.length + ·) (Nat.add_comm 1 k))))

/-! ### Abstract Resource-Bounded Function Class (`PolyFamily`) & Proper Concrete Witness -/

set_option genInjectivity false in
structure PolyClock where
  coeff : Nat
  deg : Nat

def PolyClock.eval (ck : PolyClock) (n : Nat) : Nat := ck.coeff * n ^ ck.deg + ck.coeff

theorem PolyClock.eval_polyBound (ck : PolyClock) : PolyBound ck.eval :=
  ⟨ck.coeff, ck.deg, fun _ => Nat.le_refl _⟩

def stripPad : Nat → List Bool → List Bool
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => stripPad k xs

theorem stripPad_length : ∀ k (xs : List Bool), (stripPad k xs).length = xs.length - k
  | 0, _ => rfl
  | k + 1, [] => (Nat.zero_sub (k + 1)).symm
  | k + 1, _ :: xs => (stripPad_length k xs).trans (Nat.succ_sub_succ xs.length k).symm

theorem stripPad_prefix : ∀ k (xs : List Bool), stripPad k (List.replicate k false ++ xs) = xs
  | 0, _ => rfl
  | k + 1, xs => stripPad_prefix k xs

/-- Decode a variable-length payload from zero padding followed by a delimiter. -/
def readPayload : List Bool → List Bool
  | [] => []
  | true :: xs => xs
  | false :: xs => readPayload xs

theorem readPayload_short : ∀ xs, (readPayload xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | true :: xs => Nat.le_succ xs.length
  | false :: xs => Nat.le_succ_of_le (readPayload_short xs)

theorem readPayload_padded : ∀ k xs, readPayload (List.replicate k false ++ true :: xs) = xs
  | 0, _ => rfl
  | k + 1, xs => readPayload_padded k xs

set_option genInjectivity false in
/-- Abstract resource-bounded function & verifier class closed under identity, composition,
preimage checking, and polynomial-length `findWitness` prefix loops. -/
structure PolyFamily where
  InPoly : (List Bool → List Bool) → Prop
  InPolyPred : (List Bool → List Bool → Bool) → Prop
  poly_id : InPoly (fun x => x)
  poly_read : InPoly readPayload
  poly_strip : ∀ k, InPoly (stripPad k)
  poly_comp : ∀ f g, InPoly f → InPoly g → InPoly (fun x => f (g x))
  poly_preimage_pred : ∀ f, InPoly f → InPolyPred (fun y x => decide (f x = y))
  poly_prefix_loop : ∀ (oracle : List Bool → List Bool → Bool) (ck : PolyClock),
    InPolyPred oracle →
    InPoly (fun x => findWitness (oracle x) (ck.eval x.length) [])

/-- Polynomial output-length boundedness: `∀ x, (f x).length ≤ T x.length` for some `PolyBound T`. -/
def PolyLen (f : List Bool → List Bool) : Prop :=
  ∃ T, PolyBound T ∧ ∀ x, (f x).length ≤ T x.length

/-- Concrete non-vacuous, proper `PolyFamily` witness: functions with polynomially bounded
output lengths and arbitrary binary Boolean predicates. This models the closure assumptions,
not uniform Turing polynomial time: every Boolean predicate is accepted. -/
def PolyLenFamily : PolyFamily where
  InPoly := PolyLen
  InPolyPred := fun _ => True
  poly_id := ⟨fun n => n, polyBound_id, fun x => Nat.le_refl x.length⟩
  poly_read := ⟨_, polyBound_id, readPayload_short⟩
  poly_strip := fun k => ⟨_, polyBound_id, fun x => (stripPad_length k x) ▸ Nat.sub_le _ _⟩
  poly_comp := fun _ g ⟨_, ⟨c₁, d₁, hB₁⟩, hf⟩ ⟨T₂, hP₂, hg⟩ =>
    ⟨fun n => c₁ * (T₂ n) ^ d₁ + c₁,
     polyBound_comp (T₁ := fun m => c₁ * m ^ d₁ + c₁)
       ⟨c₁, d₁, fun _ => Nat.le_refl _⟩ hP₂,
     fun x =>
       Nat.le_trans (hf (g x))
         (Nat.le_trans (hB₁ (g x).length)
           (Nat.add_le_add_right
             (Nat.mul_le_mul_left c₁ (pow_le_pow_base (hg x) d₁)) c₁))⟩
  poly_preimage_pred := fun _ _ => trivial
  poly_prefix_loop := fun oracle ck _ =>
    ⟨ck.eval, ck.eval_polyBound, fun x =>
      Nat.le_of_eq ((findWitness_length (oracle x) (ck.eval x.length) []).trans
        (Nat.zero_add (ck.eval x.length)))⟩

/-- Length of `List.replicate n a` is `n` (`0` axioms). -/
theorem replicate_length {α : Type} (a : α) : ∀ n : Nat, (List.replicate n a).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (replicate_length a n)

/-- Exponential-length padding map `x ↦ false ^ (2 ^ |x|)`. -/
def expPad (x : List Bool) : List Bool :=
  List.replicate (2 ^ x.length) false

/-- `PolyLenFamily` is a proper (non-trivial) function class: `expPad` lies strictly outside it. -/
theorem expPad_not_in_polyLenFamily : ¬ PolyLenFamily.InPoly expPad := by
  intro ⟨T, hPT, hBound⟩
  apply exp_not_polyBound
  refine polyBound_mono (fun n => ?_) hPT
  have hEx := hBound (List.replicate n false)
  have hLen1 : (expPad (List.replicate n false)).length = 2 ^ n :=
    (replicate_length false (2 ^ (List.replicate n false).length)).trans
      (congrArg (2 ^ ·) (replicate_length false n))
  have hLen2 : (List.replicate n false).length = n := replicate_length false n
  exact Nat.le_trans (Nat.le_of_eq hLen1.symm)
    (Nat.le_trans hEx (Nat.le_of_eq (congrArg T hLen2)))

/-! ### Verifiable Relations, Prefix Satisfiability, and Static Collapse -/

/-- The clock supplies the exact search length; only predicate membership remains to prove. -/
def PolyVerifiable (PF : PolyFamily) (R : List Bool → List Bool → Bool) (_clock : PolyClock) : Prop :=
  PF.InPolyPred R

/-- Prefix-extension satisfiability: `pref` extends by some `suf` to a full witness of length
`wlen x.length` accepted by `R x`. -/
def PrefixSat (R : List Bool → List Bool → Bool) (wlen : Nat → Nat)
    (x pref : List Bool) : Prop :=
  ∃ suf, (pref ++ suf).length = wlen x.length ∧ R x (pref ++ suf) = true

/-- `oracle` accurately decides `PrefixSat R wlen x` on every prefix of length `≤ wlen x.length`. -/
def DecidesPrefixSat (R : List Bool → List Bool → Bool) (wlen : Nat → Nat)
    (x : List Bool) (oracle : List Bool → Bool) : Prop :=
  ∀ pref, pref.length ≤ wlen x.length → (oracle pref = true ↔ PrefixSat R wlen x pref)

/-- **Decision Collapse (`P = NP` prefix-decision form):** every `PolyVerifiable` relation in `PF`
admits a `PF.InPolyPred` prefix-extension decider. -/
def DecisionCollapse (PF : PolyFamily) : Prop :=
  ∀ R ck, PolyVerifiable PF R ck →
    ∃ oracle : List Bool → List Bool → Bool,
      PF.InPolyPred oracle ∧ ∀ x, DecidesPrefixSat R ck.eval x (oracle x)

/-- **Search Collapse:** every `PolyVerifiable` relation in `PF` admits a `PF.InPoly` witness
finder returning a valid length-matched witness whenever one exists. -/
def SearchCollapse (PF : PolyFamily) : Prop :=
  ∀ R ck, PolyVerifiable PF R ck →
    ∃ solve : List Bool → List Bool,
      PF.InPoly solve ∧
      ∀ x, (∃ w, w.length = ck.eval x.length ∧ R x w = true) →
        (solve x).length = ck.eval x.length ∧ R x (solve x) = true

/-- Explicit brute-force `PrefixSat` decider over all remaining suffixes of length
`wlen x.length - pref.length` (`0` axioms). -/
def brutePrefixOracle (R : List Bool → List Bool → Bool) (wlen : Nat → Nat)
    (x pref : List Bool) : Bool :=
  (allBits (wlen x.length - pref.length)).any (fun suf => R x (pref ++ suf))

/-- `brutePrefixOracle` constructively decides `PrefixSat R wlen x` for every valid prefix. -/
theorem brutePrefixOracle_decides (R : List Bool → List Bool → Bool) (wlen : Nat → Nat)
    (x : List Bool) : DecidesPrefixSat R wlen x (brutePrefixOracle R wlen x) := by
  intro pref hLe
  constructor
  · intro hAny
    match Becoming.ListTests.any_true_iff.mp hAny with
    | ⟨suf, hMem, hR⟩ =>
      have hSufLen : suf.length = wlen x.length - pref.length := (mem_allBits_iff_length suf).mp hMem
      have hTotal : (pref ++ suf).length = wlen x.length :=
        (Becoming.ListTests.length_append pref suf).trans
          ((congrArg (pref.length + ·) hSufLen).trans (Becoming.add_sub_of_le hLe))
      exact ⟨suf, hTotal, hR⟩
  · intro ⟨suf, hTotal, hR⟩
    have hAdd : pref.length + suf.length = wlen x.length :=
      (Becoming.ListTests.length_append pref suf).symm.trans hTotal
    have hSufLen : suf.length = wlen x.length - pref.length :=
      Becoming.Naturals.add_left_cancel (k := pref.length)
        (hAdd.trans (Becoming.add_sub_of_le hLe).symm)
    exact Becoming.ListTests.any_true_iff.mpr ⟨suf, (mem_allBits_iff_length suf).mpr hSufLen, hR⟩

/-- `PolyLenFamily` constructively inhabits `DecisionCollapse` (proving non-vacuity with `0` axioms). -/
theorem polyLenFamily_prefixes (R : List Bool → List Bool → Bool) (ck : PolyClock) :
    ∃ oracle, PolyLenFamily.InPolyPred oracle ∧ ∀ x, DecidesPrefixSat R ck.eval x (oracle x) :=
  ⟨brutePrefixOracle R ck.eval, trivial, brutePrefixOracle_decides R ck.eval⟩

/-- Specialize the unconditional brute-force model witness to the abstract interface.
Membership is not needed here because the model admits *every* predicate. -/
def polyLenFamily_decisionCollapse : DecisionCollapse PolyLenFamily :=
  fun R ck _ => polyLenFamily_prefixes R ck

/-! ## 2. Constructive Search-to-Decision Self-Reduction -/

/-- Shifting a single bit from the head of the suffix onto the end of the prefix (`0` axioms). -/
theorem append_cons_eq (pref : List Bool) (b : Bool) (rest : List Bool) :
    pref ++ b :: rest = (pref ++ [b]) ++ rest :=
  (Becoming.ListTests.append_assoc pref [b] rest).symm

/-- Core inductive invariant for `findWitness`: preserving `PrefixSat` bit-by-bit yields an exact
accepted witness of length `wlen x.length` (`0` axioms, zero `Classical.choice`). -/
theorem findWitness_preserves_prefixSat
    {R : List Bool → List Bool → Bool} {wlen : Nat → Nat} {x : List Bool}
    {oracle : List Bool → Bool}
    (hDec : DecidesPrefixSat R wlen x oracle) :
    ∀ (k : Nat) (pref : List Bool),
      pref.length + k = wlen x.length →
      PrefixSat R wlen x pref →
      (findWitness oracle k pref).length = wlen x.length ∧
      R x (findWitness oracle k pref) = true
  | 0, pref, hLen, ⟨suf, hSufLen, hR⟩ =>
    have hPrefLen : pref.length = wlen x.length := (Nat.add_zero pref.length).symm.trans hLen
    have hSufZero : suf.length = 0 :=
      Becoming.Naturals.add_left_cancel (k := pref.length)
        ((Becoming.ListTests.length_append pref suf).symm.trans
          (hSufLen.trans (hPrefLen.symm.trans (Nat.add_zero pref.length).symm)))
    have hSufNil : suf = [] := Becoming.nil_of_length_zero hSufZero
    have hEq : pref ++ suf = pref :=
      (congrArg (pref ++ ·) hSufNil).trans (Becoming.ListTests.append_nil pref)
    ⟨hPrefLen, hEq ▸ hR⟩
  | k + 1, pref, hLen, hSat => by
    have hNextLen : ∀ b : Bool, (pref ++ [b]).length + k = wlen x.length := fun b =>
      (congrArg (· + k) (Becoming.ListTests.length_append pref [b])).trans
        (((Nat.add_assoc pref.length 1 k).trans
          (congrArg (pref.length + ·) (Nat.add_comm 1 k))).trans hLen)
    have hNextLe : ∀ b : Bool, (pref ++ [b]).length ≤ wlen x.length := fun b =>
      Nat.le_trans (Nat.le_add_right (pref ++ [b]).length k) (Nat.le_of_eq (hNextLen b))
    show (findWitness oracle k (match oracle (pref ++ [true]) with
          | true => pref ++ [true]
          | false => pref ++ [false])).length = wlen x.length ∧
      R x (findWitness oracle k (match oracle (pref ++ [true]) with
           | true => pref ++ [true]
           | false => pref ++ [false])) = true
    cases hOr : oracle (pref ++ [true]) with
    | true =>
      exact findWitness_preserves_prefixSat hDec k (pref ++ [true]) (hNextLen true)
        ((hDec (pref ++ [true]) (hNextLe true)).mp hOr)
    | false =>
      have hFalseSat : PrefixSat R wlen x (pref ++ [false]) :=
        match hSat with
        | ⟨[], hSufLen, _⟩ =>
          have hEq : pref.length = pref.length + (k + 1) :=
            (congrArg List.length (Becoming.ListTests.append_nil pref)).symm.trans
              (hSufLen.trans hLen.symm)
          absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k))
            (Nat.le_of_eq hEq.symm)) (Nat.lt_irrefl pref.length)
        | ⟨true :: rest, hSufLen, hR⟩ =>
          have hShift : pref ++ true :: rest = (pref ++ [true]) ++ rest :=
            append_cons_eq pref true rest
          have hTrueSat : PrefixSat R wlen x (pref ++ [true]) :=
            ⟨rest, (congrArg List.length hShift).symm.trans hSufLen, hShift ▸ hR⟩
          have hTrueOr : oracle (pref ++ [true]) = true :=
            (hDec (pref ++ [true]) (hNextLe true)).mpr hTrueSat
          Bool.noConfusion (hOr.symm.trans hTrueOr)
        | ⟨false :: rest, hSufLen, hR⟩ =>
          have hShift : pref ++ false :: rest = (pref ++ [false]) ++ rest :=
            append_cons_eq pref false rest
          ⟨rest, (congrArg List.length hShift).symm.trans hSufLen, hShift ▸ hR⟩
      exact findWitness_preserves_prefixSat hDec k (pref ++ [false]) (hNextLen false) hFalseSat

/-- **Constructive Search-to-Decision Self-Reduction (`search_from_decision_prefix`):**
Whenever `oracle` decides `PrefixSat R wlen x` on prefixes up to `wlen x.length` and some witness
exists, `findWitness oracle (wlen x.length) []` constructively outputs an accepted witness of
exact length `wlen x.length`. -/
theorem search_from_decision_prefix
    {R : List Bool → List Bool → Bool} {wlen : Nat → Nat} {x : List Bool}
    {oracle : List Bool → Bool}
    (hDec : DecidesPrefixSat R wlen x oracle)
    (hEx : ∃ w, w.length = wlen x.length ∧ R x w = true) :
    let w := findWitness oracle (wlen x.length) []
    w.length = wlen x.length ∧ R x w = true :=
  match hEx with
  | ⟨w₀, hLen, hR⟩ =>
    findWitness_preserves_prefixSat hDec (wlen x.length) [] (Nat.zero_add (wlen x.length))
      ⟨w₀, hLen, hR⟩

/-- Decision collapse inside `PF` implies full search collapse inside `PF` via `poly_prefix_loop`. -/
theorem decisionCollapse_implies_searchCollapse (PF : PolyFamily)
    (hDec : DecisionCollapse PF) : SearchCollapse PF :=
  fun R ck hVer =>
    match hDec R ck hVer with
    | ⟨oracle, hOrPoly, hOrDec⟩ =>
      ⟨fun x => findWitness (oracle x) (ck.eval x.length) [],
       PF.poly_prefix_loop oracle ck hOrPoly,
       fun x hEx => search_from_decision_prefix (hOrDec x) hEx⟩

/-! ## 3. Collapse of Worst-Case & Average-Case One-Way Causal Asymmetry (`P = NP ⇒ ¬∃ OWF`) -/

/-- Decidable preimage relation for a causal forward map `f`: `PreimageRel f y x = decide (f x = y)`. -/
def PreimageRel (f : List Bool → List Bool) (y x : List Bool) : Bool :=
  decide (f x = y)

set_option genInjectivity false in
/-- Equal output lengths imply equal input lengths. A polynomial clock bounds the delimited
preimage payload; the exact unpadded length need not be computed from the image. -/
structure CausalForwardMap (PF : PolyFamily) where
  fn : List Bool → List Bool
  inPoly : PF.InPoly fn
  lenReflect : ∀ x z, (fn x).length = (fn z).length → x.length = z.length
  bounded : ∃ ck : PolyClock, ∀ x, x.length + 1 ≤ ck.eval (fn x).length

def CausalForwardMap.ofLengthPreserving {PF : PolyFamily} (f : List Bool → List Bool)
    (member : PF.InPoly f) (preserves : ∀ x, (f x).length = x.length) : CausalForwardMap PF :=
  ⟨f, member, fun x z eq => (preserves x).symm.trans (eq.trans (preserves z)),
   ⟨⟨1, 1⟩, fun x => Nat.le_of_eq (congrArg (· + 1) (((Nat.one_mul _).trans
     ((Nat.one_mul _).trans (preserves x))).symm))⟩⟩

def CausalForwardMap.id (PF : PolyFamily) : CausalForwardMap PF :=
  .ofLengthPreserving _ PF.poly_id (fun _ => rfl)

def CausalForwardMap.comp {PF : PolyFamily} (M₂ M₁ : CausalForwardMap PF) : CausalForwardMap PF where
  fn := fun x => M₂.fn (M₁.fn x)
  inPoly := PF.poly_comp _ _ M₂.inPoly M₁.inPoly
  lenReflect := fun x z eq => M₁.lenReflect x z (M₂.lenReflect _ _ eq)
  bounded := by
    obtain ⟨first, bound₁⟩ := M₁.bounded
    obtain ⟨second, bound₂⟩ := M₂.bounded
    obtain ⟨c, d, bound⟩ := polyBound_comp first.eval_polyBound second.eval_polyBound
    refine ⟨⟨c, d⟩, fun x => Nat.le_trans (bound₁ x) (Nat.le_trans ?_ (bound _))⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (pow_le_pow_base
      (Nat.le_trans (Nat.le_succ _) (bound₂ (M₁.fn x))) first.deg)) _

/-- **Prefix Oracle Inverts Forward Map (`prefix_oracle_inverts_forward_map`):**
Given any `PrefixSat` decider for `PreimageRel f` with input-length recovery `inLen`,
`findWitness` constructs an explicit inverter returning a length-matched valid preimage for every `x`. -/
theorem prefix_oracle_inverts_forward_map
    {f : List Bool → List Bool} {outLen inLen : Nat → Nat}
    (hReg : ∀ x, (f x).length = outLen x.length)
    (hInvLen : ∀ n, inLen (outLen n) = n)
    {oracle : List Bool → List Bool → Bool}
    (hDec : ∀ y, DecidesPrefixSat (PreimageRel f) inLen y (oracle y)) :
    let inv := fun y => findWitness (oracle y) (inLen y.length) []
    ∀ x, (inv (f x)).length = x.length ∧ f (inv (f x)) = f x := by
  intro inv x
  have hLenX : inLen (f x).length = x.length :=
    (congrArg inLen (hReg x)).trans (hInvLen x.length)
  have hEx : ∃ w, w.length = inLen (f x).length ∧ PreimageRel f (f x) w = true :=
    ⟨x, hLenX.symm, Becoming.ListTests.decide_true_iff.mpr rfl⟩
  have hFound := search_from_decision_prefix (hDec (f x)) hEx
  exact ⟨hFound.1.trans hLenX, Becoming.ListTests.decide_true_iff.mp hFound.2⟩

/-- **Worst-Case One-Way Causal Map:** no `inv ∈ PF.InPoly` inverts `M.fn` into a length-matched
valid preimage on all inputs. -/
def WorstCaseOneWay (PF : PolyFamily) (M : CausalForwardMap PF) : Prop :=
  ∀ inv, PF.InPoly inv → ¬ ∀ x, (inv (M.fn x)).length = x.length ∧ M.fn (inv (M.fn x)) = M.fn x

/-- Exact count of length-`n` inputs whose image under `f` is inverted by `inv`. -/
def hitsCount (f inv : List Bool → List Bool) (n : Nat) : Nat :=
  ((allBits n).filter (fun x => decide (f (inv (f x)) = f x))).length

/-- A fixed strict success ceiling against each uniform inverter at all sufficiently large
lengths; its threshold may depend on the inverter. Not a negligible-success assumption. -/
def AverageCaseOneWay (PF : PolyFamily) (M : CausalForwardMap PF) (num denom : Nat) : Prop :=
  num < denom ∧ ∀ inv, PF.InPoly inv → ∃ start : Nat, ∀ n, start ≤ n →
    hitsCount M.fn inv n * denom ≤ (allBits n).length * num

theorem averageCaseOneWay_iff (PF : PolyFamily) (M : CausalForwardMap PF) (num denom : Nat) :
    AverageCaseOneWay PF M num denom ↔ num < denom ∧ ∀ inv, PF.InPoly inv → ∃ start : Nat,
      ∀ n, start ≤ n → hitsCount M.fn inv n * denom ≤ (allBits n).length * num := Iff.rfl

/-- Any everywhere-exact preimage inverter hits all `2 ^ n` inputs in `allBits n`. -/
theorem hitsCount_eq_all_of_perfect_inverter {f inv : List Bool → List Bool}
    (hInv : ∀ x, f (inv (f x)) = f x) (n : Nat) :
    hitsCount f inv n = (allBits n).length ∧ hitsCount f inv n = 2 ^ n :=
  have hFilt : (allBits n).filter (fun x => decide (f (inv (f x)) = f x)) = allBits n :=
    Becoming.ListTests.filter_of_all (fun x _ => Becoming.ListTests.decide_true_iff.mpr (hInv x))
  have hEq : hitsCount f inv n = (allBits n).length := congrArg List.length hFilt
  ⟨hEq, hEq.trans (allBits_length n)⟩

/-- Average-case one-wayness is strictly at least as strong as worst-case one-wayness. -/
theorem averageCaseOneWay_implies_worstCaseOneWay {PF : PolyFamily} {M : CausalForwardMap PF}
    {num denom : Nat} (hAvg : AverageCaseOneWay PF M num denom) : WorstCaseOneWay PF M := by
  intro inv hInvPoly hPerfect
  match hAvg.2 inv hInvPoly with
  | ⟨n, hBound⟩ =>
    have hHits := hitsCount_eq_all_of_perfect_inverter (fun x => (hPerfect x).2) n
    have hLe : 2 ^ n * denom ≤ 2 ^ n * num := by
      have h1 := hBound n (Nat.le_refl n)
      rw [hHits.2, allBits_length n] at h1
      exact h1
    have hGt : 2 ^ n * num < 2 ^ n * denom :=
      Becoming.Naturals.mul_lt_mul_of_pos (Becoming.Naturals.two_pow_pos n) hAvg.1
    exact Nat.not_le_of_gt hGt hLe

/-- Under `SearchCollapse PF`, NO worst-case one-way causal map exists in `PF`. -/
theorem searchCollapse_kills_worst_case_owf (PF : PolyFamily)
    (hSearch : SearchCollapse PF) (M : CausalForwardMap PF) :
    ¬ WorstCaseOneWay PF M := by
  intro hOWF
  obtain ⟨ck, bound⟩ := M.bounded
  let forward := fun w => M.fn (readPayload w)
  obtain ⟨solve, hPoly, hSolve⟩ := hSearch _ ck
    (PF.poly_preimage_pred forward (PF.poly_comp _ _ M.inPoly PF.poly_read))
  apply hOWF _ (PF.poly_comp readPayload solve PF.poly_read hPoly)
  intro x
  let k := ck.eval (M.fn x).length - (x.length + 1)
  have hLen : (List.replicate k false ++ true :: x).length = ck.eval (M.fn x).length :=
    (Becoming.ListTests.length_append _ _).trans ((congrArg (· + (x.length + 1))
      (replicate_length false k)).trans (Becoming.Naturals.sub_add_cancel (bound x)))
  have found := hSolve (M.fn x) ⟨_, hLen, Becoming.ListTests.decide_true_iff.mpr
    (congrArg M.fn (readPayload_padded k x))⟩
  have image := Becoming.ListTests.decide_true_iff.mp found.2
  exact ⟨M.lenReflect _ _ (congrArg List.length image), image⟩

/-- **Decision Collapse Kills Worst-Case OWF (`collapse_kills_worst_case_owf`):**
Under `DecisionCollapse PF` (`P = NP`), no worst-case one-way causal forward map exists. -/
theorem collapse_kills_worst_case_owf (PF : PolyFamily)
    (hDec : DecisionCollapse PF) (M : CausalForwardMap PF) :
    ¬ WorstCaseOneWay PF M :=
  searchCollapse_kills_worst_case_owf PF (decisionCollapse_implies_searchCollapse PF hDec) M

/-- Under `SearchCollapse PF`, NO average-case one-way causal map exists in `PF`. -/
theorem searchCollapse_kills_average_case_owf (PF : PolyFamily)
    (hSearch : SearchCollapse PF) (M : CausalForwardMap PF) :
    ∀ num denom, ¬ AverageCaseOneWay PF M num denom :=
  fun _ _ hAvg =>
    searchCollapse_kills_worst_case_owf PF hSearch M
      (averageCaseOneWay_implies_worstCaseOneWay hAvg)

/-- **Decision Collapse Kills Average-Case OWF (`collapse_kills_average_case_owf`):**
Under `DecisionCollapse PF`, every causal forward map has a `Poly` inverter achieving
`hitsCount = 2 ^ n` for every `n`, refuting average-case one-way causal asymmetry. -/
theorem collapse_kills_average_case_owf (PF : PolyFamily)
    (hDec : DecisionCollapse PF) (M : CausalForwardMap PF) :
    ∀ num denom, ¬ AverageCaseOneWay PF M num denom :=
  searchCollapse_kills_average_case_owf PF (decisionCollapse_implies_searchCollapse PF hDec) M

/-! ### Concrete Forward Map Witnesses & Genuine Information-Erasure Wall -/

/-- Concrete reversible bit-flipping causal forward map `x ↦ x.map (!·)`. -/
def bitFlipMap (x : List Bool) : List Bool :=
  x.map (fun b => !b)

/-- `bitFlipMap` is involutive (its own exact inverse). -/
theorem bitFlipMap_involutive : ∀ x : List Bool, bitFlipMap (bitFlipMap x) = x
  | [] => rfl
  | b :: xs =>
    show (!(!b)) :: bitFlipMap (bitFlipMap xs) = b :: xs from
      congr (congrArg List.cons (Becoming.ListTests.not_not b)) (bitFlipMap_involutive xs)

/-- Concrete non-vacuous reversible `CausalForwardMap` witness in `PolyLenFamily`. -/
def bitFlipCausalMap : CausalForwardMap PolyLenFamily :=
  .ofLengthPreserving bitFlipMap (⟨fun n => n, polyBound_id, fun x => Nat.le_of_eq (Becoming.length_map (fun b => !b) x)⟩) (fun x => Becoming.length_map (fun b => !b) x)

/-- **General Information-Erasure Obstruction (`merged_forward_refutes_exact_inverse`):**
Whenever a forward map `f` merges two distinct inputs `x₁ ≠ x₂` (`f x₁ = f x₂`), NO function `inv`
(of any complexity!) recovers `x` uniquely from `f x`, routed directly through
`Becoming.Kernel.Modal.merged_reads_alike`. -/
theorem merged_forward_refutes_exact_inverse {α β : Type} (f : α → β) {x₁ x₂ : α}
    (hNe : x₁ ≠ x₂) (hMerge : f x₁ = f x₂) :
    ¬ ∃ inv : β → α, ∀ x, inv (f x) = x :=
  fun ⟨inv, hInv⟩ =>
    hNe (Becoming.Kernel.Modal.merged_reads_alike
      (reads := @Eq α) (same := @Eq α)
      (fun _ _ _ ha hb => ha.symm.trans hb)
      (judge := inv) hMerge (hInv x₁) (hInv x₂))

/-- 2-to-1 head-dropping erasure map: drops the leading bit of every non-empty bitstring. -/
def dropHead : List Bool → List Bool
  | [] => []
  | _ :: xs => xs

/-- **Information Erasure Wall (`erasure_not_uniquely_recoverable`):**
`dropHead` merges `[true] ≠ [false]` onto `[]`, refuting any exact unique inverse `inv`
via `Becoming.Kernel.Modal.merged_reads_alike`. -/
theorem erasure_not_uniquely_recoverable :
    ([true] : List Bool) ≠ [false] ∧
    dropHead [true] = dropHead [false] ∧
    ¬ ∃ inv : List Bool → List Bool, ∀ x, inv (dropHead x) = x :=
  have hNe : ([true] : List Bool) ≠ [false] := fun h => Bool.noConfusion (List.cons.inj h).1
  ⟨hNe, rfl, merged_forward_refutes_exact_inverse dropHead hNe rfl⟩

/-- Length-preserving 2-to-1 head-erasing map: overwrites the leading bit with `false`. -/
def eraseHead : List Bool → List Bool
  | [] => []
  | _ :: xs => false :: xs

/-- `eraseHead` preserves bitstring length on all inputs. -/
theorem eraseHead_length : ∀ x : List Bool, (eraseHead x).length = x.length
  | [] => rfl
  | _ :: _ => rfl

/-- `eraseHead` is idempotent: `eraseHead (eraseHead x) = eraseHead x`. -/
theorem eraseHead_idempotent : ∀ x : List Bool, eraseHead (eraseHead x) = eraseHead x
  | [] => rfl
  | _ :: _ => rfl

/-- Concrete 2-to-1 information-erasing `CausalForwardMap` in `PolyLenFamily`. -/
def eraseHeadCausalMap : CausalForwardMap PolyLenFamily :=
  .ofLengthPreserving eraseHead (⟨fun n => n, polyBound_id, fun x => Nat.le_of_eq (eraseHead_length x)⟩) (eraseHead_length)

/-- **Preimage Recovery vs. Unique Erasure Recovery (`eraseHead_preimage_recoverable_but_not_unique`):**
`eraseHeadCausalMap` admits an exact `PolyLenFamily` preimage inverter (`inv := id` returns a
length-matched valid preimage `x'` with `eraseHead x' = eraseHead x`), YET genuine information
erasure makes unique input recovery impossible (`¬ ∃ inv, ∀ x, inv (eraseHead x) = x`). -/
theorem eraseHead_preimage_recoverable_but_not_unique :
    (∃ inv, PolyLenFamily.InPoly inv ∧
      ∀ x, (inv (eraseHeadCausalMap.fn x)).length = x.length ∧
           eraseHeadCausalMap.fn (inv (eraseHeadCausalMap.fn x)) = eraseHeadCausalMap.fn x) ∧
    (¬ ∃ inv : List Bool → List Bool, ∀ x, inv (eraseHeadCausalMap.fn x) = x) :=
  have hNe : ([true] : List Bool) ≠ [false] := fun h => Bool.noConfusion (List.cons.inj h).1
  ⟨⟨fun x => x, PolyLenFamily.poly_id, fun x => ⟨eraseHead_length x, eraseHead_idempotent x⟩⟩,
   merged_forward_refutes_exact_inverse eraseHead hNe rfl⟩

/-! ### Collapse of Bounded Causal-Seed Reconstruction (`collapse_inverts_kt_seed`) -/

/-- Decidable verification relation for a bitstring causal generator `gen` at step horizon `t`. -/
def KtGenRel (gen : List Bool → Nat → List Bool) (t : Nat) (y seed : List Bool) : Bool :=
  decide (gen seed t = y)

/-- `y` is generated within `t` steps by `gen` from a causal bitstring seed of length `k`. -/
def KtBitBounded (gen : List Bool → Nat → List Bool) (t k : Nat) (y : List Bool) : Prop :=
  ∃ seed, seed.length = k ∧ gen seed t = y

/-- Recover a valid seed of the prescribed clock length for the supplied PF generator at
fixed fuel. This does not compute minimum Kolmogorov complexity. -/
theorem collapse_inverts_kt_seed_poly (PF : PolyFamily) (hDec : DecisionCollapse PF)
    (gen : List Bool → Nat → List Bool) (t : Nat) (ck : PolyClock)
    (hGenPoly : PF.InPoly (fun seed => gen seed t)) :
    ∃ recover : List Bool → List Bool, PF.InPoly recover ∧
      ∀ y, (∃ seed, seed.length = ck.eval y.length ∧ gen seed t = y) →
        (recover y).length = ck.eval y.length ∧ gen (recover y) t = y := by
  match decisionCollapse_implies_searchCollapse PF hDec (KtGenRel gen t) ck
      (PF.poly_preimage_pred _ hGenPoly) with
  | ⟨recover, hRecPoly, hSolve⟩ =>
    refine ⟨recover, hRecPoly, fun y ⟨seed, hLen, hEq⟩ => ?_⟩
    have hRes := hSolve y ⟨seed, hLen, Becoming.ListTests.decide_true_iff.mpr hEq⟩
    exact ⟨hRes.1, Becoming.ListTests.decide_true_iff.mp hRes.2⟩

/-- **Causal-Seed Inversion Collapse (`collapse_inverts_kt_seed`):**
For any bitstring-encoded causal generator `gen` with `gen · t ∈ PF.InPoly`, static decision
collapse yields a `PF.InPoly` seed-finder reconstructing a length-`k` causal seed generating `y`
at the supplied horizon `t` whenever one exists, not a minimum Kolmogorov description. -/
theorem collapse_inverts_kt_seed (PF : PolyFamily)
    (hDec : DecisionCollapse PF)
    (gen : List Bool → Nat → List Bool) (t k : Nat)
    (hGenPoly : PF.InPoly (fun seed => gen seed t)) :
    ∃ recover : List Bool → List Bool,
      PF.InPoly recover ∧
      ∀ y, KtBitBounded gen t k y →
        (recover y).length = k ∧ gen (recover y) t = y :=
  by
    let ck : PolyClock := ⟨k, 0⟩
    obtain ⟨solve, hPoly, hSolve⟩ := collapse_inverts_kt_seed_poly PF hDec
      (fun w fuel => gen (stripPad k w) fuel) t ck (PF.poly_comp _ _ hGenPoly (PF.poly_strip k))
    refine ⟨_, PF.poly_comp _ solve (PF.poly_strip k) hPoly, ?_⟩
    intro y ⟨seed, hLen, hGen⟩
    have clock : ck.eval y.length = k + k := by rw [PolyClock.eval, Nat.pow_zero, Nat.mul_one]
    have padded : (List.replicate k false ++ seed).length = ck.eval y.length := by
      rw [Becoming.ListTests.length_append, replicate_length, hLen, clock]
    have found := hSolve y ⟨_, padded, (congrArg (fun w => gen w t) (stripPad_prefix k seed)).trans hGen⟩
    exact ⟨(stripPad_length k _).trans ((congrArg (fun n => n - k) (found.1.trans clock)).trans
      (Becoming.Naturals.add_sub_cancel _ _)), found.2⟩

/-! ## 5. Contrast Theorem: Open-Ended Diagonal Novelty Survives Static Collapse -/

/-- **Static Collapse:** inside `PF`, every `PolyVerifiable` finite-witness relation admits a
`PF`-bounded prefix decider (so constructive `findWitness` solves all static finite-witness search). -/
def StaticCollapse (PF : PolyFamily) : Prop :=
  DecisionCollapse PF

/-- Distinct stages of `Becoming.Kernel.Diagonal.unfolding` generate pairwise distinct diagonal gaps. -/
theorem unfolding_gaps_pairwise_apart :
    ∀ m n, m < n →
      ¬ ∀ x, Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding m) x =
             Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding n) x := by
  intro m n hLt
  match Becoming.gap_of_lt hLt with
  | ⟨k, hEq⟩ =>
    have hShift : n = m + 1 + k :=
      hEq.trans ((congrArg (m + ·) (Nat.add_comm k 1)).trans (Nat.add_assoc m 1 k).symm)
    rw [hShift]
    exact Becoming.Kernel.Diagonal.unfolding_unfolds.gaps_differ
      Becoming.Kernel.Diagonal.flip_moves (fun _ _ _ h1 h2 => h1.trans h2) m k

/-- No finite `L`-indexed stock of decoders covers all diagonal gaps of
`Becoming.Kernel.Diagonal.unfolding`, directly via
`Becoming.Kernel.FiniteCounting.indexed_stock_unheld`. -/
theorem unfolding_no_finite_stock (L : Nat) (r : Nat → Nat → Bool) :
    ¬ ∀ n, ∃ i, i < L ∧
        ∀ x, r i x = Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding n) x :=
  Becoming.Kernel.FiniteCounting.indexed_stock_unheld
    (same := @Eq Bool)
    (fun _ _ h => h.symm)
    (fun _ _ _ h1 h2 => h1.trans h2)
    L r (fun n => Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding n))
    unfolding_gaps_pairwise_apart

/-- **Contrast Theorem — Open-Ended Diagonal Novelty Survives Static Collapse
(`open_unfolding_survives_static_collapse`):**
Even when a world satisfies `StaticCollapse PF` — so search collapses to decision in `PF` and
every worst-case and average-case one-way causal map is eliminated — the diagonal unfolding
`Becoming.Kernel.Diagonal.unfolding` STILL:
1. satisfies `Unfolds Eq Bool.not unfolding`,
2. misses its own diagonal gap at every stage (`gap_unsaid`),
3. never returns to any earlier expressive scope (`Unfolds.never_returns`), and
4. escapes every finite `L`-indexed stock of decoders (`indexed_stock_unheld`). -/
theorem open_unfolding_survives_static_collapse (PF : PolyFamily)
    (hCol : StaticCollapse PF) :
    SearchCollapse PF ∧
    (∀ M : CausalForwardMap PF, ¬ WorstCaseOneWay PF M ∧ ∀ num denom, ¬ AverageCaseOneWay PF M num denom) ∧
    Becoming.Kernel.Diagonal.Unfolds Eq Bool.not Becoming.Kernel.Diagonal.unfolding ∧
    (∀ n, ¬ Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding n)
              (Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding n))) ∧
    (∀ n k, ¬ ∀ g, Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding (n + 1 + k)) g →
                   Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding n) g) ∧
    (∀ (L : Nat) (r : Nat → Nat → Bool),
      ¬ ∀ n, ∃ i, i < L ∧
          ∀ x, r i x = Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding n) x) :=
  ⟨decisionCollapse_implies_searchCollapse PF hCol,
   fun M => ⟨collapse_kills_worst_case_owf PF hCol M, collapse_kills_average_case_owf PF hCol M⟩,
   Becoming.Kernel.Diagonal.unfolding_unfolds,
   fun n => Becoming.Kernel.Diagonal.gap_unsaid
     Becoming.Kernel.Diagonal.flip_moves (Becoming.Kernel.Diagonal.unfolding n),
   fun n k => Becoming.Kernel.Diagonal.unfolding_unfolds.never_returns
     Becoming.Kernel.Diagonal.flip_moves n k,
   unfolding_no_finite_stock⟩

/-- Static collapse never entails finite-stock closure of open diagonal unfolding. -/
theorem static_collapse_does_not_close_unfolding :
    ¬ (∀ PF : PolyFamily, StaticCollapse PF →
        ∃ (L : Nat) (r : Nat → Nat → Bool), ∀ n, ∃ i, i < L ∧
          ∀ x, r i x = Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding n) x) :=
  fun hClose =>
    match hClose PolyLenFamily polyLenFamily_decisionCollapse with
    | ⟨L, r, hCov⟩ => unfolding_no_finite_stock L r hCov

/-- **Constructive Compatibility Witness (`static_collapse_compatible_with_open_unfolding`):**
Exhibits a concrete, non-trivial constructive model (`PolyLenFamily`, excluding `expPad`) in which
BOTH full static collapse (eliminating all worst-case and average-case one-way causal maps) AND
infinite open-ended diagonal unfolding hold simultaneously (`0` axioms). -/
theorem static_collapse_compatible_with_open_unfolding :
    ∃ PF : PolyFamily,
      StaticCollapse PF ∧
      ¬ PF.InPoly expPad ∧
      SearchCollapse PF ∧
      (∀ M : CausalForwardMap PF, ¬ WorstCaseOneWay PF M ∧ ∀ num denom, ¬ AverageCaseOneWay PF M num denom) ∧
      Becoming.Kernel.Diagonal.Unfolds Eq Bool.not Becoming.Kernel.Diagonal.unfolding ∧
      (∀ n, ¬ Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding n)
                (Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding n))) ∧
      (∀ n k, ¬ ∀ g, Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding (n + 1 + k)) g →
                     Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding n) g) ∧
      (∀ (L : Nat) (r : Nat → Nat → Bool),
        ¬ ∀ n, ∃ i, i < L ∧
            ∀ x, r i x = Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding n) x) :=
  ⟨PolyLenFamily,
   polyLenFamily_decisionCollapse,
   expPad_not_in_polyLenFamily,
   open_unfolding_survives_static_collapse PolyLenFamily polyLenFamily_decisionCollapse⟩

end ComputationalArrow.CausalAsymmetry
