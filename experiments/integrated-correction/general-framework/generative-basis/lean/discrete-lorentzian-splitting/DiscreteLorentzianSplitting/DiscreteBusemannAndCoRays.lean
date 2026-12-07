import Becoming.CoreHelpers
import Becoming.Kernel.Modal

/-!
# Discrete Busemann Functions, Steepness, and Co-Ray Gluing (`DiscreteLorentzianSplitting.DiscreteBusemannAndCoRays`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.CoreHelpers` and
`Becoming.Kernel.Modal` without `Mathlib`, `Std`, `Lean`, `propext`, `Classical.choice`,
`Quot.sound`, `sorry`, `admit`, or `axiom`.

Formalizes the discrete Lorentzian Busemann apparatus over an integer-valued `SignedCausalSpace`:
1. **Constructive `0`-axiom `Int` ring & order kernel (`posPart`, `negPart`, `int_add_comm`, `int_add_assoc`, `int_add_le_add_both`, `int_neg_le_neg_of_le`):**
   Every `Int` ring and linear-order lemma reduces to `Nat` arithmetic with empty axiom set `[]`.
2. **Causal and proper-time space (`SignedCausalSpace`, `IsCompleteTimelikeLine`, `IsFutureTimelikeRay`, `IsPastTimelikeRay`):**
   Models a causal preorder `le` equipped with integer time separation `tau` obeying non-negativity
   on causal pairs, vanishing on self-pairs, and the reverse triangle inequality
   `tau x y + tau y z ≤ tau x z`.
3. **Busemann approximations & monotonicity (`bPlusApprox`, `bMinusApprox`, `bPlusApprox_antitone`, `bMinusApprox_monotone`):**
   Proves `bPlusApprox S γ x r := r - tau x (γ r)` is antitone in `r` and
   `bMinusApprox S γ x r := tau (γ (-r)) x - r` is monotone in `r` directly from the reverse
   triangle inequality.
4. **Sandwich & vanishing gap on the line (`bMinusApprox_le_bPlusApprox`, `busemann_gap_vanishes_on_line`):**
   Establishes `bMinusApprox S γ x r₁ ≤ bPlusApprox S γ x r₂` on every causally bracketed point
   and proves both Busemann approximations equal the line parameter `t` (gap `0`) along `γ t`.
5. **Steepness (`busemann_steep_time_function`):**
   Proves both `bPlusApprox · r` and `bMinusApprox · r` are `1`-steep discrete time functions:
   `le x y → f x + tau x y ≤ f y`.
6. **Co-ray gluing (`gluedLine`, `zero_gap_glues_complete_line`):**
   Glues any past `b⁻`-calibrated co-ray and future `b⁺`-calibrated co-ray meeting at a zero-gap
   point `x` into a complete integer timelike line `Int → X` passing through `x`.
-/

namespace DiscreteLorentzianSplitting

open Becoming

/-! ## 1. `0`-Axiom `Int` Normal-Form Kernel -/

def posPart : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def negPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

theorem subNatNat_of_le {m n : Nat} (h : n ≤ m) : Int.subNatNat m n = Int.ofNat (m - n) := by
  change (match n - m with | 0 => Int.ofNat (m - n) | k + 1 => Int.negSucc k) = _
  rw [sub_eq_zero_of_le h]

theorem int_eq_subNatNat : ∀ x : Int, x = Int.subNatNat (posPart x) (negPart x)
  | Int.ofNat n =>
    (congrArg Int.ofNat (Nat.sub_zero n).symm).trans (subNatNat_of_le (Nat.zero_le n)).symm
  | Int.negSucc _ => rfl

theorem int_ofNat_eq_subNatNat (n : Nat) : Int.ofNat n = Int.subNatNat n 0 :=
  int_eq_subNatNat (Int.ofNat n)

theorem subNatNat_of_lt {m n : Nat} (h : m < n) :
    ∃ k, n = m + (k + 1) ∧ Int.subNatNat m n = Int.negSucc k := by
  cases hd : n - m with
  | zero =>
    have hEq : n = m :=
      (add_sub_of_le (Nat.le_of_lt h)).symm.trans ((congrArg (m + ·) hd).trans (Nat.add_zero m))
    exact absurd (hEq ▸ h) (Nat.lt_irrefl n)
  | succ k =>
    refine ⟨k, (add_sub_of_le (Nat.le_of_lt h)).symm.trans (congrArg (m + ·) hd), ?_⟩
    change (match n - m with | 0 => Int.ofNat (m - n) | j + 1 => Int.negSucc j) = Int.negSucc k
    rw [hd]

theorem nat_lt_add_succ (x k : Nat) : ¬ (x + (k + 1) ≤ x) := by
  intro h
  have h1 : x + 1 ≤ x + (1 + k) := Nat.add_le_add_left (Nat.le_add_right 1 k) x
  have h2 : x + (1 + k) = x + (k + 1) := congrArg (x + ·) (Nat.add_comm 1 k)
  exact Nat.not_succ_le_self x (Nat.le_trans (h2 ▸ h1) h)

theorem subNatNat_eq_of_add_eq {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    obtain ⟨k₁, hb, hS₁⟩ := subNatNat_of_lt hab
    rw [hS₁]
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      obtain ⟨k₂, hd, hS₂⟩ := subNatNat_of_lt hcd
      rw [hS₂]
      rw [hb, hd] at h
      have h1 : (a + c) + (k₂ + 1) = (a + c) + (k₁ + 1) := by
        calc (a + c) + (k₂ + 1) = a + (c + (k₂ + 1)) := Nat.add_assoc a c (k₂ + 1)
          _ = c + (a + (k₁ + 1)) := h
          _ = (c + a) + (k₁ + 1) := (Nat.add_assoc c a (k₁ + 1)).symm
          _ = (a + c) + (k₁ + 1) := congrArg (· + (k₁ + 1)) (Nat.add_comm c a)
      exact congrArg Int.negSucc (Nat.succ.inj (Naturals.add_left_cancel h1)).symm
    | inr hdc =>
      rw [hb] at h
      have hLe : (a + c) + (k₁ + 1) ≤ a + c := by
        calc (a + c) + (k₁ + 1) = (c + a) + (k₁ + 1) := congrArg (· + (k₁ + 1)) (Nat.add_comm a c)
          _ = c + (a + (k₁ + 1)) := Nat.add_assoc c a (k₁ + 1)
          _ = a + d := h.symm
          _ ≤ a + c := Nat.add_le_add_left hdc a
      exact absurd hLe (nat_lt_add_succ (a + c) k₁)
  | inr hba =>
    rw [subNatNat_of_le hba]
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      obtain ⟨k₂, hd, _⟩ := subNatNat_of_lt hcd
      rw [hd] at h
      have hLe : (c + a) + (k₂ + 1) ≤ c + a := by
        calc (c + a) + (k₂ + 1) = (a + c) + (k₂ + 1) := congrArg (· + (k₂ + 1)) (Nat.add_comm c a)
          _ = a + (c + (k₂ + 1)) := Nat.add_assoc a c (k₂ + 1)
          _ = c + b := h
          _ ≤ c + a := Nat.add_le_add_left hba c
      exact absurd hLe (nat_lt_add_succ (c + a) k₂)
    | inr hdc =>
      rw [subNatNat_of_le hdc]
      have hEq : (a - b) + (b + d) = (c - d) + (b + d) := by
        calc (a - b) + (b + d) = ((a - b) + b) + d := (Nat.add_assoc (a - b) b d).symm
          _ = a + d := congrArg (· + d) (Naturals.sub_add_cancel hba)
          _ = c + b := h
          _ = ((c - d) + d) + b := congrArg (· + b) (Naturals.sub_add_cancel hdc).symm
          _ = (c - d) + (d + b) := Nat.add_assoc (c - d) d b
          _ = (c - d) + (b + d) := congrArg ((c - d) + ·) (Nat.add_comm d b)
      exact congrArg Int.ofNat (add_right_cancel (b + d) hEq)

theorem int_add_subNatNat (a b c d : Nat) :
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    obtain ⟨k₁, hb, hS₁⟩ := subNatNat_of_lt hab
    rw [hS₁]
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      obtain ⟨k₂, hd, hS₂⟩ := subNatNat_of_lt hcd
      rw [hS₂]
      change Int.negSucc ((k₁ + k₂) + 1) = Int.subNatNat (a + c) (b + d)
      apply subNatNat_eq_of_add_eq (a := 0) (b := (k₁ + k₂ + 1) + 1)
      rw [Nat.zero_add, hb, hd]
      calc a + (k₁ + 1) + (c + (k₂ + 1))
          = (a + c) + ((k₁ + 1) + (k₂ + 1)) := by
            rw [Nat.add_assoc a (k₁ + 1), ← Nat.add_assoc (k₁ + 1) c (k₂ + 1),
                Nat.add_comm (k₁ + 1) c, Nat.add_assoc c (k₁ + 1) (k₂ + 1), ← Nat.add_assoc a c _]
        _ = (a + c) + ((k₁ + k₂ + 1) + 1) := by
            rw [Nat.add_assoc k₁ 1 (k₂ + 1), Nat.add_comm 1 (k₂ + 1), ← Nat.add_assoc k₁ (k₂ + 1) 1,
                ← Nat.add_assoc k₁ k₂ 1]
    | inr hdc =>
      rw [subNatNat_of_le hdc]
      change Int.subNatNat (c - d) (k₁ + 1) = Int.subNatNat (a + c) (b + d)
      apply subNatNat_eq_of_add_eq
      rw [hb]
      calc (c - d) + (a + (k₁ + 1) + d)
          = (c - d) + (d + (a + (k₁ + 1))) := congrArg ((c - d) + ·) (Nat.add_comm (a + (k₁ + 1)) d)
        _ = ((c - d) + d) + (a + (k₁ + 1)) := (Nat.add_assoc (c - d) d _).symm
        _ = c + (a + (k₁ + 1)) := congrArg (· + (a + (k₁ + 1))) (Naturals.sub_add_cancel hdc)
        _ = (a + c) + (k₁ + 1) := by
            rw [Nat.add_comm c (a + (k₁ + 1)), Nat.add_assoc a (k₁ + 1) c,
                Nat.add_comm (k₁ + 1) c, ← Nat.add_assoc a c (k₁ + 1)]
  | inr hba =>
    rw [subNatNat_of_le hba]
    cases Nat.lt_or_ge c d with
    | inl hcd =>
      obtain ⟨k₂, hd, hS₂⟩ := subNatNat_of_lt hcd
      rw [hS₂]
      change Int.subNatNat (a - b) (k₂ + 1) = Int.subNatNat (a + c) (b + d)
      apply subNatNat_eq_of_add_eq
      rw [hd]
      calc (a - b) + (b + (c + (k₂ + 1)))
          = ((a - b) + b) + (c + (k₂ + 1)) := (Nat.add_assoc (a - b) b _).symm
        _ = a + (c + (k₂ + 1)) := congrArg (· + (c + (k₂ + 1))) (Naturals.sub_add_cancel hba)
        _ = (a + c) + (k₂ + 1) := (Nat.add_assoc a c (k₂ + 1)).symm
    | inr hdc =>
      rw [subNatNat_of_le hdc]
      change Int.ofNat ((a - b) + (c - d)) = Int.subNatNat (a + c) (b + d)
      rw [int_ofNat_eq_subNatNat]
      apply subNatNat_eq_of_add_eq
      rw [Nat.add_zero]
      calc (a - b) + (c - d) + (b + d)
          = ((a - b) + b) + ((c - d) + d) := by
            rw [Nat.add_assoc (a - b) (c - d) (b + d), ← Nat.add_assoc (c - d) b d,
                Nat.add_comm (c - d) b, Nat.add_assoc b (c - d) d, ← Nat.add_assoc (a - b) b _]
        _ = a + c := by rw [Naturals.sub_add_cancel hba, Naturals.sub_add_cancel hdc]

theorem int_neg_subNatNat (a b : Nat) : - Int.subNatNat a b = Int.subNatNat b a := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    obtain ⟨k, hb, hS⟩ := subNatNat_of_lt hab
    rw [hS]
    change Int.ofNat (k + 1) = Int.subNatNat b a
    rw [int_ofNat_eq_subNatNat]
    apply subNatNat_eq_of_add_eq
    rw [Nat.add_zero, hb, Nat.add_comm]
    exact (Nat.add_zero _).symm
  | inr hba =>
    rw [subNatNat_of_le hba]
    cases hd : a - b with
    | zero =>
      have hEq : a = b :=
        (Naturals.sub_add_cancel hba).symm.trans ((congrArg (· + b) hd).trans (Nat.zero_add b))
      rw [hEq]
      change Int.ofNat 0 = Int.subNatNat b b
      rw [← sub_eq_zero_of_le (Nat.le_refl b)]
      exact (subNatNat_of_le (Nat.le_refl b)).symm
    | succ k =>
      have hEq : a = b + (k + 1) :=
        (Naturals.sub_add_cancel hba).symm.trans ((congrArg (· + b) hd).trans (Nat.add_comm (k + 1) b))
      change Int.negSucc k = Int.subNatNat b a
      apply subNatNat_eq_of_add_eq (a := 0) (b := k + 1)
      rw [Nat.zero_add, hEq, Nat.add_zero]

theorem int_sub_subNatNat (a b c d : Nat) :
    Int.subNatNat a b - Int.subNatNat c d = Int.subNatNat (a + d) (b + c) := by
  rw [Int.sub_eq_add_neg, int_neg_subNatNat, int_add_subNatNat]

theorem int_le_subNatNat_of_add_le {a b c d : Nat} (h : a + d ≤ c + b) :
    Int.subNatNat a b ≤ Int.subNatNat c d := by
  change (Int.subNatNat c d - Int.subNatNat a b).NonNeg
  rw [int_sub_subNatNat]
  have hLe : d + a ≤ c + b := by rw [Nat.add_comm d a]; exact h
  rw [subNatNat_of_le hLe]
  exact Int.NonNeg.mk _

theorem int_add_le_of_le_subNatNat {a b c d : Nat} (h : Int.subNatNat a b ≤ Int.subNatNat c d) :
    a + d ≤ c + b := by
  change (Int.subNatNat c d - Int.subNatNat a b).NonNeg at h
  rw [int_sub_subNatNat] at h
  cases Nat.lt_or_ge (c + b) (d + a) with
  | inl hLt =>
    obtain ⟨k, _, hS⟩ := subNatNat_of_lt hLt
    rw [hS] at h
    cases h
  | inr hGe =>
    rw [Nat.add_comm d a] at hGe
    exact hGe

theorem int_le_refl (x : Int) : x ≤ x := by
  rw [int_eq_subNatNat x]
  exact int_le_subNatNat_of_add_le (Nat.le_refl _)

theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

theorem int_zero_eq_subNatNat : (0 : Int) = Int.subNatNat 0 0 :=
  int_ofNat_eq_subNatNat 0

theorem int_le_trans {x y z : Int} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y] at hxy
  rw [int_eq_subNatNat y, int_eq_subNatNat z] at hyz
  rw [int_eq_subNatNat x, int_eq_subNatNat z]
  have h1 := int_add_le_of_le_subNatNat hxy
  have h2 := int_add_le_of_le_subNatNat hyz
  have hSum := Nat.add_le_add h1 h2
  have hL : (posPart x + negPart z) + (posPart y + negPart y) =
      (posPart x + negPart y) + (posPart y + negPart z) := by
    calc (posPart x + negPart z) + (posPart y + negPart y)
        = (posPart x + posPart y) + (negPart z + negPart y) :=
          nat_add4_swap (posPart x) (negPart z) (posPart y) (negPart y)
      _ = (posPart x + posPart y) + (negPart y + negPart z) :=
          congrArg ((posPart x + posPart y) + ·) (Nat.add_comm (negPart z) (negPart y))
      _ = (posPart x + negPart y) + (posPart y + negPart z) :=
          (nat_add4_swap (posPart x) (negPart y) (posPart y) (negPart z)).symm
  have hR : (posPart y + negPart x) + (posPart z + negPart y) =
      (posPart z + negPart x) + (posPart y + negPart y) := by
    calc (posPart y + negPart x) + (posPart z + negPart y)
        = (posPart y + posPart z) + (negPart x + negPart y) :=
          nat_add4_swap (posPart y) (negPart x) (posPart z) (negPart y)
      _ = (posPart z + posPart y) + (negPart x + negPart y) :=
          congrArg (· + (negPart x + negPart y)) (Nat.add_comm (posPart y) (posPart z))
      _ = (posPart z + negPart x) + (posPart y + negPart y) :=
          (nat_add4_swap (posPart z) (negPart x) (posPart y) (negPart y)).symm
  exact int_le_subNatNat_of_add_le
    (le_of_add_le_add_right (posPart y + negPart y) (hL ▸ hR ▸ hSum))

theorem int_le_antisymm {x y : Int} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y] at hxy hyx ⊢
  exact subNatNat_eq_of_add_eq
    (Nat.le_antisymm (int_add_le_of_le_subNatNat hxy) (int_add_le_of_le_subNatNat hyx))

theorem int_ofNat_le_of_le {m n : Nat} (h : m ≤ n) : Int.ofNat m ≤ Int.ofNat n := by
  rw [int_ofNat_eq_subNatNat, int_ofNat_eq_subNatNat]
  exact int_le_subNatNat_of_add_le (by rw [Nat.add_zero, Nat.add_zero]; exact h)

theorem int_le_of_ofNat_le {m n : Nat} (h : Int.ofNat m ≤ Int.ofNat n) : m ≤ n := by
  rw [int_ofNat_eq_subNatNat, int_ofNat_eq_subNatNat] at h
  have h1 := int_add_le_of_le_subNatNat h
  rw [Nat.add_zero, Nat.add_zero] at h1
  exact h1

theorem int_add_comm (x y : Int) : x + y = y + x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_add_subNatNat, int_add_subNatNat,
      Nat.add_comm (posPart x) (posPart y), Nat.add_comm (negPart x) (negPart y)]

theorem int_add_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_eq_subNatNat z,
      int_add_subNatNat, int_add_subNatNat, int_add_subNatNat, int_add_subNatNat,
      Nat.add_assoc (posPart x) (posPart y) (posPart z),
      Nat.add_assoc (negPart x) (negPart y) (negPart z)]

theorem int_sub_eq (a b : Int) : a - b = a + -b := Int.sub_eq_add_neg

theorem int_add_neg_cancel (x : Int) : x + -x = 0 := by
  rw [int_eq_subNatNat x, int_neg_subNatNat, int_add_subNatNat, int_zero_eq_subNatNat]
  exact subNatNat_eq_of_add_eq (by rw [Nat.add_zero, Nat.zero_add, Nat.add_comm])

theorem int_sub_self_zero (x : Int) : x - x = 0 := by
  rw [int_sub_eq, int_add_neg_cancel]

theorem int_sub_zero_eq (x : Int) : x - 0 = x := by
  rw [int_eq_subNatNat x, int_zero_eq_subNatNat, int_sub_subNatNat, Nat.add_zero, Nat.add_zero]

theorem int_zero_add_eq (x : Int) : (0 : Int) + x = x := by
  rw [int_eq_subNatNat x, int_zero_eq_subNatNat, int_add_subNatNat, Nat.zero_add, Nat.zero_add]

theorem int_add_zero_eq (x : Int) : x + (0 : Int) = x := by
  rw [int_add_comm, int_zero_add_eq]

theorem int_sub_add_cancel_eq (x y : Int) : (x - y) + y = x := by
  rw [int_sub_eq, int_add_assoc, int_add_comm (-y) y, int_add_neg_cancel, int_add_zero_eq]

theorem int_add_sub_cancel_eq (x y : Int) : (x + y) - y = x := by
  rw [int_sub_eq, int_add_assoc, int_add_neg_cancel, int_add_zero_eq]

theorem int_neg_add_eq (x y : Int) : -(x + y) = -x + -y := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y, int_add_subNatNat, int_neg_subNatNat,
      int_neg_subNatNat, int_neg_subNatNat, int_add_subNatNat]

theorem int_add_le_add_both {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  rw [int_eq_subNatNat a, int_eq_subNatNat b] at hab
  rw [int_eq_subNatNat c, int_eq_subNatNat d] at hcd
  rw [int_eq_subNatNat a, int_eq_subNatNat b, int_eq_subNatNat c, int_eq_subNatNat d,
      int_add_subNatNat, int_add_subNatNat]
  apply int_le_subNatNat_of_add_le
  have h1 := int_add_le_of_le_subNatNat hab
  have h2 := int_add_le_of_le_subNatNat hcd
  have hSum := Nat.add_le_add h1 h2
  calc (posPart a + posPart c) + (negPart b + negPart d)
      = (posPart a + negPart b) + (posPart c + negPart d) := by
        rw [Nat.add_assoc (posPart a) (posPart c), ← Nat.add_assoc (posPart c) (negPart b),
            Nat.add_comm (posPart c) (negPart b), Nat.add_assoc (negPart b) (posPart c),
            ← Nat.add_assoc (posPart a) (negPart b)]
    _ ≤ (posPart b + negPart a) + (posPart d + negPart c) := hSum
    _ = (posPart b + posPart d) + (negPart a + negPart c) := by
        rw [Nat.add_assoc (posPart b) (negPart a), ← Nat.add_assoc (negPart a) (posPart d),
            Nat.add_comm (negPart a) (posPart d), Nat.add_assoc (posPart d) (negPart a),
            ← Nat.add_assoc (posPart b) (posPart d)]

theorem int_neg_le_neg_of_le {x y : Int} (h : x ≤ y) : -y ≤ -x := by
  rw [int_eq_subNatNat x, int_eq_subNatNat y] at h ⊢
  rw [int_neg_subNatNat, int_neg_subNatNat]
  apply int_le_subNatNat_of_add_le
  have h1 := int_add_le_of_le_subNatNat h
  rw [Nat.add_comm (negPart y) (posPart x), Nat.add_comm (negPart x) (posPart y)]
  exact h1

theorem int_neg_ofNat_le_ofNat (r₁ r₂ : Nat) : - Int.ofNat r₂ ≤ Int.ofNat r₁ := by
  rw [int_ofNat_eq_subNatNat, int_ofNat_eq_subNatNat, int_neg_subNatNat]
  exact int_le_subNatNat_of_add_le (by rw [Nat.zero_add]; exact Nat.zero_le _)

theorem int_sub_neg_add_eq (a : Int) (r : Nat) : a - (- Int.ofNat r) = a + Int.ofNat r := by
  rw [Int.sub_eq_add_neg, Int.neg_neg]

theorem int_neg_ofNat_sub_neg_ofNat (r₁ r₂ : Nat) :
    (- Int.ofNat r₁) - (- Int.ofNat r₂) = Int.ofNat r₂ - Int.ofNat r₁ := by
  rw [int_ofNat_eq_subNatNat, int_ofNat_eq_subNatNat, int_neg_subNatNat, int_neg_subNatNat,
      int_sub_subNatNat, int_sub_subNatNat, Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.add_zero]

theorem int_sub_self_sub_eq (r t : Int) : r - (r - t) = t := by
  rw [int_sub_eq r (r - t), int_sub_eq r t, int_neg_add_eq, Int.neg_neg,
      ← int_add_assoc, int_add_neg_cancel, int_zero_add_eq]

theorem int_sub_neg_sub_eq (r t : Int) : (t - (-r)) - r = t := by
  rw [int_sub_eq t (-r), Int.neg_neg, int_add_sub_cancel_eq]

theorem int_rearrange_bPlus {a b c d : Int} (h : a + (b - c) ≤ d) : b - d ≤ c - a := by
  have h1 : (a + b) - c ≤ d := by
    rw [int_sub_eq b c, ← int_add_assoc, ← int_sub_eq (a + b) c] at h
    exact h
  have h2 : a + b ≤ d + c := by
    have hA := int_add_le_add_both h1 (int_le_refl c)
    rw [int_sub_add_cancel_eq] at hA
    exact hA
  have h3 : b ≤ (c + d) - a := by
    rw [int_add_comm a b, int_add_comm d c] at h2
    have hA := int_add_le_add_both h2 (int_le_refl (-a))
    rw [← int_sub_eq (b + a) a, ← int_sub_eq (c + d) a, int_add_sub_cancel_eq] at hA
    exact hA
  have h4 := int_add_le_add_both h3 (int_le_refl (-d))
  rw [← int_sub_eq b d, int_sub_eq (c + d) a,
      int_add_assoc (c + d) (-a) (-d), int_add_comm (-a) (-d), ← int_add_assoc (c + d) (-d) (-a),
      ← int_sub_eq (c + d) d, int_add_sub_cancel_eq, ← int_sub_eq c a] at h4
  exact h4

theorem int_rearrange_bMinus {a b c d : Int} (h : (c - b) + a ≤ d) : a - b ≤ d - c := by
  have h1 : (c + a) - b ≤ d := by
    rw [int_sub_eq c b, int_add_assoc c (-b) a, int_add_comm (-b) a, ← int_add_assoc c a (-b),
        ← int_sub_eq (c + a) b] at h
    exact h
  have h2 : a + c ≤ d + b := by
    have hA := int_add_le_add_both h1 (int_le_refl b)
    rw [int_sub_add_cancel_eq, int_add_comm c a] at hA
    exact hA
  have h3 : a ≤ (d + b) - c := by
    have hA := int_add_le_add_both h2 (int_le_refl (-c))
    rw [← int_sub_eq (a + c) c, ← int_sub_eq (d + b) c, int_add_sub_cancel_eq] at hA
    exact hA
  have h4 := int_add_le_add_both h3 (int_le_refl (-b))
  rw [← int_sub_eq a b, int_sub_eq (d + b) c,
      int_add_assoc (d + b) (-c) (-b), int_add_comm (-c) (-b), ← int_add_assoc (d + b) (-b) (-c),
      ← int_sub_eq (d + b) b, int_add_sub_cancel_eq, ← int_sub_eq d c] at h4
  exact h4

theorem int_rearrange_sandwich {a b c d : Int} (h : a + b ≤ c + d) : a - d ≤ c - b := by
  have h1 := int_add_le_add_both h (int_le_refl (-d))
  rw [← int_sub_eq (c + d) d, int_add_sub_cancel_eq,
      int_add_assoc a b (-d), int_add_comm b (-d), ← int_add_assoc a (-d) b] at h1
  have h2 := int_add_le_add_both h1 (int_le_refl (-b))
  rw [← int_sub_eq (a + -d + b) b, int_add_sub_cancel_eq,
      ← int_sub_eq a d, ← int_sub_eq c b] at h2
  exact h2

theorem int_steep_bPlus {a b c d : Int} (h : b + a ≤ c) : (d - c) + a ≤ d - b := by
  have hNeg : -c ≤ -(b + a) := int_neg_le_neg_of_le h
  have h1 := int_add_le_add_both (int_le_refl d) hNeg
  rw [int_neg_add_eq, ← int_sub_eq d c, ← int_add_assoc d (-b) (-a), ← int_sub_eq d b] at h1
  have h2 := int_add_le_add_both h1 (int_le_refl a)
  rw [int_add_assoc (d - b) (-a) a, int_add_comm (-a) a, int_add_neg_cancel, int_add_zero_eq] at h2
  exact h2

theorem int_steep_bMinus {a b c d : Int} (h : a + b ≤ c) : (a - d) + b ≤ c - d := by
  have h1 := int_add_le_add_both h (int_le_refl (-d))
  rw [← int_sub_eq c d, int_add_assoc a b (-d), int_add_comm b (-d),
      ← int_add_assoc a (-d) b, ← int_sub_eq a d] at h1
  exact h1

theorem int_not_ofNat_le_negSucc (m n : Nat) : ¬ (Int.ofNat m ≤ Int.negSucc n) := by
  intro h
  have h1 : Int.ofNat 0 ≤ Int.ofNat m := int_ofNat_le_of_le (Nat.zero_le m)
  have h2 : (0 : Int) ≤ Int.negSucc n := int_le_trans h1 h
  cases h2

/-! ## 2. `SignedCausalSpace` and Complete Timelike Lines / Rays -/

/-- Causal space `(X, le, tau)` equipped with integer proper-time separation `tau`, reflexivity and
transitivity of `le`, non-negativity on causal pairs, and the Lorentzian reverse triangle
inequality (`0` axioms). -/
structure SignedCausalSpace (X : Type) where
  le : X → X → Prop
  tau : X → X → Int
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  tau_nonneg : ∀ {x y}, le x y → (0 : Int) ≤ tau x y
  tau_self : ∀ x, tau x x = 0
  reverse_triangle : ∀ {x y z}, le x y → le y z → tau x y + tau y z ≤ tau x z

/-- A complete unit-speed integer timelike line `γ : Int → X` in a `SignedCausalSpace`. -/
structure IsCompleteTimelikeLine {X : Type} (S : SignedCausalSpace X) (γ : Int → X) : Prop where
  causal : ∀ {s t : Int}, s ≤ t → S.le (γ s) (γ t)
  unit_tau : ∀ {s t : Int}, s ≤ t → S.tau (γ s) (γ t) = t - s

/-- A future unit-speed timelike ray `c : Nat → X` in a `SignedCausalSpace`. -/
structure IsFutureTimelikeRay {X : Type} (S : SignedCausalSpace X) (c : Nat → X) : Prop where
  causal : ∀ {m n : Nat}, m ≤ n → S.le (c m) (c n)
  unit_tau : ∀ {m n : Nat}, m ≤ n → S.tau (c m) (c n) = Int.ofNat n - Int.ofNat m

/-- A past unit-speed timelike ray `c : Nat → X` in a `SignedCausalSpace`. -/
structure IsPastTimelikeRay {X : Type} (S : SignedCausalSpace X) (c : Nat → X) : Prop where
  causal : ∀ {m n : Nat}, m ≤ n → S.le (c n) (c m)
  unit_tau : ∀ {m n : Nat}, m ≤ n → S.tau (c n) (c m) = Int.ofNat n - Int.ofNat m

/-! ## 3. Discrete Busemann Approximations and Core Inequalities -/

/-- Future Busemann approximation at horizon `r : Nat`: `b⁺_r(x) = r - τ(x, γ(r))`. -/
def bPlusApprox {X : Type} (S : SignedCausalSpace X) (γ : Int → X) (x : X) (r : Nat) : Int :=
  Int.ofNat r - S.tau x (γ (Int.ofNat r))

/-- Past Busemann approximation at horizon `r : Nat`: `b⁻_r(x) = τ(γ(-r), x) - r`. -/
def bMinusApprox {X : Type} (S : SignedCausalSpace X) (γ : Int → X) (x : X) (r : Nat) : Int :=
  S.tau (γ (- Int.ofNat r)) x - Int.ofNat r

/-- Busemann gap at `x` between past horizon `rMinus` and future horizon `rPlus`. -/
def busemannGap {X : Type} (S : SignedCausalSpace X) (γ : Int → X) (x : X)
    (rMinus rPlus : Nat) : Int :=
  bPlusApprox S γ x rPlus - bMinusApprox S γ x rMinus

/-- **Future Busemann Monotonicity (`bPlusApprox_antitone`, `0` axioms):**
Whenever `x ≤ γ(r₁)` and `r₁ ≤ r₂`, `bPlusApprox S γ x r₂ ≤ bPlusApprox S γ x r₁`. -/
theorem bPlusApprox_antitone {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) {x : X} {r₁ r₂ : Nat}
    (hr : r₁ ≤ r₂) (hPast : S.le x (γ (Int.ofNat r₁))) :
    bPlusApprox S γ x r₂ ≤ bPlusApprox S γ x r₁ := by
  have hrInt : Int.ofNat r₁ ≤ Int.ofNat r₂ := int_ofNat_le_of_le hr
  have hLineLe : S.le (γ (Int.ofNat r₁)) (γ (Int.ofNat r₂)) := hLine.causal hrInt
  have hRev := S.reverse_triangle hPast hLineLe
  rw [hLine.unit_tau hrInt] at hRev
  exact int_rearrange_bPlus hRev

/-- **Past Busemann Monotonicity (`bMinusApprox_monotone`, `0` axioms):**
Whenever `γ(-r₁) ≤ x` and `r₁ ≤ r₂`, `bMinusApprox S γ x r₁ ≤ bMinusApprox S γ x r₂`. -/
theorem bMinusApprox_monotone {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) {x : X} {r₁ r₂ : Nat}
    (hr : r₁ ≤ r₂) (hFut : S.le (γ (- Int.ofNat r₁)) x) :
    bMinusApprox S γ x r₁ ≤ bMinusApprox S γ x r₂ := by
  have hrNeg : - Int.ofNat r₂ ≤ - Int.ofNat r₁ := int_neg_le_neg_of_le (int_ofNat_le_of_le hr)
  have hLineLe : S.le (γ (- Int.ofNat r₂)) (γ (- Int.ofNat r₁)) := hLine.causal hrNeg
  have hRev := S.reverse_triangle hLineLe hFut
  have hUnit : S.tau (γ (- Int.ofNat r₂)) (γ (- Int.ofNat r₁)) =
      Int.ofNat r₂ - Int.ofNat r₁ :=
    (hLine.unit_tau hrNeg).trans (int_neg_ofNat_sub_neg_ofNat r₁ r₂)
  rw [hUnit] at hRev
  exact int_rearrange_bMinus hRev

/-- **Busemann Ordering Sandwich (`bMinusApprox_le_bPlusApprox`, `0` axioms):**
On any point `x` causally bracketed by `γ(-r₁) ≤ x ≤ γ(r₂)`, the past Busemann approximation
never exceeds the future Busemann approximation (`bMinusApprox ≤ bPlusApprox` and `0 ≤ busemannGap`). -/
theorem bMinusApprox_le_bPlusApprox {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) {x : X} {r₁ r₂ : Nat}
    (hPast : S.le (γ (- Int.ofNat r₁)) x) (hFut : S.le x (γ (Int.ofNat r₂))) :
    bMinusApprox S γ x r₁ ≤ bPlusApprox S γ x r₂ := by
  have hSpan : - Int.ofNat r₁ ≤ Int.ofNat r₂ := int_neg_ofNat_le_ofNat r₂ r₁
  have hRev := S.reverse_triangle hPast hFut
  have hUnit : S.tau (γ (- Int.ofNat r₁)) (γ (Int.ofNat r₂)) =
      Int.ofNat r₂ + Int.ofNat r₁ :=
    (hLine.unit_tau hSpan).trans (int_sub_neg_add_eq (Int.ofNat r₂) r₁)
  rw [hUnit] at hRev
  exact int_rearrange_sandwich hRev

/-- Non-negativity of `busemannGap` on every causally bracketed point. -/
theorem busemannGap_nonneg {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) {x : X} {rMinus rPlus : Nat}
    (hPast : S.le (γ (- Int.ofNat rMinus)) x) (hFut : S.le x (γ (Int.ofNat rPlus))) :
    (0 : Int) ≤ busemannGap S γ x rMinus rPlus := by
  have hLe := bMinusApprox_le_bPlusApprox hLine hPast hFut
  have hSub := int_add_le_add_both hLe (int_le_refl (- bMinusApprox S γ x rMinus))
  rw [int_add_neg_cancel, ← Int.sub_eq_add_neg] at hSub
  exact hSub

/-- **Busemann Gap Vanishes Along `γ` (`busemann_gap_vanishes_on_line`, `0` axioms):**
At any point `γ t` along the complete timelike line `γ`, both `bPlusApprox` and `bMinusApprox`
evaluate to `t` and `busemannGap` vanishes identically. -/
theorem busemann_gap_vanishes_on_line {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) (t : Int) {rMinus rPlus : Nat}
    (hLo : - Int.ofNat rMinus ≤ t) (hHi : t ≤ Int.ofNat rPlus) :
    bPlusApprox S γ (γ t) rPlus = t ∧
    bMinusApprox S γ (γ t) rMinus = t ∧
    busemannGap S γ (γ t) rMinus rPlus = 0 := by
  have hP : bPlusApprox S γ (γ t) rPlus = t := by
    change Int.ofNat rPlus - S.tau (γ t) (γ (Int.ofNat rPlus)) = t
    rw [hLine.unit_tau hHi]
    exact int_sub_self_sub_eq (Int.ofNat rPlus) t
  have hM : bMinusApprox S γ (γ t) rMinus = t := by
    change S.tau (γ (- Int.ofNat rMinus)) (γ t) - Int.ofNat rMinus = t
    rw [hLine.unit_tau hLo]
    exact int_sub_neg_sub_eq (Int.ofNat rMinus) t
  refine ⟨hP, hM, ?_⟩
  change bPlusApprox S γ (γ t) rPlus - bMinusApprox S γ (γ t) rMinus = 0
  rw [hP, hM]
  exact int_sub_self_zero t

/-- **Busemann Functions Are `1`-Steep Discrete Time Functions (`busemann_steep_time_function`, `0` axioms):**
Whenever `S.le x y`, both `bPlusApprox · r` and `bMinusApprox · r` advance by at least `S.tau x y`. -/
theorem busemann_steep_time_function {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    {x y : X} (hxy : S.le x y) :
    (∀ r : Nat, S.le y (γ (Int.ofNat r)) →
      bPlusApprox S γ x r + S.tau x y ≤ bPlusApprox S γ y r) ∧
    (∀ r : Nat, S.le (γ (- Int.ofNat r)) x →
      bMinusApprox S γ x r + S.tau x y ≤ bMinusApprox S γ y r) := by
  refine ⟨fun r hy => ?_, fun r hx => ?_⟩
  · have hRev := S.reverse_triangle hxy hy
    rw [int_add_comm (S.tau x y) (S.tau y (γ (Int.ofNat r)))] at hRev
    exact int_steep_bPlus (d := Int.ofNat r) hRev
  · exact int_steep_bMinus (d := Int.ofNat r) (S.reverse_triangle hx hxy)

/-! ## 4. Co-Ray Gluing at Zero Busemann Gap -/

/-- Glued integer worldline joining a past ray `cMinus` (`t < 0`) and a future ray `cPlus`
(`0 ≤ t`). -/
def gluedLine {X : Type} (cMinus cPlus : Nat → X) : Int → X
  | Int.ofNat n => cPlus n
  | Int.negSucc n => cMinus (n + 1)

/-- Equality in the reverse triangle inequality across a single horizon pair `(rMinus, rPlus)`
whenever `busemannGap S γ x rMinus rPlus = 0`. -/
theorem zero_gap_segment_equality {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) {x : X} {rMinus rPlus : Nat}
    (hPast : S.le (γ (- Int.ofNat rMinus)) x) (hFut : S.le x (γ (Int.ofNat rPlus)))
    (hZero : busemannGap S γ x rMinus rPlus = 0) :
    S.tau (γ (- Int.ofNat rMinus)) x + S.tau x (γ (Int.ofNat rPlus)) =
      S.tau (γ (- Int.ofNat rMinus)) (γ (Int.ofNat rPlus)) := by
  have hSpan : - Int.ofNat rMinus ≤ Int.ofNat rPlus := int_neg_ofNat_le_ofNat rPlus rMinus
  have _ := S.reverse_triangle hPast hFut
  have hUnit : S.tau (γ (- Int.ofNat rMinus)) (γ (Int.ofNat rPlus)) =
      Int.ofNat rPlus + Int.ofNat rMinus :=
    (hLine.unit_tau hSpan).trans (int_sub_neg_add_eq (Int.ofNat rPlus) rMinus)
  have hEqB : bPlusApprox S γ x rPlus = bMinusApprox S γ x rMinus := by
    have hAdd := congrArg (· + bMinusApprox S γ x rMinus) hZero
    change (bPlusApprox S γ x rPlus - bMinusApprox S γ x rMinus) + bMinusApprox S γ x rMinus =
      (0 : Int) + bMinusApprox S γ x rMinus at hAdd
    rw [int_sub_add_cancel_eq, int_zero_add_eq] at hAdd
    exact hAdd
  have hSum : S.tau (γ (- Int.ofNat rMinus)) x + S.tau x (γ (Int.ofNat rPlus)) =
      Int.ofNat rPlus + Int.ofNat rMinus := by
    have h1 : Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus)) =
        S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat rMinus := hEqB
    have h2 : Int.ofNat rPlus + Int.ofNat rMinus - S.tau x (γ (Int.ofNat rPlus)) =
        S.tau (γ (- Int.ofNat rMinus)) x := by
      have hAdd := congrArg (· + Int.ofNat rMinus) h1
      change (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus))) + Int.ofNat rMinus =
        (S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat rMinus) + Int.ofNat rMinus at hAdd
      rw [int_sub_add_cancel_eq] at hAdd
      have hSwap : (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus))) + Int.ofNat rMinus =
          Int.ofNat rPlus + Int.ofNat rMinus - S.tau x (γ (Int.ofNat rPlus)) := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_add_assoc,
            int_add_comm (- S.tau x (γ (Int.ofNat rPlus))) (Int.ofNat rMinus), ← int_add_assoc]
      rw [hSwap] at hAdd
      exact hAdd
    have h3 := congrArg (· + S.tau x (γ (Int.ofNat rPlus))) h2
    change (Int.ofNat rPlus + Int.ofNat rMinus - S.tau x (γ (Int.ofNat rPlus))) +
        S.tau x (γ (Int.ofNat rPlus)) =
      S.tau (γ (- Int.ofNat rMinus)) x + S.tau x (γ (Int.ofNat rPlus)) at h3
    rw [int_sub_add_cancel_eq] at h3
    exact h3.symm
  rw [hUnit]
  exact hSum

/-- Calibration of a past ray `cMinus` (`b⁻`-co-ray) and future ray `cPlus` (`b⁺`-co-ray) meeting
at `x` with vanishing Busemann gap. -/
structure ZeroGapCoRayPair {X : Type} (S : SignedCausalSpace X) (γ : Int → X) (x : X)
    (cMinus cPlus : Nat → X) : Prop where
  past_ray : IsPastTimelikeRay S cMinus
  fut_ray : IsFutureTimelikeRay S cPlus
  past_origin : cMinus 0 = x
  fut_origin : cPlus 0 = x
  witnesses : ∀ a b : Nat, ∃ rMinus rPlus : Nat,
    S.le (γ (- Int.ofNat rMinus)) (cMinus a) ∧
    S.le (cPlus b) (γ (Int.ofNat rPlus)) ∧
    bMinusApprox S γ x rMinus - Int.ofNat a ≤ bMinusApprox S γ (cMinus a) rMinus ∧
    bPlusApprox S γ (cPlus b) rPlus ≤ bPlusApprox S γ x rPlus + Int.ofNat b ∧
    busemannGap S γ x rMinus rPlus ≤ 0

theorem cross_ray_tau_eq {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) {x : X} {cMinus cPlus : Nat → X}
    (hPair : ZeroGapCoRayPair S γ x cMinus cPlus) (a b : Nat) :
    S.le (cMinus a) (cPlus b) ∧ S.tau (cMinus a) (cPlus b) = Int.ofNat b + Int.ofNat a := by
  have hPastLe : S.le (cMinus a) x := by
    rw [← hPair.past_origin]
    exact hPair.past_ray.causal (Nat.zero_le a)
  have hFutLe : S.le x (cPlus b) := by
    rw [← hPair.fut_origin]
    exact hPair.fut_ray.causal (Nat.zero_le b)
  have hCrossLe : S.le (cMinus a) (cPlus b) := S.le_trans hPastLe hFutLe
  have hPastTau : S.tau (cMinus a) x = Int.ofNat a := by
    rw [← hPair.past_origin]
    have ht := hPair.past_ray.unit_tau (Nat.zero_le a)
    change S.tau (cMinus a) (cMinus 0) = Int.ofNat a - Int.ofNat 0 at ht
    rw [ht]
    exact int_sub_zero_eq (Int.ofNat a)
  have hFutTau : S.tau x (cPlus b) = Int.ofNat b := by
    rw [← hPair.fut_origin]
    have ht := hPair.fut_ray.unit_tau (Nat.zero_le b)
    change S.tau (cPlus 0) (cPlus b) = Int.ofNat b - Int.ofNat 0 at ht
    rw [ht]
    exact int_sub_zero_eq (Int.ofNat b)
  have hLower : Int.ofNat b + Int.ofNat a ≤ S.tau (cMinus a) (cPlus b) := by
    have hRev := S.reverse_triangle hPastLe hFutLe
    rw [hPastTau, hFutTau, int_add_comm (Int.ofNat a) (Int.ofNat b)] at hRev
    exact hRev
  obtain ⟨rMinus, rPlus, hGamPast, hGamFut, hCalM, hCalP, hGap⟩ := hPair.witnesses a b
  have hUpper : S.tau (cMinus a) (cPlus b) ≤ Int.ofNat b + Int.ofNat a := by
    have hSpan : - Int.ofNat rMinus ≤ Int.ofNat rPlus := int_neg_ofNat_le_ofNat rPlus rMinus
    have h1 := S.reverse_triangle hGamPast hCrossLe
    have h2 := S.reverse_triangle (S.le_trans hGamPast hCrossLe) hGamFut
    have hChain : S.tau (γ (- Int.ofNat rMinus)) (cMinus a) +
        S.tau (cMinus a) (cPlus b) + S.tau (cPlus b) (γ (Int.ofNat rPlus)) ≤
        Int.ofNat rPlus + Int.ofNat rMinus := by
      have hTot := int_le_trans
        (int_add_le_add_both h1 (int_le_refl (S.tau (cPlus b) (γ (Int.ofNat rPlus))))) h2
      have hUnit : S.tau (γ (- Int.ofNat rMinus)) (γ (Int.ofNat rPlus)) =
          Int.ofNat rPlus + Int.ofNat rMinus :=
        (hLine.unit_tau hSpan).trans (int_sub_neg_add_eq (Int.ofNat rPlus) rMinus)
      rw [hUnit] at hTot
      exact hTot
    have hTauM : S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat a ≤
        S.tau (γ (- Int.ofNat rMinus)) (cMinus a) := by
      have hAdd := int_add_le_add_both hCalM (int_le_refl (Int.ofNat rMinus))
      change ((S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat rMinus) - Int.ofNat a) + Int.ofNat rMinus ≤
        (S.tau (γ (- Int.ofNat rMinus)) (cMinus a) - Int.ofNat rMinus) + Int.ofNat rMinus at hAdd
      rw [int_sub_add_cancel_eq] at hAdd
      have hSwap : ((S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat rMinus) - Int.ofNat a) + Int.ofNat rMinus =
          S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat a := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_add_assoc,
            int_add_comm (- Int.ofNat a) (Int.ofNat rMinus), ← int_add_assoc,
            int_add_assoc (S.tau (γ (- Int.ofNat rMinus)) x) (- Int.ofNat rMinus) (Int.ofNat rMinus),
            int_add_comm (- Int.ofNat rMinus) (Int.ofNat rMinus), int_add_neg_cancel,
            int_add_zero_eq, ← Int.sub_eq_add_neg]
      rw [hSwap] at hAdd
      exact hAdd
    have hTauP : S.tau x (γ (Int.ofNat rPlus)) - Int.ofNat b ≤
        S.tau (cPlus b) (γ (Int.ofNat rPlus)) := by
      change Int.ofNat rPlus - S.tau (cPlus b) (γ (Int.ofNat rPlus)) ≤
        (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus))) + Int.ofNat b at hCalP
      have hNeg := int_neg_le_neg_of_le hCalP
      have hSub := int_add_le_add_both (int_le_refl (Int.ofNat rPlus)) hNeg
      rw [← int_sub_eq (Int.ofNat rPlus) (Int.ofNat rPlus - S.tau (cPlus b) (γ (Int.ofNat rPlus))),
          int_sub_self_sub_eq,
          int_neg_add_eq, ← int_add_assoc,
          ← int_sub_eq (Int.ofNat rPlus) (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus))),
          int_sub_self_sub_eq, ← int_sub_eq] at hSub
      exact hSub
    have hTauX : Int.ofNat rPlus + Int.ofNat rMinus ≤
        S.tau (γ (- Int.ofNat rMinus)) x + S.tau x (γ (Int.ofNat rPlus)) := by
      have hAdd := int_add_le_add_both hGap (int_le_refl (bMinusApprox S γ x rMinus))
      change (bPlusApprox S γ x rPlus - bMinusApprox S γ x rMinus) + bMinusApprox S γ x rMinus ≤
        (0 : Int) + bMinusApprox S γ x rMinus at hAdd
      rw [int_sub_add_cancel_eq, int_zero_add_eq] at hAdd
      change Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus)) ≤
        S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat rMinus at hAdd
      have hAddR := int_add_le_add_both hAdd (int_le_refl (Int.ofNat rMinus))
      rw [int_sub_add_cancel_eq] at hAddR
      have hAddP := int_add_le_add_both hAddR (int_le_refl (S.tau x (γ (Int.ofNat rPlus))))
      have hL : (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus)) + Int.ofNat rMinus) +
          S.tau x (γ (Int.ofNat rPlus)) = Int.ofNat rPlus + Int.ofNat rMinus := by
        rw [Int.sub_eq_add_neg,
            int_add_assoc (Int.ofNat rPlus) (- S.tau x (γ (Int.ofNat rPlus))) (Int.ofNat rMinus),
            int_add_comm (- S.tau x (γ (Int.ofNat rPlus))) (Int.ofNat rMinus),
            ← int_add_assoc, int_add_assoc (Int.ofNat rPlus + Int.ofNat rMinus),
            int_add_comm (- S.tau x (γ (Int.ofNat rPlus))), int_add_neg_cancel, int_add_zero_eq]
      rw [hL] at hAddP
      exact hAddP
    have hSumBoth : (S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat a) +
        S.tau (cMinus a) (cPlus b) + (S.tau x (γ (Int.ofNat rPlus)) - Int.ofNat b) ≤
        Int.ofNat rPlus + Int.ofNat rMinus := by
      have hS1 := int_add_le_add_both
        (int_add_le_add_both hTauM (int_le_refl (S.tau (cMinus a) (cPlus b))))
        (int_le_refl (S.tau (cPlus b) (γ (Int.ofNat rPlus))))
      have hS2 := int_add_le_add_both
        (int_le_refl ((S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat a) + S.tau (cMinus a) (cPlus b)))
        hTauP
      exact int_le_trans hS2 (int_le_trans hS1 hChain)
    have hLhsEq : (S.tau (γ (- Int.ofNat rMinus)) x + S.tau x (γ (Int.ofNat rPlus)) +
        S.tau (cMinus a) (cPlus b)) - (Int.ofNat b + Int.ofNat a) =
        (S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat a) +
          S.tau (cMinus a) (cPlus b) + (S.tau x (γ (Int.ofNat rPlus)) - Int.ofNat b) := by
      rw [Int.sub_eq_add_neg, int_neg_add_eq, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      have hInner : S.tau x (γ (Int.ofNat rPlus)) + S.tau (cMinus a) (cPlus b) +
          (- Int.ofNat b + - Int.ofNat a) =
          (- Int.ofNat a + S.tau (cMinus a) (cPlus b)) +
          (S.tau x (γ (Int.ofNat rPlus)) + - Int.ofNat b) := by
        calc S.tau x (γ (Int.ofNat rPlus)) + S.tau (cMinus a) (cPlus b) + (- Int.ofNat b + - Int.ofNat a)
            = S.tau x (γ (Int.ofNat rPlus)) + (S.tau (cMinus a) (cPlus b) + (- Int.ofNat a + - Int.ofNat b)) := by
                rw [int_add_comm (- Int.ofNat b) (- Int.ofNat a), int_add_assoc]
          _ = S.tau x (γ (Int.ofNat rPlus)) + ((- Int.ofNat a + - Int.ofNat b) + S.tau (cMinus a) (cPlus b)) := by
                rw [int_add_comm (S.tau (cMinus a) (cPlus b)) (- Int.ofNat a + - Int.ofNat b)]
          _ = S.tau x (γ (Int.ofNat rPlus)) + (- Int.ofNat a + (- Int.ofNat b + S.tau (cMinus a) (cPlus b))) := by
                rw [int_add_assoc (- Int.ofNat a) (- Int.ofNat b) (S.tau (cMinus a) (cPlus b))]
          _ = S.tau x (γ (Int.ofNat rPlus)) + (- Int.ofNat a + (S.tau (cMinus a) (cPlus b) + - Int.ofNat b)) := by
                rw [int_add_comm (- Int.ofNat b) (S.tau (cMinus a) (cPlus b))]
          _ = (S.tau x (γ (Int.ofNat rPlus)) + - Int.ofNat a) + (S.tau (cMinus a) (cPlus b) + - Int.ofNat b) := by
                rw [← int_add_assoc]
          _ = (- Int.ofNat a + S.tau x (γ (Int.ofNat rPlus))) + (S.tau (cMinus a) (cPlus b) + - Int.ofNat b) := by
                rw [int_add_comm (S.tau x (γ (Int.ofNat rPlus))) (- Int.ofNat a)]
          _ = - Int.ofNat a + (S.tau x (γ (Int.ofNat rPlus)) + (S.tau (cMinus a) (cPlus b) + - Int.ofNat b)) := by
                rw [int_add_assoc]
          _ = - Int.ofNat a + ((S.tau (cMinus a) (cPlus b) + - Int.ofNat b) + S.tau x (γ (Int.ofNat rPlus))) := by
                rw [int_add_comm (S.tau x (γ (Int.ofNat rPlus))) (S.tau (cMinus a) (cPlus b) + - Int.ofNat b)]
          _ = - Int.ofNat a + (S.tau (cMinus a) (cPlus b) + (- Int.ofNat b + S.tau x (γ (Int.ofNat rPlus)))) := by
                rw [int_add_assoc (S.tau (cMinus a) (cPlus b)) (- Int.ofNat b) (S.tau x (γ (Int.ofNat rPlus)))]
          _ = (- Int.ofNat a + S.tau (cMinus a) (cPlus b)) + (S.tau x (γ (Int.ofNat rPlus)) + - Int.ofNat b) := by
                rw [← int_add_assoc (- Int.ofNat a) (S.tau (cMinus a) (cPlus b)),
                    int_add_comm (- Int.ofNat b) (S.tau x (γ (Int.ofNat rPlus)))]
      rw [int_add_assoc (S.tau (γ (- Int.ofNat rMinus)) x) (S.tau x (γ (Int.ofNat rPlus))) (S.tau (cMinus a) (cPlus b)),
          int_add_assoc (S.tau (γ (- Int.ofNat rMinus)) x),
          hInner,
          ← int_add_assoc (S.tau (γ (- Int.ofNat rMinus)) x),
          ← int_add_assoc (S.tau (γ (- Int.ofNat rMinus)) x) (- Int.ofNat a) (S.tau (cMinus a) (cPlus b))]
    have hComb : (Int.ofNat rPlus + Int.ofNat rMinus) + S.tau (cMinus a) (cPlus b) -
        (Int.ofNat b + Int.ofNat a) ≤ Int.ofNat rPlus + Int.ofNat rMinus := by
      have hSubMid := int_add_le_add_both hTauX (int_le_refl (S.tau (cMinus a) (cPlus b)))
      have hSubMid2 := int_add_le_add_both hSubMid (int_le_refl (- (Int.ofNat b + Int.ofNat a)))
      rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at hSubMid2
      exact int_le_trans hSubMid2 (hLhsEq ▸ hSumBoth)
    have hAddBA := int_add_le_add_both hComb (int_le_refl (Int.ofNat b + Int.ofNat a))
    rw [int_sub_add_cancel_eq] at hAddBA
    have hSubR := int_add_le_add_both hAddBA (int_le_refl (- (Int.ofNat rPlus + Int.ofNat rMinus)))
    rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg,
        int_add_comm (Int.ofNat rPlus + Int.ofNat rMinus) (S.tau (cMinus a) (cPlus b)),
        int_add_sub_cancel_eq,
        int_add_comm (Int.ofNat rPlus + Int.ofNat rMinus) (Int.ofNat b + Int.ofNat a),
        int_add_sub_cancel_eq] at hSubR
    exact hSubR
  exact ⟨hCrossLe, int_le_antisymm hUpper hLower⟩

/-- **Zero-Gap Co-Ray Gluing (`zero_gap_glues_complete_line`, `0` axioms):**
Whenever a past `b⁻`-co-ray `cMinus` and a future `b⁺`-co-ray `cPlus` meet at `x` with vanishing
Busemann gap (`ZeroGapCoRayPair`), `gluedLine cMinus cPlus` is a complete integer timelike line
passing through `x` at `t = 0`. -/
theorem zero_gap_glues_complete_line {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) {x : X} {cMinus cPlus : Nat → X}
    (hPair : ZeroGapCoRayPair S γ x cMinus cPlus) :
    gluedLine cMinus cPlus 0 = x ∧
    IsCompleteTimelikeLine S (gluedLine cMinus cPlus) := by
  refine ⟨hPair.fut_origin, ?_⟩
  constructor
  · intro s t hst
    cases s with
    | ofNat m =>
      cases t with
      | ofNat n =>
        exact hPair.fut_ray.causal (int_le_of_ofNat_le hst)
      | negSucc n =>
        exact absurd hst (int_not_ofNat_le_negSucc m n)
    | negSucc m =>
      cases t with
      | ofNat n =>
        exact (cross_ray_tau_eq hLine hPair (m + 1) n).1
      | negSucc n =>
        have hnm : n + 1 ≤ m + 1 := by
          have h1 : - Int.ofNat (m + 1) ≤ - Int.ofNat (n + 1) := hst
          have h2 := int_neg_le_neg_of_le h1
          rw [Int.neg_neg, Int.neg_neg] at h2
          exact int_le_of_ofNat_le h2
        exact hPair.past_ray.causal hnm
  · intro s t hst
    cases s with
    | ofNat m =>
      cases t with
      | ofNat n =>
        exact hPair.fut_ray.unit_tau (int_le_of_ofNat_le hst)
      | negSucc n =>
        exact absurd hst (int_not_ofNat_le_negSucc m n)
    | negSucc m =>
      cases t with
      | ofNat n =>
        have hEq := (cross_ray_tau_eq hLine hPair (m + 1) n).2
        change S.tau (cMinus (m + 1)) (cPlus n) = Int.ofNat n - Int.negSucc m
        rw [hEq]
        change Int.ofNat n + Int.ofNat (m + 1) = Int.ofNat n - (- Int.ofNat (m + 1))
        exact (int_sub_neg_add_eq (Int.ofNat n) (m + 1)).symm
      | negSucc n =>
        have hnm : n + 1 ≤ m + 1 := by
          have h1 : - Int.ofNat (m + 1) ≤ - Int.ofNat (n + 1) := hst
          have h2 := int_neg_le_neg_of_le h1
          rw [Int.neg_neg, Int.neg_neg] at h2
          exact int_le_of_ofNat_le h2
        have ht := hPair.past_ray.unit_tau hnm
        change S.tau (cMinus (m + 1)) (cMinus (n + 1)) = Int.negSucc n - Int.negSucc m
        rw [ht]
        change Int.ofNat (m + 1) - Int.ofNat (n + 1) = - Int.ofNat (n + 1) - (- Int.ofNat (m + 1))
        exact (int_neg_ofNat_sub_neg_ofNat (n + 1) (m + 1)).symm

end DiscreteLorentzianSplitting
