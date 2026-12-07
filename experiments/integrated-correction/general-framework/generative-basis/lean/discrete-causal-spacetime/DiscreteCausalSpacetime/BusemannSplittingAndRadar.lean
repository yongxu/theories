import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import CFP9DiscreteGaugeGravity.DynamicCausalSets
import DiscreteCausalSpacetime.CausalOrderAndProperTime
import DiscreteCausalSpacetime.ContinuumPreGeometry

/-!
# Discrete Busemann Splitting, Causal Radar Metric, and Curved-Cone Countermodel (`DiscreteCausalSpacetime.BusemannSplittingAndRadar`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.CoreHelpers`,
`Becoming.Kernel.Modal`, `Becoming.Viability`, `CFP9DiscreteGaugeGravity.DynamicCausalSets`,
`DiscreteCausalSpacetime.CausalOrderAndProperTime`, and
`DiscreteCausalSpacetime.ContinuumPreGeometry` without `Mathlib`, `Std`, `Lean`, `propext`,
`Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Absorbs `CFP13A` (`DiscreteLorentzianSplitting`) in full with deduplicated `Int`/`Nat` arithmetic
and unified `SignedCausalSpace` bridges from both `CausalPoset` and `DiscreteLorentzianSpace`:
1. **Unified `0`-axiom `Int` ring, order, and `natAbs` kernel:**
   Normal-form `Int.subNatNat` reductions, telescoping differences, `intBle`, and `Int.natAbs`
   triangle inequality with empty axiom set `[]`.
2. **Discrete Busemann approximations, steepness, and co-ray gluing (`SignedCausalSpace`,
   `IsCompleteTimelikeLine`, `bPlusApprox_antitone`, `bMinusApprox_monotone`,
   `bMinusApprox_le_bPlusApprox`, `busemann_gap_vanishes_on_line`, `busemann_steep_time_function`,
   `zero_gap_glues_complete_line`):**
   Monotonicity, sandwich, zero on-line gap, `1`-steepness, and zero-gap co-ray line gluing.
3. **Purely causal radar spatial metric & 2D Minkowski splitting (`RadarCausalSlice`, `radarDist`,
   `radarDist_self`, `radarDist_triangle`, `radarDist_symm_of_time_reversal`,
   `minkowskiGrid2D_splits_isometrically`):**
   Computable earliest-hit radar metric axioms and concrete 2D Minkowski isometric product
   splitting over `(Int, radarDist)`.
4. **Curved-cone countermodel (`flatParallelSpace`, `curvedConeSpace`,
   `curved_cone_gap_strictly_positive`):**
   Two `SignedCausalSpace TwoLineCarrier` models indistinguishable on all causal orders and
   on-line proper times (`LineOnlyAgree`), yet splitting `ZeroOffLineBusemannGap` (`0` vs. `2 > 0`).
5. **`Viability.Kernel` / `SeqGrowth` persistence and `CausalPoset` + `DiscreteLorentzianSpace`
   bridges (`parallel_lines_persist_in_viability_kernel`, `parallel_zero_gap_fiber_gfp`,
   `parallel_lines_seqGrowth_gfp`, `discreteLorentzianToSignedCausalSpace`,
   `causalPosetToSignedCausalSpace`, `discreteLorentzian_busemann_steep`,
   `causalPoset_busemann_steep_from_properTime`).**
-/

namespace DiscreteCausalSpacetime

open Becoming
open Generative
open Becoming.Kernel.Modal
open CFP9DiscreteGaugeGravity

/-! ## 1. Unified `0`-Axiom `Int` Normal-Form, Order, and `natAbs` Kernel -/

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

theorem int_sub_telescope (a b c : Int) : (b - a) + (c - b) = c - a := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      int_add_comm b (-a), int_add_assoc (-a) b (c + -b),
      ← int_add_assoc b c (-b), int_add_comm b c, int_add_assoc c b (-b),
      int_add_neg_cancel, int_add_zero_eq, int_add_comm (-a) c]

theorem int_sub_add_sub_pair (a b u v : Int) : (a - u) + (b - v) = (a + b) - (u + v) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_neg_add_eq]
  calc a + -u + (b + -v)
      = a + (-u + (b + -v)) := int_add_assoc a (-u) (b + -v)
    _ = a + ((b + -v) + -u) := by rw [int_add_comm (-u) (b + -v)]
    _ = a + (b + (-v + -u)) := by rw [int_add_assoc b (-v) (-u)]
    _ = a + (b + (-u + -v)) := by rw [int_add_comm (-v) (-u)]
    _ = a + b + (-u + -v) := (int_add_assoc a b (-u + -v)).symm

theorem int_sub_le_sub_left_zero {a b : Int} (c : Int) (h : a ≤ b) : c - b ≤ c - a := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact int_add_le_add_both (int_le_refl c) (int_neg_le_neg_of_le h)

theorem int_sub_le_sub_right_zero {a b : Int} (c : Int) (h : a ≤ b) : a - c ≤ b - c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact int_add_le_add_both h (int_le_refl (-c))

/-- Constructive `Bool` order check on `Int` without `propext` or `Classical`. -/
def intBle (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

theorem intBle_true_iff (a b : Int) : intBle a b = true ↔ a ≤ b := by
  unfold intBle
  cases h : b - a with
  | ofNat n =>
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    have h0 : (0 : Int) ≤ b - a := h ▸ Int.natCast_nonneg n
    have hAdd := int_add_le_add_both h0 (int_le_refl a)
    rw [int_zero_add_eq, int_sub_add_cancel_eq] at hAdd
    exact hAdd
  | negSucc n =>
    refine ⟨fun hFalse => Bool.noConfusion hFalse, fun hLe => ?_⟩
    have hSub := int_sub_le_sub_right_zero a hLe
    rw [int_sub_self_zero, h] at hSub
    cases hSub

theorem int_natAbs_eq_parts : ∀ x : Int, Int.natAbs x = posPart x + negPart x
  | Int.ofNat n => (Nat.add_zero n).symm
  | Int.negSucc n => (Nat.zero_add (n + 1)).symm

theorem int_natAbs_subNatNat_le (a b : Nat) : Int.natAbs (Int.subNatNat a b) ≤ a + b := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    obtain ⟨k, hb, hS⟩ := subNatNat_of_lt hab
    rw [hS]
    change k + 1 ≤ a + b
    rw [hb, ← Nat.add_assoc]
    exact Nat.le_add_left (k + 1) (a + a)
  | inr hba =>
    rw [subNatNat_of_le hba]
    change a - b ≤ a + b
    exact Nat.le_trans (Nat.sub_le a b) (Nat.le_add_right a b)

theorem int_natAbs_add_le_zero (x y : Int) :
    Int.natAbs (x + y) ≤ Int.natAbs x + Int.natAbs y := by
  rw [int_natAbs_eq_parts x, int_natAbs_eq_parts y]
  have hEqXY : x + y = Int.subNatNat (posPart x + posPart y) (negPart x + negPart y) := by
    calc x + y = Int.subNatNat (posPart x) (negPart x) + Int.subNatNat (posPart y) (negPart y) :=
          (congrArg (· + y) (int_eq_subNatNat x)).trans
            (congrArg (Int.subNatNat (posPart x) (negPart x) + ·) (int_eq_subNatNat y))
      _ = Int.subNatNat (posPart x + posPart y) (negPart x + negPart y) :=
          int_add_subNatNat (posPart x) (negPart x) (posPart y) (negPart y)
  have hSum : Int.natAbs (x + y) ≤ (posPart x + posPart y) + (negPart x + negPart y) :=
    hEqXY ▸ int_natAbs_subNatNat_le (posPart x + posPart y) (negPart x + negPart y)
  rw [nat_add4_swap (posPart x) (posPart y) (negPart x) (negPart y)] at hSum
  exact hSum

theorem int_natAbs_sub_triangle (x y z : Int) :
    Int.natAbs (z - x) ≤ Int.natAbs (y - x) + Int.natAbs (z - y) := by
  rw [← int_sub_telescope x y z]
  exact int_natAbs_add_le_zero (y - x) (z - y)

theorem zero_lt_two_int : (0 : Int) < 2 := Int.NonNeg.mk 1

theorem two_ne_zero_int : (2 : Int) ≠ 0 := fun h => Int.ofNat.inj h |> Nat.noConfusion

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

/-! ## 3. Discrete Busemann Approximations, Steepness, and Co-Ray Gluing -/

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

/-! ## 4. Purely Causal Radar Spatial Metric & 2D Minkowski Splitting -/

/-- Earliest `d` in `[k, k + fuel]` satisfying `p d = true`, defaulting to `k + fuel`. -/
def firstHitAux (p : Nat → Bool) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => match p k with
    | true => k
    | false => firstHitAux p fuel (k + 1)

theorem firstHitAux_le_add (p : Nat → Bool) :
    ∀ (fuel k : Nat), firstHitAux p fuel k ≤ k + fuel
  | 0, k => Nat.le_refl k
  | fuel + 1, k => by
    change (match p k with | true => k | false => firstHitAux p fuel (k + 1)) ≤ k + (fuel + 1)
    cases hp : p k with
    | true => exact Nat.le_add_right k (fuel + 1)
    | false =>
      have ih := firstHitAux_le_add p fuel (k + 1)
      have hAssoc : k + 1 + fuel = k + (fuel + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 fuel]
      exact hAssoc ▸ ih

theorem firstHitAux_ge (p : Nat → Bool) :
    ∀ (fuel k : Nat), k ≤ firstHitAux p fuel k
  | 0, k => Nat.le_refl k
  | fuel + 1, k => by
    change k ≤ (match p k with | true => k | false => firstHitAux p fuel (k + 1))
    cases hp : p k with
    | true => exact Nat.le_refl k
    | false => exact Nat.le_trans (Nat.le_succ k) (firstHitAux_ge p fuel (k + 1))

theorem firstHitAux_le_of_true (p : Nat → Bool) :
    ∀ (fuel k m : Nat), k ≤ m → m ≤ k + fuel → p m = true → firstHitAux p fuel k ≤ m
  | 0, k, m, hkm, hmk, _ => Nat.le_of_eq (Nat.le_antisymm hmk hkm).symm
  | fuel + 1, k, m, hkm, hmk, hm => by
    change (match p k with | true => k | false => firstHitAux p fuel (k + 1)) ≤ m
    cases hp : p k with
    | true => exact hkm
    | false =>
      have hNe : k ≠ m := fun heq => by
        rw [heq, hm] at hp
        exact Bool.noConfusion hp
      have hStep : k + 1 ≤ m := Nat.lt_of_le_of_ne hkm hNe
      have hHi : m ≤ (k + 1) + fuel := by
        have hAssoc : (k + 1) + fuel = k + (fuel + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 fuel]
        exact hAssoc ▸ hmk
      exact firstHitAux_le_of_true p fuel (k + 1) m hStep hHi hm

theorem firstHitAux_spec (p : Nat → Bool) :
    ∀ (fuel k : Nat), p (k + fuel) = true → p (firstHitAux p fuel k) = true
  | 0, k, h => h
  | fuel + 1, k, h => by
    change p (match p k with | true => k | false => firstHitAux p fuel (k + 1)) = true
    cases hp : p k with
    | true => exact hp
    | false =>
      have hAssoc : (k + 1) + fuel = k + (fuel + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 fuel]
      exact firstHitAux_spec p fuel (k + 1) (hAssoc ▸ h)

theorem firstHitAux_eq_zero (p : Nat → Bool) (fuel : Nat) (h0 : p 0 = true) :
    firstHitAux p fuel 0 = 0 := by
  cases fuel with
  | zero => rfl
  | succ f =>
    change (match p 0 with | true => 0 | false => firstHitAux p f 1) = 0
    rw [h0]

/-- Causal space `X` foliated by shift-invariant timelike worldlines `worldline : Slice → Int → X`
with decidable causal precedence `leBool` and finite radar horizon `bound`. -/
structure RadarCausalSlice (X Slice : Type) where
  space : SignedCausalSpace X
  leBool : X → X → Bool
  le_iff : ∀ x y, leBool x y = true ↔ space.le x y
  worldline : Slice → Int → X
  shift_invariant : ∀ p q s t,
    space.le (worldline p s) (worldline q t) ↔
      space.le (worldline p 0) (worldline q (t - s))
  bound : Slice → Slice → Nat
  bound_hits : ∀ p q, space.le (worldline p 0) (worldline q (Int.ofNat (bound p q)))

/-- Forward radar hitting distance from `(p, 0)` to worldline `q`. -/
def radarDist {X Slice : Type} (R : RadarCausalSlice X Slice) (p q : Slice) : Nat :=
  firstHitAux (fun d => R.leBool (R.worldline p 0) (R.worldline q (Int.ofNat d))) (R.bound p q) 0

theorem radarDist_hits {X Slice : Type} (R : RadarCausalSlice X Slice) (p q : Slice) :
    R.space.le (R.worldline p 0) (R.worldline q (Int.ofNat (radarDist R p q))) := by
  apply (R.le_iff _ _).mp
  exact firstHitAux_spec (fun d => R.leBool (R.worldline p 0) (R.worldline q (Int.ofNat d)))
    (R.bound p q) 0 (by rw [Nat.zero_add]; exact (R.le_iff _ _).mpr (R.bound_hits p q))

theorem radarDist_le_of_le {X Slice : Type} (R : RadarCausalSlice X Slice) {p q : Slice} {d : Nat}
    (hHit : R.space.le (R.worldline p 0) (R.worldline q (Int.ofNat d))) :
    radarDist R p q ≤ d := by
  cases Nat.le_or_le d (R.bound p q) with
  | inl hLe =>
    have hTrue : R.leBool (R.worldline p 0) (R.worldline q (Int.ofNat d)) = true :=
      (R.le_iff _ _).mpr hHit
    exact firstHitAux_le_of_true _ (R.bound p q) 0 d (Nat.zero_le d) (Nat.zero_add _ ▸ hLe) hTrue
  | inr hGe =>
    have hBnd := firstHitAux_le_add
      (fun k => R.leBool (R.worldline p 0) (R.worldline q (Int.ofNat k))) (R.bound p q) 0
    rw [Nat.zero_add] at hBnd
    exact Nat.le_trans hBnd hGe

/-- **Radar Reflexivity (`radarDist_self`, `0` axioms):** `radarDist R p p = 0`. -/
theorem radarDist_self {X Slice : Type} (R : RadarCausalSlice X Slice) (p : Slice) :
    radarDist R p p = 0 := by
  apply firstHitAux_eq_zero
  exact (R.le_iff _ _).mpr (R.space.le_refl (R.worldline p 0))

/-- **Radar Triangle Inequality (`radarDist_triangle`, `0` axioms):**
Derived directly from causal transitivity (`R.space.le_trans`) and worldline shift invariance:
`radarDist R p r ≤ radarDist R p q + radarDist R q r`. -/
theorem radarDist_triangle {X Slice : Type} (R : RadarCausalSlice X Slice) (p q r : Slice) :
    radarDist R p r ≤ radarDist R p q + radarDist R q r := by
  have hpq : R.space.le (R.worldline p 0) (R.worldline q (Int.ofNat (radarDist R p q))) :=
    radarDist_hits R p q
  have hqr0 : R.space.le (R.worldline q 0) (R.worldline r (Int.ofNat (radarDist R q r))) :=
    radarDist_hits R q r
  have hqrShift : R.space.le (R.worldline q (Int.ofNat (radarDist R p q)))
      (R.worldline r (Int.ofNat (radarDist R p q + radarDist R q r))) := by
    apply (R.shift_invariant q r (Int.ofNat (radarDist R p q))
      (Int.ofNat (radarDist R p q + radarDist R q r))).mpr
    have hEq : Int.ofNat (radarDist R p q + radarDist R q r) - Int.ofNat (radarDist R p q) =
        Int.ofNat (radarDist R q r) := by
      change (Int.ofNat (radarDist R p q) + Int.ofNat (radarDist R q r)) -
          Int.ofNat (radarDist R p q) = Int.ofNat (radarDist R q r)
      rw [int_add_comm (Int.ofNat (radarDist R p q)) (Int.ofNat (radarDist R q r)),
          int_add_sub_cancel_eq]
    rw [hEq]
    exact hqr0
  exact radarDist_le_of_le R (R.space.le_trans hpq hqrShift)

/-- Time-reversal involution on a `RadarCausalSlice`, reversing causal order and negating
worldline parameter `t ↦ -t`. -/
structure TimeReversalInvolution {X Slice : Type} (R : RadarCausalSlice X Slice) where
  rev : X → X
  le_rev : ∀ x y, R.space.le x y → R.space.le (rev y) (rev x)
  worldline_rev : ∀ p t, rev (R.worldline p t) = R.worldline p (-t)

/-- **Radar Symmetry from Time-Reversal (`radarDist_symm_of_time_reversal`, `0` axioms):**
Every `TimeReversalInvolution` forces `radarDist R p q = radarDist R q p`. -/
theorem radarDist_symm_of_time_reversal {X Slice : Type} {R : RadarCausalSlice X Slice}
    (T : TimeReversalInvolution R) (p q : Slice) :
    radarDist R p q = radarDist R q p := by
  have symm_le : ∀ a b (d : Nat),
      R.space.le (R.worldline a 0) (R.worldline b (Int.ofNat d)) →
      R.space.le (R.worldline b 0) (R.worldline a (Int.ofNat d)) := by
    intro a b d h
    have hRev := T.le_rev _ _ h
    rw [T.worldline_rev, T.worldline_rev] at hRev
    have hNeg0 : -(0 : Int) = 0 := rfl
    rw [hNeg0] at hRev
    have hShift := (R.shift_invariant b a (- Int.ofNat d) 0).mp hRev
    have hSub0 : (0 : Int) - (- Int.ofNat d) = Int.ofNat d := by
      rw [int_sub_neg_add_eq, int_zero_add_eq]
    rw [hSub0] at hShift
    exact hShift
  have h1 : radarDist R p q ≤ radarDist R q p :=
    radarDist_le_of_le R (symm_le q p (radarDist R q p) (radarDist_hits R q p))
  have h2 : radarDist R q p ≤ radarDist R p q :=
    radarDist_le_of_le R (symm_le p q (radarDist R p q) (radarDist_hits R p q))
  exact Nat.le_antisymm h1 h2

/-- Concrete `2D` discrete Minkowski space on `Int × Int` (`(t, x)`). -/
def minkowskiSpace : SignedCausalSpace (Int × Int) where
  le p q := Int.ofNat (Int.natAbs (q.2 - p.2)) ≤ q.1 - p.1
  tau p q := (q.1 - p.1) - Int.ofNat (Int.natAbs (q.2 - p.2))
  le_refl p := by
    rw [int_sub_self_zero, int_sub_self_zero, Int.natAbs_zero]
    exact int_le_refl 0
  le_trans := by
    intro p q r hpq hqr
    have hTri : Int.ofNat (Int.natAbs (r.2 - p.2)) ≤
        Int.ofNat (Int.natAbs (q.2 - p.2)) + Int.ofNat (Int.natAbs (r.2 - q.2)) :=
      int_ofNat_le_of_le (int_natAbs_sub_triangle p.2 q.2 r.2)
    have hAdd := int_add_le_add_both hpq hqr
    rw [int_sub_telescope p.1 q.1 r.1] at hAdd
    exact int_le_trans hTri hAdd
  tau_nonneg := by
    intro p q hpq
    have hSub := int_sub_le_sub_right_zero (Int.ofNat (Int.natAbs (q.2 - p.2))) hpq
    rw [int_sub_self_zero] at hSub
    exact hSub
  tau_self p := by
    rw [int_sub_self_zero, int_sub_self_zero, Int.natAbs_zero]
    rfl
  reverse_triangle := by
    intro p q r _ _
    have hTri : Int.ofNat (Int.natAbs (r.2 - p.2)) ≤
        Int.ofNat (Int.natAbs (q.2 - p.2)) + Int.ofNat (Int.natAbs (r.2 - q.2)) :=
      int_ofNat_le_of_le (int_natAbs_sub_triangle p.2 q.2 r.2)
    have hSub := int_sub_le_sub_left_zero (r.1 - p.1) hTri
    rw [int_sub_add_sub_pair, int_sub_telescope p.1 q.1 r.1]
    exact hSub

/-- Decidable causal check on `minkowskiSpace` using `intBle` (`0`-axiom `Bool`). -/
def minkowskiLeBool (p q : Int × Int) : Bool :=
  intBle (Int.ofNat (Int.natAbs (q.2 - p.2))) (q.1 - p.1)

/-- Concrete `RadarCausalSlice` on `Int × Int` with spatial slice `Slice = Int`. -/
def minkowskiSlice : RadarCausalSlice (Int × Int) Int where
  space := minkowskiSpace
  leBool := minkowskiLeBool
  le_iff _ _ := intBle_true_iff _ _
  worldline x t := (t, x)
  shift_invariant p q s t := by
    change (Int.ofNat (Int.natAbs (q - p)) ≤ t - s) ↔
      (Int.ofNat (Int.natAbs (q - p)) ≤ (t - s) - 0)
    rw [int_sub_zero_eq]
  bound p q := Int.natAbs (q - p)
  bound_hits p q := by
    change Int.ofNat (Int.natAbs (q - p)) ≤ Int.ofNat (Int.natAbs (q - p)) - 0
    rw [int_sub_zero_eq]
    exact int_le_refl _

theorem minkowski_radarDist_eq (x y : Int) :
    radarDist minkowskiSlice x y = Int.natAbs (y - x) := by
  have hLe : radarDist minkowskiSlice x y ≤ Int.natAbs (y - x) := by
    apply radarDist_le_of_le
    change Int.ofNat (Int.natAbs (y - x)) ≤ Int.ofNat (Int.natAbs (y - x)) - 0
    rw [int_sub_zero_eq]
    exact int_le_refl _
  have hHit := radarDist_hits minkowskiSlice x y
  change Int.ofNat (Int.natAbs (y - x)) ≤ Int.ofNat (radarDist minkowskiSlice x y) - 0 at hHit
  rw [int_sub_zero_eq] at hHit
  exact Nat.le_antisymm hLe (int_le_of_ofNat_le hHit)

/-- Explicit time-reversal involution `(t, x) ↦ (-t, x)` on `minkowskiSlice`. -/
def minkowskiTimeReversal : TimeReversalInvolution minkowskiSlice where
  rev p := (-p.1, p.2)
  le_rev := by
    intro p q hpq
    change Int.ofNat (Int.natAbs (p.2 - q.2)) ≤ -p.1 - -q.1
    have hAbs : Int.natAbs (p.2 - q.2) = Int.natAbs (q.2 - p.2) := by
      have hNeg : p.2 - q.2 = -(q.2 - p.2) := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_neg_add_eq, Int.neg_neg, int_add_comm]
      rw [hNeg, Int.natAbs_neg]
    have hTime : -p.1 - -q.1 = q.1 - p.1 := by
      rw [Int.sub_eq_add_neg, Int.neg_neg, int_add_comm, ← Int.sub_eq_add_neg]
    rw [hAbs, hTime]
    exact hpq
  worldline_rev _ _ := rfl

/-- Record characterizing an isometric causal and proper-time product splitting `Int × Slice → X`
with respect to a `RadarCausalSlice`. -/
structure IsometricProductSplitting {X Slice : Type} (R : RadarCausalSlice X Slice)
    (Φ : Int × Slice → X) : Prop where
  fiber_lines : ∀ σ : Slice, IsCompleteTimelikeLine R.space (fun t => Φ (t, σ))
  causal_cone : ∀ (s t : Int) (p q : Slice),
    R.space.le (Φ (s, p)) (Φ (t, q)) ↔ Int.ofNat (radarDist R p q) ≤ t - s
  tau_cone : ∀ (s t : Int) (p q : Slice),
    R.space.tau (Φ (s, p)) (Φ (t, q)) = (t - s) - Int.ofNat (radarDist R p q)

/-- **2D Minkowski Grid Isometric Splitting (`minkowskiGrid2D_splits_isometrically`, `0` axioms):**
The concrete 2D Minkowski lattice `minkowskiSpace` splits isometrically over `(Int, radarDist)`
with symmetric radar metric `radarDist minkowskiSlice x y = Int.natAbs (y - x)`. -/
theorem minkowskiGrid2D_splits_isometrically :
    IsometricProductSplitting minkowskiSlice id ∧
    (∀ x y : Int, radarDist minkowskiSlice x y = radarDist minkowskiSlice y x) ∧
    (∀ x y z : Int, radarDist minkowskiSlice x z ≤
      radarDist minkowskiSlice x y + radarDist minkowskiSlice y z) := by
  refine ⟨?_, radarDist_symm_of_time_reversal minkowskiTimeReversal,
    radarDist_triangle minkowskiSlice⟩
  constructor
  · intro σ
    constructor
    · intro s t hst
      change Int.ofNat (Int.natAbs (σ - σ)) ≤ t - s
      rw [int_sub_self_zero, Int.natAbs_zero]
      have hSub := int_sub_le_sub_right_zero s hst
      rw [int_sub_self_zero] at hSub
      exact hSub
    · intro s t _
      change (t - s) - Int.ofNat (Int.natAbs (σ - σ)) = t - s
      rw [int_sub_self_zero, Int.natAbs_zero]
      exact int_sub_zero_eq (t - s)
  · intro s t p q
    rw [minkowski_radarDist_eq]
    exact Iff.rfl
  · intro s t p q
    rw [minkowski_radarDist_eq]
    rfl

/-! ## 5. Sharp Curved-Cone Countermodel (`curved_cone_gap_strictly_positive`) -/

/-- Two-worldline carrier `Int × Bool`: `false` is the base line `γ`, `true` is the off-line
worldline containing `twoLineOff = (0, true)`. -/
abbrev TwoLineCarrier := Int × Bool

/-- Distinguished complete timelike base line `γ(t) = (t, false)`. -/
def twoLineBase (t : Int) : TwoLineCarrier := (t, false)

/-- Off-line witness event `(0, true)`. -/
def twoLineOff : TwoLineCarrier := (0, true)

/-- Decidable `Bool` spatial offset (`0` on same worldline, `1` across worldlines). -/
def boolSep : Bool → Bool → Int
  | false, false => 0
  | true, true => 0
  | false, true => 1
  | true, false => 1

theorem boolSep_triangle (a b c : Bool) : boolSep a c ≤ boolSep a b + boolSep b c := by
  cases a <;> cases b <;> cases c <;> exact Int.NonNeg.mk _

theorem boolSep_nonneg (a b : Bool) : (0 : Int) ≤ boolSep a b := by
  cases a <;> cases b <;> exact Int.NonNeg.mk _

/-- Flat parallel two-line `SignedCausalSpace` where off-line events have zero Busemann gap. -/
def flatParallelSpace : SignedCausalSpace TwoLineCarrier where
  le p q := boolSep p.2 q.2 ≤ q.1 - p.1
  tau p q := q.1 - p.1
  le_refl p := by
    cases p.2 with
    | false =>
      change (0 : Int) ≤ p.1 - p.1
      rw [int_sub_self_zero]
      exact int_le_refl 0
    | true =>
      change (0 : Int) ≤ p.1 - p.1
      rw [int_sub_self_zero]
      exact int_le_refl 0
  le_trans := by
    intro p q r hpq hqr
    have hAdd := int_add_le_add_both hpq hqr
    rw [int_sub_telescope p.1 q.1 r.1] at hAdd
    exact int_le_trans (boolSep_triangle p.2 q.2 r.2) hAdd
  tau_nonneg := fun hpq => int_le_trans (boolSep_nonneg _ _) hpq
  tau_self p := int_sub_self_zero p.1
  reverse_triangle := by
    intro p q r _ _
    rw [int_sub_telescope p.1 q.1 r.1]
    exact int_le_refl _

/-- Curved-cone two-line `SignedCausalSpace`: identical causal order `le` and identical on-line
proper time to `flatParallelSpace`, but pinched off-line proper time `(q.1 - p.1) - 1`. -/
def curvedConeSpace : SignedCausalSpace TwoLineCarrier where
  le p q := boolSep p.2 q.2 ≤ q.1 - p.1
  tau p q := (q.1 - p.1) - boolSep p.2 q.2
  le_refl p := flatParallelSpace.le_refl p
  le_trans := flatParallelSpace.le_trans
  tau_nonneg := by
    intro p q hpq
    have hSub := int_sub_le_sub_right_zero (boolSep p.2 q.2) hpq
    rw [int_sub_self_zero] at hSub
    exact hSub
  tau_self p := by
    cases hb : p.2 with
    | false =>
      change (p.1 - p.1) - boolSep false false = 0
      rw [int_sub_self_zero]; rfl
    | true =>
      change (p.1 - p.1) - boolSep true true = 0
      rw [int_sub_self_zero]; rfl
  reverse_triangle := by
    intro p q r _ _
    have hSub := int_sub_le_sub_left_zero (r.1 - p.1) (boolSep_triangle p.2 q.2 r.2)
    rw [int_sub_add_sub_pair, int_sub_telescope p.1 q.1 r.1]
    exact hSub

/-- Line-only indistinguishability: two `SignedCausalSpace TwoLineCarrier` models agree on
every causal relation `le` and every on-line proper time `tau (twoLineBase s) (twoLineBase t)`. -/
def LineOnlyAgree (S₁ S₂ : SignedCausalSpace TwoLineCarrier) : Prop :=
  (∀ p q, S₁.le p q ↔ S₂.le p q) ∧
  (∀ s t, S₁.tau (twoLineBase s) (twoLineBase t) = S₂.tau (twoLineBase s) (twoLineBase t))

/-- Line-plus-cone observation adding off-line Busemann gap at `twoLineOff`. -/
def LineAndGapAgree (S₁ S₂ : SignedCausalSpace TwoLineCarrier) : Prop :=
  LineOnlyAgree S₁ S₂ ∧
  busemannGap S₁ twoLineBase twoLineOff 1 1 = busemannGap S₂ twoLineBase twoLineOff 1 1

/-- Vanishing Busemann gap predicate at `twoLineOff` along `twoLineBase`. -/
def ZeroOffLineBusemannGap (S : SignedCausalSpace TwoLineCarrier) : Prop :=
  busemannGap S twoLineBase twoLineOff 1 1 = 0

theorem twoLineBase_complete_flat : IsCompleteTimelikeLine flatParallelSpace twoLineBase := by
  constructor
  · intro s t hst
    change (0 : Int) ≤ t - s
    have hSub := int_sub_le_sub_right_zero s hst
    rw [int_sub_self_zero] at hSub
    exact hSub
  · intro _ _ _; rfl

theorem twoLineBase_complete_curved : IsCompleteTimelikeLine curvedConeSpace twoLineBase := by
  constructor
  · intro s t hst
    exact twoLineBase_complete_flat.causal hst
  · intro s t _
    change (t - s) - 0 = t - s
    exact int_sub_zero_eq (t - s)

theorem flat_vs_curved_busemann_gaps :
    busemannGap flatParallelSpace twoLineBase twoLineOff 1 1 = 0 ∧
    busemannGap curvedConeSpace twoLineBase twoLineOff 1 1 = 2 := by
  refine ⟨rfl, rfl⟩

/-- **Sharp Curved-Cone Gap & Line-Only Blindness Countermodel (`curved_cone_gap_strictly_positive`, `0` axioms):**
1. `flatParallelSpace` and `curvedConeSpace` agree identically on all causal orders and on-line
   proper times (`LineOnlyAgree`), while `flatParallelSpace` has `busemannGap = 0` and
   `curvedConeSpace` has strictly positive gap `busemannGap = 2 > 0`.
2. Via `Becoming.Kernel.Modal.agree_refutes_closed_cert`, no `LineOnlyAgree`-closed certificate
   can be both complete and sound for `ZeroOffLineBusemannGap`.
3. Widening to `LineAndGapAgree` strictly refines `LineOnlyAgree` and separates flat vs. curved
   cone regimes (`Becoming.Kernel.Modal.widening_refines_separates`). -/
theorem curved_cone_gap_strictly_positive
    (cert : SignedCausalSpace TwoLineCarrier → Prop)
    (hClosed : Closed LineOnlyAgree cert) :
    ((0 : Int) < busemannGap curvedConeSpace twoLineBase twoLineOff 1 1) ∧
    (((∀ S, cert S → ZeroOffLineBusemannGap S) → ¬ cert flatParallelSpace) ∧
     ¬ ((∀ S, ZeroOffLineBusemannGap S → cert S) ∧ (∀ S, cert S → ZeroOffLineBusemannGap S))) ∧
    ((¬ ∃ c : SignedCausalSpace TwoLineCarrier → Prop,
        Closed LineOnlyAgree c ∧ ∀ S, c S ↔ ZeroOffLineBusemannGap S) ∧
     ¬ LineAndGapAgree flatParallelSpace curvedConeSpace) := by
  have hAgree : LineOnlyAgree flatParallelSpace curvedConeSpace := by
    refine ⟨fun _ _ => Iff.rfl, fun s t => ?_⟩
    change t - s = (t - s) - 0
    exact (int_sub_zero_eq (t - s)).symm
  have hYes : ZeroOffLineBusemannGap flatParallelSpace := rfl
  have hNo : ¬ ZeroOffLineBusemannGap curvedConeSpace := by
    intro h
    change (2 : Int) = 0 at h
    exact two_ne_zero_int h
  have hRef := agree_refutes_closed_cert hAgree hYes hNo cert hClosed
  have hExactGap : ∃ c : SignedCausalSpace TwoLineCarrier → Prop,
      Closed LineAndGapAgree c ∧ ∀ S, c S ↔ ZeroOffLineBusemannGap S :=
    ⟨ZeroOffLineBusemannGap,
     fun _ hZ _ hPair => hPair.2.symm.trans hZ,
     fun _ => Iff.rfl⟩
  have hWide := widening_refines_separates
    (AgreeCoarse := LineOnlyAgree) (AgreeWide := LineAndGapAgree)
    (PropU := ZeroOffLineBusemannGap)
    (fun _ _ h => h.1) hAgree hYes hNo hExactGap
  exact ⟨zero_lt_two_int, ⟨hRef.1, hRef.2.2⟩, ⟨hWide.2.1, hWide.2.2.1⟩⟩

/-! ## 6. `Viability.Kernel` / `Gfp` Persistence and Bridges from `CausalPoset` + `DiscreteLorentzianSpace` -/

/-- Discrete time-translation process along parallel worldlines `w : Slice → Int → X`. -/
def parallelShiftProcess {X Slice : Type} (_ : Slice → Int → X) :
    Process (Slice × Int) Int :=
  ⟨fun s dt s' => s'.1 = s.1 ∧ s'.2 = s.2 + dt⟩

/-- State `(p, t)` lies on a complete integer timelike line `w p` in `S`. -/
def OnCompleteParallelLine {X Slice : Type} (S : SignedCausalSpace X)
    (w : Slice → Int → X) (s : Slice × Int) : Prop :=
  IsCompleteTimelikeLine S (w s.1)

/-- State `(p, t)` lies on a complete parallel line `w p` calibrated at zero Busemann gap to
reference line `w p₀` at every integer time on fiber `p`. -/
def ParallelZeroGapFiber {X Slice : Type} (S : SignedCausalSpace X)
    (w : Slice → Int → X) (p₀ : Slice) (s : Slice × Int) : Prop :=
  IsCompleteTimelikeLine S (w s.1) ∧
  ∀ u : Int, ∃ r : Nat, busemannGap S (w p₀) (w s.1 u) r r = 0

/-- **Parallel Lines Persist in `Becoming.Viability.Kernel` & `Modal.Gfp` (`parallel_lines_persist_in_viability_kernel`, `0` axioms):**
`OnCompleteParallelLine` is `Modal.Closed` under `procStepRel (parallelShiftProcess w)` and sits
inside `Becoming.Viability.Kernel` and `Becoming.Kernel.Modal.Gfp`. -/
theorem parallel_lines_persist_in_viability_kernel {X Slice : Type}
    (S : SignedCausalSpace X) (w : Slice → Int → X) :
    Closed (procStepRel (parallelShiftProcess w)) (OnCompleteParallelLine S w) ∧
    (∀ s : Slice × Int, OnCompleteParallelLine S w s →
      Viability.Kernel (parallelShiftProcess w) (OnCompleteParallelLine S w) s ∧
      Gfp (guardBoxOp (procStepRel (parallelShiftProcess w)) (OnCompleteParallelLine S w)) s) :=
  viability_gfp_of_invariant fun s _ s' hStep hs => by
    change s'.1 = s.1 ∧ s'.2 = s.2 + _ at hStep
    change IsCompleteTimelikeLine S (w s'.1)
    rw [hStep.1]
    exact hs

/-- Zero-gap parallel fibers persist eternally in `Becoming.Viability.Kernel` and `Modal.Gfp`. -/
theorem parallel_zero_gap_fiber_gfp {X Slice : Type}
    (S : SignedCausalSpace X) (w : Slice → Int → X) (p₀ : Slice) :
    Closed (procStepRel (parallelShiftProcess w)) (ParallelZeroGapFiber S w p₀) ∧
    (∀ s : Slice × Int, ParallelZeroGapFiber S w p₀ s →
      Viability.Kernel (parallelShiftProcess w) (ParallelZeroGapFiber S w p₀) s ∧
      Gfp (guardBoxOp (procStepRel (parallelShiftProcess w))
        (ParallelZeroGapFiber S w p₀)) s) :=
  viability_gfp_of_invariant fun s _ s' hStep hs => by
    change s'.1 = s.1 ∧ s'.2 = s.2 + _ at hStep
    change IsCompleteTimelikeLine S (w s'.1) ∧
      ∀ u : Int, ∃ r : Nat, busemannGap S (w p₀) (w s'.1 u) r r = 0
    rw [hStep.1]
    exact hs

/-- Paired geodesic proper-time anchor for parallel causal segments `(x, y)` and `(u, v)` of
equal proper time `len` in a `CausalPoset`. -/
def ParallelGeodesicAnchor (x y u v len : Nat) (C : CausalPoset) : Prop :=
  x < C.size ∧ y < C.size ∧ u < C.size ∧ v < C.size ∧
  properTime C x y = len ∧ properTime C u v = len

/-- **Parallel Geodesic Anchors Persist in `Viability.Kernel` / `Gfp` Under Sequential Growth (`parallel_lines_seqGrowth_gfp`, `0` axioms):**
Every Rideout–Sorkin `SeqGrowthStep` preserves `ParallelGeodesicAnchor`, placing every anchored
`CausalPoset` inside `Becoming.Viability.Kernel seqGrowthProcess` and `Modal.Gfp`. -/
theorem parallel_lines_seqGrowth_gfp (x y u v len : Nat) :
    Closed (procStepRel seqGrowthProcess) (ParallelGeodesicAnchor x y u v len) ∧
    (∀ C, ParallelGeodesicAnchor x y u v len C →
      Viability.Kernel seqGrowthProcess (ParallelGeodesicAnchor x y u v len) C ∧
      Gfp (guardBoxOp (procStepRel seqGrowthProcess) (ParallelGeodesicAnchor x y u v len)) C) :=
  viability_gfp_of_invariant fun C _ C' hStep ⟨hx, hy, hu, hv, hxy, huv⟩ =>
    ⟨hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hx,
     hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hy,
     hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hu,
     hStep.size_eq.symm ▸ Nat.lt_succ_of_lt hv,
     (seqGrowthStep_preserves_properTime hStep hx hy).trans hxy,
     (seqGrowthStep_preserves_properTime hStep hu hv).trans huv⟩

theorem causalPoset_rel_self_false (C : CausalPoset) (x : Nat) : C.rel x x = false := by
  cases h : C.rel x x with
  | false => rfl
  | true =>
    have hx : x < C.size := (C.bounded x x h).1
    exact Bool.noConfusion (h.symm.trans (C.irrefl x hx))

/-- Shared reflexive lift from any strict causal preorder `(X, prec, tau)` satisfying diagonal
vanishing and the reverse triangle inequality into `SignedCausalSpace X`. -/
def preorderToSignedCausalSpace {X : Type} (prec : X → X → Prop)
    (prec_trans : ∀ {x y z}, prec x y → prec y z → prec x z)
    (tau : X → X → Nat)
    (tau_diag : ∀ x, tau x x = 0)
    (rev_tri : ∀ {x y z}, prec x y → prec y z → tau x y + tau y z ≤ tau x z) :
    SignedCausalSpace X where
  le x y := x = y ∨ prec x y
  tau x y := Int.ofNat (tau x y)
  le_refl x := Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    cases hxy with
    | inl hEq => exact hEq ▸ hyz
    | inr hPrecXY =>
      cases hyz with
      | inl hEq => exact Or.inr (hEq ▸ hPrecXY)
      | inr hPrecYZ => exact Or.inr (prec_trans hPrecXY hPrecYZ)
  tau_nonneg _ := Int.natCast_nonneg _
  tau_self x := by
    rw [tau_diag x]
    rfl
  reverse_triangle := by
    intro x y z hxy hyz
    cases hxy with
    | inl hEq =>
      rw [← hEq, tau_diag x]
      change (0 : Int) + Int.ofNat (tau x z) ≤ Int.ofNat (tau x z)
      rw [int_zero_add_eq]
      exact int_le_refl _
    | inr hPrecXY =>
      cases hyz with
      | inl hEq =>
        rw [← hEq, tau_diag y]
        change Int.ofNat (tau x y) + (0 : Int) ≤ Int.ofNat (tau x y)
        rw [int_add_zero_eq]
        exact int_le_refl _
      | inr hPrecYZ =>
        have hRev := rev_tri hPrecXY hPrecYZ
        change Int.ofNat (tau x y) + Int.ofNat (tau y z) ≤ Int.ofNat (tau x z)
        have hAdd : Int.ofNat (tau x y) + Int.ofNat (tau y z) =
            Int.ofNat (tau x y + tau y z) := rfl
        rw [hAdd]
        exact int_ofNat_le_of_le hRev

/-- Bridge from any `DiscreteLorentzianSpace` (`ContinuumPreGeometry`) to `SignedCausalSpace S.X`. -/
def discreteLorentzianToSignedCausalSpace (S : DiscreteLorentzianSpace) :
    SignedCausalSpace S.X :=
  preorderToSignedCausalSpace S.prec (fun hxy hyz => S.prec_trans _ _ _ hxy hyz)
    S.tau S.tau_diag (fun hxy hyz => S.rev_triangle _ _ _ hxy hyz)

/-- Bridge from any finite `CausalPoset` (`CFP9DiscreteGaugeGravity.DynamicCausalSets`) to
`SignedCausalSpace Nat` whose `tau` is `Int.ofNat (properTime C x y)` and whose reverse triangle
inequality is `CausalOrderAndProperTime.properTime_reverse_triangle`. -/
def causalPosetToSignedCausalSpace (C : CausalPoset) : SignedCausalSpace Nat :=
  preorderToSignedCausalSpace C.prec
    (fun {x y z} hxy hyz =>
      C.trans x y z (C.bounded x y hxy).1 (C.bounded x y hxy).2 (C.bounded y z hyz).2 hxy hyz)
    (properTime C)
    (fun x => properTime_eq_zero_of_not_prec C (causalPoset_rel_self_false C x))
    (fun hxy hyz => properTime_reverse_triangle C hxy hyz)

/-- **Busemann Steepness & Sandwich on `DiscreteLorentzianSpace` (`discreteLorentzian_busemann_steep`, `0` axioms):**
Lifts any `S : DiscreteLorentzianSpace` to `SignedCausalSpace S.X` and establishes
`bPlusApprox`/`bMinusApprox` `1`-steepness and `bMinusApprox ≤ bPlusApprox`. -/
theorem discreteLorentzian_busemann_steep (S : DiscreteLorentzianSpace) (γ : Int → S.X)
    (hLine : IsCompleteTimelikeLine (discreteLorentzianToSignedCausalSpace S) γ)
    {x y : S.X} (hxy : S.prec x y) :
    (∀ r : Nat, (discreteLorentzianToSignedCausalSpace S).le y (γ (Int.ofNat r)) →
      bPlusApprox (discreteLorentzianToSignedCausalSpace S) γ x r + Int.ofNat (S.tau x y) ≤
      bPlusApprox (discreteLorentzianToSignedCausalSpace S) γ y r) ∧
    (∀ r : Nat, (discreteLorentzianToSignedCausalSpace S).le (γ (- Int.ofNat r)) x →
      bMinusApprox (discreteLorentzianToSignedCausalSpace S) γ x r + Int.ofNat (S.tau x y) ≤
      bMinusApprox (discreteLorentzianToSignedCausalSpace S) γ y r) ∧
    (∀ r₁ r₂ : Nat,
      (discreteLorentzianToSignedCausalSpace S).le (γ (- Int.ofNat r₁)) x →
      (discreteLorentzianToSignedCausalSpace S).le x (γ (Int.ofNat r₂)) →
      bMinusApprox (discreteLorentzianToSignedCausalSpace S) γ x r₁ ≤
      bPlusApprox (discreteLorentzianToSignedCausalSpace S) γ x r₂) := by
  have hLe : (discreteLorentzianToSignedCausalSpace S).le x y := Or.inr hxy
  have hSteep := busemann_steep_time_function
    (S := discreteLorentzianToSignedCausalSpace S) (γ := γ) hLe
  exact ⟨hSteep.1, hSteep.2, fun _ _ hPast hFut =>
    bMinusApprox_le_bPlusApprox hLine hPast hFut⟩

/-- **Busemann Steepness and Sandwich from `properTime_reverse_triangle` (`causalPoset_busemann_steep_from_properTime`, `0` axioms):**
In `causalPosetToSignedCausalSpace C`, any strict causal step `C.prec x y` advances both
`bPlusApprox` and `bMinusApprox` by at least `Int.ofNat (properTime C x y)`, and every
bracketed element satisfies `bMinusApprox ≤ bPlusApprox`. -/
theorem causalPoset_busemann_steep_from_properTime (C : CausalPoset) (γ : Int → Nat)
    (hLine : IsCompleteTimelikeLine (causalPosetToSignedCausalSpace C) γ)
    {x y : Nat} (hxy : C.prec x y) :
    (∀ r : Nat, (causalPosetToSignedCausalSpace C).le y (γ (Int.ofNat r)) →
      bPlusApprox (causalPosetToSignedCausalSpace C) γ x r + Int.ofNat (properTime C x y) ≤
      bPlusApprox (causalPosetToSignedCausalSpace C) γ y r) ∧
    (∀ r : Nat, (causalPosetToSignedCausalSpace C).le (γ (- Int.ofNat r)) x →
      bMinusApprox (causalPosetToSignedCausalSpace C) γ x r + Int.ofNat (properTime C x y) ≤
      bMinusApprox (causalPosetToSignedCausalSpace C) γ y r) ∧
    (∀ r₁ r₂ : Nat,
      (causalPosetToSignedCausalSpace C).le (γ (- Int.ofNat r₁)) x →
      (causalPosetToSignedCausalSpace C).le x (γ (Int.ofNat r₂)) →
      bMinusApprox (causalPosetToSignedCausalSpace C) γ x r₁ ≤
      bPlusApprox (causalPosetToSignedCausalSpace C) γ x r₂) := by
  have hLe : (causalPosetToSignedCausalSpace C).le x y := Or.inr hxy
  have hSteep := busemann_steep_time_function (S := causalPosetToSignedCausalSpace C) (γ := γ) hLe
  exact ⟨hSteep.1, hSteep.2, fun _ _ hPast hFut =>
    bMinusApprox_le_bPlusApprox hLine hPast hFut⟩

end DiscreteCausalSpacetime
