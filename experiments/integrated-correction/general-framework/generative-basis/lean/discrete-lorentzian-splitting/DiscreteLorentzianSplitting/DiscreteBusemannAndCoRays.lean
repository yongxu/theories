import Becoming.Kernel.Modal

/-!
# Discrete Busemann Functions, Steepness, and Co-Ray Gluing (`DiscreteLorentzianSplitting.DiscreteBusemannAndCoRays`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.Kernel.Modal` without `Mathlib`,
`Std`, `Lean`, `propext`, `Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Formalizes the discrete Lorentzian Busemann apparatus over an integer-valued `SignedCausalSpace`:
1. **Causal and proper-time space (`SignedCausalSpace`, `IsCompleteTimelikeLine`, `IsFutureTimelikeRay`, `IsPastTimelikeRay`):**
   Models a causal preorder `le` equipped with integer time separation `tau` obeying non-negativity
   on causal pairs, vanishing on self-pairs, and the reverse triangle inequality
   `tau x y + tau y z ≤ tau x z`.
2. **Busemann approximations & monotonicity (`bPlusApprox`, `bMinusApprox`, `bPlusApprox_antitone`, `bMinusApprox_monotone`):**
   Proves `bPlusApprox S γ x r := r - tau x (γ r)` is antitone in `r` and
   `bMinusApprox S γ x r := tau (γ (-r)) x - r` is monotone in `r` directly from the reverse
   triangle inequality.
3. **Sandwich & vanishing gap on the line (`bMinusApprox_le_bPlusApprox`, `busemann_gap_vanishes_on_line`):**
   Establishes `bMinusApprox S γ x r₁ ≤ bPlusApprox S γ x r₂` on every causally bracketed point
   and proves both Busemann approximations equal the line parameter `t` (gap `0`) along `γ t`.
4. **Steepness (`busemann_steep_time_function`):**
   Proves both `bPlusApprox · r` and `bMinusApprox · r` are `1`-steep discrete time functions:
   `le x y → f x + tau x y ≤ f y`.
5. **Co-ray gluing (`gluedLine`, `zero_gap_glues_complete_line`):**
   Glues any past `b⁻`-calibrated co-ray and future `b⁺`-calibrated co-ray meeting at a zero-gap
   point `x` into a complete integer timelike line `Int → X` passing through `x`.
-/

namespace DiscreteLorentzianSplitting

/-! ## 1. `0`-Axiom `Int` Arithmetic Helpers -/

theorem int_sub_le_sub_left {a b : Int} (c : Int) (h : a ≤ b) : c - b ≤ c - a := by
  have hNeg : -b ≤ -a := Int.neg_le_neg h
  have hAdd := Int.add_le_add_left hNeg c
  rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at hAdd
  exact hAdd

theorem int_sub_le_sub_right {a b : Int} (c : Int) (h : a ≤ b) : a - c ≤ b - c := by
  have hAdd := Int.add_le_add_right h (-c)
  rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at hAdd
  exact hAdd

theorem int_add_sub_assoc_eq (a b c : Int) : a + (b - c) = (a + b) - c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]

theorem int_add_neg_cancel_right (a b : Int) : (a + b) + -b = a := by
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero]

theorem int_rearrange_sub_le {a b c d : Int} (h : a + (b - c) ≤ d) : b - d ≤ c - a := by
  have h1 : a + b - c ≤ d := by
    rw [← int_add_sub_assoc_eq]
    exact h
  have h2 : a + b ≤ d + c := by
    have hAdd := Int.add_le_add_right h1 c
    rw [Int.sub_add_cancel] at hAdd
    exact hAdd
  have h3 : b + a ≤ c + d := by
    rw [Int.add_comm b a, Int.add_comm c d]
    exact h2
  have h4 : b ≤ (c + d) - a := by
    have hSub := int_sub_le_sub_right a h3
    rw [Int.add_sub_cancel] at hSub
    exact hSub
  have h5 : b - d ≤ ((c + d) - a) - d := int_sub_le_sub_right d h4
  have hEq : ((c + d) - a) - d = c - a := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-a) (-d),
        ← Int.add_assoc, int_add_neg_cancel_right, ← Int.sub_eq_add_neg]
  rw [hEq] at h5
  exact h5

theorem int_rearrange_sub_left_le {a b c d : Int} (h : (c - b) + a ≤ d) : a - b ≤ d - c := by
  have h1 : (c + a) - b ≤ d := by
    have hEq : (c - b) + a = (c + a) - b := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-b) a,
          ← Int.add_assoc]
    rw [← hEq]
    exact h
  have h2 : c + a ≤ d + b := by
    have hAdd := Int.add_le_add_right h1 b
    rw [Int.sub_add_cancel] at hAdd
    exact hAdd
  have h3 : a + c ≤ d + b := by
    rw [Int.add_comm a c]
    exact h2
  have h4 : a ≤ (d + b) - c := by
    have hSub := int_sub_le_sub_right c h3
    rw [Int.add_sub_cancel] at hSub
    exact hSub
  have h5 : a - b ≤ ((d + b) - c) - b := int_sub_le_sub_right b h4
  have hEq : ((d + b) - c) - b = d - c := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-c) (-b),
        ← Int.add_assoc, int_add_neg_cancel_right, ← Int.sub_eq_add_neg]
  rw [hEq] at h5
  exact h5

theorem int_rearrange_add_le_add {a b c d : Int} (h : a + b ≤ c + d) : a - d ≤ c - b := by
  have h1 : (a + b) - d ≤ c := by
    have hSub := int_sub_le_sub_right d h
    rw [Int.add_sub_cancel] at hSub
    exact hSub
  have h2 : (a - d) + b ≤ c := by
    have hEq : (a + b) - d = (a - d) + b := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm b (-d),
          ← Int.add_assoc]
    rw [← hEq]
    exact h1
  have hSub := int_sub_le_sub_right b h2
  rw [Int.add_sub_cancel] at hSub
  exact hSub

theorem int_sub_self_sub_eq (r t : Int) : r - (r - t) = t := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
      ← Int.add_assoc, Int.add_right_neg, Int.zero_add]

theorem int_sub_neg_sub_eq (r t : Int) : (t - (-r)) - r = t := by
  rw [Int.sub_neg, Int.add_sub_cancel]

theorem int_not_ofNat_le_negSucc (m n : Nat) : ¬ (Int.ofNat m ≤ Int.negSucc n) := by
  intro h
  have h1 : Int.ofNat 0 ≤ Int.ofNat m := Int.ofNat_le.mpr (Nat.zero_le m)
  have h2 : (0 : Int) ≤ Int.negSucc n := Int.le_trans h1 h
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
  have hrInt : Int.ofNat r₁ ≤ Int.ofNat r₂ := Int.ofNat_le.mpr hr
  have hLineLe : S.le (γ (Int.ofNat r₁)) (γ (Int.ofNat r₂)) := hLine.causal hrInt
  have hRev := S.reverse_triangle hPast hLineLe
  rw [hLine.unit_tau hrInt] at hRev
  exact int_rearrange_sub_le hRev

/-- **Past Busemann Monotonicity (`bMinusApprox_monotone`, `0` axioms):**
Whenever `γ(-r₁) ≤ x` and `r₁ ≤ r₂`, `bMinusApprox S γ x r₁ ≤ bMinusApprox S γ x r₂`. -/
theorem bMinusApprox_monotone {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) {x : X} {r₁ r₂ : Nat}
    (hr : r₁ ≤ r₂) (hFut : S.le (γ (- Int.ofNat r₁)) x) :
    bMinusApprox S γ x r₁ ≤ bMinusApprox S γ x r₂ := by
  have hrNeg : - Int.ofNat r₂ ≤ - Int.ofNat r₁ := Int.neg_le_neg (Int.ofNat_le.mpr hr)
  have hLineLe : S.le (γ (- Int.ofNat r₂)) (γ (- Int.ofNat r₁)) := hLine.causal hrNeg
  have hRev := S.reverse_triangle hLineLe hFut
  have hUnit : S.tau (γ (- Int.ofNat r₂)) (γ (- Int.ofNat r₁)) =
      Int.ofNat r₂ - Int.ofNat r₁ := by
    rw [hLine.unit_tau hrNeg, Int.sub_neg, Int.add_comm]
    rfl
  rw [hUnit] at hRev
  exact int_rearrange_sub_left_le hRev

/-- **Busemann Ordering Sandwich (`bMinusApprox_le_bPlusApprox`, `0` axioms):**
On any point `x` causally bracketed by `γ(-r₁) ≤ x ≤ γ(r₂)`, the past Busemann approximation
never exceeds the future Busemann approximation (`bMinusApprox ≤ bPlusApprox` and `0 ≤ busemannGap`). -/
theorem bMinusApprox_le_bPlusApprox {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) {x : X} {r₁ r₂ : Nat}
    (hPast : S.le (γ (- Int.ofNat r₁)) x) (hFut : S.le x (γ (Int.ofNat r₂))) :
    bMinusApprox S γ x r₁ ≤ bPlusApprox S γ x r₂ := by
  have hSpan : - Int.ofNat r₁ ≤ Int.ofNat r₂ :=
    Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg r₁)) (Int.natCast_nonneg r₂)
  have hRev := S.reverse_triangle hPast hFut
  have hUnit : S.tau (γ (- Int.ofNat r₁)) (γ (Int.ofNat r₂)) =
      Int.ofNat r₂ + Int.ofNat r₁ := by
    rw [hLine.unit_tau hSpan, Int.sub_neg]
  rw [hUnit] at hRev
  exact int_rearrange_add_le_add hRev

/-- Non-negativity of `busemannGap` on every causally bracketed point. -/
theorem busemannGap_nonneg {X : Type} {S : SignedCausalSpace X} {γ : Int → X}
    (hLine : IsCompleteTimelikeLine S γ) {x : X} {rMinus rPlus : Nat}
    (hPast : S.le (γ (- Int.ofNat rMinus)) x) (hFut : S.le x (γ (Int.ofNat rPlus))) :
    (0 : Int) ≤ busemannGap S γ x rMinus rPlus := by
  have hLe := bMinusApprox_le_bPlusApprox hLine hPast hFut
  have hSub := int_sub_le_sub_right (bMinusApprox S γ x rMinus) hLe
  rw [Int.sub_self] at hSub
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
  rw [hP, hM, Int.sub_self]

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
    have hSub := int_sub_le_sub_left (Int.ofNat r) hRev
    have hEq : Int.ofNat r - (S.tau x y + S.tau y (γ (Int.ofNat r))) =
        (Int.ofNat r - S.tau y (γ (Int.ofNat r))) - S.tau x y := by
      rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_comm (- S.tau x y) (- S.tau y (γ (Int.ofNat r))),
          ← Int.add_assoc, ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]
    rw [hEq] at hSub
    have hAdd := Int.add_le_add_right hSub (S.tau x y)
    rw [Int.sub_add_cancel] at hAdd
    exact hAdd
  · have hRev := S.reverse_triangle hx hxy
    have hSub := int_sub_le_sub_right (Int.ofNat r) hRev
    have hEq : (S.tau (γ (- Int.ofNat r)) x + S.tau x y) - Int.ofNat r =
        (S.tau (γ (- Int.ofNat r)) x - Int.ofNat r) + S.tau x y := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (S.tau x y) (- Int.ofNat r),
          ← Int.add_assoc]
    rw [hEq] at hSub
    exact hSub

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
  have hSpan : - Int.ofNat rMinus ≤ Int.ofNat rPlus :=
    Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg rMinus)) (Int.natCast_nonneg rPlus)
  have _ := S.reverse_triangle hPast hFut
  have hUnit : S.tau (γ (- Int.ofNat rMinus)) (γ (Int.ofNat rPlus)) =
      Int.ofNat rPlus + Int.ofNat rMinus := by
    rw [hLine.unit_tau hSpan, Int.sub_neg]
  have hEqB : bPlusApprox S γ x rPlus = bMinusApprox S γ x rMinus := by
    have hAdd := congrArg (· + bMinusApprox S γ x rMinus) hZero
    change (bPlusApprox S γ x rPlus - bMinusApprox S γ x rMinus) + bMinusApprox S γ x rMinus =
      (0 : Int) + bMinusApprox S γ x rMinus at hAdd
    rw [Int.sub_add_cancel, Int.zero_add] at hAdd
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
      rw [Int.sub_add_cancel] at hAdd
      have hSwap : (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus))) + Int.ofNat rMinus =
          Int.ofNat rPlus + Int.ofNat rMinus - S.tau x (γ (Int.ofNat rPlus)) := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
            Int.add_comm (- S.tau x (γ (Int.ofNat rPlus))) (Int.ofNat rMinus), ← Int.add_assoc]
      rw [hSwap] at hAdd
      exact hAdd
    have h3 := congrArg (· + S.tau x (γ (Int.ofNat rPlus))) h2
    change (Int.ofNat rPlus + Int.ofNat rMinus - S.tau x (γ (Int.ofNat rPlus))) +
        S.tau x (γ (Int.ofNat rPlus)) =
      S.tau (γ (- Int.ofNat rMinus)) x + S.tau x (γ (Int.ofNat rPlus)) at h3
    rw [Int.sub_add_cancel] at h3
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
    exact Int.sub_zero (Int.ofNat a)
  have hFutTau : S.tau x (cPlus b) = Int.ofNat b := by
    rw [← hPair.fut_origin]
    have ht := hPair.fut_ray.unit_tau (Nat.zero_le b)
    change S.tau (cPlus 0) (cPlus b) = Int.ofNat b - Int.ofNat 0 at ht
    rw [ht]
    exact Int.sub_zero (Int.ofNat b)
  have hLower : Int.ofNat b + Int.ofNat a ≤ S.tau (cMinus a) (cPlus b) := by
    have hRev := S.reverse_triangle hPastLe hFutLe
    rw [hPastTau, hFutTau, Int.add_comm (Int.ofNat a) (Int.ofNat b)] at hRev
    exact hRev
  obtain ⟨rMinus, rPlus, hGamPast, hGamFut, hCalM, hCalP, hGap⟩ := hPair.witnesses a b
  have hUpper : S.tau (cMinus a) (cPlus b) ≤ Int.ofNat b + Int.ofNat a := by
    have hSpan : - Int.ofNat rMinus ≤ Int.ofNat rPlus :=
      Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg rMinus)) (Int.natCast_nonneg rPlus)
    have h1 := S.reverse_triangle hGamPast hCrossLe
    have h2 := S.reverse_triangle (S.le_trans hGamPast hCrossLe) hGamFut
    have hChain : S.tau (γ (- Int.ofNat rMinus)) (cMinus a) +
        S.tau (cMinus a) (cPlus b) + S.tau (cPlus b) (γ (Int.ofNat rPlus)) ≤
        Int.ofNat rPlus + Int.ofNat rMinus := by
      have hTot := Int.le_trans (Int.add_le_add_right h1 (S.tau (cPlus b) (γ (Int.ofNat rPlus)))) h2
      have hUnit : S.tau (γ (- Int.ofNat rMinus)) (γ (Int.ofNat rPlus)) =
          Int.ofNat rPlus + Int.ofNat rMinus := by
        rw [hLine.unit_tau hSpan, Int.sub_neg]
      rw [hUnit] at hTot
      exact hTot
    have hTauM : S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat a ≤
        S.tau (γ (- Int.ofNat rMinus)) (cMinus a) := by
      have hAdd := Int.add_le_add_right hCalM (Int.ofNat rMinus)
      change ((S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat rMinus) - Int.ofNat a) + Int.ofNat rMinus ≤
        (S.tau (γ (- Int.ofNat rMinus)) (cMinus a) - Int.ofNat rMinus) + Int.ofNat rMinus at hAdd
      rw [Int.sub_add_cancel] at hAdd
      have hSwap : ((S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat rMinus) - Int.ofNat a) + Int.ofNat rMinus =
          S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat a := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
            Int.add_comm (- Int.ofNat a) (Int.ofNat rMinus), ← Int.add_assoc,
            Int.add_assoc (S.tau (γ (- Int.ofNat rMinus)) x) (- Int.ofNat rMinus) (Int.ofNat rMinus),
            Int.add_left_neg, Int.add_zero, Int.sub_eq_add_neg]
      rw [hSwap] at hAdd
      exact hAdd
    have hTauP : S.tau x (γ (Int.ofNat rPlus)) - Int.ofNat b ≤
        S.tau (cPlus b) (γ (Int.ofNat rPlus)) := by
      change Int.ofNat rPlus - S.tau (cPlus b) (γ (Int.ofNat rPlus)) ≤
        (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus))) + Int.ofNat b at hCalP
      have hSub := int_sub_le_sub_left (Int.ofNat rPlus) hCalP
      rw [int_sub_self_sub_eq] at hSub
      have hEq : Int.ofNat rPlus - ((Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus))) + Int.ofNat b) =
          S.tau x (γ (Int.ofNat rPlus)) - Int.ofNat b := by
        calc Int.ofNat rPlus - ((Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus))) + Int.ofNat b)
            = Int.ofNat rPlus + (- (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus))) + - Int.ofNat b) := by
                rw [Int.sub_eq_add_neg, Int.neg_add]
          _ = (Int.ofNat rPlus + - (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus)))) + - Int.ofNat b := by
                rw [Int.add_assoc]
          _ = (Int.ofNat rPlus - (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus)))) - Int.ofNat b := by
                rw [← Int.sub_eq_add_neg (a := Int.ofNat rPlus), ← Int.sub_eq_add_neg (b := Int.ofNat b)]
          _ = S.tau x (γ (Int.ofNat rPlus)) - Int.ofNat b := by
                rw [int_sub_self_sub_eq]
      rw [hEq] at hSub
      exact hSub
    have hTauX : Int.ofNat rPlus + Int.ofNat rMinus ≤
        S.tau (γ (- Int.ofNat rMinus)) x + S.tau x (γ (Int.ofNat rPlus)) := by
      have hAdd := Int.add_le_add_right hGap (bMinusApprox S γ x rMinus)
      change (bPlusApprox S γ x rPlus - bMinusApprox S γ x rMinus) + bMinusApprox S γ x rMinus ≤
        (0 : Int) + bMinusApprox S γ x rMinus at hAdd
      rw [Int.sub_add_cancel, Int.zero_add] at hAdd
      change Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus)) ≤
        S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat rMinus at hAdd
      have hAddR := Int.add_le_add_right hAdd (Int.ofNat rMinus)
      rw [Int.sub_add_cancel] at hAddR
      have hAddP := Int.add_le_add_right hAddR (S.tau x (γ (Int.ofNat rPlus)))
      have hL : (Int.ofNat rPlus - S.tau x (γ (Int.ofNat rPlus)) + Int.ofNat rMinus) +
          S.tau x (γ (Int.ofNat rPlus)) = Int.ofNat rPlus + Int.ofNat rMinus := by
        rw [Int.sub_eq_add_neg, Int.add_assoc (Int.ofNat rPlus) (- S.tau x (γ (Int.ofNat rPlus))) (Int.ofNat rMinus),
            Int.add_comm (- S.tau x (γ (Int.ofNat rPlus))) (Int.ofNat rMinus),
            ← Int.add_assoc, Int.add_assoc (Int.ofNat rPlus + Int.ofNat rMinus),
            Int.add_left_neg, Int.add_zero]
      rw [hL] at hAddP
      exact hAddP
    have hSumBoth : (S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat a) +
        S.tau (cMinus a) (cPlus b) + (S.tau x (γ (Int.ofNat rPlus)) - Int.ofNat b) ≤
        Int.ofNat rPlus + Int.ofNat rMinus := by
      have hS1 := Int.add_le_add_right (Int.add_le_add_right hTauM (S.tau (cMinus a) (cPlus b)))
        (S.tau (cPlus b) (γ (Int.ofNat rPlus)))
      have hS2 := Int.add_le_add_left hTauP
        ((S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat a) + S.tau (cMinus a) (cPlus b))
      exact Int.le_trans hS2 (Int.le_trans hS1 hChain)
    have hLhsEq : (S.tau (γ (- Int.ofNat rMinus)) x + S.tau x (γ (Int.ofNat rPlus)) +
        S.tau (cMinus a) (cPlus b)) - (Int.ofNat b + Int.ofNat a) =
        (S.tau (γ (- Int.ofNat rMinus)) x - Int.ofNat a) +
          S.tau (cMinus a) (cPlus b) + (S.tau x (γ (Int.ofNat rPlus)) - Int.ofNat b) := by
      rw [Int.sub_eq_add_neg, Int.neg_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      have hInner : S.tau x (γ (Int.ofNat rPlus)) + S.tau (cMinus a) (cPlus b) +
          (- Int.ofNat b + - Int.ofNat a) =
          (- Int.ofNat a + S.tau (cMinus a) (cPlus b)) +
          (S.tau x (γ (Int.ofNat rPlus)) + - Int.ofNat b) := by
        calc S.tau x (γ (Int.ofNat rPlus)) + S.tau (cMinus a) (cPlus b) + (- Int.ofNat b + - Int.ofNat a)
            = S.tau x (γ (Int.ofNat rPlus)) + (S.tau (cMinus a) (cPlus b) + (- Int.ofNat a + - Int.ofNat b)) := by
                rw [Int.add_comm (- Int.ofNat b) (- Int.ofNat a), Int.add_assoc]
          _ = S.tau x (γ (Int.ofNat rPlus)) + ((- Int.ofNat a + - Int.ofNat b) + S.tau (cMinus a) (cPlus b)) := by
                rw [Int.add_comm (S.tau (cMinus a) (cPlus b)) (- Int.ofNat a + - Int.ofNat b)]
          _ = S.tau x (γ (Int.ofNat rPlus)) + (- Int.ofNat a + (- Int.ofNat b + S.tau (cMinus a) (cPlus b))) := by
                rw [Int.add_assoc (- Int.ofNat a) (- Int.ofNat b) (S.tau (cMinus a) (cPlus b))]
          _ = S.tau x (γ (Int.ofNat rPlus)) + (- Int.ofNat a + (S.tau (cMinus a) (cPlus b) + - Int.ofNat b)) := by
                rw [Int.add_comm (- Int.ofNat b) (S.tau (cMinus a) (cPlus b))]
          _ = (S.tau x (γ (Int.ofNat rPlus)) + - Int.ofNat a) + (S.tau (cMinus a) (cPlus b) + - Int.ofNat b) := by
                rw [← Int.add_assoc]
          _ = (- Int.ofNat a + S.tau x (γ (Int.ofNat rPlus))) + (S.tau (cMinus a) (cPlus b) + - Int.ofNat b) := by
                rw [Int.add_comm (S.tau x (γ (Int.ofNat rPlus))) (- Int.ofNat a)]
          _ = - Int.ofNat a + (S.tau x (γ (Int.ofNat rPlus)) + (S.tau (cMinus a) (cPlus b) + - Int.ofNat b)) := by
                rw [Int.add_assoc]
          _ = - Int.ofNat a + ((S.tau (cMinus a) (cPlus b) + - Int.ofNat b) + S.tau x (γ (Int.ofNat rPlus))) := by
                rw [Int.add_comm (S.tau x (γ (Int.ofNat rPlus))) (S.tau (cMinus a) (cPlus b) + - Int.ofNat b)]
          _ = - Int.ofNat a + (S.tau (cMinus a) (cPlus b) + (- Int.ofNat b + S.tau x (γ (Int.ofNat rPlus)))) := by
                rw [Int.add_assoc (S.tau (cMinus a) (cPlus b)) (- Int.ofNat b) (S.tau x (γ (Int.ofNat rPlus)))]
          _ = (- Int.ofNat a + S.tau (cMinus a) (cPlus b)) + (S.tau x (γ (Int.ofNat rPlus)) + - Int.ofNat b) := by
                rw [← Int.add_assoc (- Int.ofNat a) (S.tau (cMinus a) (cPlus b)),
                    Int.add_comm (- Int.ofNat b) (S.tau x (γ (Int.ofNat rPlus)))]
      rw [Int.add_assoc (S.tau (γ (- Int.ofNat rMinus)) x) (S.tau x (γ (Int.ofNat rPlus))) (S.tau (cMinus a) (cPlus b)),
          Int.add_assoc (S.tau (γ (- Int.ofNat rMinus)) x),
          hInner,
          ← Int.add_assoc (S.tau (γ (- Int.ofNat rMinus)) x),
          ← Int.add_assoc (S.tau (γ (- Int.ofNat rMinus)) x) (- Int.ofNat a) (S.tau (cMinus a) (cPlus b))]
    have hComb : (Int.ofNat rPlus + Int.ofNat rMinus) + S.tau (cMinus a) (cPlus b) -
        (Int.ofNat b + Int.ofNat a) ≤ Int.ofNat rPlus + Int.ofNat rMinus := by
      have hSubMid := Int.add_le_add_right hTauX (S.tau (cMinus a) (cPlus b))
      have hSubMid2 := int_sub_le_sub_right (Int.ofNat b + Int.ofNat a) hSubMid
      exact Int.le_trans hSubMid2 (hLhsEq ▸ hSumBoth)
    have hAddBA := Int.add_le_add_right hComb (Int.ofNat b + Int.ofNat a)
    rw [Int.sub_add_cancel] at hAddBA
    have hSubR := int_sub_le_sub_right (Int.ofNat rPlus + Int.ofNat rMinus) hAddBA
    have hCancelL : (Int.ofNat rPlus + Int.ofNat rMinus + S.tau (cMinus a) (cPlus b)) -
        (Int.ofNat rPlus + Int.ofNat rMinus) = S.tau (cMinus a) (cPlus b) := by
      rw [Int.add_comm (Int.ofNat rPlus + Int.ofNat rMinus) (S.tau (cMinus a) (cPlus b)),
          Int.add_sub_cancel]
    have hCancelR : (Int.ofNat rPlus + Int.ofNat rMinus + (Int.ofNat b + Int.ofNat a)) -
        (Int.ofNat rPlus + Int.ofNat rMinus) = Int.ofNat b + Int.ofNat a := by
      rw [Int.add_comm (Int.ofNat rPlus + Int.ofNat rMinus) (Int.ofNat b + Int.ofNat a),
          Int.add_sub_cancel]
    rw [hCancelL, hCancelR] at hSubR
    exact hSubR
  exact ⟨hCrossLe, Int.le_antisymm hUpper hLower⟩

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
        exact hPair.fut_ray.causal (Int.ofNat_le.mp hst)
      | negSucc n =>
        exact absurd hst (int_not_ofNat_le_negSucc m n)
    | negSucc m =>
      cases t with
      | ofNat n =>
        exact (cross_ray_tau_eq hLine hPair (m + 1) n).1
      | negSucc n =>
        have hnm : n + 1 ≤ m + 1 := by
          have h1 : - Int.ofNat (m + 1) ≤ - Int.ofNat (n + 1) := hst
          have h2 := Int.neg_le_neg h1
          rw [Int.neg_neg, Int.neg_neg] at h2
          exact Int.ofNat_le.mp h2
        exact hPair.past_ray.causal hnm
  · intro s t hst
    cases s with
    | ofNat m =>
      cases t with
      | ofNat n =>
        exact hPair.fut_ray.unit_tau (Int.ofNat_le.mp hst)
      | negSucc n =>
        exact absurd hst (int_not_ofNat_le_negSucc m n)
    | negSucc m =>
      cases t with
      | ofNat n =>
        have hEq := (cross_ray_tau_eq hLine hPair (m + 1) n).2
        change S.tau (cMinus (m + 1)) (cPlus n) = Int.ofNat n - Int.negSucc m
        rw [hEq]
        change Int.ofNat n + Int.ofNat (m + 1) = Int.ofNat n - (- Int.ofNat (m + 1))
        rw [Int.sub_neg]
      | negSucc n =>
        have hnm : n + 1 ≤ m + 1 := by
          have h1 : - Int.ofNat (m + 1) ≤ - Int.ofNat (n + 1) := hst
          have h2 := Int.neg_le_neg h1
          rw [Int.neg_neg, Int.neg_neg] at h2
          exact Int.ofNat_le.mp h2
        have ht := hPair.past_ray.unit_tau hnm
        change S.tau (cMinus (m + 1)) (cMinus (n + 1)) = Int.negSucc n - Int.negSucc m
        rw [ht]
        change Int.ofNat (m + 1) - Int.ofNat (n + 1) = - Int.ofNat (n + 1) - (- Int.ofNat (m + 1))
        rw [Int.sub_neg, Int.add_comm]
        rfl

end DiscreteLorentzianSplitting
