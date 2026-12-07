import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.Viability
import CFP9DiscreteGaugeGravity.DynamicCausalSets

/-!
# Kleitman–Rothschild Suppression & Area-Law Cut Exclusion (`CausalContinuumPreGeometry.KleitmanRothschildSuppression`)

AI-written (CFP11a Stage 1, Layer `L1`, 7 December 2026). Pure `0`-axiom `[]`, `Init`-only module
extending `Becoming.Kernel.Modal`, `Becoming.Kernel.FiniteCounting`, `Becoming.Viability`, and
`CFP9DiscreteGaugeGravity.DynamicCausalSets` without `Mathlib`, `Std`, `Lean`, `UniversalKernel`,
`QuantumOperatorLayer`, `propext`, `Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Formalizes Stage 1 of causal-continuum pregeometry:
1. **Constructive 3-Layer Kleitman–Rothschild Poset (`krPoset m`):**
   `CausalPoset` of size `4 * m` partitioned into bottom (`m`), middle (`2 * m`), and top (`m`)
   layers with full inter-layer causal precedence `0 → 1 → 2` and `0 → 2`.
2. **Height Bound (`krPoset_height_le_three`):**
   Proves constructively that no 4-element causal chain `a ≺ b ≺ c ≺ d` exists in `krPoset m`.
3. **Quadratic Link Density & Area-Law Cut Breach (`krPoset_link_count_quadratic`, `krPoset_violates_area_law_cut_budget`):**
   Proves `linkCount (krPoset m) = 4 * m * m` (`intervalCount (krPoset m) 0`), exceeding every
   linear cut budget `c * (4 * m)` once `m > c`.
4. **2D Minkowski Diamond Grid & Viability Exclusion (`diamondGrid2D`, `kr_vs_manifold_action_gap`, `kr_excluded_from_area_law_viability_kernel`):**
   Constructs `diamondGrid2D m` of size `m * m` with linear link bound `linkCount ≤ 2 * size`,
   establishes both parameterized and matched-size (`4 * n * n`) action gaps against `krPoset`,
   and proves that `krPoset m` (`m > c`) lies outside `Becoming.Viability.Kernel` for the
   area-law guard `AreaLawGuard c` under every dynamical process.
-/

namespace CausalContinuumPreGeometry

open Becoming
open Generative
open Becoming.Kernel.Modal
open CFP9DiscreteGaugeGravity

/-! ## 1. Counting and `sumUpTo` Helpers (`0` axioms) -/

/-- Total covering link count `N₀(C)` of a `CausalPoset`. -/
def linkCount (C : CausalPoset) : Nat :=
  intervalCount C 0

/-- Congruence for `sumUpTo` on `[0, n)` with `1`-summand. -/
theorem sumUpTo_mask_congr (p p' : Nat → Bool) :
    ∀ n : Nat, (∀ i, i < n → p i = p' i) →
      sumUpTo p (fun _ => 1) n = sumUpTo p' (fun _ => 1) n :=
  fun n h => sumUpTo_congr p p' (fun _ => 1) (fun _ => 1) n fun i hi => ⟨h i hi, fun _ => rfl⟩

/-- Any witness `z < n` with `p z = true` yields `1 ≤ sumUpTo p (fun _ => 1) n`. -/
theorem one_le_sumUpTo_of_witness (p : Nat → Bool) {z : Nat} :
    ∀ n : Nat, z < n → p z = true → 1 ≤ sumUpTo p (fun _ => 1) n
  | 0, hz, _ => absurd hz (Nat.not_lt_zero z)
  | n + 1, hz, hp =>
    match Nat.lt_or_ge z n with
    | .inl hlt =>
      Nat.le_trans (one_le_sumUpTo_of_witness p n hlt hp) (Nat.le_add_right _ _)
    | .inr hge =>
      have hEq : z = n := Nat.le_antisymm (Nat.le_of_lt_succ hz) hge
      have hpn : p n = true := hEq ▸ hp
      by
        change 1 ≤ sumUpTo p (fun _ => 1) n + (match p n with | true => 1 | false => 0)
        rw [hpn]
        exact Nat.le_add_left 1 _

/-- Splitting `sumUpTo` at an interior cutoff `a ≤ n`. -/
theorem sumUpTo_split (p : Nat → Bool) (f : Nat → Nat) :
    ∀ a n : Nat, a ≤ n →
      sumUpTo p f n = sumUpTo p f a +
        sumUpTo (fun i => p (a + i)) (fun i => f (a + i)) (n - a)
  | a, 0, ha => by
    have ha0 : a = 0 := Nat.le_antisymm ha (Nat.zero_le a)
    rw [ha0]
    rfl
  | a, n + 1, ha =>
    match Nat.lt_or_ge a (n + 1) with
    | .inl hlt =>
      have han : a ≤ n := Nat.le_of_lt_succ hlt
      have ih := sumUpTo_split p f a n han
      have hSub : n + 1 - a = (n - a) + 1 := by
        have h1 : a + (n - a) = n := Naturals.add_sub_of_le han
        have h2 : a + ((n - a) + 1) = n + 1 := by
          rw [← Nat.add_assoc, h1]
        have h3 := Naturals.add_sub_cancel_left a ((n - a) + 1)
        rw [h2] at h3
        exact h3
      have hAdd : a + (n - a) = n := Naturals.add_sub_of_le han
      by
        change sumUpTo p f n + (match p n with | true => f n | false => 0) =
          sumUpTo p f a + sumUpTo (fun i => p (a + i)) (fun i => f (a + i)) (n + 1 - a)
        rw [hSub]
        change sumUpTo p f n + (match p n with | true => f n | false => 0) =
          sumUpTo p f a + (sumUpTo (fun i => p (a + i)) (fun i => f (a + i)) (n - a) +
            (match p (a + (n - a)) with | true => f (a + (n - a)) | false => 0))
        rw [hAdd, ← Nat.add_assoc, ← ih]
    | .inr hge =>
      have hEq : a = n + 1 := Nat.le_antisymm ha hge
      have hSub0 : n + 1 - (n + 1) = 0 := sub_eq_zero_of_le (Nat.le_refl (n + 1))
      by
        rw [hEq, hSub0]
        exact (Nat.add_zero _).symm

/-- Constant-`c` summand over `[0, n)` with `true` mask sums to `n * c`. -/
theorem sumUpTo_const_true (c : Nat) :
    ∀ n : Nat, sumUpTo (fun _ => true) (fun _ => c) n = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    change sumUpTo (fun _ => true) (fun _ => c) n + c = (n + 1) * c
    rw [sumUpTo_const_true c n, Nat.succ_mul]

/-- Pointwise upper bound on `sumUpTo` when `f i ≤ c` on `[0, n)`. -/
theorem sumUpTo_le_const_mul (p : Nat → Bool) (f : Nat → Nat) (c : Nat) :
    ∀ n : Nat, (∀ i, i < n → f i ≤ c) → sumUpTo p f n ≤ n * c
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have ih := sumUpTo_le_const_mul p f c n fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hn : (match p n with | true => f n | false => 0) ≤ c := by
      cases p n with
      | true => exact h n (Nat.lt_succ_self n)
      | false => exact Nat.zero_le c
    change sumUpTo p f n + (match p n with | true => f n | false => 0) ≤ (n + 1) * c
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih hn

/-- Any `1`-mask active at most at one index `a` has sum `≤ 1`. -/
theorem sumUpTo_le_one_of_unique (p : Nat → Bool) (a : Nat) :
    ∀ n : Nat, (∀ y, y < n → p y = true → y = a) →
      sumUpTo p (fun _ => 1) n ≤ 1
  | 0, _ => Nat.zero_le 1
  | n + 1, h =>
    match hp : p n with
    | false => by
      have ih := sumUpTo_le_one_of_unique p a n fun y hy => h y (Nat.lt_succ_of_lt hy)
      change sumUpTo p (fun _ => 1) n + (match p n with | true => 1 | false => 0) ≤ 1
      rw [hp, Nat.add_zero]
      exact ih
    | true => by
      have ha : n = a := h n (Nat.lt_succ_self n) hp
      have hPrev : ∀ y, y < n → p y = false := fun y hy =>
        match hpy : p y with
        | false => rfl
        | true =>
          have hya : y = a := h y (Nat.lt_succ_of_lt hy) hpy
          absurd (hya.trans ha.symm ▸ hy) (Nat.lt_irrefl n)
      have hZero : sumUpTo p (fun _ => 1) n = 0 := sumUpTo_zero_of_false p (fun _ => 1) n hPrev
      change sumUpTo p (fun _ => 1) n + (match p n with | true => 1 | false => 0) ≤ 1
      rw [hZero, hp]
      exact Nat.le_refl 1

/-- Splitting a `1`-mask over two candidate indices `a, b` gives `sumUpTo ≤ 2`. -/
theorem sumUpTo_le_two_of_two_candidates (p : Nat → Bool) (a b : Nat) (n : Nat)
    (hCand : ∀ y, y < n → p y = true → y = a ∨ y = b) :
    sumUpTo p (fun _ => 1) n ≤ 2 := by
  let pa : Nat → Bool := fun y => p y && Nat.beq y a
  let pb : Nat → Bool := fun y => p y && Nat.beq y b
  have hAux : ∀ k : Nat, (∀ y, y < k → p y = true → y = a ∨ y = b) →
      sumUpTo p (fun _ => 1) k ≤ sumUpTo pa (fun _ => 1) k + sumUpTo pb (fun _ => 1) k := by
    intro k hk
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      have ihK := ih fun y hy => hk y (Nat.lt_succ_of_lt hy)
      cases hpk : p k with
      | false =>
        have hpa : pa k = false := by
          change (p k && Nat.beq k a) = false
          rw [hpk]
          rfl
        have hpb : pb k = false := by
          change (p k && Nat.beq k b) = false
          rw [hpk]
          rfl
        change sumUpTo p (fun _ => 1) k + (match p k with | true => 1 | false => 0) ≤
          sumUpTo pa (fun _ => 1) k + (match pa k with | true => 1 | false => 0) +
          (sumUpTo pb (fun _ => 1) k + (match pb k with | true => 1 | false => 0))
        rw [hpk, hpa, hpb, Nat.add_zero, Nat.add_zero, Nat.add_zero]
        exact ihK
      | true =>
        have hkOr := hk k (Nat.lt_succ_self k) hpk
        cases hkOr with
        | inl hEqA =>
          have hBeqA : Nat.beq k a = true := CoreHelpers.natBeq_true_iff.mpr hEqA
          have hpa : pa k = true := by
            change (p k && Nat.beq k a) = true
            rw [hpk, hBeqA]
            rfl
          change sumUpTo p (fun _ => 1) k + (match p k with | true => 1 | false => 0) ≤
            sumUpTo pa (fun _ => 1) k + (match pa k with | true => 1 | false => 0) +
            (sumUpTo pb (fun _ => 1) k + (match pb k with | true => 1 | false => 0))
          rw [hpk, hpa]
          have hStep : sumUpTo p (fun _ => 1) k + 1 ≤
              sumUpTo pa (fun _ => 1) k + 1 + sumUpTo pb (fun _ => 1) k := by
            rw [Nat.add_right_comm (sumUpTo pa (fun _ => 1) k) 1 (sumUpTo pb (fun _ => 1) k)]
            exact Nat.add_le_add_right ihK 1
          exact Nat.le_trans hStep (Nat.add_le_add_left (Nat.le_add_right _ _) _)
        | inr hEqB =>
          have hBeqB : Nat.beq k b = true := CoreHelpers.natBeq_true_iff.mpr hEqB
          have hpb : pb k = true := by
            change (p k && Nat.beq k b) = true
            rw [hpk, hBeqB]
            rfl
          change sumUpTo p (fun _ => 1) k + (match p k with | true => 1 | false => 0) ≤
            sumUpTo pa (fun _ => 1) k + (match pa k with | true => 1 | false => 0) +
            (sumUpTo pb (fun _ => 1) k + (match pb k with | true => 1 | false => 0))
          rw [hpk, hpb]
          have hStep : sumUpTo p (fun _ => 1) k + 1 ≤
              sumUpTo pa (fun _ => 1) k + (sumUpTo pb (fun _ => 1) k + 1) := by
            rw [← Nat.add_assoc]
            exact Nat.add_le_add_right ihK 1
          exact Nat.le_trans hStep (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  have hLeA : sumUpTo pa (fun _ => 1) n ≤ 1 := by
    apply sumUpTo_le_one_of_unique pa a n
    intro y _ hpy
    have hBeq : Nat.beq y a = true := by
      cases hb : Nat.beq y a with
      | true => rfl
      | false =>
        change (p y && Nat.beq y a) = true at hpy
        rw [hb] at hpy
        exact absurd hpy (by rw [Bool.and_false]; exact Bool.noConfusion)
    exact CoreHelpers.natBeq_true_iff.mp hBeq
  have hLeB : sumUpTo pb (fun _ => 1) n ≤ 1 := by
    apply sumUpTo_le_one_of_unique pb b n
    intro y _ hpy
    have hBeq : Nat.beq y b = true := by
      cases hb : Nat.beq y b with
      | true => rfl
      | false =>
        change (p y && Nat.beq y b) = true at hpy
        rw [hb] at hpy
        exact absurd hpy (by rw [Bool.and_false]; exact Bool.noConfusion)
    exact CoreHelpers.natBeq_true_iff.mp hBeq
  exact Nat.le_trans (hAux n hCand) (Nat.add_le_add hLeA hLeB)

/-! ## 2. Constructive 3-Layer Kleitman–Rothschild Poset (`krPoset`) -/

/-- Layer index `0, 1, 2` for `krPoset m`:
bottom `[0, m)` -> `0`, middle `[m, 3*m)` -> `1`, top `[3*m, 4*m)` -> `2`. -/
def krLayer (m x : Nat) : Nat :=
  if Nat.blt x m then 0
  else if Nat.blt x (3 * m) then 1
  else 2

/-- Every element's `krLayer` is at most `2`. -/
theorem krLayer_le_two (m x : Nat) : krLayer m x ≤ 2 := by
  change (if Nat.blt x m then 0 else if Nat.blt x (3 * m) then 1 else 2) ≤ 2
  cases Nat.blt x m with
  | true => exact Nat.zero_le 2
  | false =>
    cases Nat.blt x (3 * m) with
    | true => exact Nat.le_succ 1
    | false => exact Nat.le_refl 2

/-- Boolean causal precedence for the 3-layer Kleitman–Rothschild poset of size `4 * m`. -/
def krRel (m x y : Nat) : Bool :=
  Nat.blt x (4 * m) && Nat.blt y (4 * m) && Nat.blt (krLayer m x) (krLayer m y)

/-- **Constructive 3-Layer Kleitman–Rothschild Causal Poset (`krPoset m`):**
Size `4 * m` with `m` bottom elements, `2 * m` middle elements, and `m` top elements. -/
def krPoset (m : Nat) : CausalPoset where
  size := 4 * m
  rel := krRel m
  bounded := by
    intro x y h
    change (Nat.blt x (4 * m) && Nat.blt y (4 * m) && Nat.blt (krLayer m x) (krLayer m y)) = true at h
    have h12 : (Nat.blt x (4 * m) && Nat.blt y (4 * m)) = true := ListTests.and_left h
    exact ⟨CoreHelpers.natBlt_true_iff.mp (ListTests.and_left h12),
      CoreHelpers.natBlt_true_iff.mp (ListTests.and_right h12)⟩
  irrefl := by
    intro x _
    change (Nat.blt x (4 * m) && Nat.blt x (4 * m) && Nat.blt (krLayer m x) (krLayer m x)) = false
    have hIrr : Nat.blt (krLayer m x) (krLayer m x) = false :=
      CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl _)
    rw [hIrr]
    cases Nat.blt x (4 * m) <;> rfl
  trans := by
    intro x y z _ _ _ hxy hyz
    change (Nat.blt x (4 * m) && Nat.blt y (4 * m) && Nat.blt (krLayer m x) (krLayer m y)) = true at hxy
    change (Nat.blt y (4 * m) && Nat.blt z (4 * m) && Nat.blt (krLayer m y) (krLayer m z)) = true at hyz
    have hx4 : Nat.blt x (4 * m) = true := ListTests.and_left (ListTests.and_left hxy)
    have hz4 : Nat.blt z (4 * m) = true := ListTests.and_right (ListTests.and_left hyz)
    have hlxy : krLayer m x < krLayer m y := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right hxy)
    have hlyz : krLayer m y < krLayer m z := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right hyz)
    have hlxz : Nat.blt (krLayer m x) (krLayer m z) = true :=
      CoreHelpers.natBlt_true_iff.mpr (Nat.lt_trans hlxy hlyz)
    change (Nat.blt x (4 * m) && Nat.blt z (4 * m) && Nat.blt (krLayer m x) (krLayer m z)) = true
    rw [hx4, hz4, hlxz]
    rfl

/-- **Height-3 Bound (`krPoset_height_le_three`, `0` axioms):**
No 4-element causal chain `a ≺ b ≺ c ≺ d` exists inside `krPoset m`. -/
theorem krPoset_height_le_three (m a b c d : Nat) :
    ¬ ((krPoset m).prec a b ∧ (krPoset m).prec b c ∧ (krPoset m).prec c d) := by
  intro ⟨hab, hbc, hcd⟩
  have h1 : krLayer m a < krLayer m b := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right hab)
  have h2 : krLayer m b < krLayer m c := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right hbc)
  have h3 : krLayer m c < krLayer m d := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right hcd)
  have hGe3 : 3 ≤ krLayer m d :=
    Nat.lt_of_lt_of_le (Nat.lt_trans h1 h2) (Nat.le_of_lt h3) |> fun hlt =>
      Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
        (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ h1))
          (Nat.le_trans (Nat.succ_le_succ h2) h3))
  exact Nat.not_lt_of_le (krLayer_le_two m d) hGe3

theorem krLayer_zero_iff (m x : Nat) (hx : x < m) : krLayer m x = 0 := by
  change (if Nat.blt x m then 0 else if Nat.blt x (3 * m) then 1 else 2) = 0
  rw [CoreHelpers.ite_pos' (CoreHelpers.natBlt_true_iff.mpr hx)]

theorem krLayer_one_iff (m x : Nat) (hge : m ≤ x) (hlt : x < 3 * m) : krLayer m x = 1 := by
  change (if Nat.blt x m then 0 else if Nat.blt x (3 * m) then 1 else 2) = 1
  have hB1 : Nat.blt x m = false := CoreHelpers.natBlt_false_iff.mpr hge
  have hB2 : Nat.blt x (3 * m) = true := CoreHelpers.natBlt_true_iff.mpr hlt
  rw [hB1, hB2]
  rfl

theorem krLayer_two_iff (m x : Nat) (hge : 3 * m ≤ x) : krLayer m x = 2 := by
  have hm : m ≤ x := Nat.le_trans (Nat.le_mul_of_pos_left m (Nat.succ_pos 2) |> fun _ => by
    rw [Nat.succ_mul 2 m, Nat.two_mul m]
    exact Nat.le_add_left m (m + m)) hge
  change (if Nat.blt x m then 0 else if Nat.blt x (3 * m) then 1 else 2) = 2
  have hB1 : Nat.blt x m = false := CoreHelpers.natBlt_false_iff.mpr hm
  have hB2 : Nat.blt x (3 * m) = false := CoreHelpers.natBlt_false_iff.mpr hge
  rw [hB1, hB2]
  rfl

/-- Characterization of Alexandrov interval emptiness in `krPoset m`:
`alexandrovIntervalCard (krPoset m) x y = 0` for `x ≺ y` iff `(krLayer m x, krLayer m y)` is
`(0, 1)` or `(1, 2)` (never `(0, 2)` when `m > 0`). -/
theorem krPoset_alexandrov_zero_01 (m x y : Nat)
    (hx : krLayer m x = 0) (hy : krLayer m y = 1) :
    alexandrovIntervalCard (krPoset m) x y = 0 := by
  apply sumUpTo_zero_of_false
  intro z _
  cases hxz : (krPoset m).rel x z with
  | false =>
    change ((krPoset m).rel x z && (krPoset m).rel z y) = false
    rw [hxz]
    rfl
  | true =>
    cases hzy : (krPoset m).rel z y with
    | false =>
      change ((krPoset m).rel x z && (krPoset m).rel z y) = false
      rw [hzy, Bool.and_false]
    | true =>
      have h1 : krLayer m x < krLayer m z := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right hxz)
      have h2 : krLayer m z < krLayer m y := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right hzy)
      rw [hx] at h1
      rw [hy] at h2
      have h01 : (0 : Nat) < 0 := Nat.lt_of_lt_of_le h1 (Nat.le_of_lt h2 |> fun h =>
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (Nat.le_refl 1)))
      exact False.elim (Nat.lt_irrefl 0 h01)

theorem krPoset_alexandrov_zero_12 (m x y : Nat)
    (hx : krLayer m x = 1) (hy : krLayer m y = 2) :
    alexandrovIntervalCard (krPoset m) x y = 0 := by
  apply sumUpTo_zero_of_false
  intro z _
  cases hxz : (krPoset m).rel x z with
  | false =>
    change ((krPoset m).rel x z && (krPoset m).rel z y) = false
    rw [hxz]
    rfl
  | true =>
    cases hzy : (krPoset m).rel z y with
    | false =>
      change ((krPoset m).rel x z && (krPoset m).rel z y) = false
      rw [hzy, Bool.and_false]
    | true =>
      have h1 : krLayer m x < krLayer m z := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right hxz)
      have h2 : krLayer m z < krLayer m y := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right hzy)
      rw [hx] at h1
      rw [hy] at h2
      have h22 : (2 : Nat) < 2 := Nat.lt_of_le_of_lt h1 h2
      exact False.elim (Nat.lt_irrefl 2 h22)

theorem krPoset_alexandrov_pos_02 (m x y : Nat) (hm : 0 < m)
    (hx : x < m) (hy : 3 * m ≤ y) (hy4 : y < 4 * m) :
    1 ≤ alexandrovIntervalCard (krPoset m) x y := by
  have hx4 : x < 4 * m := Nat.lt_of_lt_of_le hx (by
    rw [Nat.succ_mul 3 m, Nat.succ_mul 2 m, Nat.two_mul m]
    exact Nat.le_add_left m _)
  have hm3 : m < 3 * m := by
    rw [Nat.succ_mul 2 m, Nat.two_mul m]
    exact Nat.lt_add_of_pos_left (Nat.add_pos_left hm m)
  have hm4 : m < 4 * m := Nat.lt_trans hm3 (by
    rw [Nat.succ_mul 3 m]
    exact Nat.lt_add_of_pos_right hm)
  have hlx : krLayer m x = 0 := krLayer_zero_iff m x hx
  have hlm : krLayer m m = 1 := krLayer_one_iff m m (Nat.le_refl m) hm3
  have hly : krLayer m y = 2 := krLayer_two_iff m y hy
  have hxm : (krPoset m).rel x m = true := by
    change (Nat.blt x (4 * m) && Nat.blt m (4 * m) && Nat.blt (krLayer m x) (krLayer m m)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr hx4, CoreHelpers.natBlt_true_iff.mpr hm4, hlx, hlm]
    rfl
  have hmy : (krPoset m).rel m y = true := by
    change (Nat.blt m (4 * m) && Nat.blt y (4 * m) && Nat.blt (krLayer m m) (krLayer m y)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr hm4, CoreHelpers.natBlt_true_iff.mpr hy4, hlm, hly]
    rfl
  have hMem : alexandrovIntervalBool (krPoset m) x y m = true := by
    change ((krPoset m).rel x m && (krPoset m).rel m y) = true
    rw [hxm, hmy]
    rfl
  exact one_le_sumUpTo_of_witness (alexandrovIntervalBool (krPoset m) x y) (4 * m) hm4 hMem

theorem krPoset_link_for_bottom (m x : Nat) (hx : x < m) :
    intervalCountForX (krPoset m) 0 x = 2 * m := by
  have hmPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
  have hm3 : m ≤ 3 * m := by
    rw [Nat.succ_mul 2 m, Nat.two_mul m]
    exact Nat.le_add_left m (m + m)
  have h34 : 3 * m ≤ 4 * m := by
    rw [Nat.succ_mul 3 m]
    exact Nat.le_add_right (3 * m) m
  have hx4 : x < 4 * m := Nat.lt_of_lt_of_le hx (Nat.le_trans hm3 h34)
  have hlx : krLayer m x = 0 := krLayer_zero_iff m x hx
  let p : Nat → Bool := fun y =>
    (krPoset m).rel x y && Nat.beq (alexandrovIntervalCard (krPoset m) x y) 0
  have hp_bot : ∀ y, y < m → p y = false := by
    intro y hy
    have hly : krLayer m y = 0 := krLayer_zero_iff m y hy
    have hRelFalse : (krPoset m).rel x y = false := by
      change (Nat.blt x (4 * m) && Nat.blt y (4 * m) && Nat.blt (krLayer m x) (krLayer m y)) = false
      rw [hlx, hly]
      have hBlt : Nat.blt 0 0 = false := rfl
      rw [hBlt, Bool.and_false]
    change ((krPoset m).rel x y && Nat.beq (alexandrovIntervalCard (krPoset m) x y) 0) = false
    rw [hRelFalse]
    rfl
  have hp_mid : ∀ y, m ≤ y → y < 3 * m → p y = true := by
    intro y hmy hy3
    have hy4 : y < 4 * m := Nat.lt_of_lt_of_le hy3 h34
    have hly : krLayer m y = 1 := krLayer_one_iff m y hmy hy3
    have hRel : (krPoset m).rel x y = true := by
      change (Nat.blt x (4 * m) && Nat.blt y (4 * m) && Nat.blt (krLayer m x) (krLayer m y)) = true
      rw [CoreHelpers.natBlt_true_iff.mpr hx4, CoreHelpers.natBlt_true_iff.mpr hy4, hlx, hly]
      rfl
    have hCard : alexandrovIntervalCard (krPoset m) x y = 0 :=
      krPoset_alexandrov_zero_01 m x y hlx hly
    change ((krPoset m).rel x y && Nat.beq (alexandrovIntervalCard (krPoset m) x y) 0) = true
    rw [hRel, hCard]
    rfl
  have hp_top : ∀ y, 3 * m ≤ y → y < 4 * m → p y = false := by
    intro y hy3 hy4
    have hPos := krPoset_alexandrov_pos_02 m x y hmPos hx hy3 hy4
    have hNe0 : Nat.beq (alexandrovIntervalCard (krPoset m) x y) 0 = false :=
      match hb : Nat.beq (alexandrovIntervalCard (krPoset m) x y) 0 with
      | false => rfl
      | true => by
        have hEq0 : alexandrovIntervalCard (krPoset m) x y = 0 := CoreHelpers.natBeq_true_iff.mp hb
        rw [hEq0] at hPos
        exact absurd hPos (Nat.not_lt_zero 0)
    change ((krPoset m).rel x y && Nat.beq (alexandrovIntervalCard (krPoset m) x y) 0) = false
    rw [hNe0, Bool.and_false]
  change sumUpTo p (fun _ => 1) (4 * m) = 2 * m
  rw [sumUpTo_split p (fun _ => 1) (3 * m) (4 * m) h34]
  have hTopZero : sumUpTo (fun i => p (3 * m + i)) (fun _ => 1) (4 * m - 3 * m) = 0 := by
    apply sumUpTo_zero_of_false
    intro i hi
    have hlt : 3 * m + i < 4 * m := by
      have hAdd : 3 * m + i < 3 * m + (4 * m - 3 * m) := Nat.add_lt_add_left hi (3 * m)
      rwa [Naturals.add_sub_of_le h34] at hAdd
    exact hp_top (3 * m + i) (Nat.le_add_right (3 * m) i) hlt
  rw [hTopZero, Nat.add_zero, sumUpTo_split p (fun _ => 1) m (3 * m) hm3]
  have hBotZero : sumUpTo p (fun _ => 1) m = 0 := sumUpTo_zero_of_false p (fun _ => 1) m hp_bot
  have hSubMid : 3 * m - m = 2 * m := by
    rw [Nat.succ_mul 2 m, Nat.add_comm (2 * m) m, Naturals.add_sub_cancel_left]
  have hMidSum : sumUpTo (fun i => p (m + i)) (fun _ => 1) (3 * m - m) = 2 * m := by
    rw [hSubMid]
    have hCongr := sumUpTo_mask_congr (fun i => p (m + i)) (fun _ => true) (2 * m) fun i hi => by
      have hlt : m + i < 3 * m := by
        have h1 : m + i < m + 2 * m := Nat.add_lt_add_left hi m
        rw [Nat.add_comm m (2 * m), ← Nat.succ_mul 2 m] at h1
        exact h1
      exact hp_mid (m + i) (Nat.le_add_right m i) hlt
    rw [hCongr, sumUpTo_const_true 1 (2 * m), Nat.mul_one]
  rw [hBotZero, Nat.zero_add, hMidSum]

theorem krPoset_link_for_mid (m x : Nat) (hmx : m ≤ x) (hx3 : x < 3 * m) :
    intervalCountForX (krPoset m) 0 x = m := by
  have hm3 : m ≤ 3 * m := Nat.le_trans hmx (Nat.le_of_lt hx3)
  have h34 : 3 * m ≤ 4 * m := by
    rw [Nat.succ_mul 3 m]
    exact Nat.le_add_right (3 * m) m
  have hx4 : x < 4 * m := Nat.lt_of_lt_of_le hx3 h34
  have hlx : krLayer m x = 1 := krLayer_one_iff m x hmx hx3
  let p : Nat → Bool := fun y =>
    (krPoset m).rel x y && Nat.beq (alexandrovIntervalCard (krPoset m) x y) 0
  have hp_lo : ∀ y, y < 3 * m → p y = false := by
    intro y hy3
    have hLe : krLayer m y ≤ 1 := by
      cases Nat.lt_or_ge y m with
      | inl hlt => rw [krLayer_zero_iff m y hlt]; exact Nat.zero_le 1
      | inr hge => rw [krLayer_one_iff m y hge hy3]; exact Nat.le_refl 1
    have hBltFalse : Nat.blt (krLayer m x) (krLayer m y) = false :=
      CoreHelpers.natBlt_false_iff.mpr (hlx ▸ hLe)
    have hRelFalse : (krPoset m).rel x y = false := by
      change (Nat.blt x (4 * m) && Nat.blt y (4 * m) && Nat.blt (krLayer m x) (krLayer m y)) = false
      rw [hBltFalse, Bool.and_false]
    change ((krPoset m).rel x y && Nat.beq (alexandrovIntervalCard (krPoset m) x y) 0) = false
    rw [hRelFalse]
    rfl
  have hp_hi : ∀ y, 3 * m ≤ y → y < 4 * m → p y = true := by
    intro y hy3 hy4
    have hly : krLayer m y = 2 := krLayer_two_iff m y hy3
    have hRel : (krPoset m).rel x y = true := by
      change (Nat.blt x (4 * m) && Nat.blt y (4 * m) && Nat.blt (krLayer m x) (krLayer m y)) = true
      rw [CoreHelpers.natBlt_true_iff.mpr hx4, CoreHelpers.natBlt_true_iff.mpr hy4, hlx, hly]
      rfl
    have hCard : alexandrovIntervalCard (krPoset m) x y = 0 :=
      krPoset_alexandrov_zero_12 m x y hlx hly
    change ((krPoset m).rel x y && Nat.beq (alexandrovIntervalCard (krPoset m) x y) 0) = true
    rw [hRel, hCard]
    rfl
  change sumUpTo p (fun _ => 1) (4 * m) = m
  rw [sumUpTo_split p (fun _ => 1) (3 * m) (4 * m) h34]
  have hLoZero : sumUpTo p (fun _ => 1) (3 * m) = 0 := sumUpTo_zero_of_false p (fun _ => 1) (3 * m) hp_lo
  have hSubTop : 4 * m - 3 * m = m := by
    rw [Nat.succ_mul 3 m, Naturals.add_sub_cancel_left]
  have hHiSum : sumUpTo (fun i => p (3 * m + i)) (fun _ => 1) (4 * m - 3 * m) = m := by
    rw [hSubTop]
    have hCongr := sumUpTo_mask_congr (fun i => p (3 * m + i)) (fun _ => true) m fun i hi => by
      have hlt : 3 * m + i < 4 * m := by
        have h1 : 3 * m + i < 3 * m + m := Nat.add_lt_add_left hi (3 * m)
        rw [← Nat.succ_mul 3 m] at h1
        exact h1
      exact hp_hi (3 * m + i) (Nat.le_add_right (3 * m) i) hlt
    rw [hCongr, sumUpTo_const_true 1 m, Nat.mul_one]
  rw [hLoZero, Nat.zero_add, hHiSum]

theorem krPoset_link_for_top (m x : Nat) (hx3 : 3 * m ≤ x) :
    intervalCountForX (krPoset m) 0 x = 0 := by
  apply sumUpTo_zero_of_false
  intro y _
  have hlx : krLayer m x = 2 := krLayer_two_iff m x hx3
  have hBltFalse : Nat.blt (krLayer m x) (krLayer m y) = false :=
    CoreHelpers.natBlt_false_iff.mpr (hlx ▸ krLayer_le_two m y)
  have hRelFalse : (krPoset m).rel x y = false := by
    change (Nat.blt x (4 * m) && Nat.blt y (4 * m) && Nat.blt (krLayer m x) (krLayer m y)) = false
    rw [hBltFalse, Bool.and_false]
  change ((krPoset m).rel x y && Nat.beq (alexandrovIntervalCard (krPoset m) x y) 0) = false
  rw [hRelFalse]
  rfl

/-- **Quadratic Link Count (`krPoset_link_count_quadratic`, `0` axioms):**
Every `krPoset m` has `linkCount (krPoset m) = 4 * m * m` (`2 * m^2` bottom→middle links plus
`2 * m^2` middle→top links). -/
theorem krPoset_link_count_quadratic (m : Nat) :
    linkCount (krPoset m) = 4 * m * m := by
  have hm3 : m ≤ 3 * m := by
    rw [Nat.succ_mul 2 m, Nat.two_mul m]
    exact Nat.le_add_left m (m + m)
  have h34 : 3 * m ≤ 4 * m := by
    rw [Nat.succ_mul 3 m]
    exact Nat.le_add_right (3 * m) m
  change sumUpTo (fun _ => true) (intervalCountForX (krPoset m) 0) (4 * m) = 4 * m * m
  rw [sumUpTo_split (fun _ => true) (intervalCountForX (krPoset m) 0) (3 * m) (4 * m) h34]
  have hTopZero :
      sumUpTo (fun _ => true) (fun i => intervalCountForX (krPoset m) 0 (3 * m + i)) (4 * m - 3 * m) = 0 := by
    apply sumUpTo_const_zero
    intro i _
    exact krPoset_link_for_top m (3 * m + i) (Nat.le_add_right (3 * m) i)
  rw [hTopZero, Nat.add_zero]
  rw [sumUpTo_split (fun _ => true) (intervalCountForX (krPoset m) 0) m (3 * m) hm3]
  have hBotSum : sumUpTo (fun _ => true) (intervalCountForX (krPoset m) 0) m = m * (2 * m) := by
    have hEq := sumUpTo_congr (fun _ => true) (fun _ => true)
      (intervalCountForX (krPoset m) 0) (fun _ => 2 * m) m
      fun i hi => ⟨rfl, fun _ => krPoset_link_for_bottom m i hi⟩
    rw [hEq, sumUpTo_const_true (2 * m) m]
  have hSubMid : 3 * m - m = 2 * m := by
    rw [Nat.succ_mul 2 m, Nat.add_comm (2 * m) m, Naturals.add_sub_cancel_left]
  have hMidSum :
      sumUpTo (fun _ => true) (fun i => intervalCountForX (krPoset m) 0 (m + i)) (3 * m - m) =
        (2 * m) * m := by
    rw [hSubMid]
    have hEq := sumUpTo_congr (fun _ => true) (fun _ => true)
      (fun i => intervalCountForX (krPoset m) 0 (m + i)) (fun _ => m) (2 * m)
      fun i hi => by
        refine ⟨rfl, fun _ => ?_⟩
        have hlt : m + i < 3 * m := by
          have h1 : m + i < m + 2 * m := Nat.add_lt_add_left hi m
          rw [Nat.add_comm m (2 * m), ← Nat.succ_mul 2 m] at h1
          exact h1
        exact krPoset_link_for_mid m (m + i) (Nat.le_add_right m i) hlt
    rw [hEq, sumUpTo_const_true m (2 * m)]
  rw [hBotSum, hMidSum]
  calc m * (2 * m) + (2 * m) * m
      = (2 * m) * m + (2 * m) * m := by rw [Nat.mul_comm m (2 * m)]
    _ = 2 * ((2 * m) * m) := (Naturals.two_mul ((2 * m) * m)).symm
    _ = (2 * (2 * m)) * m := (mul_assoc_nat 2 (2 * m) m).symm
    _ = ((2 * 2) * m) * m := by rw [mul_assoc_nat 2 2 m]
    _ = 4 * m * m := rfl

/-- **Area-Law Cut Budget Breach (`krPoset_violates_area_law_cut_budget`, `0` axioms):**
For every linear cut budget coefficient `c : Nat`, once `m > c`, `linkCount (krPoset m)` strictly
exceeds `c * (krPoset m).size = c * (4 * m)`. -/
theorem krPoset_violates_area_law_cut_budget (c m : Nat) (hm : c < m) :
    c * (krPoset m).size < linkCount (krPoset m) := by
  have hmPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le c) hm
  have h4mPos : 0 < 4 * m := Nat.mul_pos (Nat.succ_pos 3) hmPos
  have hMulLt : c * (4 * m) < m * (4 * m) := by
    have hLe : (c + 1) * (4 * m) ≤ m * (4 * m) := Nat.mul_le_mul_right (4 * m) hm
    rw [Nat.succ_mul] at hLe
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h4mPos) hLe
  have hEq : m * (4 * m) = 4 * m * m := by
    rw [Nat.mul_comm m (4 * m), mul_assoc_nat 4 m m, Nat.mul_comm m m, ← mul_assoc_nat 4 m m]
  rw [krPoset_link_count_quadratic m]
  change c * (4 * m) < 4 * m * m
  exact hEq ▸ hMulLt

/-! ## 3. Constructive 2D Diamond Grid & Action Gap (`diamondGrid2D`) -/

/-- Causal relation for the `m × m` 2D Minkowski lightcone grid (`diamondGrid2D m`):
vertex `x = u * m + v` precedes `y = u' * m + v'` iff `u ≤ u'`, `v ≤ v'`, and `(u, v) ≠ (u', v')`. -/
def gridRel (m x y : Nat) : Bool :=
  let ux := x / m
  let vx := x % m
  let uy := y / m
  let vy := y % m
  Nat.blt x (m * m) && Nat.blt y (m * m) &&
    Nat.ble ux uy && Nat.ble vx vy && (Nat.blt ux uy || Nat.blt vx vy)

/-- **Constructive 2D Diamond Grid (`diamondGrid2D m`):**
Finite `CausalPoset` of size `m * m` representing a 2D Minkowski causal diamond lattice. -/
def diamondGrid2D (m : Nat) : CausalPoset where
  size := m * m
  rel := gridRel m
  bounded := by
    intro x y h
    change (Nat.blt x (m * m) && Nat.blt y (m * m) &&
      Nat.ble (x / m) (y / m) && Nat.ble (x % m) (y % m) &&
      (Nat.blt (x / m) (y / m) || Nat.blt (x % m) (y % m))) = true at h
    have h1 : (Nat.blt x (m * m) && Nat.blt y (m * m) &&
      Nat.ble (x / m) (y / m) && Nat.ble (x % m) (y % m)) = true := ListTests.and_left h
    have h2 : (Nat.blt x (m * m) && Nat.blt y (m * m) && Nat.ble (x / m) (y / m)) = true :=
      ListTests.and_left h1
    have h3 : (Nat.blt x (m * m) && Nat.blt y (m * m)) = true := ListTests.and_left h2
    exact ⟨CoreHelpers.natBlt_true_iff.mp (ListTests.and_left h3),
      CoreHelpers.natBlt_true_iff.mp (ListTests.and_right h3)⟩
  irrefl := by
    intro x _
    change (Nat.blt x (m * m) && Nat.blt x (m * m) &&
      Nat.ble (x / m) (x / m) && Nat.ble (x % m) (x % m) &&
      (Nat.blt (x / m) (x / m) || Nat.blt (x % m) (x % m))) = false
    have h1 : Nat.blt (x / m) (x / m) = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl _)
    have h2 : Nat.blt (x % m) (x % m) = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl _)
    rw [h1, h2]
    change (Nat.blt x (m * m) && Nat.blt x (m * m) &&
      Nat.ble (x / m) (x / m) && Nat.ble (x % m) (x % m) && false) = false
    rw [Bool.and_false]
  trans := by
    intro x y z _ _ _ hxy hyz
    change (Nat.blt x (m * m) && Nat.blt y (m * m) &&
      Nat.ble (x / m) (y / m) && Nat.ble (x % m) (y % m) &&
      (Nat.blt (x / m) (y / m) || Nat.blt (x % m) (y % m))) = true at hxy
    change (Nat.blt y (m * m) && Nat.blt z (m * m) &&
      Nat.ble (y / m) (z / m) && Nat.ble (y % m) (z % m) &&
      (Nat.blt (y / m) (z / m) || Nat.blt (y % m) (z % m))) = true at hyz
    have hxy1 := ListTests.and_left hxy
    have hxy2 := ListTests.and_left hxy1
    have hxy3 := ListTests.and_left hxy2
    have hxB : Nat.blt x (m * m) = true := ListTests.and_left hxy3
    have hyz1 := ListTests.and_left hyz
    have hyz2 := ListTests.and_left hyz1
    have hyz3 := ListTests.and_left hyz2
    have hzB : Nat.blt z (m * m) = true := ListTests.and_right hyz3
    have huxy : x / m ≤ y / m := (CoreHelpers.natBle_true_iff _ _).mp (ListTests.and_right hxy2)
    have hvxy : x % m ≤ y % m := (CoreHelpers.natBle_true_iff _ _).mp (ListTests.and_right hxy1)
    have huyz : y / m ≤ z / m := (CoreHelpers.natBle_true_iff _ _).mp (ListTests.and_right hyz2)
    have hvyz : y % m ≤ z % m := (CoreHelpers.natBle_true_iff _ _).mp (ListTests.and_right hyz1)
    have huxz : Nat.ble (x / m) (z / m) = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans huxy huyz)
    have hvxz : Nat.ble (x % m) (z % m) = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans hvxy hvyz)
    have hStrict : (Nat.blt (x / m) (z / m) || Nat.blt (x % m) (z % m)) = true := by
      cases ListTests.or_true_iff.mp (ListTests.and_right hxy) with
      | inl hlt =>
        have hltz : Nat.blt (x / m) (z / m) = true :=
          CoreHelpers.natBlt_true_iff.mpr (Nat.lt_of_lt_of_le (CoreHelpers.natBlt_true_iff.mp hlt) huyz)
        rw [hltz]
        rfl
      | inr hlt =>
        have hltz : Nat.blt (x % m) (z % m) = true :=
          CoreHelpers.natBlt_true_iff.mpr (Nat.lt_of_lt_of_le (CoreHelpers.natBlt_true_iff.mp hlt) hvyz)
        rw [hltz, CoreHelpers.bool_or_true_right]
    change (Nat.blt x (m * m) && Nat.blt z (m * m) &&
      Nat.ble (x / m) (z / m) && Nat.ble (x % m) (z % m) &&
      (Nat.blt (x / m) (z / m) || Nat.blt (x % m) (z % m))) = true
    rw [hxB, hzB, huxz, hvxz, hStrict]
    rfl

theorem grid_coord_lt {m x : Nat} (hm : 0 < m) (hx : x < m * m) : x / m < m ∧ x % m < m := by
  have hMod : x % m < m := (CoreHelpers.div_mod_decomp hm x).2
  have hDiv : x / m < m := by
    cases Nat.lt_or_ge (x / m) m with
    | inl hlt => exact hlt
    | inr hge =>
      have hMul : m * m ≤ (x / m) * m := Nat.mul_le_mul_right m hge
      have hLe : m * m ≤ x := by
        calc m * m ≤ (x / m) * m := hMul
          _ ≤ (x / m) * m + x % m := Nat.le_add_right _ _
          _ = x := (CoreHelpers.div_mod_decomp hm x).1.symm
      exact absurd (Nat.lt_of_le_of_lt hLe hx) (Nat.lt_irrefl _)
  exact ⟨hDiv, hMod⟩

theorem grid_mod_mul_add {m q r : Nat} (hm : 0 < m) (hr : r < m) : (q * m + r) % m = r := by
  induction q with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact CoreHelpers.mod_eq_self_of_lt hm hr
  | succ q ih =>
    have hEq : (q + 1) * m + r = (q * m + r) + m := by
      rw [Nat.succ_mul, Nat.add_right_comm (q * m) m r]
    rw [hEq, CoreHelpers.mod_add_self m hm (q * m + r), ih]

theorem grid_pair_lt {m u v : Nat} (hu : u < m) (hv : v < m) : u * m + v < m * m := by
  have hu1 : u + 1 ≤ m := hu
  calc u * m + v < u * m + m := Nat.add_lt_add_left hv (u * m)
    _ = (u + 1) * m := (Nat.succ_mul u m).symm
    _ ≤ m * m := Nat.mul_le_mul_right m hu1

theorem grid_witness_between {m x y u v : Nat} (hm : 0 < m)
    (hx : x < m * m) (hy : y < m * m) (hu : u < m) (hv : v < m)
    (h1u : x / m ≤ u) (h1v : x % m ≤ v) (h1s : x / m < u ∨ x % m < v)
    (h2u : u ≤ y / m) (h2v : v ≤ y % m) (h2s : u < y / m ∨ v < y % m) :
    1 ≤ alexandrovIntervalCard (diamondGrid2D m) x y := by
  let z := u * m + v
  have hz : z < m * m := grid_pair_lt hu hv
  have hzu : z / m = u := CoreHelpers.div_mul_add_rem hm hv u
  have hzv : z % m = v := grid_mod_mul_add hm hv
  have hxz : (diamondGrid2D m).rel x z = true := by
    change (Nat.blt x (m * m) && Nat.blt z (m * m) &&
      Nat.ble (x / m) (z / m) && Nat.ble (x % m) (z % m) &&
      (Nat.blt (x / m) (z / m) || Nat.blt (x % m) (z % m))) = true
    rw [hzu, hzv, CoreHelpers.natBlt_true_iff.mpr hx, CoreHelpers.natBlt_true_iff.mpr hz,
      (CoreHelpers.natBle_true_iff _ _).mpr h1u, (CoreHelpers.natBle_true_iff _ _).mpr h1v]
    have hs : (Nat.blt (x / m) u || Nat.blt (x % m) v) = true :=
      ListTests.or_true_iff.mpr (h1s.elim (fun h => .inl (CoreHelpers.natBlt_true_iff.mpr h))
        (fun h => .inr (CoreHelpers.natBlt_true_iff.mpr h)))
    rw [hs]
    rfl
  have hzy : (diamondGrid2D m).rel z y = true := by
    change (Nat.blt z (m * m) && Nat.blt y (m * m) &&
      Nat.ble (z / m) (y / m) && Nat.ble (z % m) (y % m) &&
      (Nat.blt (z / m) (y / m) || Nat.blt (z % m) (y % m))) = true
    rw [hzu, hzv, CoreHelpers.natBlt_true_iff.mpr hz, CoreHelpers.natBlt_true_iff.mpr hy,
      (CoreHelpers.natBle_true_iff _ _).mpr h2u, (CoreHelpers.natBle_true_iff _ _).mpr h2v]
    have hs : (Nat.blt u (y / m) || Nat.blt v (y % m)) = true :=
      ListTests.or_true_iff.mpr (h2s.elim (fun h => .inl (CoreHelpers.natBlt_true_iff.mpr h))
        (fun h => .inr (CoreHelpers.natBlt_true_iff.mpr h)))
    rw [hs]
    rfl
  have hMem : alexandrovIntervalBool (diamondGrid2D m) x y z = true := by
    change ((diamondGrid2D m).rel x z && (diamondGrid2D m).rel z y) = true
    rw [hxz, hzy]
    rfl
  exact one_le_sumUpTo_of_witness (alexandrovIntervalBool (diamondGrid2D m) x y) (m * m) hz hMem

theorem diamondGrid2D_link_candidates (m x y : Nat)
    (hy : y < m * m)
    (hLink : ((diamondGrid2D m).rel x y && Nat.beq (alexandrovIntervalCard (diamondGrid2D m) x y) 0) = true) :
    y = x + m ∨ y = x + 1 := by
  have hRel : (diamondGrid2D m).rel x y = true := ListTests.and_left hLink
  have hCard0 : alexandrovIntervalCard (diamondGrid2D m) x y = 0 :=
    CoreHelpers.natBeq_true_iff.mp (ListTests.and_right hLink)
  have hmPos : 0 < m := by
    cases m with
    | zero => exact absurd hy (Nat.not_lt_zero y)
    | succ m' => exact Nat.succ_pos m'
  change (Nat.blt x (m * m) && Nat.blt y (m * m) &&
    Nat.ble (x / m) (y / m) && Nat.ble (x % m) (y % m) &&
    (Nat.blt (x / m) (y / m) || Nat.blt (x % m) (y % m))) = true at hRel
  have h1 := ListTests.and_left hRel
  have h2 := ListTests.and_left h1
  have h3 := ListTests.and_left h2
  have hx : x < m * m := CoreHelpers.natBlt_true_iff.mp (ListTests.and_left h3)
  have huxy : x / m ≤ y / m := (CoreHelpers.natBle_true_iff _ _).mp (ListTests.and_right h2)
  have hvxy : x % m ≤ y % m := (CoreHelpers.natBle_true_iff _ _).mp (ListTests.and_right h1)
  have hStrict := ListTests.or_true_iff.mp (ListTests.and_right hRel)
  have hxc := grid_coord_lt hmPos hx
  have hyc := grid_coord_lt hmPos hy
  have hNoBoth : ¬ (x / m < y / m ∧ x % m < y % m) := by
    intro ⟨hu, hv⟩
    have hPos := grid_witness_between hmPos hx hy (Nat.lt_of_le_of_lt hu hyc.1) hxc.2
      (Nat.le_succ _) (Nat.le_refl _) (.inl (Nat.lt_succ_self _)) hu (Nat.le_of_lt hv) (.inr hv)
    rw [hCard0] at hPos
    exact Nat.not_lt_zero 0 hPos
  have hNoJumpU : ¬ (x / m + 1 < y / m) := by
    intro hu
    have hPos := grid_witness_between hmPos hx hy (Nat.lt_trans hu hyc.1) hxc.2
      (Nat.le_succ _) (Nat.le_refl _) (.inl (Nat.lt_succ_self _)) (Nat.le_of_lt hu) hvxy (.inl hu)
    rw [hCard0] at hPos
    exact Nat.not_lt_zero 0 hPos
  have hNoJumpV : ¬ (x % m + 1 < y % m) := by
    intro hv
    have hPos := grid_witness_between hmPos hx hy hxc.1 (Nat.lt_trans hv hyc.2)
      (Nat.le_refl _) (Nat.le_succ _) (.inr (Nat.lt_succ_self _)) huxy (Nat.le_of_lt hv) (.inr hv)
    rw [hCard0] at hPos
    exact Nat.not_lt_zero 0 hPos
  have huBound : y / m ≤ x / m + 1 := Nat.le_of_not_gt hNoJumpU
  have hvBound : y % m ≤ x % m + 1 := Nat.le_of_not_gt hNoJumpV
  have hxEq : x = (x / m) * m + x % m := (CoreHelpers.div_mod_decomp hmPos x).1
  have hyEq : y = (y / m) * m + y % m := (CoreHelpers.div_mod_decomp hmPos y).1
  cases hStrict with
  | inl huB =>
    have huLt : x / m < y / m := CoreHelpers.natBlt_true_iff.mp huB
    have huEq : y / m = x / m + 1 := Nat.le_antisymm huBound huLt
    have hvEq : y % m = x % m :=
      Nat.le_antisymm (Nat.le_of_not_gt fun hvLt => hNoBoth ⟨huLt, hvLt⟩) hvxy
    left
    rw [hyEq, huEq, hvEq, Nat.succ_mul, Nat.add_right_comm ((x / m) * m) m (x % m), ← hxEq]
  | inr hvB =>
    have hvLt : x % m < y % m := CoreHelpers.natBlt_true_iff.mp hvB
    have hvEq : y % m = x % m + 1 := Nat.le_antisymm hvBound hvLt
    have huEq : y / m = x / m :=
      Nat.le_antisymm (Nat.le_of_not_gt fun huLt => hNoBoth ⟨huLt, hvLt⟩) huxy
    right
    rw [hyEq, huEq, hvEq, ← Nat.add_assoc, ← hxEq]

/-- **Linear Link Bound for 2D Diamond Grid (`diamondGrid2D_link_count_le`, `0` axioms):**
Every `diamondGrid2D m` satisfies `linkCount (diamondGrid2D m) ≤ 2 * (diamondGrid2D m).size`. -/
theorem diamondGrid2D_link_count_le (m : Nat) :
    linkCount (diamondGrid2D m) ≤ 2 * (diamondGrid2D m).size := by
  have hRow : ∀ x, x < m * m → intervalCountForX (diamondGrid2D m) 0 x ≤ 2 := fun x _ =>
    sumUpTo_le_two_of_two_candidates
      (fun y => (diamondGrid2D m).rel x y && Nat.beq (alexandrovIntervalCard (diamondGrid2D m) x y) 0)
      (x + m) (x + 1) (m * m)
      fun y hy hLink => diamondGrid2D_link_candidates m x y hy hLink
  have hSum : linkCount (diamondGrid2D m) ≤ (m * m) * 2 :=
    sumUpTo_le_const_mul (fun _ => true) (intervalCountForX (diamondGrid2D m) 0) 2 (m * m) hRow
  rw [Nat.mul_comm (m * m) 2] at hSum
  exact hSum

/-- **KR vs. Manifold-Like Action Gap (`kr_vs_manifold_action_gap`, `0` axioms):**
For any `n ≥ 2`, `krPoset (n * n)` and `diamondGrid2D (2 * n)` have the exact same number of
elements `4 * n * n`, yet `diamondGrid2D (2 * n)` obeys the linear area-law link bound
`≤ 2 * size` whereas `krPoset (n * n)` violates it with `2 * size < linkCount (krPoset (n * n))`. -/
theorem kr_vs_manifold_action_gap (n : Nat) (hn : 2 ≤ n) :
    (krPoset (n * n)).size = (diamondGrid2D (2 * n)).size ∧
    linkCount (diamondGrid2D (2 * n)) ≤ 2 * (diamondGrid2D (2 * n)).size ∧
    2 * (krPoset (n * n)).size < linkCount (krPoset (n * n)) := by
  have hSize : (krPoset (n * n)).size = (diamondGrid2D (2 * n)).size := by
    change 4 * (n * n) = (2 * n) * (2 * n)
    calc 4 * (n * n) = (2 * 2) * (n * n) := rfl
      _ = 2 * (2 * (n * n)) := mul_assoc_nat 2 2 (n * n)
      _ = 2 * (n * (2 * n)) := by rw [mul_turn 2 n n]
      _ = (2 * n) * (2 * n) := (mul_assoc_nat 2 n (2 * n)).symm
  have hLin : linkCount (diamondGrid2D (2 * n)) ≤ 2 * (diamondGrid2D (2 * n)).size :=
    diamondGrid2D_link_count_le (2 * n)
  have hTwoLt : 2 < n * n := by
    have h4Le : 4 ≤ n * n := Nat.mul_le_mul hn hn
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) h4Le
  have hBreak : 2 * (krPoset (n * n)).size < linkCount (krPoset (n * n)) :=
    krPoset_violates_area_law_cut_budget 2 (n * n) hTwoLt
  exact ⟨hSize, hLin, hBreak⟩

/-! ## 4. Exclusion from Area-Law Viability Kernel (`Becoming.Viability.Kernel`) -/

/-- Area-law linear link-budget guard `linkCount C ≤ c * C.size`. -/
def AreaLawGuard (c : Nat) (C : CausalPoset) : Prop :=
  linkCount C ≤ c * C.size

/-- Regulated causal-set growth process admitting only transitions that maintain `AreaLawGuard c`. -/
def areaLawRegulatedProcess (c : Nat) : Process CausalPoset Unit :=
  ⟨fun C _ C' => SeqGrowthStep C C' ∧ AreaLawGuard c C'⟩

/-- Every `diamondGrid2D m` satisfies `AreaLawGuard c` whenever `2 ≤ c`, and every state
satisfying `AreaLawGuard c` lies inside `Becoming.Viability.Kernel (areaLawRegulatedProcess c) (AreaLawGuard c)`. -/
theorem areaLaw_regulated_kernel_contains_diamond (c m : Nat) (hc : 2 ≤ c) :
    AreaLawGuard c (diamondGrid2D m) ∧
    Becoming.Viability.Kernel (areaLawRegulatedProcess c) (AreaLawGuard c) (diamondGrid2D m) := by
  have hGuard : AreaLawGuard c (diamondGrid2D m) :=
    Nat.le_trans (diamondGrid2D_link_count_le m) (Nat.mul_le_mul_right _ hc)
  have hInv : Invariant (areaLawRegulatedProcess c) (AreaLawGuard c) :=
    fun _ _ _ hStep _ => hStep.2
  have hCert : Becoming.Viability.Certificate (areaLawRegulatedProcess c) (AreaLawGuard c) (AreaLawGuard c) :=
    ⟨fun _ hs => hs, hInv⟩
  exact ⟨hGuard, hCert.kernel hGuard⟩

/-- **KR Exclusion from Area-Law Viability Kernel (`kr_excluded_from_area_law_viability_kernel`, `0` axioms):**
Once `m > c`, `krPoset m` violates `AreaLawGuard c` and therefore lies outside
`Becoming.Viability.Kernel P (AreaLawGuard c)` for **every** dynamical process `P` (as well as
outside `Becoming.Kernel.Modal.Gfp (guardBoxOp (procStepRel P) (AreaLawGuard c))`). -/
theorem kr_excluded_from_area_law_viability_kernel {A : Type} (P : Process CausalPoset A)
    (c m : Nat) (hm : c < m) :
    ¬ AreaLawGuard c (krPoset m) ∧
    ¬ Becoming.Viability.Kernel P (AreaLawGuard c) (krPoset m) ∧
    ¬ Gfp (guardBoxOp (procStepRel P) (AreaLawGuard c)) (krPoset m) := by
  have hFail : ¬ AreaLawGuard c (krPoset m) := fun hLe =>
    Nat.not_lt_of_le hLe (krPoset_violates_area_law_cut_budget c m hm)
  have hNotKernel : ¬ Becoming.Viability.Kernel P (AreaLawGuard c) (krPoset m) :=
    fun hKer => hFail (hKer (krPoset m) (Reach.refl P (krPoset m)))
  have hNotGfp : ¬ Gfp (guardBoxOp (procStepRel P) (AreaLawGuard c)) (krPoset m) :=
    fun hGfp => hNotKernel ((Becoming.Viability.kernel_iff_gfp).mpr hGfp)
  exact ⟨hFail, hNotKernel, hNotGfp⟩

end CausalContinuumPreGeometry
