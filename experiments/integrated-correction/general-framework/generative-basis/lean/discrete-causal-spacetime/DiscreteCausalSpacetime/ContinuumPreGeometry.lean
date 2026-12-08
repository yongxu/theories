import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.Viability
import CFP9DiscreteGaugeGravity.DynamicCausalSets
import DiscreteCausalSpacetime.CausalOrderAndProperTime

/-!
# Continuum Pregeometry, KR Suppression, Null Distance, and Causal RG (`DiscreteCausalSpacetime.ContinuumPreGeometry`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.Kernel.Modal`,
`Becoming.FinitePrefixFirewall`, `Becoming.Viability`, `CFP9DiscreteGaugeGravity.DynamicCausalSets`,
and `DiscreteCausalSpacetime.CausalOrderAndProperTime` without `Mathlib`, `Std`, `Lean`,
`propext`, `Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Absorbs `CFP11A` (`CausalContinuumPreGeometry`) in full and deduplicates the `CausalPoset`
longest-chain proper-time bridge via `CausalOrderAndProperTime.properTime`:
1. **Kleitman–Rothschild Suppression & Area-Law Exclusion (`krPoset`, `krPoset_height_le_three`,
   `krPoset_link_count_quadratic`, `krPoset_violates_area_law_cut_budget`, `diamondGrid2D`,
   `kr_vs_manifold_action_gap`, `kr_excluded_from_area_law_viability_kernel`):**
   Constructs `krPoset m` of size `4 * m`, proves height `≤ 3` and quadratic link count
   `4 * m * m`, contrasts it with the linear-link 2D Minkowski diamond grid `diamondGrid2D`, and
   excludes `krPoset m` (`m > c`) from `Becoming.Viability.Kernel` under `AreaLawGuard c`.
2. **Discrete Lorentzian Length Space & Sormani–Vega Null Distance (`DiscreteLorentzianSpace`,
   `causalPosetToLorentzian`, `TimeFunc`, `CausalMesh`, `nullDist`, `nullDist_self`,
   `nullDist_symm`, `nullDist_triangle`, `nullDist_causal_eq_time_diff`):**
   Lifts any `CausalPoset` to `DiscreteLorentzianSpace` directly via `properTime` and
   `properTime_reverse_triangle`, formalizes Bellman–Ford discrete Sormani–Vega `nullDist`, and
   proves all metric axioms constructively with `0` axioms.
3. **Causal RG Morphisms & Alexandrov Volume Sandwiches (`CausalRGMorphism`,
   `causal_rg_preserves_reverse_triangle`, `causal_rg_preserves_gfp_viability`,
   `coarse_graining_kr_height_obstruction`, `alexandrov_doubling_volume_sandwich`,
   `rg_alexandrov_volume_sandwich`):**
   Proves reverse-triangle and `Viability.Kernel` / `Modal.Gfp` preservation under coarse-graining,
   refutes size-only certificates via `Becoming.Kernel.Modal.agree_refutes_closed_cert`, and
   establishes two-sided discrete Alexandrov non-collapsing volume sandwiches.
-/

namespace DiscreteCausalSpacetime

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
    Nat.lt_of_lt_of_le (Nat.lt_trans h1 h2) (Nat.le_of_lt h3) |> fun _ =>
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
  have hm : m ≤ x := Nat.le_trans (by
    rw [Nat.succ_mul 2 m, Nat.two_mul m]
    exact Nat.le_add_left m (m + m)) hge
  change (if Nat.blt x m then 0 else if Nat.blt x (3 * m) then 1 else 2) = 2
  have hB1 : Nat.blt x m = false := CoreHelpers.natBlt_false_iff.mpr hm
  have hB2 : Nat.blt x (3 * m) = false := CoreHelpers.natBlt_false_iff.mpr hge
  rw [hB1, hB2]
  rfl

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
      have h01 : (0 : Nat) < 0 := Nat.lt_of_lt_of_le h1 (Nat.le_of_lt h2 |> fun _ =>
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
  exact ⟨hGuard, (viability_gfp_of_invariant (P := areaLawRegulatedProcess c)
    (G := AreaLawGuard c) (fun _ _ _ hStep _ => hStep.2)).2 (diamondGrid2D m) hGuard |>.1⟩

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

/-! ## 5. Discrete Lorentzian Length Space & Deduplicated `CausalPoset` Bridge -/

/-- Discrete Lorentzian length space `(X, prec, tau)` with `Nat`-valued proper time `tau`
satisfying diagonal vanishing, causal positivity, and the reverse triangle inequality. -/
structure DiscreteLorentzianSpace where
  X : Type
  prec : X → X → Prop
  prec_irrefl : ∀ x, ¬ prec x x
  prec_trans : ∀ x y z, prec x y → prec y z → prec x z
  tau : X → X → Nat
  tau_diag : ∀ x, tau x x = 0
  tau_pos_of_prec : ∀ x y, prec x y → 0 < tau x y
  rev_triangle : ∀ x y z, prec x y → prec y z → tau x y + tau y z ≤ tau x z

/-- Canonical longest-chain proper time `properTime` (`CausalOrderAndProperTime`). -/
abbrev longestChainTau (C : CausalPoset) (x y : Nat) : Nat :=
  properTime C x y

/-- Event subtype for a finite `CausalPoset`. -/
structure PosetEvent (C : CausalPoset) where
  val : Nat
  lt : val < C.size

theorem posetEvent_ext {C : CausalPoset} {a b : PosetEvent C} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- **Constructive Longest-Chain `DiscreteLorentzianSpace` from Any `CausalPoset` (`causalPosetToLorentzian`, `0` axioms):**
Every `C : CausalPoset` canonically induces a `DiscreteLorentzianSpace` directly via `properTime C`
and `properTime_reverse_triangle` (`CausalOrderAndProperTime`). -/
def causalPosetToLorentzian (C : CausalPoset) : DiscreteLorentzianSpace where
  X := PosetEvent C
  prec := fun x y => C.prec x.val y.val
  prec_irrefl := fun x hx => Bool.noConfusion (hx.symm.trans (C.irrefl x.val x.lt))
  prec_trans := fun x y z hxy hyz => C.trans x.val y.val z.val x.lt y.lt z.lt hxy hyz
  tau := fun x y => properTime C x.val y.val
  tau_diag := fun x => properTime_eq_zero_of_not_prec C (C.irrefl x.val x.lt)
  tau_pos_of_prec := fun _ _ hxy =>
    Nat.lt_of_lt_of_le (Nat.succ_pos 0) (causalChain_len_le_properTime (.step hxy))
  rev_triangle := fun _ _ _ hxy hyz => properTime_reverse_triangle C hxy hyz

/-! ## 6. Time Functions, Zigzag Paths, and Discrete Sormani–Vega Null Distance -/

/-- Strictly monotone cosmological time function `t : X → Nat` on a `DiscreteLorentzianSpace`. -/
structure TimeFunc (S : DiscreteLorentzianSpace) where
  val : S.X → Nat
  strict_mono : ∀ x y, S.prec x y → val x < val y

/-- Constructive finite atlas/mesh on a `DiscreteLorentzianSpace` providing decidable vertex
equality and causal precedence over an exhaustive node list `nodes`. -/
structure CausalMesh (S : DiscreteLorentzianSpace) where
  nodes : List S.X
  complete : ∀ x : S.X, x ∈ nodes
  eqBool : S.X → S.X → Bool
  eqBool_iff : ∀ x y, eqBool x y = true ↔ x = y
  precBool : S.X → S.X → Bool
  precBool_iff : ∀ x y, precBool x y = true ↔ S.prec x y

def buildPosetEvents (C : CausalPoset) : ∀ n : Nat, n ≤ C.size → List (PosetEvent C)
  | 0, _ => []
  | n + 1, hn => buildPosetEvents C n (Nat.le_of_lt hn) ++ [⟨n, hn⟩]

theorem mem_buildPosetEvents (C : CausalPoset) :
    ∀ n (hn : n ≤ C.size) (x : PosetEvent C), x.val < n → x ∈ buildPosetEvents C n hn
  | 0, _, _, hx => absurd hx (Nat.not_lt_zero _)
  | n + 1, hn, x, hx =>
    match Nat.lt_or_ge x.val n with
    | .inl hlt =>
      mem_append_of_left _ (mem_buildPosetEvents C n (Nat.le_of_lt hn) x hlt)
    | .inr hge =>
      have hEq : x = ⟨n, hn⟩ := posetEvent_ext (Nat.le_antisymm (Nat.le_of_lt_succ hx) hge)
      mem_append_of_right _ (hEq ▸ .head [])

/-- Canonical `CausalMesh` for `causalPosetToLorentzian C`. -/
def causalPosetMesh (C : CausalPoset) : CausalMesh (causalPosetToLorentzian C) where
  nodes := buildPosetEvents C C.size (Nat.le_refl C.size)
  complete := fun x => mem_buildPosetEvents C C.size (Nat.le_refl C.size) x x.lt
  eqBool := fun x y => Nat.beq x.val y.val
  eqBool_iff := fun x y =>
    ⟨fun h => posetEvent_ext (CoreHelpers.natBeq_true_iff.mp h),
     fun h => CoreHelpers.natBeq_true_iff.mpr (congrArg PosetEvent.val h)⟩
  precBool := fun x y => C.rel x.val y.val
  precBool_iff := fun x y => by
    change C.rel x.val y.val = true ↔ C.prec x.val y.val
    exact Iff.rfl

/-- Symmetric `Nat` absolute difference `|a - b|`. -/
def natDist (a b : Nat) : Nat :=
  (a - b) + (b - a)

theorem natDist_self (a : Nat) : natDist a a = 0 := by
  change (a - a) + (a - a) = 0
  rw [sub_eq_zero_of_le (Nat.le_refl a)]

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a :=
  Nat.add_comm (a - b) (b - a)

theorem natDist_triangle (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c := by
  change (a - c) + (c - a) ≤ ((a - b) + (b - a)) + ((b - c) + (c - b))
  have h1 : a - c ≤ (a - b) + (b - c) := CoreHelpers.sub_le_add_sub_nat a b c
  have h2 : c - a ≤ (c - b) + (b - a) := CoreHelpers.sub_le_add_sub_nat c b a
  have hSum := Nat.add_le_add h1 h2
  have hRearr : ((a - b) + (b - c)) + ((c - b) + (b - a)) =
      ((a - b) + (b - a)) + ((b - c) + (c - b)) := by
    calc ((a - b) + (b - c)) + ((c - b) + (b - a))
        = (a - b) + ((b - c) + ((c - b) + (b - a))) := Nat.add_assoc _ _ _
      _ = (a - b) + (((b - c) + (c - b)) + (b - a)) := congrArg ((a - b) + ·) (Nat.add_assoc _ _ _).symm
      _ = (a - b) + ((b - a) + ((b - c) + (c - b))) := congrArg ((a - b) + ·) (Nat.add_comm _ _)
      _ = ((a - b) + (b - a)) + ((b - c) + (c - b)) := (Nat.add_assoc _ _ _).symm
  exact Nat.le_trans hSum (Nat.le_of_eq hRearr)

theorem natDist_eq_sub_of_lt {a b : Nat} (hlt : a < b) : natDist a b = b - a := by
  change (a - b) + (b - a) = b - a
  rw [sub_eq_zero_of_le (Nat.le_of_lt hlt), Nat.zero_add]

/-- Piecewise-causal zigzag path from `x` to `y` following `vs : List S.X` (`vs.length` steps). -/
def ZigzagPath (S : DiscreteLorentzianSpace) : S.X → S.X → List S.X → Prop
  | x, y, [] => x = y
  | x, y, u :: us => (S.prec x u ∨ S.prec u x) ∧ ZigzagPath S u y us

/-- Sormani–Vega null length of a piecewise-causal zigzag path with respect to `t`. -/
def pathNullLen (S : DiscreteLorentzianSpace) (t : TimeFunc S) : S.X → List S.X → Nat
  | _, [] => 0
  | x, u :: us => natDist (t.val x) (t.val u) + pathNullLen S t u us

theorem zigzag_append (S : DiscreteLorentzianSpace) (t : TimeFunc S) :
    ∀ vs₁ vs₂ x y z, ZigzagPath S x y vs₁ → ZigzagPath S y z vs₂ →
      ZigzagPath S x z (vs₁ ++ vs₂) ∧
      pathNullLen S t x (vs₁ ++ vs₂) = pathNullLen S t x vs₁ + pathNullLen S t y vs₂
  | [], vs₂, x, y, z, hxy, hyz => by
    have hEq : x = y := hxy
    subst hEq
    exact ⟨hyz, (Nat.zero_add _).symm⟩
  | u :: vs₁, vs₂, x, y, z, ⟨hStep, hRest⟩, hyz => by
    obtain ⟨hZip, hLen⟩ := zigzag_append S t vs₁ vs₂ u y z hRest hyz
    refine ⟨⟨hStep, hZip⟩, ?_⟩
    change natDist (t.val x) (t.val u) + pathNullLen S t u (vs₁ ++ vs₂) =
      (natDist (t.val x) (t.val u) + pathNullLen S t u vs₁) + pathNullLen S t y vs₂
    rw [hLen, Nat.add_assoc]

theorem zigzag_rev_aux (S : DiscreteLorentzianSpace) (t : TimeFunc S) :
    ∀ vs₁ vs₂ x y z,
      ZigzagPath S x y vs₁ → ZigzagPath S x z vs₂ →
      ∃ rev, ZigzagPath S y z rev ∧ rev.length = vs₁.length + vs₂.length ∧
        pathNullLen S t y rev = pathNullLen S t x vs₁ + pathNullLen S t x vs₂ := by
  intro vs₁
  induction vs₁ with
  | nil =>
    intro vs₂ x y z hxy hxz
    have hEq : x = y := hxy
    subst hEq
    exact ⟨vs₂, hxz, (Nat.zero_add vs₂.length).symm, (Nat.zero_add _).symm⟩
  | cons u us ih =>
    intro vs₂ x y z ⟨hxu, huy⟩ hxz
    have hux : S.prec u x ∨ S.prec x u := hxu.elim .inr .inl
    obtain ⟨rev, hZ, hLen, hNull⟩ := ih (x :: vs₂) u y z huy ⟨hux, hxz⟩
    refine ⟨rev, hZ, ?_, ?_⟩
    · rw [hLen]
      change us.length + (vs₂.length + 1) = (us.length + 1) + vs₂.length
      rw [Nat.add_assoc, Nat.add_comm vs₂.length 1, ← Nat.add_assoc]
    · rw [hNull]
      change pathNullLen S t u us + (natDist (t.val u) (t.val x) + pathNullLen S t x vs₂) =
        (natDist (t.val x) (t.val u) + pathNullLen S t u us) + pathNullLen S t x vs₂
      rw [natDist_symm (t.val u) (t.val x), ← Nat.add_assoc,
        Nat.add_comm (pathNullLen S t u us) (natDist (t.val x) (t.val u))]

theorem zigzag_rev (S : DiscreteLorentzianSpace) (t : TimeFunc S)
    {x y : S.X} {vs : List S.X} (hPath : ZigzagPath S x y vs) :
    ∃ vsRev, ZigzagPath S y x vsRev ∧ vsRev.length = vs.length ∧
      pathNullLen S t y vsRev = pathNullLen S t x vs := by
  obtain ⟨rev, hZ, hL, hN⟩ := zigzag_rev_aux S t vs [] x y x hPath rfl
  change rev.length = vs.length + 0 at hL
  change pathNullLen S t y rev = pathNullLen S t x vs + 0 at hN
  rw [Nat.add_zero] at hL hN
  exact ⟨rev, hZ, hL, hN⟩

theorem natDist_le_pathNullLen (S : DiscreteLorentzianSpace) (t : TimeFunc S) :
    ∀ vs x y, ZigzagPath S x y vs → natDist (t.val x) (t.val y) ≤ pathNullLen S t x vs
  | [], x, y, hxy => by
    have hEq : x = y := hxy
    subst hEq
    rw [natDist_self]
    exact Nat.le_refl 0
  | u :: us, x, y, ⟨_, hRest⟩ =>
    Nat.le_trans (natDist_triangle (t.val x) (t.val u) (t.val y))
      (Nat.add_le_add_left (natDist_le_pathNullLen S t us u y hRest) _)

/-! ### Cycle-Shortcutting via Decidable Duplicate Elimination (`0` axioms) -/

def memBool {α : Type} (eqBool : α → α → Bool) (u : α) : List α → Bool
  | [] => false
  | a :: as => eqBool u a || memBool eqBool u as

theorem memBool_true_iff {α : Type} {eqBool : α → α → Bool}
    (hEq : ∀ x y, eqBool x y = true ↔ x = y) (u : α) :
    ∀ xs : List α, memBool eqBool u xs = true ↔ u ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | a :: as =>
    ⟨fun h =>
      match ListTests.or_true_iff.mp h with
      | .inl hu => (hEq u a).mp hu ▸ .head as
      | .inr hMem => .tail a ((memBool_true_iff hEq u as).mp hMem),
     fun h =>
      match mem_cons_cases h with
      | .inl hu => ListTests.or_true_iff.mpr (.inl ((hEq u a).mpr hu))
      | .inr hMem => ListTests.or_true_iff.mpr (.inr ((memBool_true_iff hEq u as).mpr hMem))⟩

def isDistinctBool {α : Type} (eqBool : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => match memBool eqBool a as with | true => false | false => isDistinctBool eqBool as

theorem isDistinctBool_true_iff {α : Type} {eqBool : α → α → Bool}
    (hEq : ∀ x y, eqBool x y = true ↔ x = y) :
    ∀ xs : List α, isDistinctBool eqBool xs = true ↔ Distinct xs
  | [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | a :: as =>
    ⟨fun h => by
      change (match memBool eqBool a as with | true => false | false => isDistinctBool eqBool as) = true at h
      cases hm : memBool eqBool a as with
      | true =>
        rw [hm] at h
        exact Bool.noConfusion h
      | false =>
        rw [hm] at h
        have hNotMem : ¬ a ∈ as := fun hMem =>
          Bool.noConfusion (((memBool_true_iff hEq a as).mpr hMem).symm.trans hm)
        exact And.intro hNotMem ((isDistinctBool_true_iff hEq as).mp h),
     fun ⟨hNotMem, hDist⟩ => by
      change (match memBool eqBool a as with | true => false | false => isDistinctBool eqBool as) = true
      cases hm : memBool eqBool a as with
      | true => exact absurd ((memBool_true_iff hEq a as).mp hm) hNotMem
      | false => exact (isDistinctBool_true_iff hEq as).mpr hDist⟩

def splitAfterDup {α : Type} (eqBool : α → α → Bool) (u : α) : List α → List α
  | [] => []
  | a :: as => if eqBool u a then as else splitAfterDup eqBool u as

theorem splitAfterDup_spec {S : DiscreteLorentzianSpace} {t : TimeFunc S}
    {eqBool : S.X → S.X → Bool} (hEq : ∀ x y, eqBool x y = true ↔ x = y)
    (u z : S.X) :
    ∀ ws x, memBool eqBool u ws = true → ZigzagPath S x z ws →
      ZigzagPath S u z (splitAfterDup eqBool u ws) ∧
      (splitAfterDup eqBool u ws).length < ws.length ∧
      pathNullLen S t u (splitAfterDup eqBool u ws) ≤ pathNullLen S t x ws
  | [], _, hMem, _ => absurd hMem Bool.noConfusion
  | a :: as, x, hMem, ⟨_, hRest⟩ =>
    match hTest : eqBool u a with
    | true => by
      have hua : u = a := (hEq u a).mp hTest
      have hSplit : splitAfterDup eqBool u (a :: as) = as := if_pos hTest
      rw [hSplit]
      refine ⟨hua ▸ hRest, Nat.lt_succ_self as.length, ?_⟩
      subst hua
      exact Nat.le_add_left _ _
    | false => by
      have hMemAs : memBool eqBool u as = true := by
        change (eqBool u a || memBool eqBool u as) = true at hMem
        rw [hTest] at hMem
        exact hMem
      have hSplit : splitAfterDup eqBool u (a :: as) = splitAfterDup eqBool u as := by
        change (if eqBool u a then as else splitAfterDup eqBool u as) = splitAfterDup eqBool u as
        rw [hTest]
        rfl
      rw [hSplit]
      obtain ⟨hZ, hLen, hNull⟩ := splitAfterDup_spec hEq u z as a hMemAs hRest
      exact ⟨hZ, Nat.lt_succ_of_lt hLen, Nat.le_trans hNull (Nat.le_add_left _ _)⟩

def findDupStep {α : Type} (eqBool : α → α → Bool) : List α → List α
  | [] => []
  | a :: as =>
    if memBool eqBool a as then a :: splitAfterDup eqBool a as
    else a :: findDupStep eqBool as

theorem findDupStep_spec {S : DiscreteLorentzianSpace} {t : TimeFunc S}
    {eqBool : S.X → S.X → Bool} (hEq : ∀ x y, eqBool x y = true ↔ x = y)
    (z : S.X) :
    ∀ ws x, isDistinctBool eqBool (x :: ws) = false → ZigzagPath S x z ws →
      ∃ ws', ZigzagPath S x z ws' ∧ ws'.length < ws.length ∧
        pathNullLen S t x ws' ≤ pathNullLen S t x ws
  | [], x, hNotDist, _ => by
    change (!(false) && true) = false at hNotDist
    exact Bool.noConfusion hNotDist
  | a :: as, x, hNotDist, ⟨hStep, hRest⟩ => by
    change (match memBool eqBool x (a :: as) with | true => false | false => isDistinctBool eqBool (a :: as)) = false at hNotDist
    cases hxMem : memBool eqBool x (a :: as) with
    | true =>
      obtain ⟨hZ, hLen, hNull⟩ := splitAfterDup_spec hEq x z (a :: as) x hxMem ⟨hStep, hRest⟩
      exact ⟨splitAfterDup eqBool x (a :: as), hZ, hLen, hNull⟩
    | false =>
      have hRestNotDist : isDistinctBool eqBool (a :: as) = false := by
        rw [hxMem] at hNotDist
        exact hNotDist
      obtain ⟨ws', hZ', hLen', hNull'⟩ := findDupStep_spec hEq z as a hRestNotDist hRest
      exact ⟨a :: ws', ⟨hStep, hZ'⟩, Nat.succ_lt_succ hLen', Nat.add_le_add_left hNull' _⟩

theorem zigzag_shortcut_aux (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    (x z : S.X) :
    ∀ k : Nat, ∀ ws : List S.X, ws.length ≤ k → ZigzagPath S x z ws →
      ∃ ws', ws'.length ≤ M.nodes.length ∧ ZigzagPath S x z ws' ∧
        pathNullLen S t x ws' ≤ pathNullLen S t x ws
  | 0, ws, hLen, hPath =>
    ⟨ws, Nat.le_trans hLen (Nat.zero_le _), hPath, Nat.le_refl _⟩
  | k + 1, ws, hLen, hPath =>
    match hDist : isDistinctBool M.eqBool (x :: ws) with
    | true => by
      have hD : Distinct (x :: ws) := (isDistinctBool_true_iff M.eqBool_iff (x :: ws)).mp hDist
      have hLe : (x :: ws).length ≤ M.nodes.length :=
        length_le_of_matched (S := fun a b => a = b) hD
          (fun a _ => ⟨a, M.complete a, rfl⟩)
          (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)
      exact ⟨ws, Nat.le_trans (Nat.le_succ _) hLe, hPath, Nat.le_refl _⟩
    | false => by
      obtain ⟨ws', hZ', hLt', hNull'⟩ := findDupStep_spec M.eqBool_iff z ws x hDist hPath
      have hLeK : ws'.length ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt' hLen)
      obtain ⟨ws'', hLeN, hZ'', hNull''⟩ := zigzag_shortcut_aux S M t x z k ws' hLeK hZ'
      exact ⟨ws'', hLeN, hZ'', Nat.le_trans hNull'' hNull'⟩

theorem zigzag_shortcut (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    {x z : S.X} {ws : List S.X} (hPath : ZigzagPath S x z ws) :
    ∃ ws', ws'.length ≤ M.nodes.length ∧ ZigzagPath S x z ws' ∧
      pathNullLen S t x ws' ≤ pathNullLen S t x ws :=
  zigzag_shortcut_aux S M t x z ws.length ws (Nat.le_refl _) hPath

/-! ### Bellman–Ford Discrete Sormani–Vega Null Distance (`nullDist`) -/

/-- Upper sentinel for disconnected pairs (`M.nodes.length * max t + 1`). -/
def nullSentinel (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) : Nat :=
  M.nodes.length * CoreHelpers.foldNatMax M.nodes t.val + 1

/-- `k`-step Bellman–Ford relaxation for discrete Sormani–Vega null distance. -/
def nullDistDP (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) :
    Nat → S.X → S.X → Nat
  | 0, x, y => if M.eqBool x y then 0 else nullSentinel S M t
  | k + 1, x, y =>
    CoreHelpers.natMin (nullDistDP S M t k x y)
      (M.nodes.foldr (fun u acc =>
        CoreHelpers.natMin
          (if M.precBool x u || M.precBool u x then
            CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t k u y)
           else nullSentinel S M t)
          acc) (nullSentinel S M t))

/-- **Discrete Sormani–Vega Null Distance (`nullDist`):**
Bellman–Ford minimum null length over piecewise-causal zigzag paths bounded by `M.nodes.length`. -/
def nullDist (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) (x y : S.X) : Nat :=
  nullDistDP S M t M.nodes.length x y

theorem natMin_cases (a b : Nat) :
    (CoreHelpers.natMin a b = a ∧ a ≤ b) ∨ (CoreHelpers.natMin a b = b ∧ b ≤ a) :=
  match Nat.decLe a b with
  | isTrue hle => .inl ⟨if_pos hle, hle⟩
  | isFalse hnot => .inr ⟨if_neg hnot, Nat.le_of_lt (Nat.gt_of_not_le hnot)⟩

theorem natMin_foldr_le_init {α : Type} (f : α → Nat) (init : Nat) :
    ∀ xs : List α, xs.foldr (fun u acc => CoreHelpers.natMin (f u) acc) init ≤ init
  | [] => Nat.le_refl _
  | _ :: xs => Nat.le_trans (CoreHelpers.natMin_le_right _ _) (natMin_foldr_le_init f init xs)

theorem natMin_foldr_le_of_mem {α : Type} (f : α → Nat) (init : Nat) :
    ∀ {xs : List α} {u : α}, u ∈ xs →
      xs.foldr (fun v acc => CoreHelpers.natMin (f v) acc) init ≤ f u
  | [], _, hm => nomatch hm
  | _ :: _, _, .head _ => CoreHelpers.natMin_le_left _ _
  | _ :: _, _, .tail _ hm =>
    Nat.le_trans (CoreHelpers.natMin_le_right _ _) (natMin_foldr_le_of_mem f init hm)

theorem natMin_foldr_attains_lt {α : Type} (f : α → Nat) (init : Nat) :
    ∀ xs : List α,
      xs.foldr (fun v acc => CoreHelpers.natMin (f v) acc) init < init →
      ∃ u, u ∈ xs ∧ f u = xs.foldr (fun v acc => CoreHelpers.natMin (f v) acc) init
  | [], hLt => absurd hLt (Nat.lt_irrefl init)
  | a :: xs, hLt =>
    match natMin_cases (f a) (xs.foldr (fun v acc => CoreHelpers.natMin (f v) acc) init) with
    | .inl ⟨hEq, _⟩ => ⟨a, .head xs, hEq.symm⟩
    | .inr ⟨hEq, _⟩ =>
      have hRestLt : xs.foldr (fun v acc => CoreHelpers.natMin (f v) acc) init < init := hEq ▸ hLt
      match natMin_foldr_attains_lt f init xs hRestLt with
      | ⟨u, hm, hu⟩ => ⟨u, .tail a hm, hu.trans hEq.symm⟩

theorem nullDistDP_le_sentinel (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) :
    ∀ k x y, nullDistDP S M t k x y ≤ nullSentinel S M t
  | 0, x, y => by
    change (if M.eqBool x y then 0 else nullSentinel S M t) ≤ nullSentinel S M t
    cases M.eqBool x y with
    | true => exact Nat.zero_le _
    | false => exact Nat.le_refl _
  | k + 1, x, y =>
    Nat.le_trans (CoreHelpers.natMin_le_left _ _) (nullDistDP_le_sentinel S M t k x y)

theorem nullDistDP_mono_succ (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    (k : Nat) (x y : S.X) :
    nullDistDP S M t (k + 1) x y ≤ nullDistDP S M t k x y :=
  CoreHelpers.natMin_le_left _ _

theorem nullDistDP_mono (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (x y : S.X) :
    nullDistDP S M t k₂ x y ≤ nullDistDP S M t k₁ x y := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (nullDistDP_mono_succ S M t _ x y) ih

theorem nullDistDP_sound (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) :
    ∀ k x y, nullDistDP S M t k x y < nullSentinel S M t →
      ∃ vs, vs.length ≤ k ∧ ZigzagPath S x y vs ∧ pathNullLen S t x vs = nullDistDP S M t k x y
  | 0, x, y, hLt => by
    cases hb : M.eqBool x y with
    | false =>
      have hEq : nullDistDP S M t 0 x y = nullSentinel S M t := by
        change (if M.eqBool x y then 0 else nullSentinel S M t) = nullSentinel S M t
        rw [hb]
        rfl
      rw [hEq] at hLt
      exact absurd hLt (Nat.lt_irrefl _)
    | true =>
      have hEq : x = y := (M.eqBool_iff x y).mp hb
      have h0 : nullDistDP S M t 0 x y = 0 := if_pos hb
      rw [h0]
      exact ⟨[], Nat.le_refl 0, hEq, rfl⟩
  | k + 1, x, y, hLt => by
    let foldVal := M.nodes.foldr (fun u acc =>
      CoreHelpers.natMin
        (if M.precBool x u || M.precBool u x then
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t k u y)
         else nullSentinel S M t)
        acc) (nullSentinel S M t)
    cases natMin_cases (nullDistDP S M t k x y) foldVal with
    | inl hMin =>
      have hLtK : nullDistDP S M t k x y < nullSentinel S M t := hMin.1 ▸ hLt
      obtain ⟨vs, hLen, hPath, hNull⟩ := nullDistDP_sound S M t k x y hLtK
      refine ⟨vs, Nat.le_succ_of_le hLen, hPath, ?_⟩
      change pathNullLen S t x vs = CoreHelpers.natMin (nullDistDP S M t k x y) foldVal
      rw [hMin.1, hNull]
    | inr hMin =>
      have hFoldLt : foldVal < nullSentinel S M t := hMin.1 ▸ hLt
      obtain ⟨u, _, huEq⟩ := natMin_foldr_attains_lt _ (nullSentinel S M t) M.nodes hFoldLt
      have huLt : (if M.precBool x u || M.precBool u x then
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t k u y)
         else nullSentinel S M t) < nullSentinel S M t := huEq.symm ▸ hFoldLt
      cases hPrec : (M.precBool x u || M.precBool u x) with
      | false =>
        rw [hPrec] at huLt
        exact absurd huLt (Nat.lt_irrefl _)
      | true =>
        have hStep : S.prec x u ∨ S.prec u x :=
          match ListTests.or_true_iff.mp hPrec with
          | .inl h1 => .inl ((M.precBool_iff x u).mp h1)
          | .inr h2 => .inr ((M.precBool_iff u x).mp h2)
        have hMinEq : CoreHelpers.natMin (nullSentinel S M t)
            (natDist (t.val x) (t.val u) + nullDistDP S M t k u y) = foldVal := by
          have huEq' : (if (M.precBool x u || M.precBool u x) = true then
              CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t k u y)
             else nullSentinel S M t) = foldVal := huEq
          rwa [if_pos hPrec] at huEq'
        have hSumLt : natDist (t.val x) (t.val u) + nullDistDP S M t k u y < nullSentinel S M t := by
          cases natMin_cases (nullSentinel S M t)
              (natDist (t.val x) (t.val u) + nullDistDP S M t k u y) with
          | inl hm =>
            have hAbs : nullSentinel S M t = foldVal := hm.1.symm.trans hMinEq
            exact absurd (hAbs ▸ hFoldLt) (Nat.lt_irrefl _)
          | inr hm => exact hm.1 ▸ (hMinEq ▸ hFoldLt)
        have hSubLt : nullDistDP S M t k u y < nullSentinel S M t :=
          Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSumLt
        obtain ⟨vs, hLen, hPath, hNull⟩ := nullDistDP_sound S M t k u y hSubLt
        refine ⟨u :: vs, Nat.succ_le_succ hLen, ⟨hStep, hPath⟩, ?_⟩
        have hDP : nullDistDP S M t (k + 1) x y = foldVal := hMin.1
        rw [hDP, ← hMinEq]
        change natDist (t.val x) (t.val u) + pathNullLen S t u vs =
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t k u y)
        rw [hNull, CoreHelpers.natMin_eq_right (Nat.le_of_lt (hNull ▸ hSumLt))]

theorem nullDistDP_le_path (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) :
    ∀ vs x y, ZigzagPath S x y vs →
      nullDistDP S M t vs.length x y ≤ pathNullLen S t x vs
  | [], x, y, hxy => by
    have hEq : x = y := hxy
    have hb : M.eqBool x y = true := (M.eqBool_iff x y).mpr hEq
    have h0 : nullDistDP S M t 0 x y = 0 := if_pos hb
    change nullDistDP S M t 0 x y ≤ 0
    rw [h0]
    exact Nat.le_refl 0
  | u :: us, x, y, ⟨hStep, hRest⟩ => by
    have ih := nullDistDP_le_path S M t us u y hRest
    have hPrec : (M.precBool x u || M.precBool u x) = true :=
      ListTests.or_true_iff.mpr (hStep.elim
        (fun h => .inl ((M.precBool_iff x u).mpr h))
        (fun h => .inr ((M.precBool_iff u x).mpr h)))
    have hFold : M.nodes.foldr (fun v acc =>
        CoreHelpers.natMin
          (if M.precBool x v || M.precBool v x then
            CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val v) + nullDistDP S M t us.length v y)
           else nullSentinel S M t)
          acc) (nullSentinel S M t) ≤
        CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t us.length u y) := by
      have hMem := natMin_foldr_le_of_mem
        (fun v => if M.precBool x v || M.precBool v x then
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val v) + nullDistDP S M t us.length v y)
         else nullSentinel S M t)
        (nullSentinel S M t) (M.complete u)
      change M.nodes.foldr (fun v acc => CoreHelpers.natMin
        (if M.precBool x v || M.precBool v x then
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val v) + nullDistDP S M t us.length v y)
         else nullSentinel S M t) acc) (nullSentinel S M t) ≤
        (if (M.precBool x u || M.precBool u x) = true then
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t us.length u y)
         else nullSentinel S M t) at hMem
      rwa [if_pos hPrec] at hMem
    have hStepLe : nullDistDP S M t (us.length + 1) x y ≤
        natDist (t.val x) (t.val u) + nullDistDP S M t us.length u y :=
      Nat.le_trans (CoreHelpers.natMin_le_right _ _)
        (Nat.le_trans hFold (CoreHelpers.natMin_le_right _ _))
    exact Nat.le_trans hStepLe (Nat.add_le_add_left ih _)

theorem nullDist_le_of_path (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    {x y : S.X} {vs : List S.X} (hPath : ZigzagPath S x y vs) :
    nullDist S M t x y ≤ pathNullLen S t x vs := by
  obtain ⟨vs', hLen, hPath', hNull'⟩ := zigzag_shortcut S M t hPath
  have hDP := nullDistDP_le_path S M t vs' x y hPath'
  have hMono := nullDistDP_mono S M t hLen x y
  exact Nat.le_trans hMono (Nat.le_trans hDP hNull')

/-- **Metric Law 1 (`nullDist_self`, `0` axioms):** `nullDist S M t x x = 0`. -/
theorem nullDist_self (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) (x : S.X) :
    nullDist S M t x x = 0 :=
  Nat.le_zero.mp (nullDist_le_of_path S M t (vs := []) rfl)

/-- **Metric Law 2 (`nullDist_symm`, `0` axioms):** `nullDist S M t x y = nullDist S M t y x`. -/
theorem nullDist_symm (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    (x y : S.X) :
    nullDist S M t x y = nullDist S M t y x := by
  have hSymmLe : ∀ a b, nullDist S M t a b ≤ nullDist S M t b a := by
    intro a b
    cases Nat.lt_or_ge (nullDist S M t b a) (nullSentinel S M t) with
    | inr hGe =>
      have hEq : nullDist S M t b a = nullSentinel S M t :=
        Nat.le_antisymm (nullDistDP_le_sentinel S M t M.nodes.length b a) hGe
      rw [hEq]
      exact nullDistDP_le_sentinel S M t M.nodes.length a b
    | inl hLt =>
      obtain ⟨vs, _, hPath, hNull⟩ := nullDistDP_sound S M t M.nodes.length b a hLt
      obtain ⟨vsRev, hPathRev, _, hNullRev⟩ := zigzag_rev S t hPath
      have hLe := nullDist_le_of_path S M t hPathRev
      rw [hNullRev, hNull] at hLe
      exact hLe
  exact Nat.le_antisymm (hSymmLe x y) (hSymmLe y x)

/-- **Metric Law 3 (`nullDist_triangle`, `0` axioms):**
`nullDist S M t x z ≤ nullDist S M t x y + nullDist S M t y z`. -/
theorem nullDist_triangle (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    (x y z : S.X) :
    nullDist S M t x z ≤ nullDist S M t x y + nullDist S M t y z := by
  cases Nat.lt_or_ge (nullDist S M t x y) (nullSentinel S M t) with
  | inr hGe1 =>
    exact Nat.le_trans (nullDistDP_le_sentinel S M t M.nodes.length x z)
      (Nat.le_trans hGe1 (Nat.le_add_right _ _))
  | inl hLt1 =>
    cases Nat.lt_or_ge (nullDist S M t y z) (nullSentinel S M t) with
    | inr hGe2 =>
      exact Nat.le_trans (nullDistDP_le_sentinel S M t M.nodes.length x z)
        (Nat.le_trans hGe2 (Nat.le_add_left _ _))
    | inl hLt2 =>
      obtain ⟨vs₁, _, hP₁, hN₁⟩ := nullDistDP_sound S M t M.nodes.length x y hLt1
      obtain ⟨vs₂, _, hP₂, hN₂⟩ := nullDistDP_sound S M t M.nodes.length y z hLt2
      obtain ⟨hPZ, hNZ⟩ := zigzag_append S t vs₁ vs₂ x y z hP₁ hP₂
      have hLe := nullDist_le_of_path S M t hPZ
      rw [hNZ, hN₁, hN₂] at hLe
      exact hLe

/-- **Metric Law 4 (`nullDist_causal_eq_time_diff`, `0` axioms):**
Along any causal relation `S.prec x y`, the discrete Sormani–Vega null distance collapses
exactly to the time difference `t.val y - t.val x`. -/
theorem nullDist_causal_eq_time_diff (S : DiscreteLorentzianSpace) (M : CausalMesh S)
    (t : TimeFunc S) {x y : S.X} (hPrec : S.prec x y) :
    nullDist S M t x y = t.val y - t.val x := by
  have hUpper : nullDist S M t x y ≤ t.val y - t.val x := by
    have hPath : ZigzagPath S x y [y] := ⟨.inl hPrec, rfl⟩
    have hLe := nullDist_le_of_path S M t hPath
    have hLen : pathNullLen S t x [y] = t.val y - t.val x := by
      change natDist (t.val x) (t.val y) + 0 = t.val y - t.val x
      rw [Nat.add_zero, natDist_eq_sub_of_lt (t.strict_mono x y hPrec)]
    exact hLen ▸ hLe
  have hPosNodes : 1 ≤ M.nodes.length := by
    cases hNodes : M.nodes with
    | nil =>
      have hMem := M.complete x
      rw [hNodes] at hMem
      exact absurd hMem ListTests.not_mem_nil
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hValBound : t.val y - t.val x < nullSentinel S M t := by
    have hMax : t.val y ≤ CoreHelpers.foldNatMax M.nodes t.val :=
      CoreHelpers.le_foldNatMax_of_mem (M.complete y)
    have hMul : CoreHelpers.foldNatMax M.nodes t.val ≤
        M.nodes.length * CoreHelpers.foldNatMax M.nodes t.val :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hPosNodes)
    have hSub : t.val y - t.val x ≤ t.val y := Nat.sub_le _ _
    exact Nat.lt_succ_of_le (Nat.le_trans hSub (Nat.le_trans hMax hMul))
  have hLower : t.val y - t.val x ≤ nullDist S M t x y := by
    have hLt : nullDist S M t x y < nullSentinel S M t := Nat.lt_of_le_of_lt hUpper hValBound
    obtain ⟨vs, _, hPath, hNull⟩ := nullDistDP_sound S M t M.nodes.length x y hLt
    have hTri := natDist_le_pathNullLen S t vs x y hPath
    rw [hNull, natDist_eq_sub_of_lt (t.strict_mono x y hPrec)] at hTri
    exact hTri
  exact Nat.le_antisymm hUpper hLower

/-! ## 7. Causal RG Morphisms, `Gfp` Preservation, KR Obstruction, and Volume Sandwiches -/

/-- Causal renormalization-group (coarse-graining) morphism from fine `F` to coarse `C`. -/
structure CausalRGMorphism (F C : DiscreteLorentzianSpace) where
  pi : F.X → C.X
  forward_sound : ∀ x y, F.prec x y → C.prec (pi x) (pi y)
  backward_lift : ∀ a b, C.prec a b →
    ∃ x y, pi x = a ∧ pi y = b ∧ F.prec x y ∧ C.tau a b ≤ F.tau x y
  tau_sub : ∀ x y, F.prec x y → C.tau (pi x) (pi y) ≤ F.tau x y

/-- Chain-lift witness from a `DiscreteLorentzianSpace` `F` onto a raw coarse proper-time
assignment `(Y, precC, tauC)` without assuming `rev_triangle` on `Y`. -/
structure CoarseChainLift (F : DiscreteLorentzianSpace) (Y : Type)
    (precC : Y → Y → Prop) (tauC : Y → Y → Nat) : Prop where
  lift_triple : ∀ a b c, precC a b → precC b c →
    ∃ x y z, F.prec x y ∧ F.prec y z ∧
      tauC a b ≤ F.tau x y ∧ tauC b c ≤ F.tau y z ∧ F.tau x z ≤ tauC a c

/-- **Reverse Triangle Inheritance (`causal_rg_induced_reverse_triangle`, `0` axioms):**
Any raw coarse proper-time space `(Y, precC, tauC)` admitting a `CoarseChainLift` from a
`DiscreteLorentzianSpace` `F` inherits the reverse triangle inequality. -/
theorem causal_rg_induced_reverse_triangle {F : DiscreteLorentzianSpace} {Y : Type}
    {precC : Y → Y → Prop} {tauC : Y → Y → Nat}
    (hLift : CoarseChainLift F Y precC tauC)
    {a b c : Y} (hab : precC a b) (hbc : precC b c) :
    tauC a b + tauC b c ≤ tauC a c := by
  obtain ⟨x, y, z, hxy, hyz, h1, h2, h3⟩ := hLift.lift_triple a b c hab hbc
  exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_trans (F.rev_triangle x y z hxy hyz) h3)

/-- **Causal RG Reverse Triangle Preservation (`causal_rg_preserves_reverse_triangle`, `0` axioms):**
Across any `M : CausalRGMorphism F C`:
(1) every fine causal triple `x ≺ y ≺ z` satisfies both the mixed fine-coarse bound
    `C.tau (M.pi x) (M.pi y) + C.tau (M.pi y) (M.pi z) ≤ F.tau x z` and the coarse reverse
    triangle inequality `C.tau (M.pi x) (M.pi y) + C.tau (M.pi y) (M.pi z) ≤ C.tau (M.pi x) (M.pi z)`;
(2) every coarse causal triple `a ≺ b ≺ c` lifts to fine causal pairs via `M.backward_lift` and
    obeys `C.tau a b + C.tau b c ≤ C.tau a c`. -/
theorem causal_rg_preserves_reverse_triangle {F C : DiscreteLorentzianSpace}
    (M : CausalRGMorphism F C) :
    (∀ x y z, F.prec x y → F.prec y z →
      C.tau (M.pi x) (M.pi y) + C.tau (M.pi y) (M.pi z) ≤ F.tau x z ∧
      C.tau (M.pi x) (M.pi y) + C.tau (M.pi y) (M.pi z) ≤ C.tau (M.pi x) (M.pi z)) ∧
    (∀ a b c, C.prec a b → C.prec b c →
      (∃ x₁ y₁ x₂ y₂, M.pi x₁ = a ∧ M.pi y₁ = b ∧ M.pi x₂ = b ∧ M.pi y₂ = c ∧
        F.prec x₁ y₁ ∧ F.prec x₂ y₂) ∧
      C.tau a b + C.tau b c ≤ C.tau a c) := by
  refine ⟨fun x y z hxy hyz => ?_, fun a b c hab hbc => ?_⟩
  · have hMixed := Nat.le_trans
      (Nat.add_le_add (M.tau_sub x y hxy) (M.tau_sub y z hyz))
      (F.rev_triangle x y z hxy hyz)
    have hCoarse := C.rev_triangle (M.pi x) (M.pi y) (M.pi z)
      (M.forward_sound x y hxy) (M.forward_sound y z hyz)
    exact ⟨hMixed, hCoarse⟩
  · obtain ⟨x₁, y₁, hx₁, hy₁, hp₁, _⟩ := M.backward_lift a b hab
    obtain ⟨x₂, y₂, hx₂, hy₂, hp₂, _⟩ := M.backward_lift b c hbc
    exact ⟨⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hp₁, hp₂⟩, C.rev_triangle a b c hab hbc⟩

/-- Forward simulation of a fine process `PF` by a coarse process `PC` along `M.pi`. -/
def ForwardSim {F C : DiscreteLorentzianSpace} {AF AC : Type}
    (M : CausalRGMorphism F C) (PF : Process F.X AF) (PC : Process C.X AC) : Prop :=
  ∀ x a y, PF.step x a y → ∃ ac, PC.step (M.pi x) ac (M.pi y)

/-- Backward step-lifting of a coarse process `PC` into a fine process `PF` along `M.pi`. -/
def BackwardSim {F C : DiscreteLorentzianSpace} {AF AC : Type}
    (M : CausalRGMorphism F C) (PF : Process F.X AF) (PC : Process C.X AC) : Prop :=
  ∀ x ac b, PC.step (M.pi x) ac b → ∃ af y, M.pi y = b ∧ PF.step x af y

/-- **Causal RG Viability & `Gfp` Preservation (`causal_rg_preserves_gfp_viability`, `0` axioms):**
Under `M : CausalRGMorphism F C`:
(1) Forward simulation `ForwardSim M PF PC` pulls back every coarse viability kernel
    (`Becoming.Viability.Kernel PC guardC` / `Modal.Gfp`) to fine viability
    (`Becoming.Viability.Kernel PF guardF` / `Modal.Gfp`).
(2) Backward step-lifting `BackwardSim M PF PC` pushes forward fine viability to coarse
    viability (`Becoming.Viability.Kernel PC guardC` / `Modal.Gfp`) at `M.pi x`. -/
theorem causal_rg_preserves_gfp_viability {F C : DiscreteLorentzianSpace} {AF AC : Type}
    (M : CausalRGMorphism F C) (PF : Process F.X AF) (PC : Process C.X AC)
    (guardF : F.X → Prop) (guardC : C.X → Prop) :
    (ForwardSim M PF PC → (∀ x, guardC (M.pi x) → guardF x) →
      ∀ x, Gfp (guardBoxOp (procStepRel PC) guardC) (M.pi x) →
        Gfp (guardBoxOp (procStepRel PF) guardF) x ∧
        Becoming.Viability.Kernel PF guardF x) ∧
    (BackwardSim M PF PC → (∀ x, guardF x → guardC (M.pi x)) →
      ∀ x, Becoming.Viability.Kernel PF guardF x →
        Gfp (guardBoxOp (procStepRel PC) guardC) (M.pi x) ∧
        Becoming.Viability.Kernel PC guardC (M.pi x)) := by
  refine ⟨fun hFwd hGuard x hGfpC => ?_, fun hBwd hGuard x hKerF => ?_⟩
  · let K : F.X → Prop := fun u => Gfp (guardBoxOp (procStepRel PC) guardC) (M.pi u)
    have hPostC : PostFixed (guardBoxOp (procStepRel PC) guardC)
        (Gfp (guardBoxOp (procStepRel PC) guardC)) :=
      gfp_postfixed (guardBoxOp_mono (procStepRel PC) guardC)
    have hPostF : PostFixed (guardBoxOp (procStepRel PF) guardF) K := by
      intro u hu
      have hStepC := hPostC (M.pi u) hu
      refine ⟨hGuard u hStepC.1, fun v ⟨af, hPF⟩ => ?_⟩
      obtain ⟨ac, hPC⟩ := hFwd u af v hPF
      exact hStepC.2 (M.pi v) ⟨ac, hPC⟩
    have hGfpF : Gfp (guardBoxOp (procStepRel PF) guardF) x := gfp_greatest hPostF x hGfpC
    exact ⟨hGfpF, Becoming.Viability.kernel_iff_gfp.mpr hGfpF⟩
  · have hGfpF : Gfp (guardBoxOp (procStepRel PF) guardF) x :=
      Becoming.Viability.kernel_iff_gfp.mp hKerF
    have hPostF : PostFixed (guardBoxOp (procStepRel PF) guardF)
        (Gfp (guardBoxOp (procStepRel PF) guardF)) :=
      gfp_postfixed (guardBoxOp_mono (procStepRel PF) guardF)
    let KC : C.X → Prop := fun c => ∃ u, M.pi u = c ∧ Gfp (guardBoxOp (procStepRel PF) guardF) u
    have hPostC : PostFixed (guardBoxOp (procStepRel PC) guardC) KC := by
      intro c ⟨u, huPi, huGfp⟩
      have hStepF := hPostF u huGfp
      refine ⟨huPi ▸ hGuard u hStepF.1, fun b ⟨ac, hPC⟩ => ?_⟩
      obtain ⟨af, v, hvPi, hPF⟩ := hBwd u ac b (huPi ▸ hPC)
      exact ⟨v, hvPi, hStepF.2 v ⟨af, hPF⟩⟩
    have hGfpC : Gfp (guardBoxOp (procStepRel PC) guardC) (M.pi x) :=
      gfp_greatest hPostC (M.pi x) ⟨x, rfl, hGfpF⟩
    exact ⟨hGfpC, Becoming.Viability.kernel_iff_gfp.mpr hGfpC⟩

/-- Existence of a 4-element causal chain `a ≺ b ≺ c ≺ d` inside a `CausalPoset`. -/
def HasFourChain (C : CausalPoset) : Prop :=
  ∃ a b c d, C.prec a b ∧ C.prec b c ∧ C.prec c d

/-- Size-only coarse indistinguishability relation on `CausalPoset`. -/
def SizeOnlyAgree (C₁ C₂ : CausalPoset) : Prop :=
  C₁.size = C₂.size

theorem diamondGrid2D_hasFourChain (n : Nat) (hn : 2 ≤ n) :
    HasFourChain (diamondGrid2D (2 * n)) := by
  let m := 2 * n
  have hm4 : 4 ≤ m := Nat.mul_le_mul_left 2 hn
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 3) hm4
  have h1m : 1 < m := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) hm4
  have h2m : 2 < m := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) hm4
  have h3m : 3 < m := hm4
  let x0 := 0 * m + 0
  let x1 := 1 * m + 0
  let x2 := 2 * m + 0
  let x3 := 3 * m + 0
  have mkRel : ∀ u₁ u₂, u₁ < u₂ → u₂ < m → (diamondGrid2D m).prec (u₁ * m + 0) (u₂ * m + 0) := by
    intro u₁ u₂ hu₁₂ hu₂
    have hu₁ : u₁ < m := Nat.lt_trans hu₁₂ hu₂
    have hLt₁ : u₁ * m + 0 < m * m := grid_pair_lt hu₁ hmPos
    have hLt₂ : u₂ * m + 0 < m * m := grid_pair_lt hu₂ hmPos
    have hd₁ : (u₁ * m + 0) / m = u₁ := CoreHelpers.div_mul_add_rem hmPos hmPos u₁
    have hm₁ : (u₁ * m + 0) % m = 0 := grid_mod_mul_add hmPos hmPos
    have hd₂ : (u₂ * m + 0) / m = u₂ := CoreHelpers.div_mul_add_rem hmPos hmPos u₂
    have hm₂ : (u₂ * m + 0) % m = 0 := grid_mod_mul_add hmPos hmPos
    change (Nat.blt (u₁ * m + 0) (m * m) && Nat.blt (u₂ * m + 0) (m * m) &&
      Nat.ble ((u₁ * m + 0) / m) ((u₂ * m + 0) / m) &&
      Nat.ble ((u₁ * m + 0) % m) ((u₂ * m + 0) % m) &&
      (Nat.blt ((u₁ * m + 0) / m) ((u₂ * m + 0) / m) ||
       Nat.blt ((u₁ * m + 0) % m) ((u₂ * m + 0) % m))) = true
    rw [hd₁, hm₁, hd₂, hm₂, CoreHelpers.natBlt_true_iff.mpr hLt₁,
      CoreHelpers.natBlt_true_iff.mpr hLt₂,
      (CoreHelpers.natBle_true_iff u₁ u₂).mpr (Nat.le_of_lt hu₁₂),
      (CoreHelpers.natBle_true_iff 0 0).mpr (Nat.le_refl 0),
      CoreHelpers.natBlt_true_iff.mpr hu₁₂]
    rfl
  exact ⟨x0, x1, x2, x3,
    mkRel 0 1 (Nat.succ_pos 0) h1m,
    mkRel 1 2 (Nat.lt_succ_self 1) h2m,
    mkRel 2 3 (Nat.lt_succ_self 2) h3m⟩

/-- **Coarse-Graining KR Height & Area-Law Obstruction (`coarse_graining_kr_height_obstruction`, `0` axioms):**
For every `n ≥ 2`, `diamondGrid2D (2 * n)` and `krPoset (n * n)` have identical cardinality
`4 * n * n` (`SizeOnlyAgree`), yet `diamondGrid2D (2 * n)` satisfies both `HasFourChain` and
`AreaLawGuard 2` while `krPoset (n * n)` violates both. -/
theorem coarse_graining_kr_height_obstruction (n : Nat) (hn : 2 ≤ n)
    (cert : CausalPoset → Prop) (hClosed : Closed SizeOnlyAgree cert) :
    SizeOnlyAgree (diamondGrid2D (2 * n)) (krPoset (n * n)) ∧
    ¬ ((∀ C, HasFourChain C → cert C) ∧ (∀ C, cert C → HasFourChain C)) ∧
    ¬ ((∀ C, AreaLawGuard 2 C → cert C) ∧ (∀ C, cert C → AreaLawGuard 2 C)) ∧
    ¬ ∃ judge : Nat → Prop, ∀ C, judge C.size ↔ AreaLawGuard 2 C := by
  have hGap := kr_vs_manifold_action_gap n hn
  have hAgree : SizeOnlyAgree (diamondGrid2D (2 * n)) (krPoset (n * n)) := hGap.1.symm
  have hFourYes : HasFourChain (diamondGrid2D (2 * n)) := diamondGrid2D_hasFourChain n hn
  have hFourNo : ¬ HasFourChain (krPoset (n * n)) := fun ⟨a, b, c, d, h⟩ =>
    krPoset_height_le_three (n * n) a b c d h
  have hAreaYes : AreaLawGuard 2 (diamondGrid2D (2 * n)) := hGap.2.1
  have hAreaNo : ¬ AreaLawGuard 2 (krPoset (n * n)) := fun hLe =>
    Nat.not_lt_of_le hLe hGap.2.2
  have hRefFour := agree_refutes_closed_cert hAgree hFourYes hFourNo cert hClosed
  have hRefArea := agree_refutes_closed_cert hAgree hAreaYes hAreaNo cert hClosed
  have hNoJudge : ¬ ∃ judge : Nat → Prop, ∀ C, judge C.size ↔ AreaLawGuard 2 C := by
    intro ⟨judge, hJ⟩
    exact merged_refutes_judge (reads := fun w a => a ↔ w) (same := Iff)
      (fun _ _ _ h₁ h₂ => h₁.trans h₂.symm)
      (D := fun _ => True) (q := CausalPoset.size) (f := AreaLawGuard 2)
      trivial trivial hAgree (fun hIff => hAreaNo (hIff.mp hAreaYes))
      ⟨judge, fun C _ => (hJ C).symm⟩
  exact ⟨hAgree, hRefFour.2.2, hRefArea.2.2, hNoJudge⟩

/-- **Doubling-Scale Discrete Alexandrov Volume Sandwich (`alexandrov_doubling_volume_sandwich`, `0` axioms):**
For any scale-indexed Alexandrov volume sequence `vol : Nat → Nat` obeying a non-collapsing
growth floor `vol r + delta ≤ vol (r + 1)` and a local doubling upper bound
`vol (r + 1) ≤ D * vol r`, after `k` scale steps `vol k` is sandwiched between
`vol 0 + k * delta` and `D ^ k * vol 0`. -/
theorem alexandrov_doubling_volume_sandwich (vol : Nat → Nat) (delta D : Nat)
    (hNonCollapse : ∀ r, vol r + delta ≤ vol (r + 1))
    (hDoubling : ∀ r, vol (r + 1) ≤ D * vol r) :
    ∀ k : Nat, vol 0 + k * delta ≤ vol k ∧ vol k ≤ D ^ k * vol 0
  | 0 => ⟨Nat.le_of_eq (by rw [Nat.zero_mul, Nat.add_zero]), Nat.le_of_eq (by rw [Nat.pow_zero, Nat.one_mul])⟩
  | k + 1 => by
    obtain ⟨hLo, hHi⟩ := alexandrov_doubling_volume_sandwich vol delta D hNonCollapse hDoubling k
    have hLoStep : vol 0 + (k + 1) * delta ≤ vol (k + 1) := by
      calc vol 0 + (k + 1) * delta
          = vol 0 + (k * delta + delta) := by rw [Nat.succ_mul]
        _ = (vol 0 + k * delta) + delta := (Nat.add_assoc _ _ _).symm
        _ ≤ vol k + delta := Nat.add_le_add_right hLo delta
        _ ≤ vol (k + 1) := hNonCollapse k
    have hHiStep : vol (k + 1) ≤ D ^ (k + 1) * vol 0 := by
      calc vol (k + 1)
          ≤ D * vol k := hDoubling k
        _ ≤ D * (D ^ k * vol 0) := Nat.mul_le_mul_left D hHi
        _ = (D * D ^ k) * vol 0 := (mul_assoc_nat D (D ^ k) (vol 0)).symm
        _ = (D ^ k * D) * vol 0 := by rw [Nat.mul_comm D (D ^ k)]
        _ = D ^ (k + 1) * vol 0 := rfl
    exact ⟨hLoStep, hHiStep⟩

/-- Total fine-grained volume summed over a coarse Alexandrov interval witness list. -/
def rgFiberVolume {Y : Type} (fiberSize : Y → Nat) (coarseInterval : List Y) : Nat :=
  coarseInterval.foldr (fun w acc => fiberSize w + acc) 0

/-- **RG-Fiber Discrete Alexandrov Volume Sandwich (`rg_alexandrov_volume_sandwich`, `0` axioms):**
Whenever each coarse Alexandrov cell `w ∈ coarseInterval` has non-collapsing fine fiber
multiplicity `1 ≤ fiberSize w` and local doubling upper bound `fiberSize w ≤ D`, the lifted
fine Alexandrov volume obeys `coarseInterval.length ≤ rgFiberVolume fiberSize coarseInterval ≤ D * coarseInterval.length`. -/
theorem rg_alexandrov_volume_sandwich {Y : Type} (fiberSize : Y → Nat) (D : Nat) :
    ∀ coarseInterval : List Y,
      (∀ w, w ∈ coarseInterval → 1 ≤ fiberSize w ∧ fiberSize w ≤ D) →
      coarseInterval.length ≤ rgFiberVolume fiberSize coarseInterval ∧
      rgFiberVolume fiberSize coarseInterval ≤ D * coarseInterval.length
  | [], _ => ⟨Nat.le_refl 0, Nat.zero_le _⟩
  | w :: ws, hBounds => by
    have hw := hBounds w (.head ws)
    obtain ⟨hLo, hHi⟩ := rg_alexandrov_volume_sandwich fiberSize D ws
      fun v hv => hBounds v (.tail w hv)
    have hLo' : (w :: ws).length ≤ rgFiberVolume fiberSize (w :: ws) := by
      change ws.length + 1 ≤ fiberSize w + rgFiberVolume fiberSize ws
      rw [Nat.add_comm ws.length 1]
      exact Nat.add_le_add hw.1 hLo
    have hHi' : rgFiberVolume fiberSize (w :: ws) ≤ D * (w :: ws).length := by
      change fiberSize w + rgFiberVolume fiberSize ws ≤ D * (ws.length + 1)
      rw [CoreHelpers.mul_add_nat D ws.length 1, Nat.mul_one, Nat.add_comm (D * ws.length) D]
      exact Nat.add_le_add hw.2 hHi
    exact ⟨hLo', hHi'⟩

end DiscreteCausalSpacetime
