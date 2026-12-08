import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.Viability
import CFP9DiscreteGaugeGravity.DynamicCausalSets
import DiscreteCausalSpacetime.CausalOrderAndProperTime
import DiscreteCausalSpacetime.ContinuumPreGeometry

/-!
# Causal-Set KR Suppression, `P_2D_6` Link-Budget `FiberSplit`, and Manifold Non-Entailment (`DiscreteCausalSpacetime.CausalSetSuppressionAndFiberSplit`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.Kernel.Modal`,
`Becoming.FinitePrefixFirewall`, `Becoming.Viability`, `CFP9DiscreteGaugeGravity.DynamicCausalSets`,
`DiscreteCausalSpacetime.CausalOrderAndProperTime`, and `DiscreteCausalSpacetime.ContinuumPreGeometry`
without `Mathlib`, `Std`, `Lean`, `propext`, `Classical.choice`, `Quot.sound`, `sorry`, `admit`,
or `axiom`.

Formalizes three constructive causal-set emergence theorems aligned with `PGA4` (`Track 2A` & `2B`):
1. **Constructive `P_2D_6` `FiberSplit` (`sparseBipartitePoset` vs. `linearChainPoset`):**
   For every link count `k ≥ 2`, `sparseBipartitePoset k` and `linearChainPoset k` share the
   exact same cardinality `size = k + 1` and covering link count `linkCount = k` (`SizeAndLinkSummary`),
   yet `sparseBipartitePoset k` has height `≤ 2` and `intervalCount C (r + 1) = 0` (`N₁ = N₂ = 0`)
   whereas `linearChainPoset k` has `HasThreeChain` and `1 ≤ intervalCount C 1`. Via
   `Becoming.Kernel.Modal.fiberSplit_refutes_closed_cert` and `widening_refines_separates`, no
   link-budget-only certificate can detect interior causal intervals, and joining `N₁` separates them.
2. **Constructive Loomis–Carlip / Carlip–Surya KR Suppression (`loomis_carlip_kr_suppression_threshold`,
   `loomis_carlip_kr_vs_manifold_boltzmann_gap`):**
   Using `krPoset_link_count_quadratic` (`linkCount (krPoset m) = 4 * m * m`), proves in `2`-adic
   Boltzmann weights that once the link-penalty coupling beats the Kleitman–Rothschild `N² / 4`
   combinatorial entropy exponent (including sub-quadratic corrections), the KR sector weight is
   exponentially dominated by `2 ^ margin` and dominated relative to `diamondGrid2D (2 * n)`.
3. **Insufficiency Countermodels & Boundaries (`kr_suppression_does_not_entail_4d_manifold`,
   `验 ⊭`, `独 ⊭`):**
   Constructs `linearChainPoset (4 * n * n - 1)` (`HasFourChain` and `AreaLawGuard 2` matching
   `diamondGrid2D (2 * n)` at identical size `4 * n * n`, yet collapsing to 1D with
   `¬ HasSpacelikePair`) alongside `antichainPoset (4 * n * n)` (`linkCount = 0`), proving via
   `Becoming.Kernel.Modal.FiberSplit`, `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`,
   and `Becoming.Kernel.Modal.ParamIndep.cannot_entail` that KR suppression alone never certifies
   4D manifoldness (`验 ⊭`) and never entails `Becoming.Unrestricted` or normative targets (`独 ⊭`).

Limitations & failure walls (Rule 2): finite `Init`-only poset theorems never establish empirical
correspondence to physical quantum gravity or smooth 4D Lorentzian continuum emergence (`验 ⊭`),
and pure causal-set dynamics never entails normative choice (`独 ⊭`).
-/

namespace DiscreteCausalSpacetime

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open CFP9DiscreteGaugeGravity

/-! ## 1. Constructive `Nat` and `sumUpTo` Helpers (`0` axioms) -/

/-- Monotonicity of `2 ^ ·` in the exponent (`0` axioms). -/
theorem pow2_le_pow2 {a b : Nat} (hle : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  have hStep : ∀ k : Nat, 2 ^ a ≤ 2 ^ (a + k) := fun k => by
    induction k with
    | zero =>
      rw [Nat.add_zero]
      exact Nat.le_refl (2 ^ a)
    | succ k ih =>
      have hTwo : 2 ^ (a + k) ≤ 2 ^ (a + k) + 2 ^ (a + k) :=
        Nat.le_add_right (2 ^ (a + k)) (2 ^ (a + k))
      have hMul : 2 ^ (a + k) + 2 ^ (a + k) = 2 ^ (a + k) * 2 := by
        rw [← Naturals.two_mul (2 ^ (a + k)), Nat.mul_comm 2 (2 ^ (a + k))]
      have hNext : 2 ^ (a + k) ≤ 2 ^ (a + (k + 1)) := by
        change 2 ^ (a + k) ≤ 2 ^ (a + k) * 2
        exact hMul ▸ hTwo
      exact Nat.le_trans ih hNext
  have hEq : a + (b - a) = b := Naturals.add_sub_of_le hle
  exact hEq ▸ hStep (b - a)

/-- Any `1`-mask on `[0, n)` true at `a < n` and nowhere else sums to `1`. -/
theorem sumUpTo_unique_true (p : Nat → Bool) (a n : Nat)
    (ha : a < n) (hpa : p a = true) (hOnly : ∀ y, y < n → p y = true → y = a) :
    sumUpTo p (fun _ => 1) n = 1 :=
  Nat.le_antisymm (sumUpTo_le_one_of_unique p a n hOnly) (one_le_sumUpTo_of_witness p n ha hpa)

/-- Bounded existential search over `{0, ..., n - 1}` (`0` axioms). -/
def existsNatLt : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => existsNatLt n p || p n

theorem existsNatLt_true_iff (p : Nat → Bool) :
    ∀ n : Nat, existsNatLt n p = true ↔ ∃ i, i < n ∧ p i = true
  | 0 =>
    ⟨fun h => Bool.noConfusion h,
     fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1 => by
    have ih := existsNatLt_true_iff p n
    refine ⟨fun h => ?_, fun ⟨i, hi, hpi⟩ => ?_⟩
    · change (existsNatLt n p || p n) = true at h
      cases ListTests.or_true_iff.mp h with
      | inl hPrev =>
        obtain ⟨i, hi, hpi⟩ := ih.mp hPrev
        exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩
      | inr hLast =>
        exact ⟨n, Nat.lt_succ_self n, hLast⟩
    · change (existsNatLt n p || p n) = true
      cases Nat.lt_or_ge i n with
      | inl hlt =>
        have hPrev : existsNatLt n p = true := ih.mpr ⟨i, hlt, hpi⟩
        rw [hPrev]
        rfl
      | inr hge =>
        have hEq : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
        have hpn : p n = true := hEq ▸ hpi
        rw [hpn, CoreHelpers.bool_or_true_right]

/-! ## 2. `P_2D_6` Sparse-Bipartite Witness vs. Linear Chain (`0` axioms) -/

/-- Causal relation for `sparseBipartitePoset k`: `0 ≺ y` for `1 ≤ y ≤ k`, zero higher intervals. -/
def sparseBipartiteRel (k x y : Nat) : Bool :=
  Nat.beq x 0 && Nat.blt 0 y && Nat.blt y (k + 1)

/-- **Height-2 Sparse-Bipartite Witness (`sparseBipartitePoset k`):**
Size `k + 1` with `k` covering links `0 ≺ 1, ..., 0 ≺ k` and zero intermediate intervals. -/
def sparseBipartitePoset (k : Nat) : CausalPoset where
  size := k + 1
  rel := sparseBipartiteRel k
  bounded := by
    intro x y h
    change (Nat.beq x 0 && Nat.blt 0 y && Nat.blt y (k + 1)) = true at h
    have h12 : (Nat.beq x 0 && Nat.blt 0 y) = true := ListTests.and_left h
    have hx0 : x = 0 := CoreHelpers.natBeq_true_iff.mp (ListTests.and_left h12)
    have hyLt : y < k + 1 := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right h)
    exact ⟨hx0 ▸ Nat.succ_pos k, hyLt⟩
  irrefl := by
    intro x _
    change (Nat.beq x 0 && Nat.blt 0 x && Nat.blt x (k + 1)) = false
    cases hx : Nat.beq x 0 with
    | false => rfl
    | true =>
      have hx0 : x = 0 := CoreHelpers.natBeq_true_iff.mp hx
      rw [hx0]
      rfl
  trans := by
    intro x y z _ _ _ hxy hyz
    change (Nat.beq x 0 && Nat.blt 0 y && Nat.blt y (k + 1)) = true at hxy
    change (Nat.beq y 0 && Nat.blt 0 z && Nat.blt z (k + 1)) = true at hyz
    have hyPos : 0 < y := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right (ListTests.and_left hxy))
    have hyZero : y = 0 := CoreHelpers.natBeq_true_iff.mp (ListTests.and_left (ListTests.and_left hyz))
    rw [hyZero] at hyPos
    exact absurd hyPos (Nat.lt_irrefl 0)

/-- Existence of a 3-element causal chain `a ≺ b ≺ c`. -/
def HasThreeChain (C : CausalPoset) : Prop :=
  ∃ a b c, C.prec a b ∧ C.prec b c

/-- `sparseBipartitePoset k` has height at most `2`: no 3-element causal chain exists. -/
theorem sparseBipartitePoset_height_le_two (k : Nat) :
    ¬ HasThreeChain (sparseBipartitePoset k) := by
  intro ⟨a, b, c, hab, hbc⟩
  change (Nat.beq a 0 && Nat.blt 0 b && Nat.blt b (k + 1)) = true at hab
  change (Nat.beq b 0 && Nat.blt 0 c && Nat.blt c (k + 1)) = true at hbc
  have hbPos : 0 < b := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right (ListTests.and_left hab))
  have hbZero : b = 0 := CoreHelpers.natBeq_true_iff.mp (ListTests.and_left (ListTests.and_left hbc))
  rw [hbZero] at hbPos
  exact absurd hbPos (Nat.lt_irrefl 0)

/-- Every Alexandrov interval inside `sparseBipartitePoset k` is empty (`|A(x, y)| = 0`). -/
theorem sparseBipartitePoset_alexandrov_zero (k x y : Nat) :
    alexandrovIntervalCard (sparseBipartitePoset k) x y = 0 := by
  apply sumUpTo_zero_of_false
  intro z _
  cases hxz : (sparseBipartitePoset k).rel x z with
  | false =>
    change ((sparseBipartitePoset k).rel x z && (sparseBipartitePoset k).rel z y) = false
    rw [hxz]
    rfl
  | true =>
    cases hzy : (sparseBipartitePoset k).rel z y with
    | false =>
      change ((sparseBipartitePoset k).rel x z && (sparseBipartitePoset k).rel z y) = false
      rw [hzy, Bool.and_false]
    | true =>
      exact False.elim (sparseBipartitePoset_height_le_two k ⟨x, z, y, hxz, hzy⟩)

/-- Every higher Alexandrov interval count `N_{r+1}` vanishes on `sparseBipartitePoset k`. -/
theorem sparseBipartitePoset_interval_pos_zero (k r : Nat) :
    intervalCount (sparseBipartitePoset k) (r + 1) = 0 := by
  apply sumUpTo_const_zero
  intro x _
  apply sumUpTo_zero_of_false
  intro y _
  have hCard : alexandrovIntervalCard (sparseBipartitePoset k) x y = 0 :=
    sparseBipartitePoset_alexandrov_zero k x y
  have hBeqFalse : Nat.beq (alexandrovIntervalCard (sparseBipartitePoset k) x y) (r + 1) = false := by
    rw [hCard]
    rfl
  change ((sparseBipartitePoset k).rel x y &&
    Nat.beq (alexandrovIntervalCard (sparseBipartitePoset k) x y) (r + 1)) = false
  rw [hBeqFalse, Bool.and_false]

/-- Total covering link count of `sparseBipartitePoset k` equals `k`. -/
theorem sparseBipartitePoset_linkCount (k : Nat) :
    linkCount (sparseBipartitePoset k) = k := by
  have h1le : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  let p0 : Nat → Bool := fun y =>
    (sparseBipartitePoset k).rel 0 y &&
      Nat.beq (alexandrovIntervalCard (sparseBipartitePoset k) 0 y) 0
  have hZeroFor0 : p0 0 = false := by
    change (Nat.beq 0 0 && Nat.blt 0 0 && Nat.blt 0 (k + 1) &&
      Nat.beq (alexandrovIntervalCard (sparseBipartitePoset k) 0 0) 0) = false
    rfl
  have hPosFor0 : ∀ i, i < k → p0 (1 + i) = true := by
    intro i hi
    have hLt : 1 + i < k + 1 := Nat.add_comm 1 i ▸ Nat.succ_lt_succ hi
    have hPos : 0 < 1 + i := Nat.add_comm 1 i ▸ Nat.succ_pos i
    have hRel : (sparseBipartitePoset k).rel 0 (1 + i) = true := by
      change (Nat.beq 0 0 && Nat.blt 0 (1 + i) && Nat.blt (1 + i) (k + 1)) = true
      rw [CoreHelpers.natBlt_true_iff.mpr hPos, CoreHelpers.natBlt_true_iff.mpr hLt]
      rfl
    have hCard : alexandrovIntervalCard (sparseBipartitePoset k) 0 (1 + i) = 0 :=
      sparseBipartitePoset_alexandrov_zero k 0 (1 + i)
    change ((sparseBipartitePoset k).rel 0 (1 + i) &&
      Nat.beq (alexandrovIntervalCard (sparseBipartitePoset k) 0 (1 + i)) 0) = true
    rw [hRel, hCard]
    rfl
  have hFor0 : intervalCountForX (sparseBipartitePoset k) 0 0 = k := by
    change sumUpTo p0 (fun _ => 1) (k + 1) = k
    rw [sumUpTo_split p0 (fun _ => 1) 1 (k + 1) h1le]
    have hHead : sumUpTo p0 (fun _ => 1) 1 = 0 := by
      apply sumUpTo_zero_of_false
      intro y hy
      have hy0 : y = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hy) (Nat.zero_le y)
      exact hy0 ▸ hZeroFor0
    have hSub : k + 1 - 1 = k := Naturals.add_sub_cancel k 1
    have hTail : sumUpTo (fun i => p0 (1 + i)) (fun _ => 1) (k + 1 - 1) = k := by
      rw [hSub]
      have hCongr := sumUpTo_mask_congr (fun i => p0 (1 + i)) (fun _ => true) k hPosFor0
      rw [hCongr, sumUpTo_const_true 1 k, Nat.mul_one]
    rw [hHead, Nat.zero_add, hTail]
  have hForSucc : ∀ i : Nat, intervalCountForX (sparseBipartitePoset k) 0 (1 + i) = 0 := by
    intro i
    apply sumUpTo_zero_of_false
    intro y _
    have hBeqFalse : Nat.beq (1 + i) 0 = false := by
      rw [Nat.add_comm 1 i]
      rfl
    have hRelFalse : (sparseBipartitePoset k).rel (1 + i) y = false := by
      change (Nat.beq (1 + i) 0 && Nat.blt 0 y && Nat.blt y (k + 1)) = false
      rw [hBeqFalse]
      rfl
    change ((sparseBipartitePoset k).rel (1 + i) y &&
      Nat.beq (alexandrovIntervalCard (sparseBipartitePoset k) (1 + i) y) 0) = false
    rw [hRelFalse]
    rfl
  change sumUpTo (fun _ => true) (intervalCountForX (sparseBipartitePoset k) 0) (k + 1) = k
  rw [sumUpTo_split (fun _ => true) (intervalCountForX (sparseBipartitePoset k) 0) 1 (k + 1) h1le]
  have hHeadSum : sumUpTo (fun _ => true) (intervalCountForX (sparseBipartitePoset k) 0) 1 = k := by
    change 0 + intervalCountForX (sparseBipartitePoset k) 0 0 = k
    rw [Nat.zero_add, hFor0]
  have hTailSum :
      sumUpTo (fun _ => true) (fun i => intervalCountForX (sparseBipartitePoset k) 0 (1 + i))
        (k + 1 - 1) = 0 := by
    apply sumUpTo_const_zero
    intro i _
    exact hForSucc i
  rw [hHeadSum, hTailSum, Nat.add_zero]

/-- Causal relation for `linearChainPoset k`: total chain `0 ≺ 1 ≺ ... ≺ k`. -/
def linearChainRel (k x y : Nat) : Bool :=
  Nat.blt x y && Nat.blt y (k + 1)

/-- **1D Total Chain Causal Poset (`linearChainPoset k`):**
Size `k + 1` with total strict order `x ≺ y ↔ x < y ≤ k` and `linkCount = k`. -/
def linearChainPoset (k : Nat) : CausalPoset where
  size := k + 1
  rel := linearChainRel k
  bounded := by
    intro x y h
    change (Nat.blt x y && Nat.blt y (k + 1)) = true at h
    have hxy : x < y := CoreHelpers.natBlt_true_iff.mp (ListTests.and_left h)
    have hy : y < k + 1 := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right h)
    exact ⟨Nat.lt_trans hxy hy, hy⟩
  irrefl := by
    intro x _
    change (Nat.blt x x && Nat.blt x (k + 1)) = false
    rw [CoreHelpers.natBlt_false_iff.mpr (Nat.le_refl x)]
    rfl
  trans := by
    intro x y z _ _ _ hxy hyz
    change (Nat.blt x y && Nat.blt y (k + 1)) = true at hxy
    change (Nat.blt y z && Nat.blt z (k + 1)) = true at hyz
    have hxLtY : x < y := CoreHelpers.natBlt_true_iff.mp (ListTests.and_left hxy)
    have hyLtZ : y < z := CoreHelpers.natBlt_true_iff.mp (ListTests.and_left hyz)
    have hz : z < k + 1 := CoreHelpers.natBlt_true_iff.mp (ListTests.and_right hyz)
    change (Nat.blt x z && Nat.blt z (k + 1)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr (Nat.lt_trans hxLtY hyLtZ), CoreHelpers.natBlt_true_iff.mpr hz]
    rfl

theorem linearChainPoset_alexandrov_adj (k x : Nat) :
    alexandrovIntervalCard (linearChainPoset k) x (x + 1) = 0 := by
  apply sumUpTo_zero_of_false
  intro z _
  cases hxz : (linearChainPoset k).rel x z with
  | false =>
    change ((linearChainPoset k).rel x z && (linearChainPoset k).rel z (x + 1)) = false
    rw [hxz]
    rfl
  | true =>
    cases hzy : (linearChainPoset k).rel z (x + 1) with
    | false =>
      change ((linearChainPoset k).rel x z && (linearChainPoset k).rel z (x + 1)) = false
      rw [hzy, Bool.and_false]
    | true =>
      have h1 : x < z := CoreHelpers.natBlt_true_iff.mp (ListTests.and_left hxz)
      have h2 : z < x + 1 := CoreHelpers.natBlt_true_iff.mp (ListTests.and_left hzy)
      have hLe : z ≤ x := Nat.le_of_lt_succ h2
      exact False.elim (Nat.lt_irrefl x (Nat.lt_of_lt_of_le h1 hLe))

theorem linearChainPoset_alexandrov_nonadj (k x y : Nat) (hy : y < k + 1) (hStep : x + 1 < y) :
    1 ≤ alexandrovIntervalCard (linearChainPoset k) x y := by
  have hzLt : x + 1 < k + 1 := Nat.lt_trans hStep hy
  have hxz : (linearChainPoset k).rel x (x + 1) = true := by
    change (Nat.blt x (x + 1) && Nat.blt (x + 1) (k + 1)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr (Nat.lt_succ_self x), CoreHelpers.natBlt_true_iff.mpr hzLt]
    rfl
  have hzy : (linearChainPoset k).rel (x + 1) y = true := by
    change (Nat.blt (x + 1) y && Nat.blt y (k + 1)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr hStep, CoreHelpers.natBlt_true_iff.mpr hy]
    rfl
  have hMem : alexandrovIntervalBool (linearChainPoset k) x y (x + 1) = true := by
    change ((linearChainPoset k).rel x (x + 1) && (linearChainPoset k).rel (x + 1) y) = true
    rw [hxz, hzy]
    rfl
  exact one_le_sumUpTo_of_witness (alexandrovIntervalBool (linearChainPoset k) x y) (k + 1) hzLt hMem

theorem linearChainPoset_link_for_x (k x : Nat) (hx : x < k) :
    intervalCountForX (linearChainPoset k) 0 x = 1 := by
  let p : Nat → Bool := fun y =>
    (linearChainPoset k).rel x y && Nat.beq (alexandrovIntervalCard (linearChainPoset k) x y) 0
  have hxSucc : x + 1 < k + 1 := Nat.succ_lt_succ hx
  have hpa : p (x + 1) = true := by
    have hRel : (linearChainPoset k).rel x (x + 1) = true := by
      change (Nat.blt x (x + 1) && Nat.blt (x + 1) (k + 1)) = true
      rw [CoreHelpers.natBlt_true_iff.mpr (Nat.lt_succ_self x), CoreHelpers.natBlt_true_iff.mpr hxSucc]
      rfl
    have hCard : alexandrovIntervalCard (linearChainPoset k) x (x + 1) = 0 :=
      linearChainPoset_alexandrov_adj k x
    change ((linearChainPoset k).rel x (x + 1) &&
      Nat.beq (alexandrovIntervalCard (linearChainPoset k) x (x + 1)) 0) = true
    rw [hRel, hCard]
    rfl
  have hOnly : ∀ y, y < k + 1 → p y = true → y = x + 1 := by
    intro y hy hpy
    change ((linearChainPoset k).rel x y &&
      Nat.beq (alexandrovIntervalCard (linearChainPoset k) x y) 0) = true at hpy
    have hRel : (linearChainPoset k).rel x y = true := ListTests.and_left hpy
    have hxy : x < y := CoreHelpers.natBlt_true_iff.mp (ListTests.and_left hRel)
    have hCard0 : alexandrovIntervalCard (linearChainPoset k) x y = 0 :=
      CoreHelpers.natBeq_true_iff.mp (ListTests.and_right hpy)
    cases Nat.lt_or_ge (x + 1) y with
    | inl hGt =>
      have hGe1 := linearChainPoset_alexandrov_nonadj k x y hy hGt
      rw [hCard0] at hGe1
      exact absurd hGe1 (Nat.not_lt_zero 0)
    | inr hLe =>
      exact Nat.le_antisymm hLe hxy
  exact sumUpTo_unique_true p (x + 1) (k + 1) hxSucc hpa hOnly

theorem linearChainPoset_link_for_top (k : Nat) :
    intervalCountForX (linearChainPoset k) 0 k = 0 := by
  apply sumUpTo_zero_of_false
  intro y hy
  have hBltFalse : Nat.blt k y = false := CoreHelpers.natBlt_false_iff.mpr (Nat.le_of_lt_succ hy)
  have hRelFalse : (linearChainPoset k).rel k y = false := by
    change (Nat.blt k y && Nat.blt y (k + 1)) = false
    rw [hBltFalse]
    rfl
  change ((linearChainPoset k).rel k y &&
    Nat.beq (alexandrovIntervalCard (linearChainPoset k) k y) 0) = false
  rw [hRelFalse]
  rfl

/-- Total covering link count of `linearChainPoset k` equals `k`. -/
theorem linearChainPoset_linkCount (k : Nat) :
    linkCount (linearChainPoset k) = k := by
  have hkLe : k ≤ k + 1 := Nat.le_succ k
  change sumUpTo (fun _ => true) (intervalCountForX (linearChainPoset k) 0) (k + 1) = k
  rw [sumUpTo_split (fun _ => true) (intervalCountForX (linearChainPoset k) 0) k (k + 1) hkLe]
  have hBody : sumUpTo (fun _ => true) (intervalCountForX (linearChainPoset k) 0) k = k := by
    have hEq := sumUpTo_congr (fun _ => true) (fun _ => true)
      (intervalCountForX (linearChainPoset k) 0) (fun _ => 1) k
      fun x hx => ⟨rfl, fun _ => linearChainPoset_link_for_x k x hx⟩
    rw [hEq, sumUpTo_const_true 1 k, Nat.mul_one]
  have hTail :
      sumUpTo (fun _ => true) (fun i => intervalCountForX (linearChainPoset k) 0 (k + i))
        (k + 1 - k) = 0 := by
    apply sumUpTo_const_zero
    intro i hi
    have hSub : k + 1 - k = 1 := Naturals.add_sub_cancel_left k 1
    rw [hSub] at hi
    have hi0 : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le i)
    rw [hi0, Nat.add_zero]
    exact linearChainPoset_link_for_top k
  rw [hBody, hTail, Nat.add_zero]

/-- For `k ≥ 2`, `linearChainPoset k` has a `3`-chain `(0 ≺ 1 ≺ 2)` and `1 ≤ intervalCount C 1`. -/
theorem linearChainPoset_interval1_and_three_chain (k : Nat) (hk : 2 ≤ k) :
    HasThreeChain (linearChainPoset k) ∧ 1 ≤ intervalCount (linearChainPoset k) 1 := by
  have hk1 : 2 < k + 1 := Nat.lt_succ_of_le hk
  have h1k : 1 < k + 1 := Nat.lt_trans (Nat.lt_succ_self 1) hk1
  have h01 : (linearChainPoset k).prec 0 1 := by
    change (Nat.blt 0 1 && Nat.blt 1 (k + 1)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr h1k]
    rfl
  have h12 : (linearChainPoset k).prec 1 2 := by
    change (Nat.blt 1 2 && Nat.blt 2 (k + 1)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr hk1]
    rfl
  have h02 : (linearChainPoset k).prec 0 2 := by
    change (Nat.blt 0 2 && Nat.blt 2 (k + 1)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr hk1]
    rfl
  have hCard02 : alexandrovIntervalCard (linearChainPoset k) 0 2 = 1 := by
    apply sumUpTo_unique_true (alexandrovIntervalBool (linearChainPoset k) 0 2) 1 (k + 1) h1k
    · change ((linearChainPoset k).rel 0 1 && (linearChainPoset k).rel 1 2) = true
      rw [h01, h12]
      rfl
    · intro z _ hz
      change ((linearChainPoset k).rel 0 z && (linearChainPoset k).rel z 2) = true at hz
      have h0z : 0 < z := CoreHelpers.natBlt_true_iff.mp (ListTests.and_left (ListTests.and_left hz))
      have hz2 : z < 2 := CoreHelpers.natBlt_true_iff.mp (ListTests.and_left (ListTests.and_right hz))
      exact Nat.le_antisymm (Nat.le_of_lt_succ hz2) h0z
  have hFor0 : 1 ≤ intervalCountForX (linearChainPoset k) 1 0 := by
    apply one_le_sumUpTo_of_witness
      (fun y => (linearChainPoset k).rel 0 y &&
        Nat.beq (alexandrovIntervalCard (linearChainPoset k) 0 y) 1) (k + 1) hk1
    change ((linearChainPoset k).rel 0 2 &&
      Nat.beq (alexandrovIntervalCard (linearChainPoset k) 0 2) 1) = true
    rw [h02, hCard02]
    rfl
  have hInt1 : 1 ≤ intervalCount (linearChainPoset k) 1 := by
    have hSplit := sumUpTo_split (fun _ => true) (intervalCountForX (linearChainPoset k) 1)
      1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have h1Eq : sumUpTo (fun _ => true) (intervalCountForX (linearChainPoset k) 1) 1 =
        intervalCountForX (linearChainPoset k) 1 0 := by
      change 0 + intervalCountForX (linearChainPoset k) 1 0 = intervalCountForX (linearChainPoset k) 1 0
      exact Nat.zero_add _
    calc 1 ≤ intervalCountForX (linearChainPoset k) 1 0 := hFor0
      _ = sumUpTo (fun _ => true) (intervalCountForX (linearChainPoset k) 1) 1 := h1Eq.symm
      _ ≤ sumUpTo (fun _ => true) (intervalCountForX (linearChainPoset k) 1) (k + 1) := by
        change sumUpTo (fun _ => true) (intervalCountForX (linearChainPoset k) 1) 1 ≤
          sumUpTo (fun _ => true) (intervalCountForX (linearChainPoset k) 1) (k + 1)
        rw [hSplit]
        exact Nat.le_add_right _ _
  exact ⟨⟨0, 1, 2, h01, h12⟩, hInt1⟩

/-- Coarse `(size, linkCount)` projection modeling pure link-budget causal-set constraints (`P_2D_6`). -/
def SizeAndLinkSummary (C : CausalPoset) : Nat × Nat :=
  (C.size, linkCount C)

/-- Equivalence relation of identical `(size, linkCount)` summary. -/
def SizeAndLinkAgree (C₁ C₂ : CausalPoset) : Prop :=
  SizeAndLinkSummary C₁ = SizeAndLinkSummary C₂

/-- Widened summary joining `N₁(C) = intervalCount C 1`. -/
def SizeLinkAndN1Summary (C : CausalPoset) : Nat × Nat × Nat :=
  (C.size, linkCount C, intervalCount C 1)

/-- Predicate asserting at least one length-3 interval (`N₁(C) ≥ 1`). -/
def HasN1Interval (C : CausalPoset) : Prop :=
  1 ≤ intervalCount C 1

/-- **Constructive `P_2D_6` `FiberSplit` Witness (`p2d6_link_budget_fiber_split`, `0` axioms):**
For every `k ≥ 2`, `SizeAndLinkSummary` merges `linearChainPoset k` and `sparseBipartitePoset k`
(`size = k + 1`, `linkCount = k`) while splitting both `HasThreeChain` and `HasN1Interval`. -/
theorem p2d6_link_budget_fiber_split (k : Nat) (hk : 2 ≤ k) :
    FiberSplit SizeAndLinkSummary HasThreeChain ∧
    FiberSplit SizeAndLinkSummary HasN1Interval := by
  have hSame : SizeAndLinkSummary (linearChainPoset k) = SizeAndLinkSummary (sparseBipartitePoset k) := by
    change (k + 1, linkCount (linearChainPoset k)) = (k + 1, linkCount (sparseBipartitePoset k))
    rw [linearChainPoset_linkCount k, sparseBipartitePoset_linkCount k]
  obtain ⟨hChain, hN1⟩ := linearChainPoset_interval1_and_three_chain k hk
  have hNoChain : ¬ HasThreeChain (sparseBipartitePoset k) := sparseBipartitePoset_height_le_two k
  have hNoN1 : ¬ HasN1Interval (sparseBipartitePoset k) := fun hGe => by
    change 1 ≤ intervalCount (sparseBipartitePoset k) 1 at hGe
    rw [sparseBipartitePoset_interval_pos_zero k 0] at hGe
    exact Nat.not_lt_zero 0 hGe
  exact ⟨⟨linearChainPoset k, sparseBipartitePoset k, hSame, hChain, hNoChain⟩,
         ⟨linearChainPoset k, sparseBipartitePoset k, hSame, hN1, hNoN1⟩⟩

/-- **Link-Budget Certification Impossibility (`p2d6_link_budget_cannot_certify`, `0` axioms):**
Via `Becoming.Kernel.Modal.fiberSplit_refutes_closed_cert` and `fiberSplit_refutes_reads_off`,
no `(size, linkCount)`-closed certificate or summary decoder captures `HasThreeChain` or `HasN1Interval`. -/
theorem p2d6_link_budget_cannot_certify (k : Nat) (hk : 2 ≤ k)
    (cert : CausalPoset → Prop) (hClosed : Closed SizeAndLinkAgree cert) :
    ¬ ((∀ C, HasThreeChain C → cert C) ∧ (∀ C, cert C → HasThreeChain C)) ∧
    ¬ ((∀ C, HasN1Interval C → cert C) ∧ (∀ C, cert C → HasN1Interval C)) ∧
    ¬ ∃ judge : Nat × Nat → Prop, ∀ C, HasN1Interval C ↔ judge (SizeAndLinkSummary C) := by
  obtain ⟨hSplitChain, hSplitN1⟩ := p2d6_link_budget_fiber_split k hk
  exact ⟨fiberSplit_refutes_closed_cert hSplitChain cert hClosed,
         fiberSplit_refutes_closed_cert hSplitN1 cert hClosed,
         fiberSplit_refutes_reads_off hSplitN1⟩

/-- **Widening by `N₁` Resolves `P_2D_6` (`p2d6_interval_widening_resolves`, `0` axioms):**
Adding `intervalCount C 1` strictly refines `SizeAndLinkAgree` (`widening_refines_separates`),
admitting an exact closed certificate for `HasN1Interval` and separating `linearChainPoset k`
from `sparseBipartitePoset k`. -/
theorem p2d6_interval_widening_resolves (k : Nat) (hk : 2 ≤ k) :
    (∀ cert : CausalPoset → Prop, Closed SizeAndLinkAgree cert →
      Closed (fun C₁ C₂ => SizeLinkAndN1Summary C₁ = SizeLinkAndN1Summary C₂) cert) ∧
    (¬ ∃ cert : CausalPoset → Prop, Closed SizeAndLinkAgree cert ∧ ∀ C, cert C ↔ HasN1Interval C) ∧
    SizeLinkAndN1Summary (linearChainPoset k) ≠ SizeLinkAndN1Summary (sparseBipartitePoset k) := by
  have hSame : SizeAndLinkSummary (linearChainPoset k) = SizeAndLinkSummary (sparseBipartitePoset k) := by
    change (k + 1, linkCount (linearChainPoset k)) = (k + 1, linkCount (sparseBipartitePoset k))
    rw [linearChainPoset_linkCount k, sparseBipartitePoset_linkCount k]
  obtain ⟨_, hN1⟩ := linearChainPoset_interval1_and_three_chain k hk
  have hNoN1 : ¬ HasN1Interval (sparseBipartitePoset k) := fun hGe => by
    change 1 ≤ intervalCount (sparseBipartitePoset k) 1 at hGe
    rw [sparseBipartitePoset_interval_pos_zero k 0] at hGe
    exact Nat.not_lt_zero 0 hGe
  have hExact : ∃ cert : CausalPoset → Prop,
      Closed (fun C₁ C₂ => SizeLinkAndN1Summary C₁ = SizeLinkAndN1Summary C₂) cert ∧
      ∀ C, cert C ↔ HasN1Interval C :=
    ⟨HasN1Interval,
     fun C₁ hC C₂ hEq => by
       have hN1Eq : intervalCount C₁ 1 = intervalCount C₂ 1 :=
         congrArg (fun (t : Nat × Nat × Nat) => t.2.2) hEq
       change 1 ≤ intervalCount C₂ 1
       rw [← hN1Eq]
       exact hC,
     fun _ => Iff.rfl⟩
  have hSep := widening_refines_separates
    (AgreeCoarse := SizeAndLinkAgree)
    (AgreeWide := fun C₁ C₂ => SizeLinkAndN1Summary C₁ = SizeLinkAndN1Summary C₂)
    (PropU := HasN1Interval)
    (fun _ _ hEq => congrArg (fun (t : Nat × Nat × Nat) => (t.1, t.2.1)) hEq)
    hSame hN1 hNoN1 hExact
  exact ⟨hSep.1, hSep.2.1, hSep.2.2.1⟩

/-! ## 3. Constructive Loomis–Carlip / Carlip–Surya KR Suppression Inequality (`0` axioms) -/

/-- Integer Loomis–Carlip link penalty `I_link(C) = betaMult * linkCount C`. -/
def loomisCarlipLinkAction (betaMult : Nat) (C : CausalPoset) : Nat :=
  betaMult * linkCount C

/-- Kleitman–Rothschild combinatorial entropy bit-exponent on `4 * m` elements:
`(4 * m)^2 / 4 + subLinearBits = 4 * m * m + subLinearBits`. -/
def krEntropyBits (m subLinearBits : Nat) : Nat :=
  4 * m * m + subLinearBits

/-- **Loomis–Carlip KR Suppression Threshold (`loomis_carlip_kr_suppression_threshold`, `0` axioms):**
In `2`-adic Boltzmann weights (`2 ^ (-action)`), whenever `betaMult * (4 * m * m)` beats the
Kleitman–Rothschild entropy exponent `4 * m * m + subLinearBits` by `margin` (in particular at the
critical coupling `betaMult = 2` once `subLinearBits + margin ≤ 4 * m * m`), the KR sector weight
`2 ^ (krEntropyBits m subLinearBits)` is strictly suppressed by factor `2 ^ margin` under
`2 ^ (loomisCarlipLinkAction betaMult (krPoset m))`. -/
theorem loomis_carlip_kr_suppression_threshold
    (m subLinearBits betaMult margin : Nat)
    (hThresh : 4 * m * m + subLinearBits + margin ≤ betaMult * (4 * m * m)) :
    2 ^ (krEntropyBits m subLinearBits) * 2 ^ margin ≤
      2 ^ (loomisCarlipLinkAction betaMult (krPoset m)) := by
  have hAct : loomisCarlipLinkAction betaMult (krPoset m) = betaMult * (4 * m * m) := by
    unfold loomisCarlipLinkAction
    rw [krPoset_link_count_quadratic m]
  have hPow : 2 ^ (krEntropyBits m subLinearBits) * 2 ^ margin =
      2 ^ (4 * m * m + subLinearBits + margin) := by
    unfold krEntropyBits
    exact (Naturals.pow_add 2 (4 * m * m + subLinearBits) margin).symm
  rw [hPow, hAct]
  exact pow2_le_pow2 hThresh

/-- Concrete `betaMult = 2` Loomis–Carlip specialization: for `subLinearBits + margin ≤ 4 * m * m`,
coupling `betaMult = 2` suppresses the `2 ^ (4 * m * m + subLinearBits)` KR combinatorial factor
by at least `2 ^ margin`. -/
theorem loomis_carlip_kr_suppression_at_two
    (m subLinearBits margin : Nat)
    (hMargin : subLinearBits + margin ≤ 4 * m * m) :
    2 ^ (krEntropyBits m subLinearBits) * 2 ^ margin ≤
      2 ^ (loomisCarlipLinkAction 2 (krPoset m)) := by
  apply loomis_carlip_kr_suppression_threshold m subLinearBits 2 margin
  have hTwo : 2 * (4 * m * m) = 4 * m * m + 4 * m * m := Naturals.two_mul (4 * m * m)
  rw [hTwo, Nat.add_assoc]
  exact Nat.add_le_add_left hMargin (4 * m * m)

/-- **KR vs. 2D Diamond Manifold Boltzmann Suppression (`loomis_carlip_kr_vs_manifold_boltzmann_gap`, `0` axioms):**
Combining `kr_vs_manifold_action_gap` (`linkCount (diamondGrid2D (2 * n)) ≤ 8 * n * n` while
`linkCount (krPoset (n * n)) = 4 * (n * n) * (n * n)`), when
`subLinearBits + betaMult * (8 * n * n) + margin ≤ (betaMult - 1) * (4 * (n * n) * (n * n))` with
`1 ≤ betaMult`, the full entropy-weighted KR Boltzmann contribution is at least `2 ^ margin`
smaller than the `diamondGrid2D (2 * n)` manifold Boltzmann weight. -/
theorem loomis_carlip_kr_vs_manifold_boltzmann_gap
    (n betaMult subLinearBits margin : Nat)
    (hBeta : 1 ≤ betaMult)
    (hBound : subLinearBits + betaMult * (8 * n * n) + margin ≤
      (betaMult - 1) * (4 * (n * n) * (n * n))) :
    2 ^ (krEntropyBits (n * n) subLinearBits) *
      2 ^ (loomisCarlipLinkAction betaMult (diamondGrid2D (2 * n))) * 2 ^ margin ≤
      2 ^ (loomisCarlipLinkAction betaMult (krPoset (n * n))) := by
  have hGridSize : (diamondGrid2D (2 * n)).size = 4 * n * n := by
    change (2 * n) * (2 * n) = 4 * n * n
    calc (2 * n) * (2 * n) = 2 * (n * (2 * n)) := mul_assoc_nat 2 n (2 * n)
      _ = 2 * (2 * (n * n)) := by rw [mul_turn n 2 n]
      _ = (2 * 2) * (n * n) := (mul_assoc_nat 2 2 (n * n)).symm
      _ = 4 * n * n := (mul_assoc_nat 4 n n).symm
  have hGridLinks : linkCount (diamondGrid2D (2 * n)) ≤ 8 * n * n := by
    have hLe := diamondGrid2D_link_count_le (2 * n)
    rw [hGridSize] at hLe
    calc linkCount (diamondGrid2D (2 * n)) ≤ 2 * (4 * n * n) := hLe
      _ = (2 * 4) * n * n := by
        rw [← mul_assoc_nat 2 (4 * n) n, ← mul_assoc_nat 2 4 n]
      _ = 8 * n * n := rfl
  have hGridAct : loomisCarlipLinkAction betaMult (diamondGrid2D (2 * n)) ≤ betaMult * (8 * n * n) :=
    Nat.mul_le_mul_left betaMult hGridLinks
  have hBetaSplit : 4 * (n * n) * (n * n) + (betaMult - 1) * (4 * (n * n) * (n * n)) =
      betaMult * (4 * (n * n) * (n * n)) := by
    let blk := 4 * (n * n) * (n * n)
    calc blk + (betaMult - 1) * blk
        = 1 * blk + (betaMult - 1) * blk := congrArg (· + (betaMult - 1) * blk) (Nat.one_mul blk).symm
      _ = blk * 1 + blk * (betaMult - 1) := by
        rw [Nat.mul_comm 1 blk, Nat.mul_comm (betaMult - 1) blk]
      _ = blk * (1 + (betaMult - 1)) := (CoreHelpers.mul_add_nat blk 1 (betaMult - 1)).symm
      _ = (1 + (betaMult - 1)) * blk := Nat.mul_comm blk (1 + (betaMult - 1))
      _ = betaMult * blk := congrArg (· * blk) (Naturals.add_sub_of_le hBeta)
  have hExpLe :
      krEntropyBits (n * n) subLinearBits +
        loomisCarlipLinkAction betaMult (diamondGrid2D (2 * n)) + margin ≤
      loomisCarlipLinkAction betaMult (krPoset (n * n)) := by
    unfold krEntropyBits loomisCarlipLinkAction
    rw [krPoset_link_count_quadratic (n * n), ← hBetaSplit]
    have hSub :
        subLinearBits + betaMult * linkCount (diamondGrid2D (2 * n)) + margin ≤
          subLinearBits + betaMult * (8 * n * n) + margin :=
      Nat.add_le_add_right (Nat.add_le_add_left hGridAct subLinearBits) margin
    have hSum :
        4 * (n * n) * (n * n) +
          (subLinearBits + betaMult * linkCount (diamondGrid2D (2 * n)) + margin) ≤
        4 * (n * n) * (n * n) + (betaMult - 1) * (4 * (n * n) * (n * n)) :=
      Nat.add_le_add_left (Nat.le_trans hSub hBound) (4 * (n * n) * (n * n))
    have hRearr :
        4 * (n * n) * (n * n) + subLinearBits + betaMult * linkCount (diamondGrid2D (2 * n)) + margin =
        4 * (n * n) * (n * n) +
          (subLinearBits + betaMult * linkCount (diamondGrid2D (2 * n)) + margin) := by
      rw [Nat.add_assoc (4 * (n * n) * (n * n)) subLinearBits _,
          Nat.add_assoc (4 * (n * n) * (n * n)) _ margin,
          Nat.add_assoc subLinearBits _ margin]
    exact hRearr ▸ hSum
  have hPowEq :
      2 ^ (krEntropyBits (n * n) subLinearBits) *
        2 ^ (loomisCarlipLinkAction betaMult (diamondGrid2D (2 * n))) * 2 ^ margin =
      2 ^ (krEntropyBits (n * n) subLinearBits +
        loomisCarlipLinkAction betaMult (diamondGrid2D (2 * n)) + margin) := by
    rw [← Naturals.pow_add 2 (krEntropyBits (n * n) subLinearBits) _,
        ← Naturals.pow_add 2 _ margin]
  rw [hPowEq]
  exact pow2_le_pow2 hExpLe

/-! ## 4. Non-Entailment of 4D Manifoldness & `验 ⊭` / `独 ⊭` Walls (`0` axioms) -/

/-- Decidable `Bool` detector for `HasFourChain C` (`0` axioms). -/
def hasFourChainBool (C : CausalPoset) : Bool :=
  existsNatLt C.size fun a =>
    existsNatLt C.size fun b =>
      existsNatLt C.size fun c =>
        existsNatLt C.size fun d =>
          C.rel a b && C.rel b c && C.rel c d

theorem hasFourChainBool_true_iff (C : CausalPoset) :
    hasFourChainBool C = true ↔ HasFourChain C := by
  unfold hasFourChainBool HasFourChain
  constructor
  · intro h
    obtain ⟨a, _, hb⟩ := (existsNatLt_true_iff _ C.size).mp h
    obtain ⟨b, _, hc⟩ := (existsNatLt_true_iff _ C.size).mp hb
    obtain ⟨c, _, hd⟩ := (existsNatLt_true_iff _ C.size).mp hc
    obtain ⟨d, _, hChain⟩ := (existsNatLt_true_iff _ C.size).mp hd
    have h1 : (C.rel a b && C.rel b c) = true := ListTests.and_left hChain
    exact ⟨a, b, c, d, ListTests.and_left h1, ListTests.and_right h1, ListTests.and_right hChain⟩
  · intro ⟨a, b, c, d, hab, hbc, hcd⟩
    have ha : a < C.size := (C.bounded a b hab).1
    have hb : b < C.size := (C.bounded a b hab).2
    have hc : c < C.size := (C.bounded b c hbc).2
    have hd : d < C.size := (C.bounded c d hcd).2
    have hChain : (C.rel a b && C.rel b c && C.rel c d) = true := by
      change (C.rel a b && C.rel b c && C.rel c d) = true
      rw [hab, hbc, hcd]
      rfl
    have hD : (existsNatLt C.size fun d' => C.rel a b && C.rel b c && C.rel c d') = true :=
      (existsNatLt_true_iff _ C.size).mpr ⟨d, hd, hChain⟩
    have hC : (existsNatLt C.size fun c' =>
        existsNatLt C.size fun d' => C.rel a b && C.rel b c' && C.rel c' d') = true :=
      (existsNatLt_true_iff _ C.size).mpr ⟨c, hc, hD⟩
    have hB : (existsNatLt C.size fun b' =>
        existsNatLt C.size fun c' =>
          existsNatLt C.size fun d' => C.rel a b' && C.rel b' c' && C.rel c' d') = true :=
      (existsNatLt_true_iff _ C.size).mpr ⟨b, hb, hC⟩
    exact (existsNatLt_true_iff _ C.size).mpr ⟨a, ha, hB⟩

/-- Existence of at least one spacelike-separated pair `(x, y)` in `C` (`d > 1`). -/
def HasSpacelikePair (C : CausalPoset) : Prop :=
  ∃ x y, Spacelike C x y

/-- Minimal extended non-1D non-KR candidate property: height `≥ 4` AND spacelike width (`d > 1`). -/
def IsExtendedCandidate (C : CausalPoset) : Prop :=
  HasFourChain C ∧ HasSpacelikePair C

/-- Coarse KR-suppression profile `(size, linkCount ≤ 2 * size, hasFourChain)`. -/
def subKRProfile (C : CausalPoset) : Nat × Bool × Bool :=
  (C.size, Nat.ble (linkCount C) (2 * C.size), hasFourChainBool C)

/-- `linearChainPoset k` admits zero spacelike pairs (pure 1D total order). -/
theorem linearChainPoset_no_spacelike (k : Nat) :
    ¬ HasSpacelikePair (linearChainPoset k) := by
  intro ⟨x, y, hx, hy, hne, hxy, hyx⟩
  cases Nat.lt_or_ge x y with
  | inl hlt =>
    have hy' : y < k + 1 := hy
    have hRel : (linearChainPoset k).rel x y = true := by
      change (Nat.blt x y && Nat.blt y (k + 1)) = true
      rw [CoreHelpers.natBlt_true_iff.mpr hlt, CoreHelpers.natBlt_true_iff.mpr hy']
      rfl
    exact Bool.noConfusion (hRel.symm.trans hxy)
  | inr hge =>
    cases Nat.lt_or_ge y x with
    | inl hlt =>
      have hx' : x < k + 1 := hx
      have hRel : (linearChainPoset k).rel y x = true := by
        change (Nat.blt y x && Nat.blt x (k + 1)) = true
        rw [CoreHelpers.natBlt_true_iff.mpr hlt, CoreHelpers.natBlt_true_iff.mpr hx']
        rfl
      exact Bool.noConfusion (hRel.symm.trans hyx)
    | inr hge' =>
      exact hne (Nat.le_antisymm hge' hge)

/-- `linearChainPoset k` has a 4-chain whenever `3 ≤ k`. -/
theorem linearChainPoset_hasFourChain (k : Nat) (hk : 3 ≤ k) :
    HasFourChain (linearChainPoset k) := by
  have h3k : 3 < k + 1 := Nat.lt_succ_of_le hk
  have h2k : 2 < k + 1 := Nat.lt_trans (Nat.lt_succ_self 2) h3k
  have h1k : 1 < k + 1 := Nat.lt_trans (Nat.lt_succ_self 1) h2k
  have h01 : (linearChainPoset k).prec 0 1 := by
    change (Nat.blt 0 1 && Nat.blt 1 (k + 1)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr h1k]
    rfl
  have h12 : (linearChainPoset k).prec 1 2 := by
    change (Nat.blt 1 2 && Nat.blt 2 (k + 1)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr h2k]
    rfl
  have h23 : (linearChainPoset k).prec 2 3 := by
    change (Nat.blt 2 3 && Nat.blt 3 (k + 1)) = true
    rw [CoreHelpers.natBlt_true_iff.mpr h3k]
    rfl
  exact ⟨0, 1, 2, 3, h01, h12, h23⟩

/-- `diamondGrid2D (2 * n)` (`n ≥ 2`) admits an explicit spacelike pair `(0, 1)` vs `(1, 0)`. -/
theorem diamondGrid2D_hasSpacelikePair (n : Nat) (hn : 2 ≤ n) :
    HasSpacelikePair (diamondGrid2D (2 * n)) := by
  let m := 2 * n
  have hm4 : 4 ≤ m := Nat.mul_le_mul_left 2 hn
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 3) hm4
  have h1m : 1 < m := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))) hm4
  let x := 0 * m + 1
  let y := 1 * m + 0
  have hxLt : x < m * m := grid_pair_lt hmPos h1m
  have hyLt : y < m * m := grid_pair_lt h1m hmPos
  have hxDiv : x / m = 0 := CoreHelpers.div_mul_add_rem hmPos h1m 0
  have hxMod : x % m = 1 := grid_mod_mul_add hmPos h1m
  have hyDiv : y / m = 1 := CoreHelpers.div_mul_add_rem hmPos hmPos 1
  have hyMod : y % m = 0 := grid_mod_mul_add hmPos hmPos
  have hNe : x ≠ y := fun hEq => by
    have hDivEq : x / m = y / m := congrArg (· / m) hEq
    rw [hxDiv, hyDiv] at hDivEq
    exact Nat.noConfusion hDivEq
  have hxy : (diamondGrid2D m).rel x y = false := by
    change (Nat.blt x (m * m) && Nat.blt y (m * m) &&
      Nat.ble (x / m) (y / m) && Nat.ble (x % m) (y % m) &&
      (Nat.blt (x / m) (y / m) || Nat.blt (x % m) (y % m))) = false
    rw [hxMod, hyMod]
    have hBle : Nat.ble 1 0 = false := rfl
    rw [hBle, Bool.and_false]
    rfl
  have hyx : (diamondGrid2D m).rel y x = false := by
    change (Nat.blt y (m * m) && Nat.blt x (m * m) &&
      Nat.ble (y / m) (x / m) && Nat.ble (y % m) (x % m) &&
      (Nat.blt (y / m) (x / m) || Nat.blt (y % m) (x % m))) = false
    rw [hyDiv, hxDiv]
    have hBle : Nat.ble 1 0 = false := rfl
    rw [hBle, Bool.and_false]
    rfl
  exact ⟨x, y, hxLt, hyLt, hNe, hxy, hyx⟩

/-- **KR Suppression Alone Does NOT Entail 4D/Higher-D Manifoldness (`kr_suppression_insufficient_for_higher_dim`, `0` axioms):**
For every `n ≥ 2`, `diamondGrid2D (2 * n)` and `linearChainPoset (4 * n * n - 1)` share identical
`subKRProfile` (`size = 4 * n * n`, `AreaLawGuard 2`, `HasFourChain`), yet `diamondGrid2D (2 * n)`
satisfies `IsExtendedCandidate` while `linearChainPoset (4 * n * n - 1)` collapses to 1D (`¬ HasSpacelikePair`),
and `antichainPoset (4 * n * n)` achieves minimal zero link action `linkCount = 0` with `¬ HasFourChain`. -/
theorem kr_suppression_insufficient_for_higher_dim (n : Nat) (hn : 2 ≤ n) :
    FiberSplit subKRProfile IsExtendedCandidate ∧
    (loomisCarlipLinkAction 2 (antichainPoset (4 * n * n)) = 0 ∧ ¬ HasFourChain (antichainPoset (4 * n * n))) := by
  have hGridSize : (diamondGrid2D (2 * n)).size = 4 * n * n :=
    (kr_vs_manifold_action_gap n hn).1.symm.trans (mul_assoc_nat 4 n n).symm
  have h16Le : 16 ≤ 4 * n * n := by
    have h4 : 4 ≤ n * n := Nat.mul_le_mul hn hn
    have h16 : 4 * 4 ≤ 4 * (n * n) := Nat.mul_le_mul_left 4 h4
    rwa [← mul_assoc_nat 4 n n] at h16
  have h1Le : 1 ≤ 4 * n * n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 15)) h16Le
  let k := 4 * n * n - 1
  have hkSize : (linearChainPoset k).size = 4 * n * n := by
    change k + 1 = 4 * n * n
    exact Naturals.sub_add_cancel h1Le
  have hk3 : 3 ≤ k := by
    have h4Le : 4 ≤ 4 * n * n :=
      Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 12))))) h16Le
    exact Naturals.le_sub_of_add_le (Nat.add_comm 1 3 ▸ h4Le)
  have hGridArea : Nat.ble (linkCount (diamondGrid2D (2 * n))) (2 * (diamondGrid2D (2 * n)).size) = true :=
    (CoreHelpers.natBle_true_iff _ _).mpr (diamondGrid2D_link_count_le (2 * n))
  have hkLink : linkCount (linearChainPoset k) ≤ 2 * (linearChainPoset k).size := by
    rw [linearChainPoset_linkCount k]
    have hLeSize : k ≤ 4 * n * n := by
      change 4 * n * n - 1 ≤ 4 * n * n
      exact Nat.le_trans (Nat.le_succ k) (Nat.le_of_eq (Naturals.sub_add_cancel h1Le))
    rw [hkSize]
    exact Nat.le_trans hLeSize (Naturals.two_mul (4 * n * n) ▸ Nat.le_add_right (4 * n * n) (4 * n * n))
  have hkArea : Nat.ble (linkCount (linearChainPoset k)) (2 * (linearChainPoset k).size) = true :=
    (CoreHelpers.natBle_true_iff _ _).mpr hkLink
  have hGridFourBool : hasFourChainBool (diamondGrid2D (2 * n)) = true :=
    (hasFourChainBool_true_iff _).mpr (diamondGrid2D_hasFourChain n hn)
  have hkFourBool : hasFourChainBool (linearChainPoset k) = true :=
    (hasFourChainBool_true_iff _).mpr (linearChainPoset_hasFourChain k hk3)
  have hSame : subKRProfile (diamondGrid2D (2 * n)) = subKRProfile (linearChainPoset k) := by
    unfold subKRProfile
    rw [hGridArea, hkArea, hGridFourBool, hkFourBool, hGridSize, hkSize]
  have hExtYes : IsExtendedCandidate (diamondGrid2D (2 * n)) :=
    ⟨diamondGrid2D_hasFourChain n hn, diamondGrid2D_hasSpacelikePair n hn⟩
  have hExtNo : ¬ IsExtendedCandidate (linearChainPoset k) := fun ⟨_, hSp⟩ =>
    linearChainPoset_no_spacelike k hSp
  have hAntiAct : loomisCarlipLinkAction 2 (antichainPoset (4 * n * n)) = 0 := by
    unfold loomisCarlipLinkAction linkCount
    rw [antichainPoset_intervalCount_zero (4 * n * n) 0, Nat.mul_zero]
  have hAntiNoFour : ¬ HasFourChain (antichainPoset (4 * n * n)) := fun ⟨a, b, _, _, hab, _, _⟩ =>
    Bool.noConfusion hab
  exact ⟨⟨diamondGrid2D (2 * n), linearChainPoset k, hSame, hExtYes, hExtNo⟩,
         ⟨hAntiAct, hAntiNoFour⟩⟩

/-- **Boundary 1 (`验 ⊭`, `causal_suppression_prefix_never_certifies`):**
Any certificate closed under `subKRProfile` fails to be both sound and complete for
`IsExtendedCandidate` (`FinitePrefixFirewall.agree_refutes_exact_classifier`). -/
theorem causal_suppression_prefix_never_certifies (n : Nat) (hn : 2 ≤ n)
    (cert : CausalPoset → Prop)
    (hClosed : Closed (fun C₁ C₂ => subKRProfile C₁ = subKRProfile C₂) cert) :
    ¬ ((∀ C, IsExtendedCandidate C → cert C) ∧ (∀ C, cert C → IsExtendedCandidate C)) :=
  fiberSplit_refutes_closed_cert (kr_suppression_insufficient_for_higher_dim n hn).1 cert hClosed

/-- **Boundary 2 (`独 ⊭`, `causal_suppression_not_entails_normative`):**
Pure Loomis–Carlip / causal-set suppression laws that are independent of evaluative orientation
`sig` admit adverse rivals and never entail `Becoming.Unrestricted` or any target (`ParamIndep`). -/
theorem causal_suppression_not_entails_normative
    {D Eval : Type} {law : D → Eval → Prop} (hInd : ParamIndep law)
    {d : D} {e : Eval} (hHolds : law d e)
    {Target : Eval → Prop} {e₀ : Eval} (hFails : ¬ Target e₀) :
    (law d e₀ ∧ ¬ Target e₀) ∧
    ¬ (∀ d' e', law d' e' → Target e') :=
  ⟨hInd.admits_rival hHolds hFails, hInd.cannot_entail hHolds hFails⟩

end DiscreteCausalSpacetime
