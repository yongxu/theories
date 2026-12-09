import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.Significance
import DiscreteCausalSpacetime.BusemannSplittingAndRadar

/-!
# Non-Abelian Edge-Mode `FiberSplit` & Oscillatory Lorentzian Phase Cancellation (`DiscreteCausalSpacetime.NonAbelianEdgeAndPhaseCancellation`)

Pure `0`-axiom `[]`, `Init`-only `L1` module extending `Becoming.CoreHelpers`,
`Becoming.Kernel.Modal`, `Becoming.FinitePrefixFirewall`, `Becoming.Significance`, and
`DiscreteCausalSpacetime.BusemannSplittingAndRadar` without `Mathlib`, `Std`, `Lean`, `propext`,
`Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Formalizes two constructive discrete quantum-gravity walls (`PF4` Track 3 Part 1):
1. **Non-Abelian Edge-Mode `FiberSplit` & Dyadic/Integer Casimir Dimension Gap:**
   Models finite gauge-center sector decompositions `(w_R, d_R) : Nat × Nat` (`edgeProbProfile`
   extracting classical probabilities `w_R` while forgetting representation dimensions `d_R`).
   Proves `FiberSplit edgeProbProfile HasNonAbelianSector` between Abelian (`d_R = 1`) and
   non-Abelian (`2 ≤ d_R`) sectors with identical classical probabilities, proves vanishing gaps on
   all Abelian decompositions (`abelian_edge_gaps_vanish`), and constructively establishes
   `2 ^ (dyadicEdgeWeightSum sectors) ≤ totalEdgeHilbertDim sectors` and positive Casimir/dyadic
   dimension gaps whenever a non-Abelian sector has positive weight (`nonabelian_casimir_gap_pos`).
2. **Constructive `Int`-Valued Oscillatory Lorentzian Sign-Cancellation & `验 ⊭` / `独 ⊭` Walls:**
   Constructs symmetric alternating oscillatory KR blocks `oscKRBlock a m` whose signed amplitude
   sums identically to `0` (`oscKRBlock_cancels`), while an appended non-oscillatory manifold
   sector `manifoldPhaseList c (k + 1)` (`0 < c`) survives strictly positive
   (`osc_kr_cancellation_manifold_survives`). Pairs `cancellingPhaseSeq N` (exact partial-sum
   cancellation at `2 * (N + 1)` and stationary `0` tail) with `runawayPhaseSeq N` (identical on
   the first `N` steps, unbounded linear drift thereafter) to prove via
   `Becoming.FinitePrefixFirewall` (`lorentzian_phase_prefix_cannot_certify`, `验 ⊭`) and
   `Becoming.Kernel.Modal.ParamIndep` (`lorentzian_phase_cancel_not_entails_normative`,
   `nonabelian_edge_not_entails_target`, `独 ⊭`) that finite-`N` cancellation never certifies
   continuum Lorentzian convergence and descriptive cancellation/edge laws never entail
   `Becoming.Unrestricted` or normative choice.

Limitations & failure walls (Rule 2): `Init`-only `Nat`/`Int` models never establish continuum
analytic convergence of spin-foam / path-integral oscillatory sums in `ℝ` or `ℂ`, never certify
continuum Lorentzian convergence from finite-`N` prefixes (`验 ⊭`), and never entail normative
orientation (`独 ⊭`).
-/

namespace DiscreteCausalSpacetime

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall

/-! ## 1. Constructive `0`-Axiom `Bool`/`Nat`/`Int` Combinators -/

/-- Branchless `Bool` selector into `Nat` avoiding `Decidable` / `ite` / `propext`. -/
def condNat : Bool → Nat → Nat → Nat
  | true, a, _ => a
  | false, _, b => b

/-- Branchless `Bool` selector into `Int` avoiding `Decidable` / `ite` / `propext`. -/
def condInt : Bool → Int → Int → Int
  | true, a, _ => a
  | false, _, b => b

theorem edge_nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (edge_nat_zero_add n)

theorem nat_add_assoc (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_mul_one (n : Nat) : n * 1 = n :=
  edge_nat_zero_add n

theorem nat_one_mul : ∀ n : Nat, 1 * n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_one_mul n)

theorem nat_mul_add (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 =>
    (congrArg (· + a) (nat_mul_add a b c)).trans (nat_add_assoc (a * b) (a * c) a)

theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    (congrArg (· + a * b) (nat_mul_assoc a b c)).trans (nat_mul_add a (b * c) b).symm

theorem edge_one_pow_nat : ∀ w : Nat, 1 ^ w = 1
  | 0 => rfl
  | w + 1 => by
    change 1 ^ w * 1 = 1
    rw [nat_mul_one, edge_one_pow_nat w]

theorem pow2_add_nat (a : Nat) : ∀ b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (nat_mul_one (2 ^ a)).symm
  | b + 1 => by
    change 2 ^ (a + b) * 2 = 2 ^ a * (2 ^ b * 2)
    rw [pow2_add_nat a b, nat_mul_assoc]

theorem two_pow_le_pow (d : Nat) (hd : 2 ≤ d) : ∀ w : Nat, 2 ^ w ≤ d ^ w
  | 0 => Nat.le_refl 1
  | w + 1 => Nat.mul_le_mul (two_pow_le_pow d hd w) hd

theorem nat_pow_pos (d : Nat) (hd : 1 ≤ d) : ∀ w : Nat, 1 ≤ d ^ w
  | 0 => Nat.le_refl 1
  | w + 1 => nat_one_mul 1 ▸ Nat.mul_le_mul (nat_pow_pos d hd w) hd

theorem nat_two_pow_pos (n : Nat) : 1 ≤ 2 ^ n :=
  nat_pow_pos 2 (Nat.le_succ 1) n

theorem pow2_ge_two_of_pos : ∀ {n : Nat}, 1 ≤ n → 2 ≤ 2 ^ n
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | n + 1, _ => by
    change 2 ≤ 2 ^ n * 2
    exact Nat.mul_le_mul_right 2 (nat_two_pow_pos n)

theorem mul_one_le_mul {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  nat_one_mul 1 ▸ Nat.mul_le_mul ha hb

theorem nat_le_two_mul_succ (n : Nat) : n < 2 * (n + 1) := by
  have h1 : n < n + 1 := Nat.lt_succ_self n
  have h2 : n + 1 ≤ (n + 1) + (n + 1) := Nat.le_add_right (n + 1) (n + 1)
  have h3 : 2 * (n + 1) = (n + 1) + (n + 1) := Naturals.two_mul (n + 1)
  exact Nat.lt_of_lt_of_le h1 (h3.symm ▸ h2)

theorem two_mul_add_two_eq (k : Nat) : 2 * (k + 1) = 2 * k + 2 := by
  have hTwo : 2 * (k + 1) = (k + 1) + (k + 1) := Naturals.two_mul (k + 1)
  have hTwoK : 2 * k = k + k := Naturals.two_mul k
  calc 2 * (k + 1) = (k + 1) + (k + 1) := hTwo
    _ = ((k + 1) + k) + 1 := (Nat.add_assoc (k + 1) k 1).symm
    _ = (k + (k + 1)) + 1 := congrArg (· + 1) (Nat.add_comm (k + 1) k)
    _ = ((k + k) + 1) + 1 := congrArg (· + 1) (Nat.add_assoc k k 1).symm
    _ = 2 * k + 2 := congrArg (· + 1) (congrArg (· + 1) hTwoK.symm)

theorem two_mul_mod_two : ∀ k : Nat, (2 * k) % 2 = 0
  | 0 => rfl
  | k + 1 => by
    rw [two_mul_add_two_eq k, CoreHelpers.mod_add_self 2 (Nat.succ_pos 1), two_mul_mod_two k]

theorem two_mul_succ_mod_two : ∀ k : Nat, (2 * k + 1) % 2 = 1
  | 0 => rfl
  | k + 1 => by
    have hEq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by
      rw [two_mul_add_two_eq k, Nat.add_assoc (2 * k) 2 1, Nat.add_comm 2 1,
          ← Nat.add_assoc (2 * k) 1 2]
    rw [hEq, CoreHelpers.mod_add_self 2 (Nat.succ_pos 1), two_mul_succ_mod_two k]

theorem int_lt_add_pos {a b : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) :
    (0 : Int) < a + b := by
  have h01 : (0 : Int) ≤ (1 : Int) := int_ofNat_le_of_le (Nat.zero_le 1)
  have hb0 : (0 : Int) ≤ b := int_le_trans h01 hb
  have hSum : (1 : Int) + 0 ≤ a + b := int_add_le_add_both ha hb0
  rw [int_add_zero_eq] at hSum
  exact hSum

/-! ## 2. Non-Abelian Gauge-Center `FiberSplit` & Casimir Dimension Gap (`0` axioms) -/

/-- Classical probability weight profile `(w_R)_R` forgetting irrep dimensions `d_R`. -/
def edgeProbProfile (sectors : List (Nat × Nat)) : List Nat :=
  sectors.map Prod.fst

/-- Existence of at least one positively weighted non-Abelian gauge-center sector (`d_R ≥ 2`). -/
def HasNonAbelianSector (sectors : List (Nat × Nat)) : Prop :=
  ∃ p : Nat × Nat, p ∈ sectors ∧ 0 < p.1 ∧ 2 ≤ p.2

/-- Purely Abelian gauge-center decomposition (`d_R = 1` on every sector). -/
def abelianGaugeSectors (w : Nat) : List (Nat × Nat) :=
  [(w, 1), (w, 1)]

/-- Non-Abelian gauge-center decomposition with matching classical weights `[w, w]` and `2 ≤ d`. -/
def nonAbelianGaugeSectors (w d : Nat) : List (Nat × Nat) :=
  [(w, 1), (w, d)]

/-- Integer Casimir excess dimension `∑_R w_R * (d_R - 1)` across gauge-center sectors. -/
def casimirExcessDimSum : List (Nat × Nat) → Nat
  | [] => 0
  | (w, d) :: rest => w * (d - 1) + casimirExcessDimSum rest

/-- Dyadic lower-bound bit weight `∑_{d_R ≥ 2} w_R` (`log₂ d_R ≥ 1` per non-Abelian unit). -/
def dyadicEdgeWeightSum : List (Nat × Nat) → Nat
  | [] => 0
  | (w, d) :: rest => condNat (Nat.ble 2 d) w 0 + dyadicEdgeWeightSum rest

/-- Total tensor-product edge-mode Hilbert-space dimension `∏_{d_R ≥ 1} d_R ^ w_R`. -/
def totalEdgeHilbertDim : List (Nat × Nat) → Nat
  | [] => 1
  | (w, d) :: rest => condNat (Nat.ble 1 d) (d ^ w) 1 * totalEdgeHilbertDim rest

/-- **Constructive `FiberSplit` Between Abelian & Non-Abelian Gauge Centers (`nonabelian_edge_center_fiber_split`, `0` axioms):**
For any positive sector weight `w > 0` and non-Abelian irrep dimension `d ≥ 2`,
`nonAbelianGaugeSectors w d` and `abelianGaugeSectors w` carry identical classical probability
weights `[w, w]` (`edgeProbProfile`), yet split `HasNonAbelianSector`. -/
theorem nonabelian_edge_center_fiber_split (w d : Nat) (hw : 0 < w) (hd : 2 ≤ d) :
    FiberSplit edgeProbProfile HasNonAbelianSector := by
  refine ⟨nonAbelianGaugeSectors w d, abelianGaugeSectors w, rfl, ?_, ?_⟩
  · exact ⟨(w, d), .tail _ (.head _), hw, hd⟩
  · intro ⟨p, hpMem, _, hpDim⟩
    cases hpMem with
    | head =>
      exact Nat.not_succ_le_self 1 hpDim
    | tail _ hpTail =>
      cases hpTail with
      | head =>
        exact Nat.not_succ_le_self 1 hpDim
      | tail _ hpNil =>
        exact absurd hpNil ListTests.not_mem_nil

/-- Every purely Abelian sector decomposition (`∀ p ∈ sectors, p.2 ≤ 1`) has zero Casimir excess,
zero dyadic edge weight, and unit edge Hilbert dimension `totalEdgeHilbertDim = 1`. -/
theorem abelian_edge_gaps_vanish :
    ∀ sectors : List (Nat × Nat), (∀ p, p ∈ sectors → p.2 ≤ 1) →
      casimirExcessDimSum sectors = 0 ∧
      dyadicEdgeWeightSum sectors = 0 ∧
      totalEdgeHilbertDim sectors = 1
  | [], _ => ⟨rfl, rfl, rfl⟩
  | (w, d) :: rest, hAb => by
    have hd : d ≤ 1 := hAb (w, d) (.head _)
    have ih := abelian_edge_gaps_vanish rest fun p hp => hAb p (.tail _ hp)
    cases d with
    | zero =>
      have hCas : casimirExcessDimSum ((w, 0) :: rest) = 0 := by
        change 0 + casimirExcessDimSum rest = 0
        rw [edge_nat_zero_add, ih.1]
      have hDya : dyadicEdgeWeightSum ((w, 0) :: rest) = 0 := by
        change 0 + dyadicEdgeWeightSum rest = 0
        rw [edge_nat_zero_add, ih.2.1]
      have hDim : totalEdgeHilbertDim ((w, 0) :: rest) = 1 := by
        change 1 * totalEdgeHilbertDim rest = 1
        rw [nat_one_mul, ih.2.2]
      exact ⟨hCas, hDya, hDim⟩
    | succ d' =>
      have hd'0 : d' = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hd)
      rw [hd'0]
      have hCas : casimirExcessDimSum ((w, 1) :: rest) = 0 := by
        change 0 + casimirExcessDimSum rest = 0
        rw [edge_nat_zero_add, ih.1]
      have hDya : dyadicEdgeWeightSum ((w, 1) :: rest) = 0 := by
        change 0 + dyadicEdgeWeightSum rest = 0
        rw [edge_nat_zero_add, ih.2.1]
      have hDim : totalEdgeHilbertDim ((w, 1) :: rest) = 1 := by
        change 1 ^ w * totalEdgeHilbertDim rest = 1
        rw [edge_one_pow_nat w, nat_one_mul, ih.2.2]
      exact ⟨hCas, hDya, hDim⟩

/-- Constructive dyadic Hilbert-space dimension bound `2 ^ (dyadicEdgeWeightSum sectors) ≤ totalEdgeHilbertDim sectors`. -/
theorem dyadic_hilbert_dim_lower_bound :
    ∀ sectors : List (Nat × Nat),
      2 ^ dyadicEdgeWeightSum sectors ≤ totalEdgeHilbertDim sectors
  | [] => Nat.le_refl 1
  | (w, d) :: rest => by
    have ih := dyadic_hilbert_dim_lower_bound rest
    cases hd2 : Nat.ble 2 d with
    | true =>
      have h2d : 2 ≤ d := (CoreHelpers.natBle_true_iff 2 d).mp hd2
      have h1d : 1 ≤ d := Nat.le_trans (Nat.le_succ 1) h2d
      have hd1 : Nat.ble 1 d = true := (CoreHelpers.natBle_true_iff 1 d).mpr h1d
      change 2 ^ (condNat (Nat.ble 2 d) w 0 + dyadicEdgeWeightSum rest) ≤
        condNat (Nat.ble 1 d) (d ^ w) 1 * totalEdgeHilbertDim rest
      rw [hd2, hd1]
      change 2 ^ (w + dyadicEdgeWeightSum rest) ≤ d ^ w * totalEdgeHilbertDim rest
      rw [pow2_add_nat]
      exact Nat.mul_le_mul (two_pow_le_pow d h2d w) ih
    | false =>
      change 2 ^ (condNat (Nat.ble 2 d) w 0 + dyadicEdgeWeightSum rest) ≤
        condNat (Nat.ble 1 d) (d ^ w) 1 * totalEdgeHilbertDim rest
      rw [hd2]
      change 2 ^ (0 + dyadicEdgeWeightSum rest) ≤
        condNat (Nat.ble 1 d) (d ^ w) 1 * totalEdgeHilbertDim rest
      rw [edge_nat_zero_add]
      have hFactor : 1 ≤ condNat (Nat.ble 1 d) (d ^ w) 1 := by
        cases hd1 : Nat.ble 1 d with
        | false => exact Nat.le_refl 1
        | true =>
          change 1 ≤ d ^ w
          have h1d : 1 ≤ d := (CoreHelpers.natBle_true_iff 1 d).mp hd1
          exact nat_pow_pos d h1d w
      calc 2 ^ dyadicEdgeWeightSum rest
          = 1 * 2 ^ dyadicEdgeWeightSum rest := (nat_one_mul _).symm
        _ ≤ condNat (Nat.ble 1 d) (d ^ w) 1 * totalEdgeHilbertDim rest :=
            Nat.mul_le_mul hFactor ih

theorem casimirExcessDimSum_ge_of_mem {w d : Nat} (hw : 0 < w) (hd : 2 ≤ d) :
    ∀ sectors : List (Nat × Nat), (w, d) ∈ sectors →
      1 ≤ casimirExcessDimSum sectors ∧ 1 ≤ dyadicEdgeWeightSum sectors
  | [], hMem => absurd hMem ListTests.not_mem_nil
  | (w', d') :: rest, hMem => by
    cases hMem with
    | head =>
      have hSub : 1 ≤ d - 1 := Naturals.le_sub_of_add_le (Nat.add_comm 1 1 ▸ hd)
      have hProd : 1 ≤ w * (d - 1) := mul_one_le_mul hw hSub
      have hd2 : Nat.ble 2 d = true := (CoreHelpers.natBle_true_iff 2 d).mpr hd
      have hCas : 1 ≤ casimirExcessDimSum ((w, d) :: rest) :=
        Nat.le_trans hProd (Nat.le_add_right _ _)
      have hDya : 1 ≤ dyadicEdgeWeightSum ((w, d) :: rest) := by
        change 1 ≤ condNat (Nat.ble 2 d) w 0 + dyadicEdgeWeightSum rest
        rw [hd2]
        change 1 ≤ w + dyadicEdgeWeightSum rest
        exact Nat.le_trans hw (Nat.le_add_right _ _)
      exact ⟨hCas, hDya⟩
    | tail _ hTail =>
      have ih := casimirExcessDimSum_ge_of_mem hw hd rest hTail
      exact ⟨Nat.le_trans ih.1 (Nat.le_add_left _ _), Nat.le_trans ih.2 (Nat.le_add_left _ _)⟩

/-- **Non-Abelian Casimir & Dyadic Edge-Mode Gap Positivity (`nonabelian_casimir_gap_pos`, `0` axioms):**
Every sector decomposition with a positively weighted non-Abelian sector (`0 < w`, `2 ≤ d`)
satisfies `1 ≤ casimirExcessDimSum sectors`, `1 ≤ dyadicEdgeWeightSum sectors`, and
`2 ≤ totalEdgeHilbertDim sectors`. -/
theorem nonabelian_casimir_gap_pos (sectors : List (Nat × Nat))
    (hNA : HasNonAbelianSector sectors) :
    1 ≤ casimirExcessDimSum sectors ∧
    1 ≤ dyadicEdgeWeightSum sectors ∧
    2 ≤ totalEdgeHilbertDim sectors := by
  obtain ⟨⟨w, d⟩, hMem, hw, hd⟩ := hNA
  have hPos := casimirExcessDimSum_ge_of_mem hw hd sectors hMem
  have hDim := Nat.le_trans (pow2_ge_two_of_pos hPos.2) (dyadic_hilbert_dim_lower_bound sectors)
  exact ⟨hPos.1, hPos.2, hDim⟩

/-- Exact Casimir and dyadic edge-mode gap evaluation on `nonAbelianGaugeSectors w d`. -/
theorem nonAbelianGaugeSectors_exact_gap (w d : Nat) (hw : 0 < w) (hd : 2 ≤ d) :
    casimirExcessDimSum (nonAbelianGaugeSectors w d) = w * (d - 1) ∧
    dyadicEdgeWeightSum (nonAbelianGaugeSectors w d) = w ∧
    1 ≤ w * (d - 1) := by
  have hd2 : Nat.ble 2 d = true := (CoreHelpers.natBle_true_iff 2 d).mpr hd
  have hSub : 1 ≤ d - 1 := Naturals.le_sub_of_add_le (Nat.add_comm 1 1 ▸ hd)
  have hCas : casimirExcessDimSum (nonAbelianGaugeSectors w d) = w * (d - 1) :=
    edge_nat_zero_add (w * (d - 1))
  have hDya : dyadicEdgeWeightSum (nonAbelianGaugeSectors w d) = w := by
    change condNat (Nat.ble 2 1) w 0 + (condNat (Nat.ble 2 d) w 0 + 0) = w
    rw [hd2]
    exact edge_nat_zero_add w
  exact ⟨hCas, hDya, mul_one_le_mul hw hSub⟩

/-! ## 3. Constructive `Int`-Valued Oscillatory Sign-Cancellation & `验 ⊭` / `独 ⊭` Walls (`0` axioms) -/

/-- Exact constructive sum of a finite `List Int`. -/
def intListSum : List Int → Int
  | [] => 0
  | x :: xs => x + intListSum xs

theorem intListSum_append : ∀ xs ys : List Int,
    intListSum (xs ++ ys) = intListSum xs + intListSum ys
  | [], ys => (int_zero_add_eq (intListSum ys)).symm
  | x :: xs, ys => by
    change x + intListSum (xs ++ ys) = (x + intListSum xs) + intListSum ys
    rw [intListSum_append xs ys, int_add_assoc]

/-- Symmetric `2m`-entry oscillatory KR phase block `[a, -a, ..., a, -a]`. -/
def oscKRBlock (a : Int) : Nat → List Int
  | 0 => []
  | m + 1 => a :: (-a) :: oscKRBlock a m

/-- Non-oscillatory manifold sector amplitude list of length `k` with uniform weight `c`. -/
def manifoldPhaseList (c : Int) : Nat → List Int
  | 0 => []
  | k + 1 => c :: manifoldPhaseList c k

/-- Every symmetric oscillatory KR block cancels identically (`intListSum (oscKRBlock a m) = 0`). -/
theorem oscKRBlock_cancels (a : Int) : ∀ m : Nat, intListSum (oscKRBlock a m) = 0
  | 0 => rfl
  | m + 1 => by
    change a + (-a + intListSum (oscKRBlock a m)) = 0
    rw [oscKRBlock_cancels a m, int_add_zero_eq, int_add_neg_cancel]

/-- Every non-empty positive manifold sector has strictly positive signed sum. -/
theorem manifoldPhaseList_pos (c : Int) (hc : (0 : Int) < c) :
    ∀ k : Nat, (0 : Int) < intListSum (manifoldPhaseList c (k + 1))
  | 0 => by
    change (0 : Int) < c + 0
    rw [int_add_zero_eq]
    exact hc
  | k + 1 => by
    change (0 : Int) < c + intListSum (manifoldPhaseList c (k + 1))
    exact int_lt_add_pos hc (manifoldPhaseList_pos c hc k)

/-- **Oscillatory KR Cancellation vs. Surviving Manifold Sector (`osc_kr_cancellation_manifold_survives`, `0` axioms):**
The symmetric oscillatory KR block cancels identically (`sum = 0`) while the joint sum with
any positive non-oscillatory manifold sector `manifoldPhaseList c (k + 1)` remains strictly positive. -/
theorem osc_kr_cancellation_manifold_survives (a c : Int) (hc : (0 : Int) < c) (m k : Nat) :
    intListSum (oscKRBlock a m) = 0 ∧
    (0 : Int) < intListSum (oscKRBlock a m ++ manifoldPhaseList c (k + 1)) := by
  have hCancel := oscKRBlock_cancels a m
  have hApp : intListSum (oscKRBlock a m ++ manifoldPhaseList c (k + 1)) =
      intListSum (manifoldPhaseList c (k + 1)) := by
    rw [intListSum_append, hCancel, int_zero_add_eq]
  exact ⟨hCancel, hApp.symm ▸ manifoldPhaseList_pos c hc k⟩

/-- Finite `N`-prefix of an infinite `Int`-valued amplitude sequence `f : Nat → Int`. -/
def takePhasePrefix : Nat → (Nat → Int) → List Int
  | 0, _ => []
  | n + 1, f => f n :: takePhasePrefix n f

theorem takePhasePrefix_eq_of_lt :
    ∀ (N : Nat) {f g : Nat → Int}, (∀ k, k < N → f k = g k) →
      takePhasePrefix N f = takePhasePrefix N g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    change f n :: takePhasePrefix n f = g n :: takePhasePrefix n g
    have hLast : f n = g n := h n (Nat.lt_succ_self n)
    have hRest : takePhasePrefix n f = takePhasePrefix n g :=
      takePhasePrefix_eq_of_lt n fun k hk => h k (Nat.lt_succ_of_lt hk)
    rw [hLast, hRest]

/-- Partial sum `∑_{k < n} f k` in `Int` (`0` axioms). -/
def intSeqPartialSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSeqPartialSum f n + f n

/-- Discrete continuum convergence predicate: phase amplitudes vanish past some cutoff `M`. -/
def EventuallyZeroPhaseAmp (f : Nat → Int) : Prop :=
  ∃ M : Nat, ∀ n : Nat, M ≤ n → f n = 0

/-- Alternating oscillatory prefix of length `2 * (N + 1)` followed by an exact `0` tail. -/
def cancellingPhaseSeq (N k : Nat) : Int :=
  condInt (Nat.blt k (2 * (N + 1))) (condInt (Nat.beq (k % 2) 0) 1 (-1)) 0

/-- Identical alternating oscillatory prefix of length `2 * (N + 1)` followed by constant `+1` drift. -/
def runawayPhaseSeq (N k : Nat) : Int :=
  condInt (Nat.blt k (2 * (N + 1))) (condInt (Nat.beq (k % 2) 0) 1 (-1)) 1

theorem cancellingPhaseSeq_eventually_zero (N : Nat) :
    EventuallyZeroPhaseAmp (cancellingPhaseSeq N) := by
  refine ⟨2 * (N + 1), fun n hn => ?_⟩
  unfold cancellingPhaseSeq
  have hFalse : Nat.blt n (2 * (N + 1)) = false := (CoreHelpers.natBlt_false_iff).mpr hn
  rw [hFalse]
  rfl

theorem cancellingPhaseSeq_partial_sum_even (N : Nat) :
    ∀ k : Nat, k ≤ N + 1 → intSeqPartialSum (cancellingPhaseSeq N) (2 * k) = 0
  | 0, _ => rfl
  | k + 1, hle => by
    have hkLe : k ≤ N + 1 := Nat.le_trans (Nat.le_succ k) hle
    have ih := cancellingPhaseSeq_partial_sum_even N k hkLe
    have hMul : 2 * (k + 1) = (2 * k + 1) + 1 := by
      have hTwo : 2 * (k + 1) = (k + 1) + (k + 1) := Naturals.two_mul (k + 1)
      have hTwoK : 2 * k = k + k := Naturals.two_mul k
      calc 2 * (k + 1) = (k + 1) + (k + 1) := hTwo
        _ = ((k + 1) + k) + 1 := (Nat.add_assoc (k + 1) k 1).symm
        _ = (k + (k + 1)) + 1 := congrArg (· + 1) (Nat.add_comm (k + 1) k)
        _ = ((k + k) + 1) + 1 := congrArg (· + 1) (Nat.add_assoc k k 1).symm
        _ = (2 * k + 1) + 1 := congrArg (fun z => (z + 1) + 1) hTwoK.symm
    have h2kLt : 2 * k < 2 * (N + 1) := by
      have h2k1Lt : 2 * k + 1 < 2 * (k + 1) := hMul ▸ Nat.lt_succ_self (2 * k + 1)
      have h2kLt2 : 2 * k < 2 * k + 1 := Nat.lt_succ_self (2 * k)
      exact Nat.lt_of_lt_of_le (Nat.lt_trans h2kLt2 h2k1Lt) (Nat.mul_le_mul_left 2 hle)
    have h2k1Lt : 2 * k + 1 < 2 * (N + 1) := by
      have h1 : 2 * k + 1 < 2 * (k + 1) := hMul ▸ Nat.lt_succ_self (2 * k + 1)
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 hle)
    have hF0 : cancellingPhaseSeq N (2 * k) = 1 := by
      unfold cancellingPhaseSeq
      rw [(CoreHelpers.natBlt_true_iff).mpr h2kLt, two_mul_mod_two]
      rfl
    have hF1 : cancellingPhaseSeq N (2 * k + 1) = -1 := by
      unfold cancellingPhaseSeq
      rw [(CoreHelpers.natBlt_true_iff).mpr h2k1Lt, two_mul_succ_mod_two]
      rfl
    rw [hMul]
    change (intSeqPartialSum (cancellingPhaseSeq N) (2 * k) + cancellingPhaseSeq N (2 * k)) +
      cancellingPhaseSeq N (2 * k + 1) = 0
    rw [ih, int_zero_add_eq, hF0, hF1, int_add_neg_cancel]

/-- Exact finite-horizon cancellation: `intSeqPartialSum (cancellingPhaseSeq N)` vanishes at `2 * (N + 1)`
and stays `0` for every subsequent index `2 * (N + 1) + m`. -/
theorem cancellingPhaseSeq_partial_sum_cancels (N : Nat) :
    ∀ m : Nat, intSeqPartialSum (cancellingPhaseSeq N) (2 * (N + 1) + m) = 0
  | 0 => cancellingPhaseSeq_partial_sum_even N (N + 1) (Nat.le_refl _)
  | m + 1 => by
    have ih := cancellingPhaseSeq_partial_sum_cancels N m
    change intSeqPartialSum (cancellingPhaseSeq N) (2 * (N + 1) + m) +
      cancellingPhaseSeq N (2 * (N + 1) + m) = 0
    have hGe : 2 * (N + 1) ≤ 2 * (N + 1) + m := Nat.le_add_right _ _
    have hTail : cancellingPhaseSeq N (2 * (N + 1) + m) = 0 := by
      unfold cancellingPhaseSeq
      rw [(CoreHelpers.natBlt_false_iff).mpr hGe]
      rfl
    rw [ih, hTail]
    rfl

theorem runawayPhaseSeq_not_eventually_zero (N : Nat) :
    ¬ EventuallyZeroPhaseAmp (runawayPhaseSeq N) := by
  intro ⟨M, hM⟩
  have hGeM : M ≤ M + 2 * (N + 1) := Nat.le_add_right M (2 * (N + 1))
  have hGeN : 2 * (N + 1) ≤ M + 2 * (N + 1) := Nat.le_add_left (2 * (N + 1)) M
  have hZero := hM (M + 2 * (N + 1)) hGeM
  have hOne : runawayPhaseSeq N (M + 2 * (N + 1)) = 1 := by
    unfold runawayPhaseSeq
    rw [(CoreHelpers.natBlt_false_iff).mpr hGeN]
    rfl
  exact Nat.noConfusion (Int.ofNat.inj (hOne.symm.trans hZero))

theorem runawayPhaseSeq_partial_sum_even (N : Nat) :
    ∀ k : Nat, k ≤ N + 1 → intSeqPartialSum (runawayPhaseSeq N) (2 * k) = 0
  | 0, _ => rfl
  | k + 1, hle => by
    have hkLe : k ≤ N + 1 := Nat.le_trans (Nat.le_succ k) hle
    have ih := runawayPhaseSeq_partial_sum_even N k hkLe
    have hMul : 2 * (k + 1) = (2 * k + 1) + 1 := by
      have hTwo : 2 * (k + 1) = (k + 1) + (k + 1) := Naturals.two_mul (k + 1)
      have hTwoK : 2 * k = k + k := Naturals.two_mul k
      calc 2 * (k + 1) = (k + 1) + (k + 1) := hTwo
        _ = ((k + 1) + k) + 1 := (Nat.add_assoc (k + 1) k 1).symm
        _ = (k + (k + 1)) + 1 := congrArg (· + 1) (Nat.add_comm (k + 1) k)
        _ = ((k + k) + 1) + 1 := congrArg (· + 1) (Nat.add_assoc k k 1).symm
        _ = (2 * k + 1) + 1 := congrArg (fun z => (z + 1) + 1) hTwoK.symm
    have h2kLt : 2 * k < 2 * (N + 1) := by
      have h2k1Lt : 2 * k + 1 < 2 * (k + 1) := hMul ▸ Nat.lt_succ_self (2 * k + 1)
      have h2kLt2 : 2 * k < 2 * k + 1 := Nat.lt_succ_self (2 * k)
      exact Nat.lt_of_lt_of_le (Nat.lt_trans h2kLt2 h2k1Lt) (Nat.mul_le_mul_left 2 hle)
    have h2k1Lt : 2 * k + 1 < 2 * (N + 1) := by
      have h1 : 2 * k + 1 < 2 * (k + 1) := hMul ▸ Nat.lt_succ_self (2 * k + 1)
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 hle)
    have hF0 : runawayPhaseSeq N (2 * k) = 1 := by
      unfold runawayPhaseSeq
      rw [(CoreHelpers.natBlt_true_iff).mpr h2kLt, two_mul_mod_two]
      rfl
    have hF1 : runawayPhaseSeq N (2 * k + 1) = -1 := by
      unfold runawayPhaseSeq
      rw [(CoreHelpers.natBlt_true_iff).mpr h2k1Lt, two_mul_succ_mod_two]
      rfl
    rw [hMul]
    change (intSeqPartialSum (runawayPhaseSeq N) (2 * k) + runawayPhaseSeq N (2 * k)) +
      runawayPhaseSeq N (2 * k + 1) = 0
    rw [ih, int_zero_add_eq, hF0, hF1, int_add_neg_cancel]

/-- Unbounded post-cutoff drift of `runawayPhaseSeq N` beyond `2 * (N + 1)`. -/
theorem runawayPhaseSeq_partial_sum_unbounded (N : Nat) :
    ∀ m : Nat, intSeqPartialSum (runawayPhaseSeq N) (2 * (N + 1) + m) = Int.ofNat m
  | 0 => runawayPhaseSeq_partial_sum_even N (N + 1) (Nat.le_refl _)
  | m + 1 => by
    have ih := runawayPhaseSeq_partial_sum_unbounded N m
    change intSeqPartialSum (runawayPhaseSeq N) (2 * (N + 1) + m) +
      runawayPhaseSeq N (2 * (N + 1) + m) = Int.ofNat (m + 1)
    have hGe : 2 * (N + 1) ≤ 2 * (N + 1) + m := Nat.le_add_right _ _
    have hTail : runawayPhaseSeq N (2 * (N + 1) + m) = 1 := by
      unfold runawayPhaseSeq
      rw [(CoreHelpers.natBlt_false_iff).mpr hGe]
      rfl
    rw [ih, hTail]
    rfl

/-- **Boundary 1 (`验 ⊭`, `lorentzian_phase_prefix_cannot_certify`, `0` axioms):**
Via `Becoming.FinitePrefixFirewall`, any finite-`N` prefix-sound monitor `refutes` returns `false`
on the runaway sequence `runawayPhaseSeq N` (whose partial sums diverge linearly past `2*(N+1)`),
and no prefix-closed certificate `cert` can be both sound and complete for `EventuallyZeroPhaseAmp`. -/
theorem lorentzian_phase_prefix_cannot_certify (N : Nat)
    (refutes : List Int → Bool)
    (hSound : ∀ f, EventuallyZeroPhaseAmp f → refutes (takePhasePrefix N f) = false)
    (cert : (Nat → Int) → Prop)
    (hClosed : Closed (fun f g => takePhasePrefix N f = takePhasePrefix N g) cert) :
    refutes (takePhasePrefix N (runawayPhaseSeq N)) = false ∧
    ¬ ((∀ f, EventuallyZeroPhaseAmp f → cert f) ∧ (∀ f, cert f → EventuallyZeroPhaseAmp f)) := by
  have hAgree : takePhasePrefix N (cancellingPhaseSeq N) =
      takePhasePrefix N (runawayPhaseSeq N) := by
    refine takePhasePrefix_eq_of_lt N fun k hk => ?_
    have hkLt : k < 2 * (N + 1) := Nat.lt_trans hk (nat_le_two_mul_succ N)
    have hBlt : Nat.blt k (2 * (N + 1)) = true := (CoreHelpers.natBlt_true_iff).mpr hkLt
    unfold cancellingPhaseSeq runawayPhaseSeq
    rw [hBlt]
    rfl
  have hYes := cancellingPhaseSeq_eventually_zero N
  have hNo := runawayPhaseSeq_not_eventually_zero N
  have hMon := sound_prefix_monitor_passes_bad takePhasePrefix N hAgree hYes refutes hSound
  have hClf := agree_refutes_exact_classifier
    (Agree := fun f g => takePhasePrefix N f = takePhasePrefix N g) hAgree hYes hNo cert hClosed
  exact ⟨hMon, hClf.2.2⟩

/-- Descriptive oscillatory cancellation + manifold survival law independent of `eval : Eval`. -/
def PhaseCancelDescriptiveLaw {Eval : Type} (c : Int) (m : Nat) (_ : Eval) : Prop :=
  (0 : Int) < c →
    intListSum (oscKRBlock 1 m) = 0 ∧
    (0 : Int) < intListSum (oscKRBlock 1 m ++ manifoldPhaseList c (m + 1))

/-- **Boundary 2 (`独 ⊭`, `lorentzian_phase_cancel_not_entails_normative`, `0` axioms):**
Descriptive oscillatory KR cancellation and manifold survival are `ParamIndep` of continuation
significance `sig` and never entail `Becoming.Unrestricted`. -/
theorem lorentzian_phase_cancel_not_entails_normative
    {Pos F : Type} (p₀ : Pos) (f₀ : F) :
    ParamIndep (PhaseCancelDescriptiveLaw (Eval := Pos → Nat → F → Prop) 1) ∧
    ¬ (∀ m sig, PhaseCancelDescriptiveLaw (Eval := Pos → Nat → F → Prop) 1 m sig →
      Becoming.Unrestricted sig) := by
  let law : Nat → (Pos → Nat → F → Prop) → Prop :=
    PhaseCancelDescriptiveLaw (Eval := Pos → Nat → F → Prop) 1
  have hInd : ParamIndep law := fun _ _ _ h => h
  have hWit : law 0 (fun _ _ _ => True) := fun hc =>
    osc_kr_cancellation_manifold_survives 1 1 hc 0 0
  exact ⟨hInd, hInd.cannot_entail hWit ((bounded_in_time_rival (Pos := Pos) (F := F) 0).2 p₀ f₀)⟩

/-- **Boundary 2 Generic Target (`独 ⊭`, `nonabelian_edge_not_entails_target`, `0` axioms):**
Any non-Abelian edge-sector decomposition law independent of `Eval` admits every rival `v₀`
violating `target` and never entails `target`. -/
theorem nonabelian_edge_not_entails_target
    {Eval : Type} (target : Eval → Prop) (v v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (sectors : List (Nat × Nat)) (_ : Eval) => HasNonAbelianSector sectors) ∧
    ¬ (∀ sectors e, HasNonAbelianSector sectors → target e) := by
  let law : List (Nat × Nat) → Eval → Prop :=
    fun sectors _ => HasNonAbelianSector sectors
  have hInd : ParamIndep law := fun _ _ _ h => h
  have hWit : law (nonAbelianGaugeSectors 1 2) v :=
    ⟨(1, 2), .tail _ (.head _), Nat.lt_succ_self 0, Nat.le_refl 2⟩
  exact ⟨hInd, hInd.cannot_entail (v := v) (v₀ := v₀) hWit hFail⟩

end DiscreteCausalSpacetime
