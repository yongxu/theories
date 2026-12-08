import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.EvaluativeIndependence
import Becoming.RelativePosition

/-!
# Coalition Dynamics, Hezong–Lianheng, Cooperative Core, and United Front (`ReflexiveEpistemicGame.CoalitionAndUnitedFront`)

Row `SD1`, Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`,
zero `QuantumOperatorLayer`).

Formalizes multi-party coalition formation, horizontal defection, cooperative core stability,
and United Front strategic isolation in discrete `Init`-only `Nat` arithmetic:
1. **Hezong (`合纵`) Blocking vs. Lianheng (`连横`) Bribe/Split:**
   - `hezong_blocks_hegemon_iff`: a vertical alliance `C` blocks every hegemonic assault up to
     `G.hegemonPower` iff `G.hegemonPower + G.drag ≤ allianceStrength G C`, even when every
     individual ally `[p]` fails to block (`individual_vulnerability_vs_hezong`).
   - `lianheng_bribe_breaks_coalition_iff`: given a coalition split into `pre`, `pivot`, and `post`,
     horizontal inducement within `diploCap` makes `pivot` prefer defection and leaves the residual
     `pre ++ post` unable to block iff `G.coalitionShare pivot < G.outsideOption pivot + diploCap`
     and `allianceStrength G (pre ++ post) < G.hegemonPower + G.drag`.
2. **3-Party Cooperative Coalition Core & Cyclic Betrayal:**
   - `coalition_core_nonempty_iff_no_blocking_pivot`: exact `Nat` Bondareva–Shapley
     characterization showing a 3-party core allocation exists iff none of the five blocking-pivot
     inequalities hold (`HasBlockingPivot`).
   - `empty_core_cyclic_betrayal_witness`: concrete 3-party majority game `(vABC = 3, pairs = 3)`
     whose core is empty and which admits an explicit 3-step bilateral coalition-improving betrayal
     cycle `(2,1,0) →[BC] (0,2,1) →[AC] (1,0,2) →[AB] (2,1,0)` (each step strictly improves the
     two defecting parties at the third party's expense).
3. **United Front (`统一战线`) Principal-Enemy Isolation & Middle-Force Neutralization:**
   - `principal_enemy_isolation_dominates_multi_front` & `swing_neutralization_strictly_improves_margin`:
     under the stylized `UnitedFrontField` load accounting (abstracting away diplomatic isolation
     costs and side-switching risk), isolating the principal enemy and neutralizing the swing/middle
     force strictly shrinks opposing load and widens margin (`united_front_isolation_concrete_witness`).
4. **Evaluative Independence (`独 ⊭`):**
   - `coalition_dominance_not_entails_orientation` & `coalition_evaluative_boundary_witness`:
     mechanistic coalition dominance satisfies `Becoming.EvaluativeIndependence.Independent`
     (`Kernel.Modal.ParamIndep`) by construction (`v`-independent) and never entails normative
     orientation.

## Limitations & Failure Walls (Rule 2)
- Theorems hold inside explicit discrete `Nat` coalition and force-balance models; empirical
  correspondence to historical polities, diplomatic treaties, or real multi-agent coalitions is
  not established inside the formalism (`验 ⊭`, `独 ⊭`).
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.CoalitionAndUnitedFront

open Becoming
open Becoming.Kernel.Modal
open Becoming.EvaluativeIndependence

/-! ## 1. Hezong (Vertical Alliance) vs. Lianheng (Horizontal Split) -/

/-- Discrete multi-party coalition game facing a central hegemon. -/
structure CoalitionGame (P : Type) where
  hegemonPower : Nat
  memberPower : P → Nat
  synergy : Nat
  drag : Nat
  outsideOption : P → Nat
  coalitionShare : P → Nat

/-- Effective vertical alliance strength: pooled member power plus coalition synergy. -/
def allianceStrength {P : Type} (G : CoalitionGame P) (C : List P) : Nat :=
  total C G.memberPower + G.synergy

/-- A vertical alliance `C` blocks every admissible hegemonic assault `attack ≤ G.hegemonPower`
even after paying coordination drag `G.drag`. -/
def HezongBlocksHegemon {P : Type} (G : CoalitionGame P) (C : List P) : Prop :=
  ∀ attack : Nat, attack ≤ G.hegemonPower → attack + G.drag ≤ allianceStrength G C

/-- **Hezong Blocking Threshold (`hezong_blocks_hegemon_iff`, `0` axioms):**
A vertical alliance blocks every admissible assault up to `G.hegemonPower` if and only if
`G.hegemonPower + G.drag ≤ allianceStrength G C`. -/
theorem hezong_blocks_hegemon_iff {P : Type} (G : CoalitionGame P) (C : List P) :
    HezongBlocksHegemon G C ↔ G.hegemonPower + G.drag ≤ allianceStrength G C :=
  ⟨fun hBlock => hBlock G.hegemonPower (Nat.le_refl G.hegemonPower),
   fun hThreshold _ hAdm =>
     Nat.le_trans (Nat.add_le_add_right hAdm G.drag) hThreshold⟩

/-- Named witness showing each member fails individually against `G.hegemonPower` (and every
singleton alliance `[p]` fails to block, even with `G.synergy`) while the pooled vertical alliance
`C` blocks `G.hegemonPower`. -/
structure IndividualVulnerabilityVsHezong {P : Type} (G : CoalitionGame P) (C : List P) : Prop where
  everyMemberVulnerable : ∀ p, p ∈ C → G.memberPower p < G.hegemonPower
  everySingletonFails : ∀ p, p ∈ C → ¬ HezongBlocksHegemon G [p]
  allianceBlocks : HezongBlocksHegemon G C
  nonemptyAlliance : ∃ p, p ∈ C

/-- Whenever every member is weaker than `G.hegemonPower` alone and every singleton `[p]` fails
to reach `G.hegemonPower + G.drag`, yet their pooled strength with synergy covers
`G.hegemonPower + G.drag`, Hezong succeeds where every isolated state fails. -/
theorem individual_vulnerability_vs_hezong {P : Type} (G : CoalitionGame P) (C : List P)
    (hNonempty : ∃ p, p ∈ C)
    (hWeak : ∀ p, p ∈ C → G.memberPower p < G.hegemonPower)
    (hSolo : ∀ p, p ∈ C → G.memberPower p + G.synergy < G.hegemonPower + G.drag)
    (hPool : G.hegemonPower + G.drag ≤ allianceStrength G C) :
    IndividualVulnerabilityVsHezong G C :=
  { everyMemberVulnerable := hWeak
    everySingletonFails := fun p hp hBlock => by
      have hGe : G.hegemonPower + G.drag ≤ G.memberPower p + 0 + G.synergy :=
        (hezong_blocks_hegemon_iff G [p]).mp hBlock
      rw [Nat.add_zero] at hGe
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hSolo p hp) hGe)
    allianceBlocks := (hezong_blocks_hegemon_iff G C).mpr hPool
    nonemptyAlliance := hNonempty }

/-- A horizontal Lianheng split succeeds against pivot `pivot` under diplomatic capacity `diploCap`
when some inducement `b ≤ diploCap` makes defection strictly beat `coalitionShare pivot` AND the
residual alliance `pre ++ post` fails to block the hegemon. -/
def LianhengSplitSucceeds {P : Type} (G : CoalitionGame P)
    (pre post : List P) (pivot : P) (diploCap : Nat) : Prop :=
  ∃ inducement : Nat,
    inducement ≤ diploCap ∧
    G.coalitionShare pivot < G.outsideOption pivot + inducement ∧
    ¬ HezongBlocksHegemon G (pre ++ post)

/-- **Lianheng Bribe/Split Threshold (`lianheng_bribe_breaks_coalition_iff`, `0` axioms):**
A horizontal inducement within `diploCap` breaks the vertical alliance at `pivot` if and only if
maximal inducement beats `pivot`'s coalition share AND removing `pivot` drops residual alliance
strength strictly below `G.hegemonPower + G.drag`. -/
theorem lianheng_bribe_breaks_coalition_iff {P : Type} (G : CoalitionGame P)
    (pre post : List P) (pivot : P) (diploCap : Nat) :
    LianhengSplitSucceeds G pre post pivot diploCap ↔
      G.coalitionShare pivot < G.outsideOption pivot + diploCap ∧
      allianceStrength G (pre ++ post) < G.hegemonPower + G.drag := by
  constructor
  · rintro ⟨inducement, hCap, hBribe, hNotBlock⟩
    have hShare : G.coalitionShare pivot < G.outsideOption pivot + diploCap :=
      Nat.lt_of_lt_of_le hBribe (Nat.add_le_add_left hCap (G.outsideOption pivot))
    have hFail : allianceStrength G (pre ++ post) < G.hegemonPower + G.drag :=
      match Nat.lt_or_ge (allianceStrength G (pre ++ post)) (G.hegemonPower + G.drag) with
      | .inl hLt => hLt
      | .inr hGe => absurd ((hezong_blocks_hegemon_iff G (pre ++ post)).mpr hGe) hNotBlock
    exact ⟨hShare, hFail⟩
  · rintro ⟨hShare, hFail⟩
    refine ⟨diploCap, Nat.le_refl diploCap, hShare, ?_⟩
    intro hBlock
    have hGe : G.hegemonPower + G.drag ≤ allianceStrength G (pre ++ post) :=
      (hezong_blocks_hegemon_iff G (pre ++ post)).mp hBlock
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hFail hGe)

/-! ## 2. 3-Party Cooperative Coalition Core & Cyclic Betrayal -/

/-- Characteristic-function 3-party coalition game over `{A, B, C}` in `Nat`. -/
structure ThreePartyCoalitionGame where
  vA : Nat
  vB : Nat
  vC : Nat
  vAB : Nat
  vAC : Nat
  vBC : Nat
  vABC : Nat

/-- Core membership for an integer allocation `(xA, xB, xC)` in `ThreePartyCoalitionGame`. -/
structure InThreePartyCore (G : ThreePartyCoalitionGame) (xA xB xC : Nat) : Prop where
  efficient : xA + xB + xC = G.vABC
  irA : G.vA ≤ xA
  irB : G.vB ≤ xB
  irC : G.vC ≤ xC
  pairAB : G.vAB ≤ xA + xB
  pairAC : G.vAC ≤ xA + xC
  pairBC : G.vBC ≤ xB + xC

/-- Named structural obstruction (`HasBlockingPivot`) representing the five Bondareva–Shapley
blocking conditions on a 3-party game. -/
structure HasBlockingPivot (G : ThreePartyCoalitionGame) : Prop where
  blocked :
    G.vABC < G.vA + G.vB + G.vC ∨
    G.vABC < G.vAB + G.vC ∨
    G.vABC < G.vAC + G.vB ∨
    G.vABC < G.vBC + G.vA ∨
    2 * G.vABC < G.vAB + G.vAC + G.vBC

theorem add3_zip (a₁ a₂ a₃ b₁ b₂ b₃ : Nat) :
    (a₁ + a₂ + a₃) + (b₁ + b₂ + b₃) = (a₁ + b₁) + (a₂ + b₂) + (a₃ + b₃) := by
  rw [Nat.add_assoc a₁ a₂ a₃, Nat.add_assoc b₁ b₂ b₃]
  rw [Nat.add_add_add_comm a₁ (a₂ + a₃) b₁ (b₂ + b₃)]
  rw [Nat.add_add_add_comm a₂ a₃ b₂ b₃, ← Nat.add_assoc, ← Nat.add_assoc]

theorem add3_rot (a b c : Nat) : b + c + a = a + b + c := by
  rw [Nat.add_comm (b + c) a, Nat.add_assoc]

theorem add3_rev (a b c : Nat) : c + b + a = a + b + c := by
  rw [Nat.add_comm c b]
  exact add3_rot a b c

theorem add3_double (a b c : Nat) :
    (a + b) + (a + c) + (b + c) = (a + b + c) + (a + b + c) := by
  calc (a + b) + (a + c) + (b + c)
      = (a + b) + (c + a) + (b + c) := by rw [Nat.add_comm a c]
    _ = (a + b) + (b + c) + (c + a) := by rw [Nat.add_right_comm (a + b) (c + a) (b + c)]
    _ = (a + b + c) + (b + c + a) := (add3_zip a b c b c a).symm
    _ = (a + b + c) + (a + b + c) := by rw [add3_rot a b c]

/-- Constructive 3-box allocator: whenever `lA ≤ uA`, `lB ≤ uB`, `lC ≤ uC`, and
`lA + lB + lC ≤ V ≤ uA + uB + uC`, produces `(xA, xB, xC)` summing to `V` within all bounds. -/
theorem three_interval_sum_exists {lA uA lB uB lC uC V : Nat}
    (hA : lA ≤ uA) (hB : lB ≤ uB) (hC : lC ≤ uC)
    (hLow : lA + lB + lC ≤ V) (hHigh : V ≤ uA + uB + uC) :
    ∃ xA xB xC : Nat,
      xA + xB + xC = V ∧ lA ≤ xA ∧ xA ≤ uA ∧ lB ≤ xB ∧ xB ≤ uB ∧ lC ≤ xC ∧ xC ≤ uC := by
  let sA := uA - lA
  let sB := uB - lB
  let sC := uC - lC
  let rem0 := V - (lA + lB + lC)
  let dA := CoreHelpers.natMin sA rem0
  let rem1 := rem0 - dA
  let dB := CoreHelpers.natMin sB rem1
  let rem2 := rem1 - dB
  let dC := CoreHelpers.natMin sC rem2
  have hsA : lA + sA = uA := Naturals.add_sub_of_le hA
  have hsB : lB + sB = uB := Naturals.add_sub_of_le hB
  have hsC : lC + sC = uC := Naturals.add_sub_of_le hC
  have hSumLowRem : (lA + lB + lC) + rem0 = V := Naturals.add_sub_of_le hLow
  have hCap : rem0 ≤ sA + sB + sC := by
    apply Naturals.le_of_add_le_add_left (k := lA + lB + lC)
    rw [hSumLowRem]
    have hEqU : (lA + lB + lC) + (sA + sB + sC) = uA + uB + uC := by
      calc (lA + lB + lC) + (sA + sB + sC)
          = (lA + sA) + (lB + sB) + (lC + sC) := add3_zip lA lB lC sA sB sC
        _ = uA + uB + uC := by rw [hsA, hsB, hsC]
    rw [hEqU]
    exact hHigh
  have hdALeRem : dA ≤ rem0 := CoreHelpers.natMin_le_right sA rem0
  have hdALeS : dA ≤ sA := CoreHelpers.natMin_le_left sA rem0
  have hRem1Sum : dA + rem1 = rem0 := Naturals.add_sub_of_le hdALeRem
  have hdBLeRem : dB ≤ rem1 := CoreHelpers.natMin_le_right sB rem1
  have hdBLeS : dB ≤ sB := CoreHelpers.natMin_le_left sB rem1
  have hRem2Sum : dB + rem2 = rem1 := Naturals.add_sub_of_le hdBLeRem
  have hdCLeS : dC ≤ sC := CoreHelpers.natMin_le_left sC rem2
  have hRem2LeCap : rem2 ≤ sC := by
    match Nat.decLe sA rem0 with
    | isTrue hSA =>
      have hdAEq : dA = sA := CoreHelpers.natMin_eq_left hSA
      have hRem1Le : rem1 ≤ sB + sC := by
        apply Becoming.le_of_add_le_add_right sA
        rw [Nat.add_comm rem1 sA, ← hdAEq, hRem1Sum, Nat.add_comm (sB + sC) dA, hdAEq]
        rw [Nat.add_assoc] at hCap
        exact hCap
      match Nat.decLe sB rem1 with
      | isTrue hSB =>
        have hdBEq : dB = sB := CoreHelpers.natMin_eq_left hSB
        apply Becoming.le_of_add_le_add_right sB
        rw [Nat.add_comm rem2 sB, ← hdBEq, hRem2Sum, Nat.add_comm sC dB, hdBEq]
        exact hRem1Le
      | isFalse hNotSB =>
        have hRem1Lt : rem1 < sB := Nat.gt_of_not_le hNotSB
        have hdBEq : dB = rem1 := CoreHelpers.natMin_eq_right (Nat.le_of_lt hRem1Lt)
        have hRem2Zero : rem2 = 0 := by
          show rem1 - dB = 0
          rw [hdBEq]
          exact Nat.sub_self rem1
        rw [hRem2Zero]
        exact Nat.zero_le sC
    | isFalse hNotSA =>
      have hRem0Lt : rem0 < sA := Nat.gt_of_not_le hNotSA
      have hdAEq : dA = rem0 := CoreHelpers.natMin_eq_right (Nat.le_of_lt hRem0Lt)
      have hRem1Zero : rem1 = 0 := by
        show rem0 - dA = 0
        rw [hdAEq]
        exact Nat.sub_self rem0
      have hdBZero : dB = 0 := by
        show CoreHelpers.natMin sB rem1 = 0
        rw [hRem1Zero]
        exact CoreHelpers.natMin_eq_right (Nat.zero_le sB)
      have hRem2Zero : rem2 = 0 := by
        show rem1 - dB = 0
        rw [hRem1Zero, hdBZero]
      rw [hRem2Zero]
      exact Nat.zero_le sC
  have hdCEq : dC = rem2 := CoreHelpers.natMin_eq_right hRem2LeCap
  have hDSum : dA + dB + dC = rem0 := by
    rw [hdCEq, Nat.add_assoc, hRem2Sum, hRem1Sum]
  refine ⟨lA + dA, lB + dB, lC + dC, ?_,
    Nat.le_add_right lA dA, Nat.le_trans (Nat.add_le_add_left hdALeS lA) (Nat.le_of_eq hsA),
    Nat.le_add_right lB dB, Nat.le_trans (Nat.add_le_add_left hdBLeS lB) (Nat.le_of_eq hsB),
    Nat.le_add_right lC dC, Nat.le_trans (Nat.add_le_add_left hdCLeS lC) (Nat.le_of_eq hsC)⟩
  calc (lA + dA) + (lB + dB) + (lC + dC)
      = (lA + lB + lC) + (dA + dB + dC) := (add3_zip lA lB lC dA dB dC).symm
    _ = (lA + lB + lC) + rem0 := by rw [hDSum]
    _ = V := hSumLowRem

/-- **Coalition Core Non-Emptiness Criterion (`coalition_core_nonempty_iff_no_blocking_pivot`, `0` axioms):**
A 3-party coalition game admits an exact integer Core allocation `(xA, xB, xC)` if and only if
none of the five Bondareva–Shapley blocking-pivot conditions hold. -/
theorem coalition_core_nonempty_iff_no_blocking_pivot (G : ThreePartyCoalitionGame) :
    (∃ xA xB xC : Nat, InThreePartyCore G xA xB xC) ↔ ¬ HasBlockingPivot G := by
  constructor
  · rintro ⟨xA, xB, xC, hCore⟩ ⟨hBlock⟩
    rcases hBlock with h1 | h2 | h3 | h4 | h5
    · have hSum : G.vA + G.vB + G.vC ≤ G.vABC := by
        rw [← hCore.efficient]
        exact Nat.add_le_add (Nat.add_le_add hCore.irA hCore.irB) hCore.irC
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 hSum)
    · have hSum : G.vAB + G.vC ≤ G.vABC := by
        rw [← hCore.efficient]
        exact Nat.add_le_add hCore.pairAB hCore.irC
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 hSum)
    · have hSum : G.vAC + G.vB ≤ G.vABC := by
        rw [← hCore.efficient, Nat.add_right_comm xA xB xC]
        exact Nat.add_le_add hCore.pairAC hCore.irB
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h3 hSum)
    · have hSum : G.vBC + G.vA ≤ G.vABC := by
        have hEq : xB + xC + xA = G.vABC := by
          rw [← hCore.efficient]
          exact add3_rot xA xB xC
        rw [← hEq]
        exact Nat.add_le_add hCore.pairBC hCore.irA
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h4 hSum)
    · have hSum : G.vAB + G.vAC + G.vBC ≤ 2 * G.vABC := by
        have hTwo : (xA + xB) + (xA + xC) + (xB + xC) = 2 * G.vABC := by
          calc (xA + xB) + (xA + xC) + (xB + xC)
              = (xA + xB + xC) + (xA + xB + xC) := add3_double xA xB xC
            _ = G.vABC + G.vABC := by rw [hCore.efficient]
            _ = 2 * G.vABC := (Naturals.two_mul G.vABC).symm
        rw [← hTwo]
        exact Nat.add_le_add (Nat.add_le_add hCore.pairAB hCore.pairAC) hCore.pairBC
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h5 hSum)
  · intro hNoBlock
    have hLow : G.vA + G.vB + G.vC ≤ G.vABC :=
      match Nat.lt_or_ge G.vABC (G.vA + G.vB + G.vC) with
      | .inl hLt => absurd ⟨Or.inl hLt⟩ hNoBlock
      | .inr hGe => hGe
    have hAB_C : G.vAB + G.vC ≤ G.vABC :=
      match Nat.lt_or_ge G.vABC (G.vAB + G.vC) with
      | .inl hLt => absurd ⟨Or.inr (Or.inl hLt)⟩ hNoBlock
      | .inr hGe => hGe
    have hAC_B : G.vAC + G.vB ≤ G.vABC :=
      match Nat.lt_or_ge G.vABC (G.vAC + G.vB) with
      | .inl hLt => absurd ⟨Or.inr (Or.inr (Or.inl hLt))⟩ hNoBlock
      | .inr hGe => hGe
    have hBC_A : G.vBC + G.vA ≤ G.vABC :=
      match Nat.lt_or_ge G.vABC (G.vBC + G.vA) with
      | .inl hLt => absurd ⟨Or.inr (Or.inr (Or.inr (Or.inl hLt)))⟩ hNoBlock
      | .inr hGe => hGe
    have hPairs : G.vAB + G.vAC + G.vBC ≤ 2 * G.vABC :=
      match Nat.lt_or_ge (2 * G.vABC) (G.vAB + G.vAC + G.vBC) with
      | .inl hLt => absurd ⟨Or.inr (Or.inr (Or.inr (Or.inr hLt)))⟩ hNoBlock
      | .inr hGe => hGe
    have hBCLe : G.vBC ≤ G.vABC := Nat.le_trans (Nat.le_add_right G.vBC G.vA) hBC_A
    have hACLe : G.vAC ≤ G.vABC := Nat.le_trans (Nat.le_add_right G.vAC G.vB) hAC_B
    have hABLe : G.vAB ≤ G.vABC := Nat.le_trans (Nat.le_add_right G.vAB G.vC) hAB_C
    have hA : G.vA ≤ G.vABC - G.vBC := Naturals.le_sub_of_add_le hBC_A
    have hB : G.vB ≤ G.vABC - G.vAC := Naturals.le_sub_of_add_le hAC_B
    have hC : G.vC ≤ G.vABC - G.vAB := Naturals.le_sub_of_add_le hAB_C
    have hHigh : G.vABC ≤ (G.vABC - G.vBC) + (G.vABC - G.vAC) + (G.vABC - G.vAB) := by
      apply Becoming.le_of_add_le_add_right (G.vBC + G.vAC + G.vAB)
      have hAddBack :
          ((G.vABC - G.vBC) + (G.vABC - G.vAC) + (G.vABC - G.vAB)) + (G.vBC + G.vAC + G.vAB) =
            G.vABC + G.vABC + G.vABC := by
        calc ((G.vABC - G.vBC) + (G.vABC - G.vAC) + (G.vABC - G.vAB)) + (G.vBC + G.vAC + G.vAB)
            = ((G.vABC - G.vBC) + G.vBC) + ((G.vABC - G.vAC) + G.vAC) + ((G.vABC - G.vAB) + G.vAB) :=
              add3_zip (G.vABC - G.vBC) (G.vABC - G.vAC) (G.vABC - G.vAB) G.vBC G.vAC G.vAB
          _ = G.vABC + G.vABC + G.vABC := by
              rw [Naturals.sub_add_cancel hBCLe, Naturals.sub_add_cancel hACLe,
                Naturals.sub_add_cancel hABLe]
      rw [hAddBack]
      have hReord : G.vABC + (G.vBC + G.vAC + G.vAB) = G.vABC + (G.vAB + G.vAC + G.vBC) := by
        rw [add3_rev G.vAB G.vAC G.vBC]
      rw [hReord]
      have hThree : G.vABC + 2 * G.vABC = G.vABC + G.vABC + G.vABC := by
        rw [Naturals.two_mul, Nat.add_assoc]
      rw [← hThree]
      exact Nat.add_le_add_left hPairs G.vABC
    rcases three_interval_sum_exists hA hB hC hLow hHigh with
      ⟨xA, xB, xC, hEff, hIrA, hxAU, hIrB, hxBU, hIrC, hxCU⟩
    refine ⟨xA, xB, xC, {
      efficient := hEff
      irA := hIrA
      irB := hIrB
      irC := hIrC
      pairAB := by
        have hSumC : G.vAB + xC ≤ G.vABC :=
          Nat.le_trans (Nat.add_le_add_left hxCU G.vAB) (Nat.le_of_eq (Naturals.add_sub_of_le hABLe))
        apply Becoming.le_of_add_le_add_right xC
        rw [hEff]
        exact hSumC
      pairAC := by
        have hSumB : G.vAC + xB ≤ G.vABC :=
          Nat.le_trans (Nat.add_le_add_left hxBU G.vAC) (Nat.le_of_eq (Naturals.add_sub_of_le hACLe))
        apply Becoming.le_of_add_le_add_right xB
        have hRe : xA + xC + xB = G.vABC := by rw [← hEff]; exact Nat.add_right_comm xA xC xB
        rw [hRe]
        exact hSumB
      pairBC := by
        have hSumA : G.vBC + xA ≤ G.vABC :=
          Nat.le_trans (Nat.add_le_add_left hxAU G.vBC) (Nat.le_of_eq (Naturals.add_sub_of_le hBCLe))
        apply Becoming.le_of_add_le_add_right xA
        have hRe : xB + xC + xA = G.vABC := by rw [← hEff]; exact add3_rot xA xB xC
        rw [hRe]
        exact hSumA
    }⟩

/-- Concrete 3-party majority-capture game: grand coalition yields `3`, while any 2 of 3 players
capture the entire `3`. -/
def majorityCyclicGame : ThreePartyCoalitionGame where
  vA := 0
  vB := 0
  vC := 0
  vAB := 3
  vAC := 3
  vBC := 3
  vABC := 3

/-- Named witness showing `majorityCyclicGame` has an empty Core, every efficient allocation is
strictly blocked by some pair, and an explicit 3-step Pareto-improving betrayal cycle exists. -/
structure EmptyCoreCyclicBetrayalWitness : Prop where
  blockingPivotHolds : HasBlockingPivot majorityCyclicGame
  coreIsEmpty : ¬ ∃ xA xB xC : Nat, InThreePartyCore majorityCyclicGame xA xB xC
  everyAllocationBlocked : ∀ xA xB xC : Nat, xA + xB + xC = 3 →
    xA + xB < 3 ∨ xA + xC < 3 ∨ xB + xC < 3
  cycleStepBC : let a0 := (2, 1, 0); let a1 := (0, 2, 1)
    a0.1 + a0.2.1 + a0.2.2 = 3 ∧ a1.1 + a1.2.1 + a1.2.2 = 3 ∧
    a0.2.1 < a1.2.1 ∧ a0.2.2 < a1.2.2
  cycleStepAC : let a1 := (0, 2, 1); let a2 := (1, 0, 2)
    a1.1 + a1.2.1 + a1.2.2 = 3 ∧ a2.1 + a2.2.1 + a2.2.2 = 3 ∧
    a1.1 < a2.1 ∧ a1.2.2 < a2.2.2
  cycleStepAB : let a2 := (1, 0, 2); let a0 := (2, 1, 0)
    a2.1 + a2.2.1 + a2.2.2 = 3 ∧ a0.1 + a0.2.1 + a0.2.2 = 3 ∧
    a2.1 < a0.1 ∧ a2.2.1 < a0.2.1

/-- **3-Party Empty-Core Cyclic Betrayal Witness (`empty_core_cyclic_betrayal_witness`, `0` axioms):**
Establishes Core emptiness and a 3-cycle of strict bilateral betrayals in `majorityCyclicGame`. -/
theorem empty_core_cyclic_betrayal_witness : EmptyCoreCyclicBetrayalWitness := by
  have hBlock : HasBlockingPivot majorityCyclicGame :=
    ⟨Or.inr (Or.inr (Or.inr (Or.inr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))))))))))⟩
  have hEmpty : ¬ ∃ xA xB xC : Nat, InThreePartyCore majorityCyclicGame xA xB xC :=
    fun hEx => ((coalition_core_nonempty_iff_no_blocking_pivot majorityCyclicGame).mp hEx) hBlock
  have hEvery : ∀ xA xB xC : Nat, xA + xB + xC = 3 →
      xA + xB < 3 ∨ xA + xC < 3 ∨ xB + xC < 3 := by
    intro xA xB xC hSum
    match Nat.lt_or_ge (xA + xB) 3 with
    | .inl h1 => exact Or.inl h1
    | .inr hGe1 =>
      match Nat.lt_or_ge (xA + xC) 3 with
      | .inl h2 => exact Or.inr (Or.inl h2)
      | .inr hGe2 =>
        match Nat.lt_or_ge (xB + xC) 3 with
        | .inl h3 => exact Or.inr (Or.inr h3)
        | .inr hGe3 =>
          exfalso
          have hDouble : 9 ≤ (xA + xB) + (xA + xC) + (xB + xC) :=
            Nat.add_le_add (Nat.add_le_add hGe1 hGe2) hGe3
          have hSix : (xA + xB) + (xA + xC) + (xB + xC) = 6 := by
            calc (xA + xB) + (xA + xC) + (xB + xC)
                = (xA + xB + xC) + (xA + xB + xC) := add3_double xA xB xC
              _ = 3 + 3 := by rw [hSum]
              _ = 6 := rfl
          rw [hSix] at hDouble
          exact Nat.not_succ_le_zero 2 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
              (Nat.le_of_succ_le_succ hDouble))))))
  exact {
    blockingPivotHolds := hBlock
    coreIsEmpty := hEmpty
    everyAllocationBlocked := hEvery
    cycleStepBC := ⟨rfl, rfl, Nat.lt_succ_self 1, Nat.lt_succ_self 0⟩
    cycleStepAC := ⟨rfl, rfl, Nat.lt_succ_self 0, Nat.lt_succ_self 1⟩
    cycleStepAB := ⟨rfl, rfl, Nat.lt_succ_self 1, Nat.lt_succ_self 0⟩
  }

/-! ## 3. United Front: Principal-Enemy Isolation & Swing Neutralization -/

/-- Strategic field for United Front alignment (`统一战线`): our force against a principal
adversary, a secondary rival, and a swing/middle force, plus potential gain from winning the middle. -/
structure UnitedFrontField where
  ourForce : Nat
  principalEnemy : Nat
  secondaryRival : Nat
  middleForce : Nat
  allyBonus : Nat

/-- Strategic stance on the United Front field. -/
inductive UnitedFrontStance where
  | multiFront
  | neutralizeMiddle
  | isolatePrincipal
  | winMiddle

/-- Active opposing load faced by the protagonist under each stance. -/
def opposingLoad (F : UnitedFrontField) : UnitedFrontStance → Nat
  | .multiFront => F.principalEnemy + F.secondaryRival + F.middleForce
  | .neutralizeMiddle => F.principalEnemy + F.secondaryRival
  | .isolatePrincipal => F.principalEnemy
  | .winMiddle => F.principalEnemy

/-- Effective protagonist coalition force under each stance. -/
def effectiveForce (F : UnitedFrontField) : UnitedFrontStance → Nat
  | .multiFront => F.ourForce
  | .neutralizeMiddle => F.ourForce
  | .isolatePrincipal => F.ourForce
  | .winMiddle => F.ourForce + F.allyBonus

/-- Cross-added `Nat` strategic margin superiority: `(oursA, loadA)` strictly beats
`(oursB, loadB)` when `oursB + loadA < oursA + loadB`. -/
def MarginBeats (oursA loadA oursB loadB : Nat) : Prop :=
  oursB + loadA < oursA + loadB

/-- Named witness for United Front principal-enemy isolation dominating multi-front confrontation. -/
structure IsolationDominatesWitness (F : UnitedFrontField) : Prop where
  loadStrictlyReduced : opposingLoad F .isolatePrincipal < opposingLoad F .multiFront
  marginStrictlyImproved :
    MarginBeats (effectiveForce F .isolatePrincipal) (opposingLoad F .isolatePrincipal)
      (effectiveForce F .multiFront) (opposingLoad F .multiFront)
  flipsDefeatToDominance :
    F.principalEnemy ≤ F.ourForce →
    F.ourForce < F.principalEnemy + F.secondaryRival + F.middleForce →
    opposingLoad F .isolatePrincipal ≤ effectiveForce F .isolatePrincipal ∧
    effectiveForce F .multiFront < opposingLoad F .multiFront

/-- **Principal-Enemy Isolation Dominates Multi-Front (`principal_enemy_isolation_dominates_multi_front`, `0` axioms):**
Whenever any secondary rival or swing force exists (`0 < F.secondaryRival + F.middleForce`),
isolating the principal enemy strictly lowers opposing load, strictly improves strategic margin,
and flips multi-front inferiority into local dominance whenever `F.principalEnemy ≤ F.ourForce`. -/
theorem principal_enemy_isolation_dominates_multi_front (F : UnitedFrontField)
    (hExtra : 0 < F.secondaryRival + F.middleForce) :
    IsolationDominatesWitness F := by
  have hLoad : opposingLoad F .isolatePrincipal < opposingLoad F .multiFront := by
    show F.principalEnemy < F.principalEnemy + F.secondaryRival + F.middleForce
    rw [Nat.add_assoc]
    exact Nat.lt_add_of_pos_right hExtra
  have hMargin :
      MarginBeats (effectiveForce F .isolatePrincipal) (opposingLoad F .isolatePrincipal)
        (effectiveForce F .multiFront) (opposingLoad F .multiFront) := by
    show F.ourForce + F.principalEnemy <
      F.ourForce + (F.principalEnemy + F.secondaryRival + F.middleForce)
    exact Nat.add_lt_add_left hLoad F.ourForce
  exact {
    loadStrictlyReduced := hLoad
    marginStrictlyImproved := hMargin
    flipsDefeatToDominance := fun hWin hLose => ⟨hWin, hLose⟩
  }

/-- Named witness for middle/swing-force neutralization strictly improving strategic margin. -/
structure SwingNeutralizationWitness (F : UnitedFrontField) : Prop where
  loadDropsByMiddle : opposingLoad F .neutralizeMiddle < opposingLoad F .multiFront
  neutralizeBeatsMultiFront :
    MarginBeats (effectiveForce F .neutralizeMiddle) (opposingLoad F .neutralizeMiddle)
      (effectiveForce F .multiFront) (opposingLoad F .multiFront)
  winningMiddleAmplifies :
    0 < F.allyBonus →
    MarginBeats (effectiveForce F .winMiddle) (opposingLoad F .winMiddle)
      (effectiveForce F .isolatePrincipal) (opposingLoad F .isolatePrincipal)

/-- **Swing Neutralization Strictly Improves Margin (`swing_neutralization_strictly_improves_margin`, `0` axioms):**
Whenever `0 < F.middleForce`, neutralizing the swing/middle force strictly drops opposing load and
strictly improves strategic margin over multi-front confrontation; additionally winning `allyBonus > 0`
strictly widens the margin beyond pure isolation. -/
theorem swing_neutralization_strictly_improves_margin (F : UnitedFrontField)
    (hSwing : 0 < F.middleForce) :
    SwingNeutralizationWitness F := by
  have hLoad : opposingLoad F .neutralizeMiddle < opposingLoad F .multiFront := by
    show F.principalEnemy + F.secondaryRival < F.principalEnemy + F.secondaryRival + F.middleForce
    exact Nat.lt_add_of_pos_right hSwing
  have hMargin :
      MarginBeats (effectiveForce F .neutralizeMiddle) (opposingLoad F .neutralizeMiddle)
        (effectiveForce F .multiFront) (opposingLoad F .multiFront) :=
    Nat.add_lt_add_left hLoad F.ourForce
  exact {
    loadDropsByMiddle := hLoad
    neutralizeBeatsMultiFront := hMargin
    winningMiddleAmplifies := fun hBonus => by
      show F.ourForce + F.principalEnemy < (F.ourForce + F.allyBonus) + F.principalEnemy
      rw [Nat.add_right_comm F.ourForce F.allyBonus F.principalEnemy]
      exact Nat.lt_add_of_pos_right hBonus
  }

/-- Concrete United Front field: `ourForce = 5`, `principalEnemy = 3`, `secondaryRival = 3`,
`middleForce = 2`, `allyBonus = 1`. -/
def concreteUnitedFront : UnitedFrontField where
  ourForce := 5
  principalEnemy := 3
  secondaryRival := 3
  middleForce := 2
  allyBonus := 1

/-- Named concrete witness uniting principal-enemy isolation and swing neutralization on
`concreteUnitedFront`. -/
structure ConcreteUnitedFrontWitness : Prop where
  isolation : IsolationDominatesWitness concreteUnitedFront
  swing : SwingNeutralizationWitness concreteUnitedFront
  multiFrontLoses : effectiveForce concreteUnitedFront .multiFront < opposingLoad concreteUnitedFront .multiFront
  isolationWins : opposingLoad concreteUnitedFront .isolatePrincipal ≤ effectiveForce concreteUnitedFront .isolatePrincipal

/-- **Concrete Inhabited United Front Witness (`united_front_isolation_concrete_witness`, `0` axioms):**
Proves on `concreteUnitedFront` (`5` vs `3+3+2=8`) that multi-front fails while neutralizing swing
forces improves margin and isolating the principal enemy (`3 ≤ 5`) wins decisively. -/
theorem united_front_isolation_concrete_witness : ConcreteUnitedFrontWitness :=
  { isolation := principal_enemy_isolation_dominates_multi_front concreteUnitedFront
      (Nat.succ_le_succ (Nat.zero_le 4))
    swing := swing_neutralization_strictly_improves_margin concreteUnitedFront
      (Nat.succ_le_succ (Nat.zero_le 1))
    multiFrontLoses := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))))
    isolationWins := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))) }

/-! ## 4. Evaluative Independence Boundary (`独 ⊭`, `ParamIndep`) -/

/-- Canonical coalition-and-United-Front dynamics bundle independent of any normative parameter `V`. -/
structure CoalitionDynamicsCore where
  unitedField : UnitedFrontField
  extraPos : 0 < unitedField.secondaryRival + unitedField.middleForce
  middlePos : 0 < unitedField.middleForce
  principalWorthy : unitedField.principalEnemy ≤ unitedField.ourForce

/-- Canonical inhabited `CoalitionDynamicsCore`. -/
def canonicalCoalitionCore : CoalitionDynamicsCore where
  unitedField := concreteUnitedFront
  extraPos := Nat.succ_le_succ (Nat.zero_le 4)
  middlePos := Nat.succ_le_succ (Nat.zero_le 1)
  principalWorthy := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))

/-- Mechanistic coalition dominance law over `CoalitionDynamicsCore`, parameterized vacuously by
an evaluative orientation `v : V`. -/
def coalitionCoreLaw {V : Type} (core : CoalitionDynamicsCore) (_ : V) : Prop :=
  IsolationDominatesWitness core.unitedField ∧
  SwingNeutralizationWitness core.unitedField ∧
  EmptyCoreCyclicBetrayalWitness

theorem canonicalCoalitionCore_holds {V : Type} (v : V) :
    coalitionCoreLaw canonicalCoalitionCore v :=
  ⟨principal_enemy_isolation_dominates_multi_front canonicalCoalitionCore.unitedField canonicalCoalitionCore.extraPos,
   swing_neutralization_strictly_improves_margin canonicalCoalitionCore.unitedField canonicalCoalitionCore.middlePos,
   empty_core_cyclic_betrayal_witness⟩

/-- Mechanistic coalition dominance satisfies `Becoming.EvaluativeIndependence.Independent`
(`Kernel.Modal.ParamIndep`). -/
theorem coalition_mechanics_param_indep {V : Type} :
    EvaluativeIndependence.Independent (coalitionCoreLaw (V := V)) :=
  fun _ _ _ h => h

/-- **Evaluative Non-Entailment (`coalition_dominance_not_entails_orientation`, `0` axioms):**
Routed through `Becoming.EvaluativeIndependence.Independent.cannot_entail` (`ParamIndep`):
mechanistic coalition dominance and United Front force advantage never entail any normative
orientation `Target : V → Prop` admitting a counter-parameter `v₀`. -/
theorem coalition_dominance_not_entails_orientation {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ core v, coalitionCoreLaw core v → Target v) :=
  (coalition_mechanics_param_indep (V := V)).cannot_entail
    (canonicalCoalitionCore_holds v₀) hFails

/-- Named boundary witness (Gate 3b) for `独 ⊭` over coalition dominance. -/
structure CoalitionEvaluativeBoundary (V : Type) (Target : V → Prop) (v₀ : V) : Prop where
  paramIndep : EvaluativeIndependence.Independent (coalitionCoreLaw (V := V))
  mechanicsHolds : coalitionCoreLaw canonicalCoalitionCore v₀
  admitsRival : coalitionCoreLaw canonicalCoalitionCore v₀ ∧ ¬ Target v₀
  cannotEntail : ¬ (∀ core v, coalitionCoreLaw core v → Target v)

/-- **Evaluative Boundary Witness (`coalition_evaluative_boundary_witness`, `0` axioms):**
Establishes `CoalitionEvaluativeBoundary` via `Independent.admits_rival` and
`coalition_dominance_not_entails_orientation`. -/
theorem coalition_evaluative_boundary_witness {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    CoalitionEvaluativeBoundary V Target v₀ :=
  { paramIndep := coalition_mechanics_param_indep
    mechanicsHolds := canonicalCoalitionCore_holds v₀
    admitsRival :=
      (coalition_mechanics_param_indep (V := V)).admits_rival
        (canonicalCoalitionCore_holds v₀) hFails
    cannotEntail := coalition_dominance_not_entails_orientation Target hFails }

end ReflexiveEpistemicGame.CoalitionAndUnitedFront
