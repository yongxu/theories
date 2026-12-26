import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Continuation
import Dao.Core.Structure.CausalCompression
import Dao.Core.Structure.Vocabulary

set_option autoImplicit false
set_option genInjectivity false

/-!
# Total-Cost Phase Map for Multi-Speaker Communication

**Main theorem.** `twoSpeedDominatesBothInMixedRegime`: when cache lookup beats compositional wire cost, cache savings exceed initialization and churn maintenance, and compositional grammar beats the opaque table, the two-speed hybrid strictly beats both.

Parameterized lifecycle cost model comparing four
communication architectures across wire, learning, grounding, repair, and strategic-distortion
costs:

1. `opaqueNiche`: flat per-entry opaque code table optimized for a single stationary niche.
2. `flatQuotient`: flat causal quotient table merging equivalent states without composition.
3. `pureCompositional`: rooted compositional grammar (`m` roots, combination rule cost, depth `k`).
4. `twoSpeedHybrid`: cached stationary core paired with a compositional grammar for novel tail.

Six parameterized phase-map theorems and sharp countermodels (no hardcoded toy `decide` proofs
passed off as general results):
1. `stationaryNicheSelectsOpaque`: exact iff + sufficient core-use threshold where `opaqueNiche`
   strictly beats `pureCompositional` when drift, shifts, and novel queries vanish.
2. `combinatorialNoveltyBeatsFlatQuotient`: when root+rule+depth cost falls below combinatorial
   table cardinality `m^k`, `pureCompositional` strictly beats both `opaqueNiche` and
   `flatQuotient` on learning + grounding burden. Separate theorems restate
   `Vocabulary.tracesToRoots` with `Vocabulary.sharedVocabulary`, and
   `CausalCompression.alphaRepresentationInvariance` (`compositionalRelabellingPreserves`); they do
   not enter the cost comparison.
3. `driftAndShiftFlipToCompositional`: exact joint `driftSteps + shiftSteps` iff phase boundary
   generalizing the single-parameter drift threshold via `coalescenceLeverageThresholdIff`.
4. `strategicConflictForcesDistortionFloor`: the message map is defined to be constant when
   `probe < 2 * bias` and faithful otherwise, and distortion is defined as `2 * bias - probe`.
   What follows from each case is proved: `Observation.FiberSplit` and loss of `IsCausalQuotient`
   in the first, `CausalEquiv` in the second. No sender who chooses messages is modelled.
5. `twoSpeedDominatesBothInMixedRegime`: sufficient mixed-regime conditions (one is that
   `pureCompositional` already beats `opaqueNiche`) under which
   `twoSpeedHybrid` strictly beats both `opaqueNiche` and `pureCompositional`.
6. `twoSpeedLosesWhenMaintenanceExceedsSavings`: sharp countertheorem characterizing when small
   core traffic, zero wire savings, or high cache maintenance makes `pureCompositional` strictly
   beat `twoSpeedHybrid`.

Not proved: whether any concrete empirical stream realizes given cost weights or satisfies the
strategic conflict bound.
-/

namespace Dao.Core.Communication.TotalCostPhaseMap

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Continuation
open Dao.Core.Structure.CausalCompression
open Dao.Core.Structure.Vocabulary
open Dao.Core.Kernel.Expression (said)
open Dao.Core.Structure.SurgicalIntervention
open Dao.Core.WenSemantics.SituationOperator

universe u v w

/-! ## 1. Arithmetic Helpers & Lifecycle Cost Functional -/

/-- Constructive natural exponentiation `m^k` (`0` axioms). -/
def powNat (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => powNat m k * m

/-- Subtraction-free five-component lifecycle cost record. -/
structure LifecycleCost where
  wireCost : Nat
  learnCost : Nat
  groundCost : Nat
  repairCost : Nat
  distortionCost : Nat

/-- Total lifecycle cost as the sum of all five components. -/
def LifecycleCost.total (c : LifecycleCost) : Nat :=
  c.wireCost + c.learnCost + c.groundCost + c.repairCost + c.distortionCost

/-- Non-repair subtotal (wire + learn + ground + distortion). -/
def LifecycleCost.nonRepair (c : LifecycleCost) : Nat :=
  c.wireCost + c.learnCost + c.groundCost + c.distortionCost

/-- Exact additive decomposition of `total` into `nonRepair + repairCost` (`0` axioms). -/
theorem totalEqNonRepairAddRepair (c : LifecycleCost) :
    c.total = c.nonRepair + c.repairCost := by
  unfold LifecycleCost.total LifecycleCost.nonRepair
  calc c.wireCost + c.learnCost + c.groundCost + c.repairCost + c.distortionCost
      = (c.wireCost + c.learnCost + c.groundCost) + (c.repairCost + c.distortionCost) :=
          Nat.add_assoc _ _ _
    _ = (c.wireCost + c.learnCost + c.groundCost) + (c.distortionCost + c.repairCost) :=
          congrArg _ (Nat.add_comm _ _)
    _ = (c.wireCost + c.learnCost + c.groundCost + c.distortionCost) + c.repairCost :=
          (Nat.add_assoc _ _ _).symm

/-- Regime parameters over roots `m`, depth `k`, stationary core uses `T_core`, novel uses
`T_novel`, intra-community `driftSteps`, cross-community `shiftSteps`, conflict `bias`, and
verification `probe`. -/
structure RegimeParams where
  roots : Nat
  depth : Nat
  coreUses : Nat
  novelUses : Nat
  driftSteps : Nat
  shiftSteps : Nat
  bias : Nat
  probe : Nat

/-- Parameterized unit costs for the four communication architectures. -/
structure CostWeights where
  opaqueWire : Nat
  compWire : Nat
  flatWire : Nat
  ruleCost : Nat
  opaqueLearnPerItem : Nat
  rootLearn : Nat
  groundUnit : Nat
  opaqueRepair : Nat
  flatRepair : Nat
  compRepair : Nat
  cacheMaint : Nat
  cacheInit : Nat
  cacheLookup : Nat

/-- The four compared communication architectures. -/
inductive ArchKind where
  | opaqueNiche
  | flatQuotient
  | pureCompositional
  | twoSpeedHybrid

/-- Total combinatorial table size `m^k`. -/
def tableSize (p : RegimeParams) : Nat :=
  powNat p.roots p.depth

/-- Combined drift and cross-community shift episodes. -/
def totalChurn (p : RegimeParams) : Nat :=
  p.driftSteps + p.shiftSteps

/-- Strategic distortion floor: positive iff `probe < 2 * bias`. -/
def strategicDistortion (bias probe : Nat) : Nat :=
  2 * bias - probe

/-- Exact lifecycle cost breakdown for each architecture under `(p, w)`. -/
def archCost (p : RegimeParams) (w : CostWeights) : ArchKind → LifecycleCost
  | .opaqueNiche =>
    { wireCost := (p.coreUses + p.novelUses) * w.opaqueWire
      learnCost := tableSize p * w.opaqueLearnPerItem
      groundCost := tableSize p * w.groundUnit
      repairCost := totalChurn p * w.opaqueRepair
      distortionCost := strategicDistortion p.bias p.probe }
  | .flatQuotient =>
    { wireCost := (p.coreUses + p.novelUses) * w.flatWire
      learnCost := tableSize p * w.rootLearn
      groundCost := tableSize p * w.groundUnit
      repairCost := totalChurn p * w.flatRepair
      distortionCost := strategicDistortion p.bias p.probe }
  | .pureCompositional =>
    { wireCost := (p.coreUses + p.novelUses) * w.compWire
      learnCost := p.roots * w.rootLearn + w.ruleCost
      groundCost := p.depth * w.groundUnit
      repairCost := totalChurn p * w.compRepair
      distortionCost := strategicDistortion p.bias p.probe }
  | .twoSpeedHybrid =>
    { wireCost := p.coreUses * w.cacheLookup + p.novelUses * w.compWire
      learnCost := p.roots * w.rootLearn + w.ruleCost + w.cacheInit
      groundCost := p.depth * w.groundUnit
      repairCost := totalChurn p * w.compRepair + totalChurn p * w.cacheMaint
      distortionCost := strategicDistortion p.bias p.probe }

/-- Fixed (non-wire, non-repair, non-distortion) learning + grounding burden. -/
def learnGroundCost (p : RegimeParams) (w : CostWeights) (a : ArchKind) : Nat :=
  (archCost p w a).learnCost + (archCost p w a).groundCost

/-! ## 2. Exact Phase-Boundary Helper -/

/-- Exact linear crossover: `a₀ + n * cB < b₀ + n * cA` iff
`(a₀ - b₀) / (cA - cB) + 1 ≤ n`, assuming `b₀ ≤ a₀` and `cB < cA`. -/
theorem linearCrossoverIff (a₀ b₀ cA cB n : Nat) (hBase : b₀ ≤ a₀) (hSlope : cB < cA) :
    a₀ + n * cB < b₀ + n * cA ↔ (a₀ - b₀) / (cA - cB) + 1 ≤ n := by
  have hCoal := (coalescenceLeverageThresholdIff n cA (a₀ - b₀) cB 0).1
  have hRewr : a₀ + n * cB < b₀ + n * cA ↔ EarnsCoalescence n cA (a₀ - b₀) cB 0 := by
    have hLeft : a₀ = b₀ + (a₀ - b₀) := (addSubOfLe hBase).symm
    have hLhs : a₀ + n * cB = b₀ + ((a₀ - b₀) + n * cB) := by
      calc a₀ + n * cB
          = (b₀ + (a₀ - b₀)) + n * cB := congrArg (· + n * cB) hLeft
        _ = b₀ + ((a₀ - b₀) + n * cB) := Nat.add_assoc _ _ _
    rw [hLhs]
    unfold EarnsCoalescence coalescedTotalCost inlineTotalCost
    rw [Nat.add_zero]
    exact addLtAddLeftIff
  exact hRewr.trans ⟨fun h => (hCoal.mp h).2, fun h => hCoal.mpr ⟨hSlope, h⟩⟩

/-- Converse side of `linearCrossoverIff`: below the threshold, `b₀ + n * cA ≤ a₀ + n * cB`. -/
theorem linearCrossoverBelow (a₀ b₀ cA cB n : Nat) (hBase : b₀ ≤ a₀) (hSlope : cB < cA)
    (hBelow : n ≤ (a₀ - b₀) / (cA - cB)) :
    b₀ + n * cA ≤ a₀ + n * cB := by
  cases Nat.lt_or_ge (a₀ + n * cB) (b₀ + n * cA) with
  | inr hGe => exact hGe
  | inl hLt =>
    have hAbove := (linearCrossoverIff a₀ b₀ cA cB n hBase hSlope).mp hLt
    exact False.elim (Nat.not_lt_of_le (Nat.le_trans hAbove hBelow) (Nat.lt_succ_self _))

/-! ## 3. Theorem 1: Stationary Niche Selects `opaqueNiche` -/

/-- **Theorem 1 (`stationaryNicheSelectsOpaque`, `0` axioms):**
When drift, shifts, and novel queries all vanish (`driftSteps = 0`, `shiftSteps = 0`,
`novelUses = 0`) and `opaqueWire < compWire`:
1. Exact characterization of when `opaqueNiche` strictly beats `pureCompositional`:
   `opaqueLG + coreUses * opaqueWire < compLG + coreUses * compWire`;
2. Whenever `compLG ≤ opaqueLG`, `opaqueNiche` strictly beats `pureCompositional` iff
   `coreUses ≥ (opaqueLG - compLG) / (compWire - opaqueWire) + 1`;
3. Below that reuse threshold, `pureCompositional` matches or beats `opaqueNiche` (sharpness);
4. Whenever `opaqueLG < compLG`, `opaqueNiche` strictly beats `pureCompositional` for every
   `coreUses`. -/
theorem stationaryNicheSelectsOpaque (p : RegimeParams) (w : CostWeights)
    (hDrift : p.driftSteps = 0) (hShift : p.shiftSteps = 0) (hNovel : p.novelUses = 0)
    (hWire : w.opaqueWire < w.compWire) :
    let opLG := learnGroundCost p w .opaqueNiche
    let coLG := learnGroundCost p w .pureCompositional
    ((archCost p w .opaqueNiche).total < (archCost p w .pureCompositional).total ↔
      opLG + p.coreUses * w.opaqueWire < coLG + p.coreUses * w.compWire) ∧
    (coLG ≤ opLG →
      ((archCost p w .opaqueNiche).total < (archCost p w .pureCompositional).total ↔
        (opLG - coLG) / (w.compWire - w.opaqueWire) + 1 ≤ p.coreUses)) ∧
    (coLG ≤ opLG → p.coreUses ≤ (opLG - coLG) / (w.compWire - w.opaqueWire) →
      (archCost p w .pureCompositional).total ≤ (archCost p w .opaqueNiche).total) ∧
    (opLG < coLG →
      (archCost p w .opaqueNiche).total < (archCost p w .pureCompositional).total) := by
  intro opLG coLG
  have hChurn : totalChurn p = 0 := by unfold totalChurn; rw [hDrift, hShift]
  have hOpTotal : (archCost p w .opaqueNiche).total =
      strategicDistortion p.bias p.probe + (opLG + p.coreUses * w.opaqueWire) := by
    change (p.coreUses + p.novelUses) * w.opaqueWire + tableSize p * w.opaqueLearnPerItem +
        tableSize p * w.groundUnit + totalChurn p * w.opaqueRepair +
        strategicDistortion p.bias p.probe =
      strategicDistortion p.bias p.probe +
        ((tableSize p * w.opaqueLearnPerItem + tableSize p * w.groundUnit) +
          p.coreUses * w.opaqueWire)
    rw [hNovel, hChurn, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
    calc p.coreUses * w.opaqueWire + tableSize p * w.opaqueLearnPerItem +
          tableSize p * w.groundUnit + strategicDistortion p.bias p.probe
        = strategicDistortion p.bias p.probe +
            (p.coreUses * w.opaqueWire + tableSize p * w.opaqueLearnPerItem +
              tableSize p * w.groundUnit) :=
            Nat.add_comm _ _
      _ = strategicDistortion p.bias p.probe +
            (p.coreUses * w.opaqueWire +
              (tableSize p * w.opaqueLearnPerItem + tableSize p * w.groundUnit)) :=
            congrArg _ (Nat.add_assoc _ _ _)
      _ = strategicDistortion p.bias p.probe +
            ((tableSize p * w.opaqueLearnPerItem + tableSize p * w.groundUnit) +
              p.coreUses * w.opaqueWire) :=
            congrArg _ (Nat.add_comm _ _)
  have hCoTotal : (archCost p w .pureCompositional).total =
      strategicDistortion p.bias p.probe + (coLG + p.coreUses * w.compWire) := by
    change (p.coreUses + p.novelUses) * w.compWire + (p.roots * w.rootLearn + w.ruleCost) +
        p.depth * w.groundUnit + totalChurn p * w.compRepair +
        strategicDistortion p.bias p.probe =
      strategicDistortion p.bias p.probe +
        (((p.roots * w.rootLearn + w.ruleCost) + p.depth * w.groundUnit) +
          p.coreUses * w.compWire)
    rw [hNovel, hChurn, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
    calc p.coreUses * w.compWire + (p.roots * w.rootLearn + w.ruleCost) +
          p.depth * w.groundUnit + strategicDistortion p.bias p.probe
        = strategicDistortion p.bias p.probe +
            (p.coreUses * w.compWire + (p.roots * w.rootLearn + w.ruleCost) +
              p.depth * w.groundUnit) :=
            Nat.add_comm _ _
      _ = strategicDistortion p.bias p.probe +
            (p.coreUses * w.compWire +
              ((p.roots * w.rootLearn + w.ruleCost) + p.depth * w.groundUnit)) :=
            congrArg _ (Nat.add_assoc _ _ _)
      _ = strategicDistortion p.bias p.probe +
            (((p.roots * w.rootLearn + w.ruleCost) + p.depth * w.groundUnit) +
              p.coreUses * w.compWire) :=
            congrArg _ (Nat.add_comm _ _)
  have hExact : (archCost p w .opaqueNiche).total < (archCost p w .pureCompositional).total ↔
      opLG + p.coreUses * w.opaqueWire < coLG + p.coreUses * w.compWire := by
    rw [hOpTotal, hCoTotal]
    exact addLtAddLeftIff
  refine ⟨hExact, ?_, ?_, ?_⟩
  · intro hLe
    exact hExact.trans (linearCrossoverIff opLG coLG w.compWire w.opaqueWire p.coreUses hLe hWire)
  · intro hLe hBelow
    rw [hOpTotal, hCoTotal]
    exact Nat.add_le_add_left
      (linearCrossoverBelow opLG coLG w.compWire w.opaqueWire p.coreUses hLe hWire hBelow) _
  · intro hLt
    exact hExact.mpr (Nat.add_lt_add_of_lt_of_le hLt (Nat.mul_le_mul_left p.coreUses (Nat.le_of_lt hWire)))

/-! ## 4. Theorem 2: Combinatorial Novelty Beats `opaqueNiche` & `flatQuotient` -/

/-- **Theorem 2 (`combinatorialNoveltyBeatsFlatQuotient`, `0` axioms):**
Whenever compositional learning + grounding burden is strictly below the flat root-table size
`m^k * rootLearn` (with `rootLearn ≤ opaqueLearnPerItem`):
1. `pureCompositional` strictly beats `opaqueNiche` on learning + grounding burden;
2. `pureCompositional` strictly beats `flatQuotient` on learning + grounding burden;
3. Unit-weight corollary: when `rootLearn = 1`, `groundUnit = 1`, `1 ≤ opaqueLearnPerItem`, and
   `m + ruleCost + k < powNat m k`, `pureCompositional` strictly beats both flat architectures. -/
theorem combinatorialNoveltyBeatsFlatQuotient (p : RegimeParams) (w : CostWeights)
    (hCompSmall : p.roots * w.rootLearn + w.ruleCost + p.depth * w.groundUnit <
      tableSize p * w.rootLearn)
    (hOpLearn : w.rootLearn ≤ w.opaqueLearnPerItem) :
    learnGroundCost p w .pureCompositional < learnGroundCost p w .opaqueNiche ∧
    learnGroundCost p w .pureCompositional < learnGroundCost p w .flatQuotient := by
  have hFlat : learnGroundCost p w .pureCompositional < learnGroundCost p w .flatQuotient := by
    unfold learnGroundCost archCost
    simp only []
    exact Nat.lt_of_lt_of_le hCompSmall (Nat.le_add_right _ _)
  have hOpaque : learnGroundCost p w .pureCompositional < learnGroundCost p w .opaqueNiche := by
    unfold learnGroundCost archCost
    simp only []
    have hMul : tableSize p * w.rootLearn ≤ tableSize p * w.opaqueLearnPerItem :=
      Nat.mul_le_mul_left (tableSize p) hOpLearn
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hCompSmall hMul) (Nat.le_add_right _ _)
  exact ⟨hOpaque, hFlat⟩

/-- Unit-weight corollary: `m + ruleCost + k < powNat m k` directly separates
`pureCompositional` from both `opaqueNiche` and `flatQuotient`. -/
theorem combinatorialNoveltyUnitWeights (p : RegimeParams) (w : CostWeights)
    (hRoot : w.rootLearn = 1) (hGround : w.groundUnit = 1)
    (hOp : 1 ≤ w.opaqueLearnPerItem)
    (hCard : p.roots + w.ruleCost + p.depth < powNat p.roots p.depth) :
    learnGroundCost p w .pureCompositional < learnGroundCost p w .opaqueNiche ∧
    learnGroundCost p w .pureCompositional < learnGroundCost p w .flatQuotient := by
  apply combinatorialNoveltyBeatsFlatQuotient p w
  · rw [hRoot, hGround, Nat.mul_one, Nat.mul_one]
    unfold tableSize
    rw [Nat.mul_one]
    exact hCard
  · rw [hRoot]; exact hOp

/-- In a grounded vocabulary every word has a spelling in roots, and two readers who respect the
definitions and agree on the roots agree on every text
(`Vocabulary.tracesToRoots`, `Vocabulary.sharedVocabulary`). Costs are not involved. -/
theorem compositionalGroundsAndSharedReading
    {W : Type u} {S : Type v} {C : Type w}
    {define : W → Option (List W)}
    (grounded : Dao.Core.Structure.SelfReferenceBoundary.WellFoundedDef (uses define))
    {mine yours : S → W → S} {ask : C → S → Prop}
    (keepMine : ∀ word, Keeps define mine word)
    (keepYours : ∀ word, Keeps define yours word)
    (rootsAgree : ∀ root, IsRoot define root → ∀ s, Same mine ask (mine s root) (yours s root)) :
    (∀ word : W, ∃ spelling, Spells S define word spelling) ∧
    (∀ text s, Same mine ask (said mine s text) (said yours s text)) :=
  ⟨fun word => tracesToRoots (S := S) (grounded.apply word),
   sharedVocabulary grounded keepMine keepYours rootsAgree⟩

/-- Relabelling carrier, quotient, channels, and outputs preserves causal faithfulness,
`CausalEquiv`, and compression costs (`alphaRepresentationInvariance` re-export). -/
theorem compositionalRelabellingPreserves
    {S Q Idx : Type u} {Val : Idx → Type u} {Mech Out : Type u}
    {S' Q' Idx' Out' : Type u}
    (CS : CausalCompressionSystem S Q Idx Val Mech Out)
    (hStepExt : ∀ sys₁ sys₂ : Idx → Mech, (∀ i, sys₁ i = sys₂ i) →
      ∀ s, CS.modular.stepOf sys₁ s = CS.modular.stepOf sys₂ s)
    (hOverExt : ∀ sys₁ sys₂ : Idx → Mech, (∀ i, sys₁ i = sys₂ i) →
      ∀ i m' j, CS.modular.override sys₁ i m' j = CS.modular.override sys₂ i m' j)
    (σS : CarrierBijection S S') (σQ : CarrierBijection Q Q')
    (σI : CarrierBijection Idx Idx') (σO : CarrierBijection Out Out') :
    let CS' := transportSystem CS σS σQ σI σO
    (IsCausalQuotient CS CS.quot ↔ IsCausalQuotient CS' CS'.quot) ∧
    (∀ s t : S, CausalEquiv CS s t ↔ CausalEquiv CS' (σS.toFun s) (σS.toFun t)) ∧
    CS'.codebookCost = CS.codebookCost := by
  have hInv := alphaRepresentationInvariance CS hStepExt hOverExt σS σQ σI σO
  exact ⟨hInv.1, hInv.2.2.1, hInv.2.2.2.1.1⟩

/-! ## 5. Theorem 3: Joint Drift + Shift Phase Flip to `pureCompositional` -/

/-- **Theorem 3 (`driftAndShiftFlipToCompositional`, `0` axioms):**
Exact joint `driftSteps + shiftSteps` phase boundary generalizing the single-parameter drift
threshold λ*. When `compRepair < opaqueRepair` and `nonRepair opaqueNiche ≤ nonRepair pureCompositional`:
1. `pureCompositional` strictly beats `opaqueNiche` iff
   `driftSteps + shiftSteps ≥ (nonRepair comp - nonRepair opaque) / (opaqueRepair - compRepair) + 1`;
2. At or below `(nonRepair comp - nonRepair opaque) / (opaqueRepair - compRepair)`,
   `opaqueNiche` matches or beats `pureCompositional` (sharp phase boundary);
3. If `nonRepair pureCompositional < nonRepair opaqueNiche`, `pureCompositional` strictly beats
   `opaqueNiche` for ALL `driftSteps` and `shiftSteps` (including `0`). -/
theorem driftAndShiftFlipToCompositional (p : RegimeParams) (w : CostWeights)
    (hRepair : w.compRepair < w.opaqueRepair) :
    let opNR := (archCost p w .opaqueNiche).nonRepair
    let coNR := (archCost p w .pureCompositional).nonRepair
    (opNR ≤ coNR →
      ((archCost p w .pureCompositional).total < (archCost p w .opaqueNiche).total ↔
        (coNR - opNR) / (w.opaqueRepair - w.compRepair) + 1 ≤ p.driftSteps + p.shiftSteps)) ∧
    (opNR ≤ coNR →
      p.driftSteps + p.shiftSteps ≤ (coNR - opNR) / (w.opaqueRepair - w.compRepair) →
      (archCost p w .opaqueNiche).total ≤ (archCost p w .pureCompositional).total) ∧
    (coNR < opNR →
      (archCost p w .pureCompositional).total < (archCost p w .opaqueNiche).total) := by
  intro opNR coNR
  have hCoTot : (archCost p w .pureCompositional).total =
      coNR + (p.driftSteps + p.shiftSteps) * w.compRepair :=
    totalEqNonRepairAddRepair (archCost p w .pureCompositional)
  have hOpTot : (archCost p w .opaqueNiche).total =
      opNR + (p.driftSteps + p.shiftSteps) * w.opaqueRepair :=
    totalEqNonRepairAddRepair (archCost p w .opaqueNiche)
  refine ⟨?_, ?_, ?_⟩
  · intro hBase
    rw [hCoTot, hOpTot]
    exact linearCrossoverIff coNR opNR w.opaqueRepair w.compRepair
      (p.driftSteps + p.shiftSteps) hBase hRepair
  · intro hBase hBelow
    rw [hCoTot, hOpTot]
    exact linearCrossoverBelow coNR opNR w.opaqueRepair w.compRepair
      (p.driftSteps + p.shiftSteps) hBase hRepair hBelow
  · intro hLt
    rw [hCoTot, hOpTot]
    exact Nat.add_lt_add_of_lt_of_le hLt
      (Nat.mul_le_mul_left (p.driftSteps + p.shiftSteps) (Nat.le_of_lt hRepair))

/-! ## 6. Theorem 4: What a Message Map Defined as Constant Loses -/

/-- Strategic channel message map: collapses to a constant pooled signal when `probe < 2 * bias`,
and separates states faithfully when `2 * bias ≤ probe`. -/
def strategicMsg (bias probe : Nat) (s : Bool) : Bool :=
  if probe < 2 * bias then false else s

/-- 2-state `CausalCompressionSystem` instantiating `strategicMsg bias probe` as its quotient. -/
def strategicSystem (bias probe : Nat) :
    CausalCompressionSystem Bool Bool Unit (fun _ => Bool) (Bool → Bool) Bool where
  modular :=
    { channel := fun _ s => s
      mech := fun _ s => s
      stepOf := fun sys s => sys () s
      override := fun _ _ m' _ => m'
      overrideEq := fun _ _ _ => rfl
      overrideNe := fun _ _ _ _ hne => absurd rfl hne }
  sys _ s := s
  causalScope _ _ := True
  interventions _ _ := True
  eval s := s
  quot := strategicMsg bias probe
  codebookCost := 1
  evalStepCost _ := 1
  compressedStepCost _ := 1

/-- **Theorem 4 (`strategicConflictForcesDistortionFloor`, `0` axioms):**
By definition `strategicMsg` is constant when `probe < 2 * bias` and faithful otherwise, and the
distortion is `2 * bias - probe`. The theorem draws out what each case implies.
1. When `probe < 2 * bias`:
   - `0 < strategicDistortion bias probe` (strict positive distortion floor in every architecture);
   - `strategicMsg bias probe` exhibits `Observation.FiberSplit` on `fun s => s = true`;
   - no closed predicate over the message fiber separates `s = true` from `s = false`;
   - `strategicSystem bias probe` fails `IsCausalQuotient` and `IsFaithful`.
2. When `2 * bias ≤ probe`:
   - `strategicDistortion bias probe = 0`;
   - `¬ FiberSplit (strategicMsg bias probe) (fun s => s = true)`;
   - `strategicSystem bias probe` satisfies `IsCausalQuotient` and `quot` realizes `CausalEquiv`. -/
theorem strategicConflictForcesDistortionFloor (bias probe : Nat) :
    (probe < 2 * bias →
      0 < strategicDistortion bias probe ∧
      FiberSplit (strategicMsg bias probe) (fun s => s = true) ∧
      (∀ cert : Bool → Prop,
        Closed (fun x y => strategicMsg bias probe x = strategicMsg bias probe y) cert →
        ¬ ((∀ s, s = true → cert s) ∧ (∀ s, cert s → s = true))) ∧
      ¬ IsCausalQuotient (strategicSystem bias probe) (strategicSystem bias probe).quot ∧
      ¬ (strategicSystem bias probe).IsFaithful) ∧
    (2 * bias ≤ probe →
      strategicDistortion bias probe = 0 ∧
      ¬ FiberSplit (strategicMsg bias probe) (fun s => s = true) ∧
      IsCausalQuotient (strategicSystem bias probe) (strategicSystem bias probe).quot ∧
      (∀ s t : Bool, strategicMsg bias probe s = strategicMsg bias probe t ↔
        CausalEquiv (strategicSystem bias probe) s t)) := by
  constructor
  · intro hConflict
    have hMsgEq : ∀ s : Bool, strategicMsg bias probe s = false := fun s =>
      itePos' hConflict
    have hDistPos : 0 < strategicDistortion bias probe :=
      subPosOfLt hConflict
    have hSplit : FiberSplit (strategicMsg bias probe) (fun s => s = true) :=
      ⟨true, false, (hMsgEq true).trans (hMsgEq false).symm, rfl, fun h => Bool.noConfusion h⟩
    have hNoCert : ∀ cert : Bool → Prop,
        Closed (fun x y => strategicMsg bias probe x = strategicMsg bias probe y) cert →
        ¬ ((∀ s, s = true → cert s) ∧ (∀ s, cert s → s = true)) :=
      fun cert hClosed => fiberSplitRefutesClosedCert hSplit cert hClosed
    have hNotQuot : ¬ IsCausalQuotient (strategicSystem bias probe) (strategicSystem bias probe).quot :=
      fun hQ => Bool.noConfusion (hQ.evalClosed true false ((hMsgEq true).trans (hMsgEq false).symm))
    exact ⟨hDistPos, hSplit, hNoCert, hNotQuot, fun hF => hNotQuot hF.1⟩
  · intro hProbe
    have hNotLt : ¬ probe < 2 * bias := Nat.not_lt_of_ge hProbe
    have hMsgId : ∀ s : Bool, strategicMsg bias probe s = s := fun s =>
      iteNeg' hNotLt
    have hDistZero : strategicDistortion bias probe = 0 :=
      subEqZeroOfLe hProbe
    have hNoSplit : ¬ FiberSplit (strategicMsg bias probe) (fun s => s = true) := by
      rintro ⟨x, y, hEq, hx, hy⟩
      have hxy : x = y := (hMsgId x).symm.trans (hEq.trans (hMsgId y))
      exact hy (hxy ▸ hx)
    have hQuot : IsCausalQuotient (strategicSystem bias probe) (strategicSystem bias probe).quot :=
      { evalClosed := fun s t hEq => (hMsgId s).symm.trans (hEq.trans (hMsgId t))
        passiveClosed := (passiveClosedIffFiberFunctional _ _).mpr fun s t hEq => hEq
        surgicalClosed := fun _ m' _ s t hEq =>
          congrArg (strategicMsg bias probe) (congrArg m' ((hMsgId s).symm.trans (hEq.trans (hMsgId t)))) }
    have hEquiv : ∀ s t : Bool, strategicMsg bias probe s = strategicMsg bias probe t ↔
        CausalEquiv (strategicSystem bias probe) s t := by
      intro s t
      constructor
      · intro hEq
        exact causalQuotientRefinesCausalEquiv (strategicSystem bias probe) _ hQuot hEq
      · intro hCE
        have hEv : s = t := ((causalEquivFixed (strategicSystem bias probe)).mp hCE).1
        exact congrArg (strategicMsg bias probe) hEv
    exact ⟨hDistZero, hNoSplit, hQuot, hEquiv⟩

/-! ## 7. Theorems 5 & 6: Two-Speed Hybrid Dominance & Sharp Countertheorem -/

private def tsCommon (p : RegimeParams) (w : CostWeights) : Nat :=
  p.novelUses * w.compWire + (p.roots * w.rootLearn + w.ruleCost) +
    p.depth * w.groundUnit + totalChurn p * w.compRepair + strategicDistortion p.bias p.probe

private theorem twoSpeedTotalDecomp (p : RegimeParams) (w : CostWeights) :
    (archCost p w .twoSpeedHybrid).total =
      tsCommon p w + (p.coreUses * w.cacheLookup + (w.cacheInit + totalChurn p * w.cacheMaint)) := by
  unfold LifecycleCost.total archCost tsCommon
  simp only []
  let a := p.coreUses * w.cacheLookup
  let b := p.novelUses * w.compWire
  let c := p.roots * w.rootLearn + w.ruleCost
  let d := w.cacheInit
  let e := p.depth * w.groundUnit
  let f := totalChurn p * w.compRepair
  let g := totalChurn p * w.cacheMaint
  let h := strategicDistortion p.bias p.probe
  change a + b + (c + d) + e + (f + g) + h = (b + c + e + f + h) + (a + (d + g))
  calc a + b + (c + d) + e + (f + g) + h
      = ((a + b) + c + d) + e + (f + g) + h := by
          rw [Nat.add_assoc (a + b) c d]
    _ = (a + (b + c) + d) + e + (f + g) + h := by
          rw [Nat.add_assoc a b c]
    _ = ((b + c) + (a + d)) + e + (f + g) + h := by
          rw [Nat.add_comm a (b + c), Nat.add_assoc (b + c) a d]
    _ = ((b + c) + e + (a + d)) + (f + g) + h := by
          rw [Nat.add_assoc (b + c) (a + d) e, Nat.add_comm (a + d) e,
              ← Nat.add_assoc (b + c) e (a + d)]
    _ = ((b + c) + e + f) + (a + d + g) + h := by
          rw [Nat.add_assoc (b + c + e) (a + d) (f + g),
              Nat.add_comm (a + d) (f + g),
              Nat.add_assoc f g (a + d),
              ← Nat.add_assoc (b + c + e) f (g + (a + d)),
              Nat.add_comm g (a + d)]
    _ = (b + c + e + f + h) + (a + (d + g)) := by
          rw [Nat.add_assoc (b + c + e + f) (a + d + g) h,
              Nat.add_comm (a + d + g) h,
              ← Nat.add_assoc (b + c + e + f) h (a + d + g),
              Nat.add_assoc a d g]

private theorem compTotalDecomp (p : RegimeParams) (w : CostWeights) :
    (archCost p w .pureCompositional).total =
      tsCommon p w + p.coreUses * w.compWire := by
  unfold LifecycleCost.total archCost tsCommon
  simp only []
  rw [addMulSplit p.coreUses p.novelUses w.compWire]
  let a := p.coreUses * w.compWire
  let b := p.novelUses * w.compWire
  let c := p.roots * w.rootLearn + w.ruleCost
  let e := p.depth * w.groundUnit
  let f := totalChurn p * w.compRepair
  let h := strategicDistortion p.bias p.probe
  change a + b + c + e + f + h = (b + c + e + f + h) + a
  calc a + b + c + e + f + h
      = a + (b + c + e + f + h) := by
          rw [Nat.add_assoc a b c, Nat.add_assoc a (b + c) e,
              Nat.add_assoc a (b + c + e) f, Nat.add_assoc a (b + c + e + f) h]
    _ = (b + c + e + f + h) + a := Nat.add_comm _ _

/-- Exact iff comparing `twoSpeedHybrid` against `pureCompositional` when
`cacheLookup ≤ compWire`. -/
theorem twoSpeedVsCompositionalIff (p : RegimeParams) (w : CostWeights)
    (hCache : w.cacheLookup ≤ w.compWire) :
    (archCost p w .twoSpeedHybrid).total < (archCost p w .pureCompositional).total ↔
      w.cacheInit + totalChurn p * w.cacheMaint < p.coreUses * (w.compWire - w.cacheLookup) := by
  have hCoreSplit : p.coreUses * w.compWire =
      p.coreUses * w.cacheLookup + p.coreUses * (w.compWire - w.cacheLookup) := by
    rw [← Nat.mul_add, addSubOfLe hCache]
  rw [twoSpeedTotalDecomp, compTotalDecomp, hCoreSplit]
  exact addLtAddLeftIff.trans addLtAddLeftIff

/-- **Theorem 5 (`twoSpeedDominatesBothInMixedRegime`, `0` axioms):**
In a mixed regime where:
1. caching saves per core hit (`cacheLookup < compWire`),
2. core traffic pays back cache setup and maintenance (`cacheInit + churn * cacheMaint < coreUses * (compWire - cacheLookup)`), and
3. drift/shifts or novel load make `pureCompositional` strictly beat `opaqueNiche`,
`twoSpeedHybrid` strictly beats BOTH `pureCompositional` and `opaqueNiche`. -/
theorem twoSpeedDominatesBothInMixedRegime (p : RegimeParams) (w : CostWeights)
    (hCache : w.cacheLookup < w.compWire)
    (hCachePays : w.cacheInit + totalChurn p * w.cacheMaint <
      p.coreUses * (w.compWire - w.cacheLookup))
    (hCompBeatsOp : (archCost p w .pureCompositional).total <
      (archCost p w .opaqueNiche).total) :
    (archCost p w .twoSpeedHybrid).total < (archCost p w .pureCompositional).total ∧
    (archCost p w .twoSpeedHybrid).total < (archCost p w .opaqueNiche).total := by
  have hTSBeatsCo : (archCost p w .twoSpeedHybrid).total <
      (archCost p w .pureCompositional).total :=
    (twoSpeedVsCompositionalIff p w (Nat.le_of_lt hCache)).mpr hCachePays
  exact ⟨hTSBeatsCo, Nat.lt_trans hTSBeatsCo hCompBeatsOp⟩

/-- **Theorem 6 (`twoSpeedLosesWhenMaintenanceExceedsSavings`, `0` axioms):**
Sharp countertheorem to Theorem 5:
1. Exact iff: when `cacheLookup ≤ compWire`, `pureCompositional` strictly beats `twoSpeedHybrid`
   iff `coreUses * (compWire - cacheLookup) < cacheInit + churn * cacheMaint`.
2. Zero-savings impossibility: if `compWire ≤ cacheLookup` and `0 < cacheInit + churn * cacheMaint`,
   `pureCompositional` strictly beats `twoSpeedHybrid` for every `coreUses`. -/
theorem twoSpeedLosesWhenMaintenanceExceedsSavings (p : RegimeParams) (w : CostWeights) :
    (w.cacheLookup ≤ w.compWire →
      ((archCost p w .pureCompositional).total < (archCost p w .twoSpeedHybrid).total ↔
        p.coreUses * (w.compWire - w.cacheLookup) < w.cacheInit + totalChurn p * w.cacheMaint)) ∧
    (w.compWire ≤ w.cacheLookup → 0 < w.cacheInit + totalChurn p * w.cacheMaint →
      (archCost p w .pureCompositional).total < (archCost p w .twoSpeedHybrid).total) := by
  constructor
  · intro hCache
    have hCoreSplit : p.coreUses * w.compWire =
        p.coreUses * w.cacheLookup + p.coreUses * (w.compWire - w.cacheLookup) := by
      rw [← Nat.mul_add, addSubOfLe hCache]
    rw [compTotalDecomp, twoSpeedTotalDecomp, hCoreSplit]
    exact addLtAddLeftIff.trans addLtAddLeftIff
  · intro hGe hTaxPos
    rw [compTotalDecomp, twoSpeedTotalDecomp]
    apply addLtAddLeftIff.mpr
    have hMulLe : p.coreUses * w.compWire ≤ p.coreUses * w.cacheLookup :=
      Nat.mul_le_mul_left p.coreUses hGe
    have hZero : p.coreUses * w.cacheLookup <
        p.coreUses * w.cacheLookup + (w.cacheInit + totalChurn p * w.cacheMaint) := by
      have h := Nat.add_lt_add_left hTaxPos (p.coreUses * w.cacheLookup)
      rw [Nat.add_zero] at h
      exact h
    exact Nat.lt_of_le_of_lt hMulLe hZero

end Dao.Core.Communication.TotalCostPhaseMap
