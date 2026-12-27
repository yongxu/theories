import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Continuation
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Unit
import Dao.Alignment.Theory.TimelyObservation
import Dao.Alignment.Theory.DistinctionGenesis

import Dao.Core.Number.NumberGenesis
import Dao.Alignment.Theory.UnitFormation

set_option autoImplicit false
set_option genInjectivity false

/-!
# Counting branching stocks and projecting them to item states

**Main theorem.** `stockBehEq_iff_stockCount_eq`: Two branching stocks are behaviorally equivalent under the stock system if and only if they have the same stock count.

(`Dao.Alignment.Theory.StockUnitBridge`)

**Proved inside this model:**
Projection from heterogeneous branching-tree `NumberGenesis.Stock`
states to `UnitFormation.ItemState`.

**External assumptions & scope:**
Structural projection homomorphism only; does not assert dynamical isomorphism across cohorts.

**Contract:** `Init`-only.
-/

namespace Dao.Alignment.Theory.StockUnitBridge

open Dao.Core.Number
open Dao.Core.Kernel
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Continuation
open Dao.Core.Dissipation.QuasiMetric
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.JointKernel
open Dao.Alignment.Theory.TimelyObservation
open Dao.Alignment.Theory.DistinctionGenesis

open Dao.Alignment.Theory.UnitFormation

/-! ## Projecting `Stock` states to item states (`NumberGenesis`, `UnitFormation`) -/

section StockConvergence

/-- Heterogeneous branching-tree stock state wrapping `NumberGenesis.Stock NumberGenesis.TreeTag`
for both mature and juvenile cohorts alongside physical reserve, deadline, probe flag, and liveness. -/
structure StockItemState : Type where
  mature   : NumberGenesis.Stock NumberGenesis.TreeTag
  juvenile : NumberGenesis.Stock NumberGenesis.TreeTag
  reserve  : Nat
  deadline : Nat
  probed   : Bool
  alive    : Bool

/-- Exact count of a `NumberGenesis.Stock`, derived via the post-hoc `natInitialUnfolding` fold
(never bypassing `NumberGenesis.stockToN`). -/
def stockCount {Tag : Type} (s : NumberGenesis.Stock Tag) : Nat :=
  NumberGenesis.stockToN NumberGenesis.natInitialUnfolding s

/-- Combined scalar count computed directly from the joined heterogeneous tree `stockJoin`. -/
def stockTotalCount (st : StockItemState) : Nat :=
  stockCount (NumberGenesis.stockJoin st.mature st.juvenile)

/-- Projection from the heterogeneous branching-tree state into `ItemState`. -/
def toItemState (st : StockItemState) : ItemState :=
  { breeding := stockCount st.mature
    juvenile := stockCount st.juvenile
    reserve  := st.reserve
    deadline := st.deadline
    probed   := st.probed
    alive    := st.alive }

/-- Post-hoc adapter equivalence: `natInitialUnfolding.add` equals `Nat.add`. -/
private theorem natInitialUnfolding_add (a b : Nat) :
    NumberGenesis.natInitialUnfolding.add a b = a + b :=
  Nat.rec (motive := fun k => NumberGenesis.natInitialUnfolding.add a k = a + k)
    rfl
    (fun _ ih => congrArg Nat.succ ih)
    b

/-- Exactness bridge: joining mature and juvenile trees before counting equals `totalCount`
on the projected `ItemState` (direct consequence of `NumberGenesis.stockToNJoin`). -/
theorem stockTotalCount_eq_totalCount (st : StockItemState) :
    stockTotalCount st = totalCount (toItemState st) :=
  (NumberGenesis.stockToNJoin NumberGenesis.natInitialUnfolding st.mature st.juvenile).trans
    (natInitialUnfolding_add (stockCount st.mature) (stockCount st.juvenile))

/-- Behavioral equivalence under `NumberGenesis.stockSys` agrees exactly with `stockCount`. -/
theorem stockBehEq_iff_stockCount_eq (x y : NumberGenesis.Stock NumberGenesis.TreeTag) :
    NumberGenesis.BehEq NumberGenesis.stockSys x y ↔ stockCount x = stockCount y :=
  NumberGenesis.stockBehEqIffStockToNEq NumberGenesis.natInitialUnfolding x y

/-- Inductive equality of unlabeled branching shapes (completely erasing node tags). -/
def sameUnlabeledShape {Tag₁ Tag₂ : Type} :
    NumberGenesis.Stock Tag₁ → NumberGenesis.Stock Tag₂ → Prop
  | .empty, .empty => True
  | .empty, .node _ _ _ => False
  | .node _ _ _, .empty => False
  | .node l₁ _ r₁, .node l₂ _ r₂ => sameUnlabeledShape l₁ l₂ ∧ sameUnlabeledShape r₁ r₂

/-- Predicate witnessing genuinely forked root structure (both left and right subtrees non-empty). -/
def hasBothBranches {Tag : Type} : NumberGenesis.Stock Tag → Prop
  | .node l _ r => ¬ NumberGenesis.stockIsEmpty l ∧ ¬ NumberGenesis.stockIsEmpty r
  | .empty => False

/-- One-item left-attached tree (`stockCount = 1`). -/
def treeOne : NumberGenesis.Stock NumberGenesis.TreeTag :=
  NumberGenesis.stockAdd .leftAttach .empty

/-- Two-item base tree (`stockCount = 2`) used to construct genuinely distinct unlabeled shapes at
size 3 via `.rootRebalance` vs `.leftAttach`. -/
def treeTwoBase : NumberGenesis.Stock NumberGenesis.TreeTag :=
  NumberGenesis.stockAdd .rightAttach (NumberGenesis.stockAdd .leftAttach .empty)

/-- Three-item balanced tree (`stockCount = 3`, BOTH left and right subtrees non-empty). -/
def treeThreeBalanced : NumberGenesis.Stock NumberGenesis.TreeTag :=
  NumberGenesis.stockAdd .rootRebalance treeTwoBase

/-- Three-item left-skewed tree (`stockCount = 3`, right subtree empty — genuinely different
unlabeled shape from `treeThreeBalanced`). -/
def treeThreeLeft : NumberGenesis.Stock NumberGenesis.TreeTag :=
  NumberGenesis.stockAdd .leftAttach treeTwoBase

/-- Concrete healthy mature tree state (`toItemState = stateHealthy`). -/
def stHealthy : StockItemState :=
  { mature := treeTwoBase, juvenile := .empty, reserve := 4, deadline := 3, probed := false, alive := true }

/-- Concrete post-shift mixed tree state (`toItemState = stateMixed`, same total count `2`). -/
def stMixed : StockItemState :=
  { mature := treeOne, juvenile := treeOne, reserve := 4, deadline := 3, probed := false, alive := true }

/-- Concrete barren tree state (`toItemState = stateBarren`, same total count `2`, zero breeders). -/
def stBarren : StockItemState :=
  { mature := .empty, juvenile := treeTwoBase, reserve := 4, deadline := 3, probed := false, alive := true }

/-- **Projection of `Stock` states to item states (`stockProjectionBridge`):**
Connects `Dao.Core.Number.NumberGenesis` (`Stock TreeTag`, derived `SameUnit`, `stockToNJoin`) into
`Dao.Alignment.Theory.UnitFormation` (Phases 1–4) via the projection `toItemState`:
1. Under `stockSys`, `LocalOpLaws` derives `SameUnit`; `treeThreeBalanced` and `treeThreeLeft` have
   genuinely distinct *unlabeled* branching shapes (`hasBothBranches` vs `¬ hasBothBranches`,
   `¬ sameUnlabeledShape`) yet are `BehEq` (`stockCount = 3`), and mature `StockItemState`s
   (`st.juvenile = .empty`) project into live `ViabilityKernel`s under `safeInitialPolicy`.
2. On the externally expanded pair `{stHealthy, stMixed}`, `stockTotalCount` (computed via
   `stockJoin` + `stockToN`) equals `2` on both, no `stockTotalCount`-closed certificate on
   `StockItemState` separates mature viability (`agreeRefutesClosedCert`), and the *projected*
   `ItemState` pair admits no common `nonProbeOK` action or internal rewrite escape.
3. Probe-gated `itemChannel` satisfies `HandoffPostRecoverable` for the selected recovery protocol
   on `shiftedRange` and restores live `ViabilityKernel`, while `stBarren` (same `stockTotalCount = 2`,
   with `probeReadout postH ≠ probeReadout postB`; note `postM` and `postB` both read `false`)
   remains unrecoverable on every finite `ItemState` trace.

Honest scope note: lifecycle transitions execute in `ItemState` after projection (`toItemState`),
not as a lifted transition system on `StockItemState`. Algebraic/source obstructions in
`Dao.Core.Number.ScaleObstructions` are independent results cross-referenced in the dossier rather than
bundled here. -/
theorem stockProjectionBridge :
    -- (1) Derived unitization, genuine unlabeled-shape inequality, & Phase-1 projected viability
    NumberGenesis.LocalOpLaws NumberGenesis.stockSys NumberGenesis.stockIsEmpty ∧
    NumberGenesis.SameUnit NumberGenesis.stockSys ∧
    hasBothBranches treeThreeBalanced ∧
    ¬ hasBothBranches treeThreeLeft ∧
    ¬ sameUnlabeledShape treeThreeBalanced treeThreeLeft ∧
    NumberGenesis.BehEq NumberGenesis.stockSys treeThreeBalanced treeThreeLeft ∧
    (∀ st : StockItemState,
      st.juvenile = .empty →
      1 ≤ stockCount st.mature →
      itemFloor ≤ st.reserve →
      st.alive = true →
      let polProc := policyProcess itemNext (fun x => safeInitialPolicy (totalCount x))
      stockTotalCount st = stockCount st.mature ∧
      ViabilityKernel polProc itemGuard (toItemState st)) ∧
    -- (2) Same exact tree count, tree-level certificate obstruction, & projected conflict/rewrite wall
    stockTotalCount stHealthy = 2 ∧
    stockTotalCount stMixed = 2 ∧
    stockTotalCount stHealthy = stockTotalCount stMixed ∧
    (∀ cert : StockItemState → Prop,
      Closed (fun x y => stockTotalCount x = stockTotalCount y) cert →
      ¬ ((∀ s, 2 ≤ stockCount s.mature → cert s) ∧ (∀ s, cert s → 2 ≤ stockCount s.mature))) ∧
    ¬ Response.Shared shiftedDomain totalCount nonProbeOK ∧
    (∀ {R : Type} (rewrite : Nat × Unit → Nat × Unit) (readout : Nat × Unit → R) (k : Nat),
      readout (iterMap rewrite k (stockTotalCount stHealthy, ())) =
      readout (iterMap rewrite k (stockTotalCount stMixed, ())) ∧
      ¬ Same itemNext
          (fun a' s =>
            (match a' with
             | ItemAction.harvest => decide (2 ≤ s.breeding)
             | ItemAction.conserve => decide (s.breeding < 2)
             | ItemAction.probe => false
             | ItemAction.recoverMature => false
             | ItemAction.recoverMixed => false
             | ItemAction.maintain => false) = true)
          (toItemState stHealthy) (toItemState stMixed)) ∧
    -- (3) Probe-gated recovery protocol vs unrecoverable same-count barren state
    HandoffPostRecoverable itemChannel shiftedRange () .probe
      [.recoverMature, .recoverMixed] itemPostSpec ∧
    (let postH := itemNext (toItemState stHealthy) .probe
     let postM := itemNext (toItemState stMixed) .probe
     let postB := itemNext (toItemState stBarren) .probe
     let maintProc := policyProcess itemNext (fun _ => .maintain)
     probeReadout postH ≠ probeReadout postM ∧
     ViabilityKernel maintProc itemGuard (itemNext postH (if probeReadout postH then .recoverMature else .recoverMixed)) ∧
     ViabilityKernel maintProc itemGuard (itemNext postM (if probeReadout postM then .recoverMature else .recoverMixed)) ∧
     stockTotalCount stBarren = 2 ∧
     probeReadout postH ≠ probeReadout postB ∧
     (∀ a : ItemAction, ¬ TimelyOKPost itemPostSpec postB a) ∧
     (∀ (as : List ItemAction) (u : ItemState),
       Trace itemProcess postB as u → u.breeding = 0)) := by
  have hP1 := phase1SafeUnitizationViable
  have hP2 := shiftDestroysScalarPolicy
  have hP3 := costlyProbeRestoresClosedLoopViability
  have hP4 := identifiedYetUnrecoverableWitness
  refine ⟨NumberGenesis.stockSatisfiesLocalOpLaws, NumberGenesis.stockSameUnit,
    ⟨fun h => h, fun h => h⟩,
    fun h => h.2 trivial,
    fun h => h.2,
    ?_, ?_,
    rfl, rfl, rfl, ?_, hP2.2.2.2.1, ?_,
    hP3.2.2.2.1, ?_⟩
  · exact (stockBehEq_iff_stockCount_eq treeThreeBalanced treeThreeLeft).mpr rfl
  · intro st hJuv hMat hRes hAlive
    have hDom : phase1Domain (toItemState st) :=
      ⟨by change stockCount st.juvenile = 0; rw [hJuv]; rfl, hMat, hRes, hAlive⟩
    have hTot : stockTotalCount st = stockCount st.mature :=
      (stockTotalCount_eq_totalCount st).trans (hP1.1 (toItemState st) hDom)
    exact ⟨hTot, (hP1.2 (toItemState st) hDom).1⟩
  · intro cert hClosed
    exact (agreeRefutesClosedCert
      (Agree := fun x y : StockItemState => stockTotalCount x = stockTotalCount y)
      (PropU := fun s : StockItemState => 2 ≤ stockCount s.mature)
      (u₁ := stHealthy) (u₂ := stMixed)
      rfl (Nat.le_refl 2) (Nat.not_succ_le_self 1) cert hClosed).2.2
  · intro R rewrite readout k
    have hRw := scalarRewriteCannotHealUnitSplit rewrite readout k
    exact ⟨hRw.1, hRw.2.2.2.2.1⟩
  · refine ⟨hP3.2.2.1, ?_, ?_, rfl, hP4.2.2.2.2.2.1, hP4.2.2.2.2.2.2.1, hP4.2.2.2.2.2.2.2.1⟩
    · exact (hP3.2.2.2.2 stateHealthy (Or.inl rfl)).2.2.1
    · exact (hP3.2.2.2.2 stateMixed (Or.inr rfl)).2.2.1

end StockConvergence


end Dao.Alignment.Theory.StockUnitBridge
