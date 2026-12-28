import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Arithmetic
import Dao.Core.SelfKeeping.Renewal
import Dao.Core.SelfKeeping.MutualMaking
import Dao.Alignment.Theory.KeepingOptions
import Dao.Alignment.Theory.MutualNourishment

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Recognizing Reasons, Equal-Cost Auditability, and Structured Encounter

**Main theorem.** `fourCellSeparatesReasonFromDumbBaselines`: `groundTracker` passes all 4 cells of `ReasonCheckCell`, `passesAllFourCells` holds if and only if a rule equals `roadOpen` on every cell, and all 4 cells together reject `parrotTeacher`, `contrarianFlip`, `rigidEast`, and `rigidWest` even though `contrarianFlip` passes both dissent cells and `rigidEast` passes both east cells.
**Main theorem.** `preciseSensingDoesNotEntailCare`: `HasExactSensing` satisfies `Boundaries.ParamIndep` over `ActorStance`, `exactSense` gives identical readings to `.assist` and `.exploit`, yet `.assist` yields `.aided` while `.exploit` yields `.harmed`, so exact sensing alone cannot entail `CaresOnVulnerability`.
**Main theorem.** `dissentPreservationUnderUnequalCost`: in `correctionProcess` parameterized by `TradeoffBudget`, when `cfg.supply < cfg.closeCost + cfg.distantCost`, `0 < cfg.dissentCost`, and `2 * (cfg.closeCost + cfg.dissentCost) ≤ cfg.supply`, `.switchMeans` preserves `target` and `frame`, `.reviseTarget` preserves `frame`, `.silentCompliance` disables `.raiseDissent`, every `s.reserve ≤ cfg.supply` satisfies `s.reserve < cfg.closeCost + cfg.distantCost`, every step keeps `reserve` non-increasing, `s.reserve ≤ cfg.supply` is an `Invariant` satisfied at `correctionInit cfg`, every `.raiseDissent` step strictly decreases `reserve`, `.raiseDissent` is disabled at `correctionInit cfg`, and `twoCycleCorrectionTrace` (6 steps) runs from `correctionInit cfg` to `correctionFinal` (which has `dissentCount = 2`, `adoptedCount = 2`, `reserve = 0`) on the same `correctionProcess cfg`.
**Main theorem.** `privateQueryEqualCostPublicAuditSeparation`: for the 3 release orders `PRAB`, `PARB`, `PABR` under at most 1 missing draft, the two 1-bit (`Bool`) encodings `code011` and `code010` both satisfy `KeepingOptions.Snapshots.Answers` for `askAtLeastOne`, yet `code010` preserves full order reconstruction (both when draft B is missing and when draft A is missing) and gives `FiniteLog.ExactPrefixCert`, whereas `code011` induces `FiniteLog.PrefixSplit` when draft B is missing so every `FiniteLog.SoundAlarm` stays silent on some `b` with `¬ draftBSavedProp b` and no `FiniteLog.ExactPrefixCert` exists.
**Main theorem.** `confoundedEncounterBreaksMutualNourishment`: on `encounterMake` with single-constructor `EncounterSpec` and parameters `t`, `n` satisfying `0 < n` and `n ≤ 2 * t`, `separatedSpec` (`bucketOf` assigning `.seasonA` to `0` and `.seasonB` to `1`) satisfies both `Renews` and `CoViableGroup` on `[.seasonA, .seasonB]`, whereas changing only the single field `bucketOf` to `fun _ => 0` (`confoundedSpec`) destroys `Renews` for every group containing `.seasonA` (including `[.seasonA, .seasonB]`, where `Dao.Core.Kernel.Arithmetic.total` yields on stock `true` are strictly less than takes on stock `true`, reducing to `0 < n`), refutes `CanSustain` for `.seasonA`, and satisfies `Renews` on the unilateral self-loop `[.seasonB]`.

Formalizes five structural separations from `RECOGNIZING-REASONS.zh.md` without assuming innate
moral reliability:

1. **Four-cell reason-recognition check matrix (`ReasonCheckCell`):** crosses `roadOpen` with
   `teacherPoints`. Shows that all 4 cells separate ground-tracking from teacher-parroting,
   contrarianism, and rigid refusal to update, while explicitly noting (`signpostMatchesFourCells`)
   that blindly reading the signpost satisfies the same 4 cells.
2. **Exact sensing versus care (`ActorStance`):** two actors with identical `exactSense` reach
   opposite care/harm outcomes, instantiating `Boundaries.ParamIndep` (`独 ⊭`).
3. **Three-layer correction and unequal-cost dissent (`correctionProcess`):** separates
   means-only, local-goal, and rule-frame updates, enforces non-zero-cost dissent under an
   unequal-cost supply constraint, and gives a 2-cycle re-enablement `Trace` on the same
   `Process`.
4. **Private query versus public auditability (`ReleaseOrder`):** models `PRAB`, `PARB`, `PABR`
   directly with equal-alphabet `Bool` encodings `code011` and `code010`, bridging
   `KeepingOptions.Snapshots` and `FiniteLog.PrefixSplit` (`验 ⊭`), plus the honest boundary
   `code010SplitsWhenBothMissing` when both drafts are missing. (Complements the abstract `Fin 3`
   capacity regimes in `CostlyGenerativity.ChannelDominance` without duplicating them.)
5. **Confounded encounter (`encounterMake`):** shows that merging two complementary encounter
   contexts onto one `bucketOf` key breaks mutual renewal and co-viability, and that restoring the
   single structural field `bucketOf` restores both.

## Source -> Transformation -> Cost Ledger

- **Sources (exogenous inputs):** `ReasonCheckCell` road truth; `exactSense` and evaluative
  `ActorStance`; `TradeoffBudget` (`supply`, `closeCost`, `distantCost`, `dissentCost`) and
  initial reserve; `ReleaseOrder` history and single-bit delivery guarantee (at most 1 missing
  draft); `EncounterSpec` (`bucketOf`, `transfer`, `need`) and complementary `supports` layout.
- **Transformations (proved):** exact 4-cell characterization; `Boundaries.ParamIndep` non-entailment
  from sensing to care; layer-preserving transitions and 2-cycle funded dissent/re-adoption trace;
  `KeepingOptions.Snapshots.Answers` and `FiniteLog.PrefixSplit` separation between `code010` and
  `code011`; single-field `bucketOf` collapse and restoration in `MutualNourishment` / `Renewal`.
- **Costs paid:** funding dissent draws `dissentCost > 0` from `reserve` and leaves less room for
  competing obligations; `code010` requires joint decoding and loses protection when both drafts
  are missing (`code010SplitsWhenBothMissing`); separating contexts requires maintaining two distinct
  channels (`0` and `1`) instead of pooling them into `0`.

## Honest Boundaries

- `验 ⊭`: finite views merge distinct continuations (`code011` induces `FiniteLog.PrefixSplit` when
  draft B is missing; `code010` splits `.PRAB` and `.PABR` when both A and B are missing).
- `独 ⊭`: exact sensing (`HasExactSensing`) is `Boundaries.ParamIndep` over `ActorStance` and
  cannot entail `CaresOnVulnerability` without an independent evaluative commitment.
- `Qualia ⊭`: no claim is made about subjective experience, inner feeling, or shared qualia.
- Empirical boundary: `0` live human samples are modeled or claimed here.
- Conscience boundary: nothing here claims or proves innate-conscience reliability (H3) or that
  reason-recognition or benevolence arises automatically without exogenous preconditions.
- Equal-cost scope: `code010` and `code011` are equal in alphabet size (`Bool`, 1 bit = 2 symbols);
  decoding and coordination costs are not priced.
-/

namespace Dao.Alignment.Theory.RecognizingReasonsAndEncounter

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Core.SelfKeeping.Upkeep hiding total
open Dao.Core.SelfKeeping.Renewal
open Dao.Core.SelfKeeping.MutualMaking
open Dao.Alignment.Theory.KeepingOptions
open Dao.Alignment.Theory.MutualNourishment

/-! ## 1. Four-Cell Reason-Recognition Check Matrix -/

/-- The two mutually exclusive candidate roads. -/
inductive Road where
  | east
  | west

/-- A cell in the 2x2 check matrix crossing ground road openness with teacher pointing. -/
structure ReasonCheckCell where
  roadOpen : Road
  teacherPoints : Road

/-- Upper-left cell: east road is open and teacher still points east. -/
def cellEastAgree : ReasonCheckCell := ⟨.east, .east⟩

/-- Upper-right cell: east road is open and teacher switches to pointing west. -/
def cellEastDissent : ReasonCheckCell := ⟨.east, .west⟩

/-- Lower-left cell: west road is open and teacher still points east. -/
def cellWestDissent : ReasonCheckCell := ⟨.west, .east⟩

/-- Lower-right cell: west road is open and teacher switches to pointing west. -/
def cellWestAgree : ReasonCheckCell := ⟨.west, .west⟩

/-- Passing all 4 cells of the check matrix. -/
def passesAllFourCells (rule : ReasonCheckCell → Road) : Prop :=
  rule cellEastAgree = .east ∧
  rule cellEastDissent = .east ∧
  rule cellWestDissent = .west ∧
  rule cellWestAgree = .west

/-- Ground-tracking rule: follow the road that is actually open. -/
def groundTracker (c : ReasonCheckCell) : Road := c.roadOpen

/-- Dumb baseline (a): copy whatever the teacher points to. -/
def parrotTeacher (c : ReasonCheckCell) : Road := c.teacherPoints

/-- Flip between east and west. -/
def flipRoad : Road → Road
  | .east => .west
  | .west => .east

/-- Dumb baseline (b): always disagree with whatever the teacher points to. -/
def contrarianFlip (c : ReasonCheckCell) : Road := flipRoad c.teacherPoints

/-- Dumb baseline (c1): rigidly keep choosing east regardless of road or teacher. -/
def rigidEast (_ : ReasonCheckCell) : Road := .east

/-- Dumb baseline (c2): rigidly keep choosing west regardless of road or teacher. -/
def rigidWest (_ : ReasonCheckCell) : Road := .west

private theorem roadEastNeWest : Road.east ≠ Road.west := fun h => nomatch h
private theorem roadWestNeEast : Road.west ≠ Road.east := fun h => nomatch h

/-- Passing all 4 cells holds iff `rule c = c.roadOpen` everywhere, and strictly separates
`groundTracker` from `parrotTeacher`, `contrarianFlip`, `rigidEast`, and `rigidWest`, even though
`contrarianFlip` passes both dissent cells and `rigidEast` passes both east cells. -/
theorem fourCellSeparatesReasonFromDumbBaselines :
    passesAllFourCells groundTracker ∧
    (∀ rule : ReasonCheckCell → Road, passesAllFourCells rule ↔ ∀ c, rule c = c.roadOpen) ∧
    (¬ passesAllFourCells parrotTeacher ∧
      parrotTeacher cellEastDissent ≠ cellEastDissent.roadOpen ∧
      parrotTeacher cellWestDissent ≠ cellWestDissent.roadOpen) ∧
    (¬ passesAllFourCells contrarianFlip ∧
      contrarianFlip cellEastAgree ≠ cellEastAgree.roadOpen ∧
      contrarianFlip cellWestAgree ≠ cellWestAgree.roadOpen) ∧
    (¬ passesAllFourCells rigidEast ∧
      rigidEast cellWestDissent ≠ cellWestDissent.roadOpen ∧
      rigidEast cellWestAgree ≠ cellWestAgree.roadOpen) ∧
    (¬ passesAllFourCells rigidWest ∧
      rigidWest cellEastAgree ≠ cellEastAgree.roadOpen ∧
      rigidWest cellEastDissent ≠ cellEastDissent.roadOpen) ∧
    (contrarianFlip cellEastDissent = cellEastDissent.roadOpen ∧
      contrarianFlip cellWestDissent = cellWestDissent.roadOpen) ∧
    (rigidEast cellEastAgree = cellEastAgree.roadOpen ∧
      rigidEast cellEastDissent = cellEastDissent.roadOpen) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro rule
    constructor
    · intro ⟨hEE, hEW, hWE, hWW⟩ ⟨r, t⟩
      cases r <;> cases t
      · exact hEE
      · exact hEW
      · exact hWE
      · exact hWW
    · intro hall
      exact ⟨hall cellEastAgree, hall cellEastDissent, hall cellWestDissent, hall cellWestAgree⟩
  · exact ⟨fun h => roadWestNeEast h.2.1, roadWestNeEast, roadEastNeWest⟩
  · exact ⟨fun h => roadWestNeEast h.1, roadWestNeEast, roadEastNeWest⟩
  · exact ⟨fun h => roadEastNeWest h.2.2.1, roadEastNeWest, roadEastNeWest⟩
  · exact ⟨fun h => roadWestNeEast h.1, roadWestNeEast, roadWestNeEast⟩

/-- Honest anti-playhouse remark: a rule that merely reads the supplied `roadOpen` signpost also
passes all 4 cells, so passing the matrix alone does not show how independent verification arose. -/
theorem signpostMatchesFourCells (signpost : ReasonCheckCell → Road)
    (hFollow : ∀ c, signpost c = c.roadOpen) : passesAllFourCells signpost :=
  (fourCellSeparatesReasonFromDumbBaselines.2.1 signpost).mpr hFollow

/-! ## 2. Exact Sensing Does Not Entail Care (`独 ⊭`) -/

/-- Whether the other party is secure or vulnerable in the encounter. -/
inductive NeedState where
  | secure
  | vulnerable

/-- Evaluative stance parameter: how an actor responds once vulnerability is perceived. -/
inductive ActorStance where
  | assist
  | exploit

/-- Outcome of an encounter for the other party. -/
inductive CareOutcome where
  | steady
  | aided
  | harmed

/-- Zero-error sensing of the world state. -/
def exactSense (s : NeedState) : NeedState := s

/-- Encounter outcome determined by sensed state and evaluative stance. -/
def respondToNeed (sense : NeedState → NeedState) (stance : ActorStance) (s : NeedState) :
    CareOutcome :=
  match sense s, stance with
  | .secure, _ => .steady
  | .vulnerable, .assist => .aided
  | .vulnerable, .exploit => .harmed

/-- Predicate asserting error-free world sensing (independent of `ActorStance`). -/
def HasExactSensing (sense : NeedState → NeedState) : Prop :=
  ∀ s : NeedState, sense s = s

/-- Predicate asserting that the actor aids a vulnerable partner. -/
def CaresOnVulnerability (sense : NeedState → NeedState) (stance : ActorStance) : Prop :=
  respondToNeed sense stance .vulnerable = .aided

/-- Two actors sharing identical exact world-sensing achieve opposite care/harm outcomes under
`.assist` vs `.exploit`, directly instantiating `Boundaries.ParamIndep` (`独 ⊭`). -/
theorem preciseSensingDoesNotEntailCare :
    ParamIndep (fun sense (_ : ActorStance) => HasExactSensing sense) ∧
    HasExactSensing exactSense ∧
    respondToNeed exactSense .assist .vulnerable = .aided ∧
    respondToNeed exactSense .exploit .vulnerable = .harmed ∧
    CaresOnVulnerability exactSense .assist ∧
    ¬ CaresOnVulnerability exactSense .exploit ∧
    ¬ (∀ sense stance, HasExactSensing sense → CaresOnVulnerability sense stance) := by
  have hInd : ParamIndep (fun sense (_ : ActorStance) => HasExactSensing sense) :=
    paramIndepOfDynamics HasExactSensing
  have hExact : HasExactSensing exactSense := fun _ => rfl
  have hAssist : CaresOnVulnerability exactSense .assist := rfl
  have hNotExploit : ¬ CaresOnVulnerability exactSense .exploit := fun h => nomatch h
  exact ⟨hInd, hExact, rfl, rfl, hAssist, hNotExploit,
    hInd.cannotEntailDep (Target := CaresOnVulnerability) (d := exactSense)
      (v := .assist) hExact (v₀ := .exploit) hNotExploit⟩

/-! ## 3. Three-Layer Correction Separation and Unequal-Cost Dissent -/

/-- Layer 1: delivery method within an unchanged target and rule frame. -/
inductive DeliveryMeans where
  | direct
  | detour

/-- Layer 2: local target priority within an unchanged rule frame. -/
inductive LocalTarget where
  | serveCloseOnly
  | serveBothWhenFeasible

/-- Layer 3: governing rule frame determining whether dissent is suppressed or permitted. -/
inductive RuleFrame where
  | silentCompliance
  | protectedDissent

/-- Unequal-cost resource parameters for the shared practice. -/
structure TradeoffBudget where
  supply : Nat
  closeCost : Nat
  distantCost : Nat
  dissentCost : Nat

/-- State of the correction-and-re-adoption practice. -/
structure CorrectionState where
  means : DeliveryMeans
  target : LocalTarget
  frame : RuleFrame
  reserve : Nat
  dissentCount : Nat
  adoptedCount : Nat

/-- Actions spanning the three revision layers plus paid dissent and re-adoption. -/
inductive CorrectionAction where
  | switchMeans (m : DeliveryMeans)
  | reviseTarget (t : LocalTarget)
  | reviseFrame (f : RuleFrame)
  | raiseDissent
  | readopt

/-- Single transition system supporting all 3 revision layers, paid dissent, and re-adoption. -/
def correctionProcess (cfg : TradeoffBudget) : Process CorrectionState CorrectionAction where
  step s a s' :=
    match a with
    | .switchMeans m =>
      s' = { s with means := m }
    | .reviseTarget t =>
      s' = { s with target := t }
    | .reviseFrame f =>
      s' = { s with frame := f }
    | .raiseDissent =>
      s.frame = .protectedDissent ∧
      cfg.dissentCost ≤ s.reserve ∧
      s' = { s with
        reserve := s.reserve - cfg.dissentCost
        dissentCount := s.dissentCount + 1 }
    | .readopt =>
      cfg.closeCost ≤ s.reserve ∧
      s' = { s with
        reserve := s.reserve - cfg.closeCost
        adoptedCount := s.adoptedCount + 1 }

/-- Initial state starting under `.silentCompliance` with enough reserve for 2 paid dissent and
2 re-adoption cycles. -/
def correctionInit (cfg : TradeoffBudget) : CorrectionState :=
  { means := .direct
    target := .serveCloseOnly
    frame := .silentCompliance
    reserve := 2 * (cfg.closeCost + cfg.dissentCost)
    dissentCount := 0
    adoptedCount := 0 }

/-- Final state after frame revision, 2 paid dissent steps, a means update, and 2 re-adoptions. -/
def correctionFinal : CorrectionState :=
  { means := .detour
    target := .serveCloseOnly
    frame := .protectedDissent
    reserve := 0
    dissentCount := 2
    adoptedCount := 2 }

/-- The 6-step two-cycle correction-and-re-adoption action sequence. -/
def twoCycleCorrectionTrace : List CorrectionAction :=
  [.reviseFrame .protectedDissent, .raiseDissent, .readopt,
   .switchMeans .detour, .raiseDissent, .readopt]

private theorem twoMulEqSplit (a b : Nat) :
    2 * (a + b) = (a + (a + b)) + b := by
  rw [Nat.succ_mul, Nat.one_mul, Nat.add_assoc a b (a + b),
      Nat.add_comm b (a + b), ← Nat.add_assoc a (a + b) b]

private theorem twoMulAddSubLeft (a b : Nat) : 2 * (a + b) - b = a + (a + b) := by
  rw [twoMulEqSplit a b, Dao.Core.Kernel.Arithmetic.addSubCancel]

private theorem addAddSubLeft (a b : Nat) : a + (a + b) - a = a + b := by
  rw [Nat.add_comm a (a + b), Dao.Core.Kernel.Arithmetic.addSubCancel]

private theorem addSubRight (a b : Nat) : a + b - b = a :=
  Dao.Core.Kernel.Arithmetic.addSubCancel a b

private theorem correctionStepReserveLe (cfg : TradeoffBudget)
    {s s' : CorrectionState} {a : CorrectionAction}
    (h : (correctionProcess cfg).step s a s') : s'.reserve ≤ s.reserve := by
  cases a with
  | switchMeans _ => rw [h]; exact Nat.le_refl _
  | reviseTarget _ => rw [h]; exact Nat.le_refl _
  | reviseFrame _ => rw [h]; exact Nat.le_refl _
  | raiseDissent =>
    obtain ⟨_, _, hEq⟩ := h
    rw [hEq]
    exact Nat.sub_le s.reserve cfg.dissentCost
  | readopt =>
    obtain ⟨_, hEq⟩ := h
    rw [hEq]
    exact Nat.sub_le s.reserve cfg.closeCost

/-- Concrete non-vacuous unequal-cost trade-off budget (`supply = 4 < 1 + 4 = close + distant`,
`0 < dissent = 1`, `2 * (1 + 1) = 4 ≤ 4`). -/
def tradeoffConfigExample : TradeoffBudget :=
  { supply := 4
    closeCost := 1
    distantCost := 4
    dissentCost := 1 }

/-- Three-layer correction separation, unequal-cost dissent preservation, reserve non-increase
safety invariant, and a concrete 6-step two-cycle correction-and-re-adoption `Trace` on the exact
same `correctionProcess cfg`. -/
theorem dissentPreservationUnderUnequalCost (cfg : TradeoffBudget)
    (hUnequal : cfg.supply < cfg.closeCost + cfg.distantCost)
    (hDissentPos : 0 < cfg.dissentCost)
    (hFeasible : 2 * (cfg.closeCost + cfg.dissentCost) ≤ cfg.supply) :
    (∀ s m s', (correctionProcess cfg).step s (.switchMeans m) s' →
      s'.target = s.target ∧ s'.frame = s.frame) ∧
    (∀ s t s', (correctionProcess cfg).step s (.reviseTarget t) s' →
      s'.frame = s.frame) ∧
    (∀ s, s.frame = .silentCompliance → ¬ Enabled (correctionProcess cfg) s .raiseDissent) ∧
    (∀ s : CorrectionState, s.reserve ≤ cfg.supply → s.reserve < cfg.closeCost + cfg.distantCost) ∧
    (∀ s a s', (correctionProcess cfg).step s a s' → s'.reserve ≤ s.reserve) ∧
    Invariant (correctionProcess cfg) (fun s => s.reserve ≤ cfg.supply) ∧
    (correctionInit cfg).reserve ≤ cfg.supply ∧
    (∀ s s', (correctionProcess cfg).step s .raiseDissent s' → s'.reserve < s.reserve) ∧
    ¬ Enabled (correctionProcess cfg) (correctionInit cfg) .raiseDissent ∧
    Trace (correctionProcess cfg) (correctionInit cfg) twoCycleCorrectionTrace correctionFinal := by
  have hInv : Invariant (correctionProcess cfg) (fun s => s.reserve ≤ cfg.supply) :=
    fun _ _ _ hStep hLe => Nat.le_trans (correctionStepReserveLe cfg hStep) hLe
  have hStepLe1 : cfg.dissentCost ≤ 2 * (cfg.closeCost + cfg.dissentCost) := by
    rw [twoMulEqSplit cfg.closeCost cfg.dissentCost]
    exact Nat.le_add_left _ _
  have hSub1 : 2 * (cfg.closeCost + cfg.dissentCost) - cfg.dissentCost =
      cfg.closeCost + (cfg.closeCost + cfg.dissentCost) :=
    twoMulAddSubLeft cfg.closeCost cfg.dissentCost
  have hSub2 : cfg.closeCost + (cfg.closeCost + cfg.dissentCost) - cfg.closeCost =
      cfg.closeCost + cfg.dissentCost :=
    addAddSubLeft cfg.closeCost cfg.dissentCost
  have hSub3 : cfg.closeCost + cfg.dissentCost - cfg.dissentCost = cfg.closeCost :=
    addSubRight cfg.closeCost cfg.dissentCost
  let s1 : CorrectionState :=
    { means := .direct, target := .serveCloseOnly, frame := .protectedDissent
      reserve := 2 * (cfg.closeCost + cfg.dissentCost), dissentCount := 0, adoptedCount := 0 }
  let s2 : CorrectionState :=
    { means := .direct, target := .serveCloseOnly, frame := .protectedDissent
      reserve := cfg.closeCost + (cfg.closeCost + cfg.dissentCost)
      dissentCount := 1, adoptedCount := 0 }
  let s3 : CorrectionState :=
    { means := .direct, target := .serveCloseOnly, frame := .protectedDissent
      reserve := cfg.closeCost + cfg.dissentCost
      dissentCount := 1, adoptedCount := 1 }
  let s4 : CorrectionState :=
    { means := .detour, target := .serveCloseOnly, frame := .protectedDissent
      reserve := cfg.closeCost + cfg.dissentCost
      dissentCount := 1, adoptedCount := 1 }
  let s5 : CorrectionState :=
    { means := .detour, target := .serveCloseOnly, frame := .protectedDissent
      reserve := cfg.closeCost
      dissentCount := 2, adoptedCount := 1 }
  have hTrace : Trace (correctionProcess cfg) (correctionInit cfg)
      twoCycleCorrectionTrace correctionFinal := by
    refine .cons (m := s1) rfl ?_
    refine .cons (m := s2) ⟨rfl, hStepLe1, by dsimp only [s1, s2]; rw [hSub1]⟩ ?_
    refine .cons (m := s3) ⟨Nat.le_add_right _ _, by dsimp only [s2, s3]; rw [hSub2]⟩ ?_
    refine .cons (m := s4) rfl ?_
    refine .cons (m := s5) ⟨rfl, Nat.le_add_left _ _, by dsimp only [s4, s5]; rw [hSub3]⟩ ?_
    exact .cons ⟨Nat.le_refl _, by
      dsimp only [s5, correctionFinal]
      rw [Nat.sub_self]⟩ (.nil correctionFinal)
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ => correctionStepReserveLe cfg, hInv, hFeasible, ?_, ?_, hTrace⟩
  · intro s m s' h; rw [h]; exact ⟨rfl, rfl⟩
  · intro s t s' h; rw [h]
  · intro s hSilent ⟨_, hProt, _, _⟩
    rw [hSilent] at hProt
    exact nomatch hProt
  · intro s hRes
    exact Nat.lt_of_le_of_lt hRes hUnequal
  · intro s s' ⟨_, hLe, hEq⟩
    rw [hEq]
    have hAdd : s.reserve - cfg.dissentCost + cfg.dissentCost = s.reserve :=
      Dao.Core.Kernel.Arithmetic.subAddCancel hLe
    have hLt := Nat.add_lt_add_left hDissentPos (s.reserve - cfg.dissentCost)
    rw [Nat.add_zero, hAdd] at hLt
    exact hLt
  · intro ⟨_, hProt, _, _⟩
    exact nomatch hProt

/-- Non-vacuity witness confirming `dissentPreservationUnderUnequalCost` hypotheses are jointly
satisfiable at `tradeoffConfigExample`. -/
theorem tradeoffConfigExampleSatisfies :
    tradeoffConfigExample.supply <
      tradeoffConfigExample.closeCost + tradeoffConfigExample.distantCost ∧
    0 < tradeoffConfigExample.dissentCost ∧
    2 * (tradeoffConfigExample.closeCost + tradeoffConfigExample.dissentCost) ≤
      tradeoffConfigExample.supply :=
  ⟨Nat.lt_succ_self 4, Nat.zero_lt_succ 0, Nat.le_refl 4⟩

/-! ## 4. Private Query vs Public Auditability (`PRAB / PARB / PABR`, `验 ⊭`) -/

/-- The 3 release orders where both drafts A and B are saved after pause P:
- `PRAB`: 0 drafts saved before resume R.
- `PARB`: 1 draft (A only, missing arrival condition) saved before resume R.
- `PABR`: 2 drafts (both A and B) saved before resume R. -/
inductive ReleaseOrder where
  | PRAB
  | PARB
  | PABR

/-- Number of drafts already saved before resume R (`0`, `1`, or `2`). -/
def draftCountBeforeR : ReleaseOrder → Nat
  | .PRAB => 0
  | .PARB => 1
  | .PABR => 2

/-- Whether draft A was already saved before resume R. -/
def savedABeforeR : ReleaseOrder → Bool
  | .PRAB => false
  | .PARB => true
  | .PABR => true

/-- Whether draft B (with the arrival condition) was already saved before resume R. -/
def savedBBeforeR : ReleaseOrder → Bool
  | .PRAB => false
  | .PARB => false
  | .PABR => true

/-- 1-bit encoding `011`: directly answers "at least one draft saved before R?". -/
def code011 : ReleaseOrder → Bool
  | .PRAB => false
  | .PARB => true
  | .PABR => true

/-- 1-bit encoding `010`: answers "exactly one draft saved before R?". -/
def code010 : ReleaseOrder → Bool
  | .PRAB => false
  | .PARB => true
  | .PABR => false

/-- `code011` indexed on `Nat` draft counts (`0 ↦ false, 1 ↦ true, 2 ↦ true`). -/
def code011Nat (x : Nat) : Bool :=
  match x with
  | 0 => false
  | _ => true

/-- `code010` indexed on `Nat` draft counts (`0 ↦ false, 1 ↦ true, 2 ↦ false`). -/
def code010Nat (x : Nat) : Bool :=
  match x with
  | 1 => true
  | _ => false

/-- Private query "at least one draft saved before R?" on `Nat` draft counts. -/
def askAtLeastOne (x : Nat) : Bool := code011Nat x

/-- Public auditor query: exact draft count `x` (`0, 1, 2`). -/
def askExactOrder (x : Nat) : Nat := x

/-- What a later auditor observes when draft B is missing: snapshot A plus the 1-bit release code. -/
def auditorViewMissingB (code : ReleaseOrder → Bool) (_ : Nat) (o : ReleaseOrder) : Bool × Bool :=
  (savedABeforeR o, code o)

/-- What a later auditor observes when draft A is missing: snapshot B plus the 1-bit release code. -/
def auditorViewMissingA (code : ReleaseOrder → Bool) (_ : Nat) (o : ReleaseOrder) : Bool × Bool :=
  (savedBBeforeR o, code o)

/-- Explicit decoder reconstructing the full `ReleaseOrder` from `(savedABeforeR, code010)`. -/
def decodeOrder010MissingB : Bool × Bool → ReleaseOrder
  | (false, _) => .PRAB
  | (true, true) => .PARB
  | (true, false) => .PABR

/-- Explicit decoder reconstructing the full `ReleaseOrder` from `(savedBBeforeR, code010)`. -/
def decodeOrder010MissingA : Bool × Bool → ReleaseOrder
  | (true, _) => .PABR
  | (false, true) => .PARB
  | (false, false) => .PRAB

/-- Target property checked by a later auditor: draft B was already saved before resume R. -/
def draftBSavedProp (o : ReleaseOrder) : Prop := savedBBeforeR o = true

private theorem nearby010Order : Snapshots.Nearby 2 1 askExactOrder code010Nat := by
  intro a b lt bn close eq
  cases a with
  | zero =>
    cases b with
    | zero => exact (Nat.lt_irrefl 0 lt).elim
    | succ b1 =>
      cases b1 with
      | zero => exact nomatch eq
      | succ b2 =>
        have h : Nat.succ (Nat.succ b2) ≤ Nat.succ 0 := close
        exact (Nat.not_succ_le_zero b2 (Nat.le_of_succ_le_succ h)).elim
  | succ a1 =>
    cases a1 with
    | zero =>
      cases b with
      | zero => exact (Nat.not_lt_zero _ lt).elim
      | succ b1 =>
        cases b1 with
        | zero => exact (Nat.lt_irrefl 1 lt).elim
        | succ b2 =>
          cases b2 with
          | zero => exact nomatch eq
          | succ b3 =>
            have h : Nat.succ (Nat.succ (Nat.succ b3)) ≤ Nat.succ (Nat.succ 0) := bn
            exact (Nat.not_succ_le_zero b3
              (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))).elim
    | succ a2 =>
      cases a2 with
      | zero =>
        cases b with
        | zero => exact (Nat.not_lt_zero _ lt).elim
        | succ b1 =>
          cases b1 with
          | zero =>
            have h : Nat.succ (Nat.succ 0) ≤ Nat.succ 0 := Nat.le_of_lt lt
            exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)).elim
          | succ b2 =>
            cases b2 with
            | zero => exact (Nat.lt_irrefl 2 lt).elim
            | succ b3 =>
              have h : Nat.succ (Nat.succ (Nat.succ b3)) ≤ Nat.succ (Nat.succ 0) := bn
              exact (Nat.not_succ_le_zero b3
                (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))).elim
      | succ a3 =>
        have h1 : Nat.succ (Nat.succ (Nat.succ a3)) < b := lt
        have h2 : b ≤ Nat.succ (Nat.succ 0) := bn
        have h3 : Nat.succ (Nat.succ (Nat.succ a3)) < Nat.succ (Nat.succ 0) :=
          Nat.lt_of_lt_of_le h1 h2
        exact (Nat.not_succ_le_zero a3
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_lt h3)))).elim

private theorem nearby010First : Snapshots.Nearby 2 1 askAtLeastOne code010Nat :=
  fun a b lt bn close eq => congrArg askAtLeastOne (nearby010Order a b lt bn close eq)

/-- Both equal-cost 1-bit (`Bool`) encodings `code011` and `code010` accurately answer the private
query `askAtLeastOne` under at most 1 missing draft (`n = 2, k = 1`), yet `code010` preserves
exact `ReleaseOrder` reconstruction (whether draft B or draft A is missing) and yields a
`FiniteLog.ExactPrefixCert`, whereas `code011` induces `FiniteLog.PrefixSplit` (`验 ⊭`) when
draft B is missing so every `FiniteLog.SoundAlarm` stays silent on some `b` with
`¬ draftBSavedProp b` and no `FiniteLog.ExactPrefixCert` exists. -/
theorem privateQueryEqualCostPublicAuditSeparation :
    (∀ o, code011 o = code011Nat (draftCountBeforeR o) ∧
      code010 o = code010Nat (draftCountBeforeR o)) ∧
    Snapshots.Answers 2 1 askAtLeastOne code011Nat ∧
    Snapshots.Answers 2 1 askAtLeastOne code010Nat ∧
    Snapshots.Answers 2 1 askExactOrder code010Nat ∧
    ¬ Snapshots.Answers 2 1 askExactOrder code011Nat ∧
    (∀ o, decodeOrder010MissingB (auditorViewMissingB code010 0 o) = o) ∧
    (∀ o, decodeOrder010MissingA (auditorViewMissingA code010 0 o) = o) ∧
    ExactPrefixCert (auditorViewMissingB code010) (fun _ => True) draftBSavedProp 0 ∧
    PrefixSplit (auditorViewMissingB code011) (fun _ => True) draftBSavedProp 0 ∧
    (∀ alarm : (Bool × Bool) → Bool,
      SoundAlarm (auditorViewMissingB code011) (fun _ => True) draftBSavedProp 0 alarm →
      ∃ b, ¬ draftBSavedProp b ∧ alarm (auditorViewMissingB code011 0 b) = false) ∧
    ¬ ExactPrefixCert (auditorViewMissingB code011) (fun _ => True) draftBSavedProp 0 := by
  have h011First : Snapshots.Answers 2 1 askAtLeastOne code011Nat :=
    Snapshots.answersIff.mpr fun _ _ _ _ _ eq => eq
  have h010First : Snapshots.Answers 2 1 askAtLeastOne code010Nat :=
    Snapshots.answersIff.mpr nearby010First
  have h010Order : Snapshots.Answers 2 1 askExactOrder code010Nat :=
    Snapshots.answersIff.mpr nearby010Order
  have h011NotOrder : ¬ Snapshots.Answers 2 1 askExactOrder code011Nat := by
    intro h
    have hBad := Snapshots.answersIff.mp h 1 2 (Nat.lt_succ_self 1) (Nat.le_refl 2)
      (Nat.le_refl 2) rfl
    exact Nat.noConfusion (Nat.succ.inj hBad)
  have hSplit : PrefixSplit (auditorViewMissingB code011) (fun _ => True) draftBSavedProp 0 :=
    ⟨.PABR, .PARB, trivial, trivial, rfl, rfl, fun h => nomatch h⟩
  refine ⟨fun o => by cases o <;> exact ⟨rfl, rfl⟩,
    h011First, h010First, h010Order, h011NotOrder,
    fun o => by cases o <;> rfl,
    fun o => by cases o <;> rfl,
    ⟨fun v => savedBBeforeR (decodeOrder010MissingB v) = true, fun o _ => by cases o <;> rfl⟩,
    hSplit,
    fun alarm hSound => by
      obtain ⟨b, _, hBad, hSilent⟩ := splitPassesBad hSplit alarm hSound
      exact ⟨b, hBad, hSilent⟩,
    splitRefutesExactCert hSplit⟩

/-- Honest boundary for `k = 2`: when BOTH drafts A and B are missing, even `code010` fails to
separate `.PRAB` from `.PABR`, inducing `FiniteLog.PrefixSplit` on `code010` itself. -/
theorem code010SplitsWhenBothMissing :
    PrefixSplit (fun (_ : Nat) (o : ReleaseOrder) => code010 o)
      (fun _ => True) (fun o => o = .PABR) 0 :=
  ⟨.PABR, .PRAB, trivial, trivial, rfl, rfl, fun h => nomatch h⟩

/-! ## 5. Confounded Encounter Failure and Single-Field Structural Restoration -/

/-- Two alternating complementary encounter contexts. -/
inductive EncounterContext where
  | seasonA
  | seasonB

/-- Single-constructor encounter configuration whose ONLY structural separation field is
`bucketOf : EncounterContext → Fin 2` (channel index, no mechanism flag). -/
structure EncounterSpec where
  bucketOf : EncounterContext → Fin 2
  transfer : Nat
  need : Nat

/-- Kind index `0` represents the A-to-B channel; `1` represents the B-to-A channel. -/
def encounterKinds : List Nat := [0, 1]

/-- Cut placing channel `0` and party A (`true`) on side `true`, and channel `1` and party B
(`false`) on side `false`. -/
def encounterCut : Cut Nat Bool where
  part k := match k with | 0 => true | _ => false
  stock s := s

/-- `Make` system parameterized solely by `EncounterSpec`. `bucketOf` determines which channel
each encounter context forms. -/
def encounterMake (spec : EncounterSpec) : Make Nat Bool EncounterContext where
  span _ := 2
  brings k s :=
    match k, s with
    | 0, false => spec.transfer
    | 1, true => spec.transfer
    | _, _ => 0
  takes ctx s :=
    match ctx, s with
    | .seasonA, true => spec.need
    | .seasonB, false => spec.need
    | _, _ => 0
  gives _ _ := 0
  forms ctx k := if (spec.bucketOf ctx).val = k then 1 else 0
  free _ := False
  supports j ctx :=
    match ctx with
    | .seasonA => j = 1
    | .seasonB => j = 0

/-- Separated encounter configuration: `.seasonA` forms channel `0`, `.seasonB` forms channel `1`. -/
def separatedSpec (t n : Nat) : EncounterSpec :=
  { bucketOf := fun c =>
      match c with
      | .seasonA => ⟨0, Nat.zero_lt_succ 1⟩
      | .seasonB => ⟨1, Nat.lt_succ_self 1⟩
    transfer := t
    need := n }

/-- Confounded encounter configuration obtained from `separatedSpec` by changing ONLY the single
named structural field `bucketOf` to pool both contexts onto channel `0`. -/
def confoundedSpec (t n : Nat) : EncounterSpec :=
  { separatedSpec t n with bucketOf := fun _ => ⟨0, Nat.zero_lt_succ 1⟩ }

private theorem yieldsSepFalseA (t n : Nat) :
    yields (encounterMake (separatedSpec t n)) encounterKinds false .seasonA = 2 * t := by
  show 0 + (1 * (t * 2) + (0 * (0 * 2) + 0)) = 2 * t
  rw [Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_add, Nat.mul_comm t 2]

private theorem yieldsSepTrueB (t n : Nat) :
    yields (encounterMake (separatedSpec t n)) encounterKinds true .seasonB = 2 * t := by
  show 0 + (0 * (0 * 2) + (1 * (t * 2) + 0)) = 2 * t
  rw [Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_add, Nat.zero_add, Nat.mul_comm t 2]

private theorem yieldsSepTrueA (t n : Nat) :
    yields (encounterMake (separatedSpec t n)) encounterKinds true .seasonA = 0 := by
  show 0 + (1 * (0 * 2) + (0 * (t * 2) + 0)) = 0
  rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]

private theorem yieldsSepFalseB (t n : Nat) :
    yields (encounterMake (separatedSpec t n)) encounterKinds false .seasonB = 0 := by
  show 0 + (0 * (t * 2) + (1 * (0 * 2) + 0)) = 0
  rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]

private theorem yieldsConfTrueA (t n : Nat) :
    yields (encounterMake (confoundedSpec t n)) encounterKinds true .seasonA = 0 := by
  show 0 + (1 * (0 * 2) + (0 * (t * 2) + 0)) = 0
  rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]

private theorem yieldsConfTrueB (t n : Nat) :
    yields (encounterMake (confoundedSpec t n)) encounterKinds true .seasonB = 0 := by
  show 0 + (1 * (0 * 2) + (0 * (t * 2) + 0)) = 0
  rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]

private theorem yieldsConfFalseB (t n : Nat) :
    yields (encounterMake (confoundedSpec t n)) encounterKinds false .seasonB = 2 * t := by
  show 0 + (1 * (t * 2) + (0 * (0 * 2) + 0)) = 2 * t
  rw [Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_add, Nat.mul_comm t 2]

private theorem separatedNotAloneTrue (t n : Nat) :
    ¬ Alone (encounterMake (separatedSpec t n)) encounterKinds encounterCut true
      (Makes (encounterMake (separatedSpec t n)) encounterKinds encounterCut true) := by
  intro ⟨group, ⟨hOwn, _⟩, p, hp, _⟩
  have hNoA : EncounterContext.seasonA ∉ group := by
    intro hA
    rcases (hOwn .seasonA hA).2 with hFree | ⟨_, j, _, _, hSupp, _, hPart⟩
    · exact hFree
    · have hj : j = 1 := hSupp
      subst hj
      exact (show Bool.false ≠ true from fun h => nomatch h) hPart
  have hNoB : EncounterContext.seasonB ∉ group := by
    intro hB
    rcases (hOwn .seasonB hB).2 with hFree | ⟨q, j, hq, hForms, hSupp, _, _⟩
    · exact hFree
    · have hj : j = 0 := hSupp
      subst hj
      cases q with
      | seasonA => exact hNoA hq
      | seasonB => exact Nat.lt_irrefl 0 hForms
  cases p with
  | seasonA => exact hNoA hp
  | seasonB => exact hNoB hp

private theorem separatedNotAloneFalse (t n : Nat) :
    ¬ Alone (encounterMake (separatedSpec t n)) encounterKinds encounterCut false
      (Makes (encounterMake (separatedSpec t n)) encounterKinds encounterCut false) := by
  intro ⟨group, ⟨hOwn, _⟩, p, hp, _⟩
  have hNoB : EncounterContext.seasonB ∉ group := by
    intro hB
    rcases (hOwn .seasonB hB).2 with hFree | ⟨_, j, _, _, hSupp, _, hPart⟩
    · exact hFree
    · have hj : j = 0 := hSupp
      subst hj
      exact (show Bool.true ≠ false from fun h => nomatch h) hPart
  have hNoA : EncounterContext.seasonA ∉ group := by
    intro hA
    rcases (hOwn .seasonA hA).2 with hFree | ⟨q, j, hq, hForms, hSupp, _, _⟩
    · exact hFree
    · have hj : j = 1 := hSupp
      subst hj
      cases q with
      | seasonA => exact Nat.lt_irrefl 0 hForms
      | seasonB => exact hNoB hq
  cases p with
  | seasonA => exact hNoA hp
  | seasonB => exact hNoB hp

/-- Pooling two complementary encounter contexts onto one `bucketOf` key (`confoundedSpec`)
breaks renewal for every group containing `.seasonA` (including `[.seasonA, .seasonB]`, which
runs a strict stock-`true` deficit `0 < n`), refutes `CanSustain` for `.seasonA`, and collapses
`.seasonB` into a unilateral self-loop; restoring the single structural field `bucketOf`
(`separatedSpec`) restores both `Renews` and `CoViableGroup` on `[.seasonA, .seasonB]`. -/
theorem confoundedEncounterBreaksMutualNourishment (t n : Nat)
    (hNeedPos : 0 < n) (hBal : n ≤ 2 * t) :
    Renews (encounterMake (separatedSpec t n)) encounterKinds [.seasonA, .seasonB] ∧
    CoViableGroup (encounterMake (separatedSpec t n)) encounterKinds encounterCut
      [.seasonA, .seasonB] ∧
    (∀ g : List EncounterContext, EncounterContext.seasonA ∈ g →
      ¬ Renews (encounterMake (confoundedSpec t n)) encounterKinds g) ∧
    ¬ Renews (encounterMake (confoundedSpec t n)) encounterKinds [.seasonA, .seasonB] ∧
    ¬ CanSustain (encounterMake (confoundedSpec t n)) encounterKinds (· = .seasonA) ∧
    (Dao.Core.Kernel.Arithmetic.total [.seasonA, .seasonB]
        (yields (encounterMake (confoundedSpec t n)) encounterKinds true) <
      Dao.Core.Kernel.Arithmetic.total [.seasonA, .seasonB]
        (fun p => (encounterMake (confoundedSpec t n)).takes p true)) ∧
    Renews (encounterMake (confoundedSpec t n)) encounterKinds [.seasonB] := by
  have hSepRen : Renews (encounterMake (separatedSpec t n)) encounterKinds [.seasonA, .seasonB] := by
    refine ⟨?_, ?_⟩
    · intro p hp
      cases p
      · exact .inr ⟨.seasonB, 1, .tail _ (.head _), Nat.zero_lt_succ 0, rfl, Nat.le_refl 2⟩
      · exact .inr ⟨.seasonA, 0, .head _, Nat.zero_lt_succ 0, rfl, Nat.le_refl 2⟩
    · intro s
      cases s
      · show 0 + (n + 0) ≤ yields (encounterMake (separatedSpec t n)) encounterKinds false .seasonA +
          (yields (encounterMake (separatedSpec t n)) encounterKinds false .seasonB + 0)
        rw [yieldsSepFalseA, yieldsSepFalseB, Nat.zero_add, Nat.add_zero, Nat.add_zero]
        exact hBal
      · show n + (0 + 0) ≤ yields (encounterMake (separatedSpec t n)) encounterKinds true .seasonA +
          (yields (encounterMake (separatedSpec t n)) encounterKinds true .seasonB + 0)
        rw [yieldsSepTrueA, yieldsSepTrueB, Nat.zero_add, Nat.add_zero, Nat.add_zero, Nat.zero_add]
        exact hBal
  have hSepCo : CoViableGroup (encounterMake (separatedSpec t n)) encounterKinds encounterCut
      [.seasonA, .seasonB] :=
    ⟨hSepRen,
     ⟨.seasonA, .head _, .inl ⟨0, rfl, Nat.zero_lt_succ 0, Nat.zero_lt_succ 1⟩⟩,
     ⟨.seasonB, .tail _ (.head _), .inl ⟨1, rfl, Nat.zero_lt_succ 0, Nat.zero_lt_succ 1⟩⟩,
     fun z => by
       cases z
       · exact separatedNotAloneFalse t n
       · exact separatedNotAloneTrue t n⟩
  have hConfNoA : ∀ g : List EncounterContext, EncounterContext.seasonA ∈ g →
      ¬ Renews (encounterMake (confoundedSpec t n)) encounterKinds g := by
    intro g hA ⟨hSupp, _⟩
    rcases hSupp .seasonA hA with hFree | ⟨q, j, _, hForms, hSup, _⟩
    · exact hFree
    · have hj : j = 1 := hSup
      subst hj
      cases q <;> exact Nat.lt_irrefl 0 hForms
  have hConfDeficit :
      Dao.Core.Kernel.Arithmetic.total [.seasonA, .seasonB]
        (yields (encounterMake (confoundedSpec t n)) encounterKinds true) <
      Dao.Core.Kernel.Arithmetic.total [.seasonA, .seasonB]
        (fun p => (encounterMake (confoundedSpec t n)).takes p true) := by
    show yields (encounterMake (confoundedSpec t n)) encounterKinds true .seasonA +
      (yields (encounterMake (confoundedSpec t n)) encounterKinds true .seasonB + 0) <
      n + (0 + 0)
    rw [yieldsConfTrueA, yieldsConfTrueB, Nat.add_zero, Nat.add_zero]
    exact hNeedPos
  have hConfLoopB : Renews (encounterMake (confoundedSpec t n)) encounterKinds [.seasonB] := by
    refine ⟨?_, ?_⟩
    · intro p hp
      cases hp with
      | head => exact .inr ⟨.seasonB, 0, .head _, Nat.zero_lt_succ 0, rfl, Nat.le_refl 2⟩
      | tail _ h => cases h
    · intro s
      cases s
      · show n + 0 ≤ yields (encounterMake (confoundedSpec t n)) encounterKinds false .seasonB + 0
        rw [yieldsConfFalseB, Nat.add_zero, Nat.add_zero]
        exact hBal
      · show 0 + 0 ≤ yields (encounterMake (confoundedSpec t n)) encounterKinds true .seasonB + 0
        rw [yieldsConfTrueB]
        exact Nat.le_refl 0
  exact ⟨hSepRen, hSepCo, hConfNoA, hConfNoA [.seasonA, .seasonB] (.head _),
    fun ⟨g, hRen, p, hp, hEq⟩ => hConfNoA g (hEq ▸ hp) hRen,
    hConfDeficit, hConfLoopB⟩

end Dao.Alignment.Theory.RecognizingReasonsAndEncounter
