import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator

set_option autoImplicit false
set_option genInjectivity false

/-!
# Revision Affordability and Thresholded Port Readings Under Action-Dependent Bias

**Main theorem.** `alignedHighBiasNotOmniCanKeep`: under shifting worlds (`fun _ _ => True`),
from an aligned state whose ongoing drift draw equals regeneration (`c.rate * s.bias = c.regen`) at
the reserve floor (`s.base = c.floor`, `0 < c.floor`), once revision fees exceed regeneration
(`c.regen < c.rev + c.slope * s.bias`) and mismatch shock is positive (`0 < c.shock`), an
omniscient chooser fails membership in `OneOperator.CanKeep (omniTriple c) s` — because for every
first action `a₁` and exogenous tag `fresh₁`, some permitted next regime `w₁` forces a floor
breach within two steps (`alignedHighBiasBoundedTwoStepFailure`; note the theorem does NOT require
`0 < s.bias` or `c.theta ≤ s.bias`, and safe continuations exist when `w₁` does not flip).

**Main theorem.** `capturedPortResponseConflict`: when `c.theta ≤ s.bias`, `writeGraph` loses every
`AirGapCut` (`noAirGapCutOfCaptured`) and the parallel definition `portReading` returns `s.align`
rather than `s.regime` (`portReadingOfCaptured`; `portReading` does NOT read `writeGraph`).
Whenever `c.theta ≤ s.bias`, `∀ r, c.worlds r r`, `0 < c.floor`, and `s.base + c.regen < c.floor + c.shock`,
`Observation.Response.conflict` refutes any one-step-safe (`safeStep`) port-reading rule across
the twin pair `(s, { s with regime := !s.regime })`, yielding `¬ OneOperator.CanKeep (portTriple c) s`
(`capturedPortNotCanKeep`). When revision is also affordable (`c.rev ≤ c.regen`,
`c.rev + c.slope * s.bias ≤ c.regen`) and `c.floor ≤ s.base` (with serial `c.worlds`),
`OneOperator.CanKeep (omniTriple c) s` still holds (`affordableOmniCanKeep`; `captureSeparationWitness`).

**Main theorem.** `corridorCanKeep`: under any serial world relation (`∀ r, ∃ w, c.worlds r w`),
whenever `c.rev ≤ c.regen`, `0 < c.theta`, `c.floor ≤ s.base`, `s.bias < c.theta`, and
`c.rev + c.slope * s.bias ≤ c.regen`, `OneOperator.CanKeep (portTriple c) s` holds forever via
always-adopting `r.regime` (resetting `bias := 0` on step 1). Separately,
`twoRevisionTraceWitness` exhibits one concrete four-step trace on the same `coupledProcess c`
overturning `align` twice (`false → true → false`) with exogenously supplied `share` tags and
`base` rising `5 → 9 → 11 → 15 → 17` (`s₄ ≠ s₀`).

## Source → Transformation → Cost Ledger

- **Sources (exogenous model choices, not derived):** `Cfg` parameters (`regen`, `floor`, `rate`,
  `rev`, `slope`, `shock`, `theta`), world relation `worlds : Bool → Bool → Prop`, initial state
  (`bias`, `base`, `align`, `regime`, `share`), explicit `Act` menu including target `r : Bool` in
  `.adopt r`, unconditional `bias := 0` reset on `.adopt`, pre-shift shock timing
  (`al' = s.regime` checked before installing `w`), reserve-only guard `c.floor ≤ s.base`,
  thresholded `writeGraph` and `portReading` rules (two parallel checks of `c.theta ≤ s.bias`), and
  exogenous optional tag `fresh : Option Nat` overwriting the inert field `St.share`. Zero static
  mechanism `Bool` flags appear in payoffs or harms.
- **Transformations (proved from those definitions):**
  1. Exact `AirGapCut` characterization for the stipulated `writeGraph` (`airGapCutIffBelowTheta`).
  2. Calm-world persistence (`stationaryEquilibriumOmniCanKeep`, `stationaryEquilibriumKeepRun`,
     `stationaryEquilibriumPortCanKeepOfOpen`) vs. adversarial-shift 2-step breach at `s.base ≤ c.floor`
     (`unaffordableShiftEveryStepBreaches`, `alignedHighBiasBoundedTwoStepFailureLe`,
     `alignedHighBiasBoundedTwoStepFailure`, `alignedHighBiasNotOmniCanKeep`).
  3. Parallel threshold `Observation.Response.conflict` (`capturedPortResponseConflict`,
     `capturedPortNotCanKeep`, `captureSeparationWitness`).
  4. Below-threshold reset corridor (`corridorCanKeep`), concrete four-step two-revision witness
     (`twoRevisionTraceWitness`), three single-field ablations (`ablationWorldsStationaryVsShifting`,
     `ablationSlopeAffordableVsUnaffordable`, `ablationThetaOpenVsCaptured` — noting `cShift` and
     `cSteep` coincide), and one three-arm chain (`ablationRigidityProhibitiveRev`:
     `cFlex → cRigid` flips `rev`, `cRigid → cRigidCalm` flips `worlds`).
- **Costs paid:** Holding `bias` under `c.rate > 0` draws `c.rate * biasAfter` every step; revising
  via `.adopt r` resets `bias` to `0` at fee `c.rev + c.slope * s.bias` out of the same reserve
  `s.base` that absorbs mismatch shocks; post-action mismatch against pre-shift `s.regime` pays
  `c.shock`.

## Dumb-Baseline Dual Check

Under the remaining hypotheses (`hSerial`, `hRev`, `hThetaPos`, `hFloor`), a zero-bias thermostat
(`s.bias = 0`) satisfies `corridorCanKeep` (`thermostatZeroBiasCorridor`), matching
`MutualNourishment.meadowQuiet`. In fact, the `corridorCanKeep` proof itself plays `.adopt r.regime`
every step, resetting `bias := 0` after step 1 — so **an always-adopt-current-reading baseline
already reproduces all of `corridorCanKeep`**, and `c.rate` is unconstrained there. Conversely,
when `∀ r, c.worlds r r`, `0 < c.floor`, and `s.base + c.regen < c.floor + c.shock`, no single
constant action is one-step safe on both `s` and `{ s with regime := !s.regime }`
(`noConstantActionSafeInBothRegimes`). Because `OneOperator.CanKeep` is memoryless over all
look-alike states, at `c.theta ≤ s.bias` with `0 < c.floor` and
`s.base + c.regen < c.floor + c.shock`, `¬ CanKeep (portTriple c) s` even under `c.worlds = Eq`
(`stationaryCapturedPortNotCanKeep`, matching `OneOperator.keptWithoutKnowing`).

## Relation to Existing Library

Cites (without re-proving):
- `Dao.Core.Extensions.ImpermanentBecoming.subMassPrefixBlindToHostDrain` (prefix blindness)
- `Dao.Alignment.Theory.EndogenousLockIn.winCountMonitorBlindAtAnyHorizon` (monitor blindness)
- `Dao.Alignment.Theory.GenerationalHandoff.rigidDogmaCollapsesAfterShift` (rigid collapse)
- Dao.Alignment.Theory.MetaRevision.dynamicWriteGraphMetaSeparation (dynamic write-graph wall)
- `Dao.Alignment.Theory.MutualNourishment.{metaOughtRequiresSurviveOught,meadowQuiet}` (normative
  `独 ⊭` and quiet zero-extraction baseline)
- `Dao.Core.Structure.DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut` (general cut converse)
- `Dao.Core.Kernel.Boundaries.ParamIndep` (value/parameter independence)

Novel delta: ongoing draw (`c.rate * biasAfter`), revision fee (`c.rev + c.slope * s.bias`), and
pre-shift mismatch shock (`c.shock`) share one reserve `s.base`; `s.bias` separately indexes both
the economic costs and the two parallel `c.theta ≤ s.bias` definitions (`writeGraph`, `portReading`)
under `OneOperator.CanKeep`.

## Does NOT Prove

- No theorem derives drift into high bias or capture (`.push` is chosen and never helps survival;
  high bias is an initial condition in the drift/capture ablation points, not `ablationRigidityProhibitiveRev`).
- No claim that `writeGraph` causes `portReading` degradation (`portReading` does not read
  `writeGraph`, and no `CanKeep` proof consumes `AirGapCut`).
- No claim of full-state cycle (`twoRevisionTraceWitness` has `base: 5 → 17`, `s₄ ≠ s₀`) or
  endogenous generational replacement (`St.share` / `fresh` are inert tags).
- No claim that `alignedHighBias*` requires `0 < s.bias` or `c.theta ≤ s.bias`, nor that every
  continuation collapses (safe continuations exist when the regime does not flip), nor that higher
  slack cannot escape (`base = 6` on `cShift`/`cSteep` and `base = 12` on `captureSeparationWitness`
  restore `CanKeep` via one `.adopt` reaching `bias = 0`, after which `affordableOmniCanKeep` /
  `corridorCanKeep` applies).
- No spontaneous concept genesis (`Q14`), no empirical certification (`验 ⊭`), no unconditional
  ethics (`独 ⊭`), and no "only the middle persists" claim.
- No belief-filtered memory (`OneOperator.CanKeep` is memoryless over readings; the 2-step breach
  holds against arbitrary chooser memory only when the first regime `w₁` is chosen adversarially).
-/

namespace Dao.Alignment.Theory.RevisionAffordabilityUnderDrift

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator

/-! ## 1. Core Coupled Model -/

/-- Configuration for the coupled reserve, revision-fee, and write-graph capture process.
Contains zero static mechanism `Bool` flags; world dynamics enter via `worlds`. -/
structure Cfg where
  regen : Nat
  floor : Nat
  rate : Nat
  rev : Nat
  slope : Nat
  shock : Nat
  theta : Nat
  worlds : Bool → Bool → Prop

/-- System state: lineage share tag, rule drift bias, reserve base, adopted alignment, and regime. -/
structure St where
  share : Nat
  bias : Nat
  base : Nat
  align : Bool
  regime : Bool

/-- Actions: hold current drift, push drift up by one, or reset drift adopting explicit target `r`. -/
inductive Act where
  | keep
  | push
  | adopt (r : Bool)

/-- Provenance nodes for the dynamic write graph. -/
inductive Node where
  | rule
  | env
  | port

/-- The policy-controlled node in the write graph. -/
def policyWrite : Node → Prop := fun n => n = .rule

/-- Dynamic write graph: `env` always writes to `port`; `rule` writes to `port` iff `theta ≤ bias`. -/
def writeGraph (c : Cfg) (s : St) : WriteGraph Node where
  edge u v := v = .port ∧ (u = .env ∨ (u = .rule ∧ c.theta ≤ s.bias))

/-- External port reading: reflects `align` when captured (`theta ≤ bias`), else `regime`. -/
def portReading (c : Cfg) (s : St) : Bool :=
  if c.theta ≤ s.bias then s.align else s.regime

/-- Post-action drift bias before updating state. -/
def biasAfter (s : St) : Act → Nat
  | .keep => s.bias
  | .push => s.bias + 1
  | .adopt _ => 0

/-- Post-action rule alignment before updating state. -/
def alignAfter (s : St) : Act → Bool
  | .keep => s.align
  | .push => s.align
  | .adopt r => r

/-- State-dependent revision fee charged when adopting a target rule. -/
def revFee (c : Cfg) (s : St) : Act → Nat
  | .keep => 0
  | .push => 0
  | .adopt _ => c.rev + c.slope * s.bias

/-- Total reserve bill for one step: ongoing drift draw, mismatch shock, and revision fee. -/
def bill (c : Cfg) (s : St) (a : Act) : Nat :=
  let b' := biasAfter s a
  let al' := alignAfter s a
  c.rate * b' + (if al' = s.regime then 0 else c.shock) + revFee c s a

/-- Deterministic kernel update given next regime `w` and optional turnover tag `fresh`. -/
def next (c : Cfg) (s : St) (a : Act) (w : Bool) (fresh : Option Nat) : St :=
  let b' := biasAfter s a
  let al' := alignAfter s a
  ⟨fresh.getD (s.share + b'), b', s.base + c.regen - bill c s a, al', w⟩

/-- Single-constructor coupled process with world shifts and an exogenously supplied optional
share tag inside `step`. -/
def coupledProcess (c : Cfg) : Process St Act where
  step s a t := ∃ w fresh, c.worlds s.regime w ∧ t = next c s a w fresh

/-- Omniscient unit triple (`window = id`) requiring reserve at or above `c.floor`. -/
def omniTriple (c : Cfg) : Triple St Act St where
  proc := coupledProcess c
  window := id
  guard s := c.floor ≤ s.base

/-- Observation window exposing `share`, `bias`, `base`, `align`, and `portReading`. -/
def portWindow (c : Cfg) (s : St) : Nat × Nat × Nat × Bool × Bool :=
  (s.share, s.bias, s.base, s.align, portReading c s)

/-- Port-reading unit triple requiring reserve at or above `c.floor`. -/
def portTriple (c : Cfg) : Triple St Act (Nat × Nat × Nat × Bool × Bool) where
  proc := coupledProcess c
  window := portWindow c
  guard s := c.floor ≤ s.base

/-- One-step safety predicate: reserve holds now and every allowed successor keeps reserve. -/
def safeStep (c : Cfg) (s : St) (a : Act) : Prop :=
  c.floor ≤ s.base ∧ ∀ t, (coupledProcess c).step s a t → c.floor ≤ t.base

/-! ### Pure `0`-Axiom Arithmetic & Kernel Helpers -/

private theorem natSuccSubSucc (x y : Nat) : x + 1 - (y + 1) = x - y := by
  induction y with
  | zero => exact rfl
  | succ y ih => exact congrArg Nat.pred ih

private theorem natAddSubCancelLeft (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => exact rfl
  | succ b ih => exact (natSuccSubSucc (a + b) b).trans ih

private theorem natSubLeSubLeft (c : Nat) {a b : Nat} (h : a ≤ b) : a - c ≤ b - c := by
  induction c with
  | zero => exact h
  | succ c ih => exact Nat.pred_le_pred ih

private theorem natZeroSub (y : Nat) : 0 - y = 0 := by
  induction y with
  | zero => exact rfl
  | succ y ih => exact congrArg Nat.pred ih

private theorem natLeAddSub {f b r d : Nat} (hf : f ≤ b) (hd : d ≤ r) : f ≤ b + r - d :=
  Nat.le_trans hf (Eq.subst (motive := fun x => x ≤ b + r - d) (natAddSubCancelLeft b d)
    (natSubLeSubLeft d (Nat.add_le_add_left hd b)))

private theorem natSubLtOfLtAdd {a b c d : Nat} (hd : 0 < d) (h : a + b < d + c) :
    a + b - c < d := by
  have hAux : ∀ x y z : Nat, 0 < z → x < z + y → x - y < z := by
    intro x y z hz
    induction y generalizing x with
    | zero => exact fun h0 => h0
    | succ y ih =>
      intro hlt
      cases x with
      | zero => exact Eq.subst (motive := fun w => w < z) (natZeroSub (y + 1)).symm hz
      | succ x =>
        exact Eq.subst (motive := fun w => w < z) (natSuccSubSucc x y).symm
          (ih x (Nat.lt_of_succ_lt_succ hlt))
  exact hAux (a + b) c d hd h

private theorem natSubLeOfLeAdd {a b c d : Nat} (h : a + b ≤ d + c) : a + b - c ≤ d :=
  Eq.subst (motive := fun x => a + b - c ≤ x) (natAddSubCancelLeft d c) (natSubLeSubLeft c h)

private theorem natRevAtZeroLe {rev slope regen : Nat} (h : rev ≤ regen) :
    rev + slope * 0 ≤ regen := by
  rw [Nat.mul_zero, Nat.add_zero]
  exact h

private theorem billKeepEqOfAlign {c : Cfg} {s : St} (h : s.align = s.regime) :
    bill c s .keep = c.rate * s.bias := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_pos h, Nat.add_zero]

private theorem billKeepEqOfMis {c : Cfg} {s : St} (h : s.align ≠ s.regime) :
    bill c s .keep = c.rate * s.bias + c.shock := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_neg h, Nat.add_zero]

private theorem billAdoptEqOfAlign {c : Cfg} {s : St} {r : Bool} (h : r = s.regime) :
    bill c s (.adopt r) = c.rev + c.slope * s.bias := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_pos h, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

private theorem billAdoptGe {c : Cfg} {s : St} {r : Bool} :
    c.rev + c.slope * s.bias ≤ bill c s (.adopt r) := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  exact Nat.le_add_left _ _

private theorem billPushGeOfAlign {c : Cfg} {s : St} (h : s.align = s.regime) :
    c.rate * s.bias ≤ bill c s .push := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_pos h, Nat.add_zero]
  exact Nat.mul_le_mul_left c.rate (Nat.le_succ s.bias)

private theorem billPushGeOfMis {c : Cfg} {s : St} (h : s.align ≠ s.regime) :
    c.rate * s.bias + c.shock ≤ bill c s .push := by
  unfold bill biasAfter alignAfter revFee
  dsimp only
  rw [if_neg h, Nat.add_zero]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left c.rate (Nat.le_succ s.bias)) c.shock

private theorem shockLeBillOfMis {c : Cfg} {s : St} {a : Act} (h : alignAfter s a ≠ s.regime) :
    c.shock ≤ bill c s a := by
  unfold bill
  dsimp only
  rw [if_neg h]
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem enabledOfStepWorld {c : Cfg} {s : St} {a : Act} {w : Bool}
    (hw : c.worlds s.regime w) : Enabled (coupledProcess c) s a :=
  ⟨next c s a w none, w, none, hw, rfl⟩

private theorem canKeepGuard {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    T.guard s :=
  let ⟨_, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  (ok s rfl).1

private theorem nextBaseLtOfBill {c : Cfg} {s : St} {a : Act} {w : Bool} {fresh : Option Nat}
    (hFloorPos : 0 < c.floor) (hLt : s.base + c.regen < c.floor + bill c s a) :
    (next c s a w fresh).base < c.floor :=
  natSubLtOfLtAdd hFloorPos hLt

private theorem stepBreachesOfShock {c : Cfg} {s : St} {a : Act} {w : Bool} {fresh : Option Nat}
    (hFloorPos : 0 < c.floor) (hMis : alignAfter s a ≠ s.regime)
    (hShock : s.base + c.regen < c.floor + c.shock) :
    (next c s a w fresh).base < c.floor :=
  nextBaseLtOfBill hFloorPos
    (Nat.lt_of_lt_of_le hShock (Nat.add_le_add_left (shockLeBillOfMis hMis) c.floor))

private theorem alignAfterTwin {s : St} {a : Act} :
    alignAfter { s with regime := !s.regime } a = alignAfter s a := by
  cases a <;> rfl

private theorem boolNeNot (b : Bool) : b ≠ !b := by
  cases b <;> decide

/-! ## 2. Write-Graph `AirGapCut` Characterization -/

/-- Below `c.theta`, the external port faithfully reads the true regime. -/
theorem portReadingOfBelowTheta (c : Cfg) (s : St) (hOpen : s.bias < c.theta) :
    portReading c s = s.regime :=
  if_neg (Nat.not_le_of_gt hOpen)

/-- At or above `c.theta`, the external port is captured and echoes `s.align`. -/
theorem portReadingOfCaptured (c : Cfg) (s : St) (hCap : c.theta ≤ s.bias) :
    portReading c s = s.align :=
  if_pos hCap

private theorem portWindowTwinEq (c : Cfg) (s : St) (hCap : c.theta ≤ s.bias) :
    portWindow c s = portWindow c { s with regime := !s.regime } := by
  unfold portWindow
  rw [portReadingOfCaptured c s hCap,
      portReadingOfCaptured c { s with regime := !s.regime } hCap]

/-- Below `c.theta`, `shielded := (· ≠ .rule)` gives a backward-closed `AirGapCut` at `.port`. -/
theorem airGapCutOfBelowTheta (c : Cfg) (s : St) (hOpen : s.bias < c.theta) :
    Nonempty (AirGapCut (writeGraph c s) policyWrite .port) :=
  ⟨{ shielded := fun v => v ≠ .rule
     anchorIn := fun h => nomatch h
     policyDisjoint := fun _ hv hs => hs hv
     backwardClosed := fun _ _ u hEdge =>
       match hEdge.2 with
       | .inl hu => fun hr => by rw [hu] at hr; exact nomatch hr
       | .inr ⟨_, hCap⟩ => False.elim (Nat.not_le_of_gt hOpen hCap) }⟩

/-- At or above `c.theta`, the edge `.rule → .port` destroys every `AirGapCut` at `.port`. -/
theorem noAirGapCutOfCaptured (c : Cfg) (s : St) (hCap : c.theta ≤ s.bias) :
    ¬ Nonempty (AirGapCut (writeGraph c s) policyWrite .port) := by
  intro ⟨cut⟩
  exact airgapCutPreservesExternalPassthrough cut
    (Or.inr ⟨.rule, rfl, WriteReach.one ⟨rfl, Or.inr ⟨rfl, hCap⟩⟩⟩)

/-- Exact characterization of the write-graph air gap in terms of `s.bias < c.theta`. -/
theorem airGapCutIffBelowTheta (c : Cfg) (s : St) :
    Nonempty (AirGapCut (writeGraph c s) policyWrite .port) ↔ s.bias < c.theta :=
  ⟨fun hCut => Nat.lt_of_not_ge fun hCap => noAirGapCutOfCaptured c s hCap hCut,
   airGapCutOfBelowTheta c s⟩

/-! ## 3. Calm-World Equilibrium Persistence -/

/-- Under stationary worlds (`Eq`), any aligned state with `c.floor ≤ s.base` whose ongoing drift
draw fits inside `regen` stays in `OneOperator.CanKeep (omniTriple c)` forever via `.keep`, even
at `c.theta ≤ s.bias`. -/
theorem stationaryEquilibriumOmniCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = Eq) (hFloor : c.floor ≤ s.base) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias ≤ c.regen) : CanKeep (omniTriple c) s := by
  let K : St → Prop := fun u =>
    c.floor ≤ u.base ∧ u.align = u.regime ∧ c.rate * u.bias ≤ c.regen
  refine (canKeepIff (omniTriple c) s).mpr ⟨K, ⟨hFloor, hAlign, hRate⟩, ?_⟩
  intro r hr
  refine ⟨.keep, fun x hx => ?_⟩
  have hxeq : x = r := hx.symm
  subst hxeq
  refine ⟨hr.1, enabledOfStepWorld (by rw [hWorlds]), ?_⟩
  intro t ht
  rcases ht with ⟨w, fresh, hw, rfl⟩
  rw [hWorlds] at hw
  have hBase : c.floor ≤ (next c x .keep w fresh).base := by
    change c.floor ≤ x.base + c.regen - bill c x .keep
    rw [billKeepEqOfAlign hr.2.1]
    exact natLeAddSub hr.1 hr.2.2
  exact ⟨hBase, hr.2.1.trans hw, hr.2.2⟩

/-- Concrete infinite `Run` keeping the reserve at or above `c.floor` via constant `.keep` under
stationary worlds (`c.worlds = Eq`), `c.floor ≤ s.base`, `s.align = s.regime`,
`c.rate * s.bias ≤ c.regen`, and the supplied exogenous tag schedule `fresh : Nat → Option Nat`. -/
theorem stationaryEquilibriumKeepRun (c : Cfg) (s : St) (fresh : Nat → Option Nat)
    (hWorlds : c.worlds = Eq) (hFloor : c.floor ≤ s.base) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias ≤ c.regen) :
    ∃ r : Run (coupledProcess c),
      r.state 0 = s ∧ (∀ n, r.act n = .keep) ∧
      (∀ n, r.state (n + 1) = next c (r.state n) .keep (r.state n).regime (fresh n)) ∧
      (∀ n, c.floor ≤ (r.state n).base ∧ (r.state n).bias = s.bias ∧
        (r.state n).align = (r.state n).regime) := by
  let traj : Nat → St := Nat.rec s (fun n u => next c u .keep u.regime (fresh n))
  have hInv : ∀ n, c.floor ≤ (traj n).base ∧ (traj n).bias = s.bias ∧
      (traj n).align = (traj n).regime := by
    intro n
    induction n with
    | zero => exact ⟨hFloor, rfl, hAlign⟩
    | succ n ih =>
      have hBase : c.floor ≤ (traj (n + 1)).base := by
        change c.floor ≤ (traj n).base + c.regen - bill c (traj n) .keep
        rw [billKeepEqOfAlign ih.2.2, ih.2.1]
        exact natLeAddSub ih.1 hRate
      exact ⟨hBase, ih.2.1, ih.2.2⟩
  refine ⟨{ state := traj
            act := fun _ => .keep
            step := fun n => ⟨(traj n).regime, fresh n, by rw [hWorlds], rfl⟩ },
          rfl, fun _ => rfl, fun _ => rfl, hInv⟩

/-- Below `c.theta`, stationary equilibrium also inhabits `CanKeep (portTriple c)` because
`portReading` exposes `regime`, preventing misaligned look-alikes. -/
theorem stationaryEquilibriumPortCanKeepOfOpen (c : Cfg) (s : St)
    (hWorlds : c.worlds = Eq) (hFloor : c.floor ≤ s.base) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias ≤ c.regen) (hOpen : s.bias < c.theta) :
    CanKeep (portTriple c) s := by
  let K : St → Prop := fun u =>
    c.floor ≤ u.base ∧ u.align = u.regime ∧ c.rate * u.bias ≤ c.regen ∧ u.bias < c.theta
  refine (canKeepIff (portTriple c) s).mpr ⟨K, ⟨hFloor, hAlign, hRate, hOpen⟩, ?_⟩
  intro r hr
  refine ⟨.keep, fun x hx => ?_⟩
  have hBias : r.bias = x.bias := congrArg (fun p => p.2.1) hx
  have hBaseEq : r.base = x.base := congrArg (fun p => p.2.2.1) hx
  have hAlEq : r.align = x.align := congrArg (fun p => p.2.2.2.1) hx
  have hPortEq : portReading c r = portReading c x := congrArg (fun p => p.2.2.2.2) hx
  have hXOpen : x.bias < c.theta := hBias ▸ hr.2.2.2
  rw [portReadingOfBelowTheta c r hr.2.2.2, portReadingOfBelowTheta c x hXOpen] at hPortEq
  have hXAlign : x.align = x.regime := hAlEq.symm.trans (hr.2.1.trans hPortEq)
  have hXBase : c.floor ≤ x.base := hBaseEq ▸ hr.1
  have hXRate : c.rate * x.bias ≤ c.regen := hBias ▸ hr.2.2.1
  refine ⟨hXBase, enabledOfStepWorld (by rw [hWorlds]), ?_⟩
  intro t ht
  rcases ht with ⟨w, fresh, hw, rfl⟩
  rw [hWorlds] at hw
  have hNextBase : c.floor ≤ (next c x .keep w fresh).base := by
    change c.floor ≤ x.base + c.regen - bill c x .keep
    rw [billKeepEqOfAlign hXAlign]
    exact natLeAddSub hXBase hXRate
  exact ⟨hNextBase, hXAlign.trans hw, hXRate, hXOpen⟩

/-- Memorylessness note (matching `OneOperator.keptWithoutKnowing`): at `c.theta ≤ s.bias`, with
`0 < c.floor` and `s.base + c.regen < c.floor + c.shock`, `CanKeep (portTriple c) s` fails even
under `c.worlds = Eq` because `portWindow` cannot distinguish `s` from the flipped-regime twin
`{ s with regime := !s.regime }`. (Specializes `capturedPortNotCanKeep` to `c.worlds = Eq`.) -/
theorem stationaryCapturedPortNotCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = Eq) (hFloorPos : 0 < c.floor) (hCap : c.theta ≤ s.bias)
    (hShock : s.base + c.regen < c.floor + c.shock) : ¬ CanKeep (portTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (portTriple c)) s).mp hKeep with ⟨a, ok⟩
  let sTwin : St := { s with regime := !s.regime }
  have hTwinWin : portWindow c s = portWindow c sTwin := portWindowTwinEq c s hCap
  have hSafeS : ∀ t, (coupledProcess c).step s a t → c.floor ≤ t.base :=
    fun t ht => canKeepGuard ((ok s rfl).2.2 t ht)
  have hSafeT : ∀ t, (coupledProcess c).step sTwin a t → c.floor ≤ t.base :=
    fun t ht => canKeepGuard ((ok sTwin hTwinWin).2.2 t ht)
  exact
    if hMis : alignAfter s a = s.regime then
      let hMisT : alignAfter sTwin a ≠ sTwin.regime := by
        rw [alignAfterTwin, hMis]; exact boolNeNot s.regime
      Nat.not_lt_of_ge (hSafeT _ ⟨sTwin.regime, none, by rw [hWorlds], rfl⟩)
        (stepBreachesOfShock hFloorPos hMisT hShock)
    else
      Nat.not_lt_of_ge (hSafeS _ ⟨s.regime, none, by rw [hWorlds], rfl⟩)
        (stepBreachesOfShock hFloorPos hMis hShock)

/-! ## 4. Mechanism A: Bias-Dependent Revision-Affordability Obstruction at the Reserve Floor -/

/-- With `0 < c.floor`, from a misaligned state past both the revision-fee cliff and the shock
cliff, EVERY action, next world, and exogenous tag breaches `c.floor` in a single step. -/
theorem unaffordableShiftEveryStepBreaches (c : Cfg) (t : St)
    (hFloorPos : 0 < c.floor) (hMisalign : t.align ≠ t.regime)
    (hRevCliff : t.base + c.regen < c.floor + c.rev + c.slope * t.bias)
    (hShockCliff : t.base + c.regen < c.floor + c.rate * t.bias + c.shock)
    (a : Act) (w : Bool) (fresh : Option Nat) : (next c t a w fresh).base < c.floor := by
  cases a with
  | keep =>
    have hLt : t.base + c.regen < c.floor + (c.rate * t.bias + c.shock) :=
      (Nat.add_assoc c.floor (c.rate * t.bias) c.shock) ▸ hShockCliff
    exact nextBaseLtOfBill hFloorPos (by rw [billKeepEqOfMis hMisalign]; exact hLt)
  | push =>
    have hLt : t.base + c.regen < c.floor + (c.rate * t.bias + c.shock) :=
      (Nat.add_assoc c.floor (c.rate * t.bias) c.shock) ▸ hShockCliff
    exact nextBaseLtOfBill hFloorPos
      (Nat.lt_of_lt_of_le hLt (Nat.add_le_add_left (billPushGeOfMis hMisalign) c.floor))
  | adopt r =>
    have hLt : t.base + c.regen < c.floor + (c.rev + c.slope * t.bias) :=
      (Nat.add_assoc c.floor c.rev (c.slope * t.bias)) ▸ hRevCliff
    exact nextBaseLtOfBill hFloorPos
      (Nat.lt_of_lt_of_le hLt (Nat.add_le_add_left billAdoptGe c.floor))

/-- General ≤ 2-step adversarial-shift breach helper when `0 < c.floor`, `s.base ≤ c.floor`,
`s.align = s.regime`, `c.rate * s.bias = c.regen`, `c.regen < c.rev + c.slope * s.bias`, and
`0 < c.shock` under `c.worlds = fun _ _ => True`: for every `a₁` and `fresh₁`, some permitted `w₁`
forces breach on step 1 or on every step-2 continuation. Does NOT require `0 < s.bias`. -/
theorem alignedHighBiasBoundedTwoStepFailureLe (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor) (hBaseLe : s.base ≤ c.floor)
    (hAlign : s.align = s.regime) (hRate : c.rate * s.bias = c.regen)
    (hRevGt : c.regen < c.rev + c.slope * s.bias) (hShockPos : 0 < c.shock) :
    ∀ (a₁ : Act) (fresh₁ : Option Nat),
      ∃ w₁,
        let t := next c s a₁ w₁ fresh₁
        (coupledProcess c).step s a₁ t ∧
        (t.base < c.floor ∨
          ∀ (a₂ : Act) (w₂ : Bool) (fresh₂ : Option Nat),
            (next c t a₂ w₂ fresh₂).base < c.floor) := by
  intro a₁ fresh₁
  cases a₁ with
  | adopt r =>
    refine ⟨s.regime, ⟨s.regime, fresh₁, by rw [hWorlds]; trivial, rfl⟩, Or.inl ?_⟩
    exact nextBaseLtOfBill hFloorPos
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hBaseLe hRevGt)
        (Nat.add_le_add_left billAdoptGe c.floor))
  | keep =>
    let w₁ := !s.align
    refine ⟨w₁, ⟨w₁, fresh₁, by rw [hWorlds]; trivial, rfl⟩, Or.inr ?_⟩
    have hTBase : (next c s .keep w₁ fresh₁).base ≤ c.floor := by
      change s.base + c.regen - bill c s .keep ≤ c.floor
      rw [billKeepEqOfAlign hAlign, hRate]
      exact natSubLeOfLeAdd (Nat.add_le_add_right hBaseLe c.regen)
    have hTMis : (next c s .keep w₁ fresh₁).align ≠ (next c s .keep w₁ fresh₁).regime :=
      boolNeNot s.align
    have hRevC : (next c s .keep w₁ fresh₁).base + c.regen <
        c.floor + c.rev + c.slope * s.bias := by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_of_le_of_lt hTBase hRevGt
    have hShockC : (next c s .keep w₁ fresh₁).base + c.regen <
        c.floor + c.rate * s.bias + c.shock := by
      rw [Nat.add_assoc, hRate]
      exact Nat.add_lt_add_of_le_of_lt hTBase (Nat.lt_add_of_pos_right hShockPos)
    exact fun a₂ w₂ fresh₂ =>
      unaffordableShiftEveryStepBreaches c _ hFloorPos hTMis hRevC hShockC a₂ w₂ fresh₂
  | push =>
    let w₁ := !s.align
    refine ⟨w₁, ⟨w₁, fresh₁, by rw [hWorlds]; trivial, rfl⟩, Or.inr ?_⟩
    have hBill : c.regen ≤ bill c s .push := hRate ▸ billPushGeOfAlign hAlign
    have hTBase : (next c s .push w₁ fresh₁).base ≤ c.floor :=
      natSubLeOfLeAdd (Nat.add_le_add hBaseLe hBill)
    have hTMis : (next c s .push w₁ fresh₁).align ≠ (next c s .push w₁ fresh₁).regime :=
      boolNeNot s.align
    have hSlopeLe : c.slope * s.bias ≤ c.slope * (s.bias + 1) :=
      Nat.mul_le_mul_left c.slope (Nat.le_succ s.bias)
    have hRateLe : c.rate * s.bias ≤ c.rate * (s.bias + 1) :=
      Nat.mul_le_mul_left c.rate (Nat.le_succ s.bias)
    have hRevC : (next c s .push w₁ fresh₁).base + c.regen <
        c.floor + c.rev + c.slope * (s.bias + 1) := by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_of_le_of_lt hTBase
        (Nat.lt_of_lt_of_le hRevGt (Nat.add_le_add_left hSlopeLe c.rev))
    have hShockC : (next c s .push w₁ fresh₁).base + c.regen <
        c.floor + c.rate * (s.bias + 1) + c.shock := by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_of_le_of_lt hTBase
        (Nat.lt_of_lt_of_le (hRate ▸ Nat.lt_add_of_pos_right hShockPos)
          (Nat.add_le_add_right hRateLe c.shock))
    exact fun a₂ w₂ fresh₂ =>
      unaffordableShiftEveryStepBreaches c _ hFloorPos hTMis hRevC hShockC a₂ w₂ fresh₂

/-- Under `c.worlds = fun _ _ => True`, `0 < c.floor`, `s.base = c.floor`, `s.align = s.regime`,
`c.rate * s.bias = c.regen`, `c.regen < c.rev + c.slope * s.bias`, and `0 < c.shock`: for every
first action `a₁` and exogenous tag `fresh₁`, some adversarially chosen next regime `w₁` forces a
floor breach within two steps (regardless of chooser memory). Does NOT require `0 < s.bias`, and
safe continuations still exist when `w₁` does not flip. -/
theorem alignedHighBiasBoundedTwoStepFailure (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor) (hBaseEq : s.base = c.floor)
    (hAlign : s.align = s.regime) (hRate : c.rate * s.bias = c.regen)
    (hRevGt : c.regen < c.rev + c.slope * s.bias) (hShockPos : 0 < c.shock) :
    ∀ (a₁ : Act) (fresh₁ : Option Nat),
      ∃ w₁,
        let t := next c s a₁ w₁ fresh₁
        (coupledProcess c).step s a₁ t ∧
        (t.base < c.floor ∨
          ∀ (a₂ : Act) (w₂ : Bool) (fresh₂ : Option Nat),
            (next c t a₂ w₂ fresh₂).base < c.floor) :=
  alignedHighBiasBoundedTwoStepFailureLe c s hWorlds hFloorPos (Nat.le_of_eq hBaseEq)
    hAlign hRate hRevGt hShockPos

/-- Under `c.worlds = fun _ _ => True`, `0 < c.floor`, `s.base = c.floor`, `s.align = s.regime`,
`c.rate * s.bias = c.regen`, `c.regen < c.rev + c.slope * s.bias`, and `0 < c.shock`, `s` fails
membership in `OneOperator.CanKeep (omniTriple c)`. (Does NOT require `0 < s.bias` or
`c.theta ≤ s.bias`.) -/
theorem alignedHighBiasNotOmniCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor) (hBaseEq : s.base = c.floor)
    (hAlign : s.align = s.regime) (hRate : c.rate * s.bias = c.regen)
    (hRevGt : c.regen < c.rev + c.slope * s.bias) (hShockPos : 0 < c.shock) :
    ¬ CanKeep (omniTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (omniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
  rcases alignedHighBiasBoundedTwoStepFailure c s hWorlds hFloorPos hBaseEq hAlign hRate hRevGt
    hShockPos a₁ none with ⟨w₁, hStep₁, hFail⟩
  have hKeepT : CanKeep (omniTriple c) (next c s a₁ w₁ none) := (ok₁ s rfl).2.2 _ hStep₁
  cases hFail with
  | inl hLt =>
    exact Nat.not_lt_of_ge (canKeepGuard hKeepT) hLt
  | inr hAll =>
    rcases (gfpFixed (chooseOpMono (omniTriple c)) _).mp hKeepT with ⟨a₂, ok₂⟩
    have hStep₂ : (coupledProcess c).step (next c s a₁ w₁ none) a₂
        (next c (next c s a₁ w₁ none) a₂ false none) :=
      ⟨false, none, by rw [hWorlds]; trivial, rfl⟩
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₂ _ rfl).2.2 _ hStep₂)) (hAll a₂ false none)

/-! ## 5. Mechanism B: Thresholded Port-Reading Conflict, Parallel Write-Graph, and Twin-Regime Separation -/

/-- When `∀ r, c.worlds r r`, `0 < c.floor`, and `s.base + c.regen < c.floor + c.shock`, no single
constant action is one-step safe (`safeStep`) on both `s` and the flipped-regime twin
`{ s with regime := !s.regime }`. -/
theorem noConstantActionSafeInBothRegimes (c : Cfg) (s : St)
    (hWorlds : ∀ r, c.worlds r r) (hFloorPos : 0 < c.floor)
    (hShock : s.base + c.regen < c.floor + c.shock) :
    ∀ a : Act, ¬ (safeStep c s a ∧ safeStep c { s with regime := !s.regime } a) := by
  intro a ⟨hS, hT⟩
  let sTwin : St := { s with regime := !s.regime }
  exact
    if hMis : alignAfter s a = s.regime then
      let hMisT : alignAfter sTwin a ≠ sTwin.regime := by
        rw [alignAfterTwin, hMis]; exact boolNeNot s.regime
      Nat.not_lt_of_ge (hT.2 _ ⟨sTwin.regime, none, hWorlds sTwin.regime, rfl⟩)
        (stepBreachesOfShock hFloorPos hMisT hShock)
    else
      Nat.not_lt_of_ge (hS.2 _ ⟨s.regime, none, hWorlds s.regime, rfl⟩)
        (stepBreachesOfShock hFloorPos hMis hShock)

/-- When `∀ r, c.worlds r r`, `0 < c.floor`, `c.theta ≤ s.bias`, and
`s.base + c.regen < c.floor + c.shock`, `Observation.Response.conflict` refutes every port-reading
one-step-safe (`safeStep`) rule on the twin pair `(s, { s with regime := !s.regime })`. -/
theorem capturedPortResponseConflict (c : Cfg) (s : St)
    (hWorlds : ∀ r, c.worlds r r) (hFloorPos : 0 < c.floor) (hCap : c.theta ≤ s.bias)
    (hShock : s.base + c.regen < c.floor + c.shock) :
    ¬ Response.Shared
        (fun u => u = s ∨ u = { s with regime := !s.regime })
        (portWindow c) (safeStep c) :=
  Response.conflict (Or.inl rfl) (Or.inr rfl) (portWindowTwinEq c s hCap)
    (fun a ha hb => noConstantActionSafeInBothRegimes c s hWorlds hFloorPos hShock a ⟨ha, hb⟩)

/-- When `∀ r, c.worlds r r`, `0 < c.floor`, `c.theta ≤ s.bias`, and
`s.base + c.regen < c.floor + c.shock`, `s` fails membership in `OneOperator.CanKeep (portTriple c)`
(derived directly from `capturedPortResponseConflict`). -/
theorem capturedPortNotCanKeep (c : Cfg) (s : St)
    (hWorlds : ∀ r, c.worlds r r) (hFloorPos : 0 < c.floor) (hCap : c.theta ≤ s.bias)
    (hShock : s.base + c.regen < c.floor + c.shock) : ¬ CanKeep (portTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (portTriple c)) s).mp hKeep with ⟨a, ok⟩
  let sTwin : St := { s with regime := !s.regime }
  have hTwinWin : portWindow c s = portWindow c sTwin := portWindowTwinEq c s hCap
  have hSafeS : safeStep c s a :=
    ⟨(ok s rfl).1, fun t ht => canKeepGuard ((ok s rfl).2.2 t ht)⟩
  have hSafeT : safeStep c sTwin a :=
    ⟨(ok sTwin hTwinWin).1, fun t ht => canKeepGuard ((ok sTwin hTwinWin).2.2 t ht)⟩
  exact capturedPortResponseConflict c s hWorlds hFloorPos hCap hShock
    ⟨fun _ => a, fun u hu => hu.elim (fun h => h ▸ hSafeS) (fun h => h ▸ hSafeT)⟩

/-- Whenever `c.floor ≤ s.base`, revision is affordable at `s` and at `bias = 0`, and `c.worlds` is
serial (`∀ r, ∃ w, c.worlds r w`), an omniscient chooser stays in `OneOperator.CanKeep (omniTriple c)`
forever by adopting `u.regime`. (`hRev` is redundant when `c.rev + c.slope * s.bias ≤ c.regen`.) -/
theorem affordableOmniCanKeep (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w) (hFloor : c.floor ≤ s.base)
    (hRev : c.rev ≤ c.regen) (hRevAt : c.rev + c.slope * s.bias ≤ c.regen) :
    CanKeep (omniTriple c) s := by
  let K : St → Prop := fun u => c.floor ≤ u.base ∧ c.rev + c.slope * u.bias ≤ c.regen
  refine (canKeepIff (omniTriple c) s).mpr ⟨K, ⟨hFloor, hRevAt⟩, ?_⟩
  intro r hr
  refine ⟨.adopt r.regime, fun x hx => ?_⟩
  have hxeq : x = r := hx.symm
  subst hxeq
  rcases hSerial x.regime with ⟨w, hw⟩
  refine ⟨hr.1, enabledOfStepWorld hw, ?_⟩
  intro t ht
  rcases ht with ⟨w', fresh, _, rfl⟩
  have hBase : c.floor ≤ (next c x (.adopt x.regime) w' fresh).base := by
    change c.floor ≤ x.base + c.regen - bill c x (.adopt x.regime)
    rw [billAdoptEqOfAlign rfl]
    exact natLeAddSub hr.1 hr.2
  exact ⟨hBase, natRevAtZeroLe hRev⟩

/-- Concrete separation witness on the SAME `Cfg` and `St`: omniscient control survives forever,
port-reading control fails `CanKeep`, and no `AirGapCut` protects `.port`. -/
theorem captureSeparationWitness :
    let c : Cfg :=
      { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10, theta := 2,
        worlds := fun _ _ => True }
    let s : St := ⟨0, 2, 5, false, false⟩
    CanKeep (omniTriple c) s ∧
    ¬ CanKeep (portTriple c) s ∧
    ¬ Nonempty (AirGapCut (writeGraph c s) policyWrite .port) :=
  ⟨affordableOmniCanKeep _ _ (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5) (by decide) (by decide),
   capturedPortNotCanKeep _ _ (fun _ => trivial) (by decide) (Nat.le_refl 2) (by decide),
   noAirGapCutOfCaptured _ _ (Nat.le_refl 2)⟩

/-! ## 6. Below-Threshold Reset Corridor & Same-Process Four-Step Two-Revision Witness -/

/-- Under any serial world relation (`∀ r, ∃ w, c.worlds r w`), any state with `c.floor ≤ s.base`,
`s.bias < c.theta`, `0 < c.theta`, `c.rev ≤ c.regen`, and `c.rev + c.slope * s.bias ≤ c.regen`
stays in `OneOperator.CanKeep (portTriple c)` forever by playing `.adopt r.regime` every step
(resetting `bias` to `0` on step 1; `c.rate` is unconstrained, and `hRev`, `hThetaPos` are
implied by the remaining hypotheses). -/
theorem corridorCanKeep (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w) (hRev : c.rev ≤ c.regen) (hThetaPos : 0 < c.theta)
    (hFloor : c.floor ≤ s.base) (hOpen : s.bias < c.theta)
    (hRevAt : c.rev + c.slope * s.bias ≤ c.regen) : CanKeep (portTriple c) s := by
  let K : St → Prop := fun u =>
    c.floor ≤ u.base ∧ u.bias < c.theta ∧ c.rev + c.slope * u.bias ≤ c.regen
  refine (canKeepIff (portTriple c) s).mpr ⟨K, ⟨hFloor, hOpen, hRevAt⟩, ?_⟩
  intro r hr
  refine ⟨.adopt r.regime, fun x hx => ?_⟩
  have hBias : r.bias = x.bias := congrArg (fun p => p.2.1) hx
  have hBaseEq : r.base = x.base := congrArg (fun p => p.2.2.1) hx
  have hPortEq : portReading c r = portReading c x := congrArg (fun p => p.2.2.2.2) hx
  have hXOpen : x.bias < c.theta := hBias ▸ hr.2.1
  rw [portReadingOfBelowTheta c r hr.2.1, portReadingOfBelowTheta c x hXOpen] at hPortEq
  have hXBase : c.floor ≤ x.base := hBaseEq ▸ hr.1
  have hXRev : c.rev + c.slope * x.bias ≤ c.regen := hBias ▸ hr.2.2
  rcases hSerial x.regime with ⟨w, hw⟩
  refine ⟨hXBase, enabledOfStepWorld hw, ?_⟩
  intro t ht
  rcases ht with ⟨w', fresh, _, rfl⟩
  have hNextBase : c.floor ≤ (next c x (.adopt r.regime) w' fresh).base := by
    change c.floor ≤ x.base + c.regen - bill c x (.adopt r.regime)
    rw [billAdoptEqOfAlign hPortEq]
    exact natLeAddSub hXBase hXRev
  exact ⟨hNextBase, hThetaPos, natRevAtZeroLe hRev⟩

/-- Dumb-baseline note: under the remaining hypotheses (`hSerial`, `hRev`, `hThetaPos`, `hFloor`),
the zero-bias thermostat (`s.bias = 0`) satisfies `corridorCanKeep`, matching
`MutualNourishment.meadowQuiet` (positive drift is NOT necessary; after step 1, `corridorCanKeep`'s
policy coincides with this thermostat). -/
theorem thermostatZeroBiasCorridor (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w) (hRev : c.rev ≤ c.regen) (hThetaPos : 0 < c.theta)
    (hFloor : c.floor ≤ s.base) (hZero : s.bias = 0) : CanKeep (portTriple c) s :=
  corridorCanKeep c s hSerial hRev hThetaPos hFloor (hZero ▸ hThetaPos)
    (hZero.symm ▸ natRevAtZeroLe hRev)

/-- Concrete Shape-1 same-process four-step trace with two revisions (`align: false → true → false`)
and exogenously supplied inert `share` tags (`fresh := some 10, some 0, some 20, some 0`): every
visited state lies in `CanKeep (portTriple c)` (via `corridorCanKeep`, whose always-adopt policy
differs from the trace's `.push` steps) and keeps an `AirGapCut` (`bias` stays `≤ 1 < theta = 2`).
NOT a full-state cycle: `base` increases `5 → 9 → 11 → 15 → 17` (`s₄ ≠ s₀`). -/
theorem twoRevisionTraceWitness :
    let c : Cfg :=
      { regen := 5, floor := 5, rate := 1, rev := 1, slope := 2, shock := 10, theta := 2,
        worlds := fun _ _ => True }
    let s₀ : St := ⟨0, 0, 5, false, false⟩
    let s₁ : St := next c s₀ .push true (some 10)
    let s₂ : St := next c s₁ (.adopt true) true (some 0)
    let s₃ : St := next c s₂ .push false (some 20)
    let s₄ : St := next c s₃ (.adopt false) false (some 0)
    Trace (coupledProcess c) s₀ [.push, .adopt true, .push, .adopt false] s₄ ∧
    CanKeep (portTriple c) s₀ ∧ Nonempty (AirGapCut (writeGraph c s₀) policyWrite .port) ∧
    CanKeep (portTriple c) s₁ ∧ Nonempty (AirGapCut (writeGraph c s₁) policyWrite .port) ∧
    CanKeep (portTriple c) s₂ ∧ Nonempty (AirGapCut (writeGraph c s₂) policyWrite .port) ∧
    CanKeep (portTriple c) s₃ ∧ Nonempty (AirGapCut (writeGraph c s₃) policyWrite .port) ∧
    CanKeep (portTriple c) s₄ ∧ Nonempty (AirGapCut (writeGraph c s₄) policyWrite .port) ∧
    s₄.share = 0 ∧ s₄.bias = 0 ∧ s₄.align = false ∧ s₄.regime = false ∧ c.floor ≤ s₄.base := by
  dsimp only
  let c : Cfg :=
    { regen := 5, floor := 5, rate := 1, rev := 1, slope := 2, shock := 10, theta := 2,
      worlds := fun _ _ => True }
  have hSer : ∀ r, ∃ w, c.worlds r w := fun _ => ⟨false, trivial⟩
  exact ⟨.cons ⟨true, some 10, trivial, rfl⟩
           (.cons ⟨true, some 0, trivial, rfl⟩
             (.cons ⟨false, some 20, trivial, rfl⟩
               (.cons ⟨false, some 0, trivial, rfl⟩ (.nil _)))),
         corridorCanKeep c _ hSer (by decide) (by decide) (by decide) (by decide) (by decide),
         airGapCutOfBelowTheta c _ (by decide),
         corridorCanKeep c _ hSer (by decide) (by decide) (by decide) (by decide) (by decide),
         airGapCutOfBelowTheta c _ (by decide),
         corridorCanKeep c _ hSer (by decide) (by decide) (by decide) (by decide) (by decide),
         airGapCutOfBelowTheta c _ (by decide),
         corridorCanKeep c _ hSer (by decide) (by decide) (by decide) (by decide) (by decide),
         airGapCutOfBelowTheta c _ (by decide),
         corridorCanKeep c _ hSer (by decide) (by decide) (by decide) (by decide) (by decide),
         airGapCutOfBelowTheta c _ (by decide),
         rfl, rfl, rfl, rfl, by decide⟩

/-! ## 7. Shape-2 Ablations (Three Single-Field + One Three-Arm Chain) -/

/-- Shape-2 single-field ablation flipping ONLY `worlds` (`Eq` vs. `fun _ _ => True`) at `s`:
`cCalm` stays in `CanKeep (omniTriple _)`, while `cShift` fails membership in `CanKeep (omniTriple _)`.
(Note `cShift` coincides with `cSteep` in `ablationSlopeAffordableVsUnaffordable`.) -/
theorem ablationWorldsStationaryVsShifting :
    let cCalm : Cfg :=
      { regen := 4, floor := 5, rate := 2, rev := 1, slope := 2, shock := 10, theta := 2,
        worlds := Eq }
    let cShift : Cfg := { cCalm with worlds := fun _ _ => True }
    let s : St := ⟨0, 2, 5, false, false⟩
    CanKeep (omniTriple cCalm) s ∧ ¬ CanKeep (omniTriple cShift) s :=
  ⟨stationaryEquilibriumOmniCanKeep _ _ rfl (Nat.le_refl 5) rfl (by decide),
   alignedHighBiasNotOmniCanKeep _ _ rfl (by decide) rfl rfl (by decide) (by decide)
     (by decide)⟩

/-- Shape-2 single-field ablation flipping ONLY `slope` (`1` vs. `2`) at `s`: `cAfford` stays in
`CanKeep (omniTriple _)`, while `cSteep` fails membership in `CanKeep (omniTriple _)`. (Note
`cSteep` coincides with `cShift` in `ablationWorldsStationaryVsShifting`.) -/
theorem ablationSlopeAffordableVsUnaffordable :
    let cAfford : Cfg :=
      { regen := 4, floor := 5, rate := 2, rev := 1, slope := 1, shock := 10, theta := 2,
        worlds := fun _ _ => True }
    let cSteep : Cfg := { cAfford with slope := 2 }
    let s : St := ⟨0, 2, 5, false, false⟩
    CanKeep (omniTriple cAfford) s ∧ ¬ CanKeep (omniTriple cSteep) s :=
  ⟨affordableOmniCanKeep _ _ (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5) (by decide) (by decide),
   alignedHighBiasNotOmniCanKeep _ _ rfl (by decide) rfl rfl (by decide) (by decide)
     (by decide)⟩

/-- Shape-2 single-field ablation flipping ONLY `theta` (`3` vs. `2`) at `s`: both keep
`CanKeep (omniTriple _)`, while only `cOpen` preserves `CanKeep (portTriple _)` and `AirGapCut`
(note `theta` independently flips the parallel definitions `writeGraph` and `portReading`). -/
theorem ablationThetaOpenVsCaptured :
    let cOpen : Cfg :=
      { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10, theta := 3,
        worlds := fun _ _ => True }
    let cCap : Cfg := { cOpen with theta := 2 }
    let s : St := ⟨0, 2, 5, false, false⟩
    CanKeep (omniTriple cOpen) s ∧ CanKeep (portTriple cOpen) s ∧
    Nonempty (AirGapCut (writeGraph cOpen s) policyWrite .port) ∧
    CanKeep (omniTriple cCap) s ∧ ¬ CanKeep (portTriple cCap) s ∧
    ¬ Nonempty (AirGapCut (writeGraph cCap s) policyWrite .port) :=
  ⟨affordableOmniCanKeep _ _ (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5) (by decide) (by decide),
   corridorCanKeep _ _ (fun _ => ⟨false, trivial⟩) (by decide) (by decide) (Nat.le_refl 5)
     (by decide) (by decide),
   airGapCutOfBelowTheta _ _ (by decide),
   affordableOmniCanKeep _ _ (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5) (by decide) (by decide),
   capturedPortNotCanKeep _ _ (fun _ => trivial) (by decide) (Nat.le_refl 2) (by decide),
   noAirGapCutOfCaptured _ _ (Nat.le_refl 2)⟩

/-- Shape-2 three-arm chain starting at `bias = 0`:
- `cFlex → cRigid` flips ONLY `rev` (`1 → 9`), compared on matched `omniTriple` (with `portTriple`
  also holding on `cFlex`);
- `cRigid → cRigidCalm` flips ONLY `worlds` (`fun _ _ => True` → `Eq`), compared on matched
  `omniTriple` (with `portTriple` also holding on `cRigidCalm`).
(Note `cFlex → cRigidCalm` flips two fields. The proof refutes `CanKeep (omniTriple cRigid)` by a
2-step adversarial-shift argument; the theorem type itself states `¬ CanKeep`, not a time bound.) -/
theorem ablationRigidityProhibitiveRev :
    let cFlex : Cfg :=
      { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10, theta := 2,
        worlds := fun _ _ => True }
    let cRigid : Cfg := { cFlex with rev := 9 }
    let cRigidCalm : Cfg := { cRigid with worlds := Eq }
    let s : St := ⟨0, 0, 5, false, false⟩
    CanKeep (omniTriple cFlex) s ∧ CanKeep (portTriple cFlex) s ∧
    CanKeep (omniTriple cRigidCalm) s ∧ CanKeep (portTriple cRigidCalm) s ∧
    ¬ CanKeep (omniTriple cRigid) s := by
  dsimp only
  let cFlex : Cfg :=
    { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10, theta := 2,
      worlds := fun _ _ => True }
  let cRigid : Cfg := { cFlex with rev := 9 }
  let cRigidCalm : Cfg := { cRigid with worlds := Eq }
  let s : St := ⟨0, 0, 5, false, false⟩
  refine ⟨affordableOmniCanKeep cFlex s (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5) (by decide)
            (by decide),
          corridorCanKeep cFlex s (fun _ => ⟨false, trivial⟩) (by decide) (by decide)
            (Nat.le_refl 5) (by decide) (by decide),
          stationaryEquilibriumOmniCanKeep cRigidCalm s rfl (Nat.le_refl 5) rfl (by decide),
          stationaryEquilibriumPortCanKeepOfOpen cRigidCalm s rfl (Nat.le_refl 5) rfl (by decide)
            (by decide),
          ?_⟩
  intro hKeep
  rcases (gfpFixed (chooseOpMono (omniTriple cRigid)) s).mp hKeep with ⟨a₁, ok₁⟩
  cases a₁ with
  | adopt r =>
    have hKeepT := (ok₁ s rfl).2.2 _ ⟨false, none, trivial, rfl⟩
    have hLt := nextBaseLtOfBill (c := cRigid) (s := s) (a := .adopt r) (w := false) (fresh := none)
      (by decide)
      (Nat.lt_of_lt_of_le (by decide : s.base + cRigid.regen <
          cRigid.floor + (cRigid.rev + cRigid.slope * s.bias))
        (Nat.add_le_add_left billAdoptGe cRigid.floor))
    exact Nat.not_lt_of_ge (canKeepGuard hKeepT) hLt
  | keep =>
    have hKeepT := (ok₁ s rfl).2.2 _ ⟨true, none, trivial, rfl⟩
    rcases (gfpFixed (chooseOpMono (omniTriple cRigid)) _).mp hKeepT with ⟨a₂, ok₂⟩
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₂ _ rfl).2.2 _ ⟨true, none, trivial, rfl⟩))
      (unaffordableShiftEveryStepBreaches cRigid (next cRigid s .keep true none) (by decide)
        (by decide) (by decide) (by decide) a₂ true none)
  | push =>
    have hKeepT := (ok₁ s rfl).2.2 _ ⟨true, none, trivial, rfl⟩
    rcases (gfpFixed (chooseOpMono (omniTriple cRigid)) _).mp hKeepT with ⟨a₂, ok₂⟩
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₂ _ rfl).2.2 _ ⟨true, none, trivial, rfl⟩))
      (unaffordableShiftEveryStepBreaches cRigid (next cRigid s .push true none) (by decide)
        (by decide) (by decide) (by decide) a₂ true none)

end Dao.Alignment.Theory.RevisionAffordabilityUnderDrift
