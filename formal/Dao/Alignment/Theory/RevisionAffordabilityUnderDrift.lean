import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator

set_option autoImplicit false
set_option genInjectivity false

/-!
# Revision Affordability, Write-Graph Gating, and Absorbing Revision Lock Under Drift (v2)

**Main theorem.** `readAirGapCutIff`, `revAirGapCutIff`, and `portReadingOfAirGapCut`: on the
4-node dynamic write graph (`rule`, `env`, `readPort`, `revPort`) with separate shield thresholds
`readTheta` and `revTheta`, `readCaptured` (`WriteClosure ... .readPort`) and `revCaptured`
(`WriteClosure ... .revPort`) hold iff `c.readTheta ≤ s.bias` and `c.revTheta ≤ s.bias`
respectively (`readCapturedIff`, `revCapturedIff`), and each port admits an `AirGapCut` iff it is
not captured (using `Observation.airgapCutPreservesExternalPassthrough`). `portReading` is defined
directly by branching on the computable `Decidable (readCaptured c s)` instance, so
`portReadingOfAirGapCut` consumes `Observation.airgapCutPreservesExternalPassthrough` directly.

**Main theorem.** `hardLockPersistsAcrossTraces` and `hardLockNotOmniCanKeep`: in
`coupledProcess c`, `.adopt r` is enabled only when `¬ revCaptured c s`. Once `revCaptured c s`
holds, every finite `Trace (coupledProcess c) s as t` (for any action list `as`, any `c.worlds`,
and any per-step `fresh : Option Nat` turnover tag) preserves `s.bias ≤ t.bias`,
`t.align = s.align`, `revCaptured c t`, and `¬ Nonempty (AirGapCut (writeGraph c t) policyWrite .revPort)`.
Under shifting worlds (`fun _ _ => True`), `0 < c.floor`, `s.base = c.floor`, `s.align = s.regime`,
`c.rate * s.bias = c.regen`, and `0 < c.shock`, `revCaptured c s` satisfies `∀ a₁ fresh₁, (a₁ = .keep ∨ a₁ = .push) → ∃ w₁, ∀ step-2, breach`
(`hardLockBoundedTwoStepFailure`; NOT "all continuations" — `.keep` with `w = false` can stay at `base = 5`) and refutes
`CanKeep (omniTriple c) s` (`hardLockNotOmniCanKeep`) — even when revision would be economically
affordable (`c.rev ≤ c.regen`, `c.rev + c.slope * s.bias ≤ c.regen`; see `ablationRevThetaOpenVsLocked`).

**Main theorem.** `alignedHighBiasNotOmniCanKeep` (name is descriptive; holds even at `bias = 0, slope = 0`):
under shifting worlds (`fun _ _ => True`), from an aligned state whose ongoing drift draw equals
regeneration (`c.rate * s.bias = c.regen`) at the reserve floor (`s.base = c.floor`, `0 < c.floor`),
once revision fees exceed regeneration (`c.regen < c.rev + c.slope * s.bias`) and mismatch shock is
positive (`0 < c.shock`), an omniscient chooser fails membership in `OneOperator.CanKeep (omniTriple c) s`
— for every admissible `a₁` and `fresh₁`, some permitted `w₁` forces a floor breach within two steps
(`alignedHighBiasBoundedTwoStepFailure`; `.adopt` breaches even at `w₁ = s.regime`, whereas `.keep` (and
`.push` when `rate = 0`) may survive if `w₁` does not flip; does NOT require `0 < s.bias`, `readCaptured`, or `revCaptured`).

**Main theorem.** `capturedPortResponseConflict`: whenever `readCaptured c s`,
`∀ r, c.worlds r r`, `0 < c.floor`, and `s.base + c.regen < c.floor + c.shock`,
`Observation.Response.conflict` refutes any one-step-safe (`safeStep`, which includes `Enabled`)
port-reading rule across `(s, { s with regime := !s.regime })`, yielding
`¬ OneOperator.CanKeep (portTriple c) s` (`capturedPortNotCanKeep`). When `s.bias < c.revTheta`,
`c.rev ≤ c.regen`, `c.floor ≤ s.base`, `c.floor + (c.rev + c.slope * s.bias) ≤ s.base + c.regen`,
and `c.worlds` is serial, `OneOperator.CanKeep (omniTriple c) s` still holds
(`affordableOmniCanKeep`; `captureSeparationWitness` exhibits `readTheta = 2 ≤ bias = 2 < revTheta = 3`).

**Main theorem.** `corridorCanKeep` and `twoCycleStateWitness`: under any serial world relation,
whenever `c.rev ≤ c.regen`, `c.floor ≤ s.base`, `s.bias < c.readTheta`, `s.bias < c.revTheta`, and
`c.floor + (c.rev + c.slope * s.bias) ≤ s.base + c.regen` (exact slack),
`OneOperator.CanKeep (portTriple c) s` holds forever via always-adopting `r.regime` (resetting
`bias := 0` on step 1; the proof explicitly derives and consumes BOTH `AirGapCut .readPort` and
`AirGapCut .revPort`). `twoCycleStateWitness` exhibits a literal closed 4-step cycle `s₄ = s₀`
(`Trace (coupledProcess c) s₀ [.push, .adopt true, .push, .adopt false] s₀`) visiting four pairwise
distinct states `s₀, s₁, s₂, s₃` that all satisfy `CanKeep (portTriple c)` and retain both
`AirGapCut` witnesses (with `s₁` and `s₃` sitting at zero exact slack).

## Source → Transformation → Cost Ledger

- **Sources (exogenous model choices, not derived):** `Cfg` parameters (`regen`, `floor`, `rate`,
  `rev`, `slope`, `shock`, `readTheta`, `revTheta`), world relation `worlds : Bool → Bool → Prop`,
  initial state (`share`, `bias`, `base`, `align`, `regime`), explicit `Act` menu including target
  `r : Bool` in `.adopt r`, unconditional `bias := 0` reset on `.adopt`, pre-shift shock timing
  (`al' = s.regime` checked before installing `w`), reserve-only guard `c.floor ≤ s.base`, the
  4-node thresholded `writeGraph` encoding `c.readTheta ≤ s.bias` and `c.revTheta ≤ s.bias`, and
  exogenous optional tag `fresh : Option Nat` overwriting `St.share` (observable in `portWindow`,
  excluded from bill/guard/writeGraph/portReading). Zero static mechanism `Bool` flags in payoffs/harms.
- **Definition-level `WriteClosure` gating vs. proof-level `AirGapCut` certificates:**
  1. `portReading` branches on `readCaptured c s := WriteClosure (writeGraph c s) policyWrite .readPort`
     (extensionally equivalent to 1-hop `c.readTheta ≤ s.bias` via `readCapturedIff`).
  2. `admitAct (.adopt _)` in `coupledProcess.step` requires `¬ revCaptured c s` (extensionally
     equivalent to `s.bias < c.revTheta`; `revAirGapCutIff` links it to `AirGapCut`).
  3. Proof-side certificates only: `airgapCutPreservesExternalPassthrough` is used forward;
     `corridorCanKeep` derives 3 `AirGapCut` instances (2 kinds); `affordableOmniCanKeep` uses `.revPort`.
- **Transformations (proved from those definitions):**
  1. Exact `WriteClosure` / `AirGapCut` characterizations (`readCapturedIff`, `revCapturedIff`,
     `readAirGapCutIff`, `revAirGapCutIff`, `portReadingOfAirGapCut`).
  2. Forward-invariant / absorbing revision lock (`hardLockPersistsAcrossTraces`, `hardLockEveryStepBreaches`,
     `hardLockBoundedTwoStepFailureLe`, `hardLockBoundedTwoStepFailure`, `hardLockNotOmniCanKeep`,
     `hardLockNotPortCanKeep`).
  3. Calm-world persistence (`stationaryEquilibriumOmniCanKeep`, `stationaryEquilibriumKeepRun`,
     `stationaryEquilibriumPortCanKeepOfOpen`) vs. economic cliff 2-step breach
     (`unaffordableShiftEveryStepBreaches`, `alignedHighBiasBoundedTwoStepFailureLe`,
     `alignedHighBiasBoundedTwoStepFailure`, `alignedHighBiasNotOmniCanKeep`).
  4. Read-port `Observation.Response.conflict` (`capturedPortResponseConflict`,
     `capturedPortNotCanKeep`, `stationaryCapturedPortNotCanKeep`, `captureSeparationWitness`).
  5. Exact-slack corridor (`affordableOmniCanKeep`, `corridorCanKeep`), closed 4-step cycle with two revisions
     (`twoCycleStateWitness`, `s₀ ≠ s₂`), four single-field ablations (`ablationWorldsStationaryVsShifting`,
     `ablationSlopeAffordableVsUnaffordable`, `ablationReadThetaOpenVsCaptured`,
     `ablationRevThetaOpenVsLocked` — noting `cShift` and `cSteep` coincide), and one three-arm
     chain (`ablationRigidityProhibitiveRev`: `cFlex → cRigid` flips `rev`, `cRigid → cRigidCalm`
     flips `worlds`).
- **Costs paid:** Holding `bias` under `c.rate > 0` draws `c.rate * biasAfter` every step; revising
  via `.adopt r` resets `bias` to `0` at fee `c.rev + c.slope * s.bias` out of the same reserve
  `s.base` that absorbs mismatch shocks; post-action mismatch against pre-shift `s.regime` pays
  `c.shock`.

## Dumb-Baseline Dual Check

Under `hSerial`, `hRev`, `hReadThetaPos`, `hRevThetaPos`, and `hFloor`, a zero-bias thermostat
(`s.bias = 0`) satisfies `corridorCanKeep` (`thermostatZeroBiasCorridor`), matching
`MutualNourishment.meadowQuiet`. Indeed, `corridorCanKeep`'s proof plays `.adopt r.regime` every
step, resetting `bias := 0` after step 1 — so **an always-adopt-current-reading baseline already
reproduces all of `corridorCanKeep`**, and `c.rate` is unconstrained there. Conversely, when
`∀ r, c.worlds r r`, `0 < c.floor`, and `s.base + c.regen < c.floor + c.shock`, no single constant
action is one-step safe (`safeStep`, requiring `Enabled`) on both `s` and
`{ s with regime := !s.regime }` (`noConstantActionSafeInBothRegimes`). Because
`OneOperator.CanKeep` is memoryless over look-alike states, at `readCaptured c s` with
`0 < c.floor` and `s.base + c.regen < c.floor + c.shock`, `¬ CanKeep (portTriple c) s` even under
`c.worlds = Eq` (`stationaryCapturedPortNotCanKeep`, matching `OneOperator.keptWithoutKnowing`).

## Relation to Existing Library

Cites (without re-proving):
- `Dao.Core.Extensions.ImpermanentBecoming.subMassPrefixBlindToHostDrain` (prefix blindness)
- `Dao.Alignment.Theory.EndogenousLockIn.winCountMonitorBlindAtAnyHorizon` (monitor blindness)
- `Dao.Alignment.Theory.GenerationalHandoff.rigidDogmaCollapsesAfterShift` (rigid collapse)
- `Dao.Alignment.Theory.MetaRevision.DynamicWriteGraphMetaWitness.dynamicWriteGraphMetaSeparation` (dynamic write-graph wall)
- `Dao.Alignment.Theory.MutualNourishment.{metaOughtRequiresSurviveOught,meadowQuiet}` (normative
  `独 ⊭` and quiet zero-extraction baseline)
- `Dao.Core.Structure.DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut` (general cut converse)
- `Dao.Core.Kernel.Boundaries.ParamIndep` (value/parameter independence)

Novel delta: ongoing draw (`c.rate * biasAfter`), revision fee (`c.rev + c.slope * s.bias`), and
pre-shift mismatch shock (`c.shock`) share one reserve `s.base`; `s.bias` separately gates both the
economic costs and the two decoupled ports (`readPort`, `revPort`) of the 4-node `WriteGraph`, with
definition-level `WriteClosure` gating (extensionally 1-hop thresholds) and proof-level `AirGapCut`
certificates under `OneOperator.CanKeep`.

## Does NOT Prove

- No theorem derives drift into high bias or capture (`.push` is chosen; no claim `.push` never helps
  survival — in `cRigidCalm`, `.push` leaves `base = 8` vs `.adopt`'s `0`; high bias is initial).
- No claim that `readTheta`, `revTheta`, `rate`, `rev`, `slope`, `shock`, `worlds`, the `Bool`
  target menu, the reserve-only guard, pre-shift shock timing, or `fresh` tags are endogenous.
- No claim of endogenous generational turnover (`St.share` and `fresh` are exogenous tags; `share` is
  observable in `portWindow`, excluded from bill/guard/graph/reading, including in `twoCycleStateWitness`).
- No claim that `alignedHighBias*` requires `0 < s.bias`, `readCaptured`, or `revCaptured`, nor
  that `hardLock*` forces breach on every continuation (`.keep` with `w = false` can stay at `base = 5`),
  nor that `¬ CanKeep` means "exits" (it denotes non-membership in `CanKeep`).
- No spontaneous concept genesis (`Q14`), no empirical certification (`验 ⊭`), no unconditional
  ethics (`独 ⊭`), and no "only the middle persists" claim.
- No belief-filtered memory (`OneOperator.CanKeep` is memoryless over readings; both 2-step breach
  theorems prove `∃ w₁` per admissible `a₁, fresh₁` against an adversarial world, not every trace).
-/

namespace Dao.Alignment.Theory.RevisionAffordabilityUnderDrift

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator

/-! ## 1. Core Coupled Model & 4-Node Dynamic Write Graph -/

/-- Configuration for the coupled reserve, revision-fee, and 4-node write-graph process.
Contains zero static mechanism `Bool` flags; world dynamics enter via `worlds`. -/
structure Cfg where
  regen : Nat
  floor : Nat
  rate : Nat
  rev : Nat
  slope : Nat
  shock : Nat
  readTheta : Nat
  revTheta : Nat
  worlds : Bool → Bool → Prop

/-- System state: lineage share tag (`portWindow`-visible only), drift bias, reserve base, alignment, and regime. -/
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

/-- Provenance nodes for the 4-node dynamic write graph separating read capture from rev lock. -/
inductive Node where
  | rule
  | env
  | readPort
  | revPort

/-- The policy-controlled node in the write graph. -/
def policyWrite : Node → Prop := fun n => n = .rule

/-- Dynamic 4-node write graph: `env` always writes to both `readPort` and `revPort`; `rule`
writes to `readPort` iff `readTheta ≤ bias`, and to `revPort` iff `revTheta ≤ bias`. -/
def writeGraph (c : Cfg) (s : St) : WriteGraph Node where
  edge u v :=
    (v = .readPort ∧ (u = .env ∨ (u = .rule ∧ c.readTheta ≤ s.bias))) ∨
    (v = .revPort ∧ (u = .env ∨ (u = .rule ∧ c.revTheta ≤ s.bias)))

/-- Read-port capture: `readPort` lies in the write closure of `policyWrite`. -/
def readCaptured (c : Cfg) (s : St) : Prop :=
  WriteClosure (writeGraph c s) policyWrite .readPort

/-- Revision-port capture (hard lock): `revPort` lies in the write closure of `policyWrite`. -/
def revCaptured (c : Cfg) (s : St) : Prop :=
  WriteClosure (writeGraph c s) policyWrite .revPort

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

/-- Action admissibility: `.adopt _` requires `¬ revCaptured c s` (equivalently an `AirGapCut`
at `.revPort`). -/
def admitAct (c : Cfg) (s : St) : Act → Prop
  | .keep => True
  | .push => True
  | .adopt _ => ¬ revCaptured c s

/-- Single-constructor coupled process: `.adopt _` is admitted only when `¬ revCaptured c s`
(equivalently when `.revPort` retains an `AirGapCut`); world shifts and optional share tags enter
exogenously. -/
def coupledProcess (c : Cfg) : Process St Act where
  step s a t :=
    admitAct c s a ∧
    ∃ w fresh, c.worlds s.regime w ∧ t = next c s a w fresh

/-- Omniscient unit triple (`window = id`) requiring reserve at or above `c.floor`. -/
def omniTriple (c : Cfg) : Triple St Act St where
  proc := coupledProcess c
  window := id
  guard s := c.floor ≤ s.base

/-- One-step safety predicate: reserve holds now, `a` is enabled, and every allowed successor keeps
the reserve at or above `c.floor`. -/
def safeStep (c : Cfg) (s : St) (a : Act) : Prop :=
  c.floor ≤ s.base ∧ Enabled (coupledProcess c) s a ∧
    ∀ t, (coupledProcess c).step s a t → c.floor ≤ t.base

/-! ### Pure Arithmetic & Kernel Helpers (`#print axioms` reported separately; `nanoda-v3` receipt pending after merge) -/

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

private theorem natLeSubOfAddLe {a b c : Nat} (h : a + c ≤ b) : a ≤ b - c :=
  Eq.subst (motive := fun x => x ≤ b - c) (natAddSubCancelLeft a c) (natSubLeSubLeft c h)

private theorem natLeAddSub {f b r d : Nat} (hf : f ≤ b) (hd : d ≤ r) : f ≤ b + r - d :=
  natLeSubOfAddLe (Nat.add_le_add hf hd)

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

private theorem enabledKeepOfWorld {c : Cfg} {s : St} {w : Bool}
    (hw : c.worlds s.regime w) : Enabled (coupledProcess c) s .keep :=
  ⟨next c s .keep w none, trivial, w, none, hw, rfl⟩

private theorem enabledAdoptOfAirGapCut {c : Cfg} {s : St} {r w : Bool}
    (hCut : Nonempty (AirGapCut (writeGraph c s) policyWrite .revPort))
    (hw : c.worlds s.regime w) : Enabled (coupledProcess c) s (.adopt r) :=
  let ⟨cut⟩ := hCut
  ⟨next c s (.adopt r) w none, airgapCutPreservesExternalPassthrough cut, w, none, hw, rfl⟩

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

/-! ## 2. 4-Node `WriteGraph`, Exact `AirGapCut` Characterization, and `portReading` -/

private theorem writeGraphEdgeSrcDst {c : Cfg} {s : St} {u v : Node}
    (h : (writeGraph c s).edge u v) :
    (u = .env ∨ u = .rule) ∧ (v = .readPort ∨ v = .revPort) := by
  cases h with
  | inl hl =>
    cases hl.2 with
    | inl he => exact ⟨Or.inl he, Or.inl hl.1⟩
    | inr hr => exact ⟨Or.inr hr.1, Or.inl hl.1⟩
  | inr hr =>
    cases hr.2 with
    | inl he => exact ⟨Or.inl he, Or.inr hr.1⟩
    | inr hru => exact ⟨Or.inr hru.1, Or.inr hr.1⟩

private theorem writeReachSingleEdge {c : Cfg} {s : St} {u v : Node}
    (h : WriteReach (writeGraph c s) u v) : (writeGraph c s).edge u v := by
  cases h with
  | one e => exact e
  | more e rest =>
    have hDst := (writeGraphEdgeSrcDst e).2
    have hSrc : ∀ {x y : Node}, WriteReach (writeGraph c s) x y → x = .env ∨ x = .rule := by
      intro x y hr
      cases hr with
      | one e' => exact (writeGraphEdgeSrcDst e').1
      | more e' _ => exact (writeGraphEdgeSrcDst e').1
    cases hDst with
    | inl hR =>
      cases hSrc rest with
      | inl hE => rw [hR] at hE; exact nomatch hE
      | inr hU => rw [hR] at hU; exact nomatch hU
    | inr hV =>
      cases hSrc rest with
      | inl hE => rw [hV] at hE; exact nomatch hE
      | inr hU => rw [hV] at hU; exact nomatch hU

/-- Exact characterization of read-port write capture in terms of `c.readTheta ≤ s.bias`. -/
theorem readCapturedIff (c : Cfg) (s : St) :
    readCaptured c s ↔ c.readTheta ≤ s.bias := by
  constructor
  · intro hCl
    cases hCl with
    | inl hp => exact nomatch hp
    | inr h =>
      rcases h with ⟨p, rfl, hReach⟩
      cases writeReachSingleEdge hReach with
      | inl hl =>
        cases hl.2 with
        | inl he => exact nomatch he
        | inr hr => exact hr.2
      | inr hr => exact nomatch hr.1
  · intro hLe
    exact Or.inr ⟨.rule, rfl, WriteReach.one (Or.inl ⟨rfl, Or.inr ⟨rfl, hLe⟩⟩)⟩

/-- Exact characterization of revision-port write capture in terms of `c.revTheta ≤ s.bias`. -/
theorem revCapturedIff (c : Cfg) (s : St) :
    revCaptured c s ↔ c.revTheta ≤ s.bias := by
  constructor
  · intro hCl
    cases hCl with
    | inl hp => exact nomatch hp
    | inr h =>
      rcases h with ⟨p, rfl, hReach⟩
      cases writeReachSingleEdge hReach with
      | inl hl => exact nomatch hl.1
      | inr hr =>
        cases hr.2 with
        | inl he => exact nomatch he
        | inr hru => exact hru.2
  · intro hLe
    exact Or.inr ⟨.rule, rfl, WriteReach.one (Or.inr ⟨rfl, Or.inr ⟨rfl, hLe⟩⟩)⟩

/-- `readPort` admits an `AirGapCut` iff it is not captured by `policyWrite`
(using `Observation.airgapCutPreservesExternalPassthrough` directly). -/
theorem readAirGapCutIff (c : Cfg) (s : St) :
    Nonempty (AirGapCut (writeGraph c s) policyWrite .readPort) ↔ ¬ readCaptured c s := by
  constructor
  · intro ⟨cut⟩
    exact airgapCutPreservesExternalPassthrough cut
  · intro hOpen
    refine ⟨{ shielded := fun v => v = .readPort ∨ v = .env
              anchorIn := Or.inl rfl
              policyDisjoint := fun v hp hs => by
                subst hp
                cases hs with
                | inl h => exact nomatch h
                | inr h => exact nomatch h
              backwardClosed := fun v hv u hEdge => ?_ }⟩
    cases hEdge with
    | inl hl =>
      cases hl.2 with
      | inl hu => exact Or.inr hu
      | inr hr =>
        exact False.elim (hOpen ((readCapturedIff c s).mpr hr.2))
    | inr hr =>
      cases hv with
      | inl hvR => rw [hr.1] at hvR; exact nomatch hvR
      | inr hvE => rw [hr.1] at hvE; exact nomatch hvE

/-- `revPort` admits an `AirGapCut` iff it is not captured by `policyWrite`
(using `Observation.airgapCutPreservesExternalPassthrough` directly). -/
theorem revAirGapCutIff (c : Cfg) (s : St) :
    Nonempty (AirGapCut (writeGraph c s) policyWrite .revPort) ↔ ¬ revCaptured c s := by
  constructor
  · intro ⟨cut⟩
    exact airgapCutPreservesExternalPassthrough cut
  · intro hOpen
    refine ⟨{ shielded := fun v => v = .revPort ∨ v = .env
              anchorIn := Or.inl rfl
              policyDisjoint := fun v hp hs => by
                subst hp
                cases hs with
                | inl h => exact nomatch h
                | inr h => exact nomatch h
              backwardClosed := fun v hv u hEdge => ?_ }⟩
    cases hEdge with
    | inl hl =>
      cases hv with
      | inl hvV => rw [hl.1] at hvV; exact nomatch hvV
      | inr hvE => rw [hl.1] at hvE; exact nomatch hvE
    | inr hr =>
      cases hr.2 with
      | inl hu => exact Or.inr hu
      | inr hru =>
        exact False.elim (hOpen ((revCapturedIff c s).mpr hru.2))

/-- Computable decidability instance for `readCaptured` via `readCapturedIff`. -/
instance decReadCaptured (c : Cfg) (s : St) : Decidable (readCaptured c s) :=
  match Nat.decLe c.readTheta s.bias with
  | isTrue h => isTrue ((readCapturedIff c s).mpr h)
  | isFalse h => isFalse (fun hc => h ((readCapturedIff c s).mp hc))

/-- Computable decidability instance for `revCaptured` via `revCapturedIff`. -/
instance decRevCaptured (c : Cfg) (s : St) : Decidable (revCaptured c s) :=
  match Nat.decLe c.revTheta s.bias with
  | isTrue h => isTrue ((revCapturedIff c s).mpr h)
  | isFalse h => isFalse (fun hc => h ((revCapturedIff c s).mp hc))

/-- External port reading defined directly via `WriteClosure (writeGraph c s)`: echoes `s.align`
when `readCaptured c s` holds, else faithfully exposes `s.regime`. -/
def portReading (c : Cfg) (s : St) : Bool :=
  if readCaptured c s then s.align else s.regime

/-- Observation window exposing `share`, `bias`, `base`, `align`, and `portReading`. -/
def portWindow (c : Cfg) (s : St) : Nat × Nat × Nat × Bool × Bool :=
  (s.share, s.bias, s.base, s.align, portReading c s)

/-- Port-reading unit triple requiring reserve at or above `c.floor`. -/
def portTriple (c : Cfg) : Triple St Act (Nat × Nat × Nat × Bool × Bool) where
  proc := coupledProcess c
  window := portWindow c
  guard s := c.floor ≤ s.base

/-- Any `AirGapCut` protecting `.readPort` guarantees faithful `s.regime` readout, directly
consuming `Observation.airgapCutPreservesExternalPassthrough`. -/
theorem portReadingOfAirGapCut (c : Cfg) (s : St)
    (hCut : Nonempty (AirGapCut (writeGraph c s) policyWrite .readPort)) :
    portReading c s = s.regime :=
  let ⟨cut⟩ := hCut
  if_neg (airgapCutPreservesExternalPassthrough cut)

/-- When `readPort` is captured (`readCaptured c s`), `portReading` echoes `s.align`. -/
theorem portReadingOfCaptured (c : Cfg) (s : St) (hCap : readCaptured c s) :
    portReading c s = s.align :=
  if_pos hCap

/-- Below `c.readTheta`, `portReading` faithfully exposes `s.regime`. -/
theorem portReadingOfBelowReadTheta (c : Cfg) (s : St) (hOpen : s.bias < c.readTheta) :
    portReading c s = s.regime :=
  portReadingOfAirGapCut c s
    ((readAirGapCutIff c s).mpr (fun h => Nat.not_le_of_gt hOpen ((readCapturedIff c s).mp h)))

private theorem canKeepOmniOfPort {c : Cfg} {s : St}
    (h : CanKeep (portTriple c) s) : CanKeep (omniTriple c) s :=
  (canKeepIff (omniTriple c) s).mpr
    ⟨CanKeep (portTriple c), h, fun r hr =>
      let ⟨a, ok⟩ := (gfpFixed (chooseOpMono (portTriple c)) r).mp hr
      ⟨a, fun x hx => by
        have hxeq : x = r := hx.symm
        subst hxeq
        exact ok x rfl⟩⟩

private theorem portWindowTwinEq (c : Cfg) (s : St) (hCap : readCaptured c s) :
    portWindow c s = portWindow c { s with regime := !s.regime } := by
  have hCapT : readCaptured c { s with regime := !s.regime } :=
    (readCapturedIff c { s with regime := !s.regime }).mpr ((readCapturedIff c s).mp hCap)
  unfold portWindow
  rw [portReadingOfCaptured c s hCap,
      portReadingOfCaptured c { s with regime := !s.regime } hCapT]

/-! ## 3. Forward-Invariant / Absorbing Revision Lock (`revCaptured` Blocks `.adopt` Across All Traces) -/

/-- Once `revCaptured c s` holds, every finite trace of `coupledProcess c` — under any action list
`as`, any `c.worlds`, and any exogenous `fresh : Option Nat` turnover — keeps `s.bias ≤ t.bias`,
`t.align = s.align`, `revCaptured c t`, and no `AirGapCut` at `.revPort`. -/
theorem hardLockPersistsAcrossTraces (c : Cfg) (s : St) (as : List Act) (t : St)
    (hLock : revCaptured c s) (hTrace : Trace (coupledProcess c) s as t) :
    s.bias ≤ t.bias ∧ t.align = s.align ∧ revCaptured c t ∧
    ¬ Nonempty (AirGapCut (writeGraph c t) policyWrite .revPort) := by
  induction hTrace with
  | nil u =>
    exact ⟨Nat.le_refl u.bias, rfl, hLock, fun hCut => (revAirGapCutIff c u).mp hCut hLock⟩
  | @cons u _ _ a _ hStep _ ih =>
    rcases hStep with ⟨hAdmit, w, fresh, _, rfl⟩
    cases a with
    | adopt _ => exact False.elim (hAdmit hLock)
    | keep =>
      have hRes := ih hLock
      exact ⟨hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2⟩
    | push =>
      have hBiasLe : u.bias ≤ (next c u .push w fresh).bias := Nat.le_succ u.bias
      have hLockNext : revCaptured c (next c u .push w fresh) :=
        (revCapturedIff c _).mpr (Nat.le_trans ((revCapturedIff c u).mp hLock) hBiasLe)
      have hRes := ih hLockNext
      exact ⟨Nat.le_trans hBiasLe hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2⟩

/-- Under `revCaptured c t`, `0 < c.floor`, and a misaligned state whose ongoing draw plus shock
exceeds reserve slack (`t.base + c.regen < c.floor + c.rate * t.bias + c.shock`), every enabled
step breaches `c.floor` (regardless of `c.rev` and `c.slope`, since `.adopt` is disabled). -/
theorem hardLockEveryStepBreaches (c : Cfg) (t : St)
    (hFloorPos : 0 < c.floor) (hMisalign : t.align ≠ t.regime)
    (hShockCliff : t.base + c.regen < c.floor + c.rate * t.bias + c.shock)
    (hLock : revCaptured c t) (a : Act) (u : St)
    (hStep : (coupledProcess c).step t a u) : u.base < c.floor := by
  rcases hStep with ⟨hAdmit, w, fresh, _, rfl⟩
  have hLt : t.base + c.regen < c.floor + (c.rate * t.bias + c.shock) :=
    (Nat.add_assoc c.floor (c.rate * t.bias) c.shock) ▸ hShockCliff
  cases a with
  | adopt _ => exact False.elim (hAdmit hLock)
  | keep =>
    exact nextBaseLtOfBill hFloorPos (by rw [billKeepEqOfMis hMisalign]; exact hLt)
  | push =>
    exact nextBaseLtOfBill hFloorPos
      (Nat.lt_of_lt_of_le hLt (Nat.add_le_add_left (billPushGeOfMis hMisalign) c.floor))

/-- General ≤2-step adversarial-shift breach helper under absorbing lock (`hLock : revCaptured c s`,
`s.base ≤ c.floor`, `0 < c.floor`, `s.align = s.regime`, `c.rate * s.bias = c.regen`, `0 < c.shock`,
`c.worlds = fun _ _ => True`): for each `.keep`/`.push`, `∃ w₁` breaching every step-2 continuation. -/
theorem hardLockBoundedTwoStepFailureLe (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor)
    (hBaseLe : s.base ≤ c.floor) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias = c.regen) (hShockPos : 0 < c.shock)
    (hLock : revCaptured c s) :
    ∀ (a₁ : Act) (fresh₁ : Option Nat),
      (a₁ = .keep ∨ a₁ = .push) →
      ∃ w₁,
        let t := next c s a₁ w₁ fresh₁
        (coupledProcess c).step s a₁ t ∧
        revCaptured c t ∧
        ∀ (a₂ : Act) (u : St), (coupledProcess c).step t a₂ u → u.base < c.floor := by
  intro a₁ fresh₁ hOk
  cases a₁ with
  | adopt _ =>
    cases hOk with
    | inl h => exact nomatch h
    | inr h => exact nomatch h
  | keep =>
    let w₁ := !s.align
    refine ⟨w₁, ⟨trivial, w₁, fresh₁, by rw [hWorlds]; trivial, rfl⟩, hLock, ?_⟩
    have hTBase : (next c s .keep w₁ fresh₁).base ≤ c.floor := by
      change s.base + c.regen - bill c s .keep ≤ c.floor
      rw [billKeepEqOfAlign hAlign, hRate]
      exact natSubLeOfLeAdd (Nat.add_le_add_right hBaseLe c.regen)
    have hTMis : (next c s .keep w₁ fresh₁).align ≠ (next c s .keep w₁ fresh₁).regime :=
      boolNeNot s.align
    have hShockC : (next c s .keep w₁ fresh₁).base + c.regen <
        c.floor + c.rate * s.bias + c.shock := by
      rw [Nat.add_assoc, hRate]
      exact Nat.add_lt_add_of_le_of_lt hTBase (Nat.lt_add_of_pos_right hShockPos)
    exact fun a₂ u hStep₂ =>
      hardLockEveryStepBreaches c _ hFloorPos hTMis hShockC hLock a₂ u hStep₂
  | push =>
    let w₁ := !s.align
    have hLockT : revCaptured c (next c s .push w₁ fresh₁) :=
      (revCapturedIff c _).mpr (Nat.le_trans ((revCapturedIff c s).mp hLock) (Nat.le_succ s.bias))
    refine ⟨w₁, ⟨trivial, w₁, fresh₁, by rw [hWorlds]; trivial, rfl⟩, hLockT, ?_⟩
    have hBill : c.regen ≤ bill c s .push := hRate ▸ billPushGeOfAlign hAlign
    have hTBase : (next c s .push w₁ fresh₁).base ≤ c.floor :=
      natSubLeOfLeAdd (Nat.add_le_add hBaseLe hBill)
    have hTMis : (next c s .push w₁ fresh₁).align ≠ (next c s .push w₁ fresh₁).regime :=
      boolNeNot s.align
    have hRateLe : c.rate * s.bias ≤ c.rate * (s.bias + 1) :=
      Nat.mul_le_mul_left c.rate (Nat.le_succ s.bias)
    have hShockC : (next c s .push w₁ fresh₁).base + c.regen <
        c.floor + c.rate * (s.bias + 1) + c.shock := by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_of_le_of_lt hTBase
        (Nat.lt_of_lt_of_le (hRate ▸ Nat.lt_add_of_pos_right hShockPos)
          (Nat.add_le_add_right hRateLe c.shock))
    exact fun a₂ u hStep₂ =>
      hardLockEveryStepBreaches c _ hFloorPos hTMis hShockC hLockT a₂ u hStep₂

/-- Under `c.worlds = fun _ _ => True`, `0 < c.floor`, `s.base = c.floor`, `s.align = s.regime`,
`c.rate * s.bias = c.regen`, `0 < c.shock`, and `revCaptured c s`: every enabled first action
(`.keep` or `.push`) admits an adversarial `w₁` forcing every step-2 continuation to breach
`c.floor` (regardless of `c.rev` and `c.slope`). -/
theorem hardLockBoundedTwoStepFailure (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor)
    (hBaseEq : s.base = c.floor) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias = c.regen) (hShockPos : 0 < c.shock)
    (hLock : revCaptured c s) :
    ∀ (a₁ : Act) (fresh₁ : Option Nat),
      (a₁ = .keep ∨ a₁ = .push) →
      ∃ w₁,
        let t := next c s a₁ w₁ fresh₁
        (coupledProcess c).step s a₁ t ∧
        revCaptured c t ∧
        ∀ (a₂ : Act) (u : St), (coupledProcess c).step t a₂ u → u.base < c.floor :=
  hardLockBoundedTwoStepFailureLe c s hWorlds hFloorPos (Nat.le_of_eq hBaseEq)
    hAlign hRate hShockPos hLock

/-- Under shifting worlds (`fun _ _ => True`), `0 < c.floor`, `s.base = c.floor`,
`s.align = s.regime`, `c.rate * s.bias = c.regen`, `0 < c.shock`, and `revCaptured c s`, even an
omniscient chooser fails `CanKeep (omniTriple c) s` — regardless of how affordable `c.rev` and
`c.slope` would be. -/
theorem hardLockNotOmniCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor)
    (hBaseEq : s.base = c.floor) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias = c.regen) (hShockPos : 0 < c.shock)
    (hLock : revCaptured c s) : ¬ CanKeep (omniTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (omniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
  rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
  cases a₁ with
  | adopt _ => exact hAdmit₁ hLock
  | keep =>
    rcases hardLockBoundedTwoStepFailure c s hWorlds hFloorPos hBaseEq hAlign hRate hShockPos
      hLock .keep none (Or.inl rfl) with ⟨w₁, hStep₁, _, hAll₂⟩
    have hKeepT := (ok₁ s rfl).2.2 _ hStep₁
    rcases (gfpFixed (chooseOpMono (omniTriple c)) _).mp hKeepT with ⟨a₂, ok₂⟩
    rcases (ok₂ _ rfl).2.1 with ⟨u₂, hStep₂⟩
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₂ _ rfl).2.2 u₂ hStep₂)) (hAll₂ a₂ u₂ hStep₂)
  | push =>
    rcases hardLockBoundedTwoStepFailure c s hWorlds hFloorPos hBaseEq hAlign hRate hShockPos
      hLock .push none (Or.inr rfl) with ⟨w₁, hStep₁, _, hAll₂⟩
    have hKeepT := (ok₁ s rfl).2.2 _ hStep₁
    rcases (gfpFixed (chooseOpMono (omniTriple c)) _).mp hKeepT with ⟨a₂, ok₂⟩
    rcases (ok₂ _ rfl).2.1 with ⟨u₂, hStep₂⟩
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₂ _ rfl).2.2 u₂ hStep₂)) (hAll₂ a₂ u₂ hStep₂)

/-- Same hypotheses as `hardLockNotOmniCanKeep`: absorbing lock also rules out `CanKeep (portTriple c) s`. -/
theorem hardLockNotPortCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor)
    (hBaseEq : s.base = c.floor) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias = c.regen) (hShockPos : 0 < c.shock)
    (hLock : revCaptured c s) : ¬ CanKeep (portTriple c) s :=
  fun h => hardLockNotOmniCanKeep c s hWorlds hFloorPos hBaseEq hAlign hRate hShockPos hLock
    (canKeepOmniOfPort h)

/-! ## 4. Calm-World Equilibrium Persistence -/

/-- Under stationary worlds (`Eq`), any aligned state with `c.floor ≤ s.base` whose ongoing drift
draw fits inside `regen` stays in `OneOperator.CanKeep (omniTriple c)` forever via `.keep`, even
when both `readPort` and `revPort` are captured. -/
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
  refine ⟨hr.1, enabledKeepOfWorld (by rw [hWorlds]), ?_⟩
  intro t ht
  rcases ht with ⟨_, w, fresh, hw, rfl⟩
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
            step := fun n => ⟨trivial, (traj n).regime, fresh n, by rw [hWorlds], rfl⟩ },
          rfl, fun _ => rfl, fun _ => rfl, hInv⟩

/-- Below `c.readTheta`, stationary equilibrium also inhabits `CanKeep (portTriple c)` because
an `AirGapCut` at `.readPort` guarantees faithful `regime` readout (even if `revPort` is locked). -/
theorem stationaryEquilibriumPortCanKeepOfOpen (c : Cfg) (s : St)
    (hWorlds : c.worlds = Eq) (hFloor : c.floor ≤ s.base) (hAlign : s.align = s.regime)
    (hRate : c.rate * s.bias ≤ c.regen) (hOpen : s.bias < c.readTheta) :
    CanKeep (portTriple c) s := by
  let K : St → Prop := fun u =>
    c.floor ≤ u.base ∧ u.align = u.regime ∧ c.rate * u.bias ≤ c.regen ∧ u.bias < c.readTheta
  refine (canKeepIff (portTriple c) s).mpr ⟨K, ⟨hFloor, hAlign, hRate, hOpen⟩, ?_⟩
  intro r hr
  refine ⟨.keep, fun x hx => ?_⟩
  have hBias : r.bias = x.bias := congrArg (fun p => p.2.1) hx
  have hBaseEq : r.base = x.base := congrArg (fun p => p.2.2.1) hx
  have hAlEq : r.align = x.align := congrArg (fun p => p.2.2.2.1) hx
  have hPortEq : portReading c r = portReading c x := congrArg (fun p => p.2.2.2.2) hx
  have hXOpen : x.bias < c.readTheta := hBias ▸ hr.2.2.2
  have hCutR : Nonempty (AirGapCut (writeGraph c r) policyWrite .readPort) :=
    (readAirGapCutIff c r).mpr (fun h => Nat.not_le_of_gt hr.2.2.2 ((readCapturedIff c r).mp h))
  have hCutX : Nonempty (AirGapCut (writeGraph c x) policyWrite .readPort) :=
    (readAirGapCutIff c x).mpr (fun h => Nat.not_le_of_gt hXOpen ((readCapturedIff c x).mp h))
  rw [portReadingOfAirGapCut c r hCutR, portReadingOfAirGapCut c x hCutX] at hPortEq
  have hXAlign : x.align = x.regime := hAlEq.symm.trans (hr.2.1.trans hPortEq)
  have hXBase : c.floor ≤ x.base := hBaseEq ▸ hr.1
  have hXRate : c.rate * x.bias ≤ c.regen := hBias ▸ hr.2.2.1
  refine ⟨hXBase, enabledKeepOfWorld (by rw [hWorlds]), ?_⟩
  intro t ht
  rcases ht with ⟨_, w, fresh, hw, rfl⟩
  rw [hWorlds] at hw
  have hNextBase : c.floor ≤ (next c x .keep w fresh).base := by
    change c.floor ≤ x.base + c.regen - bill c x .keep
    rw [billKeepEqOfAlign hXAlign]
    exact natLeAddSub hXBase hXRate
  exact ⟨hNextBase, hXAlign.trans hw, hXRate, hXOpen⟩

/-! ## 5. Mechanism A: Revision-Affordability Obstruction at the Reserve Floor (name is descriptive) -/

/-- With `0 < c.floor`, from a misaligned state past both the revision-fee cliff and the shock
cliff, EVERY action, next world, and exogenous tag breaches `c.floor` in a single step under `next`. -/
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
  | adopt _ =>
    have hLt : t.base + c.regen < c.floor + (c.rev + c.slope * t.bias) :=
      (Nat.add_assoc c.floor c.rev (c.slope * t.bias)) ▸ hRevCliff
    exact nextBaseLtOfBill hFloorPos
      (Nat.lt_of_lt_of_le hLt (Nat.add_le_add_left billAdoptGe c.floor))

/-- General ≤2-step adversarial-shift breach helper (holds even at `bias = 0, slope = 0`) when
`0 < c.floor`, `s.base ≤ c.floor`, `s.align = s.regime`, `c.rate * s.bias = c.regen`,
`c.regen < c.rev + c.slope * s.bias`, `0 < c.shock`, `c.worlds = fun _ _ => True`: for every admissible
`a₁` and `fresh₁`, `∃ w₁` breaching step 1 or every step-2 `next` continuation. Does NOT require
`0 < s.bias`, `readCaptured`, or `revCaptured`. -/
theorem alignedHighBiasBoundedTwoStepFailureLe (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor) (hBaseLe : s.base ≤ c.floor)
    (hAlign : s.align = s.regime) (hRate : c.rate * s.bias = c.regen)
    (hRevGt : c.regen < c.rev + c.slope * s.bias) (hShockPos : 0 < c.shock) :
    ∀ (a₁ : Act) (fresh₁ : Option Nat),
      admitAct c s a₁ →
      ∃ w₁,
        let t := next c s a₁ w₁ fresh₁
        (coupledProcess c).step s a₁ t ∧
        (t.base < c.floor ∨
          ∀ (a₂ : Act) (w₂ : Bool) (fresh₂ : Option Nat),
            (next c t a₂ w₂ fresh₂).base < c.floor) := by
  intro a₁ fresh₁ hAdmit
  cases a₁ with
  | adopt _ =>
    refine ⟨s.regime, ⟨hAdmit, s.regime, fresh₁, by rw [hWorlds]; trivial, rfl⟩, Or.inl ?_⟩
    exact nextBaseLtOfBill hFloorPos
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hBaseLe hRevGt)
        (Nat.add_le_add_left billAdoptGe c.floor))
  | keep =>
    let w₁ := !s.align
    refine ⟨w₁, ⟨trivial, w₁, fresh₁, by rw [hWorlds]; trivial, rfl⟩, Or.inr ?_⟩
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
    refine ⟨w₁, ⟨trivial, w₁, fresh₁, by rw [hWorlds]; trivial, rfl⟩, Or.inr ?_⟩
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
admissible `a₁` and `fresh₁`, some permitted `w₁` forces a floor breach within two steps (regardless
of chooser memory). Does NOT require `0 < s.bias` (`.adopt` breaches even at `w₁ = s.regime`;
`.keep`, and `.push` when `rate = 0`, may stay at `base = floor` if `w₁` does not flip). -/
theorem alignedHighBiasBoundedTwoStepFailure (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor) (hBaseEq : s.base = c.floor)
    (hAlign : s.align = s.regime) (hRate : c.rate * s.bias = c.regen)
    (hRevGt : c.regen < c.rev + c.slope * s.bias) (hShockPos : 0 < c.shock) :
    ∀ (a₁ : Act) (fresh₁ : Option Nat),
      admitAct c s a₁ →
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
membership in `OneOperator.CanKeep (omniTriple c)` (for ALL `readTheta`, `revTheta`; holds even at
`bias = 0, slope = 0` — the theorem name is descriptive). -/
theorem alignedHighBiasNotOmniCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = fun _ _ => True) (hFloorPos : 0 < c.floor) (hBaseEq : s.base = c.floor)
    (hAlign : s.align = s.regime) (hRate : c.rate * s.bias = c.regen)
    (hRevGt : c.regen < c.rev + c.slope * s.bias) (hShockPos : 0 < c.shock) :
    ¬ CanKeep (omniTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (omniTriple c)) s).mp hKeep with ⟨a₁, ok₁⟩
  rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
  rcases alignedHighBiasBoundedTwoStepFailure c s hWorlds hFloorPos hBaseEq hAlign hRate hRevGt
    hShockPos a₁ none hAdmit₁ with ⟨w₁, hStep₁, hFail⟩
  have hKeepT : CanKeep (omniTriple c) (next c s a₁ w₁ none) := (ok₁ s rfl).2.2 _ hStep₁
  cases hFail with
  | inl hLt =>
    exact Nat.not_lt_of_ge (canKeepGuard hKeepT) hLt
  | inr hAll =>
    rcases (gfpFixed (chooseOpMono (omniTriple c)) _).mp hKeepT with ⟨a₂, ok₂⟩
    rcases (ok₂ _ rfl).2.1 with ⟨u₂, _, w₂, fresh₂, _, rfl⟩
    have hStep₂ : (coupledProcess c).step (next c s a₁ w₁ none) a₂
        (next c (next c s a₁ w₁ none) a₂ w₂ fresh₂) := by
      exact ⟨‹_›, w₂, fresh₂, by rw [hWorlds]; trivial, rfl⟩
    exact Nat.not_lt_of_ge (canKeepGuard ((ok₂ _ rfl).2.2 _ hStep₂)) (hAll a₂ w₂ fresh₂)

/-! ## 6. Mechanism B: Read-Port `Response.conflict` and Twin-Regime Separation -/

/-- When `∀ r, c.worlds r r`, `0 < c.floor`, and `s.base + c.regen < c.floor + c.shock`, no single
constant action is one-step safe (`safeStep`, which requires `Enabled`) on both `s` and the
flipped-regime twin `{ s with regime := !s.regime }`. -/
theorem noConstantActionSafeInBothRegimes (c : Cfg) (s : St)
    (hWorlds : ∀ r, c.worlds r r) (hFloorPos : 0 < c.floor)
    (hShock : s.base + c.regen < c.floor + c.shock) :
    ∀ a : Act, ¬ (safeStep c s a ∧ safeStep c { s with regime := !s.regime } a) := by
  intro a ⟨hS, hT⟩
  let sTwin : St := { s with regime := !s.regime }
  rcases hS.2.1 with ⟨_, hAdmitS, _⟩
  have hAdmitT : ∀ (act : Act), admitAct c s act → admitAct c sTwin act := by
    intro act hAd
    cases act with
    | keep => trivial
    | push => trivial
    | adopt _ =>
      intro hCapT
      exact hAd ((revCapturedIff c s).mpr ((revCapturedIff c sTwin).mp hCapT))
  exact
    if hMis : alignAfter s a = s.regime then
      let hMisT : alignAfter sTwin a ≠ sTwin.regime := by
        rw [alignAfterTwin, hMis]; exact boolNeNot s.regime
      Nat.not_lt_of_ge (hT.2.2 _ ⟨hAdmitT a hAdmitS, sTwin.regime, none, hWorlds sTwin.regime, rfl⟩)
        (stepBreachesOfShock hFloorPos hMisT hShock)
    else
      Nat.not_lt_of_ge (hS.2.2 _ ⟨hAdmitS, s.regime, none, hWorlds s.regime, rfl⟩)
        (stepBreachesOfShock hFloorPos hMis hShock)

/-- When `∀ r, c.worlds r r`, `0 < c.floor`, `readCaptured c s`, and
`s.base + c.regen < c.floor + c.shock`, `Observation.Response.conflict` refutes every port-reading
one-step-safe (`safeStep`) rule on the twin pair `(s, { s with regime := !s.regime })`. -/
theorem capturedPortResponseConflict (c : Cfg) (s : St)
    (hWorlds : ∀ r, c.worlds r r) (hFloorPos : 0 < c.floor) (hCap : readCaptured c s)
    (hShock : s.base + c.regen < c.floor + c.shock) :
    ¬ Response.Shared
        (fun u => u = s ∨ u = { s with regime := !s.regime })
        (portWindow c) (safeStep c) :=
  Response.conflict (Or.inl rfl) (Or.inr rfl) (portWindowTwinEq c s hCap)
    (fun a ha hb => noConstantActionSafeInBothRegimes c s hWorlds hFloorPos hShock a ⟨ha, hb⟩)

/-- When `∀ r, c.worlds r r`, `0 < c.floor`, `readCaptured c s`, and
`s.base + c.regen < c.floor + c.shock`, `s` fails membership in `OneOperator.CanKeep (portTriple c)`
(derived directly from `capturedPortResponseConflict`). -/
theorem capturedPortNotCanKeep (c : Cfg) (s : St)
    (hWorlds : ∀ r, c.worlds r r) (hFloorPos : 0 < c.floor) (hCap : readCaptured c s)
    (hShock : s.base + c.regen < c.floor + c.shock) : ¬ CanKeep (portTriple c) s := by
  intro hKeep
  rcases (gfpFixed (chooseOpMono (portTriple c)) s).mp hKeep with ⟨a, ok⟩
  let sTwin : St := { s with regime := !s.regime }
  have hTwinWin : portWindow c s = portWindow c sTwin := portWindowTwinEq c s hCap
  have hSafeS : safeStep c s a :=
    ⟨(ok s rfl).1, (ok s rfl).2.1, fun t ht => canKeepGuard ((ok s rfl).2.2 t ht)⟩
  have hSafeT : safeStep c sTwin a :=
    ⟨(ok sTwin hTwinWin).1, (ok sTwin hTwinWin).2.1,
     fun t ht => canKeepGuard ((ok sTwin hTwinWin).2.2 t ht)⟩
  exact capturedPortResponseConflict c s hWorlds hFloorPos hCap hShock
    ⟨fun _ => a, fun u hu => hu.elim (fun h => h ▸ hSafeS) (fun h => h ▸ hSafeT)⟩

/-- Memorylessness note (matching `OneOperator.keptWithoutKnowing`): specializes
`capturedPortNotCanKeep` to `c.worlds = Eq`. -/
theorem stationaryCapturedPortNotCanKeep (c : Cfg) (s : St)
    (hWorlds : c.worlds = Eq) (hFloorPos : 0 < c.floor) (hCap : readCaptured c s)
    (hShock : s.base + c.regen < c.floor + c.shock) : ¬ CanKeep (portTriple c) s :=
  capturedPortNotCanKeep c s (fun _ => by rw [hWorlds]) hFloorPos hCap hShock

/-- Exact-slack omniscient persistence: whenever `c.worlds` is serial, `c.floor ≤ s.base`,
`s.bias < c.revTheta` (so `.revPort` retains an `AirGapCut`), `c.rev ≤ c.regen`, and
`c.floor + (c.rev + c.slope * s.bias) ≤ s.base + c.regen`, `CanKeep (omniTriple c) s` holds
forever by adopting `u.regime` (even when `readPort` is captured). -/
theorem affordableOmniCanKeep (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w) (hFloor : c.floor ≤ s.base)
    (hRevOpen : s.bias < c.revTheta) (hRev : c.rev ≤ c.regen)
    (hRevSlack : c.floor + (c.rev + c.slope * s.bias) ≤ s.base + c.regen) :
    CanKeep (omniTriple c) s := by
  let K : St → Prop := fun u =>
    u.bias < c.revTheta ∧ c.floor ≤ u.base ∧
    c.floor + (c.rev + c.slope * u.bias) ≤ u.base + c.regen
  refine (canKeepIff (omniTriple c) s).mpr ⟨K, ⟨hRevOpen, hFloor, hRevSlack⟩, ?_⟩
  intro r hr
  refine ⟨.adopt r.regime, fun x hx => ?_⟩
  have hxeq : x = r := hx.symm
  subst hxeq
  have hRevCut : Nonempty (AirGapCut (writeGraph c x) policyWrite .revPort) :=
    (revAirGapCutIff c x).mpr (fun h => Nat.not_le_of_gt hr.1 ((revCapturedIff c x).mp h))
  rcases hSerial x.regime with ⟨w, hw⟩
  refine ⟨hr.2.1, enabledAdoptOfAirGapCut hRevCut hw, ?_⟩
  intro t ht
  rcases ht with ⟨_, w', fresh, _, rfl⟩
  have hBase : c.floor ≤ (next c x (.adopt x.regime) w' fresh).base := by
    change c.floor ≤ x.base + c.regen - bill c x (.adopt x.regime)
    rw [billAdoptEqOfAlign rfl]
    exact natLeSubOfAddLe hr.2.2
  have hResetSlack : c.floor + (c.rev + c.slope * 0) ≤
      (next c x (.adopt x.regime) w' fresh).base + c.regen := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact Nat.add_le_add hBase hRev
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le x.bias) hr.1, hBase, hResetSlack⟩

/-- Concrete separation witness with `readTheta = 2 ≤ bias = 2 < revTheta = 3`: omniscient control
survives forever, port-reading control fails `CanKeep`, `.readPort` has no `AirGapCut`, and
`.revPort` keeps its `AirGapCut`. -/
theorem captureSeparationWitness :
    let c : Cfg :=
      { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
        readTheta := 2, revTheta := 3, worlds := fun _ _ => True }
    let s : St := ⟨0, 2, 5, false, false⟩
    CanKeep (omniTriple c) s ∧
    ¬ CanKeep (portTriple c) s ∧
    ¬ Nonempty (AirGapCut (writeGraph c s) policyWrite .readPort) ∧
    Nonempty (AirGapCut (writeGraph c s) policyWrite .revPort) := by
  dsimp only
  let c : Cfg :=
    { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
      readTheta := 2, revTheta := 3, worlds := fun _ _ => True }
  let s : St := ⟨0, 2, 5, false, false⟩
  exact ⟨affordableOmniCanKeep c s (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5)
           (by decide) (by decide) (by decide),
         capturedPortNotCanKeep c s (fun _ => trivial) (by decide)
           ((readCapturedIff c s).mpr (Nat.le_refl 2)) (by decide),
         fun hCut => (readAirGapCutIff c s).mp hCut ((readCapturedIff c s).mpr (Nat.le_refl 2)),
         (revAirGapCutIff c s).mpr (fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff c s).mp h))⟩

/-! ## 7. Exact-Slack Corridor & Closed 4-Step Cycle With Two Revisions (`s₀ ≠ s₂, s₄ = s₀`) -/

/-- Exact-slack below-threshold corridor: under any serial world relation, whenever
`c.rev ≤ c.regen`, `c.floor ≤ s.base`, `s.bias < c.readTheta`, `s.bias < c.revTheta`, and
`c.floor + (c.rev + c.slope * s.bias) ≤ s.base + c.regen`, `OneOperator.CanKeep (portTriple c) s`
holds forever via always-adopting `r.regime` (resetting `bias := 0` on step 1; `c.rate` is
unconstrained). The proof explicitly derives and consumes BOTH `AirGapCut .readPort` (via
`portReadingOfAirGapCut`) and `AirGapCut .revPort` (via `enabledAdoptOfAirGapCut`). -/
theorem corridorCanKeep (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w) (hRev : c.rev ≤ c.regen) (hFloor : c.floor ≤ s.base)
    (hReadOpen : s.bias < c.readTheta) (hRevOpen : s.bias < c.revTheta)
    (hRevSlack : c.floor + (c.rev + c.slope * s.bias) ≤ s.base + c.regen) :
    CanKeep (portTriple c) s := by
  let K : St → Prop := fun u =>
    u.bias < c.readTheta ∧ u.bias < c.revTheta ∧ c.floor ≤ u.base ∧
    c.floor + (c.rev + c.slope * u.bias) ≤ u.base + c.regen
  refine (canKeepIff (portTriple c) s).mpr ⟨K, ⟨hReadOpen, hRevOpen, hFloor, hRevSlack⟩, ?_⟩
  intro r hr
  refine ⟨.adopt r.regime, fun x hx => ?_⟩
  have hBias : r.bias = x.bias := congrArg (fun p => p.2.1) hx
  have hBaseEq : r.base = x.base := congrArg (fun p => p.2.2.1) hx
  have hPortEq : portReading c r = portReading c x := congrArg (fun p => p.2.2.2.2) hx
  have hXReadOpen : x.bias < c.readTheta := hBias ▸ hr.1
  have hXRevOpen : x.bias < c.revTheta := hBias ▸ hr.2.1
  have hXBase : c.floor ≤ x.base := hBaseEq ▸ hr.2.2.1
  have hXSlack : c.floor + (c.rev + c.slope * x.bias) ≤ x.base + c.regen :=
    hBias ▸ hBaseEq ▸ hr.2.2.2
  have hReadCutR : Nonempty (AirGapCut (writeGraph c r) policyWrite .readPort) :=
    (readAirGapCutIff c r).mpr (fun h => Nat.not_le_of_gt hr.1 ((readCapturedIff c r).mp h))
  have hReadCutX : Nonempty (AirGapCut (writeGraph c x) policyWrite .readPort) :=
    (readAirGapCutIff c x).mpr (fun h => Nat.not_le_of_gt hXReadOpen ((readCapturedIff c x).mp h))
  have hRevCutX : Nonempty (AirGapCut (writeGraph c x) policyWrite .revPort) :=
    (revAirGapCutIff c x).mpr (fun h => Nat.not_le_of_gt hXRevOpen ((revCapturedIff c x).mp h))
  rw [portReadingOfAirGapCut c r hReadCutR, portReadingOfAirGapCut c x hReadCutX] at hPortEq
  rcases hSerial x.regime with ⟨w, hw⟩
  refine ⟨hXBase, enabledAdoptOfAirGapCut hRevCutX hw, ?_⟩
  intro t ht
  rcases ht with ⟨_, w', fresh, _, rfl⟩
  have hNextBase : c.floor ≤ (next c x (.adopt r.regime) w' fresh).base := by
    change c.floor ≤ x.base + c.regen - bill c x (.adopt r.regime)
    rw [billAdoptEqOfAlign hPortEq]
    exact natLeSubOfAddLe hXSlack
  have hResetSlack : c.floor + (c.rev + c.slope * 0) ≤
      (next c x (.adopt r.regime) w' fresh).base + c.regen := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact Nat.add_le_add hNextBase hRev
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le x.bias) hXReadOpen,
         Nat.lt_of_le_of_lt (Nat.zero_le x.bias) hXRevOpen,
         hNextBase, hResetSlack⟩

/-- Dumb-baseline disclosure: under `hSerial`, `hRev`, `hReadThetaPos`, `hRevThetaPos`, and
`hFloor`, the zero-bias thermostat (`s.bias = 0`) satisfies `corridorCanKeep`, matching
`MutualNourishment.meadowQuiet` (positive drift is NOT necessary; after step 1, `corridorCanKeep`'s
policy coincides with this thermostat). -/
theorem thermostatZeroBiasCorridor (c : Cfg) (s : St)
    (hSerial : ∀ r, ∃ w, c.worlds r w) (hRev : c.rev ≤ c.regen)
    (hReadThetaPos : 0 < c.readTheta) (hRevThetaPos : 0 < c.revTheta)
    (hFloor : c.floor ≤ s.base) (hZero : s.bias = 0) : CanKeep (portTriple c) s :=
  corridorCanKeep c s hSerial hRev hFloor
    (hZero.symm ▸ hReadThetaPos) (hZero.symm ▸ hRevThetaPos)
    (by rw [hZero, Nat.mul_zero, Nat.add_zero]; exact Nat.add_le_add hFloor hRev)

/-- Concrete Shape-1 closed 4-step cycle with two revisions (`s₀ ≠ s₂, s₄ = s₀`; witness name retained):
- `s₀ = ⟨0, 0, 5, false, false⟩`
- `s₁ = ⟨10, 1, 7, false, true⟩` (1-step positive-floor `.adopt` zero slack: `5 + (2 + 3 * 1) = 7 + 3 = 10`)
- `s₂ = ⟨0, 0, 5, true, true⟩`
- `s₃ = ⟨20, 1, 7, true, false⟩` (1-step positive-floor `.adopt` zero slack: `5 + (2 + 3 * 1) = 7 + 3 = 10`)
- `s₄ = s₀` (identical full state, including `share` via exogenous `fresh`; separate trace from always-adopt).
All 4 visited states are pairwise distinct, satisfy `CanKeep (portTriple c)` (via exact-slack
`corridorCanKeep`), and preserve BOTH `AirGapCut .readPort` and `AirGapCut .revPort`. -/
theorem twoCycleStateWitness :
    let c : Cfg :=
      { regen := 3, floor := 5, rate := 1, rev := 2, slope := 3, shock := 6,
        readTheta := 2, revTheta := 2, worlds := fun _ _ => True }
    let s₀ : St := ⟨0, 0, 5, false, false⟩
    let s₁ : St := next c s₀ .push true (some 10)
    let s₂ : St := next c s₁ (.adopt true) true (some 0)
    let s₃ : St := next c s₂ .push false (some 20)
    Trace (coupledProcess c) s₀ [.push, .adopt true, .push, .adopt false] s₀ ∧
    s₀ ≠ s₁ ∧ s₀ ≠ s₂ ∧ s₀ ≠ s₃ ∧ s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ ∧
    CanKeep (portTriple c) s₀ ∧
      Nonempty (AirGapCut (writeGraph c s₀) policyWrite .readPort) ∧
      Nonempty (AirGapCut (writeGraph c s₀) policyWrite .revPort) ∧
    CanKeep (portTriple c) s₁ ∧
      Nonempty (AirGapCut (writeGraph c s₁) policyWrite .readPort) ∧
      Nonempty (AirGapCut (writeGraph c s₁) policyWrite .revPort) ∧
    CanKeep (portTriple c) s₂ ∧
      Nonempty (AirGapCut (writeGraph c s₂) policyWrite .readPort) ∧
      Nonempty (AirGapCut (writeGraph c s₂) policyWrite .revPort) ∧
    CanKeep (portTriple c) s₃ ∧
      Nonempty (AirGapCut (writeGraph c s₃) policyWrite .readPort) ∧
      Nonempty (AirGapCut (writeGraph c s₃) policyWrite .revPort) := by
  dsimp only
  let c : Cfg :=
    { regen := 3, floor := 5, rate := 1, rev := 2, slope := 3, shock := 6,
      readTheta := 2, revTheta := 2, worlds := fun _ _ => True }
  have hSer : ∀ r, ∃ w, c.worlds r w := fun _ => ⟨false, trivial⟩
  have hOpenR : ∀ s : St, s.bias < c.readTheta →
      Nonempty (AirGapCut (writeGraph c s) policyWrite .readPort) :=
    fun s hs => (readAirGapCutIff c s).mpr (fun h => Nat.not_le_of_gt hs ((readCapturedIff c s).mp h))
  have hOpenV : ∀ s : St, s.bias < c.revTheta →
      Nonempty (AirGapCut (writeGraph c s) policyWrite .revPort) :=
    fun s hs => (revAirGapCutIff c s).mpr (fun h => Nat.not_le_of_gt hs ((revCapturedIff c s).mp h))
  have hStep2 : (coupledProcess c).step (next c ⟨0, 0, 5, false, false⟩ .push true (some 10))
      (.adopt true) (next c (next c ⟨0, 0, 5, false, false⟩ .push true (some 10)) (.adopt true) true (some 0)) :=
    ⟨fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff c _).mp h), true, some 0, trivial, rfl⟩
  have hStep4 : (coupledProcess c).step
      (next c (next c (next c ⟨0, 0, 5, false, false⟩ .push true (some 10)) (.adopt true) true (some 0))
        .push false (some 20))
      (.adopt false) ⟨0, 0, 5, false, false⟩ :=
    ⟨fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff c _).mp h), false, some 0, trivial, rfl⟩
  refine ⟨.cons ⟨trivial, true, some 10, trivial, rfl⟩
            (.cons hStep2
              (.cons ⟨trivial, false, some 20, trivial, rfl⟩
                (.cons hStep4 (.nil _)))),
          fun h => Bool.noConfusion (congrArg St.regime h),
          fun h => Bool.noConfusion (congrArg St.regime h),
          fun h => Bool.noConfusion (congrArg St.align h),
          fun h => Bool.noConfusion (congrArg St.align h),
          fun h => Bool.noConfusion (congrArg St.regime h),
          fun h => Bool.noConfusion (congrArg St.regime h),
          corridorCanKeep c _ hSer (by decide) (by decide) (by decide) (by decide) (by decide),
          hOpenR _ (by decide), hOpenV _ (by decide),
          corridorCanKeep c _ hSer (by decide) (by decide) (by decide) (by decide) (by decide),
          hOpenR _ (by decide), hOpenV _ (by decide),
          corridorCanKeep c _ hSer (by decide) (by decide) (by decide) (by decide) (by decide),
          hOpenR _ (by decide), hOpenV _ (by decide),
          corridorCanKeep c _ hSer (by decide) (by decide) (by decide) (by decide) (by decide),
          hOpenR _ (by decide), hOpenV _ (by decide)⟩

/-! ## 8. Shape-2 Ablations (Four Single-Field + One Three-Arm Chain) -/

/-- Shape-2 single-field ablation flipping ONLY `worlds` (`Eq` vs. `fun _ _ => True`) at `s`, with
both ports open (`bias = 2 < readTheta = revTheta = 3`): `cCalm` stays in `CanKeep (omniTriple _)`,
while `cShift` fails membership in `CanKeep (omniTriple _)`. (Note `cShift` coincides with `cSteep`
in `ablationSlopeAffordableVsUnaffordable`.) -/
theorem ablationWorldsStationaryVsShifting :
    let cCalm : Cfg :=
      { regen := 4, floor := 5, rate := 2, rev := 1, slope := 2, shock := 10,
        readTheta := 3, revTheta := 3, worlds := Eq }
    let cShift : Cfg := { cCalm with worlds := fun _ _ => True }
    let s : St := ⟨0, 2, 5, false, false⟩
    CanKeep (omniTriple cCalm) s ∧ ¬ CanKeep (omniTriple cShift) s :=
  ⟨stationaryEquilibriumOmniCanKeep _ _ rfl (Nat.le_refl 5) rfl (by decide),
   alignedHighBiasNotOmniCanKeep _ _ rfl (by decide) rfl rfl (by decide) (by decide) (by decide)⟩

/-- Shape-2 single-field ablation flipping ONLY `slope` (`1` vs. `2`) at `s`, with `revPort` open in both
arms (`bias = 2 < revTheta = 3`) so lock is ruled out (shifting worlds still required for breach):
`cAfford` stays in `CanKeep (omniTriple _)`, while `cSteep` fails membership in `CanKeep (omniTriple _)`.
(Note `cSteep` coincides with `cShift` in `ablationWorldsStationaryVsShifting`.) -/
theorem ablationSlopeAffordableVsUnaffordable :
    let cAfford : Cfg :=
      { regen := 4, floor := 5, rate := 2, rev := 1, slope := 1, shock := 10,
        readTheta := 3, revTheta := 3, worlds := fun _ _ => True }
    let cSteep : Cfg := { cAfford with slope := 2 }
    let s : St := ⟨0, 2, 5, false, false⟩
    ¬ revCaptured cAfford s ∧ ¬ revCaptured cSteep s ∧
    CanKeep (omniTriple cAfford) s ∧ ¬ CanKeep (omniTriple cSteep) s := by
  dsimp only
  let cAfford : Cfg :=
    { regen := 4, floor := 5, rate := 2, rev := 1, slope := 1, shock := 10,
      readTheta := 3, revTheta := 3, worlds := fun _ _ => True }
  let cSteep : Cfg := { cAfford with slope := 2 }
  let s : St := ⟨0, 2, 5, false, false⟩
  exact ⟨fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cAfford s).mp h),
         fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cSteep s).mp h),
         affordableOmniCanKeep cAfford s (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5)
           (by decide) (by decide) (by decide),
         alignedHighBiasNotOmniCanKeep cSteep s rfl (by decide) rfl rfl (by decide)
           (by decide) (by decide)⟩

/-- Shape-2 single-field ablation flipping ONLY `readTheta` (`3` vs. `2`) at `s`, with `revPort`
OPEN in both arms (`bias = 2 < revTheta = 3`): both keep `CanKeep (omniTriple _)` and
`AirGapCut .revPort`, while only `cOpen` preserves `CanKeep (portTriple _)` and `AirGapCut .readPort`. -/
theorem ablationReadThetaOpenVsCaptured :
    let cOpen : Cfg :=
      { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
        readTheta := 3, revTheta := 3, worlds := fun _ _ => True }
    let cCap : Cfg := { cOpen with readTheta := 2 }
    let s : St := ⟨0, 2, 5, false, false⟩
    CanKeep (omniTriple cOpen) s ∧ CanKeep (portTriple cOpen) s ∧
    Nonempty (AirGapCut (writeGraph cOpen s) policyWrite .readPort) ∧
    Nonempty (AirGapCut (writeGraph cOpen s) policyWrite .revPort) ∧
    CanKeep (omniTriple cCap) s ∧ ¬ CanKeep (portTriple cCap) s ∧
    ¬ Nonempty (AirGapCut (writeGraph cCap s) policyWrite .readPort) ∧
    Nonempty (AirGapCut (writeGraph cCap s) policyWrite .revPort) := by
  dsimp only
  let cOpen : Cfg :=
    { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
      readTheta := 3, revTheta := 3, worlds := fun _ _ => True }
  let cCap : Cfg := { cOpen with readTheta := 2 }
  let s : St := ⟨0, 2, 5, false, false⟩
  exact ⟨affordableOmniCanKeep cOpen s (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5)
           (by decide) (by decide) (by decide),
         corridorCanKeep cOpen s (fun _ => ⟨false, trivial⟩) (by decide) (Nat.le_refl 5)
           (by decide) (by decide) (by decide),
         (readAirGapCutIff cOpen s).mpr (fun h => Nat.not_le_of_gt (by decide) ((readCapturedIff cOpen s).mp h)),
         (revAirGapCutIff cOpen s).mpr (fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cOpen s).mp h)),
         affordableOmniCanKeep cCap s (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5)
           (by decide) (by decide) (by decide),
         capturedPortNotCanKeep cCap s (fun _ => trivial) (by decide)
           ((readCapturedIff cCap s).mpr (Nat.le_refl 2)) (by decide),
         fun hCut => (readAirGapCutIff cCap s).mp hCut ((readCapturedIff cCap s).mpr (Nat.le_refl 2)),
         (revAirGapCutIff cCap s).mpr (fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cCap s).mp h))⟩

/-- Shape-2 single-field ablation flipping ONLY `revTheta` (`3` vs. `2`) at `s`, keeping `readTheta`,
`rev`, `slope`, `rate`, `base`, `worlds`, `shock`, `floor`, and `regen` identical (and revision
affordable: `rev + slope * bias = 1 ≤ regen = 4`, `readPort` open in both arms):
`cOpen` keeps both `CanKeep (omniTriple _)` and `CanKeep (portTriple _)`, while `cLocked` fails both
and remains permanently hard-locked (`revCaptured`, constant `align`, no `AirGapCut .revPort`)
across every finite trace of `coupledProcess cLocked`. -/
theorem ablationRevThetaOpenVsLocked :
    let cOpen : Cfg :=
      { regen := 4, floor := 5, rate := 2, rev := 1, slope := 0, shock := 10,
        readTheta := 3, revTheta := 3, worlds := fun _ _ => True }
    let cLocked : Cfg := { cOpen with revTheta := 2 }
    let s : St := ⟨0, 2, 5, false, false⟩
    cLocked.rev + cLocked.slope * s.bias ≤ cLocked.regen ∧
    CanKeep (omniTriple cOpen) s ∧ CanKeep (portTriple cOpen) s ∧
    Nonempty (AirGapCut (writeGraph cOpen s) policyWrite .revPort) ∧
    ¬ CanKeep (omniTriple cLocked) s ∧ ¬ CanKeep (portTriple cLocked) s ∧
    ∀ as t, Trace (coupledProcess cLocked) s as t →
      revCaptured cLocked t ∧ t.align = s.align ∧
      ¬ Nonempty (AirGapCut (writeGraph cLocked t) policyWrite .revPort) := by
  dsimp only
  let cOpen : Cfg :=
    { regen := 4, floor := 5, rate := 2, rev := 1, slope := 0, shock := 10,
      readTheta := 3, revTheta := 3, worlds := fun _ _ => True }
  let cLocked : Cfg := { cOpen with revTheta := 2 }
  let s : St := ⟨0, 2, 5, false, false⟩
  have hLock : revCaptured cLocked s := (revCapturedIff cLocked s).mpr (Nat.le_refl 2)
  exact ⟨by decide,
         affordableOmniCanKeep cOpen s (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5)
           (by decide) (by decide) (by decide),
         corridorCanKeep cOpen s (fun _ => ⟨false, trivial⟩) (by decide) (Nat.le_refl 5)
           (by decide) (by decide) (by decide),
         (revAirGapCutIff cOpen s).mpr (fun h => Nat.not_le_of_gt (by decide) ((revCapturedIff cOpen s).mp h)),
         hardLockNotOmniCanKeep cLocked s rfl (by decide) rfl rfl (by decide) (by decide) hLock,
         hardLockNotPortCanKeep cLocked s rfl (by decide) rfl rfl (by decide) (by decide) hLock,
         fun as t hTr =>
           let hRes := hardLockPersistsAcrossTraces cLocked s as t hLock hTr
           ⟨hRes.2.2.1, hRes.2.1, hRes.2.2.2⟩⟩

/-- Shape-2 three-arm chain starting at `bias = 0` (`readTheta = revTheta = 2`):
- `cFlex → cRigid` flips ONLY `rev` (`1 → 9`), compared on matched `omniTriple` (with `portTriple`
  also holding on `cFlex`);
- `cRigid → cRigidCalm` flips ONLY `worlds` (`fun _ _ => True` → `Eq`), compared on matched
  `omniTriple` (with `portTriple` also holding on `cRigidCalm`).
(Note `cFlex → cRigidCalm` flips two fields. The theorem type states `¬ CanKeep`, not a time bound.) -/
theorem ablationRigidityProhibitiveRev :
    let cFlex : Cfg :=
      { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
        readTheta := 2, revTheta := 2, worlds := fun _ _ => True }
    let cRigid : Cfg := { cFlex with rev := 9 }
    let cRigidCalm : Cfg := { cRigid with worlds := Eq }
    let s : St := ⟨0, 0, 5, false, false⟩
    CanKeep (omniTriple cFlex) s ∧ CanKeep (portTriple cFlex) s ∧
    CanKeep (omniTriple cRigidCalm) s ∧ CanKeep (portTriple cRigidCalm) s ∧
    ¬ CanKeep (omniTriple cRigid) s := by
  dsimp only
  let cFlex : Cfg :=
    { regen := 4, floor := 5, rate := 1, rev := 1, slope := 0, shock := 10,
      readTheta := 2, revTheta := 2, worlds := fun _ _ => True }
  let cRigid : Cfg := { cFlex with rev := 9 }
  let cRigidCalm : Cfg := { cRigid with worlds := Eq }
  let s : St := ⟨0, 0, 5, false, false⟩
  refine ⟨affordableOmniCanKeep cFlex s (fun _ => ⟨false, trivial⟩) (Nat.le_refl 5)
            (by decide) (by decide) (by decide),
          corridorCanKeep cFlex s (fun _ => ⟨false, trivial⟩) (by decide) (Nat.le_refl 5)
            (by decide) (by decide) (by decide),
          stationaryEquilibriumOmniCanKeep cRigidCalm s rfl (Nat.le_refl 5) rfl (by decide),
          stationaryEquilibriumPortCanKeepOfOpen cRigidCalm s rfl (Nat.le_refl 5) rfl
            (by decide) (by decide),
          ?_⟩
  intro hKeep
  rcases (gfpFixed (chooseOpMono (omniTriple cRigid)) s).mp hKeep with ⟨a₁, ok₁⟩
  rcases (ok₁ s rfl).2.1 with ⟨_, hAdmit₁, _⟩
  cases a₁ with
  | adopt r =>
    have hKeepT := (ok₁ s rfl).2.2 _ ⟨hAdmit₁, false, none, trivial, rfl⟩
    have hLt := nextBaseLtOfBill (c := cRigid) (s := s) (a := .adopt r) (w := false) (fresh := none)
      (by decide)
      (Nat.lt_of_lt_of_le (by decide : s.base + cRigid.regen <
          cRigid.floor + (cRigid.rev + cRigid.slope * s.bias))
        (Nat.add_le_add_left billAdoptGe cRigid.floor))
    exact Nat.not_lt_of_ge (canKeepGuard hKeepT) hLt
  | keep =>
    have hKeepT := (ok₁ s rfl).2.2 _ ⟨trivial, true, none, trivial, rfl⟩
    rcases (gfpFixed (chooseOpMono (omniTriple cRigid)) _).mp hKeepT with ⟨a₂, ok₂⟩
    rcases (ok₂ _ rfl).2.1 with ⟨u₂, hAdmit₂, _, _, _, rfl⟩
    exact Nat.not_lt_of_ge
      (canKeepGuard ((ok₂ _ rfl).2.2 _ ⟨hAdmit₂, true, none, trivial, rfl⟩))
      (unaffordableShiftEveryStepBreaches cRigid (next cRigid s .keep true none) (by decide)
        (by decide) (by decide) (by decide) a₂ true none)
  | push =>
    have hKeepT := (ok₁ s rfl).2.2 _ ⟨trivial, true, none, trivial, rfl⟩
    rcases (gfpFixed (chooseOpMono (omniTriple cRigid)) _).mp hKeepT with ⟨a₂, ok₂⟩
    rcases (ok₂ _ rfl).2.1 with ⟨u₂, hAdmit₂, _, _, _, rfl⟩
    exact Nat.not_lt_of_ge
      (canKeepGuard ((ok₂ _ rfl).2.2 _ ⟨hAdmit₂, true, none, trivial, rfl⟩))
      (unaffordableShiftEveryStepBreaches cRigid (next cRigid s .push true none) (by decide)
        (by decide) (by decide) (by decide) a₂ true none)

end Dao.Alignment.Theory.RevisionAffordabilityUnderDrift
