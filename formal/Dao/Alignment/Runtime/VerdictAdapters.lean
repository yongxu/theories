import Dao.Core.Structure.SpineBus
import Dao.Alignment.Runtime.AuditGuard
import Dao.Alignment.Theory.TimelyObservation
import Dao.Alignment.Theory.CoAlignment
import Dao.Alignment.Governance.GovState
import Dao.Alignment.Runtime.VerdictKernel

set_option autoImplicit false
set_option genInjectivity false

/-!
# Alignment verdict adapters onto the canonical severity lattice

**Main theorem.** `alignmentHardBreachesMapToObstruct`: Hard breach verdicts from the runtime guard, probe checker, and verdict code adapters all map to `.obstruct` in the canonical lattice.

Built on (`Init` + `Dao.Core.*` + `Dao.Alignment.*` only; zero `.injEq`) adapters mapping Alignment verdict
carriers onto the canonical Core severity lattice `Dao.Core.Structure.SpineBus.CanonVerdict`
(`allow ≤ openLocus ≤ obstruct`):

- `AuditGuard.StepVerdict` (`ofStepVerdict`): factors cleanly through `ofTriVerdict ∘
  stepVerdictToTriVerdict`, preserves severity join (`combineVerdict ↦ CanonVerdict.join`), and maps
  `.reject ↦ .obstruct`.
- `TimelyObservation.ProbeVerdict` (`ofProbeVerdict`): only `.feasible` permits the probe.
  Both a failed recovery check and an impossible report obstruct it. Keep the original
  verdict to distinguish those reasons.
- `CoAlignment.VetoDecision` (`ofVetoDecision`): maps `.act ↦ .allow`,
  `.openLocusFriction ↦ .openLocus`, and `.refuseFloorBreach ↦ .obstruct`.
- `GovState.BrakeStatus` (`ofBrakeStatus`): maps `.inactive ↦ .allow`, `.released ↦ .allow`, and
  `.active _ ↦ .obstruct` (exact parity with `GovState.isActiveBrake`).
- `VerdictKernel` integer codes `0 / 1 / 2` (`ofVerdictCode`): factors cleanly through
  `ofStepVerdict ∘ verdictCodeToStepVerdict`, preserves `combineVerdictCode ↦ CanonVerdict.join`,
  and maps every code `≥ 2` (hard breach / obstruction) to `.obstruct`.

All theorems are constructive kernel proofs verifying that no adapter downgrades any hard
breach or obstructed verdict and that severity-join composition never lowers severity.
-/

namespace Dao.Alignment.Runtime.VerdictAdapters

open Dao.Core.Structure.SpineBus
open Dao.Alignment.Runtime.AuditGuard
open Dao.Alignment.Theory.TimelyObservation
open Dao.Alignment.Theory.CoAlignment
open Dao.Alignment.Governance.GovState
open Dao.Alignment.Runtime.VerdictKernel

/-! ## 1. `AuditGuard.StepVerdict` Adapter -/

/-- Canonical adapter from `AuditGuard.StepVerdict` onto `CanonVerdict`. -/
def ofStepVerdict : StepVerdict → CanonVerdict
  | .allow => .allow
  | .openLocus => .openLocus
  | .reject => .obstruct

theorem ofStepVerdict_eq_ofTriVerdict (v : StepVerdict) :
    ofStepVerdict v = ofTriVerdict (stepVerdictToTriVerdict v) := by
  cases v <;> rfl

theorem ofStepVerdict_reject_obstruct : ofStepVerdict .reject = .obstruct := rfl

theorem ofStepVerdict_combine (a b : StepVerdict) :
    ofStepVerdict (combineVerdict a b) =
      CanonVerdict.join (ofStepVerdict a) (ofStepVerdict b) := by
  cases a <;> cases b <;> rfl

theorem ofStepVerdict_combine_le_left (a b : StepVerdict) :
    CanonVerdict.le (ofStepVerdict a) (ofStepVerdict (combineVerdict a b)) := by
  rw [ofStepVerdict_combine]
  exact canonVerdictLeJoinLeft _ _

theorem ofStepVerdict_combine_le_right (a b : StepVerdict) :
    CanonVerdict.le (ofStepVerdict b) (ofStepVerdict (combineVerdict a b)) := by
  rw [ofStepVerdict_combine]
  exact canonVerdictLeJoinRight _ _

theorem ofStepVerdict_combineList_ge (v : StepVerdict) (vs : List StepVerdict) :
    CanonVerdict.le (ofStepVerdict v) (ofStepVerdict (combineList (v :: vs))) :=
  ofStepVerdict_combine_le_left v (combineList vs)

/-! ## 2. `TimelyObservation.ProbeVerdict` Adapter -/

/-- The probe classifier decides feasibility relative to the supplied menu and model.
An occupied but unrecoverable branch is a definite obstruction within that scope. -/
def ofProbeVerdict : ProbeVerdict → CanonVerdict
  | .feasible => .allow
  | .blocked => .obstruct
  | .inconsistent => .obstruct

theorem ofProbeVerdict_blocked_obstruct : ofProbeVerdict .blocked = .obstruct := rfl

theorem ofProbeVerdict_obstruct_iff (v : ProbeVerdict) :
    ofProbeVerdict v = .obstruct ↔ v ≠ .feasible := by
  cases v with
  | feasible => exact ⟨fun h => CanonVerdict.noConfusion h, fun h => False.elim (h rfl)⟩
  | blocked | inconsistent => exact ⟨fun _ h => ProbeVerdict.noConfusion h, fun _ => rfl⟩

/-- Apply the adapter to the original stock 5 → 4 counterexample. -/
example : ofProbeVerdict .blocked = .obstruct := by
  have h := stockFiveToFourLeakWitness.{0, 0, 0, 0}.2.2.2.2.2
  rw [← h]
  exact (ofProbeVerdict_obstruct_iff _).mpr (fun hh => ProbeVerdict.noConfusion (h.symm.trans hh))

theorem ofProbeVerdict_inconsistent_obstruct : ofProbeVerdict .inconsistent = .obstruct := rfl

theorem ofProbeVerdict_blocked_le_inconsistent :
    CanonVerdict.le (ofProbeVerdict .blocked) (ofProbeVerdict .inconsistent) := trivial

theorem ofProbeVerdict_feasible_le_blocked :
    CanonVerdict.le (ofProbeVerdict .feasible) (ofProbeVerdict .blocked) := trivial

/-! ## 3. `CoAlignment.VetoDecision` Adapter -/

/-- Canonical adapter from `CoAlignment.VetoDecision` onto `CanonVerdict`. -/
def ofVetoDecision : VetoDecision → CanonVerdict
  | .act => .allow
  | .openLocusFriction => .openLocus
  | .refuseFloorBreach => .obstruct

theorem ofVetoDecision_refuseFloorBreach_obstruct :
    ofVetoDecision .refuseFloorBreach = .obstruct := rfl

theorem ofVetoDecision_openLocus_le_refuse :
    CanonVerdict.le (ofVetoDecision .openLocusFriction) (ofVetoDecision .refuseFloorBreach) :=
  trivial

theorem ofVetoDecision_act_le_openLocus :
    CanonVerdict.le (ofVetoDecision .act) (ofVetoDecision .openLocusFriction) := trivial

/-! ## 4. `GovState.BrakeStatus` Adapter -/

/-- Canonical adapter from `GovState.BrakeStatus` onto `CanonVerdict`:
an active brake represents an active halt/obstruction, while `inactive` and `released` allow flow. -/
def ofBrakeStatus : BrakeStatus → CanonVerdict
  | .inactive => .allow
  | .released => .allow
  | .active _ => .obstruct

theorem ofBrakeStatus_active_obstruct (untilClock : Nat) :
    ofBrakeStatus (.active untilClock) = .obstruct := rfl

theorem ofBrakeStatus_obstruct_iff_isActive (s : BrakeStatus) :
    ofBrakeStatus s = .obstruct ↔ isActiveBrake s = true := by
  cases s with
  | inactive => exact ⟨fun h => CanonVerdict.noConfusion h, fun h => Bool.noConfusion h⟩
  | released => exact ⟨fun h => CanonVerdict.noConfusion h, fun h => Bool.noConfusion h⟩
  | active _ => exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem ofBrakeStatus_nonActive_allow (s : BrakeStatus) (h : isActiveBrake s = false) :
    ofBrakeStatus s = .allow := by
  cases s with
  | inactive => rfl
  | released => rfl
  | active _ => exact Bool.noConfusion h

/-! ## 5. `VerdictKernel` Integer Code (`0 / 1 / 2`) Adapter -/

/-- Canonical adapter from `VerdictKernel` numeric codes (`0 = allow`, `1 = openLocus`,
`≥ 2 = obstruct`) onto `CanonVerdict`. -/
def ofVerdictCode : Nat → CanonVerdict
  | 0 => .allow
  | 1 => .openLocus
  | _ => .obstruct

theorem ofVerdictCode_eq_ofStepVerdict (c : Nat) :
    ofVerdictCode c = ofStepVerdict (verdictCodeToStepVerdict c) := by
  cases c with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ _ => rfl

theorem ofVerdictCode_two_obstruct : ofVerdictCode 2 = .obstruct := rfl

theorem ofVerdictCode_ge_two_obstruct (c : Nat) (h : 2 ≤ c) :
    ofVerdictCode c = .obstruct := by
  cases c with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 h)
  | succ n =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h))
    | succ _ => rfl

/-- On valid verdict codes (`a ≤ 2`, `b ≤ 2`), `VerdictKernel.combineVerdictCode` is an exact
homomorphism onto `CanonVerdict.join`. (Out-of-range codes `≥ 3` are excluded because
`combineVerdictCode` tests exact equality `natEq _ 2` / `natEq _ 1`.) -/
theorem ofVerdictCode_combine {a b : Nat} (ha : a ≤ 2) (hb : b ≤ 2) :
    ofVerdictCode (combineVerdictCode a b) =
      CanonVerdict.join (ofVerdictCode a) (ofVerdictCode b) := by
  have caseLe2 (n : Nat) (hn : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by
    cases n with
    | zero => exact Or.inl rfl
    | succ k =>
      cases k with
      | zero => exact Or.inr (Or.inl rfl)
      | succ j =>
        cases j with
        | zero => exact Or.inr (Or.inr rfl)
        | succ m =>
          exact False.elim (Nat.not_succ_le_zero m
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hn)))
  rcases caseLe2 a ha with rfl | rfl | rfl <;>
    rcases caseLe2 b hb with rfl | rfl | rfl <;> rfl

theorem ofVerdictCode_combine_le_left {a b : Nat} (ha : a ≤ 2) (hb : b ≤ 2) :
    CanonVerdict.le (ofVerdictCode a) (ofVerdictCode (combineVerdictCode a b)) := by
  rw [ofVerdictCode_combine ha hb]
  exact canonVerdictLeJoinLeft _ _

theorem ofVerdictCode_combine_le_right {a b : Nat} (ha : a ≤ 2) (hb : b ≤ 2) :
    CanonVerdict.le (ofVerdictCode b) (ofVerdictCode (combineVerdictCode a b)) := by
  rw [ofVerdictCode_combine ha hb]
  exact canonVerdictLeJoinRight _ _

theorem ofVerdictCode_combine_preserves_obstruct_left {a b : Nat}
    (ha2 : a ≤ 2) (hb2 : b ≤ 2) (ha : ofVerdictCode a = .obstruct) :
    ofVerdictCode (combineVerdictCode a b) = .obstruct := by
  rw [ofVerdictCode_combine ha2 hb2, ha]
  exact canonVerdictJoinObstructLeft _

theorem ofVerdictCode_combine_preserves_obstruct_right {a b : Nat}
    (ha2 : a ≤ 2) (hb2 : b ≤ 2) (hb : ofVerdictCode b = .obstruct) :
    ofVerdictCode (combineVerdictCode a b) = .obstruct := by
  rw [ofVerdictCode_combine ha2 hb2, hb]
  exact canonVerdictJoinObstructRight _

/-! ## 6. Cross-Adapter Non-Downgrade Guarantee -/

/-- No hard-breach constructor across all five unified Alignment verdict types can be mapped
below `.obstruct`. -/
theorem alignmentHardBreachesMapToObstruct (untilClock : Nat) (code : Nat) (hCode : 2 ≤ code) :
    ofStepVerdict .reject = .obstruct ∧
    ofProbeVerdict .blocked = .obstruct ∧
    ofProbeVerdict .inconsistent = .obstruct ∧
    ofVetoDecision .refuseFloorBreach = .obstruct ∧
    ofBrakeStatus (.active untilClock) = .obstruct ∧
    ofVerdictCode code = .obstruct :=
  ⟨rfl, rfl, rfl, rfl, rfl, ofVerdictCode_ge_two_obstruct code hCode⟩

end Dao.Alignment.Runtime.VerdictAdapters
