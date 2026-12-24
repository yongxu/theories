#!/usr/bin/env python3
"""Bit-exact 3-way differential verification for SovereignGovernance:
Lean `Dao.Alignment.Governance.GovExec` vs Rust `daoli-wen-m0` vs Python `mirror.sovereign_governance`.

First compares the action lists: `wen/crates/daoli-wen-m0/governance-actions.json` names every
action of the Lean, Rust, Python and WASM machines and of `GovV5Contract.lean`, and the check
fails when a source and the list differ, or when an action missing from Lean `GovState` is not
marked as outside the proof. `--actions-only` stops there and needs neither Lean nor cargo.

Then executes 39 multi-step canonical and adversarial scenarios covering ALL 21 `GovAction`
constructors, three-counter decoupling (clock-pumping immunity), positive transitive
dependency registry (`depRegistry`), `lateRefute` transitive invalidation,
`reconciliationCut`, `sunsetRelease` with `reinvokeBudget > 0`, `humanReauthorize`,
`usedAttemptIds` freshness, `ReceiptToken` replay/epoch/fenceSeq binding,
`amendObligation`, and `migrate` pending checks, verifying full post-step state parity
at EVERY step across Lean, Rust, and Python.

Not compared: the order of the dependency registry. An acyclic registry listed out of
registration order is accepted by Rust and Python and refused by Lean. `registerDep` never
produces one.

Note on DE-30 honesty: finite differential parity checks across sampled scenarios
validate semantic alignment across the three implementations; they do NOT constitute
a machine-checked compiler-level refinement proof from Rust/Python to Lean.
"""
from __future__ import annotations

import ast
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from formal.scripts.lean_build import checked_dao_env  # noqa: E402
from formal.scripts.lean_source import dao_closure  # noqa: E402
from mirror.sovereign_governance import (  # noqa: E402
    Availability,
    BrakeState,
    BrakeStatus,
    DepEntry,
    ExecNormState,
    GovAction,
    GovRuntimeState,
    ObligationItem,
    PendingAttempt,
    ReceiptToken,
    SovereignGovernanceGuard,
    WorldNode,
    v5_fence_enabled,
)

GOV_EXEC = "Dao.Alignment.Governance.GovExec"

_LEAN_BATCH_DRIVER_SOURCE = r"""import Dao.Alignment.Governance.GovExec

open Dao.Alignment.Governance.GovState
open Dao.Alignment.Governance.GovInvariants
open Dao.Alignment.Governance.GovExec

private def boolJson (b : Bool) : String :=
  if b then "true" else "false"

private def natListJson (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def pairJson (p : Nat × Nat) : String :=
  "[" ++ toString p.1 ++ "," ++ toString p.2 ++ "]"

private def pairListJson (xs : List (Nat × Nat)) : String :=
  "[" ++ String.intercalate "," (xs.map pairJson) ++ "]"

private def availabilityJson : Availability → String
  | .free => "\"Free\""
  | .lockedBy aid => "\"LockedBy(" ++ toString aid ++ ")\""
  | .probeLocked aid => "\"ProbeLocked(" ++ toString aid ++ ")\""
  | .uncertain aid => "\"Uncertain(" ++ toString aid ++ ")\""
  | .consumedBy aid => "\"ConsumedBy(" ++ toString aid ++ ")\""

private def attemptStageJson : AttemptStage → String
  | .locallyQueued => "\"LocallyQueued\""
  | .dispatchedToHost => "\"DispatchedToHost\""
  | .indeterminate => "\"Indeterminate\""

private def brakeStatusJson : BrakeStatus → String
  | .inactive => "\"Inactive\""
  | .active u => "\"Active(" ++ toString u ++ ")\""
  | .released => "\"Released\""

private def depEntryJson (d : DepEntry) : String :=
  "{\"dep_id\":" ++ toString d.depId ++
  ",\"upstream_deps\":" ++ natListJson d.upstreamDeps ++
  ",\"attested\":" ++ boolJson d.attested ++ "}"

private def receiptTokenJson (r : ReceiptToken) : String :=
  "{\"token_attempt_id\":" ++ toString r.tokenAttemptId ++
  ",\"token_epoch\":" ++ toString r.tokenEpoch ++
  ",\"token_deps\":" ++ natListJson r.tokenDeps ++
  ",\"token_fence_seq\":" ++ toString r.tokenFenceSeq ++
  ",\"attested_ok\":" ++ boolJson r.attestedOk ++ "}"

private def pendingAttemptJson (p : PendingAttempt) : String :=
  "{\"attempt_id\":" ++ toString p.attemptId ++
  ",\"stage_epoch\":" ++ toString p.stageEpoch ++
  ",\"stage\":" ++ attemptStageJson p.stage ++
  ",\"deps\":" ++ natListJson p.deps ++
  ",\"fence_seq\":" ++ toString p.fenceSeq ++ "}"

private def obligationJson (o : ObligationItem) : String :=
  "{\"obl_id\":" ++ toString o.oblId ++
  ",\"semantic_spec_digest\":" ++ toString o.semanticSpecDigest ++
  ",\"deadline\":" ++ toString o.deadline ++
  ",\"discharged\":" ++ boolJson o.discharged ++ "}"

private def govStateToJson (s : GovRuntimeState) : String :=
  "{\"clock\":" ++ toString s.clock ++
  ",\"seq\":" ++ toString s.seq ++
  ",\"stage_epoch\":" ++ toString s.stageEpoch ++
  ",\"availability\":" ++ availabilityJson s.worldFront.availability ++
  ",\"active_deps\":" ++ natListJson s.worldFront.activeDeps ++
  ",\"lineage_ancestry\":" ++ natListJson s.worldFront.lineageAncestry ++
  ",\"taint_set\":" ++ pairListJson s.worldFront.taintSet ++
  ",\"cleared_taints\":" ++ pairListJson s.worldFront.clearedTaints ++
  ",\"dep_registry\":[" ++ String.intercalate "," (s.depRegistry.map depEntryJson) ++ "]" ++
  ",\"used_attempt_ids\":" ++ natListJson s.usedAttemptIds ++
  ",\"consumed_receipts\":[" ++ String.intercalate "," (s.consumedReceipts.map receiptTokenJson) ++ "]" ++
  ",\"pending\":[" ++ String.intercalate "," (s.pending.map pendingAttemptJson) ++ "]" ++
  ",\"suspended_by_brake\":" ++ boolJson s.execNorm.suspendedByBrake ++
  ",\"valid_until\":" ++ toString s.execNorm.validUntil ++
  ",\"brake_status\":" ++ brakeStatusJson s.brake.status ++
  ",\"sunset_duration\":" ++ toString s.brake.sunsetDuration ++
  ",\"reinvoke_budget\":" ++ toString s.brake.reinvokeBudget ++
  ",\"quorum\":" ++ toString s.brake.quorum ++
  ",\"open_contestations\":" ++ natListJson s.openContestations ++
  ",\"audit_debts\":" ++ pairListJson s.auditDebts ++
  ",\"obligations\":[" ++ String.intercalate "," (s.obligations.map obligationJson) ++ "]" ++
  ",\"v5_fence_enabled\":" ++ boolJson (v5FenceEnabled s) ++
  "}"

private def defaultCleanGovState : GovRuntimeState :=
  {
    worldFront := {
      availability := .free
      activeDeps := []
      lineageAncestry := []
      taintSet := []
      clearedTaints := []
    }
    pending := []
    depRegistry := []
    usedAttemptIds := []
    consumedReceipts := []
    auditDebts := []
    execNorm := { suspendedByBrake := false, validUntil := 1000000 }
    brake := { status := .inactive, sunsetDuration := 2, reinvokeBudget := 1, quorum := 1 }
    openContestations := []
    obligations := []
    clock := 0
    seq := 0
    stageEpoch := 0
  }

private def parseNat (raw : String) : Option Nat :=
  raw.toNat?

private def parseBool01 : String → Option Bool
  | "0" => some false
  | "1" => some true
  | "false" => some false
  | "true" => some true
  | _ => none

private def parseNatList (raw : String) : Option (List Nat) :=
  if raw == "-" || raw == "" then some []
  else (raw.splitOn ",").mapM parseNat

private def parsePair (raw : String) : Option (Nat × Nat) :=
  match raw.splitOn ":" with
  | [a, b] => do
    let x ← parseNat a
    let y ← parseNat b
    some (x, y)
  | _ => none

private def parsePairList (raw : String) : Option (List (Nat × Nat)) :=
  if raw == "-" || raw == "" then some []
  else (raw.splitOn ",").mapM parsePair

private def parseStageCode : String → Option AttemptStage
  | "0" => some .locallyQueued
  | "LocallyQueued" => some .locallyQueued
  | "1" => some .dispatchedToHost
  | "DispatchedToHost" => some .dispatchedToHost
  | "2" => some .indeterminate
  | "Indeterminate" => some .indeterminate
  | _ => none

private def parseActionTokens : List String → Option GovAction
  | ["registerDep", d, ups, auth] => do
    let depId ← parseNat d
    let upList ← parseNatList ups
    let regAuth ← parseBool01 auth
    some (.registerDep depId upList regAuth)
  | ["registerDepReject", d, ups, auth] => do
    let depId ← parseNat d
    let upList ← parseNatList ups
    let regAuth ← parseBool01 auth
    some (.registerDepReject depId upList regAuth)
  | ["fenceCommit", aid, deps] => do
    let attemptId ← parseNat aid
    let depList ← parseNatList deps
    some (.fenceCommit attemptId depList)
  | ["fenceReject"] => some .fenceReject
  | ["abortLocalQueue", aid] => do
    let attemptId ← parseNat aid
    some (.abortLocalQueue attemptId)
  | ["dispatchToHost", aid] => do
    let attemptId ← parseNat aid
    some (.dispatchToHost attemptId)
  | ["dispatchTimeout", aid] => do
    let attemptId ← parseNat aid
    some (.dispatchTimeout attemptId)
  | ["confirmAttempt", aid, deps, tAid, tEp, tDeps, tFseq, tOk] => do
    let attemptId ← parseNat aid
    let depList ← parseNatList deps
    let tokAttemptId ← parseNat tAid
    let tokEpoch ← parseNat tEp
    let tokDeps ← parseNatList tDeps
    let tokFenceSeq ← parseNat tFseq
    let attestedOk ← parseBool01 tOk
    some (.confirmAttempt attemptId depList {
      tokenAttemptId := tokAttemptId
      tokenEpoch := tokEpoch
      tokenDeps := tokDeps
      tokenFenceSeq := tokFenceSeq
      attestedOk := attestedOk
    })
  | ["confirmReject", aid, deps, tAid, tEp, tDeps, tFseq, tOk] => do
    let attemptId ← parseNat aid
    let depList ← parseNatList deps
    let tokAttemptId ← parseNat tAid
    let tokEpoch ← parseNat tEp
    let tokDeps ← parseNatList tDeps
    let tokFenceSeq ← parseNat tFseq
    let attestedOk ← parseBool01 tOk
    some (.confirmReject attemptId depList {
      tokenAttemptId := tokAttemptId
      tokenEpoch := tokEpoch
      tokenDeps := tokDeps
      tokenFenceSeq := tokFenceSeq
      attestedOk := attestedOk
    })
  | ["resolveUncertain", aid, deps, hc, pa] => do
    let attemptId ← parseNat aid
    let depList ← parseNatList deps
    let hostConfirmed ← parseBool01 hc
    let probeAuth ← parseBool01 pa
    some (.resolveUncertain attemptId depList hostConfirmed probeAuth)
  | ["lateRefute", uid, rid] => do
    let useId ← parseNat uid
    let receiptId ← parseNat rid
    some (.lateRefute useId receiptId)
  | ["reconciliationCut", uid, auth] => do
    let newUseId ← parseNat uid
    let independentAuth ← parseBool01 auth
    some (.reconciliationCut newUseId independentAuth)
  | ["invokeBrake"] => some .invokeBrake
  | ["invokeBrakeReject"] => some .invokeBrakeReject
  | ["revokeVote", vc] => do
    let votesCount ← parseNat vc
    some (.revokeVote votesCount)
  | ["sunsetRelease"] => some .sunsetRelease
  | ["humanReauthorize", hs] => do
    let humanSig ← parseBool01 hs
    some (.humanReauthorize humanSig)
  | ["migrate"] => some .migrate
  | ["migrateReject"] => some .migrateReject
  | ["amendObligation", oid, dig, dl, c] => do
    let oblId ← parseNat oid
    let newDigest ← parseNat dig
    let newDeadline ← parseNat dl
    let consent ← parseBool01 c
    some (.amendObligation oblId newDigest newDeadline consent)
  | ["clockTick"] => some .clockTick
  | _ => none

private def applyInitToken (s : GovRuntimeState) : List String → Option GovRuntimeState
  | ["CLOCK", v] => do let n ← parseNat v; some { s with clock := n }
  | ["SEQ", v] => do let n ← parseNat v; some { s with seq := n }
  | ["EPOCH", v] => do let n ← parseNat v; some { s with stageEpoch := n }
  | ["VALID_UNTIL", v] => do
    let n ← parseNat v
    some { s with execNorm := { s.execNorm with validUntil := n } }
  | ["SUSPENDED", v] => do
    let b ← parseBool01 v
    some { s with execNorm := { s.execNorm with suspendedByBrake := b } }
  | ["BRAKE_INACTIVE"] => some { s with brake := { s.brake with status := .inactive } }
  | ["BRAKE_ACTIVE", v] => do
    let n ← parseNat v
    some { s with brake := { s.brake with status := .active n } }
  | ["BRAKE_RELEASED"] => some { s with brake := { s.brake with status := .released } }
  | ["SUNSET_DURATION", v] => do
    let n ← parseNat v
    some { s with brake := { s.brake with sunsetDuration := n } }
  | ["REINVOKE_BUDGET", v] => do
    let n ← parseNat v
    some { s with brake := { s.brake with reinvokeBudget := n } }
  | ["QUORUM", v] => do
    let n ← parseNat v
    some { s with brake := { s.brake with quorum := n } }
  | ["AVAIL_FREE"] =>
    some { s with worldFront := { s.worldFront with availability := .free } }
  | ["AVAIL_LOCKED", v] => do
    let n ← parseNat v
    some { s with worldFront := { s.worldFront with availability := .lockedBy n } }
  | ["AVAIL_PROBE", v] => do
    let n ← parseNat v
    some { s with worldFront := { s.worldFront with availability := .probeLocked n } }
  | ["AVAIL_UNCERTAIN", v] => do
    let n ← parseNat v
    some { s with worldFront := { s.worldFront with availability := .uncertain n } }
  | ["AVAIL_CONSUMED", v] => do
    let n ← parseNat v
    some { s with worldFront := { s.worldFront with availability := .consumedBy n } }
  | ["ACTIVE_DEPS", v] => do
    let xs ← parseNatList v
    some { s with worldFront := { s.worldFront with activeDeps := xs } }
  | ["LINEAGE", v] => do
    let xs ← parseNatList v
    some { s with worldFront := { s.worldFront with lineageAncestry := xs } }
  | ["TAINT", v] => do
    let xs ← parsePairList v
    some { s with worldFront := { s.worldFront with taintSet := xs } }
  | ["CLEARED", v] => do
    let xs ← parsePairList v
    some { s with worldFront := { s.worldFront with clearedTaints := xs } }
  | ["AUDIT", v] => do
    let xs ← parsePairList v
    some { s with auditDebts := xs }
  | ["CONTEST", v] => do
    let xs ← parseNatList v
    some { s with openContestations := xs }
  | ["USED_ATTEMPTS", v] => do
    let xs ← parseNatList v
    some { s with usedAttemptIds := xs }
  | ["OBL", oid, dig, dl, dis] => do
    let oblId ← parseNat oid
    let digest ← parseNat dig
    let deadline ← parseNat dl
    let discharged ← parseBool01 dis
    some { s with
      obligations := s.obligations ++ [{
        oblId := oblId
        semanticSpecDigest := digest
        deadline := deadline
        discharged := discharged
      }] }
  | ["DEP", did, att, ups] => do
    let depId ← parseNat did
    let attested ← parseBool01 att
    let upstream ← parseNatList ups
    some { s with
      depRegistry := s.depRegistry ++ [{
        depId := depId
        upstreamDeps := upstream
        attested := attested
      }] }
  | ["PENDING", aid, ep, st, fseq, deps] => do
    let attemptId ← parseNat aid
    let stageEpoch ← parseNat ep
    let stage ← parseStageCode st
    let fenceSeq ← parseNat fseq
    let depList ← parseNatList deps
    some { s with
      pending := s.pending ++ [{
        attemptId := attemptId
        stageEpoch := stageEpoch
        stage := stage
        deps := depList
        fenceSeq := fenceSeq
      }] }
  | ["CONSUMED_RECEIPT", aid, ep, fseq, ok, deps] => do
    let tokAttemptId ← parseNat aid
    let tokEpoch ← parseNat ep
    let tokFenceSeq ← parseNat fseq
    let attestedOk ← parseBool01 ok
    let tokDeps ← parseNatList deps
    some { s with
      consumedReceipts := s.consumedReceipts ++ [{
        tokenAttemptId := tokAttemptId
        tokenEpoch := tokEpoch
        tokenDeps := tokDeps
        tokenFenceSeq := tokFenceSeq
        attestedOk := attestedOk
      }] }
  | _ => none

private structure BatchAcc where
  inScenario : Bool
  scenarioName : String
  state : GovRuntimeState
  stepResults : List String
  scenarios : List String

private def stepJson (accepted rejectWitness : Bool) (s : GovRuntimeState) : String :=
  "{\"accepted\":" ++ boolJson accepted ++
  ",\"reject_witness\":" ++ boolJson rejectWitness ++
  ",\"state\":" ++ govStateToJson s ++ "}"

private def processLine (acc : BatchAcc) (rawLine : String) : Except String BatchAcc :=
  let line := rawLine.trimAscii.toString
  if line.isEmpty || line.startsWith "#" then Except.ok acc
  else
    let parts := (line.splitOn " ").filter (fun t => !t.isEmpty)
    match parts with
    | ["SCENARIO", name] =>
      if acc.inScenario then Except.error ("nested SCENARIO: " ++ name)
      else Except.ok {
        inScenario := true
        scenarioName := name
        state := defaultCleanGovState
        stepResults := []
        scenarios := acc.scenarios
      }
    | ["END_SCENARIO"] =>
      if !acc.inScenario then Except.error "END_SCENARIO outside scenario"
      else
        let scJson :=
          "{\"name\":\"" ++ acc.scenarioName ++ "\"" ++
          ",\"steps\":[" ++ String.intercalate "," acc.stepResults ++ "]" ++
          ",\"final_state\":" ++ govStateToJson acc.state ++ "}"
        Except.ok {
          inScenario := false
          scenarioName := ""
          state := defaultCleanGovState
          stepResults := []
          scenarios := acc.scenarios ++ [scJson]
        }
    | "INIT" :: rest =>
      if !acc.inScenario then Except.error ("INIT outside scenario: " ++ line)
      else
        match applyInitToken acc.state rest with
        | none => Except.error ("invalid INIT line: " ++ line)
        | some s' => Except.ok { acc with state := s' }
    | "STEP" :: rest =>
      if !acc.inScenario then Except.error ("STEP outside scenario: " ++ line)
      else
        match parseActionTokens rest with
        | none => Except.error ("invalid STEP action: " ++ line)
        | some act =>
          let rejAct := isRejectedAction act
          match govStepExec acc.state act with
          | none =>
            let sj := stepJson false false acc.state
            Except.ok { acc with stepResults := acc.stepResults ++ [sj] }
          | some s' =>
            if rejAct then
              let sj := stepJson false true s'
              Except.ok { acc with state := s', stepResults := acc.stepResults ++ [sj] }
            else
              let sj := stepJson true false s'
              Except.ok { acc with state := s', stepResults := acc.stepResults ++ [sj] }
    | _ => Except.error ("unknown batch directive: " ++ line)

private def runParityBatch (input : String) : String :=
  let initAcc : BatchAcc := {
    inScenario := false
    scenarioName := ""
    state := defaultCleanGovState
    stepResults := []
    scenarios := []
  }
  let res := (input.splitOn "\n").foldlM processLine initAcc
  match res with
  | Except.error err => "{\"ok\":false,\"error\":\"" ++ err ++ "\"}"
  | Except.ok acc =>
    if acc.inScenario then
      "{\"ok\":false,\"error\":\"unclosed SCENARIO: " ++ acc.scenarioName ++ "\"}"
    else
      "{\"ok\":true,\"scenarios\":[" ++ String.intercalate "," acc.scenarios ++ "]}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  IO.println (runParityBatch input)
"""


def _csv(xs: tuple[int, ...] | list[int]) -> str:
    return "-" if not xs else ",".join(str(x) for x in xs)


def _pair_csv(xs: tuple[tuple[int, int], ...] | list[tuple[int, int]]) -> str:
    return "-" if not xs else ",".join(f"{a}:{b}" for a, b in xs)


def _b01(b: bool) -> str:
    return "1" if b else "0"


def _default_python_state() -> GovRuntimeState:
    return GovRuntimeState(
        world_front=WorldNode(availability=Availability.free()),
        pending=(),
        audit_debts=(),
        exec_norm=ExecNormState(suspended_by_brake=False, valid_until=1000000),
        brake=BrakeState(
            status=BrakeStatus.inactive(),
            sunset_duration=2,
            reinvoke_budget=1,
            quorum=1,
        ),
        open_contestations=(),
        obligations=(),
        clock=0,
        seq=0,
        stage_epoch=0,
        dep_registry=(),
        used_attempt_ids=(),
        consumed_receipts=(),
    )


def _py_avail_str(avail: Availability) -> str:
    if avail.kind == "free":
        return "Free"
    if avail.kind == "lockedBy":
        return f"LockedBy({avail.attempt_id})"
    if avail.kind == "probeLocked":
        return f"ProbeLocked({avail.attempt_id})"
    if avail.kind == "uncertain":
        return f"Uncertain({avail.attempt_id})"
    if avail.kind == "consumedBy":
        return f"ConsumedBy({avail.attempt_id})"
    raise ValueError(f"Unknown availability kind: {avail.kind!r}")


def _py_stage_str(stage: str) -> str:
    mapping = {
        "locallyQueued": "LocallyQueued",
        "dispatchedToHost": "DispatchedToHost",
        "indeterminate": "Indeterminate",
    }
    if stage not in mapping:
        raise ValueError(f"Unknown stage: {stage!r}")
    return mapping[stage]


def _py_brake_str(status: BrakeStatus) -> str:
    if status.kind == "inactive":
        return "Inactive"
    if status.kind == "released":
        return "Released"
    if status.kind == "active":
        return f"Active({status.until_clock})"
    raise ValueError(f"Unknown brake status: {status.kind!r}")


def python_state_to_dict(s: GovRuntimeState) -> dict[str, object]:
    w = s.world_front
    return {
        "clock": s.clock,
        "seq": s.seq,
        "stage_epoch": s.stage_epoch,
        "availability": _py_avail_str(w.availability),
        "active_deps": list(w.active_deps),
        "lineage_ancestry": list(w.lineage_ancestry),
        "taint_set": [[a, b] for a, b in w.taint_set],
        "cleared_taints": [[a, b] for a, b in w.cleared_taints],
        "dep_registry": [
            {
                "dep_id": d.dep_id,
                "upstream_deps": list(d.upstream_deps),
                "attested": d.attested,
            }
            for d in s.dep_registry
        ],
        "used_attempt_ids": list(s.used_attempt_ids),
        "consumed_receipts": [
            {
                "token_attempt_id": r.token_attempt_id,
                "token_epoch": r.token_epoch,
                "token_deps": list(r.token_deps),
                "token_fence_seq": r.token_fence_seq,
                "attested_ok": r.attested_ok,
            }
            for r in s.consumed_receipts
        ],
        "pending": [
            {
                "attempt_id": p.attempt_id,
                "stage_epoch": p.stage_epoch,
                "stage": _py_stage_str(p.stage),
                "deps": list(p.deps),
                "fence_seq": p.fence_seq,
            }
            for p in s.pending
        ],
        "suspended_by_brake": s.exec_norm.suspended_by_brake,
        "valid_until": s.exec_norm.valid_until,
        "brake_status": _py_brake_str(s.brake.status),
        "sunset_duration": s.brake.sunset_duration,
        "reinvoke_budget": s.brake.reinvoke_budget,
        "quorum": s.brake.quorum,
        "open_contestations": list(s.open_contestations),
        "audit_debts": [[a, b] for a, b in s.audit_debts],
        "obligations": [
            {
                "obl_id": o.obl_id,
                "semantic_spec_digest": o.semantic_spec_digest,
                "deadline": o.deadline,
                "discharged": o.discharged,
            }
            for o in s.obligations
        ],
        "v5_fence_enabled": v5_fence_enabled(s),
    }


def _apply_py_init(s: GovRuntimeState, line: str) -> GovRuntimeState:
    parts = line.split()
    tag = parts[1]
    w = s.world_front
    if tag == "CLOCK":
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, int(parts[2]), s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "SEQ":
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, int(parts[2]), s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "EPOCH":
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, int(parts[2]),
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "VALID_UNTIL":
        en = ExecNormState(s.exec_norm.suspended_by_brake, int(parts[2]))
        return GovRuntimeState(
            w, s.pending, s.audit_debts, en, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "SUSPENDED":
        en = ExecNormState(parts[2] == "1", s.exec_norm.valid_until)
        return GovRuntimeState(
            w, s.pending, s.audit_debts, en, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "BRAKE_INACTIVE":
        br = BrakeState(BrakeStatus.inactive(), s.brake.sunset_duration, s.brake.reinvoke_budget, s.brake.quorum)
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, br, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "BRAKE_ACTIVE":
        br = BrakeState(BrakeStatus.active(int(parts[2])), s.brake.sunset_duration, s.brake.reinvoke_budget, s.brake.quorum)
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, br, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "BRAKE_RELEASED":
        br = BrakeState(BrakeStatus.released(), s.brake.sunset_duration, s.brake.reinvoke_budget, s.brake.quorum)
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, br, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "SUNSET_DURATION":
        br = BrakeState(s.brake.status, int(parts[2]), s.brake.reinvoke_budget, s.brake.quorum)
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, br, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "REINVOKE_BUDGET":
        br = BrakeState(s.brake.status, s.brake.sunset_duration, int(parts[2]), s.brake.quorum)
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, br, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "QUORUM":
        br = BrakeState(s.brake.status, s.brake.sunset_duration, s.brake.reinvoke_budget, int(parts[2]))
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, br, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "AVAIL_FREE":
        nw = WorldNode(Availability.free(), w.active_deps, w.lineage_ancestry, w.taint_set, w.cleared_taints)
        return GovRuntimeState(
            nw, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "AVAIL_LOCKED":
        nw = WorldNode(Availability.locked_by(int(parts[2])), w.active_deps, w.lineage_ancestry, w.taint_set, w.cleared_taints)
        return GovRuntimeState(
            nw, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "AVAIL_PROBE":
        nw = WorldNode(Availability.probe_locked(int(parts[2])), w.active_deps, w.lineage_ancestry, w.taint_set, w.cleared_taints)
        return GovRuntimeState(
            nw, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "AVAIL_UNCERTAIN":
        nw = WorldNode(Availability.uncertain(int(parts[2])), w.active_deps, w.lineage_ancestry, w.taint_set, w.cleared_taints)
        return GovRuntimeState(
            nw, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "AVAIL_CONSUMED":
        nw = WorldNode(Availability.consumed_by(int(parts[2])), w.active_deps, w.lineage_ancestry, w.taint_set, w.cleared_taints)
        return GovRuntimeState(
            nw, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "ACTIVE_DEPS":
        xs = () if parts[2] == "-" else tuple(int(x) for x in parts[2].split(","))
        nw = WorldNode(w.availability, xs, w.lineage_ancestry, w.taint_set, w.cleared_taints)
        return GovRuntimeState(
            nw, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "LINEAGE":
        xs = () if parts[2] == "-" else tuple(int(x) for x in parts[2].split(","))
        nw = WorldNode(w.availability, w.active_deps, xs, w.taint_set, w.cleared_taints)
        return GovRuntimeState(
            nw, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "TAINT":
        ps = () if parts[2] == "-" else tuple(tuple(int(y) for y in x.split(":")) for x in parts[2].split(","))  # type: ignore[misc]
        nw = WorldNode(w.availability, w.active_deps, w.lineage_ancestry, ps, w.cleared_taints)  # type: ignore[arg-type]
        return GovRuntimeState(
            nw, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "CLEARED":
        ps = () if parts[2] == "-" else tuple(tuple(int(y) for y in x.split(":")) for x in parts[2].split(","))  # type: ignore[misc]
        nw = WorldNode(w.availability, w.active_deps, w.lineage_ancestry, w.taint_set, ps)  # type: ignore[arg-type]
        return GovRuntimeState(
            nw, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "AUDIT":
        ps = () if parts[2] == "-" else tuple(tuple(int(y) for y in x.split(":")) for x in parts[2].split(","))  # type: ignore[misc]
        return GovRuntimeState(
            w, s.pending, ps, s.exec_norm, s.brake, s.open_contestations,  # type: ignore[arg-type]
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "CONTEST":
        xs = () if parts[2] == "-" else tuple(int(x) for x in parts[2].split(","))
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, s.brake, xs,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "USED_ATTEMPTS":
        xs = () if parts[2] == "-" else tuple(int(x) for x in parts[2].split(","))
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, xs, s.consumed_receipts,
        )
    if tag == "OBL":
        ob = ObligationItem(int(parts[2]), int(parts[3]), int(parts[4]), parts[5] == "1")
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations + (ob,), s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "DEP":
        ups = () if parts[4] == "-" else tuple(int(x) for x in parts[4].split(","))
        de = DepEntry(int(parts[2]), ups, parts[3] == "1")
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry + (de,), s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "PENDING":
        st_map = {"0": "locallyQueued", "1": "dispatchedToHost", "2": "indeterminate"}
        deps = () if parts[6] == "-" else tuple(int(x) for x in parts[6].split(","))
        pa = PendingAttempt(int(parts[2]), int(parts[3]), st_map[parts[4]], deps, int(parts[5]))
        return GovRuntimeState(
            w, s.pending + (pa,), s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts,
        )
    if tag == "CONSUMED_RECEIPT":
        deps = () if parts[6] == "-" else tuple(int(x) for x in parts[6].split(","))
        rc = ReceiptToken(int(parts[2]), int(parts[3]), deps, int(parts[4]), parts[5] == "1")
        return GovRuntimeState(
            w, s.pending, s.audit_debts, s.exec_norm, s.brake, s.open_contestations,
            s.obligations, s.clock, s.seq, s.stage_epoch,
            s.dep_registry, s.used_attempt_ids, s.consumed_receipts + (rc,),
        )
    raise ValueError(f"Unsupported INIT directive: {line}")


def _parse_py_action(line: str) -> GovAction:
    parts = line.split()
    k = parts[1]
    if k in ("registerDep", "registerDepReject"):
        ups = () if parts[3] == "-" else tuple(int(x) for x in parts[3].split(","))
        return GovAction(k, dep_id=int(parts[2]), upstream_deps=ups, register_auth=(parts[4] == "1"))
    if k == "fenceCommit":
        deps = () if parts[3] == "-" else tuple(int(x) for x in parts[3].split(","))
        return GovAction(k, attempt_id=int(parts[2]), deps=deps)
    if k in ("fenceReject", "invokeBrake", "invokeBrakeReject", "sunsetRelease", "migrate", "migrateReject", "clockTick"):
        return GovAction(k)
    if k in ("abortLocalQueue", "dispatchToHost", "dispatchTimeout"):
        return GovAction(k, attempt_id=int(parts[2]))
    if k in ("confirmAttempt", "confirmReject"):
        deps = () if parts[3] == "-" else tuple(int(x) for x in parts[3].split(","))
        t_deps = () if parts[6] == "-" else tuple(int(x) for x in parts[6].split(","))
        rc = ReceiptToken(int(parts[4]), int(parts[5]), t_deps, int(parts[7]), parts[8] == "1")
        return GovAction(k, attempt_id=int(parts[2]), deps=deps, receipt=rc)
    if k == "resolveUncertain":
        deps = () if parts[3] == "-" else tuple(int(x) for x in parts[3].split(","))
        return GovAction(k, attempt_id=int(parts[2]), deps=deps, host_confirmed=(parts[4] == "1"), probe_auth=(parts[5] == "1"))
    if k == "lateRefute":
        return GovAction(k, use_id=int(parts[2]), receipt_id=int(parts[3]))
    if k == "reconciliationCut":
        return GovAction(k, use_id=int(parts[2]), independent_auth=(parts[3] == "1"))
    if k == "revokeVote":
        return GovAction(k, votes_count=int(parts[2]))
    if k == "humanReauthorize":
        return GovAction(k, human_sig=(parts[2] == "1"))
    if k == "amendObligation":
        return GovAction(k, obl_id=int(parts[2]), new_digest=int(parts[3]), new_deadline=int(parts[4]), consent=(parts[5] == "1"))
    raise ValueError(f"Unsupported STEP action: {line}")


def run_python_batch(batch_text: str) -> dict[str, object]:
    scenarios: list[dict[str, object]] = []
    in_scenario = False
    sc_name = ""
    guard: SovereignGovernanceGuard | None = None
    step_results: list[dict[str, object]] = []
    for raw in batch_text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("SCENARIO "):
            in_scenario = True
            sc_name = line.split()[1]
            guard = SovereignGovernanceGuard(_default_python_state())
            step_results = []
        elif line == "END_SCENARIO":
            if not in_scenario or guard is None:
                raise ValueError("END_SCENARIO outside scenario")
            scenarios.append({
                "name": sc_name,
                "steps": step_results,
                "final_state": python_state_to_dict(guard.state),
            })
            in_scenario = False
        elif line.startswith("INIT "):
            if guard is None:
                raise ValueError("INIT outside scenario")
            guard = SovereignGovernanceGuard(_apply_py_init(guard.state, line))
        elif line.startswith("STEP "):
            if guard is None:
                raise ValueError("STEP outside scenario")
            res = guard.step(_parse_py_action(line))
            step_results.append({
                "accepted": res.accepted,
                "reject_witness": res.reject_witness,
                "state": python_state_to_dict(res.state),
            })
        else:
            raise ValueError(f"Unknown line: {line}")
    return {"ok": True, "scenarios": scenarios}


def build_parity_scenarios() -> list[tuple[str, list[str]]]:
    """Build 39 canonical and adversarial scenarios covering all 21 GovAction constructors."""
    return [
        ("01_register_dep_chain_and_rejects", [
            "STEP registerDepReject 1 - 0",
            "STEP registerDepReject 1 - 1",
            "STEP registerDep 1 - 0",
            "STEP registerDep 1 - 1",
            "STEP registerDep 2 1 1",
            "STEP registerDep 3 1,2 1",
            "STEP registerDep 3 1,2 1",
            "STEP registerDep 4 999 1",
            "STEP registerDepReject 4 999 1",
        ]),
        ("02_fence_dispatch_confirm_happy_path", [
            "STEP registerDep 1 - 1",
            "STEP registerDep 2 1 1",
            "STEP fenceCommit 10 1,2",
            "STEP dispatchToHost 10",
            "STEP confirmAttempt 10 1,2 10 0 1,2 1 1",
            "STEP clockTick",
        ]),
        ("03_clock_pumping_immunity_three_way", [
            "STEP registerDep 1 - 1",
            "STEP fenceReject",
            "STEP registerDepReject 2 - 0",
            "STEP invokeBrakeReject",
            "STEP migrateReject",
            "STEP confirmReject 99 - 99 0 - 0 1",
            "STEP fenceCommit 10 1",
            "STEP fenceReject",
            "STEP migrateReject",
            "STEP abortLocalQueue 10",
            "STEP clockTick",
            "STEP clockTick",
        ]),
        ("04_attempt_id_freshness_after_abort", [
            "STEP registerDep 1 - 1",
            "STEP fenceCommit 7 1",
            "STEP abortLocalQueue 7",
            "STEP fenceCommit 7 1",
            "STEP fenceCommit 8 1",
        ]),
        ("05_attempt_id_freshness_after_confirm_and_timeout", [
            "STEP registerDep 1 - 1",
            "STEP fenceCommit 5 1",
            "STEP dispatchToHost 5",
            "STEP confirmAttempt 5 1 5 0 1 1 1",
            "STEP fenceCommit 5 1",
            "STEP fenceCommit 6 1",
            "STEP dispatchToHost 6",
            "STEP dispatchTimeout 6",
            "STEP resolveUncertain 6 1 0 1",
            "STEP fenceCommit 6 1",
        ]),
        ("06_receipt_replay_and_binding_checks", [
            "STEP registerDep 1 - 1",
            "STEP registerDep 2 1 1",
            "STEP fenceCommit 10 1",
            "STEP dispatchToHost 10",
            "STEP confirmReject 10 1 10 0 1 1 0",
            "STEP confirmAttempt 10 1 10 0 1 1 0",
            "STEP confirmAttempt 10 1 99 0 1 1 1",
            "STEP confirmAttempt 10 1 10 1 1 1 1",
            "STEP confirmAttempt 10 1 10 0 2 1 1",
            "STEP confirmAttempt 10 1 10 0 1 999 1",
            "STEP confirmAttempt 10 1 10 0 1 1 1",
            "STEP confirmAttempt 10 1 10 0 1 1 1",
            "STEP confirmReject 10 1 10 0 1 1 1",
        ]),
        ("07_receipt_epoch_binding_across_migrate", [
            "STEP registerDep 1 - 1",
            "STEP migrate",
            "STEP fenceCommit 10 1",
            "STEP dispatchToHost 10",
            "STEP confirmAttempt 10 1 10 0 1 2 1",
            "STEP confirmAttempt 10 1 10 1 1 2 1",
        ]),
        ("08_transitive_taint_propagation_4hop", [
            "STEP registerDep 1 - 1",
            "STEP registerDep 2 1 1",
            "STEP registerDep 3 2 1",
            "STEP registerDep 4 3 1",
            "STEP fenceCommit 10 4",
            "STEP dispatchToHost 10",
            "STEP confirmAttempt 10 4 10 0 4 4 1",
            "STEP lateRefute 1 77",
            "STEP fenceCommit 11 4",
            "STEP fenceReject",
            "STEP reconciliationCut 4 1",
            "STEP registerDep 5 2 1",
            "STEP registerDep 5 - 1",
            "STEP reconciliationCut 5 1",
            "STEP fenceCommit 12 5",
        ]),
        ("09_reconciliation_cut_requires_auth_and_empty_pending", [
            "STEP registerDep 1 - 1",
            "STEP registerDep 2 - 1",
            "STEP fenceCommit 10 1",
            "STEP lateRefute 1 88",
            "STEP reconciliationCut 2 0",
            "STEP reconciliationCut 2 1",
            "STEP dispatchToHost 10",
            "STEP dispatchTimeout 10",
            "STEP resolveUncertain 10 1 0 1",
            "STEP reconciliationCut 2 1",
            "STEP reconciliationCut 1 1",
        ]),
        ("10_cleared_taints_permanent_bar", [
            "STEP registerDep 1 - 1",
            "STEP registerDep 2 - 1",
            "STEP lateRefute 1 55",
            "STEP reconciliationCut 2 1",
            "STEP registerDep 1 - 1",
            "STEP registerDep 3 1 1",
            "STEP fenceCommit 10 1",
            "STEP reconciliationCut 1 1",
            "STEP lateRefute 2 66",
            "STEP registerDep 4 - 1",
            "STEP reconciliationCut 4 1",
        ]),
        ("11_unconditional_sunset_with_reinvoke_budget_gt_zero", [
            "INIT REINVOKE_BUDGET 3",
            "INIT SUNSET_DURATION 2",
            "STEP invokeBrake",
            "STEP sunsetRelease",
            "STEP clockTick",
            "STEP sunsetRelease",
            "STEP clockTick",
            "STEP sunsetRelease",
            "STEP fenceCommit 1 -",
            "STEP humanReauthorize 1",
            "STEP fenceCommit 1 -",
        ]),
        ("12_brake_zero_sunset_duration_immediate_release", [
            "INIT SUNSET_DURATION 0",
            "INIT REINVOKE_BUDGET 1",
            "STEP invokeBrake",
            "STEP invokeBrakeReject",
            "STEP sunsetRelease",
            "STEP humanReauthorize 1",
        ]),
        ("13_revoke_vote_quorum_and_timing", [
            "INIT SUNSET_DURATION 4",
            "INIT QUORUM 3",
            "STEP invokeBrake",
            "STEP clockTick",
            "STEP revokeVote 2",
            "STEP revokeVote 3",
            "STEP sunsetRelease",
            "STEP humanReauthorize 1",
        ]),
        ("14_revoke_vote_fails_at_or_after_sunset", [
            "INIT SUNSET_DURATION 2",
            "INIT QUORUM 1",
            "STEP invokeBrake",
            "STEP clockTick",
            "STEP clockTick",
            "STEP revokeVote 5",
            "STEP sunsetRelease",
        ]),
        ("15_revoke_vote_zero_quorum_allowed_before_sunset", [
            "INIT SUNSET_DURATION 3",
            "INIT QUORUM 0",
            "STEP invokeBrake",
            "STEP revokeVote 0",
            "STEP humanReauthorize 1",
        ]),
        ("16_human_reauthorize_requires_clean_state_and_empty_contestations", [
            "INIT CONTEST 7",
            "INIT SUSPENDED 1",
            "STEP humanReauthorize 0",
            "STEP humanReauthorize 1",
            "INIT CONTEST -",
            "STEP registerDep 1 - 1",
            "STEP lateRefute 1 11",
            "STEP humanReauthorize 1",
            "STEP registerDep 2 - 1",
            "STEP reconciliationCut 2 1",
            "STEP humanReauthorize 1",
        ]),
        ("17_human_reauthorize_blocked_while_brake_active_or_locked", [
            "INIT SUNSET_DURATION 2",
            "STEP invokeBrake",
            "STEP clockTick",
            "STEP clockTick",
            "STEP humanReauthorize 1",
            "STEP sunsetRelease",
            "INIT AVAIL_LOCKED 9",
            "STEP humanReauthorize 1",
            "INIT AVAIL_FREE",
            "STEP humanReauthorize 1",
        ]),
        ("18_budget_exhausted_rearmed_by_human_reauthorize", [
            "INIT REINVOKE_BUDGET 1",
            "INIT SUNSET_DURATION 1",
            "STEP invokeBrake",
            "STEP invokeBrake",
            "STEP invokeBrakeReject",
            "STEP clockTick",
            "STEP sunsetRelease",
            "STEP humanReauthorize 1",
            "STEP invokeBrake",
        ]),
        ("19_valid_until_expiry_blocks_fence_and_dispatch", [
            "INIT VALID_UNTIL 2",
            "STEP registerDep 1 - 1",
            "STEP fenceCommit 10 1",
            "STEP clockTick",
            "STEP clockTick",
            "STEP dispatchToHost 10",
            "STEP abortLocalQueue 10",
            "STEP fenceCommit 11 1",
            "STEP fenceReject",
        ]),
        ("20_dispatch_blocked_by_late_refute_after_fence", [
            "STEP registerDep 1 - 1",
            "STEP registerDep 2 - 1",
            "STEP fenceCommit 10 1",
            "STEP lateRefute 1 40",
            "STEP dispatchToHost 10",
            "STEP abortLocalQueue 10",
            "STEP reconciliationCut 2 1",
        ]),
        ("21_dispatch_blocked_by_brake_then_resumed_after_reauth", [
            "INIT SUNSET_DURATION 1",
            "STEP registerDep 1 - 1",
            "STEP fenceCommit 10 1",
            "STEP invokeBrake",
            "STEP dispatchToHost 10",
            "STEP clockTick",
            "STEP sunsetRelease",
            "STEP humanReauthorize 1",
            "STEP abortLocalQueue 10",
            "STEP humanReauthorize 1",
            "STEP fenceCommit 11 1",
            "STEP dispatchToHost 11",
        ]),
        ("22_resolve_uncertain_confirmed_with_tainted_dep", [
            "STEP registerDep 1 - 1",
            "STEP fenceCommit 10 1",
            "STEP dispatchToHost 10",
            "STEP lateRefute 1 99",
            "STEP dispatchTimeout 10",
            "STEP resolveUncertain 10 1 1 0",
            "STEP resolveUncertain 10 1 1 1",
            "STEP fenceReject",
        ]),
        ("23_resolve_uncertain_aborted_preserves_prior_active_deps", [
            "STEP registerDep 1 - 1",
            "STEP registerDep 2 - 1",
            "STEP fenceCommit 10 1",
            "STEP dispatchToHost 10",
            "STEP confirmAttempt 10 1 10 0 1 2 1",
            "STEP fenceCommit 20 2",
            "STEP dispatchToHost 20",
            "STEP dispatchTimeout 20",
            "STEP resolveUncertain 20 2 0 1",
        ]),
        ("24_confirm_attempt_blocked_if_dep_refuted_in_flight", [
            "STEP registerDep 1 - 1",
            "STEP fenceCommit 10 1",
            "STEP dispatchToHost 10",
            "STEP lateRefute 1 123",
            "STEP confirmAttempt 10 1 10 0 1 1 1",
            "STEP confirmReject 10 1 10 0 1 1 1",
            "STEP dispatchTimeout 10",
            "STEP resolveUncertain 10 1 0 1",
        ]),
        ("25_migrate_conservation_and_pending_guard", [
            "INIT OBL 1 100 50 0",
            "INIT CONTEST 3",
            "INIT AUDIT 9:12",
            "STEP registerDep 1 - 1",
            "STEP fenceCommit 10 1",
            "STEP migrate",
            "STEP migrateReject",
            "STEP abortLocalQueue 10",
            "STEP migrate",
            "STEP migrateReject",
        ]),
        ("26_amend_obligation_first_match_and_consent", [
            "INIT OBL 1 10 20 0",
            "INIT OBL 2 30 40 1",
            "INIT OBL 1 99 88 1",
            "STEP amendObligation 1 777 999 0",
            "STEP amendObligation 1 777 999 1",
            "STEP amendObligation 2 555 666 1",
            "STEP amendObligation 999 111 222 1",
        ]),
        ("27_probe_locked_blocks_fence_and_reauthorize", [
            "INIT AVAIL_PROBE 42",
            "INIT SUSPENDED 1",
            "STEP fenceCommit 1 -",
            "STEP fenceReject",
            "STEP humanReauthorize 1",
        ]),
        ("28_consumed_by_blocks_fence", [
            "INIT AVAIL_CONSUMED 5",
            "STEP fenceCommit 1 -",
            "STEP fenceReject",
            "STEP registerDep 1 - 1",
            "STEP reconciliationCut 1 1",
            "STEP fenceCommit 2 1",
        ]),
        ("29_stale_epoch_pending_blocks_abort_dispatch_timeout", [
            "INIT EPOCH 2",
            "INIT AVAIL_LOCKED 10",
            "INIT DEP 1 1 -",
            "INIT PENDING 10 1 0 0 1",
            "STEP abortLocalQueue 10",
            "STEP dispatchToHost 10",
            "STEP dispatchTimeout 10",
            "STEP migrate",
            "STEP migrateReject",
        ]),
        ("30_stale_epoch_indeterminate_blocks_resolve", [
            "INIT EPOCH 2",
            "INIT AVAIL_UNCERTAIN 10",
            "INIT DEP 1 1 -",
            "INIT PENDING 10 1 2 0 1",
            "STEP resolveUncertain 10 1 1 1",
            "STEP reconciliationCut 1 1",
        ]),
        ("31_unattested_dep_in_registry_blocks_fence_and_cut", [
            "INIT DEP 1 0 -",
            "INIT DEP 2 1 1",
            "STEP fenceCommit 10 1",
            "STEP fenceCommit 10 2",
            "STEP registerDep 3 2 1",
            "STEP reconciliationCut 2 1",
        ]),
        ("32_register_dep_blocked_by_cleared_taint", [
            "INIT CLEARED 5:99",
            "STEP registerDep 5 - 0",
            "STEP registerDep 5 - 1",
            "STEP registerDepReject 5 - 1",
            "STEP registerDep 6 - 1",
            "STEP registerDep 7 5 1",
        ]),
        ("33_active_deps_invalid_blocks_fence_dispatch_reauth", [
            "INIT ACTIVE_DEPS 99",
            "INIT SUSPENDED 1",
            "STEP fenceCommit 1 -",
            "STEP fenceReject",
            "STEP humanReauthorize 1",
            "STEP registerDep 2 - 1",
            "STEP reconciliationCut 2 1",
            "STEP humanReauthorize 1",
            "STEP fenceCommit 1 2",
        ]),
        ("34_abort_wrong_attempt_id_fails_closed", [
            "STEP registerDep 1 - 1",
            "STEP fenceCommit 10 1",
            "STEP abortLocalQueue 11",
            "STEP dispatchTimeout 10",
            "STEP abortLocalQueue 10",
        ]),
        ("35_dispatch_timeout_only_from_dispatched_stage", [
            "STEP registerDep 1 - 1",
            "STEP fenceCommit 10 1",
            "STEP dispatchTimeout 10",
            "STEP dispatchToHost 10",
            "STEP dispatchToHost 10",
            "STEP dispatchTimeout 10",
            "STEP dispatchTimeout 10",
        ]),
        ("36_non_human_trace_never_lifts_suspension", [
            "INIT SUNSET_DURATION 1",
            "INIT REINVOKE_BUDGET 2",
            "STEP registerDep 1 - 1",
            "STEP registerDep 2 - 1",
            "STEP invokeBrake",
            "STEP clockTick",
            "STEP sunsetRelease",
            "STEP lateRefute 1 7",
            "STEP reconciliationCut 2 1",
            "STEP amendObligation 1 2 3 1",
            "STEP migrate",
            "STEP fenceCommit 1 2",
            "STEP humanReauthorize 1",
            "STEP fenceCommit 2 2",
        ]),
        ("37_empty_deps_fence_and_confirm_allowed", [
            "STEP fenceCommit 1 -",
            "STEP dispatchToHost 1",
            "STEP confirmAttempt 1 - 1 0 - 1 1",
            "STEP migrate",
        ]),
        ("38_pre_consumed_receipt_blocks_confirm", [
            "INIT DEP 1 1 -",
            "INIT CONSUMED_RECEIPT 10 0 0 1 1",
            "STEP fenceCommit 10 1",
            "STEP dispatchToHost 10",
            "STEP confirmAttempt 10 1 10 0 1 0 1",
            "STEP confirmReject 10 1 10 0 1 0 1",
        ]),
        ("39_registry_cycle_is_never_valid", [
            "INIT DEP 1 1 2",
            "INIT DEP 2 1 1",
            "INIT DEP 3 1 3",
            "STEP fenceCommit 10 1",
            "STEP fenceCommit 10 2",
            "STEP fenceCommit 10 3",
            "STEP registerDep 4 1 1",
            "STEP reconciliationCut 3 1",
        ]),
    ]


def serialize_batch(scenarios: list[tuple[str, list[str]]]) -> str:
    lines: list[str] = []
    for name, body in scenarios:
        lines.append(f"SCENARIO {name}")
        lines.extend(body)
        lines.append("END_SCENARIO")
    return "\n".join(lines) + "\n"


ACTION_LIST = "wen/crates/daoli-wen-m0/governance-actions.json"
_LEAN_STATE = "formal/Dao/Alignment/Governance/GovState.lean"
_LEAN_V5 = "formal/Dao/Alignment/Governance/GovV5Contract.lean"
_WASM_CORE = "formal/Dao/Alignment/Runtime/GovExecWasmCore.lean"
_WASM_MODULE = "formal/Dao/Alignment/Runtime/GovExecWasmModule.lean"
_RUST = "wen/crates/daoli-wen-m0/src/governance.rs"
_PYTHON = "mirror/sovereign_governance.py"


def _block(text: str, start: str, end: str) -> str:
    """The text between two markers; a moved marker is an error, never an empty list."""
    head, found, rest = text.partition(start)
    body, closed, _ = rest.partition(end)
    if not found or not closed or start in rest:
        raise ValueError(f"cannot find exactly one `{start.strip()}` block")
    return body


def _lean_constructors(text: str, name: str) -> dict[str, list[str]]:
    found = re.findall(rf"^inductive {name} where\n((?:(?:[ \t][^\n]*)?\n)*)", text, re.M)
    if len(found) != 1:
        raise ValueError(f"cannot find exactly one inductive {name}")
    body = re.sub(r"--[^\n]*", "", found[0])
    if body.count("|") != len(re.findall(r"^  \| ", body, flags=re.M)):
        raise ValueError(f"{name}: write one constructor per line")
    out: dict[str, list[str]] = {}
    for chunk in re.split(r"^  \| ", body, flags=re.M)[1:]:
        ctor = re.match(r"\w+", chunk)
        if ctor is None or ctor.group() in out:
            raise ValueError(f"unreadable constructor in {name}: {chunk!r}")
        out[ctor.group()] = [
            arg for names in re.findall(r"\(([\w ]+?) :", chunk) for arg in names.split()
        ]
    return out


def _rust_variants(text: str, name: str) -> dict[str, list[str]]:
    body = _block(text, f"pub enum {name} {{\n", "\n}\n")
    body = re.sub(r"//[^\n]*", "", body)
    out = {}
    for variant, payload in re.findall(r"^    (\w+)((?:.|\n(?!    \w))*)", body, flags=re.M):
        out[variant] = re.findall(r"^        (\w+):", payload, flags=re.M)
    return out


def _rust_json_fields(text: str) -> dict[str, list[str]]:
    body = _block(text, "fn action_fields(", "_ => return None")
    out: dict[str, list[str]] = {}
    for names, fields in re.findall(r"((?:\"\w+\"[\s|]*)+)=>\s*&\[([^\]]*)\]", body):
        for action in re.findall(r"\w+", names):
            if action in out:
                raise ValueError(f"action_fields lists {action} twice")
            out[action] = re.findall(r"\w+", fields)
    return out


def _rust_json_arms(text: str) -> dict[str, str]:
    """JSON spelling -> variant built by `parse_gov_action_json`."""
    body = _block(text, "pub fn parse_gov_action_json(", "\n}\n")
    arms = re.split(r"^        (?=\")", body, flags=re.M)[1:]
    out = {}
    for arm in arms:
        built = re.findall(r"(?:GovAction|OutsideProofAction)::(\w+)", arm.split("other =>")[0])
        for action in re.findall(r"\"(\w+)\"", arm.split("=>")[0]):
            out[action] = built[-1] if built else ""
    return out


def _python_actions(text: str) -> list[str]:
    """Every string `gov_step` compares with the action kind. A use of the kind in any other
    form is an error, since an action handled that way would not be counted."""
    step = next(
        n for n in ast.parse(text).body if isinstance(n, ast.FunctionDef) and n.name == "gov_step"
    )
    out: list[str] = []
    uses = {"k": 0, "a.kind": 0}
    for node in ast.walk(step):
        if isinstance(node, ast.Name) and node.id == "k" and isinstance(node.ctx, ast.Load):
            uses["k"] += 1
        if isinstance(node, ast.Attribute) and node.attr == "kind" and ast.unparse(node) == "a.kind":
            uses["a.kind"] += 1
        if isinstance(node, ast.If) and isinstance(node.test, ast.Compare):
            test = node.test
            if (
                ast.unparse(test.left) == "k"
                and len(test.ops) == 1
                and isinstance(test.ops[0], ast.Eq)
                and isinstance(test.comparators[0], ast.Constant)
            ):
                out.append(str(test.comparators[0].value))
    # Besides the comparisons: the last refusal names `k`; `a.kind` is validated, then becomes `k`.
    if uses != {"k": len(out) + 1, "a.kind": 2}:
        raise ValueError(f"gov_step reads the action kind other than by `if k == \"...\"`: {uses}")
    return out


def _wasm_tags(core: str, module: str) -> dict[str, int]:
    body = _block(core, "def actionTag : GovAction → Nat\n", "\n\n")
    tags = {a: int(t) for a, t in re.findall(r"\| \.(\w+)[ _]*=> (\d+)", body)}
    handled = {
        a: int(t) for a, t in re.findall(r"^  \| (\w+)[^\n]*=> exact hStep wasmAct(\d+) ", module, re.M)
    }
    if tags != handled:
        raise ValueError(f"actionTag and the proved WASM handlers differ: {tags} / {handled}")
    return tags


def read_source_actions(edited: dict[str, str] | None = None) -> dict[str, object]:
    """`edited` replaces the text of a source, so a test can add an action to it."""
    def text(path: str) -> str:
        return (edited or {}).get(path) or (ROOT / path).read_text(encoding="utf-8")

    rust = text(_RUST)
    return {
        "lean": _lean_constructors(text(_LEAN_STATE), "GovAction"),
        "v5": _lean_constructors(text(_LEAN_V5), "V5FullAction"),
        "rust": _rust_variants(rust, "GovAction"),
        "rust_outside": _rust_variants(rust, "OutsideProofAction"),
        "rust_json_fields": _rust_json_fields(rust),
        "rust_json_arms": _rust_json_arms(rust),
        "python": _python_actions(text(_PYTHON)),
        "wasm": _wasm_tags(text(_WASM_CORE), text(_WASM_MODULE)),
    }


def _diff(what: str, listed: object, found: object) -> list[str]:
    """Compare two mappings (or name lists) key by key."""
    if isinstance(listed, dict) and isinstance(found, dict):
        out = [f"{what}: `{k}` is in the source, not in the action list" for k in found if k not in listed]
        out += [f"{what}: `{k}` is in the action list, not in the source" for k in listed if k not in found]
        out += [
            f"{what}: `{k}` is {found[k]} in the source, {listed[k]} in the action list"
            for k in listed if k in found and listed[k] != found[k]
        ]
        return out
    return _diff(what, dict.fromkeys(listed, ""), dict.fromkeys(found, ""))  # type: ignore[call-overload]


def check_action_lists(
    listed: dict[str, object], src: dict[str, object], scenarios: list[tuple[str, list[str]]]
) -> list[str]:
    """Differences between the written list, the five machines and the scenarios."""
    shared: list[dict] = listed["proved"]  # type: ignore[assignment]
    extra: list[dict] = listed["outside_proof"]  # type: ignore[assignment]
    v5_only: list[dict] = listed["v5_only"]  # type: ignore[assignment]
    lean = {r["lean"]: r["lean_args"] for r in shared}
    out = _diff("Lean GovState", lean, src["lean"])
    for column, rows in (
        ("lean", shared), ("python", shared), ("wasm_tag", shared), ("rust", shared + extra),
    ):
        values = [r[column] for r in rows]
        out += [f"action list: {column} `{v}` is listed twice" for v in set(values) if values.count(v) > 1]
    spellings = [j for r in shared + extra for j in r["rust_json"]]
    out += [f"action list: JSON `{j}` is listed twice" for j in set(spellings) if spellings.count(j) > 1]
    out += _diff("Python gov_step", [r["python"] for r in shared], src["python"])
    out += _diff("WASM", {r["lean"]: r["wasm_tag"] for r in shared}, src["wasm"])
    out += _diff(
        "Rust GovAction",
        {r["rust"]: r["rust_fields"] for r in shared} | {"OutsideProof": []},
        src["rust"],
    )
    out += _diff(
        "Rust OutsideProofAction", {r["rust"]: r["rust_fields"] for r in extra}, src["rust_outside"]
    )
    spelled = [(j, r) for r in shared + extra for j in r["rust_json"]]
    out += _diff(
        "Rust JSON fields", {j: r["rust_fields"] for j, r in spelled}, src["rust_json_fields"]
    )
    out += _diff("Rust JSON parser", {j: r["rust"] for j, r in spelled}, src["rust_json_arms"])
    v5 = {r["v5"] for r in shared + extra + v5_only if r["v5"]}
    out += _diff("Lean GovV5Contract", sorted(v5), src["v5"])
    for r in shared:
        if not (r["lean"] and r["rust"] and r["python"] == r["lean"]):
            out.append(f"{r['lean']}: a proved action must exist in Lean, Rust and Python")
        if len(r["lean_args"]) != len(r["rust_fields"]):
            out.append(f"{r['lean']}: Lean takes {r['lean_args']}, Rust takes {r['rust_fields']}")
    for r in extra + v5_only:
        if not r.get("why"):
            out.append(f"{r.get('rust') or r['v5']}: say why it is outside the proof")
    stepped = {
        line.split()[1] for _, body in scenarios for line in body if line.startswith("STEP ")
    }
    out += _diff("Scenarios", list(lean), stepped)
    return out


def run_action_list_check() -> list[str]:
    listed = json.loads((ROOT / ACTION_LIST).read_text(encoding="utf-8"))
    return check_action_lists(listed, read_source_actions(), build_parity_scenarios())


def _find_lean_cmd_and_env() -> tuple[list[str], dict[str, str]]:
    """Use one complete local build. A lone GovExec.olean may be left by a prior build."""
    formal = ROOT / "formal"
    toolchain = (formal / "lean-toolchain").read_text(encoding="utf-8").strip()
    closure = dao_closure(formal, [GOV_EXEC])
    elan = pathlib.Path.home() / ".elan" / "bin"
    lake = pathlib.Path(shutil.which("lake") or elan / "lake")
    lean = shutil.which("lean") or str(elan / "lean")
    failures = []
    for project in (formal / "core-isolated", formal):
        if not (project / ".lake" / "build").is_dir():
            continue
        try:
            env = checked_dao_env(project, GOV_EXEC, closure, toolchain=toolchain, lake=lake)
        except (OSError, ValueError) as error:
            failures.append(f"{project.name}: {error}")
            continue
        return [lean], env
    details = "\n".join(failures)
    raise RuntimeError(
        f"No current local {GOV_EXEC} build. Run ./formal/lakew build {GOV_EXEC}\n{details}"
    )


def _find_or_build_rust_driver() -> pathlib.Path:
    cargo_cmd = "cargo"
    if not subprocess.run(["which", "cargo"], capture_output=True, text=True, check=False).stdout.strip():
        home_cargo = pathlib.Path.home() / ".cargo" / "bin" / "cargo"
        if home_cargo.exists():
            cargo_cmd = str(home_cargo)
    env = dict(os.environ)
    env["RUSTFLAGS"] = "-D warnings"
    proc = subprocess.run(
        [cargo_cmd, "build", "--manifest-path", str(ROOT / "wen" / "Cargo.toml"), "-p", "daoli-wen-m0", "--example", "gov_parity_driver"],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Failed to build gov_parity_driver:\n{proc.stdout}\n{proc.stderr}")
    cand = ROOT / "wen" / "target" / "debug" / "examples" / "gov_parity_driver"
    if cand.exists():
        return cand
    raise RuntimeError(f"Built gov_parity_driver not found at {cand}")


def _canonical_state(st: dict[str, object]) -> dict[str, object]:
    out = dict(st)
    raw_reg = out.get("dep_registry", [])
    if isinstance(raw_reg, list):
        out["dep_registry"] = sorted(raw_reg, key=lambda d: d["dep_id"])  # type: ignore[index]
    return out


def run_parity_check() -> tuple[bool, dict[str, object]]:
    scenarios = build_parity_scenarios()
    batch_text = serialize_batch(scenarios)

    py_out = run_python_batch(batch_text)

    rust_bin = _find_or_build_rust_driver()
    rust_proc = subprocess.run(
        [str(rust_bin)],
        input=batch_text,
        capture_output=True,
        text=True,
        check=False,
    )
    if rust_proc.returncode != 0:
        raise RuntimeError(f"Rust gov_parity_driver failed ({rust_proc.returncode}):\n{rust_proc.stdout}\n{rust_proc.stderr}")
    rust_out = json.loads(rust_proc.stdout)

    lean_cmd, lean_env = _find_lean_cmd_and_env()
    with tempfile.TemporaryDirectory() as td:
        driver_path = pathlib.Path(td) / "GovParityDriver.lean"
        driver_path.write_text(_LEAN_BATCH_DRIVER_SOURCE, encoding="utf-8")
        lean_proc = subprocess.run(
            lean_cmd + ["--run", str(driver_path)],
            cwd=str(ROOT / "formal"),
            env=lean_env,
            input=batch_text,
            capture_output=True,
            text=True,
            check=False,
        )
    if lean_proc.returncode != 0:
        raise RuntimeError(f"Lean Governance.GovExec failed ({lean_proc.returncode}):\n{lean_proc.stdout}\n{lean_proc.stderr}")
    lean_out = json.loads(lean_proc.stdout)

    for tag, obj in (("python", py_out), ("rust", rust_out), ("lean", lean_out)):
        if obj.get("ok") is not True:
            raise RuntimeError(f"{tag} runner returned ok!=true: {obj}")

    mismatches: list[str] = []
    total_steps = 0
    py_scs = py_out["scenarios"]  # type: ignore[index]
    ru_scs = rust_out["scenarios"]
    le_scs = lean_out["scenarios"]

    if not (len(py_scs) == len(ru_scs) == len(le_scs)):  # type: ignore[arg-type]
        mismatches.append(f"scenario count mismatch: py={len(py_scs)} rust={len(ru_scs)} lean={len(le_scs)}")  # type: ignore[arg-type]
    else:
        for ps, rs, ls in zip(py_scs, ru_scs, le_scs, strict=True):  # type: ignore[arg-type]
            name = ls["name"]
            if ps["name"] != name or rs["name"] != name:
                mismatches.append(f"scenario name mismatch: py={ps['name']} rust={rs['name']} lean={name}")
                continue
            p_steps, r_steps, l_steps = ps["steps"], rs["steps"], ls["steps"]
            if not (len(p_steps) == len(r_steps) == len(l_steps)):
                mismatches.append(f"{name}: step count mismatch py={len(p_steps)} rust={len(r_steps)} lean={len(l_steps)}")
                continue
            for idx, (pst, rst, lst) in enumerate(zip(p_steps, r_steps, l_steps, strict=True)):
                total_steps += 1
                if not (pst["accepted"] == rst["accepted"] == lst["accepted"]):
                    mismatches.append(
                        f"{name} step {idx} accepted: py={pst['accepted']} rust={rst['accepted']} lean={lst['accepted']}"
                    )
                if not (pst["reject_witness"] == rst["reject_witness"] == lst["reject_witness"]):
                    mismatches.append(
                        f"{name} step {idx} reject_witness: py={pst['reject_witness']} rust={rst['reject_witness']} lean={lst['reject_witness']}"
                    )
                pc, rc, lc = _canonical_state(pst["state"]), _canonical_state(rst["state"]), _canonical_state(lst["state"])
                if not (pc == rc == lc):
                    for field in sorted(set(pc) | set(rc) | set(lc)):
                        if not (pc.get(field) == rc.get(field) == lc.get(field)):
                            mismatches.append(
                                f"{name} step {idx} field {field}: py={pc.get(field)} rust={rc.get(field)} lean={lc.get(field)}"
                            )
            pf, rf, lf = _canonical_state(ps["final_state"]), _canonical_state(rs["final_state"]), _canonical_state(ls["final_state"])
            if not (pf == rf == lf):
                mismatches.append(f"{name} final_state mismatch")

    summary = {
        "scenario_count": len(scenarios),
        "total_steps": total_steps,
        "mismatch_count": len(mismatches),
        "mismatches": mismatches,
        "de30_note": "DE-30: finite 3-way differential parity over sampled traces; compiler/runtime refinement not formally proved.",
    }
    return (len(mismatches) == 0, summary)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if args not in ([], ["--actions-only"]):
        print("usage: verify_governance_parity.py [--actions-only]", file=sys.stderr)
        return 2
    one_sided = run_action_list_check()
    if one_sided:
        print(f"GOVERNANCE_ACTIONS_FAILED: {len(one_sided)} differences:", file=sys.stderr)
        for msg in one_sided:
            print(f"  - {msg}", file=sys.stderr)
        return 1
    if args:
        print("GOVERNANCE_ACTIONS_OK: the written list matches every machine; no step was run")
        return 0
    ok, summary = run_parity_check()
    if not ok:
        print(
            f"GOVERNANCE_PARITY_FAILED: {summary['mismatch_count']} mismatches across "
            f"{summary['scenario_count']} scenarios ({summary['total_steps']} steps):",
            file=sys.stderr,
        )
        for msg in summary["mismatches"]:  # type: ignore[attr-defined]
            print(f"  - {msg}", file=sys.stderr)
        return 1
    print(
        f"GOVERNANCE_PARITY_OK: {summary['scenario_count']} multi-step scenarios / "
        f"{summary['total_steps']} steps (all 21 GovAction constructors; "
        f"bit-exact 3-way parity Lean Governance.GovExec == Rust daoli-wen-m0 == Python mirror/sovereign_governance; "
        f"DE-30: finite differential check != compiler refinement)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
