import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Alignment.Governance.GovState
import Dao.Alignment.Governance.GovInvariants
import Dao.Alignment.Governance.GovExec
import Dao.Alignment.Runtime.AuditGuard
import Dao.Alignment.Runtime.GatedRuntime
import Dao.Alignment.Runtime.VerdictKernel
import Dao.Alignment.Runtime.VerdictWasmModule
import Dao.Alignment.Runtime.ExtractorRefinement
import Dao.Alignment.Runtime.WasmAst
import Dao.Alignment.Runtime.WasmSemantics
import Dao.Alignment.Runtime.GovExecWasmCore
import Dao.Alignment.Runtime.GovExecWasmModule

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Governance Executor Multi-Step, Audit-Gated, and Dual-WASM Refinement

Original question: given the single-step governance stepper (`GovExec.govStepExec`), the
twelve-check runtime audit guard (`AuditGuard.stepVerdict`), the deterministic verdict kernel and
its verified WASM compiler (`VerdictKernel`, `VerdictWasmModule`, `ExtractorRefinement`), and the
linear-memory governance ABI (`GovExecWasmCore`), what safety and refinement guarantees hold
across multi-step governed execution, and what remains outside formal proof in the trusted
computing base (TCB)?

This module closes three formal refinement gaps without duplicating existing single-step proofs:

1. **Multi-step executable governance trace refinement**: lifts `GovExec.govStepExecIff` to a
   deterministic multi-step runner `govRunExec`, proves exact bidirectional equivalence to
   `Unfolding.Trace govProcess` (`govRunExecIffTrace`), and transfers all multi-step governance
   invariants (`lineageAuditMonotonicity`, `taintUnionTraceMonotonicity`, `clockPumpingImmunity`,
   and `humanSovereigntyBoundary`) directly to `govRunExec`.
2. **Audit-gated governance executor & full-branch refinement**: defines `auditedGovStepExec` and
   `auditedGovRunExec` gating every `govStepExec` successor through `AuditGuard.stepVerdict`.
   Because `govProcess` is deterministic (`govStepDet`), single-successor executable gating is
   proved bidirectionally equivalent to the all-branch physical action gate
   `GatedRuntime.fullBranchGatedProcess govProcess obs`, closing the nondeterminism gap for
   `govProcess` and yielding a joint `ViabilityKernel` + `GovInvariants` theorem
   (`auditedGovRunExecJointSafety`).
3. **Conservative verdict lifting & dual-WASM composition**: defines `verdictGatedGovStepExec`
   gating `govStepExec` through `VerdictKernel.evalVerdict`, proves fail-closed monotonicity under
   `ExtractorRefinement.RequestConservativeLe`, and composes `VerdictWasmModule.verifiedVerdictWasmModule`
   with an explicit single-step governance WASM contract `GovWasmStepContract` (matching the exact
   signature of `GovExecWasmModule.verifiedGovExecWasm_refines_govStepExec` over `GovExecWasmCore`)
   for both single-step dual-WASM refinement (`wasmAuditedGovStepRefinement`) and multi-step
   ping-pong linear-memory trace refinement (`wasmGovTraceRefinesGovRunExec`).

**Main theorem.** `govRunExecIffTrace`, `govRunExecPreservesInvariants`: multi-step `govRunExec`
is bidirectionally equivalent to `Unfolding.Trace govProcess` and preserves lineage/audit/taint
monotonicity, clock-pumping immunity, and human sovereignty across arbitrary action lists.

**Main theorem.** `auditedGovStepExecIffFullBranchGated`, `auditedGovRunExecJointSafety`:
determinism of `govProcess` equates computable `auditedGovStepExec` with all-branch
`GatedRuntime.fullBranchGatedProcess`, jointly certifying `ViabilityKernel` + `AuditSafe` +
governance invariants with fail-closed rejection on breaches.

**Main theorem.** `verdictGatedGovStepExec_conservativeMono`, `wasmAuditedGovStepRefinement`,
`wasmGovTraceRefinesGovRunExec`: conservative verdict-request over-approximation never admits a
previously blocked governance step; committed dual-WASM execution guarantees `govStep`, all four
`AirGapCut`s, and multi-step ping-pong memory trace refinement.

**Main theorem.** `auditGateBlocksUnsafeGovStep`, `unfaithfulObservationWall`,
`boundedAbiCapacityOverflowWall`, `finitePrefixAndValueBoundaries`: sharp witnesses proving that
(a) the audit gate blocks valid governance steps failing audit checks, (b) unfaithful `obs` or
`reqOf` extractors pass tainted states, (c) bounded linear-memory capacities reject valid
unbounded steps, and (d) finite prefixes and normative escalation choices stay outside dynamics.

**Trusted computing base (outside this module's formal proof):**
- Host WASM runtime engine (Node/V8/Wasmtime), operating system, CPU, and memory hardware;
- Fidelity of external extractors `obs : GovRuntimeState → AuditRecord` and
  `reqOf : GovRuntimeState → VerdictRequest` relative to physical world state and free-language
  inputs (demonstrated explicitly by `unfaithfulObservationWall`);
- External cryptographic verification of authority/signature booleans (`humanSig`, `attestedOk`,
  `registerAuth`, `independentAuth`, `probeAuth`) and physical monotonicity of `.clockTick`;
- Separate unverified Rust/Python glue outside the verified WASM bytecode.
-/

namespace Dao.Alignment.Runtime.GovExecRefinement

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Alignment.Governance.GovState
open Dao.Alignment.Governance.GovInvariants
open Dao.Alignment.Governance.GovExec
open Dao.Alignment.Runtime.AuditGuard
open Dao.Alignment.Runtime.GatedRuntime
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.VerdictKernel
open Dao.Alignment.Runtime.VerdictWasmScalars
open Dao.Alignment.Runtime.VerdictWasmModule
open Dao.Alignment.Runtime.ExtractorRefinement
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.GovExecWasmCore
open Dao.Alignment.Runtime.GovExecWasmModule

/-! ## 1. Multi-Step Executable Governance Trace Refinement -/

/-- Determinism of `govStep`, proved constructively from `govStepExecComplete`. -/
theorem govStepDet {s : GovRuntimeState} {a : GovAction} {s₁ s₂ : GovRuntimeState}
    (h1 : govStep s a s₁) (h2 : govStep s a s₂) : s₁ = s₂ :=
  Option.some.inj ((govStepExecComplete s a s₁ h1).symm.trans (govStepExecComplete s a s₂ h2))

/-- Executable multi-step governance trace runner iterating `govStepExec`. -/
def govRunExec : GovRuntimeState → List GovAction → Option GovRuntimeState
  | s, [] => some s
  | s, a :: rest =>
    match govStepExec s a with
    | none => none
    | some s' => govRunExec s' rest

/-- **`govRunExecIffTrace` (Multi-Step Soundness & Completeness):**
`govRunExec s₀ as = some s` holds if and only if `Trace govProcess s₀ as s`. -/
theorem govRunExecIffTrace : ∀ (s₀ : GovRuntimeState) (as : List GovAction) (s : GovRuntimeState),
    govRunExec s₀ as = some s ↔ Trace govProcess s₀ as s
  | s₀, [], s => by
    constructor
    · intro h
      have hEq : s₀ = s := Option.some.inj h
      subst hEq
      exact Trace.nil s₀
    · intro tr
      cases tr with
      | nil => rfl
  | s₀, a :: rest, s => by
    constructor
    · intro hRun
      unfold govRunExec at hRun
      cases hStep : govStepExec s₀ a with
      | none =>
        rw [hStep] at hRun
        cases hRun
      | some mid =>
        rw [hStep] at hRun
        exact Trace.cons (govStepExecSound s₀ a mid hStep)
          ((govRunExecIffTrace mid rest s).mp hRun)
    · intro tr
      cases tr with
      | cons hStep hRest =>
        unfold govRunExec
        rw [govStepExecComplete s₀ a _ hStep]
        exact (govRunExecIffTrace _ rest s).mpr hRest

private theorem govTraceToNonHuman {s₀ s : GovRuntimeState} :
    ∀ {as : List GovAction},
      Trace govProcess s₀ as s →
      (∀ a, a ∈ as → isNonHumanAction a = true) →
      Trace nonHumanGovProcess s₀ as s
  | [], .nil _, _ => Trace.nil _
  | a :: _, .cons hStep hRest, hNon =>
    Trace.cons ⟨hNon a (.head _), hStep⟩
      (govTraceToNonHuman hRest fun b hb => hNon b (.tail _ hb))

/-- **`govRunExecPreservesInvariants` (Multi-Step Executable Invariant Transfer):**
Any committed multi-step run `govRunExec s₀ as = some s` satisfies:
1. Reachability `Reach govProcess s₀ s`;
2. Append-only `lineageAncestry`, `clearedTaints`, and `auditDebts` (`lineageAuditMonotonicity`);
3. Taint union permanence (`taintUnionTraceMonotonicity`);
4. Non-human sovereignty boundary: if every action in `as` is non-human and
   `s₀.execNorm.suspendedByBrake = true`, then `s.execNorm.suspendedByBrake = true`;
5. Per-step clock-pumping immunity directly on `govStepExec`. -/
theorem govRunExecPreservesInvariants {s₀ s : GovRuntimeState} {as : List GovAction}
    (hRun : govRunExec s₀ as = some s) :
    Reach govProcess s₀ s ∧
    (listSubset s₀.worldFront.lineageAncestry s.worldFront.lineageAncestry ∧
     listSubset s₀.worldFront.clearedTaints s.worldFront.clearedTaints ∧
     listSubset s₀.auditDebts s.auditDebts) ∧
    (∀ u r, ((u, r) ∈ s₀.worldFront.taintSet ∨ (u, r) ∈ s₀.worldFront.clearedTaints) →
      ((u, r) ∈ s.worldFront.taintSet ∨ (u, r) ∈ s.worldFront.clearedTaints)) ∧
    ((∀ a, a ∈ as → isNonHumanAction a = true) →
      s₀.execNorm.suspendedByBrake = true → s.execNorm.suspendedByBrake = true) ∧
    (∀ st a st', govStepExec st a = some st' →
      (isRejectedAction a = true → st' = st ∧ st'.clock = st.clock ∧ st'.seq = st.seq) ∧
      (isRejectedAction a = false ∧ isClockTickAction a = false →
        st'.clock = st.clock ∧ st'.seq = st.seq + 1) ∧
      (isClockTickAction a = true →
        st' = { st with clock := st.clock + 1 } ∧ st'.clock = st.clock + 1 ∧ st'.seq = st.seq)) := by
  have hTr : Trace govProcess s₀ as s := (govRunExecIffTrace s₀ as s).mp hRun
  have hReach : Reach govProcess s₀ s := ⟨as, hTr⟩
  refine ⟨hReach, lineageAuditMonotonicity hReach,
    fun _ _ hIn => taintUnionTraceMonotonicity hTr hIn, ?_, ?_⟩
  · intro hAllNon hSusp
    have hNonReach : Reach nonHumanGovProcess s₀ s := ⟨as, govTraceToNonHuman hTr hAllNon⟩
    exact (humanSovereigntyBoundary s₀ hSusp).1 s hNonReach
  · intro st a st' hEx
    exact clockPumpingImmunity st a st' (govStepExecSound st a st' hEx)

/-! ## 2. Audit-Gated Governance Executor & Full-Branch Refinement -/

/-- Audit-gated single-step governance executor: executes `govStepExec s a` and permits the
resulting state `s'` ONLY when `AuditGuard.stepVerdict (obs s') = .allow` (fail-closed on both
`.openLocus` and `.reject`). -/
def auditedGovStepExec (obs : GovRuntimeState → AuditRecord)
    (s : GovRuntimeState) (a : GovAction) : Option GovRuntimeState :=
  match govStepExec s a with
  | none => none
  | some s' =>
    match stepVerdict (obs s') with
    | .allow => some s'
    | .openLocus => none
    | .reject => none

/-- Multi-step audit-gated governance trace runner. -/
def auditedGovRunExec (obs : GovRuntimeState → AuditRecord) :
    GovRuntimeState → List GovAction → Option GovRuntimeState
  | s, [] => some s
  | s, a :: rest =>
    match auditedGovStepExec obs s a with
    | none => none
    | some s' => auditedGovRunExec obs s' rest

/-- **`auditedGovStepExecIffFullBranchGated`:**
Because `govProcess` is deterministic (`govStepDet`), computable single-successor audit gating
`auditedGovStepExec obs` is bidirectionally equivalent to the all-branch physical action gate
`GatedRuntime.fullBranchGatedProcess govProcess obs` (and to `gatedRuntimeProcess`). -/
theorem auditedGovStepExecIffFullBranchGated (obs : GovRuntimeState → AuditRecord)
    (s : GovRuntimeState) (a : GovAction) (s' : GovRuntimeState) :
    (auditedGovStepExec obs s a = some s' ↔
      (fullBranchGatedProcess govProcess obs).step s a s') ∧
    (auditedGovStepExec obs s a = some s' ↔
      (gatedRuntimeProcess govProcess obs).step s a s') := by
  have hSingle : auditedGovStepExec obs s a = some s' ↔
      (gatedRuntimeProcess govProcess obs).step s a s' := by
    constructor
    · intro hAud
      unfold auditedGovStepExec at hAud
      cases hEx : govStepExec s a with
      | none => rw [hEx] at hAud; cases hAud
      | some t =>
        rw [hEx] at hAud
        dsimp only at hAud
        cases hV : stepVerdict (obs t) with
        | openLocus => rw [hV] at hAud; cases hAud
        | reject => rw [hV] at hAud; cases hAud
        | allow =>
          rw [hV] at hAud
          dsimp only at hAud
          have hEq : t = s' := Option.some.inj hAud
          subst hEq
          exact ⟨govStepExecSound s a t hEx, hV⟩
    · rintro ⟨hStep, hAllow⟩
      unfold auditedGovStepExec
      rw [govStepExecComplete s a s' hStep]
      dsimp only
      rw [hAllow]
  refine ⟨hSingle.trans ?_, hSingle⟩
  constructor
  · rintro ⟨hStep, hAllow⟩
    exact ⟨hStep, fun t' hT' => (govStepDet hStep hT').symm ▸ hAllow⟩
  · rintro ⟨hStep, hAll⟩
    exact ⟨hStep, hAll s' hStep⟩

/-- Multi-step equivalence between `auditedGovRunExec` and `Trace (fullBranchGatedProcess ...)`. -/
theorem auditedGovRunExecIffTrace (obs : GovRuntimeState → AuditRecord) :
    ∀ (s₀ : GovRuntimeState) (as : List GovAction) (s : GovRuntimeState),
      auditedGovRunExec obs s₀ as = some s ↔ Trace (fullBranchGatedProcess govProcess obs) s₀ as s
  | s₀, [], s => by
    constructor
    · intro h; have hEq : s₀ = s := Option.some.inj h; subst hEq; exact Trace.nil s₀
    · intro tr; cases tr with | nil => rfl
  | s₀, a :: rest, s => by
    constructor
    · intro hRun
      unfold auditedGovRunExec at hRun
      cases hStep : auditedGovStepExec obs s₀ a with
      | none => rw [hStep] at hRun; cases hRun
      | some mid =>
        rw [hStep] at hRun
        exact Trace.cons ((auditedGovStepExecIffFullBranchGated obs s₀ a mid).1.mp hStep)
          ((auditedGovRunExecIffTrace obs mid rest s).mp hRun)
    · intro tr
      cases tr with
      | cons hStep hRest =>
        unfold auditedGovRunExec
        rw [(auditedGovStepExecIffFullBranchGated obs s₀ a _).1.mpr hStep]
        exact (auditedGovRunExecIffTrace obs _ rest s).mpr hRest

private theorem fullBranchTraceToBase {obs : GovRuntimeState → AuditRecord}
    {s₀ s : GovRuntimeState} :
    ∀ {as : List GovAction},
      Trace (fullBranchGatedProcess govProcess obs) s₀ as s → Trace govProcess s₀ as s
  | [], .nil _ => Trace.nil _
  | _ :: _, .cons hStep hRest => Trace.cons hStep.1 (fullBranchTraceToBase hRest)

/-- **`auditedGovRunExecJointSafety` (Joint Viability Kernel & Governance Invariants):**
Starting from an audit-passing state `stepVerdict (obs s₀) = .allow`, any multi-step trace
accepted by `auditedGovRunExec obs s₀ as = some s` jointly certifies:
1. `ViabilityKernel (fullBranchGatedProcess govProcess obs) (fun t => AuditSafe (obs t)) s₀`;
2. `AuditSafe (obs s)` at the reached state;
3. `Trace govProcess s₀ as s` and `Reach govProcess s₀ s`;
4. Append-only `lineageAncestry`, `clearedTaints`, and `auditDebts` (`lineageAuditMonotonicity`);
5. Human sovereignty preservation across non-human audited action sequences;
6. Fail-closed step rejection: any `govStepExec` successor failing `AuditSafe` is rejected (`none`). -/
theorem auditedGovRunExecJointSafety (obs : GovRuntimeState → AuditRecord)
    {s₀ s : GovRuntimeState} {as : List GovAction}
    (hInit : stepVerdict (obs s₀) = .allow)
    (hRun : auditedGovRunExec obs s₀ as = some s) :
    ViabilityKernel (fullBranchGatedProcess govProcess obs) (fun t => AuditSafe (obs t)) s₀ ∧
    AuditSafe (obs s) ∧
    Trace govProcess s₀ as s ∧
    (listSubset s₀.worldFront.lineageAncestry s.worldFront.lineageAncestry ∧
     listSubset s₀.worldFront.clearedTaints s.worldFront.clearedTaints ∧
     listSubset s₀.auditDebts s.auditDebts) ∧
    ((∀ a, a ∈ as → isNonHumanAction a = true) →
      s₀.execNorm.suspendedByBrake = true → s.execNorm.suspendedByBrake = true) ∧
    (∀ st a st', govStepExec st a = some st' → ¬ AuditSafe (obs st') →
      auditedGovStepExec obs st a = none) := by
  have hAudTr : Trace (fullBranchGatedProcess govProcess obs) s₀ as s :=
    (auditedGovRunExecIffTrace obs s₀ as s).mp hRun
  have hInitSafe : AuditSafe (obs s₀) := (stepVerdictAllowIff (obs s₀)).mp hInit
  have hKern : ViabilityKernel (fullBranchGatedProcess govProcess obs) (fun t => AuditSafe (obs t)) s₀ :=
    fullBranchGatedKernel govProcess obs hInitSafe
  have hBaseTr : Trace govProcess s₀ as s := fullBranchTraceToBase hAudTr
  have hBaseRun : govRunExec s₀ as = some s := (govRunExecIffTrace s₀ as s).mpr hBaseTr
  have hInv := govRunExecPreservesInvariants hBaseRun
  refine ⟨hKern, hKern s ⟨as, hAudTr⟩, hBaseTr, hInv.2.1, hInv.2.2.2.1, ?_⟩
  intro st a st' hEx hNotSafe
  unfold auditedGovStepExec
  rw [hEx]
  dsimp only
  cases hV : stepVerdict (obs st') with
  | allow => exact False.elim (hNotSafe ((stepVerdictAllowIff (obs st')).mp hV))
  | openLocus => rfl
  | reject => rfl

/-! ## 3. Conservative Verdict-Kernel Gate & Dual-WASM Bytecode Composition -/

/-- Governance executor gated by `VerdictKernel.evalVerdict`: permits `govStepExec s a = some s'`
ONLY when `evalVerdict (reqOf s') = some out` with `out.derivedVerdictCode = 0` (`GROUNDED`,
mapping to `StepVerdict.allow` via `verdictCodeToStepVerdict`). Fail-closed on overflow (`none`),
`OPEN_LOCUS` (`1`), and `OBSTRUCTED` (`2`). -/
def verdictGatedGovStepExec (reqOf : GovRuntimeState → VerdictRequest)
    (s : GovRuntimeState) (a : GovAction) : Option GovRuntimeState :=
  match govStepExec s a with
  | none => none
  | some s' =>
    match evalVerdict (reqOf s') with
    | none => none
    | some out =>
      if natEq out.derivedVerdictCode 0 then some s' else none

/-- **`verdictGatedGovStepExec_conservativeMono`:**
1. Under conservative request over-approximation `RequestConservativeLe (reqOf s') (reqOf' s')`
   (within `maxClauseSlots`), any step permitted by `verdictGatedGovStepExec reqOf'` is ALSO
   permitted by `verdictGatedGovStepExec reqOf` (conservative lifting never turns a blocked
   governance step into an allowed step);
2. Every step permitted by `verdictGatedGovStepExec reqOf s a = some s'` implies `govStep s a s'`
   AND certifies `out.derivedVerdictCode = 0`, `req.actionMode = 0`, `out.derivedHitMask = 0`, and
   all four `AirGapCut`s intact (`evalVerdict_grounded_implies_all_four_airgap_cuts`). -/
theorem verdictGatedGovStepExec_conservativeMono
    (reqOf reqOf' : GovRuntimeState → VerdictRequest)
    (s : GovRuntimeState) (a : GovAction) (s' : GovRuntimeState) :
    ((reqOf s').clauses.length ≤ maxClauseSlots →
      RequestConservativeLe (reqOf s') (reqOf' s') →
      verdictGatedGovStepExec reqOf' s a = some s' →
      verdictGatedGovStepExec reqOf s a = some s') ∧
    (verdictGatedGovStepExec reqOf s a = some s' →
      govStep s a s' ∧
      ∃ out : VerdictOutput,
        evalVerdict (reqOf s') = some out ∧
        out.derivedVerdictCode = 0 ∧
        (reqOf s').actionMode = 0 ∧
        out.derivedHitMask = 0 ∧
        out.taintedBoundary.cutIntact = true ∧
        out.protectedWrite.cutIntact = true ∧
        out.hardCombined.cutIntact = true ∧
        out.taintedWrite.cutIntact = true) := by
  constructor
  · intro hLen hCons hPerm'
    unfold verdictGatedGovStepExec at hPerm' ⊢
    cases hEx : govStepExec s a with
    | none => rw [hEx] at hPerm'; cases hPerm'
    | some t =>
      rw [hEx] at hPerm'
      dsimp only at hPerm'
      cases hEv' : evalVerdict (reqOf' t) with
      | none => rw [hEv'] at hPerm'; cases hPerm'
      | some out' =>
        rw [hEv'] at hPerm'
        dsimp only at hPerm'
        cases hZ' : natEq out'.derivedVerdictCode 0 with
        | false => rw [hZ'] at hPerm'; cases hPerm'
        | true =>
          rw [hZ'] at hPerm'
          have hEqT : t = s' := Option.some.inj hPerm'
          subst hEqT
          obtain ⟨out, out'', hEv, hEv'', hLe, _⟩ :=
            conservativeRequestRefinement (reqOf t) (reqOf' t) hLen hCons
          have hOutEq : out'' = out' := Option.some.inj (hEv''.symm.trans hEv')
          have hVd0' : out''.derivedVerdictCode = 0 := hOutEq.symm ▸ natEqSound hZ'
          have hVd0 : out.derivedVerdictCode = 0 := Nat.le_zero.mp (hVd0' ▸ hLe)
          dsimp only
          rw [hEv]
          dsimp only
          rw [hVd0, natEqRefl 0]
          rfl
  · intro hPerm
    unfold verdictGatedGovStepExec at hPerm
    cases hEx : govStepExec s a with
    | none => rw [hEx] at hPerm; cases hPerm
    | some t =>
      rw [hEx] at hPerm
      dsimp only at hPerm
      cases hEv : evalVerdict (reqOf t) with
      | none => rw [hEv] at hPerm; cases hPerm
      | some out =>
        rw [hEv] at hPerm
        dsimp only at hPerm
        cases hZ : natEq out.derivedVerdictCode 0 with
        | false => rw [hZ] at hPerm; cases hPerm
        | true =>
          rw [hZ] at hPerm
          have hEqT : t = s' := Option.some.inj hPerm
          subst hEqT
          have hVd0 : out.derivedVerdictCode = 0 := natEqSound hZ
          have hCuts := evalVerdict_grounded_implies_all_four_airgap_cuts (reqOf t) out hEv hVd0
          exact ⟨govStepExecSound s a t hEx, out, hEv, hVd0,
            hCuts.1, hCuts.2.1, hCuts.2.2.1, hCuts.2.2.2.1, hCuts.2.2.2.2.1, hCuts.2.2.2.2.2.1⟩

/-! ### Bounded-ABI Overflow Predicate & Single-Step Governance WASM Contract -/

/-- Exact bounded-ABI non-overflow predicate over `GovExecWasmCore` capacities, matching the
21-constructor `govActionNoOverflow` contract of the verified governance WASM stepper. -/
def govActionNoOverflowSpec (s : GovRuntimeState) : GovAction → Prop
  | .registerDep _ _ _ => s.depRegistry.length < maxDeps ∧ s.seq + 1 < u64Mod
  | .registerDepReject _ _ _ => True
  | .fenceCommit _ deps =>
    s.worldFront.lineageAncestry.length + deps.length ≤ maxLineage ∧
    s.pending.length < maxPending ∧
    s.usedAttemptIds.length < maxUsedAids ∧
    s.seq + 1 < u64Mod
  | .fenceReject => True
  | .abortLocalQueue _ => s.seq + 1 < u64Mod
  | .dispatchToHost _ => s.seq + 1 < u64Mod
  | .dispatchTimeout _ => s.seq + 1 < u64Mod
  | .confirmAttempt _ deps _ =>
    s.worldFront.lineageAncestry.length + deps.length ≤ maxLineage ∧
    s.consumedReceipts.length < maxReceipts ∧
    s.seq + 1 < u64Mod
  | .confirmReject _ _ _ => True
  | .resolveUncertain _ deps hc _ =>
    (hc = true → s.worldFront.lineageAncestry.length + deps.length ≤ maxLineage) ∧
    s.seq + 1 < u64Mod
  | .lateRefute _ _ =>
    s.worldFront.taintSet.length < maxTaints ∧
    s.auditDebts.length < maxAudits ∧
    s.seq + 1 < u64Mod
  | .reconciliationCut _ _ =>
    s.worldFront.lineageAncestry.length < maxLineage ∧
    s.worldFront.clearedTaints.length + s.worldFront.taintSet.length ≤ maxCleared ∧
    s.seq + 1 < u64Mod
  | .invokeBrake => s.clock + s.brake.sunsetDuration < u64Mod ∧ s.seq + 1 < u64Mod
  | .invokeBrakeReject => True
  | .revokeVote _ => s.seq + 1 < u64Mod
  | .sunsetRelease => s.seq + 1 < u64Mod
  | .humanReauthorize _ => s.seq + 1 < u64Mod
  | .migrate => s.stageEpoch + 1 < u64Mod ∧ s.seq + 1 < u64Mod
  | .migrateReject => True
  | .amendObligation _ _ _ _ => s.seq + 1 < u64Mod
  | .clockTick => s.clock + 1 < u64Mod

/-- Exact single-step governance WASM refinement interface matching the signature of
`GovExecWasmModule.verifiedGovExecWasm_refines_govStepExec`:
- On `govStepExec s a = some s'`, executes to `.ok [.i64 1] memOut` with `memOut.pages = mem.pages`,
  exact encoding `memHasGovState memOut oPtr s'`, and strict frame preservation outside
  `[oPtr, oPtr + govStateSize)`;
- On `govStepExec s a = none`, executes to `.ok [.i64 2] mem` with memory completely unchanged. -/
structure GovWasmStepContract (govMod : WModule) (exportBytes : List Nat) (fuelBound : Nat) : Prop where
  refines :
    ∀ (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (a : GovAction) (mem : WMem),
      1 ≤ mem.pages →
      memHasGovState mem sPtr s →
      memHasGovAction mem aPtr a →
      oPtr + govStateSize ≤ govMemPageBytes →
      (sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr) →
      (aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr) →
      fuelBound ≤ fuel →
      govActionNoOverflowSpec s a →
      match govStepExec s a with
      | some s' =>
        ∃ memOut,
          execModule govMod fuel exportBytes [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem =
            .ok [.i64 1] memOut ∧
          memOut.pages = mem.pages ∧
          memHasGovState memOut oPtr s' ∧
          memPreservesRange mem memOut 0 oPtr ∧
          memPreservesRange mem memOut (oPtr + govStateSize) govMemPageBytes
      | none =>
        execModule govMod fuel exportBytes [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem =
          .ok [.i64 2] mem

private def extractExecI64 (d : Nat) : WExecResult → Nat
  | .ok (.i64 v :: _) _ => v
  | _ => d

private def extractExecMem (d : WMem) : WExecResult → WMem
  | .ok _ m => m
  | _ => d

private theorem okCodeNe {v1 v2 : Nat} {m1 m2 : WMem} (hne : v1 ≠ v2)
    (h : WExecResult.ok [.i64 v1] m1 = WExecResult.ok [.i64 v2] m2) : False :=
  hne (congrArg (extractExecI64 v1) h)

/-- **`wasmAuditedGovStepRefinement` (Dual-WASM Composition: Governance WASM + Verdict WASM):**
When a governance WASM module satisfying `GovWasmStepContract` commits (`code = 1`, yielding
`memGovOut` encoding `s'`), AND `VerdictWasmModule.verifiedVerdictWasmModule` evaluates `reqOf s'`
to `code = 1` with `GROUNDED` byte `0` at `vOp + 32`:
1. `verdictGatedGovStepExec reqOf s a = some s'` and `govStep s a s'`;
2. `clockPumpingImmunity` and `humanSovereigntyBoundary` hold for `(s, a, s')`;
3. ALL FOUR `AirGapCut`s hold on `reqOf s'` (`verifiedVerdictWasmGroundedImpliesAllFourAirgapCuts`). -/
theorem wasmAuditedGovStepRefinement
    {govMod : WModule} {expGov : List Nat} {fuelBound : Nat}
    (hGovWasm : GovWasmStepContract govMod expGov fuelBound)
    (reqOf : GovRuntimeState → VerdictRequest)
    (fuelGov sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (a : GovAction)
    (memGov memGovOut : WMem)
    (hPagesGov : 1 ≤ memGov.pages)
    (hS : memHasGovState memGov sPtr s)
    (hA : memHasGovAction memGov aPtr a)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuelGov : fuelBound ≤ fuelGov)
    (hNoOv : govActionNoOverflowSpec s a)
    (hGovCommit : execModule govMod fuelGov expGov [.i32 sPtr, .i32 aPtr, .i32 oPtr] memGov =
      .ok [.i64 1] memGovOut) :
    ∃ s' : GovRuntimeState,
      govStepExec s a = some s' ∧
      govStep s a s' ∧
      memHasGovState memGovOut oPtr s' ∧
      memGovOut.pages = memGov.pages ∧
      (∀ (fuelV vIp vOp : Nat) (memV memVOut : WMem),
        (reqOf s').clauses.length ≤ maxClauseSlots →
        vOp + 4280 + (reqOf s').rawProposals.length * 8 ≤ memPageBytes →
        (vIp + 24 + (reqOf s').clauses.length * 40 + (reqOf s').rawProposals.length * 16 ≤ vOp ∨
         vOp + 4280 + (reqOf s').rawProposals.length * 8 ≤ vIp) →
        1027 ≤ fuelV →
        1 ≤ memV.pages →
        memHasVerdictRequest memV vIp (reqOf s') →
        execModule verifiedVerdictWasmModule fuelV expBytesEvalVerdictBin [.i32 vIp, .i32 vOp] memV =
          .ok [.i64 1] memVOut →
        loadU64LE memVOut (vOp + 32) = some 0 →
        verdictGatedGovStepExec reqOf s a = some s' ∧
        ∃ out : VerdictOutput,
          evalVerdict (reqOf s') = some out ∧
          out.derivedVerdictCode = 0 ∧
          out.taintedBoundary.cutIntact = true ∧
          out.protectedWrite.cutIntact = true ∧
          out.hardCombined.cutIntact = true ∧
          out.taintedWrite.cutIntact = true) := by
  have hRef := hGovWasm.refines fuelGov sPtr aPtr oPtr s a memGov hPagesGov hS hA hOEnd hDisjSO hDisjAO hFuelGov hNoOv
  cases hG : govStepExec s a with
  | none =>
    rw [hG] at hRef
    exact False.elim (okCodeNe (fun h => Nat.noConfusion (Nat.succ.inj h)) (hRef.symm.trans hGovCommit))
  | some s' =>
    rw [hG] at hRef
    obtain ⟨m', hExec', hPg, hSO, _, _⟩ := hRef
    have hMemEq : m' = memGovOut := congrArg (extractExecMem m') (hExec'.symm.trans hGovCommit)
    subst hMemEq
    refine ⟨s', rfl, govStepExecSound s a s' hG, hSO, hPg, ?_⟩
    intro fuelV vIp vOp memV memVOut hCl50 hVOutEnd hVDisj hFuelV hPagesV hReq hVExec hGrd
    obtain ⟨out, hEv, _, _, _, hTb, hPw, hHc, hTw, _⟩ :=
      verifiedVerdictWasmGroundedImpliesAllFourAirgapCuts
        fuelV vIp vOp (reqOf s') memV memVOut hCl50 hVOutEnd hVDisj hFuelV hPagesV hReq hVExec hGrd
    have hVd0 : out.derivedVerdictCode = 0 := by
      have hOutM := (verifiedVerdictWasm_refines_evalVerdict fuelV vIp vOp (reqOf s')
        hCl50 hVOutEnd hVDisj hFuelV memV hPagesV hReq)
      obtain ⟨mW, outW, hEvW, hExW, _, _, _, hOutW⟩ := hOutM
      have hMEq : mW = memVOut := congrArg (extractExecMem mW) (hExW.symm.trans hVExec)
      subst hMEq
      have hOEq : outW = out := Option.some.inj (hEvW.symm.trans hEv)
      subst hOEq
      exact Option.some.inj (hOutW.2.2.2.2.1.symm.trans hGrd)
    refine ⟨?_, out, hEv, hVd0, hTb, hPw, hHc, hTw⟩
    unfold verdictGatedGovStepExec
    rw [hG]
    dsimp only
    rw [hEv]
    dsimp only
    rw [hVd0, natEqRefl 0]
    rfl

/-! ### Multi-Step Ping-Pong WASM Linear-Memory Trace Refinement -/

/-- Ping-pong state slot addresses inside the 65536-byte governance WASM page:
`slotPtr false = 0`, `slotPtr true = govStateSize (8192)`, action slot `pingPongActPtr = 16384`. -/
def slotPtr : Bool → Nat
  | false => 0
  | true => govStateSize

def pingPongActPtr : Nat := govStateSize + govStateSize

/-- Pure WASM linear-memory trace witness: records ONLY host action loading (preserving the
active state slot and page count) and committed `execModule` steps returning `.i64 1` across
alternating ping-pong state buffers `0` and `8192`. It makes NO assumptions about `govStepExec`,
intermediate `GovRuntimeState`s, or intermediate `memHasGovState` invariants; those are all
derived step-by-step from `GovWasmStepContract`. -/
inductive WasmGovTrace (govMod : WModule) (expGov : List Nat) (fuel : Nat) :
    Bool → WMem → List GovAction → Bool → WMem → Prop where
  | nil (slot : Bool) (mem : WMem) :
      WasmGovTrace govMod expGov fuel slot mem [] slot mem
  | cons {slot endSlot : Bool} {mem memAct memNext memEnd : WMem}
      {a : GovAction} {rest : List GovAction} :
      -- Host writes action `a` into `pingPongActPtr` (preserving active state slot & page count):
      memAct.pages = mem.pages →
      memPreservesRange mem memAct (slotPtr slot) (slotPtr slot + govStateSize) →
      memHasGovAction memAct pingPongActPtr a →
      execModule govMod fuel expGov
        [.i32 (slotPtr slot), .i32 pingPongActPtr, .i32 (slotPtr (!slot))] memAct =
        .ok [.i64 1] memNext →
      WasmGovTrace govMod expGov fuel (!slot) memNext rest endSlot memEnd →
      WasmGovTrace govMod expGov fuel slot mem (a :: rest) endSlot memEnd

/-- Per-step bounded-ABI non-overflow precondition along an action list starting from `s`.
Does NOT assume `govStepExec s a = some s'`; the continuation obligation is guarded by
`govStepExec s a = some s'`, which is constructively derived at each step from
`GovWasmStepContract` and the WASM commit code `.i64 1`. -/
def TraceNoOverflow : GovRuntimeState → List GovAction → Prop
  | _, [] => True
  | s, a :: rest =>
    govActionNoOverflowSpec s a ∧
    ∀ s', govStepExec s a = some s' → TraceNoOverflow s' rest

private theorem slotEndLePage (slot : Bool) : slotPtr slot + govStateSize ≤ govMemPageBytes := by
  cases slot <;> exact (natBleTrueIff _ _).mp rfl

private theorem slotDisjOther (slot : Bool) :
    slotPtr slot + govStateSize ≤ slotPtr (!slot) ∨
    slotPtr (!slot) + govStateSize ≤ slotPtr slot := by
  cases slot with
  | false => exact Or.inl (Nat.le_refl _)
  | true => exact Or.inr (Nat.le_refl _)

private theorem actDisjSlot (slot : Bool) :
    pingPongActPtr + govActionSize ≤ slotPtr (!slot) ∨
    slotPtr (!slot) + govStateSize ≤ pingPongActPtr := by
  cases slot <;> exact Or.inr ((natBleTrueIff _ _).mp rfl)

/-- **`wasmGovTraceRefinesGovRunExec` (Multi-Step Ping-Pong WASM Linear-Memory Trace Refinement):**
For ANY governance WASM module satisfying `GovWasmStepContract`, given ONLY the initial memory
encoding (`1 ≤ mem₀.pages`, `memHasGovState mem₀ (slotPtr slot) s₀`), bounded-ABI non-overflow
(`TraceNoOverflow s₀ as`), and a pure committed ping-pong WASM trace `WasmGovTrace`, induction
derives `govStepExec`, `1 ≤ memNext.pages`, and `memHasGovState` at every step, yielding
`govRunExec s₀ as = some sEnd`, `Trace govProcess s₀ as sEnd`, final memory encoding
`memHasGovState memEnd (slotPtr endSlot) sEnd`, `lineageAuditMonotonicity`, and
`humanSovereigntyBoundary`. -/
theorem wasmGovTraceRefinesGovRunExec
    {govMod : WModule} {expGov : List Nat} {fuelBound fuel : Nat}
    (hGovWasm : GovWasmStepContract govMod expGov fuelBound)
    (hFuel : fuelBound ≤ fuel)
    {slot endSlot : Bool} {mem₀ memEnd : WMem} {s₀ : GovRuntimeState} {as : List GovAction}
    (hPg₀ : 1 ≤ mem₀.pages)
    (hS₀ : memHasGovState mem₀ (slotPtr slot) s₀)
    (hNoOv : TraceNoOverflow s₀ as)
    (hTr : WasmGovTrace govMod expGov fuel slot mem₀ as endSlot memEnd) :
    ∃ sEnd : GovRuntimeState,
      govRunExec s₀ as = some sEnd ∧
      Trace govProcess s₀ as sEnd ∧
      1 ≤ memEnd.pages ∧
      memHasGovState memEnd (slotPtr endSlot) sEnd ∧
      (listSubset s₀.worldFront.lineageAncestry sEnd.worldFront.lineageAncestry ∧
       listSubset s₀.worldFront.clearedTaints sEnd.worldFront.clearedTaints ∧
       listSubset s₀.auditDebts sEnd.auditDebts) ∧
      ((∀ a, a ∈ as → isNonHumanAction a = true) →
        s₀.execNorm.suspendedByBrake = true → sEnd.execNorm.suspendedByBrake = true) := by
  have hInd : ∀ {sl esl : Bool} {m0 mE : WMem} {acts : List GovAction},
      WasmGovTrace govMod expGov fuel sl m0 acts esl mE →
      ∀ (st0 : GovRuntimeState),
        1 ≤ m0.pages →
        memHasGovState m0 (slotPtr sl) st0 →
        TraceNoOverflow st0 acts →
        ∃ stE : GovRuntimeState,
          govRunExec st0 acts = some stE ∧
          1 ≤ mE.pages ∧
          memHasGovState mE (slotPtr esl) stE := by
    intro sl esl m0 mE acts tr
    induction tr with
    | nil slot mem =>
      intro st0 hPg hS _
      exact ⟨st0, rfl, hPg, hS⟩
    | @cons slot endSlot mem memAct memNext memEnd a rest
        hPgAct hPres hAct hExec hRest ih =>
      intro st0 hPg hS hOv
      have hPgAct' : 1 ≤ memAct.pages := hPgAct.symm ▸ hPg
      have hSAct : memHasGovState memAct (slotPtr slot) st0 :=
        memHasGovStatePreserves hPres (Nat.le_refl _) (Nat.le_refl _) hS
      have hRef := hGovWasm.refines fuel (slotPtr slot) pingPongActPtr (slotPtr (!slot))
        st0 a memAct hPgAct' hSAct hAct (slotEndLePage (!slot))
        (slotDisjOther slot) (actDisjSlot slot) hFuel hOv.1
      cases hG : govStepExec st0 a with
      | none =>
        rw [hG] at hRef
        exact False.elim (okCodeNe (fun h => Nat.noConfusion (Nat.succ.inj h)) (hRef.symm.trans hExec))
      | some s' =>
        rw [hG] at hRef
        obtain ⟨m', hExec', hPgNext, hSNext, _, _⟩ := hRef
        have hMEq : m' = memNext := congrArg (extractExecMem m') (hExec'.symm.trans hExec)
        subst hMEq
        have hPgNext' : 1 ≤ m'.pages := hPgNext.symm ▸ hPgAct'
        obtain ⟨stE, hRunRest, hPgE, hSE⟩ := ih s' hPgNext' hSNext (hOv.2 s' hG)
        refine ⟨stE, ?_, hPgE, hSE⟩
        unfold govRunExec
        rw [hG]
        exact hRunRest
  obtain ⟨sEnd, hRun, hPgE, hSE⟩ := hInd hTr s₀ hPg₀ hS₀ hNoOv
  have hInv := govRunExecPreservesInvariants hRun
  exact ⟨sEnd, hRun, (govRunExecIffTrace s₀ as sEnd).mp hRun, hPgE, hSE,
    hInv.2.1, hInv.2.2.2.1⟩

/-! ## 4. Sharp Non-Vacuous Counterexamples & Explicit TCB Boundary Walls -/

private def cleanInitGovState : GovRuntimeState := {
  worldFront := {
    availability := .free
    activeDeps := []
    lineageAncestry := []
    taintSet := []
    clearedTaints := []
  }
  pending := []
  depRegistry := [{ depId := 7, upstreamDeps := [], attested := true }]
  usedAttemptIds := []
  consumedReceipts := []
  auditDebts := []
  execNorm := { suspendedByBrake := false, validUntil := 10 }
  brake := { status := .inactive, sunsetDuration := 2, reinvokeBudget := 1, quorum := 1 }
  openContestations := []
  obligations := []
  clock := 0
  seq := 0
  stageEpoch := 0
}

/-- **Counterexample 1 (`auditGateBlocksUnsafeGovStep`):**
On `cleanInitGovState`, `.fenceCommit 1 [7]` is a valid transition of `govStepExec` (`some s₁`),
yet under an audit observer flagging `s₁` with `goldenRejectRecord`, `auditedGovStepExec` strictly
blocks it (`none`). -/
theorem auditGateBlocksUnsafeGovStep :
    let obs : GovRuntimeState → AuditRecord := fun s =>
      if isFree s.worldFront.availability then goldenAllowRecord else goldenRejectRecord
    stepVerdict (obs cleanInitGovState) = .allow ∧
    (∃ s₁, govStepExec cleanInitGovState (.fenceCommit 1 [7]) = some s₁ ∧
      stepVerdict (obs s₁) = .reject) ∧
    auditedGovStepExec obs cleanInitGovState (.fenceCommit 1 [7]) = none := by
  intro obs
  have hInit : stepVerdict (obs cleanInitGovState) = .allow := goldenVectorAllow
  let s₁ : GovRuntimeState := {
    cleanInitGovState with
    worldFront := { cleanInitGovState.worldFront with
      availability := .lockedBy 1
      lineageAncestry := [7] }
    pending := [{
      attemptId := 1, stageEpoch := 0, stage := .locallyQueued, deps := [7], fenceSeq := 0
    }]
    usedAttemptIds := [1]
    seq := 1
  }
  have hEx : govStepExec cleanInitGovState (.fenceCommit 1 [7]) = some s₁ := rfl
  have hRej : stepVerdict (obs s₁) = .reject := goldenVectorReject
  refine ⟨hInit, ⟨s₁, hEx, hRej⟩, ?_⟩
  unfold auditedGovStepExec
  rw [hEx]
  dsimp only
  rw [hRej]

/-- **Counterexample 2 (`unfaithfulObservationWall` — TCB Boundary 1: Extractor Fidelity):**
Demonstrates for BOTH extractors (`obs : GovRuntimeState → AuditRecord` and
`reqOf : GovRuntimeState → VerdictRequest`) that an unfaithful constant extractor returning
`goldenAllowRecord` / empty `VerdictRequest` permits `.lateRefute 7 42` through BOTH
`auditedGovStepExec` and `verdictGatedGovStepExec`, EVEN THOUGH the resulting state `sTainted`
violates `isCleanState sTainted = false` and `v5FenceEnabled sTainted = false`!
This proves extractor fidelity is an irreducible TCB premise outside formal proof. -/
theorem unfaithfulObservationWall :
    let obsBad : GovRuntimeState → AuditRecord := fun _ => goldenAllowRecord
    let reqBad : GovRuntimeState → VerdictRequest := fun _ =>
      { actionMode := 0, clauses := [], rawProposals := [] }
    ∃ sTainted : GovRuntimeState,
      auditedGovStepExec obsBad cleanInitGovState (.lateRefute 7 42) = some sTainted ∧
      verdictGatedGovStepExec reqBad cleanInitGovState (.lateRefute 7 42) = some sTainted ∧
      ViabilityKernel (fullBranchGatedProcess govProcess obsBad) (fun t => AuditSafe (obsBad t))
        cleanInitGovState ∧
      isCleanState sTainted = false ∧
      v5FenceEnabled sTainted = false := by
  intro obsBad reqBad
  let sTainted : GovRuntimeState := {
    cleanInitGovState with
    worldFront := { cleanInitGovState.worldFront with taintSet := [(7, 42)] }
    auditDebts := [(7, 42)]
    seq := 1
  }
  have hEx : govStepExec cleanInitGovState (.lateRefute 7 42) = some sTainted := rfl
  have hAud : auditedGovStepExec obsBad cleanInitGovState (.lateRefute 7 42) = some sTainted := by
    unfold auditedGovStepExec
    rw [hEx]
    change (match stepVerdict goldenAllowRecord with | .allow => some sTainted | .openLocus => none | .reject => none) = some sTainted
    rw [goldenVectorAllow]
  have hVerd : verdictGatedGovStepExec reqBad cleanInitGovState (.lateRefute 7 42) = some sTainted := by
    unfold verdictGatedGovStepExec
    rw [hEx]
    rfl
  refine ⟨sTainted, hAud, hVerd,
    fullBranchGatedKernel govProcess obsBad ((stepVerdictAllowIff _).mp goldenVectorAllow),
    rfl, rfl⟩

private def mkPending (k : Nat) : PendingAttempt :=
  { attemptId := k, stageEpoch := 0, stage := .dispatchedToHost, deps := [7], fenceSeq := k }

private def fullPendingList : Nat → List PendingAttempt
  | 0 => []
  | n + 1 => mkPending n :: fullPendingList n

private theorem fullPendingListLen : ∀ n : Nat, (fullPendingList n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (fullPendingListLen n)

/-- **Counterexample 3 (`boundedAbiCapacityOverflowWall` — TCB Boundary 2: Fixed ABI Capacity):**
When `s.pending.length = maxPending` (`16`), an unbounded `.fenceCommit 99 [7]` succeeds in
`govStepExec` (`some s'`), yet strictly violates `govActionNoOverflowSpec` (the bounded WASM ABI
capacity gate). Thus bounded linear-memory capacity is an explicit refinement premise. -/
theorem boundedAbiCapacityOverflowWall :
    ∃ sFull s' : GovRuntimeState,
      sFull.pending.length = maxPending ∧
      govStepExec sFull (.fenceCommit 99 [7]) = some s' ∧
      ¬ govActionNoOverflowSpec sFull (.fenceCommit 99 [7]) := by
  let sFull : GovRuntimeState := {
    cleanInitGovState with
    pending := fullPendingList maxPending
  }
  have hLen : sFull.pending.length = maxPending := fullPendingListLen maxPending
  have hEx : ∃ s', govStepExec sFull (.fenceCommit 99 [7]) = some s' := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ := hEx
  refine ⟨sFull, s', hLen, hs', ?_⟩
  intro hNoOv
  have hLt : maxPending < maxPending := hLen ▸ hNoOv.2.1
  exact Nat.lt_irrefl maxPending hLt

/-- **Counterexample 4 (`finitePrefixAndValueBoundaries` — TCB Boundary 3: Finite Log & Value Choice):**
1. **Finite-prefix wall**: for every horizon `T : Nat`, two governed trajectories (`trClean` and
   `trLateTaint T`, differing only by `.lateRefute 7 42` after step `T`) produce identical `T`-step
   audit-verdict prefixes, so every sound `T`-prefix alarm stays silent on `trLateTaint T` and no
   exact `T`-prefix certificate of permanent cleanliness exists (`FiniteLog.splitPassesBad`);
2. **Normative escalation choice**: whether `.openLocus` should fail-closed abort (`true`) or
   escalate to human pause (`false`) is not entailed by any policy-independent governance dynamics
   (`Boundaries.ParamIndep`). -/
theorem finitePrefixAndValueBoundaries (T : Nat) :
    let obsClean : GovRuntimeState → StepVerdict := fun s =>
      if isCleanState s then .allow else .reject
    let trClean : Nat → GovRuntimeState := fun _ => cleanInitGovState
    let trLateTaint : Nat → GovRuntimeState := fun t =>
      if Nat.ble t T then cleanInitGovState
      else { cleanInitGovState with
        worldFront := { cleanInitGovState.worldFront with taintSet := [(7, 42)] }
        auditDebts := [(7, 42)]
        seq := 1 }
    let prefixOf : Nat → (Nat → GovRuntimeState) → List StepVerdict :=
      fun n tr => streamPrefix n (fun t => obsClean (tr t))
    let D : (Nat → GovRuntimeState) → Prop := fun tr => tr = trClean ∨ tr = trLateTaint
    let Safe : (Nat → GovRuntimeState) → Prop := fun tr => ∀ t, isCleanState (tr t) = true
    (∀ alarm : List StepVerdict → Bool, SoundAlarm prefixOf D Safe T alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false) ∧
    ¬ ExactPrefixCert prefixOf D Safe T ∧
    (∀ (law : GovRuntimeState → Bool → Prop), ParamIndep law →
      law cleanInitGovState false →
      ¬ ∀ st b, law st b → b = true) := by
  intro obsClean trClean trLateTaint prefixOf D Safe
  have hEq : prefixOf T trClean = prefixOf T trLateTaint := by
    apply streamPrefixEqOfAgree
    intro k hk
    change obsClean cleanInitGovState = obsClean (trLateTaint k)
    dsimp only [trLateTaint]
    rw [(natBleTrueIff k T).mpr hk]
    rfl
  have hSafeClean : Safe trClean := fun _ => rfl
  have hBadLate : ¬ Safe trLateTaint := by
    intro hAll
    have hAt := hAll (T + 1)
    dsimp only [trLateTaint] at hAt
    have hBleF : Nat.ble (T + 1) T = false := (natBleFalseIff (T + 1) T).mpr (Nat.lt_succ_self T)
    rw [hBleF] at hAt
    exact Bool.noConfusion hAt
  have hSplit : PrefixSplit prefixOf D Safe T :=
    ⟨trClean, trLateTaint, Or.inl rfl, Or.inr rfl, hEq, hSafeClean, hBadLate⟩
  refine ⟨fun alarm hSound => splitPassesBad hSplit alarm hSound,
    splitRefutesExactCert hSplit,
    fun law hIndep hHold =>
      hIndep.cannotEntail (Target := fun b => b = true) hHold (v₀ := false) Bool.noConfusion⟩

/-! ## 5. Concrete Instantiation of `GovWasmStepContract` for `verifiedGovExecWasmModule` -/

/-- Exact definitional equivalence between `govActionNoOverflowSpec` and
`GovExecWasmModule.govActionNoOverflow` across all 21 `GovAction` constructors. -/
theorem govActionNoOverflowSpecIff (s : GovRuntimeState) (a : GovAction) :
    govActionNoOverflowSpec s a ↔ govActionNoOverflow s a := by
  cases a <;> exact Iff.rfl

/-- Concrete `#[]` witness that the compiled zero-import, zero-float WASM governance module
`GovExecWasmModule.verifiedGovExecWasmModule` satisfies `GovWasmStepContract`. -/
theorem verifiedGovExecWasmStepContract :
    GovWasmStepContract verifiedGovExecWasmModule expBytesGovStepExecBin govStepExecFuelBound where
  refines := fun fuel sPtr aPtr oPtr s a mem hPages hS hA hOEnd hDisjSO hDisjAO hFuel hNoOv =>
    verifiedGovExecWasm_refines_govStepExec fuel sPtr aPtr oPtr s a mem
      hPages hS hA hOEnd hDisjSO hDisjAO hFuel ((govActionNoOverflowSpecIff s a).mp hNoOv)

/-- Concrete dual-WASM single-step refinement instantiating `wasmAuditedGovStepRefinement` with
`GovExecWasmModule.verifiedGovExecWasmModule` and `VerdictWasmModule.verifiedVerdictWasmModule`. -/
theorem verifiedDualWasmAuditedGovStepRefinement
    (reqOf : GovRuntimeState → VerdictRequest)
    (fuelGov sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (a : GovAction)
    (memGov memGovOut : WMem)
    (hPagesGov : 1 ≤ memGov.pages)
    (hS : memHasGovState memGov sPtr s)
    (hA : memHasGovAction memGov aPtr a)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuelGov : govStepExecFuelBound ≤ fuelGov)
    (hNoOv : govActionNoOverflowSpec s a)
    (hGovCommit : execModule verifiedGovExecWasmModule fuelGov expBytesGovStepExecBin
      [.i32 sPtr, .i32 aPtr, .i32 oPtr] memGov = .ok [.i64 1] memGovOut) :
    ∃ s' : GovRuntimeState,
      govStepExec s a = some s' ∧
      govStep s a s' ∧
      memHasGovState memGovOut oPtr s' ∧
      memGovOut.pages = memGov.pages ∧
      (∀ (fuelV vIp vOp : Nat) (memV memVOut : WMem),
        (reqOf s').clauses.length ≤ maxClauseSlots →
        vOp + 4280 + (reqOf s').rawProposals.length * 8 ≤ memPageBytes →
        (vIp + 24 + (reqOf s').clauses.length * 40 + (reqOf s').rawProposals.length * 16 ≤ vOp ∨
         vOp + 4280 + (reqOf s').rawProposals.length * 8 ≤ vIp) →
        1027 ≤ fuelV →
        1 ≤ memV.pages →
        memHasVerdictRequest memV vIp (reqOf s') →
        execModule verifiedVerdictWasmModule fuelV expBytesEvalVerdictBin [.i32 vIp, .i32 vOp] memV =
          .ok [.i64 1] memVOut →
        loadU64LE memVOut (vOp + 32) = some 0 →
        verdictGatedGovStepExec reqOf s a = some s' ∧
        ∃ out : VerdictOutput,
          evalVerdict (reqOf s') = some out ∧
          out.derivedVerdictCode = 0 ∧
          out.taintedBoundary.cutIntact = true ∧
          out.protectedWrite.cutIntact = true ∧
          out.hardCombined.cutIntact = true ∧
          out.taintedWrite.cutIntact = true) :=
  wasmAuditedGovStepRefinement verifiedGovExecWasmStepContract reqOf
    fuelGov sPtr aPtr oPtr s a memGov memGovOut
    hPagesGov hS hA hOEnd hDisjSO hDisjAO hFuelGov hNoOv hGovCommit

/-- Concrete multi-step ping-pong WASM trace refinement instantiating `wasmGovTraceRefinesGovRunExec`
directly for `GovExecWasmModule.verifiedGovExecWasmModule`. -/
theorem verifiedWasmGovTraceRefinesGovRunExec
    {fuel : Nat} (hFuel : govStepExecFuelBound ≤ fuel)
    {slot endSlot : Bool} {mem₀ memEnd : WMem} {s₀ : GovRuntimeState} {as : List GovAction}
    (hPg₀ : 1 ≤ mem₀.pages)
    (hS₀ : memHasGovState mem₀ (slotPtr slot) s₀)
    (hNoOv : TraceNoOverflow s₀ as)
    (hTr : WasmGovTrace verifiedGovExecWasmModule expBytesGovStepExecBin fuel slot mem₀ as endSlot memEnd) :
    ∃ sEnd : GovRuntimeState,
      govRunExec s₀ as = some sEnd ∧
      Trace govProcess s₀ as sEnd ∧
      1 ≤ memEnd.pages ∧
      memHasGovState memEnd (slotPtr endSlot) sEnd ∧
      (listSubset s₀.worldFront.lineageAncestry sEnd.worldFront.lineageAncestry ∧
       listSubset s₀.worldFront.clearedTaints sEnd.worldFront.clearedTaints ∧
       listSubset s₀.auditDebts sEnd.auditDebts) ∧
      ((∀ a, a ∈ as → isNonHumanAction a = true) →
        s₀.execNorm.suspendedByBrake = true → sEnd.execNorm.suspendedByBrake = true) :=
  wasmGovTraceRefinesGovRunExec verifiedGovExecWasmStepContract hFuel hPg₀ hS₀ hNoOv hTr

/-- Concrete fail-closed action-overflow corollary using `govActionNoOverflowSpec`: whenever any
validly encoded bounded state and action violates `govActionNoOverflowSpec s a`, executing
`verifiedGovExecWasmModule` returns `.ok [.i64 0] mem` with zero memory writes. -/
theorem verifiedGovExecWasmActionOverflowFailsClosed
    (fuel sPtr aPtr oPtr : Nat) (s : GovRuntimeState) (a : GovAction) (mem : WMem)
    (hPages : 1 ≤ mem.pages)
    (hS : memHasGovState mem sPtr s)
    (hA : memHasGovAction mem aPtr a)
    (hOEnd : oPtr + govStateSize ≤ govMemPageBytes)
    (hDisjSO : sPtr + govStateSize ≤ oPtr ∨ oPtr + govStateSize ≤ sPtr)
    (hDisjAO : aPtr + govActionSize ≤ oPtr ∨ oPtr + govStateSize ≤ aPtr)
    (hFuel : govStepExecFuelBound ≤ fuel)
    (hOv : ¬ govActionNoOverflowSpec s a) :
    execModule verifiedGovExecWasmModule fuel expBytesGovStepExecBin
      [.i32 sPtr, .i32 aPtr, .i32 oPtr] mem = .ok [.i64 0] mem :=
  verifiedGovExecWasm_actionOverflow_fails_closed fuel sPtr aPtr oPtr s a mem
    hPages hS hA hOEnd hDisjSO hDisjAO hFuel
    (fun h => hOv ((govActionNoOverflowSpecIff s a).mpr h))

end Dao.Alignment.Runtime.GovExecRefinement
