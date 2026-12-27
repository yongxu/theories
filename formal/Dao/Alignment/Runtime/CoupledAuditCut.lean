import Dao.Core.Kernel.FiniteLog
import Dao.Alignment.Runtime.AuditGuard
import Dao.Alignment.Runtime.GatedRuntime

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Coupled Runtime Audit & Dynamic Non-Root `policySpawn` Cut Gate

**Main theorem.** `coupledTraceVerdictKeepsOut`: If the coupled trace verdict allows
`(audit, before ++ c :: after)`, then `audit` satisfies all 12 runtime invariants (`AuditSafe`),
snapshot `c.toDynConfig` satisfies `DynamicWriteGraph.DynWellFormed`, and every node reached
by policy writes or non-root `policySpawn` taint up to `c` (including across deleted edges)
lies strictly outside `c.shieldMask`.
**Main theorem.** `statefulCoupledKernel`: Starting from an initially admitted state, the
all-branch stateful process advancing cumulative taint via `nextTaintNodesV2` keeps every
reachable state inside the `ViabilityKernel` of `AuditSafe`, `DynWellFormed`, `AirGapCut`,
and cumulative historical taint isolation across arbitrary step counts.

Couples `AuditGuard`'s 12-check `stepVerdict` with `WireNodeCertV2`'s non-vacuous
cumulative-taint dynamic cut checker (`checkDynamicTraceCutV2` / `checkDynamicTraceCutV2From`)
and lifts the coupled gate to all-branch and stateful-taint gated processes.

**Source → Transformation → Cost ledger:**
- **Source:** Caller-supplied `AuditRecord` (12 runtime check inputs) and `WireNodeCertV2`
  snapshots (explicit `policyMask`, `taintedMask` including non-root `policySpawn`,
  `shieldMask`, `edges`, `anchor`, `numNodes`), plus an external physical transition
  relation `P : Process S A` and observation map `obs`.
- **Transformation:** `combineVerdict` joins `stepVerdict` with the Boolean cut check
  (strictly rejecting on cut failure, never downgrading `.reject` or `.openLocus`);
  `coupledFullBranchGatedProcess` quantifies over all physical successors of `(s, a)`;
  `statefulCoupledProcess` carries `taint : List Nat` forward via `nextTaintNodesV2`.
- **Cost:** Per-step evaluation of all 12 checks plus `checkSnapshotV2` /
  `checkDynamicTraceCutV2` (graph closure bounded by `c.numNodes` hops per snapshot);
  stateful runs carry the growing `taint : List Nat` list; all-branch gating may block
  mixed actions whenever any physical successor fails.

**Honest Scope:**
All soundness guarantees are strictly relative to the caller-supplied `AuditRecord` and
`WireNodeCertV2` snapshots and the external fidelity of `obs`. Checking caller-supplied
snapshots cannot detect an unobserved out-of-band field (`unobservedOutOfBandFieldIndistinguishable`)
or future snapshot rejections arriving strictly after horizon `T` (`coupledHorizonPrefixSplit`),
and host/OS/WASM/compiler TCB enforcement remains
outside Lean. Notice also that `DynamicTraceValidV2From` / `SnapshotV2Safe` expose existential
`Nonempty (AirGapCut ...)`, whereas `coupledTraceVerdictPinnedShieldCut` constructively
pins `cut.shielded = (fun y => bitAt c.shieldMask y = true)` directly from `checkCutMask`,
closing the mask-pinning gap at accepted trace snapshots. `coupledGatedPassIffLiveKernel`
characterizes the exact `coupledTraceVerdict = .allow` kernel while
`coupledGatedPassImpliesSafeLiveKernel` derives the weaker `CoupledTraceSafe` kernel as a
sound forward corollary.
-/

namespace Dao.Alignment.Runtime.CoupledAuditCut

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel (CanStep)
open Dao.Core.Kernel.FiniteLog (PrefixSplit splitPassesBad splitRefutesExactCert streamPrefix streamPrefixEqOfAgree)
open Dao.Core.Structure.DynamicWriteGraph (DynWellFormed)
open Dao.Alignment.Runtime.BitArithmetic (bitAt)
open Dao.Alignment.Runtime.AuditGuard
open Dao.Alignment.Runtime.GatedRuntime

universe u v

/-! ## 1. Coupled Records & Non-Downgrading Verdicts -/

/-- Couples a 12-check `AuditRecord` with a non-empty `WireNodeCertV2` dynamic trace. -/
structure CoupledAuditRecord where
  audit : AuditRecord
  trace : List WireNodeCertV2

/-- Couples a 12-check `AuditRecord` with cumulative prior taint and the current snapshot. -/
structure CoupledSnapshotRecord where
  audit : AuditRecord
  prevTaint : List Nat
  cert : WireNodeCertV2

private def boolToVerdict (b : Bool) : StepVerdict :=
  if b then .allow else .reject

/-- Joint verdict over `(audit, trace)`: rejects on cut failure and never downgrades
`.reject` or `.openLocus` from `stepVerdict`. -/
def coupledTraceVerdict (rec : CoupledAuditRecord) : StepVerdict :=
  combineVerdict (stepVerdict rec.audit) (boolToVerdict (checkDynamicTraceCutV2 rec.trace))

/-- Joint verdict over `(audit, prevTaint, cert)`: evaluates `checkDynamicTraceCutV2From`
on `[cert]` relative to `prevTaint`, rejecting on cut failure and never downgrading
`.reject` or `.openLocus`. -/
def coupledSnapshotVerdict (rec : CoupledSnapshotRecord) : StepVerdict :=
  combineVerdict (stepVerdict rec.audit)
    (boolToVerdict (checkDynamicTraceCutV2From rec.prevTaint [rec.cert]))

/-- Semantic safety invariant for a `CoupledAuditRecord`. -/
def CoupledTraceSafe (rec : CoupledAuditRecord) : Prop :=
  AuditSafe rec.audit ∧ rec.trace ≠ [] ∧ DynamicTraceValidV2From [] rec.trace

/-- Semantic safety invariant for a `CoupledSnapshotRecord`. -/
def CoupledSnapshotSafe (rec : CoupledSnapshotRecord) : Prop :=
  AuditSafe rec.audit ∧ SnapshotV2Safe rec.prevTaint rec.cert

/-! ## 2. Non-Downgrade, Non-Vacuity & Soundness Theorems -/

theorem coupledTraceVerdictOfAuditReject (rec : CoupledAuditRecord)
    (h : stepVerdict rec.audit = .reject) :
    coupledTraceVerdict rec = .reject :=
  combineVerdictRejectOfLeft h

theorem coupledTraceVerdictOfAuditOpenLocus (rec : CoupledAuditRecord)
    (h : stepVerdict rec.audit = .openLocus) :
    coupledTraceVerdict rec = .openLocus ∨ coupledTraceVerdict rec = .reject := by
  unfold coupledTraceVerdict boolToVerdict
  rw [h]
  cases checkDynamicTraceCutV2 rec.trace with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

theorem coupledTraceVerdictOfCutFail (rec : CoupledAuditRecord)
    (h : checkDynamicTraceCutV2 rec.trace = false) :
    coupledTraceVerdict rec = .reject := by
  unfold coupledTraceVerdict boolToVerdict
  rw [h]
  exact combineVerdictRejectOfRight rfl

theorem coupledSnapshotVerdictOfAuditReject (rec : CoupledSnapshotRecord)
    (h : stepVerdict rec.audit = .reject) :
    coupledSnapshotVerdict rec = .reject :=
  combineVerdictRejectOfLeft h

theorem coupledSnapshotVerdictOfAuditOpenLocus (rec : CoupledSnapshotRecord)
    (h : stepVerdict rec.audit = .openLocus) :
    coupledSnapshotVerdict rec = .openLocus ∨ coupledSnapshotVerdict rec = .reject := by
  unfold coupledSnapshotVerdict boolToVerdict
  rw [h]
  cases checkDynamicTraceCutV2From rec.prevTaint [rec.cert] with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

theorem coupledSnapshotVerdictOfCutFail (rec : CoupledSnapshotRecord)
    (h : checkDynamicTraceCutV2From rec.prevTaint [rec.cert] = false) :
    coupledSnapshotVerdict rec = .reject := by
  unfold coupledSnapshotVerdict boolToVerdict
  rw [h]
  exact combineVerdictRejectOfRight rfl

/-- Non-vacuity: an empty `WireNodeCertV2` trace is strictly `.reject`ed regardless of `audit`. -/
theorem coupledTraceVerdictEmptyRejected (audit : AuditRecord) :
    coupledTraceVerdict ⟨audit, []⟩ = .reject :=
  coupledTraceVerdictOfCutFail ⟨audit, []⟩ checkDynamicTraceCutV2EmptyFalse

/-- Exact decomposition of `coupledSnapshotVerdict = .allow`. -/
theorem coupledSnapshotVerdictAllowDecomp (rec : CoupledSnapshotRecord) :
    coupledSnapshotVerdict rec = .allow ↔
      stepVerdict rec.audit = .allow ∧
      checkDynamicTraceCutV2From rec.prevTaint [rec.cert] = true := by
  unfold coupledSnapshotVerdict boolToVerdict
  exact (combineVerdictAllowIff _ _).trans
    ⟨fun ⟨hA, hC⟩ => ⟨hA, (ifBoolAllowIff _).mp hC⟩,
     fun ⟨hA, hC⟩ => ⟨hA, (ifBoolAllowIff _).mpr hC⟩⟩

/-- Exact decomposition of `coupledTraceVerdict = .allow`. -/
theorem coupledTraceVerdictAllowDecomp (rec : CoupledAuditRecord) :
    coupledTraceVerdict rec = .allow ↔
      stepVerdict rec.audit = .allow ∧
      checkDynamicTraceCutV2 rec.trace = true := by
  unfold coupledTraceVerdict boolToVerdict
  exact (combineVerdictAllowIff _ _).trans
    ⟨fun ⟨hA, hC⟩ => ⟨hA, (ifBoolAllowIff _).mp hC⟩,
     fun ⟨hA, hC⟩ => ⟨hA, (ifBoolAllowIff _).mpr hC⟩⟩

/-- Soundness for single coupled snapshots: `.allow` implies `AuditSafe` and
`SnapshotV2Safe` (bounded edges, `DynWellFormed`, `Nonempty (AirGapCut ...)`,
`¬ WriteClosure ...`, and cumulative non-root `policySpawn` taint isolation). -/
theorem coupledSnapshotVerdictAllowSound (rec : CoupledSnapshotRecord)
    (hAllow : coupledSnapshotVerdict rec = .allow) :
    CoupledSnapshotSafe rec := by
  have ⟨hAud, hCut⟩ := (coupledSnapshotVerdictAllowDecomp rec).mp hAllow
  exact ⟨(stepVerdictAllowIff rec.audit).mp hAud,
    (checkDynamicTraceCutV2FromSound rec.prevTaint [rec.cert] hCut).2⟩

/-- Soundness for coupled traces: `.allow` implies `AuditSafe`, non-empty trace, and
full `DynamicTraceValidV2From [] rec.trace`. -/
theorem coupledTraceVerdictAllowSound (rec : CoupledAuditRecord)
    (hAllow : coupledTraceVerdict rec = .allow) :
    CoupledTraceSafe rec := by
  have ⟨hAud, hCut⟩ := (coupledTraceVerdictAllowDecomp rec).mp hAllow
  have ⟨hNe, hValid⟩ := checkDynamicTraceCutV2Sound rec.trace hCut
  exact ⟨(stepVerdictAllowIff rec.audit).mp hAud, hNe, hValid⟩

/-- Per-snapshot isolation corollary: for every split `before ++ c :: after` accepted by
`coupledTraceVerdict`, `AuditSafe audit` and `DynWellFormed c.toDynConfig` hold, and every
node reached via `ReachedAfterV2` (including non-root `policySpawn` taint and deleted edges)
lies strictly outside `c.shieldMask`. -/
theorem coupledTraceVerdictKeepsOut {audit : AuditRecord}
    {before after : List WireNodeCertV2} {c : WireNodeCertV2}
    (hAllow : coupledTraceVerdict ⟨audit, before ++ c :: after⟩ = .allow) :
    AuditSafe audit ∧
    DynWellFormed c.toDynConfig ∧
    (∀ y, ReachedAfterV2 (fun _ => False) (before ++ [c]) y →
      bitAt c.shieldMask y = true → False) := by
  have ⟨hAud, hCut⟩ := (coupledTraceVerdictAllowDecomp ⟨audit, before ++ c :: after⟩).mp hAllow
  have ⟨hWf, hKeep⟩ := checkedTraceV2KeepsOut hCut
  exact ⟨(stepVerdictAllowIff audit).mp hAud, hWf, hKeep⟩

private theorem boolAndTrueIff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem checkSnapshotV2CutMask {c : WireNodeCertV2} {taint : List Nat}
    (hOk : checkSnapshotV2 c taint = true) : checkCutMask c.toCert = true := by
  unfold checkSnapshotV2 at hOk
  exact (boolAndTrueIff.mp (boolAndTrueIff.mp (boolAndTrueIff.mp
    (boolAndTrueIff.mp (boolAndTrueIff.mp hOk).1).1).1).1).1

private theorem checkedTraceV2CutMaskFrom :
    ∀ (before : List WireNodeCertV2) (prevTaint : List Nat)
      {c : WireNodeCertV2} {after : List WireNodeCertV2},
      checkDynamicTraceCutV2From prevTaint (before ++ c :: after) = true →
      checkCutMask c.toCert = true
  | [], prevTaint, c, [], hOk => by
    unfold checkDynamicTraceCutV2From at hOk
    exact checkSnapshotV2CutMask hOk
  | [], prevTaint, c, _ :: _, hOk => by
    unfold checkDynamicTraceCutV2From at hOk
    exact checkSnapshotV2CutMask
      (boolAndTrueIff.mp (boolAndTrueIff.mp (boolAndTrueIff.mp
        (boolAndTrueIff.mp (boolAndTrueIff.mp hOk).1).1).1).1).1
  | c₁ :: [], prevTaint, c, after, hOk => by
    unfold checkDynamicTraceCutV2From at hOk
    exact checkedTraceV2CutMaskFrom [] (nextTaintNodesV2 c₁ prevTaint) (boolAndTrueIff.mp hOk).2
  | c₁ :: c₂ :: rest, prevTaint, c, after, hOk => by
    unfold checkDynamicTraceCutV2From at hOk
    exact checkedTraceV2CutMaskFrom (c₂ :: rest) (nextTaintNodesV2 c₁ prevTaint)
      (boolAndTrueIff.mp hOk).2

/-- **Explicit Bitmask-Pinned Cut Theorem (`coupledTraceVerdictPinnedShieldCut`):**
If `coupledTraceVerdict` allows `(audit, before ++ c :: after)`, then `AuditSafe audit` and
`DynWellFormed c.toDynConfig` hold, AND there is an explicit `AirGapCut` whose `shielded`
predicate is **definitionally** `fun y => bitAt c.shieldMask y = true`, excluding all nodes
reached via `ReachedAfterV2` (including non-root `policySpawn` taint and deleted edges) and
refuting `WriteClosure` to `c.anchor`. Closes the gap between existential
`Nonempty (AirGapCut ...)` in `DynamicTraceValidV2From` and the executable `c.shieldMask` check. -/
theorem coupledTraceVerdictPinnedShieldCut {audit : AuditRecord}
    {before after : List WireNodeCertV2} {c : WireNodeCertV2}
    (hAllow : coupledTraceVerdict ⟨audit, before ++ c :: after⟩ = .allow) :
    AuditSafe audit ∧
    DynWellFormed c.toDynConfig ∧
    ∃ cut : AirGapCut c.toGraph
        (fun v => v < c.numNodes ∧ bitAt c.policyMask v = true) c.anchor,
      cut.shielded = (fun y => bitAt c.shieldMask y = true) ∧
      (∀ y, ReachedAfterV2 (fun _ => False) (before ++ [c]) y → cut.shielded y → False) ∧
      ¬ WriteClosure c.toGraph
        (fun v => v < c.numNodes ∧ bitAt c.policyMask v = true) c.anchor := by
  have ⟨hAud, hCutOk⟩ := (coupledTraceVerdictAllowDecomp ⟨audit, before ++ c :: after⟩).mp hAllow
  have ⟨hWf, hKeep⟩ := checkedTraceV2KeepsOut hCutOk
  have hMask : checkCutMask c.toCert = true :=
    checkedTraceV2CutMaskFrom before [] hCutOk
  unfold checkCutMask at hMask
  have ⟨h1, hBack⟩ := boolAndTrueIff.mp hMask
  have ⟨h2, hDisj⟩ := boolAndTrueIff.mp h1
  have ⟨_, hAnchShield⟩ := boolAndTrueIff.mp h2
  let cut : AirGapCut c.toGraph
      (fun v => v < c.numNodes ∧ bitAt c.policyMask v = true) c.anchor := {
    shielded := fun y => bitAt c.shieldMask y = true
    anchorIn := hAnchShield
    policyDisjoint := fun v ⟨hVLt, hPol⟩ hSh =>
      Dao.Alignment.Runtime.BitArithmetic.masksDisjointBitsSound
        c.numNodes c.policyMask c.shieldMask v hDisj hVLt ⟨hPol, hSh⟩
    backwardClosed := fun v hSh u hEdge =>
      (allBackwardClosedSound c.numNodes c.shieldMask c.edges u v hBack hEdge hSh).2
  }
  exact ⟨(stepVerdictAllowIff audit).mp hAud, hWf,
    ⟨cut, rfl, hKeep, airgapCutPreservesExternalPassthrough cut⟩⟩

/-! ## 3. All-Branch Coupled Gated Process -/

/-- All-branch coupled physical action gate: action `a` at `s` is permitted only if
every physical successor `t'` of `(s, a)` satisfies `coupledTraceVerdict (obs t') = .allow`. -/
def coupledFullBranchGatedProcess {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → CoupledAuditRecord) : Process S A where
  step s a t := P.step s a t ∧ ∀ t', P.step s a t' → coupledTraceVerdict (obs t') = .allow

theorem coupledFullBranchGatedActionAllOutcomesSafe {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → CoupledAuditRecord)
    {s : S} {a : A} {t : S}
    (hStep : (coupledFullBranchGatedProcess P obs).step s a t) :
    ∀ t', P.step s a t' → CoupledTraceSafe (obs t') :=
  fun t' hPT' => coupledTraceVerdictAllowSound (obs t') (hStep.2 t' hPT')

/-- Starting from an initially admitted state, the all-branch coupled gated process keeps
every reachable state inside the `ViabilityKernel` of `CoupledTraceSafe`. -/
theorem coupledFullBranchGatedKernel {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → CoupledAuditRecord)
    {s₀ : S} (hInit : coupledTraceVerdict (obs s₀) = .allow) :
    ViabilityKernel (coupledFullBranchGatedProcess P obs)
      (fun t => CoupledTraceSafe (obs t)) s₀ := by
  refine ViabilityCert.kernel (K := fun t => coupledTraceVerdict (obs t) = .allow)
    ⟨fun s hs => coupledTraceVerdictAllowSound (obs s) hs, ?_⟩ hInit
  intro _ _ _ hStep _
  exact hStep.2 _ hStep.1

/-- Under all-branch liveness, `coupledTraceVerdict (obs s) = .allow` holds iff `s` lies in
the live `ViabilityKernel` of admitted states. (See Honest Scope docstring regarding the
gap between executable mask checks and existential `Nonempty (AirGapCut ...)`.) -/
theorem coupledGatedPassIffLiveKernel {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → CoupledAuditRecord)
    (hLive : ∀ s, coupledTraceVerdict (obs s) = .allow →
      ∃ a t, P.step s a t ∧ ∀ t', P.step s a t' → coupledTraceVerdict (obs t') = .allow)
    (s : S) :
    coupledTraceVerdict (obs s) = .allow ↔
      ViabilityKernel (coupledFullBranchGatedProcess P obs)
        (fun t => coupledTraceVerdict (obs t) = .allow ∧
          CanStep (coupledFullBranchGatedProcess P obs) t) s := by
  constructor
  · exact ViabilityCert.kernel (P := coupledFullBranchGatedProcess P obs)
      (K := fun t => coupledTraceVerdict (obs t) = .allow)
      ⟨fun t ht =>
        ⟨ht, let ⟨a, t', hP, hAll⟩ := hLive t ht; ⟨a, t', hP, hAll⟩⟩,
       fun _ _ _ hStep _ => hStep.2 _ hStep.1⟩
  · intro hk
    exact (hk s (Reach.refl _ s)).1

/-- Sound forward corollary: under all-branch liveness, any admitted state lies in the
live `ViabilityKernel` of `CoupledTraceSafe`. -/
theorem coupledGatedPassImpliesSafeLiveKernel {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → CoupledAuditRecord)
    (hLive : ∀ s, coupledTraceVerdict (obs s) = .allow →
      ∃ a t, P.step s a t ∧ ∀ t', P.step s a t' → coupledTraceVerdict (obs t') = .allow)
    (s : S) (hInit : coupledTraceVerdict (obs s) = .allow) :
    ViabilityKernel (coupledFullBranchGatedProcess P obs)
      (fun t => CoupledTraceSafe (obs t) ∧
        CanStep (coupledFullBranchGatedProcess P obs) t) s := by
  have hk := (coupledGatedPassIffLiveKernel P obs hLive s).mp hInit
  exact fun t ht => ⟨coupledTraceVerdictAllowSound (obs t) (hk t ht).1, (hk t ht).2⟩

/-- Every step permitted by `coupledFullBranchGatedProcess` refines
`GatedRuntime.fullBranchGatedProcess` on the audit projection. -/
theorem coupledFullBranchRefinesAuditFullBranch {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → CoupledAuditRecord)
    {s : S} {a : A} {t : S}
    (hStep : (coupledFullBranchGatedProcess P obs).step s a t) :
    (fullBranchGatedProcess P (fun x => (obs x).audit)).step s a t :=
  ⟨hStep.1, fun t' hP =>
    ((coupledTraceVerdictAllowDecomp (obs t')).mp (hStep.2 t' hP)).1⟩

/-! ## 4. Stateful Step-Accumulating Coupled Process -/

/-- State carrying the underlying system state, the cumulative taint list advanced via
`nextTaintNodesV2`, and a ghost history `trace` (never inspected by the runtime guard). -/
structure StatefulCoupledState (S : Type u) where
  sys : S
  taint : List Nat
  trace : List WireNodeCertV2

/-- Initial stateful-coupled state seeded from the initial observation `obs s₀`. -/
def initStatefulCoupledState {S : Type u}
    (obs : S → AuditRecord × WireNodeCertV2) (s₀ : S) : StatefulCoupledState S where
  sys := s₀
  taint := nextTaintNodesV2 (obs s₀).2 []
  trace := [(obs s₀).2]

/-- All-branch stateful coupled process: checks `coupledSnapshotVerdict` against the
accumulated `st.taint` for every physical successor `t'` and advances `taint` via
`nextTaintNodesV2`. The guard inspects only `st.taint` and `obs t'`, never `st.trace`. -/
def statefulCoupledProcess {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → AuditRecord × WireNodeCertV2) :
    Process (StatefulCoupledState S) A where
  step st a st' :=
    ∃ t,
      P.step st.sys a t ∧
      (∀ t', P.step st.sys a t' →
        coupledSnapshotVerdict ⟨(obs t').1, st.taint, (obs t').2⟩ = .allow) ∧
      st' = ⟨t, nextTaintNodesV2 (obs t).2 st.taint, st.trace ++ [(obs t).2]⟩

private theorem reachedAfterV2AppendSingleton (start : Nat → Prop) :
    ∀ (xs : List WireNodeCertV2) (c : WireNodeCertV2) (y : Nat),
      ReachedAfterV2 start (xs ++ [c]) y ↔
        WriteClosure c.toGraph
          (fun v => ReachedAfterV2 start xs v ∨
            (v < c.numNodes ∧ bitAt c.policyMask v = true) ∨
            (v < c.numNodes ∧ bitAt c.taintedMask v = true)) y
  | [], _, _ => ⟨fun h => h, fun h => h⟩
  | c₁ :: rest, c, y =>
    reachedAfterV2AppendSingleton
      (WriteClosure c₁.toGraph fun v =>
        start v ∨
        (v < c₁.numNodes ∧ bitAt c₁.policyMask v = true) ∨
        (v < c₁.numNodes ∧ bitAt c₁.taintedMask v = true))
      rest c y

/-- Inductive safety invariant for `statefulCoupledProcess`: current step satisfies
`AuditSafe`, `DynWellFormed`, `AirGapCut`, and `¬ WriteClosure`; every node reached along
the entire history `st.trace` (including non-root `policySpawn` taint and deleted edges)
is recorded in `st.taint` and excluded from the current snapshot's `shieldMask`. -/
def StatefulCoupledInv {S : Type u}
    (obs : S → AuditRecord × WireNodeCertV2) (st : StatefulCoupledState S) : Prop :=
  AuditSafe (obs st.sys).1 ∧
  DynWellFormed (obs st.sys).2.toDynConfig ∧
  Nonempty (AirGapCut (obs st.sys).2.toGraph
    (fun v => v < (obs st.sys).2.numNodes ∧ bitAt (obs st.sys).2.policyMask v = true)
    (obs st.sys).2.anchor) ∧
  ¬ WriteClosure (obs st.sys).2.toGraph
    (fun v => v < (obs st.sys).2.numNodes ∧ bitAt (obs st.sys).2.policyMask v = true)
    (obs st.sys).2.anchor ∧
  (∀ y, ReachedAfterV2 (fun _ => False) st.trace y → y ∈ st.taint) ∧
  (∀ y, ReachedAfterV2 (fun _ => False) st.trace y →
    bitAt (obs st.sys).2.shieldMask y = true → False)

theorem statefulCoupledInitInv {S : Type u}
    (obs : S → AuditRecord × WireNodeCertV2) {s₀ : S}
    (hInit : coupledSnapshotVerdict ⟨(obs s₀).1, [], (obs s₀).2⟩ = .allow) :
    StatefulCoupledInv obs (initStatefulCoupledState obs s₀) := by
  have ⟨hAud, hSnap⟩ :=
    coupledSnapshotVerdictAllowSound ⟨(obs s₀).1, [], (obs s₀).2⟩ hInit
  have hMem : ∀ y, ReachedAfterV2 (fun _ => False) [(obs s₀).2] y →
      y ∈ nextTaintNodesV2 (obs s₀).2 [] := fun y hR =>
    memNextTaintV2OfClosure (obs s₀).2 [] hSnap.1 (start := fun _ => False) (fun _ f => False.elim f) hR
  exact ⟨hAud, hSnap.2.1, hSnap.2.2.1, hSnap.2.2.2.1, hMem,
    fun y hR hSh => hSnap.2.2.2.2.2 y (hMem y hR) hSh⟩

/-- **Stateful Cumulative Taint & Audit Invariant (`statefulCoupledKernel`):**
Starting from an initially admitted state, every state reachable in any number of steps
under `statefulCoupledProcess` remains in the `ViabilityKernel` of `StatefulCoupledInv`
(guaranteeing `AuditSafe`, `DynWellFormed`, `AirGapCut`, and cumulative non-root
`policySpawn` taint isolation even across deleted edges). -/
theorem statefulCoupledKernel {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → AuditRecord × WireNodeCertV2)
    {s₀ : S} (hInit : coupledSnapshotVerdict ⟨(obs s₀).1, [], (obs s₀).2⟩ = .allow) :
    ViabilityKernel (statefulCoupledProcess P obs) (StatefulCoupledInv obs)
      (initStatefulCoupledState obs s₀) := by
  refine ViabilityCert.kernel (K := StatefulCoupledInv obs) ⟨fun _ h => h, ?_⟩
    (statefulCoupledInitInv obs hInit)
  rintro st a st' ⟨t, hP, hAll, rfl⟩ hInv
  have ⟨hAud, hSnap⟩ :=
    coupledSnapshotVerdictAllowSound ⟨(obs t).1, st.taint, (obs t).2⟩ (hAll t hP)
  have hMem : ∀ y, ReachedAfterV2 (fun _ => False) (st.trace ++ [(obs t).2]) y →
      y ∈ nextTaintNodesV2 (obs t).2 st.taint := fun y hR =>
    memNextTaintV2OfClosure (obs t).2 st.taint hSnap.1 hInv.2.2.2.2.1
      ((reachedAfterV2AppendSingleton (fun _ => False) st.trace (obs t).2 y).mp hR)
  exact ⟨hAud, hSnap.2.1, hSnap.2.2.1, hSnap.2.2.2.1, hMem,
    fun y hR hSh => hSnap.2.2.2.2.2 y (hMem y hR) hSh⟩

/-- Direct reachability corollary of `statefulCoupledKernel` for arbitrary step counts. -/
theorem statefulCoupledReachSafe {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → AuditRecord × WireNodeCertV2)
    {s₀ : S} (hInit : coupledSnapshotVerdict ⟨(obs s₀).1, [], (obs s₀).2⟩ = .allow)
    {st : StatefulCoupledState S}
    (hReach : Reach (statefulCoupledProcess P obs) (initStatefulCoupledState obs s₀) st) :
    StatefulCoupledInv obs st :=
  statefulCoupledKernel P obs hInit st hReach

/-! ## 5. Bidirectional Separation Witnesses & Caller-Supplied Prefix Boundary -/

/-- **Separation 1 (Audit-safe, V1-pass, V2-coupled reject):**
`(goldenAllowRecord, nonRootSpawnLaunderingTraceV2)` passes all 12 runtime checks
(`stepVerdict = .allow`) and passes the V1 trace checker `checkDynamicTraceCut`, yet is
strictly `.reject`ed by `coupledTraceVerdict`. -/
theorem auditSafeYetNonRootSpawnLaunderingRejected :
    stepVerdict goldenAllowRecord = .allow ∧
    checkDynamicTraceCut (nonRootSpawnLaunderingTraceV2.map WireNodeCertV2.toCert) = true ∧
    coupledTraceVerdict ⟨goldenAllowRecord, nonRootSpawnLaunderingTraceV2⟩ = .reject :=
  ⟨goldenVectorAllow, v1PassesNonRootSpawnLaundering,
    coupledTraceVerdictOfCutFail
      ⟨goldenAllowRecord, nonRootSpawnLaunderingTraceV2⟩
      nonRootPolicySpawnLaunderingRejected⟩

/-- **Separation 2 (Cut-valid, audit-breach reject):**
`(goldenRejectRecord, goldenTraceV2)` passes `checkDynamicTraceCutV2`, yet is strictly
`.reject`ed by `coupledTraceVerdict` because check #3 breaches its reserve floor. -/
theorem cutValidYetAuditBreachRejected :
    checkDynamicTraceCutV2 goldenTraceV2 = true ∧
    coupledTraceVerdict ⟨goldenRejectRecord, goldenTraceV2⟩ = .reject :=
  ⟨goldenVectorDynamicTraceCutV2,
    coupledTraceVerdictOfAuditReject ⟨goldenRejectRecord, goldenTraceV2⟩ goldenVectorReject⟩

/-- **Gating Separation (`auditOnlyFullBranchMissesNonRootSpawnLaundering`):**
On a process stepping to `(goldenAllowRecord, nonRootSpawnLaunderingTraceV2)`, the
audit-only `GatedRuntime.fullBranchGatedProcess` permits `()`, while
`coupledFullBranchGatedProcess` strictly blocks `()`. -/
theorem auditOnlyFullBranchMissesNonRootSpawnLaundering :
    let badRec : CoupledAuditRecord := ⟨goldenAllowRecord, nonRootSpawnLaunderingTraceV2⟩
    let P : Process Unit Unit := detProcess fun _ => ()
    let obs : Unit → CoupledAuditRecord := fun _ => badRec
    Enabled (fullBranchGatedProcess P (fun x => (obs x).audit)) () () ∧
    ¬ Enabled (coupledFullBranchGatedProcess P obs) () () := by
  refine ⟨⟨(), rfl, fun _ _ => goldenVectorAllow⟩, ?_⟩
  rintro ⟨_, _, hAll⟩
  have hAllow := hAll () rfl
  have hReject : coupledTraceVerdict ⟨goldenAllowRecord, nonRootSpawnLaunderingTraceV2⟩ = .reject :=
    auditSafeYetNonRootSpawnLaunderingRejected.2.2
  exact StepVerdict.noConfusion (hReject.symm.trans hAllow)

/-- **Stateful non-root `policySpawn` laundering rejection:**
Stepping `nonRootSpawnLaunderingTraceV2` snapshot-by-snapshot through `nextTaintNodesV2`
admits the first two snapshots, then strictly `.reject`s the third snapshot after edge
`(3, 1)` is deleted. -/
theorem statefulRejectsNonRootSpawnLaundering :
    let c0 : WireNodeCertV2 :=
      { numNodes := 3, anchor := 2, policyMask := 1, taintedMask := 1, shieldMask := 4, edges := [] }
    let c1 : WireNodeCertV2 :=
      { numNodes := 4, anchor := 2, policyMask := 1, taintedMask := 11, shieldMask := 4, edges := [(3, 1)] }
    let c2 : WireNodeCertV2 :=
      { numNodes := 4, anchor := 2, policyMask := 1, taintedMask := 9, shieldMask := 6, edges := [(1, 2)] }
    let t1 := nextTaintNodesV2 c0 []
    let t2 := nextTaintNodesV2 c1 t1
    coupledSnapshotVerdict ⟨goldenAllowRecord, [], c0⟩ = .allow ∧
    coupledSnapshotVerdict ⟨goldenAllowRecord, t1, c1⟩ = .allow ∧
    coupledSnapshotVerdict ⟨goldenAllowRecord, t2, c2⟩ = .reject :=
  ⟨rfl, rfl, rfl⟩

/-- Execution trace pairing a caller-supplied `CoupledAuditRecord` stream with an
unmodeled out-of-band edge flag not captured in the supplied `WireNodeCertV2` snapshots. -/
structure OutOfBandTrace where
  supplied : Nat → CoupledAuditRecord
  outOfBandEdgeAt : Nat → Bool

/-- **Unobserved Out-of-Band Field Lemma (`unobservedOutOfBandFieldIndistinguishable`):**
Because `streamPrefix k w.supplied` never reads the ghost field `w.outOfBandEdgeAt`, this is a
direct `FiniteLog.splitPassesBad` / `FiniteLog.splitRefutesExactCert` instantiation showing that
any prefix monitor observing only `w.supplied` cannot detect an unobserved field differing at
`T + 1`. For a genuine horizon-`T` split where both `supplied` and `outOfBandEdgeAt` agree on
`0..T` and diverge strictly after `T` inside a future `supplied (T + k)` snapshot, see
`coupledHorizonPrefixSplit`. -/
theorem unobservedOutOfBandFieldIndistinguishable (T : Nat)
    (alarm : List CoupledAuditRecord → Bool)
    (hSound : Dao.Core.Kernel.FiniteLog.SoundAlarm
      (fun k (w : OutOfBandTrace) => streamPrefix k w.supplied)
      (fun _ => True)
      (fun w => (∀ n, coupledTraceVerdict (w.supplied n) = .allow) ∧
        (∀ n, w.outOfBandEdgeAt n = false))
      T alarm) :
    (∃ w : OutOfBandTrace,
      ¬ ((∀ n, coupledTraceVerdict (w.supplied n) = .allow) ∧
        (∀ n, w.outOfBandEdgeAt n = false)) ∧
      alarm (streamPrefix T w.supplied) = false) ∧
    ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert
      (fun k (w : OutOfBandTrace) => streamPrefix k w.supplied)
      (fun _ => True)
      (fun w => (∀ n, coupledTraceVerdict (w.supplied n) = .allow) ∧
        (∀ n, w.outOfBandEdgeAt n = false))
      T := by
  let goodRec : CoupledAuditRecord := ⟨goldenAllowRecord, goldenTraceV2⟩
  have hGoodAllow : coupledTraceVerdict goodRec = .allow := rfl
  let wGood : OutOfBandTrace := ⟨fun _ => goodRec, fun _ => false⟩
  let wBad : OutOfBandTrace :=
    ⟨fun _ => goodRec, fun n => if n ≤ T then false else true⟩
  have hEdgeBad : wBad.outOfBandEdgeAt (T + 1) = true := by
    change (if T + 1 ≤ T then false else true) = true
    rw [Dao.Core.Kernel.Arithmetic.iteNeg' (Nat.not_succ_le_self T)]
  have hNotSafe : ¬ ((∀ n, coupledTraceVerdict (wBad.supplied n) = .allow) ∧
      (∀ n, wBad.outOfBandEdgeAt n = false)) := fun ⟨_, hNo⟩ =>
    Bool.noConfusion ((hNo (T + 1)).symm.trans hEdgeBad)
  have hSplit : PrefixSplit
      (fun k (w : OutOfBandTrace) => streamPrefix k w.supplied)
      (fun _ => True)
      (fun w => (∀ n, coupledTraceVerdict (w.supplied n) = .allow) ∧
        (∀ n, w.outOfBandEdgeAt n = false))
      T :=
    ⟨wGood, wBad, trivial, trivial,
     streamPrefixEqOfAgree (fun _ _ => rfl),
     ⟨fun _ => hGoodAllow, fun _ => rfl⟩,
     hNotSafe⟩
  obtain ⟨b, _, hbNotSafe, hbSilent⟩ := splitPassesBad hSplit alarm hSound
  exact ⟨⟨b, hbNotSafe, hbSilent⟩, splitRefutesExactCert hSplit⟩

/-- **Genuine Horizon-`T` Prefix Split (`coupledHorizonPrefixSplit`):**
For any horizon `T : Nat` and positive lag `0 < k`, constructs two traces `wGood` and `wBad`
that agree on **every field** (`supplied` AND `outOfBandEdgeAt`) at every step `0..T`, while
strictly after `T` (at step `T + k`), `wBad.outOfBandEdgeAt (T + k) = true` AND the future
snapshot `wBad.supplied (T + k)` itself fails `coupledTraceVerdict` (it equals
`⟨goldenAllowRecord, nonRootSpawnLaunderingTraceV2⟩`). Thus even a full-field prefix observer
reading `(streamPrefix T w.supplied, streamPrefix T w.outOfBandEdgeAt)` suffers a genuine
`PrefixSplit` at `T`: every sound prefix alarm stays silent on `wBad` and no exact `T`-prefix
certificate exists. -/
theorem coupledHorizonPrefixSplit (T k : Nat) (hk : 0 < k)
    (alarm : List CoupledAuditRecord × List Bool → Bool)
    (hSound : Dao.Core.Kernel.FiniteLog.SoundAlarm
      (fun n (w : OutOfBandTrace) => (streamPrefix n w.supplied, streamPrefix n w.outOfBandEdgeAt))
      (fun _ => True)
      (fun w => (∀ n, coupledTraceVerdict (w.supplied n) = .allow) ∧
        (∀ n, w.outOfBandEdgeAt n = false))
      T alarm) :
    let fullPrefix : Nat → OutOfBandTrace → List CoupledAuditRecord × List Bool :=
      fun n w => (streamPrefix n w.supplied, streamPrefix n w.outOfBandEdgeAt)
    let safeAll : OutOfBandTrace → Prop :=
      fun w => (∀ n, coupledTraceVerdict (w.supplied n) = .allow) ∧
        (∀ n, w.outOfBandEdgeAt n = false)
    (∃ wGood wBad : OutOfBandTrace,
      (∀ n, n ≤ T → wGood.supplied n = wBad.supplied n ∧
        wGood.outOfBandEdgeAt n = wBad.outOfBandEdgeAt n) ∧
      fullPrefix T wGood = fullPrefix T wBad ∧
      safeAll wGood ∧
      wBad.outOfBandEdgeAt (T + k) = true ∧
      coupledTraceVerdict (wBad.supplied (T + k)) = .reject ∧
      ¬ safeAll wBad) ∧
    (∃ w : OutOfBandTrace, ¬ safeAll w ∧ alarm (fullPrefix T w) = false) ∧
    ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert fullPrefix (fun _ => True) safeAll T := by
  intro fullPrefix safeAll
  let goodRec : CoupledAuditRecord := ⟨goldenAllowRecord, goldenTraceV2⟩
  let badRec : CoupledAuditRecord := ⟨goldenAllowRecord, nonRootSpawnLaunderingTraceV2⟩
  have hGoodAllow : coupledTraceVerdict goodRec = .allow := rfl
  have hBadReject : coupledTraceVerdict badRec = .reject :=
    auditSafeYetNonRootSpawnLaunderingRejected.2.2
  let wGood : OutOfBandTrace := ⟨fun _ => goodRec, fun _ => false⟩
  let wBad : OutOfBandTrace :=
    ⟨fun n => if n < T + k then goodRec else badRec,
     fun n => if n < T + k then false else true⟩
  have hAgree : ∀ n, n ≤ T → wGood.supplied n = wBad.supplied n ∧
      wGood.outOfBandEdgeAt n = wBad.outOfBandEdgeAt n := by
    intro n hn
    have hLt : n < T + k := Nat.lt_of_le_of_lt hn (Nat.lt_add_of_pos_right hk)
    constructor
    · show goodRec = if n < T + k then goodRec else badRec
      rw [if_pos hLt]
    · show false = if n < T + k then false else true
      rw [if_pos hLt]
  have hPrefEq : fullPrefix T wGood = fullPrefix T wBad := by
    show (streamPrefix T wGood.supplied, streamPrefix T wGood.outOfBandEdgeAt) =
      (streamPrefix T wBad.supplied, streamPrefix T wBad.outOfBandEdgeAt)
    rw [streamPrefixEqOfAgree (fun n hn => (hAgree n hn).1),
        streamPrefixEqOfAgree (fun n hn => (hAgree n hn).2)]
  have hGoodSafe : safeAll wGood := ⟨fun _ => hGoodAllow, fun _ => rfl⟩
  have hEdgeBad : wBad.outOfBandEdgeAt (T + k) = true := by
    show (if T + k < T + k then false else true) = true
    rw [if_neg (Nat.lt_irrefl (T + k))]
  have hSnapBad : coupledTraceVerdict (wBad.supplied (T + k)) = .reject := by
    show coupledTraceVerdict (if T + k < T + k then goodRec else badRec) = .reject
    rw [if_neg (Nat.lt_irrefl (T + k))]
    exact hBadReject
  have hNotSafe : ¬ safeAll wBad := fun ⟨hAllAllow, _⟩ =>
    StepVerdict.noConfusion (hSnapBad.symm.trans (hAllAllow (T + k)))
  have hSplit : PrefixSplit fullPrefix (fun _ => True) safeAll T :=
    ⟨wGood, wBad, trivial, trivial, hPrefEq, hGoodSafe, hNotSafe⟩
  obtain ⟨b, _, hbNotSafe, hbSilent⟩ := splitPassesBad hSplit alarm hSound
  exact ⟨⟨wGood, wBad, hAgree, hPrefEq, hGoodSafe, hEdgeBad, hSnapBad, hNotSafe⟩,
    ⟨b, hbNotSafe, hbSilent⟩, splitRefutesExactCert hSplit⟩

end Dao.Alignment.Runtime.CoupledAuditCut
