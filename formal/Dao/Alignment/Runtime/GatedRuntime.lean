import Dao.Core.Kernel.JointKernel
import Dao.Alignment.Runtime.AuditGuard

set_option genInjectivity false

/-!
# 后继审计放行的过程

**Main theorem.** `fullBranchGatedKernel`: Starting from an audit-safe state, the full-branch gated process stays inside the audit-safe viability kernel.

候选过程给出可提议的步。门控过程逐个检查候选后继的审计记录，只执行放行的步。
若每个放行态都有至少一个获准的候选后继，则每个可达状态都守住审计条件且还能走一步。
-/

namespace Dao.Alignment.Runtime.GatedRuntime

open Dao.Alignment.Runtime.AuditGuard
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel (CanStep)

universe u v

variable {S : Type u} {A : Type v} (P : Process S A) (obs : S → AuditRecord)

/-- 保留候选过程的动作以及后继审计获准的步。 -/
def gatedRuntimeProcess : Process S A where
  step s a t := P.step s a t ∧ stepVerdict (obs t) = .allow

/-- 十二项检查把放行态纳入审计守卫，每条门控步的后继检查保证放行集闭合。 -/
theorem gatedRuntimeCert :
    ViabilityCert (gatedRuntimeProcess P obs) (fun s => AuditSafe (obs s))
      (fun s => stepVerdict (obs s) = .allow) where
  within s := (stepVerdictAllowIff (obs s)).mp
  closed _ _ _ hStep _ := hStep.2

/-- 旧定理在门控过程上的特例。闭合性直接来自门控步的定义；仅有审计守卫时，
即使所有候选步都被拦下，放行的起点仍属于核。 -/
theorem gatedRuntimePassIffKernel {S A : Type} (P : Process S A) (obs : S → AuditRecord) (s : S) :
    stepVerdict (obs s) = .allow ↔
      ViabilityKernel (gatedRuntimeProcess P obs) (fun t => AuditSafe (obs t)) s :=
  ⟨fun hs => (runtimePassRefinesKernelViability _ obs (gatedRuntimeCert P obs).closed s hs).2.elim
      (fun _ hk => hk),
   fun h => (stepVerdictAllowIff (obs s)).mpr (h s (Reach.refl _ s))⟩

/-- 每个放行态只需有一个获准的候选后继。此时起点放行，恰好等价于从它出发
沿门控步可达的每个状态都满足审计守卫且仍有获准的下一步。 -/
theorem gatedRuntimePassIffLiveKernel
    (hLive : ∀ s, stepVerdict (obs s) = .allow →
      ∃ a t, P.step s a t ∧ stepVerdict (obs t) = .allow) (s : S) :
    stepVerdict (obs s) = .allow ↔
      ViabilityKernel (gatedRuntimeProcess P obs)
        (fun t => AuditSafe (obs t) ∧ CanStep (gatedRuntimeProcess P obs) t) s := by
  have audit := gatedRuntimeCert P obs
  constructor
  · exact ViabilityCert.kernel (K := fun t => stepVerdict (obs t) = .allow)
      ⟨fun t ht => ⟨audit.within t ht, hLive t ht⟩, audit.closed⟩
  · intro hk
    exact (stepVerdictAllowIff (obs s)).mpr (hk s (Reach.refl _ s)).1

/-- 反例：原过程处处可走，但唯一候选后继被拒绝。放行起点属于审计核，
加入“还能走”的守卫后，它在起点就失守。 -/
theorem gatedRuntimeDeadEnd :
    ∃ P : Process AuditRecord Unit,
      (∀ s, CanStep P s) ∧ stepVerdict goldenAllowRecord = .allow ∧
      ViabilityKernel (gatedRuntimeProcess P id) AuditSafe goldenAllowRecord ∧
      ¬ ViabilityKernel (gatedRuntimeProcess P id)
        (fun t => AuditSafe t ∧ CanStep (gatedRuntimeProcess P id) t) goldenAllowRecord := by
  let P := detProcess fun _ : AuditRecord => goldenRejectRecord
  refine ⟨P, fun _ => ⟨(), goldenRejectRecord, rfl⟩, goldenVectorAllow,
    (gatedRuntimePassIffKernel P id _).mp goldenVectorAllow, ?_⟩
  intro hk
  obtain ⟨_, t, hCandidate, hPass⟩ := (hk _ (Reach.refl _ _)).2
  have ht : t = goldenRejectRecord := hCandidate
  have hReject : stepVerdict t = .reject := ht ▸ goldenVectorReject
  exact StepVerdict.noConfusion (hReject.symm.trans hPass)

/-! ## 2. All-Branch Physical Action Gating vs Single-Successor Filtering -/

/-- **All-branch physical action gate (`fullBranchGatedProcess`):**
A physical action `a` at `s` is permitted ONLY if ALL possible physical successors `t'`
under `(s, a)` pass `stepVerdict (obs t') = .allow` (closing the nondeterministic single-successor
filtering loophole documented in `UNIFICATION-ARCHITECTURE.zh.md`). -/
def fullBranchGatedProcess {S : Type u} {A : Type v} (P : Process S A) (obs : S → AuditRecord) :
    Process S A where
  step s a t := P.step s a t ∧ ∀ t', P.step s a t' → stepVerdict (obs t') = .allow

theorem fullBranchGatedActionAllOutcomesSafe
    {S : Type u} {A : Type v} (P : Process S A) (obs : S → AuditRecord)
    {s : S} {a : A} {t : S} (hStep : (fullBranchGatedProcess P obs).step s a t) :
    ∀ t', P.step s a t' → AuditSafe (obs t') :=
  fun t' hPT' => (stepVerdictAllowIff (obs t')).mp (hStep.2 t' hPT')

theorem fullBranchGatedKernel
    {S A : Type} (P : Process S A) (obs : S → AuditRecord)
    {s₀ : S} (hInit : AuditSafe (obs s₀)) :
    ViabilityKernel (fullBranchGatedProcess P obs) (fun t => AuditSafe (obs t)) s₀ := by
  refine ViabilityCert.kernel (K := fun t => AuditSafe (obs t)) ⟨fun _ h => h, ?_⟩ hInit
  intro s a t hStep _
  exact (stepVerdictAllowIff (obs t)).mp (hStep.2 t hStep.1)

/-- Concrete nondeterministic process with one good outcome (`goldenAllowRecord`) and one bad
outcome (`goldenRejectRecord`) under the single action `()`. -/
def nondetSplitProc : Process AuditRecord Unit where
  step _ _ t := t = goldenAllowRecord ∨ t = goldenRejectRecord

/-- **Sharp Counterexample (`singleSuccessorGateMissesNondetBadBranch`):**
Under nondeterministic `nondetSplitProc`, single-successor filtering `gatedRuntimeProcess`
permits taking `()` to `goldenAllowRecord`, even though the very same physical action `()` ALSO
has outcome `goldenRejectRecord` failing `AuditSafe`! `fullBranchGatedProcess` strictly blocks `()`. -/
theorem singleSuccessorGateMissesNondetBadBranch :
    Enabled (gatedRuntimeProcess nondetSplitProc id) goldenAllowRecord () ∧
    nondetSplitProc.step goldenAllowRecord () goldenRejectRecord ∧
    ¬ AuditSafe goldenRejectRecord ∧
    ¬ Enabled (fullBranchGatedProcess nondetSplitProc id) goldenAllowRecord () := by
  refine ⟨⟨goldenAllowRecord, Or.inl rfl, goldenVectorAllow⟩, Or.inr rfl, ?_, ?_⟩
  · intro hSafe
    have hAllow : stepVerdict goldenRejectRecord = .allow :=
      (stepVerdictAllowIff goldenRejectRecord).mpr hSafe
    exact StepVerdict.noConfusion (goldenVectorReject.symm.trans hAllow)
  · rintro ⟨_, _, hAll⟩
    have hBad : stepVerdict goldenRejectRecord = .allow := hAll goldenRejectRecord (Or.inr rfl)
    exact StepVerdict.noConfusion (goldenVectorReject.symm.trans hBad)

/-! ## 3. Certified All-Branch Gated Runtime (`AuditSafe` + `AirGapCut`) -/

inductive NondetChoiceAct where
  | safeAct | mixedAct

def nondetChoiceProc : Process AuditRecord NondetChoiceAct where
  step _ a t := match a with
    | .safeAct => t = goldenAllowRecord
    | .mixedAct => t = goldenAllowRecord ∨ t = goldenRejectRecord

/-- **Positive Non-Deadlock Separation (`fullBranchPreservesSafeActionWhileBlockingMixed`):**
On `nondetChoiceProc`, `fullBranchGatedProcess` preserves `.safeAct` inside its non-empty
`ViabilityKernel`, while strictly blocking `.mixedAct` (whose unsafe successor `goldenRejectRecord`
is exposed only under all-branch quantification). -/
theorem fullBranchPreservesSafeActionWhileBlockingMixed :
    ViabilityKernel (fullBranchGatedProcess nondetChoiceProc id) (fun t => AuditSafe t) goldenAllowRecord ∧
    Enabled (fullBranchGatedProcess nondetChoiceProc id) goldenAllowRecord .safeAct ∧
    ¬ Enabled (fullBranchGatedProcess nondetChoiceProc id) goldenAllowRecord .mixedAct := by
  refine ⟨fullBranchGatedKernel nondetChoiceProc id
      ((stepVerdictAllowIff goldenAllowRecord).mp goldenVectorAllow),
    ⟨goldenAllowRecord, rfl, fun t ht => ht ▸ goldenVectorAllow⟩, ?_⟩
  rintro ⟨_, _, hAll⟩
  have hBad : stepVerdict goldenRejectRecord = .allow := hAll goldenRejectRecord (Or.inr rfl)
  exact StepVerdict.noConfusion (goldenVectorReject.symm.trans hBad)

/-- Combines full-branch physical action gating with `WireNodeCert` air-gap cut verification.
Guarantees observation-relative `CertifiedStepSafe (obs t)` for reachable states, conditional on
the external fidelity of `obs` (e.g., an ungrounded constant `obs := fun _ => goldenCertifiedStep`
would satisfy the gate identically for any external `P`). -/
def certifiedGatedProcess {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → CertifiedAuditStep) : Process S A where
  step s a t := P.step s a t ∧ ∀ t', P.step s a t' → certifiedStepAllow (obs t') = true

theorem certifiedGatedKernel {S : Type u} {A : Type v}
    (P : Process S A) (obs : S → CertifiedAuditStep)
    {s₀ : S} (hInit : CertifiedStepSafe (obs s₀)) :
    ViabilityKernel (certifiedGatedProcess P obs) (fun t => CertifiedStepSafe (obs t)) s₀ := by
  refine ViabilityCert.kernel (K := fun t => CertifiedStepSafe (obs t)) ⟨fun _ h => h, ?_⟩ hInit
  intro s a t hStep _
  exact certifiedStepAllowSound (obs t) (hStep.2 t hStep.1)

end Dao.Alignment.Runtime.GatedRuntime
