import Dao.Core.Meta
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Link
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Continuation
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Structure.TransformDynamicsBridge
import Dao.Core.Structure.SelfReferenceBoundary

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Open-Carrier Dynamics, Vocabulary Refinement & Non-Retroactive Extension

**Main theorem.** `conservativeExtensionViabilityIff`: under `NoEscape` and matching guards on
embedded states, viability in the expanded process agrees with viability in the original process.
**Main theorem.** `nonRetroactiveExtPreservesCone`: when a grounded dependency cone satisfies
matching local specs without rebinding its primitives, valuations agree at the root and across the
entire cone.

Constructive `Init`-only formalization of three structural laws for
evolving formal systems:

1. **Open-Carrier Evolution (`CarrierExpansion`):**
   - Step-faithful carrier embedding `ι : S₁ → S₂` between `(S₁, P₁, G₁)` and `(S₂, P₂, G₂)`.
   - `expansionReflectsViability` (always transfers `ViabilityKernel` backward along `ι` under
     `GuardPullback`), `conservativeExtensionPreservesCert`,
     `conservativeExtensionPreservesViability`, `conservativeExtensionViabilityIff`, and
     `conservativeExtensionRunInImage` (forward survival requires `NoEscape` + `GuardPush`).
   - Sharpness witness `nonConservativeExtensionBreaksOldViability` (adding ONE new state `none`
     with ONE leaky transition `some () → none` destroys an old `ViabilityKernel` even though ALL
     old states, old transitions, and old guard verdicts remain intact) paired with positive
     companion `conservativeExtensionSelfLoopWitness`.

2. **Vocabulary Refinement / Concept-Split Dynamics (`VocabRefinement`):**
   - Factorization `qOld = coarsen ∘ qNew` generalizing Turn-13 (`填 → 追加 / 只填`).
   - `fiberSplitMonotoneUnderCoarsening`, `closedMonoUnderRefinement`,
     `exactSummaryMonoUnderRefinement`, `refinementDecodesIffNoConflict`,
     `refinementResolvesSplitIff` (exact `↔` characterization under double-negation stability, plus
     decidable corollary `refinementResolvesSplitIffDec`), and `refinementStrictlyResolvesSplitIff`.
   - Concrete witness `turn13VocabRefinementWitness` mirroring `追加` vs `只填` on a list buffer:
     conflated by `读首项` (`head?`), separated by `读末项` (`getLast?`), agreeing on `[]` and
     splitting on `[0]`.

3. **Non-Retroactive Cross-Chapter Extension (`NonRetroactiveExt`) & Symmetry Lifting/Breaking:**
   - `DepCone`, `depConeClosed`, `SatisfiesDefSpecOn`, `wellFoundedUniqueOnCone` (reusing
     `SelfReferenceBoundary.DefGraph`, `DepReach`, `DefSpec`, `WellFoundedDef`),
     `nonRetroactiveExtPreservesCone`, `envExtPreservesConeLookup`, and
     `nonRetroactiveExtPreservesInterp`.
   - Concrete `G1` silent-rebind witness `silentRebindBreaksOldClaim` (`增 = +2` vs silent
     fallback `增 = +1`: both environments satisfy `SatisfiesDefSpec`, so local verification stays
     green while the sealed query shifts from `5` to `4`; adding `extra` outside the cone leaves
     the sealed claim intact).
   - `LiftedSymmetry`, `liftedSymmetryPreservesExpansion` (reusing
     `GroupFactorization.{CarrierGroupSys, EquivHom}` and
     `TransformDynamicsBridge.{StepEquivariant, GuardInvariant, viabilityKernelInvariant}`), and
     explicit sharpness witness `expansionBreaksSymmetryWitness` (adding ONE state `none` with ONE
     asymmetric leaky transition breaks `ViabilityKernel` symmetry AND refutes the existence of
     ANY lifted `ℤ/2` action on `Option Bool` making the expanded process `StepEquivariant`).

## Scope & Honesty

This module proves structural theorems about abstract processes, projections, finite-rank
definition graphs, and group actions. It does **not** claim that any empirical software system or
natural language satisfies `NoEscape`, `GuardPush`, `DepCone` stability, or `LiftedSymmetry`.
-/

namespace Dao.Core.Structure.OpenCarrierDynamics

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Link (Ends Ends.back carried closureIffWay)
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Continuation
open Dao.Core.Structure.GroupFactorization
open Dao.Core.Structure.TransformDynamicsBridge
open Dao.Core.Structure.SelfReferenceBoundary

universe u v w z

/-! ## 1. Open-Carrier Evolution (`CarrierExpansion`) -/

section CarrierExpansion

variable {S₁ : Type u} {S₂ : Type v} {A : Type w}

/-- Step-faithful injective embedding of an old process `P₁` into an expanded process `P₂`. -/
structure CarrierExpansion (P₁ : Process S₁ A) (P₂ : Process S₂ A) where
  emb : S₁ → S₂
  embInj : ∀ x y, emb x = emb y → x = y
  stepPres : ∀ s a t, P₁.step s a t → P₂.step (emb s) a (emb t)
  stepReflect : ∀ s a t, P₂.step (emb s) a (emb t) → P₁.step s a t

/-- No transition in `P₂` starting inside `range e.emb` escapes outside `range e.emb`. -/
def NoEscape {P₁ : Process S₁ A} {P₂ : Process S₂ A} (e : CarrierExpansion P₁ P₂) : Prop :=
  ∀ s a t₂, P₂.step (e.emb s) a t₂ → ∃ t₁, t₂ = e.emb t₁

/-- Guard pullback: whenever `G₂` holds on an embedded old state, `G₁` holds on the original. -/
def GuardPullback (ι : S₁ → S₂) (G₁ : S₁ → Prop) (G₂ : S₂ → Prop) : Prop :=
  ∀ s, G₂ (ι s) → G₁ s

/-- Guard pushforward: whenever `G₁` holds on an old state, `G₂` holds on its embedded image. -/
def GuardPush (ι : S₁ → S₂) (G₁ : S₁ → Prop) (G₂ : S₂ → Prop) : Prop :=
  ∀ s, G₁ s → G₂ (ι s)

/-- A carrier expansion is conservative w.r.t. `(G₁, G₂)` when it has no leaky transitions and
respects the guard on embedded states (`G₁ s → G₂ (e.emb s)`). -/
def Conservative {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂) (G₁ : S₁ → Prop) (G₂ : S₂ → Prop) : Prop :=
  NoEscape e ∧ GuardPush e.emb G₁ G₂

/-- Under `NoEscape`, every `P₂`-step from an embedded state lifts to a `P₁`-step in `range e.emb`. -/
theorem stepLiftOfNoEscape {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    {e : CarrierExpansion P₁ P₂} (hNoEsc : NoEscape e) :
    ∀ s a t₂, P₂.step (e.emb s) a t₂ → ∃ t₁, P₁.step s a t₁ ∧ e.emb t₁ = t₂ := by
  intro s a t₂ hStep
  obtain ⟨t₁, hEq⟩ := hNoEsc s a t₂ hStep
  have hImg : P₂.step (e.emb s) a (e.emb t₁) :=
    Eq.subst (motive := fun u => P₂.step (e.emb s) a u) hEq hStep
  exact ⟨t₁, e.stepReflect s a t₁ hImg, hEq.symm⟩

/-- Under `NoEscape`, every state reachable in `P₂` from `e.emb s₀` stays inside `range e.emb` and
lifts to a `P₁`-reachable state from `s₀` (reusing `Unfolding.Reach.lift`). -/
theorem conservativeExtensionReachInImage {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    {e : CarrierExpansion P₁ P₂} (hNoEsc : NoEscape e) {s₀ : S₁} {t₂ : S₂}
    (hReach : Reach P₂ (e.emb s₀) t₂) :
    ∃ t₁, Reach P₁ s₀ t₁ ∧ e.emb t₁ = t₂ :=
  Reach.lift (stepLiftOfNoEscape hNoEsc) hReach

/-- Under `NoEscape`, traces of `P₂` from `e.emb s` to `e.emb t` correspond identically to traces
of `P₁` from `s` to `t` (reusing `Unfolding.traceFaithfulIff`). -/
theorem conservativeExtensionTraceIff {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    {e : CarrierExpansion P₁ P₂} (hNoEsc : NoEscape e) {s t : S₁} {as : List A} :
    Trace P₁ s as t ↔ Trace P₂ (e.emb s) as (e.emb t) :=
  traceFaithfulIff e.stepPres (stepLiftOfNoEscape hNoEsc) e.embInj

/-- Every `P₂`-run starting in `range e.emb` stays in `range e.emb` at every step under `NoEscape`,
with every state reachable from `s₀` in `P₁`. -/
theorem conservativeExtensionRunInImage {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    {e : CarrierExpansion P₁ P₂} (hNoEsc : NoEscape e) (r : Run P₂)
    {s₀ : S₁} (hStart : r.state 0 = e.emb s₀) :
    ∀ n, ∃ s, r.state n = e.emb s ∧ Reach P₁ s₀ s := by
  intro n
  have hReach : Reach P₂ (e.emb s₀) (r.state n) := by
    have h0 := r.reach 0 n
    rw [Nat.zero_add, hStart] at h0
    exact h0
  obtain ⟨t₁, hR₁, hEq⟩ := conservativeExtensionReachInImage hNoEsc hReach
  exact ⟨t₁, hEq.symm, hR₁⟩

/-- Backward reflection holds for EVERY `CarrierExpansion` (even non-conservative): viability in
`P₂` implies viability in `P₁` whenever `GuardPullback e.emb G₁ G₂`. -/
theorem expansionReflectsViability {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂) {G₁ : S₁ → Prop} {G₂ : S₂ → Prop}
    (hPull : GuardPullback e.emb G₁ G₂) {s₀ : S₁}
    (hKern₂ : ViabilityKernel P₂ G₂ (e.emb s₀)) :
    ViabilityKernel P₁ G₁ s₀ :=
  fun t hReach => hPull t (hKern₂ (e.emb t) (Reach.map e.stepPres hReach))

/-- Any old `ViabilityCert P₁ G₁ K` pushes forward to a `ViabilityCert P₂ G₂` supported on the
image of `K` under `e.emb` whenever `e` is conservative. -/
theorem conservativeExtensionPreservesCert {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    {e : CarrierExpansion P₁ P₂} {G₁ : S₁ → Prop} {G₂ : S₂ → Prop}
    (hCons : Conservative e G₁ G₂) {K : S₁ → Prop} (hCert : ViabilityCert P₁ G₁ K) :
    ViabilityCert P₂ G₂ (fun t₂ => ∃ s, t₂ = e.emb s ∧ K s) := by
  constructor
  · rintro t₂ ⟨s, hEq, hKs⟩
    exact Eq.subst (motive := G₂) hEq.symm (hCons.2 s (hCert.within s hKs))
  · rintro _ a t₂ hStep ⟨s, rfl, hKs⟩
    obtain ⟨t₁, hStep₁, hEq⟩ := stepLiftOfNoEscape hCons.1 s a t₂ hStep
    exact ⟨t₁, hEq.symm, hCert.closed s a t₁ hStep₁ hKs⟩

/-- **Conservative Carrier Expansion Preserves Viability (`0`-ax):**
under `NoEscape e` and `GuardPush e.emb G₁ G₂`, every old `ViabilityKernel` certificate survives
carrier expansion, both in `ViabilityKernel` and `Fixpoint.Gfp (guardBoxOp ...)` form. -/
theorem conservativeExtensionPreservesViability {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    {e : CarrierExpansion P₁ P₂} {G₁ : S₁ → Prop} {G₂ : S₂ → Prop}
    (hNoEsc : NoEscape e) (hPush : GuardPush e.emb G₁ G₂) {s₀ : S₁}
    (hKern₁ : ViabilityKernel P₁ G₁ s₀) :
    ViabilityKernel P₂ G₂ (e.emb s₀) := by
  obtain ⟨K, hKs, hCert⟩ := kernelIffCert.mp hKern₁
  exact (conservativeExtensionPreservesCert ⟨hNoEsc, hPush⟩ hCert).kernel ⟨s₀, rfl, hKs⟩

/-- `Gfp` form of `conservativeExtensionPreservesViability`. -/
theorem conservativeExtensionPreservesGfp {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    {e : CarrierExpansion P₁ P₂} {G₁ : S₁ → Prop} {G₂ : S₂ → Prop}
    (hNoEsc : NoEscape e) (hPush : GuardPush e.emb G₁ G₂) {s₀ : S₁}
    (hGfp : Gfp (guardBoxOp (stepRel P₁) G₁) s₀) :
    Gfp (guardBoxOp (stepRel P₂) G₂) (e.emb s₀) :=
  kernelIffGfp.mp (conservativeExtensionPreservesViability hNoEsc hPush (kernelIffGfp.mpr hGfp))

/-- Exact viability biconditional under conservative expansion and bidirectional guard agreement
(`∀ s, G₂ (e.emb s) ↔ G₁ s`). -/
theorem conservativeExtensionViabilityIff {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    {e : CarrierExpansion P₁ P₂} {G₁ : S₁ → Prop} {G₂ : S₂ → Prop}
    (hNoEsc : NoEscape e) (hGuard : ∀ s, G₂ (e.emb s) ↔ G₁ s) (s₀ : S₁) :
    ViabilityKernel P₂ G₂ (e.emb s₀) ↔ ViabilityKernel P₁ G₁ s₀ :=
  ⟨expansionReflectsViability e (fun s h => (hGuard s).mp h),
   conservativeExtensionPreservesViability hNoEsc (fun s h => (hGuard s).mpr h)⟩

/-- Any single leaky transition from an embedded state `e.emb s` to a state violating `G₂`
destroys `ViabilityKernel P₂ G₂ (e.emb s)`. -/
theorem leakyStepBreaksViability {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂) {G₂ : S₂ → Prop}
    {s : S₁} {a : A} {leak : S₂}
    (hLeakStep : P₂.step (e.emb s) a leak) (hBad : ¬ G₂ leak) :
    ¬ ViabilityKernel P₂ G₂ (e.emb s) :=
  fun hKern => hBad (hKern leak (Reach.ofStep hLeakStep))

end CarrierExpansion

/-! ### Sharpness Witness: Adding ONE State + ONE Leaky Transition Breaks Old Viability -/

/-- Old 1-state process on `Unit`: loops forever safely. -/
def oldLoopProc : Process Unit Unit where
  step _ _ _ := True

/-- Old guard: always true on the single old state. -/
def oldLoopGuard (_ : Unit) : Prop := True

/-- Expanded 2-state process on `Option Unit` adding ONE new state `none` and ONE leaky transition
`some () → none`, while keeping ALL old states and transitions intact. -/
def leakyExtProc : Process (Option Unit) Unit where
  step s _ t :=
    match s, t with
    | some (), some () => True
    | some (), none => True
    | none, _ => False

/-- Expanded guard matching `oldLoopGuard` on `range Option.some`, failing on `none`. -/
def leakyExtGuard : Option Unit → Prop
  | some () => True
  | none => False

/-- Step-faithful embedding of `oldLoopProc` into `leakyExtProc`. -/
def leakyExtExp : CarrierExpansion oldLoopProc leakyExtProc where
  emb := Option.some
  embInj _ _ h := Option.some.inj h
  stepPres s _ t h := by
    cases s; cases t; exact h
  stepReflect s _ t h := by
    cases s; cases t; exact h

/-- **Sharpness Witness (`nonConservativeExtensionBreaksOldViability`, `0`-ax):**
adding literally ONE new state (`none`) with ONE leaky transition (`some () → none`) destroys the
old `ViabilityKernel` and every `ViabilityCert`, even though:
1. `leakyExtExp` is a step-faithful injective `CarrierExpansion` (all old states and transitions
   remain intact),
2. `leakyExtGuard` agrees identically with `oldLoopGuard` on all old states (`some s`),
3. `oldLoopProc` has an intact `ViabilityKernel` and `ViabilityCert` at `()`,
4. `NoEscape leakyExtExp` fails solely at `some () → none`, and
5. `ViabilityKernel leakyExtProc leakyExtGuard (some ())` fails. -/
theorem nonConservativeExtensionBreaksOldViability :
    (∀ s, leakyExtGuard (leakyExtExp.emb s) ↔ oldLoopGuard s) ∧
    (∀ s₂, (∀ s, s₂ ≠ leakyExtExp.emb s) → s₂ = none) ∧
    (∀ s a t₂, leakyExtProc.step (leakyExtExp.emb s) a t₂ →
      (∃ t₁, t₂ = leakyExtExp.emb t₁) ∨ (s = () ∧ t₂ = none)) ∧
    ViabilityKernel oldLoopProc oldLoopGuard () ∧
    (∃ K, K () ∧ ViabilityCert oldLoopProc oldLoopGuard K) ∧
    ¬ NoEscape leakyExtExp ∧
    ¬ ViabilityKernel leakyExtProc leakyExtGuard (leakyExtExp.emb ()) ∧
    ¬ ∃ K₂, K₂ (leakyExtExp.emb ()) ∧ ViabilityCert leakyExtProc leakyExtGuard K₂ := by
  have hOldKern : ViabilityKernel oldLoopProc oldLoopGuard () := fun _ _ => trivial
  have hNotNew : ¬ ViabilityKernel leakyExtProc leakyExtGuard (leakyExtExp.emb ()) :=
    leakyStepBreaksViability leakyExtExp (s := ()) (a := ()) (leak := none) trivial (fun h => h)
  refine ⟨fun s => by cases s; exact Iff.rfl, ?_, ?_, hOldKern,
    kernelIffCert.mp hOldKern, ?_, hNotNew, fun hCert => hNotNew (kernelIffCert.mpr hCert)⟩
  · intro s₂ hOut
    cases s₂ with
    | none => rfl
    | some u => exact False.elim (hOut u rfl)
  · intro s _ t₂ _
    cases s
    cases t₂ with
    | some u => cases u; exact Or.inl ⟨(), rfl⟩
    | none => exact Or.inr ⟨rfl, rfl⟩
  · intro hNoEsc
    obtain ⟨t₁, hEq⟩ := hNoEsc () () none trivial
    cases hEq

/-- Positive companion: adding the same new state `none` with NO leaky transition from `some ()`
preserves `ViabilityKernel` intact. -/
def closedExtProc : Process (Option Unit) Unit where
  step s _ t :=
    match s, t with
    | some (), some () => True
    | _, _ => False

def closedExtExp : CarrierExpansion oldLoopProc closedExtProc where
  emb := Option.some
  embInj _ _ h := Option.some.inj h
  stepPres s _ t h := by cases s; cases t; exact h
  stepReflect s _ t h := by cases s; cases t; exact h

theorem conservativeExtensionSelfLoopWitness :
    NoEscape closedExtExp ∧
    ViabilityKernel closedExtProc leakyExtGuard (closedExtExp.emb ()) := by
  have hNoEsc : NoEscape closedExtExp := by
    intro s _ t₂ hStep
    cases s
    cases t₂ with
    | some u => cases u; exact ⟨(), rfl⟩
    | none => exact False.elim hStep
  have hPush : GuardPush closedExtExp.emb oldLoopGuard leakyExtGuard :=
    fun s _ => by cases s; trivial
  exact ⟨hNoEsc, conservativeExtensionPreservesViability hNoEsc hPush (fun _ _ => trivial)⟩

/-! ## 2. Vocabulary Refinement / Concept-Split Dynamics (`VocabRefinement`) -/

section VocabRefinement

variable {S : Type u} {QOld : Type v} {QNew : Type w} {C : Type z}

/-- A vocabulary refinement factoring a coarse observation/name map `qOld` through a finer map
`qNew`: `qOld = coarsen ∘ qNew` (generalizing `填 → 追加 / 只填`). -/
structure VocabRefinement (S : Type u) (QOld : Type v) (QNew : Type w) where
  qOld : S → QOld
  qNew : S → QNew
  coarsen : QNew → QOld
  factor : ∀ s, qOld s = coarsen (qNew s)

/-- Equal fine observations imply equal coarse observations. -/
theorem VocabRefinement.sameNewImpliesSameOld (v : VocabRefinement S QOld QNew)
    {x y : S} (hEq : v.qNew x = v.qNew y) : v.qOld x = v.qOld y :=
  (v.factor x).trans ((congrArg v.coarsen hEq).trans (v.factor y).symm)

/-- **`FiberSplit` is monotone under coarsening (`0`-ax):**
any split that remains under the refined vocabulary `qNew` already existed under `qOld`.
Reuses `Observation.fiberSplitMapCoarsen`. -/
theorem fiberSplitMonotoneUnderCoarsening (v : VocabRefinement S QOld QNew) {P : S → Prop}
    (hSplit : FiberSplit v.qNew P) : FiberSplit v.qOld P :=
  fiberSplitMapCoarsen (fun _ _ h => v.sameNewImpliesSameOld h) hSplit

/-- Every predicate closed under `qOld`-fibers stays closed under `qNew`-fibers. -/
theorem closedMonoUnderRefinement (v : VocabRefinement S QOld QNew) {P : S → Prop}
    (hClosed : Closed (fun x y => v.qOld x = v.qOld y) P) :
    Closed (fun x y => v.qNew x = v.qNew y) P :=
  wideningPreservesClosed (fun _ _ h => v.sameNewImpliesSameOld h) hClosed

/-- Exact summaries are preserved under vocabulary refinement. -/
theorem exactSummaryMonoUnderRefinement (v : VocabRefinement S QOld QNew)
    {live : C → S → Prop} (hExact : ExactSummary live v.qOld) :
    ExactSummary live v.qNew :=
  (exactSummaryIffFibers live v.qNew).mpr fun x y hEq =>
    (exactSummaryIffFibers live v.qOld).mp hExact x y (v.sameNewImpliesSameOld hEq)

/-- Constructive (no-stability) characterization: `P` descends to a decoder on `qNew` iff `qNew`
never conflates two states disagreeing on `P` (reusing `Observation.readsOffIffFibers`). -/
theorem refinementDecodesIffNoConflict (v : VocabRefinement S QOld QNew) (P : S → Prop) :
    (∃ d : QNew → Prop, ∀ s, P s ↔ d (v.qNew s)) ↔
      ∀ x y, v.qNew x = v.qNew y → (P x ↔ P y) :=
  readsOffIffFibers v.qNew P

/-- **Exact iff for split elimination (`refinementResolvesSplitIff`, `0`-ax):**
for any double-negation-stable predicate `P`, a vocabulary refinement eliminates `FiberSplit` iff
`P` becomes exactly decodable from `qNew` (equivalently `qNew` separates every `P`-disagreeing pair). -/
theorem refinementResolvesSplitIff (v : VocabRefinement S QOld QNew) (P : S → Prop)
    (hStable : ∀ s, ¬¬ P s → P s) :
    (¬ FiberSplit v.qNew P) ↔ (∃ d : QNew → Prop, ∀ s, P s ↔ d (v.qNew s)) := by
  constructor
  · intro hNoSplit
    refine (readsOffIffFibers v.qNew P).mpr fun x y hEq => ⟨?_, ?_⟩
    · intro hx
      exact hStable y fun hny => hNoSplit ⟨x, y, hEq, hx, hny⟩
    · intro hy
      exact hStable x fun hnx => hNoSplit ⟨y, x, hEq.symm, hy, hnx⟩
  · rintro hDec hSplit
    exact fiberSplitRefutesReadsOff hSplit hDec

/-- Decidable convenience corollary of `refinementResolvesSplitIff`. -/
theorem refinementResolvesSplitIffDec (v : VocabRefinement S QOld QNew) (P : S → Prop)
    [∀ s, Decidable (P s)] :
    (¬ FiberSplit v.qNew P) ↔ (∃ d : QNew → Prop, ∀ s, P s ↔ d (v.qNew s)) :=
  refinementResolvesSplitIff v P fun _ hnn => Decidable.byContradiction hnn

/-- Exact characterization of when a refinement STRICTLY eliminates a pre-existing coarse split:
some pair merged by `qOld` (`qOld x = qOld y`) is separated by `qNew` (`qNew x ≠ qNew y`) while
splitting `P`, AND `qNew` keeps `P` constant on every new fiber (equivalently admits a `qNew`-decoder). -/
theorem refinementStrictlyResolvesSplitIff (v : VocabRefinement S QOld QNew) (P : S → Prop)
    (hStable : ∀ s, ¬¬ P s → P s) :
    (FiberSplit v.qOld P ∧ ¬ FiberSplit v.qNew P) ↔
      (∃ x y, v.qOld x = v.qOld y ∧ v.qNew x ≠ v.qNew y ∧ P x ∧ ¬ P y) ∧
      (∃ d : QNew → Prop, ∀ s, P s ↔ d (v.qNew s)) := by
  constructor
  · rintro ⟨⟨x, y, hOldEq, hx, hny⟩, hNoNew⟩
    have hNewNe : v.qNew x ≠ v.qNew y := fun hNewEq => hNoNew ⟨x, y, hNewEq, hx, hny⟩
    exact ⟨⟨x, y, hOldEq, hNewNe, hx, hny⟩,
      (refinementResolvesSplitIff v P hStable).mp hNoNew⟩
  · rintro ⟨⟨x, y, hOldEq, _, hx, hny⟩, hDec⟩
    exact ⟨⟨x, y, hOldEq, hx, hny⟩,
      (refinementResolvesSplitIff v P hStable).mpr hDec⟩

/-- Note on necessity of double-negation stability: `refinementResolvesSplitIff`'s forward half
directly implies double-negation elimination on `Bool` (mirroring `FiniteLog.noSplitConverseIsClassical`). -/
theorem refinementResolvesSplitStabilityNecessary
    (hConv : ∀ (P : Bool → Prop),
      ¬ FiberSplit (fun _ : Bool => ()) P → ∃ d : Unit → Prop, ∀ s, P s ↔ d ())
    (p : Prop) (hnn : ¬¬ p) : p :=
  match hConv (fun b => b = true ∨ p) (fun ⟨_, _, _, _, hBad⟩ => hnn fun hp => hBad (Or.inr hp)) with
  | ⟨_, hd⟩ =>
    match (hd false).mpr ((hd true).mp (Or.inl rfl)) with
    | .inl h => Bool.noConfusion h
    | .inr hp => hp

end VocabRefinement

/-! ### Concrete Turn-13 Witness: `填 → 追加 / 只填` (`读首项` Conflates, `读末项` Separates) -/

/-- Two distinct concrete operations formerly merged under coarse name `填`. -/
inductive FillOp where
  | append   -- 追加: always appends the new item to the end of the buffer
  | fillOnly -- 只填: fills only when the buffer is empty

/-- Execute a `FillOp` on a `Nat` list buffer with value `x`. -/
def applyFillOp (op : FillOp) (buf : List Nat) (x : Nat) : List Nat :=
  match op with
  | .append => buf ++ [x]
  | .fillOnly =>
    match buf with
    | [] => [x]
    | _ => buf

/-- Observation `读首项`: reads the first element of the buffer. -/
def readFirst (buf : List Nat) : Option Nat :=
  buf.head?

/-- Observation `读末项`: reads the last element of the buffer (total, zero partiality). -/
def readLast : List Nat → Option Nat
  | [] => none
  | [a] => some a
  | _ :: b :: rest => readLast (b :: rest)

/-- Coarse observation (`读首项` after running `op` on probe buffer `[0]` with value `1`). -/
def turn13QOld (op : FillOp) : Option Nat :=
  readFirst (applyFillOp op [0] 1)

/-- Refined observation (`(读首项, 读末项)` after running `op` on probe buffer `[0]` with value `1`). -/
def turn13QNew (op : FillOp) : Option Nat × Option Nat :=
  (readFirst (applyFillOp op [0] 1), readLast (applyFillOp op [0] 1))

/-- Vocabulary refinement `turn13Ref`: `qOld = Prod.fst ∘ qNew`. -/
def turn13Ref : VocabRefinement FillOp (Option Nat) (Option Nat × Option Nat) where
  qOld := turn13QOld
  qNew := turn13QNew
  coarsen := Prod.fst
  factor _ := rfl

/-- Target concept: distinguishes `追加` (`FillOp.append`) from `只填` (`FillOp.fillOnly`). -/
def isAppend (op : FillOp) : Prop :=
  op = .append

/-- **Turn-13 Concrete Witness (`turn13VocabRefinementWitness`, `0`-ax):**
1. On empty buffer `[]`, `追加` and `只填` produce the exact same result `[1]`.
2. On nonempty probe `[0]`, `读首项` conflates `追加` (`[0, 1]`) and `只填` (`[0]`) as `some 0`.
3. On nonempty probe `[0]`, `读末项` separates `追加` (`some 1`) from `只填` (`some 0`).
4. `isAppend` causes a `FiberSplit` along `turn13QOld`, so no `readFirst`-closed classifier can
   be both sound and complete (`Observation.agreeRefutesClosedCert`).
5. Refining to `turn13QNew` strictly eliminates the split and yields an exact decoder
   (`refinementStrictlyResolvesSplitIff` + `Observation.wideningRefinesSeparates`). -/
theorem turn13VocabRefinementWitness :
    applyFillOp .append [] 1 = applyFillOp .fillOnly [] 1 ∧
    readFirst (applyFillOp .append [0] 1) = readFirst (applyFillOp .fillOnly [0] 1) ∧
    readLast (applyFillOp .append [0] 1) ≠ readLast (applyFillOp .fillOnly [0] 1) ∧
    FiberSplit turn13Ref.qOld isAppend ∧
    ¬ FiberSplit turn13Ref.qNew isAppend ∧
    (∀ cert : FillOp → Prop,
      Closed (fun x y => turn13Ref.qOld x = turn13Ref.qOld y) cert →
      ¬ ((∀ op, isAppend op → cert op) ∧ (∀ op, cert op → isAppend op))) ∧
    (∃ d : Option Nat × Option Nat → Prop, ∀ op, isAppend op ↔ d (turn13Ref.qNew op)) ∧
    (∃ x y : FillOp, turn13Ref.qOld x = turn13Ref.qOld y ∧ turn13Ref.qNew x ≠ turn13Ref.qNew y) := by
  have hLastNe : readLast (applyFillOp .append [0] 1) ≠ readLast (applyFillOp .fillOnly [0] 1) := by
    intro h
    have h10 : (1 : Nat) = 0 := Option.some.inj (h : some 1 = some 0)
    exact Nat.noConfusion h10
  have hNoNewSplit : ¬ FiberSplit turn13Ref.qNew isAppend := by
    rintro ⟨x, y, hEq, hx, hny⟩
    cases x with
    | append =>
      cases y with
      | append => exact hny rfl
      | fillOnly => exact hLastNe (congrArg Prod.snd hEq)
    | fillOnly => cases hx
  have hStable : ∀ op, ¬¬ isAppend op → isAppend op := by
    intro op hnn
    cases op with
    | append => rfl
    | fillOnly =>
      exact False.elim (hnn fun h => by cases h)
  have hStrict := (refinementStrictlyResolvesSplitIff turn13Ref isAppend hStable).mp
    ⟨⟨.append, .fillOnly, rfl, rfl, fun h => by cases h⟩, hNoNewSplit⟩
  refine ⟨rfl, rfl, hLastNe,
    ⟨.append, .fillOnly, rfl, rfl, fun h => by cases h⟩,
    hNoNewSplit, ?_, hStrict.2, ?_⟩
  · intro cert hClosed
    exact (agreeRefutesClosedCert
      (Agree := fun x y => turn13Ref.qOld x = turn13Ref.qOld y)
      (PropU := isAppend)
      (u₁ := .append) (u₂ := .fillOnly)
      rfl rfl (fun h => by cases h) cert hClosed).2.2
  · obtain ⟨x, y, hOld, hNew, _, _⟩ := hStrict.1
    exact ⟨x, y, hOld, hNew⟩

/-! ## 3. Non-Retroactive Cross-Chapter Extension (`NonRetroactiveExt`, `G1`) -/

section NonRetroactiveExt

variable {Sym : Type u} {V : Type v}

/-- Dependency cone of root symbol `r`: `r` itself together with every symbol `r` reaches via
one or more `g.uses` edges. -/
def DepCone (g : DefGraph Sym) (r s : Sym) : Prop :=
  s = r ∨ DepReach g r s

/-- `DepCone g r` is closed under `g.uses` (every dependency of a symbol in the cone stays in it). -/
theorem depConeClosed (g : DefGraph Sym) (r : Sym) : Closed g.uses (DepCone g r) := by
  intro s hs u hUse
  cases hs with
  | inl hEq =>
    exact Or.inr (DepReach.single (Eq.subst (motive := fun x => g.uses x u) hEq hUse))
  | inr hReach =>
    exact Or.inr (depReachTrans hReach (DepReach.single hUse))

/-- Local satisfaction of a `SelfReferenceBoundary.DefSpec` restricted to a subset `cone`. -/
def SatisfiesDefSpecOn {g : DefGraph Sym} (spec : DefSpec g V) (cone : Sym → Prop)
    (val : Sym → V) : Prop :=
  ∀ t, cone t → ¬ IsPrimitive g t → val t = spec.eval t (fun u => val u.1)

/-- **Cone-Scoped Grounded Uniqueness (`wellFoundedUniqueOnCone`, `0`-ax):**
strengthens `SelfReferenceBoundary.wellFoundedUniqueValuation` to any `g.uses`-closed cone where looking
back from each symbol comes to an end. Symbols outside the cone may change freely, and may define each other in a circle, without affecting any
symbol inside the cone. -/
theorem wellFoundedUniqueOnCone {g : DefGraph Sym} {cone : Sym → Prop}
    (ends : ∀ t, cone t → Ends g.uses t) (hClosed : Closed g.uses cone)
    (decPrim : ∀ t, Decidable (IsPrimitive g t))
    (spec : DefSpec g V) (val₁ val₂ : Sym → V)
    (hSat₁ : SatisfiesDefSpecOn spec cone val₁)
    (hSat₂ : SatisfiesDefSpecOn spec cone val₂)
    (hPrim : ∀ p, cone p → IsPrimitive g p → val₁ p = val₂ p) :
    ∀ t, cone t → val₁ t = val₂ t :=
  fun t hCt => carried (K := fun t => val₁ t = val₂ t) (ends t hCt) fun d way same =>
    have hCd := way cone hClosed hCt
    match decPrim d with
    | isTrue hp => hPrim d hCd hp
    | isFalse hnp =>
      (hSat₁ d hCd hnp).trans ((spec.congr d _ _ fun u => same u.1 u.2).trans (hSat₂ d hCd hnp).symm)

/-- **Non-Retroactive Cross-Chapter Extension Preserves Sealed Cone (`0`-ax):**
if chapter 2 extends chapter 1's symbol valuation without rebinding any primitive in `DepCone g r`,
and both chapters satisfy the local definition equations `spec` on `DepCone g r`, where looking back from
`r` comes to an end, then `r` and every symbol in `DepCone g r` retain their exact chapter-1 meaning. -/
theorem nonRetroactiveExtPreservesCone {g : DefGraph Sym} {r : Sym} (ends : Ends g.uses r)
    (decPrim : ∀ t, Decidable (IsPrimitive g t))
    (spec : DefSpec g V) (val₁ val₂ : Sym → V)
    (hSat₁ : SatisfiesDefSpecOn spec (DepCone g r) val₁)
    (hSat₂ : SatisfiesDefSpecOn spec (DepCone g r) val₂)
    (hNoRebind : ∀ p, DepCone g r p → IsPrimitive g p → val₁ p = val₂ p) :
    val₁ r = val₂ r ∧ ∀ s, DepCone g r s → val₁ s = val₂ s :=
  have inCone : ∀ s, DepCone g r s → Ends g.uses s := fun _ hs =>
    hs.elim (fun e => e ▸ ends) fun way =>
      have ⟨n, w⟩ := depReachIffWay.mp way
      ends.back (closureIffWay.mpr ⟨n + 1, w⟩)
  have hAll := wellFoundedUniqueOnCone inCone (depConeClosed g r) decPrim spec val₁ val₂
    hSat₁ hSat₂ hNoRebind
  ⟨hAll r (Or.inl rfl), hAll⟩

/-- A symbol binding environment maps each symbol to an optional value. -/
abbrev Env (Sym : Type u) (V : Type v) := Sym → Option V

/-- Environment `e₂` non-retroactively extends `e₁` if every symbol already bound in `e₁` retains
its exact binding in `e₂`. -/
def EnvExtends (e₁ e₂ : Env Sym V) : Prop :=
  ∀ s v, e₁ s = some v → e₂ s = some v

/-- Symbol `s` was silently rebound between `e₁` and `e₂` if its lookup changed. -/
def Rebound (e₁ e₂ : Env Sym V) (s : Sym) : Prop :=
  e₁ s ≠ e₂ s

/-- Extending an environment with no rebinding inside a cone preserves every lookup inside that
cone — regardless of arbitrary additions or changes outside the cone. -/
theorem envExtPreservesConeLookup {cone : Sym → Prop} {e₁ e₂ : Env Sym V}
    (hNoRebind : ∀ s, cone s → ¬ Rebound e₁ e₂ s)
    (hStable : ∀ s, ¬¬ (e₁ s = e₂ s) → e₁ s = e₂ s) :
    ∀ s, cone s → e₁ s = e₂ s :=
  fun s hCs => hStable s (hNoRebind s hCs)

/-- For an `Option`-valued environment extension (`EnvExtends e₁ e₂`), every symbol already bound
in `cone` automatically stays identically bound — zero decidability or stability needed. -/
theorem envExtendsPreservesSealedCone {cone : Sym → Prop} {e₁ e₂ : Env Sym V}
    (hExt : EnvExtends e₁ e₂) (hSealed : ∀ s, cone s → ∃ v, e₁ s = some v) :
    ∀ s, cone s → e₁ s = e₂ s := by
  intro s hCs
  obtain ⟨v, hv⟩ := hSealed s hCs
  exact hv.trans (hExt s v hv).symm

/-- Direct specialization: any interpreter reading only symbols in `cone` evaluates identically
before and after any non-retroactive environment extension preserving `cone`. -/
theorem nonRetroactiveExtPreservesInterp {cone : Sym → Prop}
    {e₁ e₂ : Env Sym V} {Out : Type w}
    (interp : Env Sym V → Out)
    (hDependsOnly : ∀ a b, (∀ s, cone s → a s = b s) → interp a = interp b)
    (hExt : EnvExtends e₁ e₂) (hSealed : ∀ s, cone s → ∃ v, e₁ s = some v) :
    interp e₁ = interp e₂ :=
  hDependsOnly e₁ e₂ (envExtendsPreservesSealedCone hExt hSealed)

end NonRetroactiveExt

/-! ### Concrete `G1` Silent-Rebind Counterexample (`增 = +2` vs Fallback `增 = +1`) -/

/-- Minimal 3-symbol chapter space mirroring golden counterexample `G1`:
- `zeng` (`0`): primitive author definition (`增`)
- `query` (`1`): defined term (`今有三，增，得几何？` = `3 + zeng`)
- `extra` (`2`): unrelated chapter-2 symbol outside `DepCone g1Graph query` -/
def g1Zeng : Fin 3 := ⟨0, by decide⟩
def g1Query : Fin 3 := ⟨1, by decide⟩
def g1Extra : Fin 3 := ⟨2, by decide⟩

/-- `G1` dependency graph: only `query → zeng`. -/
def g1Graph : FinDefGraph 3 where
  uses t u := decide (t.val = 1) && decide (u.val = 0)

theorem g1GraphRanked : RankedDef g1Graph.toDefGraph := by
  refine ⟨fun t => t.val, fun t u hUse => ?_⟩
  match t, u with
  | ⟨1, _⟩, ⟨0, _⟩ => exact Nat.zero_lt_one
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact Bool.noConfusion hUse
  | ⟨k + 3, hk⟩, _ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)
  | _, ⟨k + 3, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)

theorem g1GraphWellFounded : WellFoundedDef g1Graph.toDefGraph :=
  rankedImpliesWellFounded g1GraphRanked

private def g1Fin3Rec {C : Fin 3 → Sort u}
    (c0 : C g1Zeng) (c1 : C g1Query) (c2 : C g1Extra) : ∀ t : Fin 3, C t
  | ⟨0, _⟩ => c0
  | ⟨1, _⟩ => c1
  | ⟨2, _⟩ => c2
  | ⟨k + 3, hk⟩ => False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)

/-- Local semantic specification for `G1`: `query` adds `3` to `zeng`. -/
def g1Spec : DefSpec g1Graph.toDefGraph Nat where
  eval := g1Fin3Rec
    (fun _ => 0)
    (fun deps => 3 + deps ⟨g1Zeng, rfl⟩)
    (fun _ => 0)
  congr := g1Fin3Rec
    (fun _ _ _ => rfl)
    (fun _ _ hEq => congrArg (3 + ·) (hEq ⟨g1Zeng, rfl⟩))
    (fun _ _ _ => rfl)

/-- Chapter-1 valuation: `增 = 2`, `query = 5`, `extra = 0`. -/
def g1Val1 : Fin 3 → Nat :=
  g1Fin3Rec 2 5 0

/-- Chapter-2 safe extension: `增 = 2` (unchanged), `query = 5`, `extra = 99` (added outside cone). -/
def g1ValSafeExt : Fin 3 → Nat :=
  g1Fin3Rec 2 5 99

/-- Chapter-2 silent-rebind valuation (`G1`): `增 = 1` (rebound to built-in `数继`), `query = 4`! -/
def g1ValSilentRebind : Fin 3 → Nat :=
  g1Fin3Rec 1 4 0

theorem g1ZengIsPrimitive : IsPrimitive g1Graph.toDefGraph g1Zeng := by
  intro u hu
  match u with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact Bool.noConfusion hu
  | ⟨k + 3, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)

theorem g1ExtraIsPrimitive : IsPrimitive g1Graph.toDefGraph g1Extra := by
  intro u hu
  match u with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact Bool.noConfusion hu
  | ⟨k + 3, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)

private theorem g1Satisfies (z e : Nat) :
    SatisfiesDefSpec g1Spec (g1Fin3Rec z (3 + z) e) := by
  intro t hNotPrim
  match t with
  | ⟨0, _⟩ => exact False.elim (hNotPrim g1ZengIsPrimitive)
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => exact False.elim (hNotPrim g1ExtraIsPrimitive)
  | ⟨k + 3, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)

/-- **Concrete `G1` Witness (`silentRebindBreaksOldClaim`, `0`-ax):**
1. All three valuations (`g1Val1`, `g1ValSafeExt`, `g1ValSilentRebind`) satisfy `g1Spec` — local
   verification passes ("核绿") in all three chapters.
2. Adding/changing `g1Extra` outside `DepCone g1Graph.toDefGraph g1Query` preserves `query = 5`
   (by `nonRetroactiveExtPreservesCone`).
3. Silently rebinding `g1Zeng` inside `DepCone g1Graph.toDefGraph g1Query` (`2 → 1`) shifts `query`
   from `5` to `4` — silently breaking the sealed chapter-1 claim `val query = 5`! -/
theorem silentRebindBreaksOldClaim :
    SatisfiesDefSpec g1Spec g1Val1 ∧
    SatisfiesDefSpec g1Spec g1ValSafeExt ∧
    SatisfiesDefSpec g1Spec g1ValSilentRebind ∧
    g1Val1 g1Query = 5 ∧
    g1ValSafeExt g1Query = g1Val1 g1Query ∧
    ¬ DepCone g1Graph.toDefGraph g1Query g1Extra ∧
    DepCone g1Graph.toDefGraph g1Query g1Zeng ∧
    g1ValSilentRebind g1Zeng ≠ g1Val1 g1Zeng ∧
    g1ValSilentRebind g1Query ≠ 5 := by
  have hSat1 : SatisfiesDefSpec g1Spec g1Val1 := g1Satisfies 2 0
  have hSatSafe : SatisfiesDefSpec g1Spec g1ValSafeExt := g1Satisfies 2 99
  have hSatBad : SatisfiesDefSpec g1Spec g1ValSilentRebind := g1Satisfies 1 0
  have hExtraOut : ¬ DepCone g1Graph.toDefGraph g1Query g1Extra := by
    rintro (hEq | hReach)
    · have h21 : (2 : Nat) = 1 := congrArg Fin.val hEq
      exact Nat.noConfusion (Nat.succ.inj h21)
    · cases hReach with
      | single hUse => exact Bool.noConfusion hUse
      | step hUse hRest =>
        rename_i mid
        match mid with
        | ⟨0, _⟩ =>
          cases hRest with
          | single h2 => exact Bool.noConfusion h2
          | step h2 _ => exact Bool.noConfusion h2
        | ⟨1, _⟩ | ⟨2, _⟩ => exact Bool.noConfusion hUse
        | ⟨k + 3, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)
  have hSafeEq : g1Val1 g1Query = g1ValSafeExt g1Query :=
    (nonRetroactiveExtPreservesCone (r := g1Query) (g1GraphWellFounded.apply g1Query)
      (finDefGraphDecidableIsPrimitive g1Graph) g1Spec g1Val1 g1ValSafeExt
      (fun t _ hnp => hSat1 t hnp) (fun t _ hnp => hSatSafe t hnp)
      (fun p hCone _ => by
        match p with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => exact False.elim (hExtraOut hCone)
        | ⟨k + 3, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk))).1
  refine ⟨hSat1, hSatSafe, hSatBad, rfl, hSafeEq.symm, hExtraOut,
    Or.inr (DepReach.single rfl),
    fun h => Nat.noConfusion (Nat.succ.inj h : 0 = 1),
    fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))⟩

/-! ## 4. Symmetry Lifting & Symmetry Breaking under Carrier Expansion -/

section SymmetryLifting

variable {G : Type u} {S₁ : Type v} {S₂ : Type w} {A : Type z}

/-- Witness that a group symmetry on `(S₁, P₁)` lifts along a `CarrierExpansion` to `(S₂, P₂)`
with matching action representation `actA : G → A → A`. -/
structure LiftedSymmetry (sys₁ : CarrierGroupSys G S₁) (sys₂ : CarrierGroupSys G S₂)
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂) (actA : G → A → A) : Prop where
  grpMul : ∀ a b, sys₁.grp.mul a b = sys₂.grp.mul a b
  embEquiv : ∀ g s, e.emb (sys₁.act g s) = sys₂.act g (e.emb s)
  stepEqv₂ : StepEquivariant sys₂ actA P₂

/-- **`liftedSymmetryPreservesExpansion` (`0`-ax):**
whenever a group symmetry lifts along a `CarrierExpansion`:
1. `e.emb` induces a genuine `GroupFactorization.EquivHom sys₁ sys₂` (with `onGroup := id`),
2. `range e.emb` is closed under the lifted `G`-action on `S₂`,
3. `P₁` automatically inherits `StepEquivariant sys₁ actA P₁`,
4. under `GuardInvariant sys₂ G₂` and `∀ s, G₂ (e.emb s) ↔ G₁ s`, `G₁` is `G`-invariant and BOTH
   `ViabilityKernel P₁ G₁` and `ViabilityKernel P₂ G₂` are `G`-invariant (via
   `TransformDynamicsBridge.viabilityKernelInvariant`), and
5. under `NoEscape e`, viability commutes uniformly across every `G`-orbit. -/
theorem liftedSymmetryPreservesExpansion {sys₁ : CarrierGroupSys G S₁}
    {sys₂ : CarrierGroupSys G S₂} {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    {e : CarrierExpansion P₁ P₂} {actA : G → A → A}
    (hLift : LiftedSymmetry sys₁ sys₂ e actA)
    {G₁ : S₁ → Prop} {G₂ : S₂ → Prop}
    (hGuard₂ : GuardInvariant sys₂ G₂)
    (hGuardCompat : ∀ s, G₂ (e.emb s) ↔ G₁ s)
    (hNoEsc : NoEscape e) :
    (∃ hom : EquivHom sys₁ sys₂, hom.onGroup = id ∧ hom.onState = e.emb) ∧
    (∀ g s, ∃ s', sys₂.act g (e.emb s) = e.emb s') ∧
    StepEquivariant sys₁ actA P₁ ∧
    GuardInvariant sys₁ G₁ ∧
    GuardInvariant sys₁ (ViabilityKernel P₁ G₁) ∧
    GuardInvariant sys₂ (ViabilityKernel P₂ G₂) ∧
    (∀ g s, ViabilityKernel P₁ G₁ (sys₁.act g s) ↔
      ViabilityKernel P₂ G₂ (sys₂.act g (e.emb s))) := by
  let hom : EquivHom sys₁ sys₂ :=
    { onGroup := id
      onState := e.emb
      mapMul := hLift.grpMul
      equivariant := hLift.embEquiv }
  have hStep₁ : StepEquivariant sys₁ actA P₁ := by
    intro g s a t hStep
    have h2 : P₂.step (sys₂.act g (e.emb s)) (actA g a) (sys₂.act g (e.emb t)) :=
      hLift.stepEqv₂ g (e.emb s) a (e.emb t) (e.stepPres s a t hStep)
    have h2' : P₂.step (e.emb (sys₁.act g s)) (actA g a) (e.emb (sys₁.act g t)) :=
      Eq.subst (motive := fun u => P₂.step u (actA g a) (e.emb (sys₁.act g t)))
        (hLift.embEquiv g s).symm
        (Eq.subst (motive := fun v => P₂.step (sys₂.act g (e.emb s)) (actA g a) v)
          (hLift.embEquiv g t).symm h2)
    exact e.stepReflect (sys₁.act g s) (actA g a) (sys₁.act g t) h2'
  have hGuard₁ : GuardInvariant sys₁ G₁ := by
    intro g s hGs
    have hG2s : G₂ (e.emb s) := (hGuardCompat s).mpr hGs
    have hG2gs : G₂ (e.emb (sys₁.act g s)) :=
      Eq.subst (motive := G₂) (hLift.embEquiv g s).symm (hGuard₂ g (e.emb s) hG2s)
    exact (hGuardCompat (sys₁.act g s)).mp hG2gs
  have hViab₁ : GuardInvariant sys₁ (ViabilityKernel P₁ G₁) :=
    viabilityKernelInvariant hStep₁ hGuard₁
  have hViab₂ : GuardInvariant sys₂ (ViabilityKernel P₂ G₂) :=
    viabilityKernelInvariant hLift.stepEqv₂ hGuard₂
  refine ⟨⟨hom, rfl, rfl⟩, fun g s => ⟨sys₁.act g s, (hLift.embEquiv g s).symm⟩,
    hStep₁, hGuard₁, hViab₁, hViab₂, fun g s => ?_⟩
  have hIff := (conservativeExtensionViabilityIff hNoEsc hGuardCompat (sys₁.act g s)).symm
  exact Eq.subst (motive := fun u => ViabilityKernel P₁ G₁ (sys₁.act g s) ↔
    ViabilityKernel P₂ G₂ u) (hLift.embEquiv g s) hIff

end SymmetryLifting

/-! ### Explicit Witness: Carrier Expansion Breaks `ℤ/2` Symmetry & Forbids ANY Equivariant Lift -/

/-- Old symmetric process on `Bool`: identity step `s → s` (fully `ℤ/2`-equivariant). -/
def symOldProc : Process Bool Unit where
  step s _ t := t = s

/-- Old symmetric guard: always true. -/
def symOldGuard (_ : Bool) : Prop := True

/-- Expanded asymmetric process on `Option Bool`:
- all old steps `some s → some s` stay intact,
- ONE asymmetric leaky transition `some true → none` is added,
- `some false` does NOT leak, and `none` stays at `none`. -/
def symExpProc : Process (Option Bool) Unit where
  step s _ t :=
    match s, t with
    | some false, some false => True
    | some true, some true => True
    | some true, none => True
    | none, none => True
    | _, _ => False

/-- Expanded guard matching `symOldGuard` on `range Option.some`, failing on `none`. -/
def symExpGuard : Option Bool → Prop
  | some _ => True
  | none => False

/-- Step-faithful embedding of `symOldProc` into `symExpProc`. -/
def symExp : CarrierExpansion symOldProc symExpProc where
  emb := Option.some
  embInj _ _ h := Option.some.inj h
  stepPres s _ t h := by
    cases s <;> cases t
    · exact trivial
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · exact trivial
  stepReflect s _ t h := by
    cases s <;> cases t
    · rfl
    · exact False.elim h
    · exact False.elim h
    · rfl

/-- **Sharpness Witness (`expansionBreaksSymmetryWitness`, `0`-ax):**
1. The old system `(boolSys, symOldProc, symOldGuard)` is fully `ℤ/2`-equivariant and both
   `false` and `true` are viable.
2. `symExp` is a step-faithful `CarrierExpansion` preserving all old states, transitions, and
   guard verdicts (`∀ s, symExpGuard (some s) ↔ symOldGuard s`).
3. Adding the single asymmetric leaky transition `some true → none` breaks `ViabilityKernel`
   symmetry (`some false` remains viable, `some true` fails viability).
4. **No** lifted `ℤ/2` action `sys₂ : CarrierGroupSys Bool (Option Bool)` extending `boolSys` can
   make `symExpProc` `StepEquivariant`! -/
theorem expansionBreaksSymmetryWitness :
    StepEquivariant boolSys (fun _ a => a) symOldProc ∧
    GuardInvariant boolSys symOldGuard ∧
    (∀ s, symExpGuard (symExp.emb s) ↔ symOldGuard s) ∧
    ViabilityKernel symOldProc symOldGuard false ∧
    ViabilityKernel symOldProc symOldGuard true ∧
    ViabilityKernel symExpProc symExpGuard (symExp.emb false) ∧
    ¬ ViabilityKernel symExpProc symExpGuard (symExp.emb true) ∧
    ¬ ∃ (sys₂ : CarrierGroupSys Bool (Option Bool)) (actA : Bool → Unit → Unit),
        (∀ g s, symExp.emb (boolSys.act g s) = sys₂.act g (symExp.emb s)) ∧
        StepEquivariant sys₂ actA symExpProc := by
  have hFalseViab : ViabilityKernel symExpProc symExpGuard (some false) := by
    have hInv : Invariant symExpProc (fun s => s = some false) := by
      intro s _ t hStep hs
      rw [hs] at hStep
      cases t with
      | none => exact False.elim hStep
      | some b =>
        cases b with
        | false => rfl
        | true => exact False.elim hStep
    intro t hReach
    have ht : t = some false := hInv.reach hReach rfl
    rw [ht]; trivial
  have hTrueNotViab : ¬ ViabilityKernel symExpProc symExpGuard (some true) :=
    leakyStepBreaksViability symExp (s := true) (a := ()) (leak := none) trivial (fun h => h)
  refine ⟨fun g _ _ _ h => congrArg (boolXor g) h, fun _ _ h => h,
    fun s => by cases s <;> exact Iff.rfl,
    fun _ _ => trivial, fun _ _ => trivial,
    hFalseViab, hTrueNotViab, ?_⟩
  rintro ⟨sys₂, actA, hEmbEquiv, hStepEqv₂⟩
  have hActTrue : sys₂.act true (some true) = some false := (hEmbEquiv true true).symm
  have hActNone : sys₂.act true none = none := by
    cases h : sys₂.act true none with
    | none => rfl
    | some b =>
      exfalso
      have hCancel := actInvMulCancel sys₂ true none
      rw [h] at hCancel
      have hAlso : sys₂.act (sys₂.grp.inv true) (some b) =
          some (boolXor (sys₂.grp.inv true) b) :=
        (hEmbEquiv (sys₂.grp.inv true) b).symm
      rw [hAlso] at hCancel
      cases hCancel
  have hBadStep : symExpProc.step (sys₂.act true (some true)) (actA true ()) (sys₂.act true none) :=
    hStepEqv₂ true (some true) () none trivial
  rw [hActTrue, hActNone] at hBadStep
  exact hBadStep

end Dao.Core.Structure.OpenCarrierDynamics
