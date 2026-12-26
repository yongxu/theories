import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.Openness
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Core.Structure.OpenRevision

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Coupled Endogenous Revision

**Main theorem.** `disagreementOnlySealsException`: inside `disagreementOnlySys`, any query `x`
outside the revision scope of every fired observation `some (q, b)` in the `n`-step trace keeps
its prior value `base x`.

Constructive (`Init` + `Dao.Core.*` only, without `Dao.Alignment.*` or `Quarantined/` imports)
extension module addressing four structural gaps left open by
`Dao.Core.Structure.OpenRevision` and `Dao.Core.Kernel.Openness`:

1. **Coupled endogenous transition (`CoupledEndogenousSystem`, `coupledStep`):**
   - `localUpdate : Local → Obs → Local` factors strictly through `(loc, obs world')`; there is
     no external `st₂` parameter and no `World → Bool` oracle.
2. **Non-conservative transition patching (`PatchTransition`, `openRevisionStepAsPatch`):**
   - Preserves and reflects old transitions strictly inside `Unchanged : S₁ → Prop`, allowing
     deletion or redirection of bad old transitions outside `Unchanged`.
   - `openRevisionStepAsPatch` recovers conservative `OpenRevisionStep` as the
     `Unchanged := fun _ => True` special case, while `nonemptyPatchAndNoCarrierExpansion`
     constructs a finite patch with no `CarrierExpansion` at all.
3. **Executable consequence splits & indistinguishability
   (`ObservedConsequenceSplit`, `endogenousIndistinguishability`):**
   - Replaces `Openness.DynamicFiberSplit`'s `probe : State → Bool` / `probeSound` oracle with
     an executable interaction word `word : List Act` whose post-interaction observations diverge,
     and shows how any such word induces a sound `DynamicFiberSplit` for the property "same
     observation after `word` as `stateA`". The word and the two worlds are supplied; how a
     system finds them is not treated.
   - Connects `ObsTraceEq` to `Continuation.Same` and proves that trace-indistinguishable worlds
     induce identical local revision trajectories and observation traces at every step `n`.
4. **Self-sealing hazard (`coupledSkipIff`, `flipRequiresConsequenceObservation`,
   `disagreementOnlySealsException`) & two finite-carrier ablation countermodels:**
   - Inside a disagreement-only `CoupledEndogenousSystem` modeled on `SelfRevision.skipIff`
     (redefined locally to keep `Dao.Core.*` free of `Dao.Alignment.*` imports), unprobed queries
     remain pinned to the prior rule `base` unless an independent consequence observation
     `some (q, b)` covering `x` actually fires in `coupledObsTrace`.
   - On the exact same finite carrier `(Bool, Bool, Bool, Bool)`, `worldStep`, `policy`, and
     initial state `(true, false)`, `fullRecoverySys` recovers and stabilizes at `false`, while
     cutting the error-feedback wire (`cutErrorFeedbackSys`) or the self-observation / local-state
     retention wire (`cutSelfObsSys`) each destroys recovery.

## Scope & Honesty

- All results are constructive structural theorems on abstract state-action-observation loops.
- They do not claim that any empirical software system, institution, or runtime satisfies the
  assumed preorder, observation model, or wire-topology boundaries.
- The two ablation countermodels refute any claim that recovery persists after dropping either the
  error-feedback wire or the local-state retention wire on the shared finite carrier.
-/

namespace Dao.Core.Structure.CoupledEndogenousRevision

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.Openness
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Core.Structure.OpenRevision

universe uW uL uA uO u₁ u₂ uS uV uD uX u

/-! ## 1. Coupled Endogenous System & Dynamics -/

/-- A coupled world–learner system whose learner acts strictly from its local state and updates
strictly from `(loc, obs world')` — with no external successor argument `st₂` and no
`World → Bool` oracle. -/
structure CoupledEndogenousSystem
    (World : Type uW) (Local : Type uL) (Act : Type uA) (Obs : Type uO) where
  policy : Local → Act
  worldStep : World → Act → World
  obs : World → Obs
  localUpdate : Local → Obs → Local

/-- One coupled endogenous transition: the learner chooses `policy loc`, the world advances to
`w' = worldStep w (policy loc)`, and the learner updates strictly from `(loc, obs w')`. -/
def CoupledEndogenousSystem.coupledStep
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs)
    (st : World × Local) : World × Local :=
  let w' := sys.worldStep st.1 (sys.policy st.2)
  (w', sys.localUpdate st.2 (sys.obs w'))

/-- Factoring certificate: two worlds yielding the same post-action observation produce the
exact same next local state. -/
theorem coupledStepLocalFactors
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs)
    (w₁ w₂ : World) (loc : Local)
    (hObs : sys.obs (sys.worldStep w₁ (sys.policy loc)) =
            sys.obs (sys.worldStep w₂ (sys.policy loc))) :
    (sys.coupledStep (w₁, loc)).2 = (sys.coupledStep (w₂, loc)).2 :=
  congrArg (sys.localUpdate loc) hObs

/-- Iterate `coupledStep` for `n` discrete steps. -/
def CoupledEndogenousSystem.coupledRun
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs) :
    Nat → World × Local → World × Local
  | 0, st => st
  | n + 1, st => sys.coupledRun n (sys.coupledStep st)

/-- Sequence of post-step observations emitted during an `n`-step coupled run. -/
def CoupledEndogenousSystem.coupledObsTrace
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs) :
    Nat → World × Local → List Obs
  | 0, _ => []
  | n + 1, st =>
    let st' := sys.coupledStep st
    sys.obs st'.1 :: sys.coupledObsTrace n st'

/-- Sequence of actions emitted by the learner during an `n`-step coupled run. -/
def CoupledEndogenousSystem.coupledActTrace
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs) :
    Nat → World × Local → List Act
  | 0, _ => []
  | n + 1, st =>
    sys.policy st.2 :: sys.coupledActTrace n (sys.coupledStep st)

/-- Step unfolding identity for `coupledRun`. -/
theorem coupledRun_succ
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs)
    (n : Nat) (st : World × Local) :
    sys.coupledRun (n + 1) st = sys.coupledRun n (sys.coupledStep st) :=
  rfl

/-- Exact composition law for `coupledRun`. -/
theorem coupledRun_add
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs)
    (m n : Nat) (st : World × Local) :
    sys.coupledRun (m + n) st = sys.coupledRun n (sys.coupledRun m st) := by
  induction m generalizing st with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    have hEq : m + 1 + n = (m + n) + 1 := Nat.succ_add m n
    rw [hEq]
    exact ih (sys.coupledStep st)

/-! ## 2. Non-Conservative Transition Patching (`PatchTransition`) -/

/-- A possibly non-conservative transition update from `P₁` to `P₂` that preserves and reflects
old transitions strictly on `Unchanged : S₁ → Prop`, allowing bad old transitions outside
`Unchanged` to be deleted or redirected. -/
structure PatchTransition
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type uA}
    (P₁ : Process S₁ A) (P₂ : Process S₂ A) where
  emb : S₁ → S₂
  embInj : ∀ x y, emb x = emb y → x = y
  Unchanged : S₁ → Prop
  stepPresOn : ∀ s, Unchanged s → ∀ a t, P₁.step s a t → P₂.step (emb s) a (emb t)
  stepReflectOn : ∀ s, Unchanged s → ∀ a t, P₂.step (emb s) a (emb t) → P₁.step s a t

/-- Inside `Unchanged`, a `PatchTransition` keeps transitions between embedded old states exact. -/
theorem patchKeepsStepsOnUnchanged
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type uA}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (p : PatchTransition P₁ P₂) {s : S₁} (hs : p.Unchanged s) (t : S₁) (a : A) :
    P₂.step (p.emb s) a (p.emb t) ↔ P₁.step s a t :=
  ⟨p.stepReflectOn s hs a t, p.stepPresOn s hs a t⟩

/-- Every `OpenRevisionStep` embeds as a `PatchTransition` with `Unchanged := fun _ => True`. -/
def openRevisionStepAsPatch
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type uA}
    {O₁ : Type uO} {O₂ : Type uO}
    {V : Type uV} {ValW : Type uW}
    {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂) :
    PatchTransition st₁.proc st₂.proc where
  emb := r.exp.emb
  embInj := r.exp.embInj
  Unchanged := fun _ => True
  stepPresOn := fun s _ a t h => r.exp.stepPres s a t h
  stepReflectOn := fun s _ a t h => r.exp.stepReflect s a t h

/-- Conversely, a `PatchTransition` whose `Unchanged` region covers all old states is a
conservative `CarrierExpansion`. -/
def PatchTransition.toCarrierExpansion
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type uA}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (p : PatchTransition P₁ P₂) (hAll : ∀ s, p.Unchanged s) :
    CarrierExpansion P₁ P₂ where
  emb := p.emb
  embInj := p.embInj
  stepPres := fun s a t h => p.stepPresOn s (hAll s) a t h
  stepReflect := fun s a t h => p.stepReflectOn s (hAll s) a t h

/-- Exact round-trip recovery: `openRevisionStepAsPatch` sets `Unchanged := fun _ => True` and
recovers the original `r.exp` definitionally. -/
theorem openRevisionStepAsPatch_recovers
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type uA}
    {O₁ : Type uO} {O₂ : Type uO}
    {V : Type uV} {ValW : Type uW}
    {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂) :
    (∀ s : S₁, (openRevisionStepAsPatch r).Unchanged s) ∧
    (openRevisionStepAsPatch r).toCarrierExpansion (fun _ => trivial) = r.exp :=
  ⟨fun _ => trivial, rfl⟩

/-- Finite traces remaining entirely inside `Unchanged` are preserved forward by a
`PatchTransition`. -/
def TraceInUnchanged
    {S₁ : Type u₁} {A : Type uA}
    (P₁ : Process S₁ A) (Unchanged : S₁ → Prop) :
    S₁ → List A → S₁ → Prop
  | s, [], t => s = t
  | s, a :: as, t => ∃ m, Unchanged s ∧ P₁.step s a m ∧ TraceInUnchanged P₁ Unchanged m as t

theorem patchPreservesUnchangedTrace
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type uA}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (p : PatchTransition P₁ P₂) :
    ∀ {s t : S₁} {as : List A},
      TraceInUnchanged P₁ p.Unchanged s as t →
      Trace P₂ (p.emb s) as (p.emb t)
  | s, t, [], h => by
    subst t
    exact .nil (p.emb s)
  | s, t, a :: as, ⟨m, hs, hStep, hRest⟩ =>
    .cons (p.stepPresOn s hs a m hStep) (patchPreservesUnchangedTrace p hRest)

/-- Process with two self-loops (`false → false` safe, `true → true` bad). -/
def badLoopProc : Process Bool Unit where
  step s _ t := s = t

/-- Repaired process: keeps `false → false`, deletes `true → true`, and redirects `true → false`. -/
def repairedLoopProc : Process Bool Unit where
  step _ _ t := t = false

/-- Concrete non-conservative patch deleting `true → true` and redirecting `true → false` while
leaving `Unchanged := fun s => s = false` intact. -/
def repairLoopPatch : PatchTransition badLoopProc repairedLoopProc where
  emb := id
  embInj := fun _ _ h => h
  Unchanged := fun s => s = false
  stepPresOn := fun _ hs _ _ ht => ht.symm.trans hs
  stepReflectOn := fun _ hs _ _ ht => hs.trans ht.symm

/-- Strict separation: `repairLoopPatch` deletes the bad transition `true → true`, redirects
`true → false`, and NO conservative `CarrierExpansion` exists from `badLoopProc` to
`repairedLoopProc` at all (regardless of embedding). -/
theorem nonemptyPatchAndNoCarrierExpansion :
    badLoopProc.step true () true ∧
    ¬ repairedLoopProc.step true () true ∧
    repairedLoopProc.step true () false ∧
    ¬ badLoopProc.step true () false ∧
    Nonempty (PatchTransition badLoopProc repairedLoopProc) ∧
    ¬ Nonempty (CarrierExpansion badLoopProc repairedLoopProc) := by
  refine ⟨rfl, fun h => Bool.noConfusion h, rfl, fun h => Bool.noConfusion h,
    ⟨repairLoopPatch⟩, ?_⟩
  rintro ⟨e⟩
  have hFalse : e.emb false = false := e.stepPres false () false rfl
  have hTrue : e.emb true = false := e.stepPres true () true rfl
  have hNe : (false : Bool) = true := e.embInj false true (hFalse.trans hTrue.symm)
  exact Bool.noConfusion hNe

/-! ## 3. Executable Consequence Splits & Endogenous Indistinguishability -/

/-- Two worlds agree on all admissible finite observation traces (including the empty word). -/
def ObsTraceEq
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs)
    (w₁ w₂ : World) : Prop :=
  ∀ word : List Act,
    sys.obs (word.foldl sys.worldStep w₁) = sys.obs (word.foldl sys.worldStep w₂)

/-- Exact equivalence between `ObsTraceEq` and `Dao.Core.Kernel.Continuation.Same`. -/
theorem obsTraceEqIffContinuationSame
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs)
    (w₁ w₂ : World) :
    ObsTraceEq sys w₁ w₂ ↔
      Same sys.worldStep (fun o w => sys.obs w = o) w₁ w₂ := by
  constructor
  · intro h ⟨word, o⟩
    change sys.obs (word.foldl sys.worldStep w₁) = o ↔
      sys.obs (word.foldl sys.worldStep w₂) = o
    exact h word ▸ Iff.rfl
  · intro h word
    exact ((h (word, sys.obs (word.foldl sys.worldStep w₁))).mp rfl).symm

/-- Executable consequence split replacing `Openness.DynamicFiberSplit.probeSound`:
two currently indistinguishable worlds are separated by an executable finite action word
`word : List Act` whose post-interaction observations through `sys.obs` diverge. -/
structure ObservedConsequenceSplit
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs) where
  stateA : World
  stateB : World
  obsNowEq : sys.obs stateA = sys.obs stateB
  word : List Act
  obsAfterNe :
    sys.obs (word.foldl sys.worldStep stateA) ≠
    sys.obs (word.foldl sys.worldStep stateB)

/-- Any `ObservedConsequenceSplit` requires a nonempty interaction word. -/
theorem ObservedConsequenceSplit.wordNonempty
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    {sys : CoupledEndogenousSystem World Local Act Obs}
    (split : ObservedConsequenceSplit sys) : split.word ≠ [] := by
  intro hNil
  have hSame : sys.obs (split.word.foldl sys.worldStep split.stateA) =
      sys.obs (split.word.foldl sys.worldStep split.stateB) := by
    rw [hNil]
    exact split.obsNowEq
  exact split.obsAfterNe hSame

/-- Any `ObservedConsequenceSplit` certifies that `stateA` and `stateB` are distinct worlds. -/
theorem ObservedConsequenceSplit.statesNe
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    {sys : CoupledEndogenousSystem World Local Act Obs}
    (split : ObservedConsequenceSplit sys) : split.stateA ≠ split.stateB := by
  intro hEq
  exact split.obsAfterNe (congrArg (fun w => sys.obs (split.word.foldl sys.worldStep w)) hEq)

/-- Constructive refutation: an `ObservedConsequenceSplit` refutes `ObsTraceEq`. -/
theorem ObservedConsequenceSplit.notObsTraceEq
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    {sys : CoupledEndogenousSystem World Local Act Obs}
    (split : ObservedConsequenceSplit sys) :
    ¬ ObsTraceEq sys split.stateA split.stateB :=
  fun h => split.obsAfterNe (h split.word)

/-- Constructive refutation in terms of `Continuation.Same`. -/
theorem ObservedConsequenceSplit.notContinuationSame
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    {sys : CoupledEndogenousSystem World Local Act Obs}
    (split : ObservedConsequenceSplit sys) :
    ¬ Same sys.worldStep (fun o w => sys.obs w = o) split.stateA split.stateB :=
  fun h => split.notObsTraceEq ((obsTraceEqIffContinuationSame sys _ _).mpr h)

/-- Constructive existence characterization of `ObservedConsequenceSplit` between two currently
indistinguishable worlds. -/
theorem existsSplitIffExistsDivergentWord
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    {sys : CoupledEndogenousSystem World Local Act Obs}
    {w₁ w₂ : World} (hNow : sys.obs w₁ = sys.obs w₂) :
    (∃ split : ObservedConsequenceSplit sys,
      split.stateA = w₁ ∧ split.stateB = w₂) ↔
    ∃ word : List Act,
      sys.obs (word.foldl sys.worldStep w₁) ≠
      sys.obs (word.foldl sys.worldStep w₂) := by
  constructor
  · rintro ⟨split, hA, hB⟩
    subst hA
    subst hB
    exact ⟨split.word, split.obsAfterNe⟩
  · rintro ⟨word, hNe⟩
    exact ⟨⟨w₁, w₂, hNow, word, hNe⟩, rfl, rfl⟩

/-- `OntologyStage` induced by an executable consequence split word `split.word`. -/
def ObservedConsequenceSplit.toOntologyStage
    {World : Type u} {Local : Type u} {Act : Type u} {Obs : Type u}
    {sys : CoupledEndogenousSystem World Local Act Obs}
    (split : ObservedConsequenceSplit sys) : OntologyStage.{u} where
  State := World
  Obs := Obs
  Ctx := PUnit.{u + 1}
  obs := sys.obs
  live _ w :=
    sys.obs (split.word.foldl sys.worldStep w) =
    sys.obs (split.word.foldl sys.worldStep split.stateA)

/-- Bridge from a given word: under `DecidableEq Obs`, an `ObservedConsequenceSplit` constructs a
`DynamicFiberSplit` whose `probe` runs `split.word` and compares `sys.obs` with the result from
`split.stateA`. `live` is defined as this same comparison, so the probe decides it by
construction. -/
def ObservedConsequenceSplit.toDynamicFiberSplit
    {World : Type u} {Local : Type u} {Act : Type u} {Obs : Type u}
    {sys : CoupledEndogenousSystem World Local Act Obs}
    [DecidableEq Obs]
    (split : ObservedConsequenceSplit sys) :
    DynamicFiberSplit split.toOntologyStage where
  splitCtx := PUnit.unit
  probe w :=
    match decEq
        (sys.obs (split.word.foldl sys.worldStep w))
        (sys.obs (split.word.foldl sys.worldStep split.stateA)) with
    | isTrue _ => true
    | isFalse _ => false
  probeSound w := by
    change
      (match decEq
          (sys.obs (split.word.foldl sys.worldStep w))
          (sys.obs (split.word.foldl sys.worldStep split.stateA)) with
        | isTrue _ => true
        | isFalse _ => false) = true ↔
      sys.obs (split.word.foldl sys.worldStep w) =
      sys.obs (split.word.foldl sys.worldStep split.stateA)
    cases decEq
        (sys.obs (split.word.foldl sys.worldStep w))
        (sys.obs (split.word.foldl sys.worldStep split.stateA)) with
    | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
    | isFalse h => exact ⟨fun ht => False.elim (Bool.noConfusion ht), fun he => False.elim (h he)⟩
  stateA := split.stateA
  stateB := split.stateB
  obsEq := split.obsNowEq
  liveA := rfl
  notLiveB := fun h => split.obsAfterNe h.symm

/-- Negative theorem (`endogenousIndistinguishability`): two worlds agreeing on all admissible
finite observation traces induce identical local revision trajectories, remain trace-equivalent,
and emit identical observation and action traces at every step `n`. -/
theorem endogenousIndistinguishability
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs)
    {w₁ w₂ : World} (hTrace : ObsTraceEq sys w₁ w₂)
    (loc : Local) (n : Nat) :
    (sys.coupledRun n (w₁, loc)).2 = (sys.coupledRun n (w₂, loc)).2 ∧
    ObsTraceEq sys (sys.coupledRun n (w₁, loc)).1 (sys.coupledRun n (w₂, loc)).1 ∧
    sys.coupledObsTrace n (w₁, loc) = sys.coupledObsTrace n (w₂, loc) ∧
    sys.coupledActTrace n (w₁, loc) = sys.coupledActTrace n (w₂, loc) := by
  induction n generalizing w₁ w₂ loc with
  | zero => exact ⟨rfl, hTrace, rfl, rfl⟩
  | succ n ih =>
    let a := sys.policy loc
    let w₁' := sys.worldStep w₁ a
    let w₂' := sys.worldStep w₂ a
    have hTrace' : ObsTraceEq sys w₁' w₂' := fun word => hTrace (a :: word)
    have hObs' : sys.obs w₁' = sys.obs w₂' := hTrace' []
    have hLoc' : sys.localUpdate loc (sys.obs w₁') = sys.localUpdate loc (sys.obs w₂') :=
      congrArg (sys.localUpdate loc) hObs'
    let loc' := sys.localUpdate loc (sys.obs w₁')
    have hStep₂ : sys.coupledStep (w₂, loc) = (w₂', loc') := by
      change (w₂', sys.localUpdate loc (sys.obs w₂')) = (w₂', loc')
      exact congrArg (fun l => (w₂', l)) hLoc'.symm
    obtain ⟨hLocalEq, hPostTrace, hObsList, hActList⟩ := ih hTrace' loc'
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (sys.coupledRun n (w₁', loc')).2 = (sys.coupledRun n (sys.coupledStep (w₂, loc))).2
      rw [hStep₂]
      exact hLocalEq
    · change ObsTraceEq sys
        (sys.coupledRun n (w₁', loc')).1
        (sys.coupledRun n (sys.coupledStep (w₂, loc))).1
      rw [hStep₂]
      exact hPostTrace
    · change sys.obs w₁' :: sys.coupledObsTrace n (w₁', loc') =
        sys.obs (sys.coupledStep (w₂, loc)).1 :: sys.coupledObsTrace n (sys.coupledStep (w₂, loc))
      rw [hStep₂]
      exact Eq.trans (congrArg (fun o => o :: sys.coupledObsTrace n (w₁', loc')) hObs')
        (congrArg (List.cons (sys.obs w₂')) hObsList)
    · change a :: sys.coupledActTrace n (w₁', loc') =
        a :: sys.coupledActTrace n (sys.coupledStep (w₂, loc))
      rw [hStep₂]
      exact congrArg (List.cons a) hActList

/-- Corollary: no local alarm or revision classifier inside `sys` can separate a safe world from
a hazardous world when they share all admissible observation traces. -/
theorem noCoupledAlarmSeparationOfTraceEq
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs)
    {w₁ w₂ : World} (hTrace : ObsTraceEq sys w₁ w₂)
    (alarm : Local → Bool) (loc : Local) (n : Nat) :
    alarm (sys.coupledRun n (w₁, loc)).2 = alarm (sys.coupledRun n (w₂, loc)).2 :=
  congrArg alarm (endogenousIndistinguishability sys hTrace loc n).1

/-! ## 4. Constructive Self-Sealing Hazard (`skipIff` Analog in `CoupledEndogenousSystem`) -/

/-- Propagation scope of a recorded `(q, b)` outcome under preorder `p`:
`true` propagates upward, `false` propagates downward (mirroring `SelfRevision.Scope` locally
with zero import from `Dao.Alignment.*`). -/
def RevScope {X : Type uX} (p : Preorder X) (q : X) (b : Bool) (x : X) : Prop :=
  if b then p.le q x else p.le x q

instance revScopeDecidable {X : Type uX} (p : Preorder X) [DecidableRel p.le]
    (q : X) (b : Bool) (x : X) : Decidable (RevScope p q b x) :=
  match b with
  | true => inferInstanceAs (Decidable (p.le q x))
  | false => inferInstanceAs (Decidable (p.le x q))

/-- Apply one recorded observation `(q, b)` to a binary response rule. -/
def revRuleStep {X : Type uX} (p : Preorder X) [DecidableRel p.le]
    (q : X) (b : Bool) (cur : X → Bool) (x : X) : Bool :=
  if RevScope p q b x then b else cur x

/-- Replay a newest-first log of recorded observations over a fallback prior rule `base`. -/
def replayLog {X : Type uX} (p : Preorder X) [DecidableRel p.le]
    (log : List (X × Bool)) (base : X → Bool) : X → Bool :=
  log.foldr (fun t cur => revRuleStep p t.1 t.2 cur) base

/-- Exact constructive `skipIff` analog: two opposite prior rules (`false` vs `true`) agree at `x`
after replaying `log` if and only if some recorded entry in `log` covers `x`. -/
theorem coupledSkipIff {X : Type uX} (p : Preorder X) [DecidableRel p.le]
    (log : List (X × Bool)) (x : X) :
    replayLog p log (fun _ => false) x = replayLog p log (fun _ => true) x ↔
    ∃ t, t ∈ log ∧ RevScope p t.1 t.2 x := by
  induction log with
  | nil =>
    constructor
    · intro h
      exact False.elim (Bool.noConfusion h)
    · rintro ⟨_, hMem, _⟩
      cases hMem
  | cons entry rest ih =>
    cases entry with
    | mk q b =>
      change
        (if RevScope p q b x then b else replayLog p rest (fun _ => false) x) =
        (if RevScope p q b x then b else replayLog p rest (fun _ => true) x) ↔
        ∃ t, t ∈ (q, b) :: rest ∧ RevScope p t.1 t.2 x
      cases revScopeDecidable p q b x with
      | isTrue hs =>
        rw [if_pos hs, if_pos hs]
        exact ⟨fun _ => ⟨(q, b), .head rest, hs⟩, fun _ => rfl⟩
      | isFalse hs =>
        rw [if_neg hs, if_neg hs]
        constructor
        · intro hEq
          obtain ⟨t, hMem, hCov⟩ := ih.mp hEq
          exact ⟨t, .tail (q, b) hMem, hCov⟩
        · rintro ⟨t, hMem, hCov⟩
          cases hMem with
          | head => exact False.elim (hs hCov)
          | tail _ hTail => exact ih.mpr ⟨t, hTail, hCov⟩

/-- Hidden environment world for the disagreement-only loop: stores the true environment response
`env` and the most recent emitted feedback `lastFeedback` (`none` on silent agreement,
`some (q, b)` when a disagreement fires). -/
structure ProbeWorld (X : Type uX) where
  env : X → Bool
  lastFeedback : Option (X × Bool)

/-- Local learner state: step index `idx` and newest-first log of actually observed feedbacks. -/
structure LogLearner (X : Type uX) where
  idx : Nat
  log : List (X × Bool)

/-- Disagreement-only `CoupledEndogenousSystem`:
- `policy` predicts `(schedule idx, replayLog p log base (schedule idx))` from local state only;
- `worldStep` emits `none` when prediction matches `env`, and `some (q, env q)` only on mismatch;
- `obs` exposes only `lastFeedback` (never `env`);
- `localUpdate` records `(q, b)` only when `some (q, b)` fires. -/
def disagreementOnlySys {X : Type uX} (p : Preorder X) [DecidableRel p.le]
    (schedule : Nat → X) (base : X → Bool) :
    CoupledEndogenousSystem (ProbeWorld X) (LogLearner X) (X × Bool) (Option (X × Bool)) where
  policy loc :=
    let q := schedule loc.idx
    (q, replayLog p loc.log base q)
  worldStep w a :=
    if a.2 == w.env a.1 then
      ⟨w.env, none⟩
    else
      ⟨w.env, some (a.1, w.env a.1)⟩
  obs w := w.lastFeedback
  localUpdate loc fb :=
    match fb with
    | none => ⟨loc.idx + 1, loc.log⟩
    | some entry => ⟨loc.idx + 1, entry :: loc.log⟩

/-- Generalized self-sealing theorem: along any `n`-step run of `disagreementOnlySys`, if the
learner's verdict at `x` differs from its starting verdict at `loc`, then some independent
consequence observation `some (q, b)` covering `x` actually fired in `coupledObsTrace`. -/
theorem flipRequiresConsequenceObservationAux {X : Type uX} (p : Preorder X) [DecidableRel p.le]
    (schedule : Nat → X) (base : X → Bool)
    (w : ProbeWorld X) (loc : LogLearner X) (n : Nat) (x : X)
    (hFlip :
      replayLog p ((disagreementOnlySys p schedule base).coupledRun n (w, loc)).2.log base x ≠
      replayLog p loc.log base x) :
    ∃ q b,
      some (q, b) ∈ (disagreementOnlySys p schedule base).coupledObsTrace n (w, loc) ∧
      RevScope p q b x := by
  induction n generalizing w loc with
  | zero =>
    exact False.elim (hFlip rfl)
  | succ n ih =>
    let sys := disagreementOnlySys p schedule base
    let w' := sys.worldStep w (sys.policy loc)
    let loc' := sys.localUpdate loc (sys.obs w')
    cases hFb : sys.obs w' with
    | none =>
      have hLocEq : loc' = ⟨loc.idx + 1, loc.log⟩ := by
        change sys.localUpdate loc (sys.obs w') = ⟨loc.idx + 1, loc.log⟩
        rw [hFb]
        rfl
      have hFlip' :
          replayLog p (sys.coupledRun n (w', loc')).2.log base x ≠
          replayLog p loc'.log base x := by
        have hStart : replayLog p loc'.log base x = replayLog p loc.log base x := by
          rw [hLocEq]
        intro hEq
        exact hFlip (hEq.trans hStart)
      obtain ⟨q, b, hMem, hCov⟩ := ih w' loc' hFlip'
      exact ⟨q, b, .tail (sys.obs w') hMem, hCov⟩
    | some entry =>
      cases entry with
      | mk q b =>
        cases revScopeDecidable p q b x with
        | isTrue hs =>
          refine ⟨q, b, ?_, hs⟩
          change some (q, b) ∈ sys.obs w' :: sys.coupledObsTrace n (w', loc')
          rw [hFb]
          exact .head _
        | isFalse hs =>
          have hLocEq : loc' = ⟨loc.idx + 1, (q, b) :: loc.log⟩ := by
            change sys.localUpdate loc (sys.obs w') = ⟨loc.idx + 1, (q, b) :: loc.log⟩
            rw [hFb]
            rfl
          have hUnchanged : replayLog p loc'.log base x = replayLog p loc.log base x := by
            rw [hLocEq]
            change (if RevScope p q b x then b else replayLog p loc.log base x) =
              replayLog p loc.log base x
            rw [if_neg hs]
          have hFlip' :
              replayLog p (sys.coupledRun n (w', loc')).2.log base x ≠
              replayLog p loc'.log base x := by
            intro hEq
            exact hFlip (hEq.trans hUnchanged)
          obtain ⟨q', b', hMem, hCov⟩ := ih w' loc' hFlip'
          exact ⟨q', b', .tail (sys.obs w') hMem, hCov⟩

/-- Corollary from empty log: inside `disagreementOnlySys`, starting from `log = []`, a prediction
at `x` can depart from `base x` only if an independent consequence observation `some (q, b)`
covering `x` actually appeared in `coupledObsTrace`. -/
theorem flipRequiresConsequenceObservation {X : Type uX} (p : Preorder X) [DecidableRel p.le]
    (schedule : Nat → X) (base : X → Bool)
    (w : ProbeWorld X) (n : Nat) (x : X)
    (hFlip :
      replayLog p ((disagreementOnlySys p schedule base).coupledRun n (w, ⟨0, []⟩)).2.log base x ≠
      base x) :
    ∃ q b,
      some (q, b) ∈ (disagreementOnlySys p schedule base).coupledObsTrace n (w, ⟨0, []⟩) ∧
      RevScope p q b x :=
  flipRequiresConsequenceObservationAux p schedule base w ⟨0, []⟩ n x hFlip

/-- Self-sealing contrapositive: if no observation covering `x` fires along an `n`-step run, then
even when `w.env x = !base x`, the learner stays strictly pinned to `base x` (and fails at `x`). -/
theorem disagreementOnlySealsException {X : Type uX} (p : Preorder X) [DecidableRel p.le]
    (schedule : Nat → X) (base : X → Bool)
    (w : ProbeWorld X) (n : Nat) (x : X)
    (hNoObs : ∀ q b,
      some (q, b) ∈ (disagreementOnlySys p schedule base).coupledObsTrace n (w, ⟨0, []⟩) →
      ¬ RevScope p q b x) :
    replayLog p ((disagreementOnlySys p schedule base).coupledRun n (w, ⟨0, []⟩)).2.log base x =
    base x := by
  cases h :
      replayLog p ((disagreementOnlySys p schedule base).coupledRun n (w, ⟨0, []⟩)).2.log base x with
  | false =>
    cases hb : base x with
    | false => rfl
    | true =>
      have hNe :
          replayLog p ((disagreementOnlySys p schedule base).coupledRun n (w, ⟨0, []⟩)).2.log base x ≠
          base x := by
        rw [h, hb]
        intro hEq
        exact Bool.noConfusion hEq
      obtain ⟨q, b, hMem, hCov⟩ :=
        flipRequiresConsequenceObservation p schedule base w n x hNe
      exact False.elim (hNoObs q b hMem hCov)
  | true =>
    cases hb : base x with
    | true => rfl
    | false =>
      have hNe :
          replayLog p ((disagreementOnlySys p schedule base).coupledRun n (w, ⟨0, []⟩)).2.log base x ≠
          base x := by
        rw [h, hb]
        intro hEq
        exact Bool.noConfusion hEq
      obtain ⟨q, b, hMem, hCov⟩ :=
        flipRequiresConsequenceObservation p schedule base w n x hNe
      exact False.elim (hNoObs q b hMem hCov)

/-- Concrete 2-point finite witness of disagreement-only sealing:
`false ≤ true` (`p`), `base := fun _ => true`, environment has a hidden exception at `true`
(`env false = true`, `env true = false`), and the schedule repeatedly queries only `false`.
Every step produces silent agreement (`none`), so `true` stays permanently sealed at `true`
even though `env true = false`. -/
def twoPointPreorder : Preorder Bool where
  le a b :=
    match a, b with
    | false, _ => true = true
    | true, true => true = true
    | true, false => true = false
  refl a := by cases a <;> rfl
  trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (Bool.noConfusion hab)
    · exact False.elim (Bool.noConfusion hab)
    · exact False.elim (Bool.noConfusion hbc)
    · rfl

instance twoPointDecLe : DecidableRel twoPointPreorder.le := fun a b =>
  match a, b with
  | false, _ => isTrue rfl
  | true, true => isTrue rfl
  | true, false => isFalse (fun h => Bool.noConfusion h)

def sealedEnv : Bool → Bool
  | false => true
  | true => false

theorem disagreementOnlySealedTwoPointWitness (n : Nat) :
    let sys := disagreementOnlySys twoPointPreorder (fun _ => false) (fun _ => true)
    let w : ProbeWorld Bool := ⟨sealedEnv, none⟩
    (sys.coupledRun n (w, ⟨0, []⟩)).2.log = [] ∧
    replayLog twoPointPreorder (sys.coupledRun n (w, ⟨0, []⟩)).2.log (fun _ => true) true = true ∧
    sealedEnv true = false := by
  let sys := disagreementOnlySys twoPointPreorder (fun _ => false) (fun _ => true)
  let w : ProbeWorld Bool := ⟨sealedEnv, none⟩
  have hLog : ∀ (k : Nat) (idx : Nat),
      (sys.coupledRun k (w, ⟨idx, []⟩)).2.log = [] := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro idx
      exact ih (idx + 1)
  refine ⟨hLog n 0, ?_, rfl⟩
  rw [hLog n 0]
  rfl

/-! ## 5. Two Concrete Finite-Carrier Ablation Countermodels -/

/-- Shared finite carrier dynamics: `World = Local = Act = Obs = Bool`.
Action `true` applies the patch (`worldStep _ true = false`, healthy);
action `false` leaves the underlying fault active (`worldStep _ false = true`, faulted). -/
def sharedWorldStep (_w a : Bool) : Bool := !a

def sharedPolicy (loc : Bool) : Bool := loc

/-- Full coupled recovery system using BOTH wires:
- error-feedback wire (`obs := id`, exposing post-action fault status);
- self-observation / local-state retention wire (`localUpdate loc err := loc || err`). -/
def fullRecoverySys : CoupledEndogenousSystem Bool Bool Bool Bool where
  policy := sharedPolicy
  worldStep := sharedWorldStep
  obs w := w
  localUpdate loc err := loc || err

/-- Ablation 1: cuts the **error-feedback wire** (`obs := fun _ => false`), keeping `worldStep`,
`policy`, and `localUpdate` identical to `fullRecoverySys`. -/
def cutErrorFeedbackSys : CoupledEndogenousSystem Bool Bool Bool Bool where
  policy := sharedPolicy
  worldStep := sharedWorldStep
  obs _ := false
  localUpdate loc err := loc || err

/-- Ablation 2: cuts the **self-observation / local-state retention wire**
(`localUpdate _ err := err`, ignoring `loc`), keeping `worldStep`, `policy`, and `obs` identical
to `fullRecoverySys`. -/
def cutSelfObsSys : CoupledEndogenousSystem Bool Bool Bool Bool where
  policy := sharedPolicy
  worldStep := sharedWorldStep
  obs w := w
  localUpdate _ err := err

/-- `fullRecoverySys` transitions `(true, false) → (true, true) → (false, true)` and stays at
`(false, true)` for all `n ≥ 2`. -/
theorem fullRecoveryRecovers :
    ∀ n : Nat, 2 ≤ n → fullRecoverySys.coupledRun n (true, false) = (false, true) := by
  have hStable : ∀ k : Nat, fullRecoverySys.coupledRun k (false, true) = (false, true) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  intro n hn
  match n with
  | 0 => cases Nat.not_succ_le_zero 1 hn
  | 1 => cases Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hn)
  | k + 2 => exact hStable k

/-- Ablation 1 countermodel: cutting the error-feedback wire traps the system at `(true, false)`
for every step `n`. -/
theorem cutErrorFeedbackStaysFaulted :
    ∀ n : Nat, cutErrorFeedbackSys.coupledRun n (true, false) = (true, false) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Ablation 2 countermodel: cutting the self-observation / local-state retention wire produces
a permanent period-2 oscillation `(true, true) ↔ (false, false)` after step 1. -/
theorem cutSelfObsOscillates :
    ∀ k : Nat,
      cutSelfObsSys.coupledRun (2 * k + 1) (true, false) = (true, true) ∧
      cutSelfObsSys.coupledRun (2 * k + 2) (true, false) = (false, false) := by
  intro k
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by
      have hm : 2 * (k + 1) = 2 * k + 2 := Nat.mul_succ 2 k
      rw [hm]
    have h2 : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := rfl
    have hStep1 : cutSelfObsSys.coupledRun (2 * (k + 1) + 1) (true, false) = (true, true) := by
      rw [h1, coupledRun_add cutSelfObsSys (2 * k + 2) 1 (true, false), ih.2]
      rfl
    have hStep2 : cutSelfObsSys.coupledRun (2 * (k + 1) + 2) (true, false) = (false, false) := by
      rw [h2, coupledRun_add cutSelfObsSys (2 * (k + 1) + 1) 1 (true, false), hStep1]
      rfl
    exact ⟨hStep1, hStep2⟩

/-- Combined anti-`DE-02` ablation verdict on the identical finite carrier `(Bool, Bool, Bool, Bool)`,
identical `worldStep`, identical `policy`, and identical initial state `(true, false)`:
`fullRecoverySys` stabilizes at `false` from step 2 onward, while neither ablation ever
stabilizes at `false`. -/
theorem fullRecoversBothAblationsFail :
    (∀ n : Nat, 2 ≤ n → (fullRecoverySys.coupledRun n (true, false)).1 = false) ∧
    (¬ ∃ N : Nat, ∀ n : Nat, N ≤ n → (cutErrorFeedbackSys.coupledRun n (true, false)).1 = false) ∧
    (¬ ∃ N : Nat, ∀ n : Nat, N ≤ n → (cutSelfObsSys.coupledRun n (true, false)).1 = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact congrArg Prod.fst (fullRecoveryRecovers n hn)
  · rintro ⟨N, hN⟩
    have hBad : (cutErrorFeedbackSys.coupledRun N (true, false)).1 = true :=
      congrArg Prod.fst (cutErrorFeedbackStaysFaulted N)
    have hGood : (cutErrorFeedbackSys.coupledRun N (true, false)).1 = false :=
      hN N (Nat.le_refl N)
    exact Bool.noConfusion (hGood.symm.trans hBad)
  · rintro ⟨N, hN⟩
    have hLe : N ≤ 2 * N + 1 := by
      have h1 : N ≤ N + N := Nat.le_add_right N N
      have h2 : 2 * N = N + N := Nat.two_mul N
      have h3 : N ≤ 2 * N := h2 ▸ h1
      exact Nat.le_trans h3 (Nat.le_succ (2 * N))
    have hBad : (cutSelfObsSys.coupledRun (2 * N + 1) (true, false)).1 = true :=
      congrArg Prod.fst (cutSelfObsOscillates N).1
    have hGood : (cutSelfObsSys.coupledRun (2 * N + 1) (true, false)).1 = false :=
      hN (2 * N + 1) hLe
    exact Bool.noConfusion (hGood.symm.trans hBad)

end Dao.Core.Structure.CoupledEndogenousRevision
