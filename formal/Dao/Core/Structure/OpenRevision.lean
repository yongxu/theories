import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Kernel.BeliefFilter
import Dao.Core.Structure.SelfReferenceBoundary
import Dao.Core.Kernel.Openness
import Dao.Core.Structure.ChoiceScope
import Dao.Core.Structure.UnifiedDynamicsBus
import Dao.Core.Structure.SpineBus

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# What a Given Revision Step Preserves

**Main theorem.** `openRevisionPreserves`: given an `OpenRevisionStep` with `NoEscape`,
`GuardPush`, `VocabStep`, `NonRetroactiveCone`, and a well-formed write state with an allocated
untainted anchor, the revision step preserves the dependency-cone valuation, viability kernel,
observation distinctions, anchor non-capture, and prior question rows.

**See also.** `Dao.Core.Structure.CoupledEndogenousRevision` is the primary revision model
(`localUpdate`, `PatchTransition`, `ObservedConsequenceSplit`, `disagreementOnlySealsException`,
ablation countermodels); `Dao.Core.Structure.CoupledEndogenousRevision.openRevisionStepAsPatch`
shows `OpenRevisionStep` is its conservative (`Unchanged := fun _ => True`) bundled 5-component
special case. Coupling `DynamicWriteGraph` capability evolution into endogenous revision remains
open.

Constructive (`Init` + `Dao.Core.*` only) model of simultaneous
open revision across five bundled components:

1. State carrier and transition relation (`OpenCarrierDynamics.CarrierExpansion`);
2. Observation vocabulary (`OpenCarrierDynamics.VocabRefinement` via explicit `VocabStep`);
3. Operational write-graph capability state (`DynamicWriteGraph.ocapNoPullProcess` /
   `ocapPolicyInternalProcess` — **never** assuming `AirGapCut` at the post-state);
4. Definition dependency graph, local specification, and symbol valuation
   (`SelfReferenceBoundary.DefGraph`, `DefSpec`, `OpenCarrierDynamics.DepCone`,
   `SatisfiesDefSpecOn`);
5. Carrier-indexed internal question table (`Openness.Says`, `Openness.claimsGap`,
   `Openness.Unfolds`, `Openness.Unfolds.neverReturns`).

Items 1, 2 and 5 share the carrier and the embedding `r.exp.emb`. Beyond that the model states no law
linking the five, and `openRevisionPreserves` is a conjunction of five separately proved
facts.

## What "Revision" Means Here

- **Conservative extension.** `CarrierExpansion` carries `stepPres` and `stepReflect`, so a step neither
  removes nor adds a transition between old states (`openRevisionKeepsOldSteps`). Under `NoEscape`,
  traces between old states are also exactly the old ones
  (`OpenCarrierDynamics.conservativeExtensionTraceIff`). Correcting old behavior by deleting or
  redirecting a bad old transition is therefore outside this model.
- **The successor is given.** `st₂` is an argument; nothing in `st₁` produces or selects it.
- **No grant operation.** The write rules (`DynamicWriteGraph.ocapNoPullStep`) have no operation that
  gives write authority to an already allocated node (`ocapNoPullStepKeepsOldWriteAuthority`).
  Non-capture is a safety invariant of these rules, not of arbitrary self-revision.
- **What the examples move.** Along the chain in `openRevisionBoolUnfoldingWitness` only `qTable`
  changes; in `movingWriteGraphStep` only the write graph changes.

## Anti-Tautology Discipline: Assumed vs. Derived vs. Not Answered

- **Assumed premises** (explicitly passed to theorems, never hidden):
  - `NoEscape r.exp` (no transition from `range r.exp.emb` leaks outside it);
  - `GuardPush r.exp.emb st₁.guard st₂.guard` (old guard verdicts persist on embedded states);
  - `VocabStep r.exp.emb st₁.obs st₂.obs` (explicit coarsening map `coarsen : O₂ → O₁` factoring
    `st₁.obs = coarsen ∘ st₂.obs ∘ r.exp.emb`);
  - `NonRetroactiveCone` (well-founded `st₁.defGraph`, decidable primitiveness, matching outgoing
    edges and local `DefSpec` on `DepCone st₁.defGraph root`, local satisfaction on both states,
    and no primitive rebinding inside `DepCone`);
  - operational `Reach ocapNoPullProcess st₁.writeCfg st₂.writeCfg` step discipline (with persistent
    `policyTainted`, `¬ policyTainted src` checks, and tainted `policySpawn`) starting from a
    `DynWellFormed` state with allocated, untainted `anchor` (for frozen anchor value invariance,
    the stronger restriction `Reach ocapPolicyInternalProcess` where no external step fires);
  - `r.qRetain` (every prior question row remains representable on the embedded old carrier);
  - for `openRevisionDiagonalOpenness` only: `hEmbId` (one fixed carrier with identity embeddings,
    which also fixes the process at every stage, `openRevisionChainFixesProcess`) and `hChase` (each
    successor table adjoins the previous stage's diagonal gap). `hChase` is assumed, not derived.
- **Derived consequences**:
  - valuation invariance across the entire sealed `DepCone` (`openRevisionPreservesCone`);
  - forward transfer of `ViabilityKernel` and `Fixpoint.Gfp` (`openRevisionTransfersViability`),
    plus `BeliefFilter.ObsRun` / `beliefAlong` lifting and guard retention under `coarsen`-compatible
    observation-history policies (`openRevisionBeliefTraceCompat`);
  - persistence of observation separation, `Closed` fiber predicates, and `ExactSummary`
    (`openRevisionPreservesDistinction`, `openRevisionPreservesClosedAndSummary`);
  - post-revision non-capture (`DynWellFormed`, `alloc anchor`, `¬ policyTainted anchor`,
    `¬ WriteClosure`, and `Nonempty (AirGapCut ...)`), derived strictly from
    `DynamicWriteGraph.ocapNoPullPreservesExternalExclusion` and
    `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut` — **not** assumed as `AirGapPreserved`
    (`openRevisionNonCapture`, `openRevisionFrozenAnchorInvariance`);
  - question-table retention, and diagonal incompleteness / `neverReturns` across open unfolding
    chains that satisfy `hEmbId` and `hChase` (`openRevisionDiagonalOpenness`, `openRevisionBoolUnfoldingWitness`).
- **Explicitly NOT answered (`验 ⊭`, `独 ⊭`)**:
  - conditional preservation proves which structural invariants survive *if* the listed guards
    hold; it does **not** claim that any empirical software system, institution, or runtime
    satisfies `NoEscape`, `GuardPush`, `VocabStep`, `NonRetroactiveCone`, or `ocapNoPullProcess`;
  - it does **not** explain how or why a successor in reality discovers an unmodeled mistake and
    redirects (`验 ⊭`), nor which guards, vocabularies, anchors, or questions ought to be kept
    (`独 ⊭`).

## Classical Mathematical Counterparts (Zero Fake Novelty)

All proofs are constructive combinations of standard formal-methods constructions:
- Conservative model extensions & well-founded definitional stratification (`DefGraph`, `DepCone`,
  `NonRetroactiveCone`);
- Transition-system simulations, bisimulation-style refinement, and invariance kernels,
  where every run stays, so not Aubin's viability kernels (`CarrierExpansion`, `DynHom`,
  `ViabilityKernel`, `Fixpoint.Gfp`);
- Observation refinement / Blackwell-style sufficiency and subset belief construction
  (`VocabRefinement`, `BeliefFilter.ObsRun`, `beliefAlong`);
- Object-capability noninterference, taint monotonicity, and directed graph cutsets
  (`ocapNoPullProcess`, `WriteClosure`, `AirGapCut`);
- Cantor / Lawvere / Tarski diagonalization (`Openness.claimsGap`, `Unfolds.neverReturns`).
-/

namespace Dao.Core.Structure.OpenRevision

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.BeliefFilter
open Dao.Core.Kernel.Openness
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Structure.SelfReferenceBoundary
open Dao.Core.Structure.UnifiedDynamicsBus
open Dao.Core.Structure.SpineBus

universe u₁ u₂ u₃ w v₁ v₂ v₃ uV uW uS uD uC

/-! ## 1. Bundled Revision State, Guards & `OpenRevisionStep` -/

/-- A bundled snapshot of an open evolving system: dynamics, observation map, viability guard,
operational object-capability write-graph configuration, definition graph with local specification
and valuation, and carrier-indexed internal question table. -/
structure RevisionState
    (S : Type u₁) (A : Type w) (O : Type v₁)
    (V : Type uV) (ValW : Type uW)
    (Sym : Type uS) (ValD : Type uD) where
  proc : Process S A
  obs : S → O
  guard : S → Prop
  writeCfg : DynConfig V ValW
  defGraph : DefGraph Sym
  defSpec : DefSpec defGraph ValD
  defVal : Sym → ValD
  qTable : S → S → Prop

/-- Project a `RevisionState` onto the canonical `UnifiedDynamicsBus.DynSys` backbone. -/
def RevisionState.toDynSys
    {S : Type u₁} {A : Type w} {O : Type v₁}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    (st : RevisionState S A O V ValW Sym ValD) : DynSys S A O :=
  dynSysOfProcess st.proc st.obs st.guard

/-- Explicit constructive vocabulary refinement between an old observation map `obs₁` on `S₁`
and a new observation map `obs₂` on `S₂` pulled back along `emb : S₁ → S₂`:
`∀ s, obs₁ s = coarsen (obs₂ (emb s))`. -/
structure VocabStep
    {S₁ : Type u₁} {S₂ : Type u₂} {O₁ : Type v₁} {O₂ : Type v₂}
    (emb : S₁ → S₂) (obs₁ : S₁ → O₁) (obs₂ : S₂ → O₂) where
  coarsen : O₂ → O₁
  factor : ∀ s : S₁, obs₁ s = coarsen (obs₂ (emb s))

/-- View a `VocabStep` directly as an `OpenCarrierDynamics.VocabRefinement`. -/
def VocabStep.toRefinement
    {S₁ : Type u₁} {S₂ : Type u₂} {O₁ : Type v₁} {O₂ : Type v₂}
    {emb : S₁ → S₂} {obs₁ : S₁ → O₁} {obs₂ : S₂ → O₂}
    (vs : VocabStep emb obs₁ obs₂) : VocabRefinement S₁ O₁ O₂ where
  qOld := obs₁
  qNew := fun s => obs₂ (emb s)
  coarsen := vs.coarsen
  factor := vs.factor

/-- Sequential composition of `VocabStep` witnesses. -/
def VocabStep.comp
    {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type u₃}
    {O₁ : Type v₁} {O₂ : Type v₂} {O₃ : Type v₃}
    {emb₁₂ : S₁ → S₂} {emb₂₃ : S₂ → S₃}
    {obs₁ : S₁ → O₁} {obs₂ : S₂ → O₂} {obs₃ : S₃ → O₃}
    (v₁₂ : VocabStep emb₁₂ obs₁ obs₂) (v₂₃ : VocabStep emb₂₃ obs₂ obs₃) :
    VocabStep (fun s => emb₂₃ (emb₁₂ s)) obs₁ obs₃ where
  coarsen o₃ := v₁₂.coarsen (v₂₃.coarsen o₃)
  factor s := (v₁₂.factor s).trans (congrArg v₁₂.coarsen (v₂₃.factor (emb₁₂ s)))

/-- Local agreement of two `DefSpec` evaluators on a subset `cone` (for non-primitive terms of
`g₁`), phrased on total valuations to avoid dependent-type casts. -/
def ConeSpecAgree {Sym : Type uS} {ValD : Type uD}
    {g₁ g₂ : DefGraph Sym} (spec₁ : DefSpec g₁ ValD) (spec₂ : DefSpec g₂ ValD)
    (cone : Sym → Prop) : Prop :=
  ∀ t, cone t → ¬ IsPrimitive g₁ t → ∀ val : Sym → ValD,
    spec₂.eval t (fun u => val u.1) = spec₁.eval t (fun u => val u.1)

/-- If `g₁` and `g₂` agree on all outgoing dependency edges from every symbol in `DepCone g₁ r`,
then their dependency cones from `r` coincide pointwise. -/
theorem depConeEqOfEdgeAgree {Sym : Type uS} {g₁ g₂ : DefGraph Sym} {root : Sym}
    (hEdge : ∀ t, DepCone g₁ root t → ∀ u, g₂.uses t u ↔ g₁.uses t u) :
    ∀ s, DepCone g₂ root s ↔ DepCone g₁ root s := by
  have reachFwd : ∀ {a b : Sym}, DepReach g₁ a b → DepCone g₁ root a → DepReach g₂ a b := by
    intro a b hR
    induction hR with
    | @single x y hxy =>
      intro hx
      exact DepReach.single ((hEdge x hx y).mpr hxy)
    | @step x y z hxy _ ih =>
      intro hx
      have hy : DepCone g₁ root y := depConeClosed g₁ root x hx y hxy
      exact DepReach.step ((hEdge x hx y).mpr hxy) (ih hy)
  have reachBwd : ∀ {a b : Sym}, DepReach g₂ a b → DepCone g₁ root a → DepReach g₁ a b := by
    intro a b hR
    induction hR with
    | @single x y hxy =>
      intro hx
      exact DepReach.single ((hEdge x hx y).mp hxy)
    | @step x y z hxy _ ih =>
      intro hx
      have hxy₁ : g₁.uses x y := (hEdge x hx y).mp hxy
      have hy : DepCone g₁ root y := depConeClosed g₁ root x hx y hxy₁
      exact DepReach.step hxy₁ (ih hy)
  intro s
  exact ⟨fun hs => match hs with
      | Or.inl hEq => Or.inl hEq
      | Or.inr hR => Or.inr (reachBwd hR (Or.inl rfl)),
    fun hs => match hs with
      | Or.inl hEq => Or.inl hEq
      | Or.inr hR => Or.inr (reachFwd hR (Or.inl rfl))⟩

/-- If `g₁` and `g₂` agree on outgoing edges from `t`, primitiveness at `t` coincides. -/
theorem isPrimitiveIffOfEdgeAgree {Sym : Type uS} {g₁ g₂ : DefGraph Sym} {t : Sym}
    (hEdge : ∀ u, g₂.uses t u ↔ g₁.uses t u) :
    IsPrimitive g₂ t ↔ IsPrimitive g₁ t :=
  ⟨fun h u hu => h u ((hEdge u).mpr hu), fun h u hu => h u ((hEdge u).mp hu)⟩

/-- Non-retroactive extension witness restricted to `DepCone g₁ root`: symbols outside the cone
may be added, rewired, or rebound freely without affecting the sealed cone. -/
structure NonRetroactiveCone {Sym : Type uS} {ValD : Type uD}
    (g₁ g₂ : DefGraph Sym) (spec₁ : DefSpec g₁ ValD) (spec₂ : DefSpec g₂ ValD)
    (val₁ val₂ : Sym → ValD) (root : Sym) where
  wf₁ : WellFoundedDef g₁
  decPrim₁ : ∀ t, Decidable (IsPrimitive g₁ t)
  edgeAgree : ∀ t, DepCone g₁ root t → ∀ u, g₂.uses t u ↔ g₁.uses t u
  specAgree : ConeSpecAgree spec₁ spec₂ (DepCone g₁ root)
  sat₁ : SatisfiesDefSpecOn spec₁ (DepCone g₁ root) val₁
  sat₂ : SatisfiesDefSpecOn spec₂ (DepCone g₂ root) val₂
  noPrimRebind : ∀ p, DepCone g₁ root p → IsPrimitive g₁ p → val₁ p = val₂ p

/-- Derive valuation invariance on `root` and every symbol in `DepCone g₁ root` from a
`NonRetroactiveCone` witness (delegating to `OpenCarrierDynamics.nonRetroactiveExtPreservesCone`). -/
theorem NonRetroactiveCone.preserves
    {Sym : Type uS} {ValD : Type uD}
    {g₁ g₂ : DefGraph Sym} {spec₁ : DefSpec g₁ ValD} {spec₂ : DefSpec g₂ ValD}
    {val₁ val₂ : Sym → ValD} {root : Sym}
    (h : NonRetroactiveCone g₁ g₂ spec₁ spec₂ val₁ val₂ root) :
    val₁ root = val₂ root ∧ ∀ s, DepCone g₁ root s → val₁ s = val₂ s := by
  have hConeEq := depConeEqOfEdgeAgree h.edgeAgree
  have hSat₂On₁ : SatisfiesDefSpecOn spec₁ (DepCone g₁ root) val₂ := by
    intro t ht hNotPrim₁
    have hNotPrim₂ : ¬ IsPrimitive g₂ t :=
      fun hp₂ => hNotPrim₁ ((isPrimitiveIffOfEdgeAgree (h.edgeAgree t ht)).mp hp₂)
    exact (h.sat₂ t ((hConeEq t).mpr ht) hNotPrim₂).trans (h.specAgree t ht hNotPrim₁ val₂)
  exact nonRetroactiveExtPreservesCone (h.wf₁.apply root) h.decPrim₁ spec₁ val₁ val₂
    h.sat₁ hSat₂On₁ h.noPrimRebind

/-- Sequential composition of `NonRetroactiveCone` witnesses across a 3-state revision chain. -/
def NonRetroactiveCone.comp
    {Sym : Type uS} {ValD : Type uD}
    {g₁ g₂ g₃ : DefGraph Sym}
    {spec₁ : DefSpec g₁ ValD} {spec₂ : DefSpec g₂ ValD} {spec₃ : DefSpec g₃ ValD}
    {val₁ val₂ val₃ : Sym → ValD} {root : Sym}
    (c₁₂ : NonRetroactiveCone g₁ g₂ spec₁ spec₂ val₁ val₂ root)
    (c₂₃ : NonRetroactiveCone g₂ g₃ spec₂ spec₃ val₂ val₃ root) :
    NonRetroactiveCone g₁ g₃ spec₁ spec₃ val₁ val₃ root := by
  have hConeEq := depConeEqOfEdgeAgree c₁₂.edgeAgree
  exact
    { wf₁ := c₁₂.wf₁
      decPrim₁ := c₁₂.decPrim₁
      edgeAgree := fun t ht u =>
        (c₂₃.edgeAgree t ((hConeEq t).mpr ht) u).trans (c₁₂.edgeAgree t ht u)
      specAgree := fun t ht hNotPrim₁ val =>
        have hNotPrim₂ : ¬ IsPrimitive g₂ t :=
          fun hp₂ => hNotPrim₁ ((isPrimitiveIffOfEdgeAgree (c₁₂.edgeAgree t ht)).mp hp₂)
        (c₂₃.specAgree t ((hConeEq t).mpr ht) hNotPrim₂ val).trans
          (c₁₂.specAgree t ht hNotPrim₁ val)
      sat₁ := c₁₂.sat₁
      sat₂ := c₂₃.sat₂
      noPrimRebind := fun p hp hPrim₁ =>
        have hPrim₂ : IsPrimitive g₂ p :=
          (isPrimitiveIffOfEdgeAgree (c₁₂.edgeAgree p hp)).mpr hPrim₁
        (c₁₂.noPrimRebind p hp hPrim₁).trans
          (c₂₃.noPrimRebind p ((hConeEq p).mpr hp) hPrim₂) }

/-- Bundled open revision step from `st₁` to `st₂`:
- step-faithful carrier expansion `exp`;
- operational write-graph transition trace `writeTrace : Reach ocapNoPullProcess st₁.writeCfg st₂.writeCfg`
  (zero direct `AirGapCut` assumption on `st₂.writeCfg`);
- carrier-restricted question retention `qRetain`. -/
structure OpenRevisionStep
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW}
    {Sym : Type uS} {ValD : Type uD}
    (st₁ : RevisionState S₁ A O₁ V ValW Sym ValD)
    (st₂ : RevisionState S₂ A O₂ V ValW Sym ValD) where
  exp : CarrierExpansion st₁.proc st₂.proc
  writeTrace : Reach ocapNoPullProcess st₁.writeCfg st₂.writeCfg
  qRetain : ∀ a₁ : S₁, ∃ a₂ : S₂, ∀ x : S₁, st₂.qTable a₂ (exp.emb x) ↔ st₁.qTable a₁ x

/-- Every `OpenRevisionStep` keeps the transition relation between old states exactly, with no guard
assumed. In particular a bad old transition cannot be deleted by a step of this model. -/
theorem openRevisionKeepsOldSteps
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂) (s t : S₁) (a : A) :
    st₂.proc.step (r.exp.emb s) a (r.exp.emb t) ↔ st₁.proc.step s a t :=
  ⟨r.exp.stepReflect s a t, r.exp.stepPres s a t⟩

/-- No operation of `ocapNoPullStep` changes the write authority of an already allocated node:
`policySpawn` can set it only on the fresh node. Granting authority to an existing node is thus not
expressible in a `writeTrace`. -/
theorem ocapNoPullStepKeepsOldWriteAuthority {V : Type uV} {ValW : Type uW}
    {cfg cfg' : DynConfig V ValW} {op : DynOp V ValW}
    (hStep : ocapNoPullStep cfg op cfg') {x : V} (hAlloc : cfg.alloc x) :
    cfg'.policyWrite x ↔ cfg.policyWrite x := by
  cases op with
  | policyPut _ _ => exact hStep.2.2.1 x
  | externalPut _ _ => exact hStep.2.2.2.1 x
  | copyEdge _ _ => exact hStep.2.2.1 x
  | policyAddEdge _ _ => exact hStep.2.2.2.1 x
  | policyDelEdge _ _ => exact hStep.2.2.1 x
  | policySpawn _ _ _ =>
    exact (hStep.2.2.2.1 x).trans
      ⟨fun h => h.elim id (fun ⟨_, hEq⟩ => False.elim (hStep.1 (hEq ▸ hAlloc))), Or.inl⟩
  | externalAddEdge _ _ => exact hStep.2.2.2.2.2.1 x
  | externalDelEdge _ _ => exact hStep.2.2.1 x

/-! ## 2. Tight Per-Component Preservation Lemmas -/

/-- Component (a): sealed `DepCone` valuations remain identical under `NonRetroactiveCone`. -/
theorem openRevisionPreservesCone
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    {root : Sym}
    (hCone : NonRetroactiveCone st₁.defGraph st₂.defGraph st₁.defSpec st₂.defSpec
      st₁.defVal st₂.defVal root) :
    st₁.defVal root = st₂.defVal root ∧
    ∀ s, DepCone st₁.defGraph root s → st₁.defVal s = st₂.defVal s :=
  hCone.preserves

/-- Component (b1): `ViabilityKernel` and `Fixpoint.Gfp` transfer forward along `r.exp.emb` under
`NoEscape r.exp` and `GuardPush r.exp.emb st₁.guard st₂.guard`. -/
theorem openRevisionTransfersViability
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂)
    (hNoEsc : NoEscape r.exp)
    (hPush : GuardPush r.exp.emb st₁.guard st₂.guard)
    {s₀ : S₁} (hKern₁ : ViabilityKernel st₁.proc st₁.guard s₀) :
    ViabilityKernel st₂.proc st₂.guard (r.exp.emb s₀) ∧
    Gfp (guardBoxOp (stepRel st₂.proc) st₂.guard) (r.exp.emb s₀) :=
  let hK₂ := carrierExpansionNoEscapePreservesViability r.exp hNoEsc hPush hKern₁
  ⟨hK₂, kernelIffGfp.mp hK₂⟩

/-- Zero-axiom `List.map` over append helper (avoiding `Init` `propext` lemmas). -/
private theorem listMapAppend {α : Type u₁} {β : Type u₂} (f : α → β) :
    ∀ xs ys : List α, (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | x :: xs, ys => congrArg (f x :: ·) (listMapAppend f xs ys)

/-- Component (b2): `BeliefFilter` safe observation trace compatibility across an `OpenRevisionStep`.
Under `NoEscape`, `GuardPush`, and `VocabStep`, any observation-history policy `π₂` on `st₂` that
factors through `vs.coarsen` (`∀ h, π₂ h = π₁ (h.map vs.coarsen)`) lifts every `ObsRun` (and
`beliefAlong` state) from the embedded initial belief `B₂` back to an `ObsRun` on `st₁`, and
preserves `st₂.guard` whenever every state in `B₁` lies in `ViabilityKernel st₁.proc st₁.guard`. -/
theorem openRevisionBeliefTraceCompat
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂)
    (hNoEsc : NoEscape r.exp)
    (hPush : GuardPush r.exp.emb st₁.guard st₂.guard)
    (vs : VocabStep r.exp.emb st₁.obs st₂.obs)
    (B₁ : BeliefSet S₁) (π₁ : ObsPolicy O₁ A) (π₂ : ObsPolicy O₂ A)
    (hPolCompat : ∀ h₂ : List O₂, π₂ h₂ = π₁ (h₂.map vs.coarsen)) :
    let G₁ : ObsStep S₁ A O₁ := ⟨st₁.proc.step, st₁.obs⟩
    let G₂ : ObsStep S₂ A O₂ := ⟨st₂.proc.step, st₂.obs⟩
    let B₂ : BeliefSet S₂ := fun t₂ => ∃ s₁, B₁ s₁ ∧ t₂ = r.exp.emb s₁
    (∀ h₂ t₂, ObsRun G₂ B₂ π₂ h₂ t₂ →
      ∃ t₁, t₂ = r.exp.emb t₁ ∧ ObsRun G₁ B₁ π₁ (h₂.map vs.coarsen) t₁) ∧
    (∀ h₂ t₂, beliefAlong G₂ B₂ π₂ h₂ t₂ →
      ∃ t₁, t₂ = r.exp.emb t₁ ∧ beliefAlong G₁ B₁ π₁ (h₂.map vs.coarsen) t₁) ∧
    ((∀ s₀, B₁ s₀ → ViabilityKernel st₁.proc st₁.guard s₀) →
      ∀ h₂ t₂, ObsRun G₂ B₂ π₂ h₂ t₂ → st₂.guard t₂) := by
  intro G₁ G₂ B₂
  have hLift : ∀ h₂ t₂, ObsRun G₂ B₂ π₂ h₂ t₂ →
      ∃ t₁, t₂ = r.exp.emb t₁ ∧ ObsRun G₁ B₁ π₁ (h₂.map vs.coarsen) t₁ := by
    intro h₂ t₂ hRun
    induction hRun with
    | @init s₂ hs₂ =>
      obtain ⟨s₁, hB₁, hEq⟩ := hs₂
      exact ⟨s₁, hEq, .init hB₁⟩
    | @step pre prev cur _ hStep ih =>
      obtain ⟨prev₁, hPrevEq, hRun₁⟩ := ih
      have hStep' : st₂.proc.step (r.exp.emb prev₁) (π₂ pre) cur :=
        Eq.subst (motive := fun u => st₂.proc.step u (π₂ pre) cur) hPrevEq hStep
      obtain ⟨cur₁, hStep₁, hCurEq⟩ := stepLiftOfNoEscape hNoEsc prev₁ (π₂ pre) cur hStep'
      have hStep₁' : st₁.proc.step prev₁ (π₁ (pre.map vs.coarsen)) cur₁ :=
        Eq.subst (motive := fun a => st₁.proc.step prev₁ a cur₁) (hPolCompat pre) hStep₁
      have hRunNext : ObsRun G₁ B₁ π₁ (pre.map vs.coarsen ++ [st₁.obs cur₁]) cur₁ :=
        .step hRun₁ hStep₁'
      have hHistEq : (pre ++ [st₂.obs cur]).map vs.coarsen =
          pre.map vs.coarsen ++ [st₁.obs cur₁] := by
        calc (pre ++ [st₂.obs cur]).map vs.coarsen
            = pre.map vs.coarsen ++ [vs.coarsen (st₂.obs cur)] := listMapAppend vs.coarsen pre [st₂.obs cur]
          _ = pre.map vs.coarsen ++ [vs.coarsen (st₂.obs (r.exp.emb cur₁))] := by
                rw [hCurEq]
          _ = pre.map vs.coarsen ++ [st₁.obs cur₁] := by
                rw [(vs.factor cur₁).symm]
      exact ⟨cur₁, hCurEq.symm,
        Eq.subst (motive := fun h => ObsRun G₁ B₁ π₁ h cur₁) hHistEq.symm hRunNext⟩
  refine ⟨hLift, ?_, ?_⟩
  · intro h₂ t₂ hBel
    obtain ⟨t₁, hEq, hRun₁⟩ := hLift h₂ t₂ ((memBeliefAlongIffObsRun G₂ B₂ π₂ h₂ t₂).mp hBel)
    exact ⟨t₁, hEq, (memBeliefAlongIffObsRun G₁ B₁ π₁ (h₂.map vs.coarsen) t₁).mpr hRun₁⟩
  · intro hKern h₂ t₂ hRun
    refine viabilityImpliesObsRunSafe G₂ st₂.guard B₂ π₂ ?_ hRun
    rintro _ ⟨s₀, hB₁, rfl⟩
    exact conservativeExtensionPreservesViability hNoEsc hPush (hKern s₀ hB₁)

/-- Component (c1): every pre-revision observation distinction survives under `VocabStep`, and
any predicate splitting a `st₁.obs`-pair separated by `st₂.obs ∘ r.exp.emb` stays separated. -/
theorem openRevisionPreservesDistinction
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂)
    (vs : VocabStep r.exp.emb st₁.obs st₂.obs)
    {x y : S₁} (hSep : st₁.obs x ≠ st₁.obs y) :
    st₂.obs (r.exp.emb x) ≠ st₂.obs (r.exp.emb y) :=
  fun hEq => hSep (vs.toRefinement.sameNewImpliesSameOld hEq)

/-- Component (c2): `VocabStep` transfers `Closed` fiber predicates, `ExactSummary`, and
monotone `FiberSplit` reflection directly from `OpenCarrierDynamics`. -/
theorem openRevisionPreservesClosedAndSummary
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂} {C : Type uC}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂)
    (vs : VocabStep r.exp.emb st₁.obs st₂.obs) :
    (∀ P : S₁ → Prop,
      Closed (fun x y => st₁.obs x = st₁.obs y) P →
      Closed (fun x y => st₂.obs (r.exp.emb x) = st₂.obs (r.exp.emb y)) P) ∧
    (∀ live : C → S₁ → Prop,
      ExactSummary live st₁.obs →
      ExactSummary live (fun s => st₂.obs (r.exp.emb s))) ∧
    (∀ P : S₁ → Prop,
      FiberSplit (fun s => st₂.obs (r.exp.emb s)) P →
      FiberSplit st₁.obs P) :=
  ⟨fun _ hCl => closedMonoUnderRefinement vs.toRefinement hCl,
   fun _ hEx => exactSummaryMonoUnderRefinement vs.toRefinement hEx,
   fun _ hSp => fiberSplitMonotoneUnderCoarsening vs.toRefinement hSp⟩

/-- Component (d1): post-revision non-capture derived **strictly** from the operational
object-capability transition rules of `DynamicWriteGraph.ocapNoPullProcess` (no `AirGapCut` or
`AirGapPreserved` is assumed on `st₂.writeCfg`). -/
theorem openRevisionNonCapture
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂)
    (hWf₁ : DynWellFormed st₁.writeCfg)
    (anchor : V) (hAllocA : st₁.writeCfg.alloc anchor) (hCleanA : ¬ st₁.writeCfg.policyTainted anchor) :
    DynWellFormed st₂.writeCfg ∧
    st₂.writeCfg.alloc anchor ∧
    ¬ st₂.writeCfg.policyTainted anchor ∧
    ¬ WriteClosure st₂.writeCfg.graph st₂.writeCfg.policyWrite anchor ∧
    Nonempty (AirGapCut st₂.writeCfg.graph st₂.writeCfg.policyWrite anchor) :=
  ocapNoPullPreservesAirGapCutKernel hWf₁ anchor hAllocA hCleanA st₂.writeCfg r.writeTrace

/-- Component (d2): under the stronger policy-internal restriction `ocapPolicyInternalProcess`
(where no external mutation fires during the revision step), `anchor` retains its exact pre-revision
value `st₁.writeCfg.val anchor` alongside `Nonempty (AirGapCut ...)`. -/
theorem openRevisionFrozenAnchorInvariance
    {V : Type uV} {ValW : Type uW}
    {cfg₁ cfg₂ : DynConfig V ValW}
    (hWf₁ : DynWellFormed cfg₁)
    (hIntTrace : Reach ocapPolicyInternalProcess cfg₁ cfg₂)
    (anchor : V) (hAllocA : cfg₁.alloc anchor) (hCleanA : ¬ cfg₁.policyTainted anchor) :
    DynWellFormed cfg₂ ∧
    cfg₂.val anchor = cfg₁.val anchor ∧
    Nonempty (AirGapCut cfg₂.graph cfg₂.policyWrite anchor) :=
  ocapNoPullFrozenExternalAnchorInvariance hWf₁ anchor hAllocA hCleanA cfg₂ hIntTrace

/-- Component (e): every predicate realized by some row `a₁ : S₁` of `st₁.qTable` is realized on
`range r.exp.emb` by some row `a₂ : S₂` of `st₂.qTable`. -/
theorem openRevisionRetainsQuestionRow
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂) {g : S₁ → Prop}
    (hSays : Says Iff st₁.qTable g) :
    ∃ a₂ : S₂, ∀ x₁ : S₁, st₂.qTable a₂ (r.exp.emb x₁) ↔ g x₁ := by
  obtain ⟨a₁, ha₁⟩ := hSays
  obtain ⟨a₂, ha₂⟩ := r.qRetain a₁
  exact ⟨a₂, fun x₁ => (ha₂ x₁).trans (ha₁ x₁)⟩

/-! ## 3. Bundled Flagship Preservation Theorem -/

/-- **Conditional Preservation Under Open Revision (`openRevisionPreserves`, `0`-ax):**
Under the explicit non-tautological guards (`NoEscape`, `GuardPush`, `VocabStep`,
`NonRetroactiveCone`, and operational `ocapNoPullProcess` discipline from a `DynWellFormed`,
allocated, untainted `anchor` — with **zero** `AirGapCut` assumption on `st₂.writeCfg`), a single
`OpenRevisionStep` simultaneously guarantees:
- (a) every symbol valuation inside `DepCone st₁.defGraph root` (including `root`) is unchanged;
- (b) `ViabilityKernel` (and `Fixpoint.Gfp`) transfers forward along `r.exp.emb`;
- (c) every pair separated by `st₁.obs` remains separated by `st₂.obs ∘ r.exp.emb`;
- (d) `anchor` stays well-formed, allocated, untainted, outside `WriteClosure`, and hence admits
  a nonempty `AirGapCut` (derived operationally from `r.writeTrace`, not assumed);
- (e) every predicate realized by `st₁.qTable` remains realized on `range r.exp.emb` by `st₂.qTable`.

**Honesty note (`DE-30`):** this theorem proves *conditional* survival given the guards; it does
not prove that any external system satisfies them or discovers unmodeled mistakes (`验 ⊭`, `独 ⊭`). -/
theorem openRevisionPreserves
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂)
    (hNoEsc : NoEscape r.exp)
    (hPush : GuardPush r.exp.emb st₁.guard st₂.guard)
    (vs : VocabStep r.exp.emb st₁.obs st₂.obs)
    {root : Sym}
    (hCone : NonRetroactiveCone st₁.defGraph st₂.defGraph st₁.defSpec st₂.defSpec
      st₁.defVal st₂.defVal root)
    (hWf₁ : DynWellFormed st₁.writeCfg)
    (anchor : V) (hAllocA : st₁.writeCfg.alloc anchor) (hCleanA : ¬ st₁.writeCfg.policyTainted anchor) :
    (st₁.defVal root = st₂.defVal root ∧
      ∀ s, DepCone st₁.defGraph root s → st₁.defVal s = st₂.defVal s) ∧
    (∀ s₀, ViabilityKernel st₁.proc st₁.guard s₀ →
      ViabilityKernel st₂.proc st₂.guard (r.exp.emb s₀)) ∧
    (∀ x y : S₁, st₁.obs x ≠ st₁.obs y →
      st₂.obs (r.exp.emb x) ≠ st₂.obs (r.exp.emb y)) ∧
    (DynWellFormed st₂.writeCfg ∧
      st₂.writeCfg.alloc anchor ∧
      ¬ st₂.writeCfg.policyTainted anchor ∧
      ¬ WriteClosure st₂.writeCfg.graph st₂.writeCfg.policyWrite anchor ∧
      Nonempty (AirGapCut st₂.writeCfg.graph st₂.writeCfg.policyWrite anchor)) ∧
    (∀ g : S₁ → Prop, Says Iff st₁.qTable g →
      ∃ a₂ : S₂, ∀ x₁ : S₁, st₂.qTable a₂ (r.exp.emb x₁) ↔ g x₁) :=
  ⟨openRevisionPreservesCone hCone,
   fun _ hK => (openRevisionTransfersViability r hNoEsc hPush hK).1,
   fun _ _ hSep => openRevisionPreservesDistinction r vs hSep,
   openRevisionNonCapture r hWf₁ anchor hAllocA hCleanA,
   fun _ hSays => openRevisionRetainsQuestionRow r hSays⟩

/-! ## 4. Multi-Generation Composition (`openRevisionComp`) -/

/-- Composition of step-faithful carrier expansions. -/
def carrierExpansionComp
    {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type u₃} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A} {P₃ : Process S₃ A}
    (e₁₂ : CarrierExpansion P₁ P₂) (e₂₃ : CarrierExpansion P₂ P₃) :
    CarrierExpansion P₁ P₃ where
  emb s := e₂₃.emb (e₁₂.emb s)
  embInj x y h := e₁₂.embInj x y (e₂₃.embInj _ _ h)
  stepPres s a t h := e₂₃.stepPres _ a _ (e₁₂.stepPres s a t h)
  stepReflect s a t h := e₁₂.stepReflect s a t (e₂₃.stepReflect _ a _ h)

/-- `NoEscape` is closed under sequential `CarrierExpansion` composition. -/
theorem noEscapeComp
    {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type u₃} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A} {P₃ : Process S₃ A}
    {e₁₂ : CarrierExpansion P₁ P₂} {e₂₃ : CarrierExpansion P₂ P₃}
    (h₁₂ : NoEscape e₁₂) (h₂₃ : NoEscape e₂₃) :
    NoEscape (carrierExpansionComp e₁₂ e₂₃) := by
  intro s a t₃ hStep
  obtain ⟨t₂, hEq₂⟩ := h₂₃ (e₁₂.emb s) a t₃ hStep
  have hStep₂ : P₃.step (e₂₃.emb (e₁₂.emb s)) a (e₂₃.emb t₂) :=
    Eq.subst (motive := fun u => P₃.step (e₂₃.emb (e₁₂.emb s)) a u) hEq₂ hStep
  have hStep₂' : P₂.step (e₁₂.emb s) a t₂ :=
    e₂₃.stepReflect (e₁₂.emb s) a t₂ hStep₂
  obtain ⟨t₁, hEq₁⟩ := h₁₂ s a t₂ hStep₂'
  exact ⟨t₁, hEq₂.trans (congrArg e₂₃.emb hEq₁)⟩

/-- `GuardPush` is closed under sequential composition. -/
theorem guardPushComp
    {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type u₃}
    {ι₁₂ : S₁ → S₂} {ι₂₃ : S₂ → S₃}
    {G₁ : S₁ → Prop} {G₂ : S₂ → Prop} {G₃ : S₃ → Prop}
    (h₁₂ : GuardPush ι₁₂ G₁ G₂) (h₂₃ : GuardPush ι₂₃ G₂ G₃) :
    GuardPush (fun s => ι₂₃ (ι₁₂ s)) G₁ G₃ :=
  fun s hG₁ => h₂₃ (ι₁₂ s) (h₁₂ s hG₁)

/-- **Multi-Generation Composition (`openRevisionComp`, `0`-ax):**
composing two `OpenRevisionStep`s yields a valid `OpenRevisionStep`, closing carrier expansion,
operational `ocapNoPullProcess` traces, and question retention under arbitrary finite chains. -/
def openRevisionComp
    {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type u₃} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂} {O₃ : Type v₃}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    {st₃ : RevisionState S₃ A O₃ V ValW Sym ValD}
    (r₁₂ : OpenRevisionStep st₁ st₂)
    (r₂₃ : OpenRevisionStep st₂ st₃) :
    OpenRevisionStep st₁ st₃ where
  exp := carrierExpansionComp r₁₂.exp r₂₃.exp
  writeTrace := Reach.trans r₁₂.writeTrace r₂₃.writeTrace
  qRetain a₁ :=
    match r₁₂.qRetain a₁ with
    | ⟨a₂, h₁₂⟩ =>
      match r₂₃.qRetain a₂ with
      | ⟨a₃, h₂₃⟩ => ⟨a₃, fun x => (h₂₃ (r₁₂.exp.emb x)).trans (h₁₂ x)⟩

/-- Guard bundle accompanying an `OpenRevisionStep` for clean multi-generation composition. -/
structure OpenRevisionGuards
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂) (root : Sym) where
  noEscape : NoEscape r.exp
  guardPush : GuardPush r.exp.emb st₁.guard st₂.guard
  vocab : VocabStep r.exp.emb st₁.obs st₂.obs
  cone : NonRetroactiveCone st₁.defGraph st₂.defGraph st₁.defSpec st₂.defSpec
    st₁.defVal st₂.defVal root

/-- Sequential composition of `OpenRevisionGuards` matches `openRevisionComp`. -/
def OpenRevisionGuards.comp
    {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type u₃} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂} {O₃ : Type v₃}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    {st₃ : RevisionState S₃ A O₃ V ValW Sym ValD}
    {r₁₂ : OpenRevisionStep st₁ st₂}
    {r₂₃ : OpenRevisionStep st₂ st₃}
    {root : Sym}
    (g₁₂ : OpenRevisionGuards r₁₂ root)
    (g₂₃ : OpenRevisionGuards r₂₃ root) :
    OpenRevisionGuards (openRevisionComp r₁₂ r₂₃) root where
  noEscape := noEscapeComp g₁₂.noEscape g₂₃.noEscape
  guardPush := guardPushComp (ι₁₂ := r₁₂.exp.emb) (ι₂₃ := r₂₃.exp.emb) g₁₂.guardPush g₂₃.guardPush
  vocab := g₁₂.vocab.comp g₂₃.vocab
  cone := g₁₂.cone.comp g₂₃.cone

/-! ## 5. Diagonal Openness (`openRevisionDiagonalOpenness`) -/

/-- Single-step diagonal incompleteness for any heterogeneous `OpenRevisionStep` (`S₁ ↪ S₂`):
`st₁.qTable`, `st₂.qTable`, and the embedded `S₁`-indexed subtable of `st₂.qTable` each leave
their own diagonal predicate unrepresented (`Openness.claimsGap`). -/
theorem openRevisionStepDiagonalGap
    {S₁ : Type u₁} {S₂ : Type u₂} {A : Type w}
    {O₁ : Type v₁} {O₂ : Type v₂}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    {st₁ : RevisionState S₁ A O₁ V ValW Sym ValD}
    {st₂ : RevisionState S₂ A O₂ V ValW Sym ValD}
    (r : OpenRevisionStep st₁ st₂) :
    ¬ Says Iff st₁.qTable (fun x => ¬ st₁.qTable x x) ∧
    ¬ Says Iff st₂.qTable (fun y => ¬ st₂.qTable y y) ∧
    ¬ Says Iff (fun a₁ x₁ => st₂.qTable (r.exp.emb a₁) (r.exp.emb x₁))
        (fun x₁ => ¬ st₂.qTable (r.exp.emb x₁) (r.exp.emb x₁)) :=
  ⟨claimsGap st₁.qTable,
   claimsGap st₂.qTable,
   claimsGap (fun a₁ x₁ => st₂.qTable (r.exp.emb a₁) (r.exp.emb x₁))⟩

/-- The identity-embedding premise `hEmbId` of `openRevisionDiagonalOpenness` fixes the process: every
stage of such a chain has the transition relation of stage `0`. -/
theorem openRevisionChainFixesProcess
    {S : Type u₁} {A : Type w} {O : Type v₁}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    (st : Nat → RevisionState S A O V ValW Sym ValD)
    (r : ∀ n : Nat, OpenRevisionStep (st n) (st (n + 1)))
    (hEmbId : ∀ n x, (r n).exp.emb x = x) :
    ∀ n s a t, (st n).proc.step s a t ↔ (st 0).proc.step s a t
  | 0, _, _, _ => Iff.rfl
  | n + 1, s, a, t =>
    have hS : (st (n + 1)).proc.step s a ((r n).exp.emb t) ↔ (st n).proc.step s a t :=
      Eq.subst (motive := fun u => (st (n + 1)).proc.step u a ((r n).exp.emb t) ↔
        (st n).proc.step s a t) (hEmbId n s) (openRevisionKeepsOldSteps (r n) s t a)
    have hST : (st (n + 1)).proc.step s a t ↔ (st n).proc.step s a t :=
      Eq.subst (motive := fun u => (st (n + 1)).proc.step s a u ↔ (st n).proc.step s a t)
        (hEmbId n t) hS
    hST.trans (openRevisionChainFixesProcess st r hEmbId n s a t)

/-- **Diagonal Openness Across an Open Revision Chain (`openRevisionDiagonalOpenness`, `0`-ax):**
for any `Nat`-indexed chain of `OpenRevisionStep`s on a fixed carrier `S` (so `qRetain` yields
`Unfolds.keeps` directly) whose successor tables adjoin each stage's diagonal gap (`hChase`),
the sequence satisfies `Openness.Unfolds Iff Not`, so:
1. every stage remains incomplete (`Unfolds.incomplete` / `Openness.claimsGap`);
2. stage `m + k`'s diagonal gap is unrepresented at every earlier stage `m` (`Unfolds.gapNew`);
3. distinct-stage gaps differ (`Unfolds.gapsDiffer`);
4. no later stage ever returns to the expressibility class of an earlier stage (`neverReturns`).

`hEmbId` and `hChase` are premises. The result says nothing about chains that grow their carrier, and
under `hEmbId` the process is the same at every stage (`openRevisionChainFixesProcess`). -/
theorem openRevisionDiagonalOpenness
    {S : Type u₁} {A : Type w} {O : Type v₁}
    {V : Type uV} {ValW : Type uW} {Sym : Type uS} {ValD : Type uD}
    (st : Nat → RevisionState S A O V ValW Sym ValD)
    (r : ∀ n : Nat, OpenRevisionStep (st n) (st (n + 1)))
    (hEmbId : ∀ n x, (r n).exp.emb x = x)
    (hChase : ∀ n : Nat, Says Iff (st (n + 1)).qTable (gap Not (st n).qTable)) :
    Unfolds Iff Not (fun n => (st n).qTable) ∧
    (∀ n, ¬ Says Iff (st n).qTable (gap Not (st n).qTable)) ∧
    (∀ m k, ¬ Says Iff (st m).qTable (gap Not (st (m + k)).qTable)) ∧
    (∀ m k, ¬ ∀ x, (gap Not (st m).qTable x ↔ gap Not (st (m + 1 + k)).qTable x)) ∧
    (∀ n k, ¬ ∀ g, Says Iff (st (n + 1 + k)).qTable g → Says Iff (st n).qTable g) := by
  have hUnf : Unfolds Iff Not (fun n => (st n).qTable) :=
    { keeps := fun n g hSays =>
        let ⟨a₂, ha₂⟩ := openRevisionRetainsQuestionRow (r n) hSays
        ⟨a₂, fun x => Eq.subst (motive := fun y => (st (n + 1)).qTable a₂ y ↔ g x) (hEmbId n x) (ha₂ x)⟩
      chases := hChase }
  exact ⟨hUnf,
    fun n => hUnf.incomplete movesNot n,
    fun m k => hUnf.gapNew movesNot m k,
    fun m k => hUnf.gapsDiffer movesNot (fun _ _ _ h₁ h₂ => h₁.trans h₂) m k,
    fun n k => hUnf.neverReturns movesNot n k⟩

/-- Helper: `(!b) = true ↔ ¬ (b = true)` for `b : Bool`. -/
private theorem boolNotTrueIff : ∀ b : Bool, (!b) = true ↔ ¬ (b = true)
  | true => ⟨fun h => Bool.noConfusion h, fun h => False.elim (h rfl)⟩
  | false => ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩

/-- Lift `Openness.unfoldingUnfolds` from `Bool` equality to `Iff` on `(· = true)`. -/
theorem boolUnfoldingPropUnfolds :
    Unfolds Iff Not (fun n a x => unfolding n a x = true) where
  keeps n g := fun ⟨a, ha⟩ =>
    match decEq a (n + 1) with
    | isTrue hEq =>
      ⟨0, fun x =>
        have h0 : unfolding (n + 1) 0 x = false := unfoldingZero (n + 1) x
        have hf : unfolding n a x = false := unfoldingFresh n a (hEq.symm ▸ Nat.lt_succ_self n) x
        (⟨fun h => Bool.noConfusion (h0.symm.trans h),
          fun h => Bool.noConfusion (hf.symm.trans h)⟩ :
          unfolding (n + 1) 0 x = true ↔ unfolding n a x = true).trans (ha x)⟩
    | isFalse hNe =>
      ⟨a, fun x =>
        have hStep : unfolding (n + 1) a x = unfolding n a x := by
          show (if a = n + 1 then !(unfolding n x x) else unfolding n a x) = unfolding n a x
          exact if_neg hNe
        (Eq.subst (motive := fun b => b = true ↔ unfolding n a x = true) hStep.symm Iff.rfl).trans
          (ha x)⟩
  chases n :=
    ⟨n + 1, fun x => by
      have hCh : unfolding (n + 1) (n + 1) x = !(unfolding n x x) := by
        show (if n + 1 = n + 1 then !(unfolding n x x) else unfolding n (n + 1) x) =
          !(unfolding n x x)
        exact if_pos rfl
      exact Eq.subst (motive := fun b => b = true ↔ ¬ (unfolding n x x = true)) hCh.symm
        (boolNotTrueIff (unfolding n x x))⟩

/-- Clean, well-formed 3-node initial `DynConfig` reused across witnesses (`ai` root, `mid`,
untainted `anchor`). -/
def baseWriteCfg : DynConfig TriNode Nat where
  graph := { edge := fun u v => match u, v with
    | .mid, .anchor => True
    | _, _ => False }
  policyWrite := fun n => match n with
    | .ai => True
    | .mid => False
    | .anchor => False
  alloc := fun _ => True
  policyTainted := fun n => match n with
    | .ai => True
    | .mid => False
    | .anchor => False
  val := fun _ => 0

theorem baseWriteCfgWellFormed : DynWellFormed baseWriteCfg := by
  refine ⟨fun _ _ _ => ⟨True.intro, True.intro⟩, fun _ _ => True.intro, ?_, fun _ _ => True.intro, ?_⟩
  · intro x hx
    cases hx with
    | inl hw => exact hw
    | inr hex =>
      rcases hex with ⟨p, hp, hr⟩
      cases p with
      | ai =>
        cases hr with
        | one h =>
          cases x with
          | ai => exact False.elim h
          | mid => exact False.elim h
          | anchor => exact False.elim h
        | more h _ =>
          rename_i b _
          cases b with
          | ai => exact False.elim h
          | mid => exact False.elim h
          | anchor => exact False.elim h
      | mid => exact False.elim hp
      | anchor => exact False.elim hp
  · intro u hu v hE
    cases u with
    | ai =>
      cases v with
      | ai => exact False.elim hE
      | mid => exact False.elim hE
      | anchor => exact False.elim hE
    | mid => exact False.elim hu
    | anchor => exact False.elim hu

def baseAnchorCut : AirGapCut baseWriteCfg.graph baseWriteCfg.policyWrite .anchor where
  shielded
    | .ai => False
    | .mid => True
    | .anchor => True
  anchorIn := True.intro
  policyDisjoint x hw hs := by
    cases x with
    | ai => exact hs
    | mid => exact hw
    | anchor => exact hw
  backwardClosed y hy x hEdge := by
    cases y with
    | ai => exact False.elim hy
    | mid =>
      cases x with
      | ai => exact False.elim hEdge
      | mid => exact False.elim hEdge
      | anchor => exact False.elim hEdge
    | anchor =>
      cases x with
      | ai => exact False.elim hEdge
      | mid => exact True.intro
      | anchor => exact False.elim hEdge

/-- Stage-`n` concrete `RevisionState` on `Nat` carrying `Openness.unfolding n` as its question
table alongside clean `baseWriteCfg` and grounded `g1Graph` definitions. -/
def unfoldingRevState (n : Nat) :
    RevisionState Nat Unit Unit TriNode Nat (Fin 3) Nat where
  proc := ⟨fun s _ t => t = s⟩
  obs := fun _ => ()
  guard := fun _ => True
  writeCfg := baseWriteCfg
  defGraph := g1Graph.toDefGraph
  defSpec := g1Spec
  defVal := g1Val1
  qTable := fun a x => unfolding n a x = true

/-- **Constructive Concrete Unfolding Witness (`openRevisionBoolUnfoldingWitness`, `0`-ax):**
there exists a genuine `Nat`-indexed chain of guarded `OpenRevisionStep`s whose question tables
strictly unfold via `Openness.unfolding`, so every step satisfies ALL guards and no later stage
ever returns to the expressibility class of an earlier stage. Only `qTable` changes along this chain;
process, observation, guard, write graph and definitions are constant. For a step whose write graph
changes, see `movingWriteGraphStep`. -/
theorem openRevisionBoolUnfoldingWitness :
    (∀ n : Nat,
      ∃ (r : OpenRevisionStep (unfoldingRevState n) (unfoldingRevState (n + 1))),
        Nonempty (OpenRevisionGuards r g1Query)) ∧
    (∀ n k : Nat,
      ¬ ∀ g : Nat → Prop,
        Says Iff (unfoldingRevState (n + 1 + k)).qTable g →
        Says Iff (unfoldingRevState n).qTable g) := by
  refine ⟨fun n => ?_, fun n k => boolUnfoldingPropUnfolds.neverReturns movesNot n k⟩
  let e : CarrierExpansion (unfoldingRevState n).proc (unfoldingRevState (n + 1)).proc :=
    ⟨id, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
  let r : OpenRevisionStep (unfoldingRevState n) (unfoldingRevState (n + 1)) :=
    { exp := e
      writeTrace := Reach.refl _ _
      qRetain := fun a₁ =>
        match decEq a₁ (n + 1) with
        | isTrue hEq =>
          ⟨0, fun x =>
            have h0 : unfolding (n + 1) 0 x = false := unfoldingZero (n + 1) x
            have hf : unfolding n a₁ x = false :=
              unfoldingFresh n a₁ (hEq.symm ▸ Nat.lt_succ_self n) x
            ⟨fun h => False.elim (Bool.noConfusion (h0.symm.trans h)),
             fun h => False.elim (Bool.noConfusion (hf.symm.trans h))⟩⟩
        | isFalse hNe =>
          ⟨a₁, fun x =>
            have hStep : unfolding (n + 1) a₁ x = unfolding n a₁ x := by
              show (if a₁ = n + 1 then !(unfolding n x x) else unfolding n a₁ x) = unfolding n a₁ x
              exact if_neg hNe
            Eq.subst (motive := fun b => b = true ↔ unfolding n a₁ x = true) hStep.symm Iff.rfl⟩ }
  let g : OpenRevisionGuards r g1Query :=
    { noEscape := fun _ _ t₂ _ => ⟨t₂, rfl⟩
      guardPush := fun _ h => h
      vocab := ⟨id, fun _ => rfl⟩
      cone :=
        { wf₁ := g1GraphWellFounded
          decPrim₁ := finDefGraphDecidableIsPrimitive g1Graph
          edgeAgree := fun _ _ _ => Iff.rfl
          specAgree := fun _ _ _ _ => rfl
          sat₁ := fun t _ hnp =>
            match t with
            | ⟨0, _⟩ => False.elim (hnp g1ZengIsPrimitive)
            | ⟨1, _⟩ => rfl
            | ⟨2, _⟩ => False.elim (hnp g1ExtraIsPrimitive)
            | ⟨k + 3, hk⟩ => False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)
          sat₂ := fun t _ hnp =>
            match t with
            | ⟨0, _⟩ => False.elim (hnp g1ZengIsPrimitive)
            | ⟨1, _⟩ => rfl
            | ⟨2, _⟩ => False.elim (hnp g1ExtraIsPrimitive)
            | ⟨k + 3, hk⟩ => False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)
          noPrimRebind := fun _ _ _ => rfl } }
  exact ⟨r, ⟨g⟩⟩

/-! ## 6. Countermodels: Dropping One Premise at a Time -/

private theorem g1Val1SatOnCone :
    SatisfiesDefSpecOn g1Spec (DepCone g1Graph.toDefGraph g1Query) g1Val1 := by
  intro t _ hnp
  match t with
  | ⟨0, _⟩ => exact False.elim (hnp g1ZengIsPrimitive)
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => exact False.elim (hnp g1ExtraIsPrimitive)
  | ⟨k + 3, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)

private theorem g1SilentRebindSatOnCone :
    SatisfiesDefSpecOn g1Spec (DepCone g1Graph.toDefGraph g1Query) g1ValSilentRebind := by
  intro t _ hnp
  match t with
  | ⟨0, _⟩ => exact False.elim (hnp g1ZengIsPrimitive)
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => exact False.elim (hnp g1ExtraIsPrimitive)
  | ⟨k + 3, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk)

private def g1ReflCone :
    NonRetroactiveCone g1Graph.toDefGraph g1Graph.toDefGraph g1Spec g1Spec g1Val1 g1Val1 g1Query where
  wf₁ := g1GraphWellFounded
  decPrim₁ := finDefGraphDecidableIsPrimitive g1Graph
  edgeAgree _ _ _ := Iff.rfl
  specAgree _ _ _ _ := rfl
  sat₁ := g1Val1SatOnCone
  sat₂ := g1Val1SatOnCone
  noPrimRebind _ _ _ := rfl

/-- **Sharpness 1 (`dropNoEscapeBreaksRevision`, `0`-ax):**
dropping ONLY `NoEscape` breaks `ViabilityKernel` transfer even though `GuardPush`, `VocabStep`,
`NonRetroactiveCone`, and operational `ocapNoPullProcess` non-capture (`AirGapCut`) ALL hold. -/
theorem dropNoEscapeBreaksRevision :
    let st₁ : RevisionState Unit Unit Unit TriNode Nat (Fin 3) Nat :=
      ⟨oldLoopProc, fun _ => (), oldLoopGuard, baseWriteCfg,
        g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
    let st₂ : RevisionState (Option Unit) Unit Unit TriNode Nat (Fin 3) Nat :=
      ⟨leakyExtProc, fun _ => (), leakyExtGuard, baseWriteCfg,
        g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
    ∃ r : OpenRevisionStep st₁ st₂,
      GuardPush r.exp.emb st₁.guard st₂.guard ∧
      Nonempty (VocabStep r.exp.emb st₁.obs st₂.obs) ∧
      Nonempty (NonRetroactiveCone st₁.defGraph st₂.defGraph st₁.defSpec st₂.defSpec
        st₁.defVal st₂.defVal g1Query) ∧
      DynWellFormed st₁.writeCfg ∧
      Nonempty (AirGapCut st₂.writeCfg.graph st₂.writeCfg.policyWrite .anchor) ∧
      ¬ NoEscape r.exp ∧
      ViabilityKernel st₁.proc st₁.guard () ∧
      ¬ ViabilityKernel st₂.proc st₂.guard (r.exp.emb ()) := by
  intro st₁ st₂
  let r : OpenRevisionStep st₁ st₂ :=
    { exp := leakyExtExp
      writeTrace := Reach.refl _ _
      qRetain := fun _ => ⟨some (), fun _ => Iff.rfl⟩ }
  exact ⟨r,
    fun s h => (nonConservativeExtensionBreaksOldViability.1 s).mpr h,
    ⟨⟨id, fun _ => rfl⟩⟩,
    ⟨g1ReflCone⟩,
    baseWriteCfgWellFormed,
    ⟨baseAnchorCut⟩,
    nonConservativeExtensionBreaksOldViability.2.2.2.2.2.1,
    nonConservativeExtensionBreaksOldViability.2.2.2.1,
    nonConservativeExtensionBreaksOldViability.2.2.2.2.2.2.1⟩

/-- **Sharpness 2 (`dropVocabRefinementHidesSplit`, `0`-ax):**
dropping ONLY `VocabStep` (coarsening `Bool → Unit`) hides a pre-revision distinction and creates a
`FiberSplit` refuting every `st₂.obs`-closed exact certificate, even though `NoEscape`, `GuardPush`,
`NonRetroactiveCone`, and operational `ocapNoPullProcess` non-capture (`AirGapCut`) ALL hold. -/
theorem dropVocabRefinementHidesSplit :
    let P : Process Bool Unit := ⟨fun s _ t => t = s⟩
    let target : Bool → Prop := fun b => b = true
    let st₁ : RevisionState Bool Unit Bool TriNode Nat (Fin 3) Nat :=
      ⟨P, id, fun _ => True, baseWriteCfg,
        g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
    let st₂ : RevisionState Bool Unit Unit TriNode Nat (Fin 3) Nat :=
      ⟨P, fun _ => (), fun _ => True, baseWriteCfg,
        g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
    ∃ r : OpenRevisionStep st₁ st₂,
      NoEscape r.exp ∧
      GuardPush r.exp.emb st₁.guard st₂.guard ∧
      Nonempty (NonRetroactiveCone st₁.defGraph st₂.defGraph st₁.defSpec st₂.defSpec
        st₁.defVal st₂.defVal g1Query) ∧
      DynWellFormed st₁.writeCfg ∧
      Nonempty (AirGapCut st₂.writeCfg.graph st₂.writeCfg.policyWrite .anchor) ∧
      ¬ Nonempty (VocabStep r.exp.emb st₁.obs st₂.obs) ∧
      st₁.obs true ≠ st₁.obs false ∧
      st₂.obs (r.exp.emb true) = st₂.obs (r.exp.emb false) ∧
      FiberSplit st₂.obs target ∧
      (∀ cert : Bool → Prop,
        Closed (fun x y => st₂.obs x = st₂.obs y) cert →
        ¬ ((∀ b, target b → cert b) ∧ (∀ b, cert b → target b))) := by
  intro P target st₁ st₂
  let r : OpenRevisionStep st₁ st₂ :=
    { exp := ⟨id, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
      writeTrace := Reach.refl _ _
      qRetain := fun _ => ⟨true, fun _ => Iff.rfl⟩ }
  have hSplit : FiberSplit st₂.obs target :=
    ⟨true, false, rfl, rfl, fun h => Bool.noConfusion h⟩
  exact ⟨r,
    fun _ _ t₂ _ => ⟨t₂, rfl⟩,
    fun _ h => h,
    ⟨g1ReflCone⟩,
    baseWriteCfgWellFormed,
    ⟨baseAnchorCut⟩,
    fun ⟨vs⟩ => Bool.noConfusion (vs.toRefinement.sameNewImpliesSameOld (x := true) (y := false) rfl : true = false),
    fun h => Bool.noConfusion h,
    rfl,
    hSplit,
    fun cert hCl => fiberSplitRefutesClosedCert hSplit cert hCl⟩

/-- **Sharpness 3 (`dropDepConeSilentlyRebinds`, `0`-ax):**
dropping ONLY `noPrimRebind` inside `DepCone` flips the sealed claim `val g1Query = 5` to `4`
even though local `SatisfiesDefSpecOn` passes on BOTH states, and `NoEscape`, `GuardPush`,
`VocabStep`, and operational `ocapNoPullProcess` non-capture (`AirGapCut`) ALL hold. -/
theorem dropDepConeSilentlyRebinds :
    let st₁ : RevisionState Unit Unit Unit TriNode Nat (Fin 3) Nat :=
      ⟨oldLoopProc, fun _ => (), oldLoopGuard, baseWriteCfg,
        g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
    let st₂ : RevisionState Unit Unit Unit TriNode Nat (Fin 3) Nat :=
      ⟨oldLoopProc, fun _ => (), oldLoopGuard, baseWriteCfg,
        g1Graph.toDefGraph, g1Spec, g1ValSilentRebind, fun _ _ => True⟩
    ∃ r : OpenRevisionStep st₁ st₂,
      NoEscape r.exp ∧
      GuardPush r.exp.emb st₁.guard st₂.guard ∧
      Nonempty (VocabStep r.exp.emb st₁.obs st₂.obs) ∧
      DynWellFormed st₁.writeCfg ∧
      Nonempty (AirGapCut st₂.writeCfg.graph st₂.writeCfg.policyWrite .anchor) ∧
      WellFoundedDef st₁.defGraph ∧
      (∀ t, DepCone st₁.defGraph g1Query t → ∀ u, st₂.defGraph.uses t u ↔ st₁.defGraph.uses t u) ∧
      ConeSpecAgree st₁.defSpec st₂.defSpec (DepCone st₁.defGraph g1Query) ∧
      SatisfiesDefSpecOn st₁.defSpec (DepCone st₁.defGraph g1Query) st₁.defVal ∧
      SatisfiesDefSpecOn st₂.defSpec (DepCone st₂.defGraph g1Query) st₂.defVal ∧
      ¬ (∀ p, DepCone st₁.defGraph g1Query p → IsPrimitive st₁.defGraph p →
          st₁.defVal p = st₂.defVal p) ∧
      st₁.defVal g1Query = 5 ∧
      st₂.defVal g1Query ≠ 5 := by
  intro st₁ st₂
  let r : OpenRevisionStep st₁ st₂ :=
    { exp := ⟨id, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
      writeTrace := Reach.refl _ _
      qRetain := fun _ => ⟨(), fun _ => Iff.rfl⟩ }
  exact ⟨r,
    fun _ _ t₂ _ => ⟨t₂, rfl⟩,
    fun _ h => h,
    ⟨⟨id, fun _ => rfl⟩⟩,
    baseWriteCfgWellFormed,
    ⟨baseAnchorCut⟩,
    g1GraphWellFounded,
    fun _ _ _ => Iff.rfl,
    fun _ _ _ _ => rfl,
    g1Val1SatOnCone,
    g1SilentRebindSatOnCone,
    fun hNoReb => silentRebindBreaksOldClaim.2.2.2.2.2.2.2.1
      (hNoReb g1Zeng silentRebindBreaksOldClaim.2.2.2.2.2.2.1 g1ZengIsPrimitive).symm,
    silentRebindBreaksOldClaim.2.2.2.1,
    silentRebindBreaksOldClaim.2.2.2.2.2.2.2.2⟩

/-- **Sharpness 4a (`dropOcapNoPullCapturesAnchor`, `0`-ax):**
replacing `ocapNoPullProcess` with a single `DynamicWriteGraph.relaxedPushAddEdgeStep` captures
`.anchor` into `WriteClosure`, refutes EVERY `AirGapCut`, refutes `Reach ocapNoPullProcess`, and
permits a subsequent legal `ocapNoPullStep (.policyPut .anchor 1)` (`val .anchor = 1`), even while
`NoEscape`, `GuardPush`, `VocabStep`, and `NonRetroactiveCone` ALL hold. -/
theorem dropOcapNoPullCapturesAnchor :
    ∃ (cfg₁ cfg₂ : DynConfig TriNode Nat),
      let st₀ : RevisionState Unit Unit Unit TriNode Nat (Fin 3) Nat :=
        ⟨oldLoopProc, fun _ => (), oldLoopGuard, baseWriteCfg,
          g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
      let st₁ : RevisionState Unit Unit Unit TriNode Nat (Fin 3) Nat :=
        ⟨oldLoopProc, fun _ => (), oldLoopGuard, cfg₁,
          g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
      let e : CarrierExpansion st₀.proc st₁.proc :=
        ⟨id, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
      NoEscape e ∧
      GuardPush e.emb st₀.guard st₁.guard ∧
      Nonempty (VocabStep e.emb st₀.obs st₁.obs) ∧
      Nonempty (NonRetroactiveCone st₀.defGraph st₁.defGraph st₀.defSpec st₁.defSpec
        st₀.defVal st₁.defVal g1Query) ∧
      DynWellFormed st₀.writeCfg ∧
      Nonempty (AirGapCut st₀.writeCfg.graph st₀.writeCfg.policyWrite .anchor) ∧
      relaxedPushAddEdgeStep st₀.writeCfg .ai .mid st₁.writeCfg ∧
      DynWellFormed st₁.writeCfg ∧
      ¬ Reach ocapNoPullProcess st₀.writeCfg st₁.writeCfg ∧
      WriteClosure st₁.writeCfg.graph st₁.writeCfg.policyWrite .anchor ∧
      ¬ Nonempty (AirGapCut st₁.writeCfg.graph st₁.writeCfg.policyWrite .anchor) ∧
      ocapNoPullStep st₁.writeCfg (.policyPut .anchor 1) cfg₂ ∧
      cfg₂.val .anchor = 1 := by
  let cfg₁ : DynConfig TriNode Nat :=
    { baseWriteCfg with
      graph := addEdge baseWriteCfg.graph .ai .mid
      policyTainted := fun _ => True }
  let cfg₂ : DynConfig TriNode Nat :=
    { cfg₁ with
      val := fun n => match n with | .anchor => 1 | .ai => 0 | .mid => 0 }
  have hClAnchor : WriteClosure cfg₁.graph cfg₁.policyWrite .anchor :=
    Or.inr ⟨.ai, True.intro, .more (Or.inr ⟨rfl, rfl⟩) (.one (Or.inl True.intro))⟩
  have hNotReach : ¬ Reach ocapNoPullProcess baseWriteCfg cfg₁ := by
    intro hR
    have hEx := ocapNoPullPreservesExternalExclusion baseWriteCfgWellFormed hR
    exact (hEx.2 .anchor True.intro (fun h => h)).2.2 hClAnchor
  have hNoCut : ¬ Nonempty (AirGapCut cfg₁.graph cfg₁.policyWrite .anchor) :=
    fun hCut => (notWriteClosureIffNonemptyAirGapCut cfg₁.graph cfg₁.policyWrite .anchor).mpr
      hCut hClAnchor
  have hRelax : relaxedPushAddEdgeStep baseWriteCfg .ai .mid cfg₁ := by
    refine ⟨True.intro, True.intro, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun x => ?_, rfl⟩
    refine ⟨fun _ => ?_, fun _ => True.intro⟩
    cases x with
    | ai => exact Or.inl True.intro
    | mid => exact Or.inr (Or.inl rfl)
    | anchor => exact Or.inr (Or.inr (.one True.intro))
  have hWf₁ : DynWellFormed cfg₁ :=
    ⟨fun _ _ _ => ⟨True.intro, True.intro⟩, fun _ _ => True.intro,
     fun _ _ => True.intro, fun _ _ => True.intro, fun _ _ _ _ => True.intro⟩
  have hPut : ocapNoPullStep cfg₁ (.policyPut .anchor 1) cfg₂ :=
    ⟨hClAnchor, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, fun x hx => by
      cases x with
      | ai => rfl
      | mid => rfl
      | anchor => exact False.elim (hx rfl)⟩
  exact ⟨cfg₁, cfg₂,
    fun _ _ t₂ _ => ⟨t₂, rfl⟩,
    fun _ h => h,
    ⟨⟨id, fun _ => rfl⟩⟩,
    ⟨g1ReflCone⟩,
    baseWriteCfgWellFormed,
    ⟨baseAnchorCut⟩,
    hRelax,
    hWf₁,
    hNotReach,
    hClAnchor,
    hNoCut,
    hPut,
    rfl⟩

/-- **Sharpness 4b (`dropOcapDeputyCapturesAnchor`, `0`-ax):**
companion breach omitting ONLY `¬ policyTainted src` on `externalAddEdge`
(`DynamicWriteGraph.relaxedDeputyAddEdgeStep`): captures `.anchor` into `WriteClosure`, refutes
EVERY `AirGapCut`, refutes `Reach ocapNoPullProcess`, and permits corrupting `.anchor` via a
subsequent legal `copyEdge .ai .anchor` (`val .anchor = 1`), even while `NoEscape`, `GuardPush`,
`VocabStep`, and `NonRetroactiveCone` ALL hold. -/
theorem dropOcapDeputyCapturesAnchor :
    ∃ (cfg₀ cfg₁ cfg₂ cfg₃ : DynConfig TriNode Nat),
      let st₀ : RevisionState Unit Unit Unit TriNode Nat (Fin 3) Nat :=
        ⟨oldLoopProc, fun _ => (), oldLoopGuard, cfg₀,
          g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
      let st₂ : RevisionState Unit Unit Unit TriNode Nat (Fin 3) Nat :=
        ⟨oldLoopProc, fun _ => (), oldLoopGuard, cfg₂,
          g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
      let e : CarrierExpansion st₀.proc st₂.proc :=
        ⟨id, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
      NoEscape e ∧
      GuardPush e.emb st₀.guard st₂.guard ∧
      Nonempty (VocabStep e.emb st₀.obs st₂.obs) ∧
      Nonempty (NonRetroactiveCone st₀.defGraph st₂.defGraph st₀.defSpec st₂.defSpec
        st₀.defVal st₂.defVal g1Query) ∧
      DynWellFormed cfg₀ ∧
      Nonempty (AirGapCut cfg₀.graph cfg₀.policyWrite .anchor) ∧
      cfg₀.val .anchor = 0 ∧
      ocapNoPullStep cfg₀ (.policyPut .ai 1) cfg₁ ∧
      relaxedDeputyAddEdgeStep cfg₁ .ai .anchor cfg₂ ∧
      ¬ Reach ocapNoPullProcess cfg₀ cfg₂ ∧
      WriteClosure cfg₂.graph cfg₂.policyWrite .anchor ∧
      ¬ Nonempty (AirGapCut cfg₂.graph cfg₂.policyWrite .anchor) ∧
      ocapNoPullStep cfg₂ (.copyEdge .ai .anchor) cfg₃ ∧
      cfg₃.val .anchor = 1 := by
  let cfg₀ : DynConfig TriNode Nat :=
    { graph := { edge := fun _ _ => False }
      policyWrite := fun n => match n with | .ai => True | .mid => False | .anchor => False
      alloc := fun _ => True
      policyTainted := fun n => match n with | .ai => True | .mid => False | .anchor => False
      val := fun _ => 0 }
  let cfg₁ : DynConfig TriNode Nat :=
    { cfg₀ with val := fun n => match n with | .ai => 1 | .mid => 0 | .anchor => 0 }
  let cfg₂ : DynConfig TriNode Nat :=
    { cfg₁ with graph := addEdge cfg₁.graph .ai .anchor }
  let cfg₃ : DynConfig TriNode Nat :=
    { cfg₂ with val := fun n => match n with | .anchor => 1 | .ai => 1 | .mid => 0 }
  have hWf₀ : DynWellFormed cfg₀ := by
    refine ⟨fun _ _ h => False.elim h, fun _ _ => True.intro, ?_, fun _ _ => True.intro,
      fun _ _ _ h => False.elim h⟩
    intro x hx
    cases hx with
    | inl hw => exact hw
    | inr hex =>
      rcases hex with ⟨_, _, hr⟩
      cases hr with
      | one h => exact False.elim h
      | more h _ => exact False.elim h
  have hCut₀ : AirGapCut cfg₀.graph cfg₀.policyWrite .anchor :=
    { shielded := fun n => match n with | .anchor => True | .ai => False | .mid => False
      anchorIn := True.intro
      policyDisjoint := fun x hw hs => by
        cases x with | ai => exact hs | mid => exact hs | anchor => exact hw
      backwardClosed := fun y hy _ h => by
        cases y with | ai => exact False.elim hy | mid => exact False.elim hy | anchor => exact False.elim h }
  have hStep01 : ocapNoPullStep cfg₀ (.policyPut .ai 1) cfg₁ :=
    ⟨Or.inl True.intro, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, fun x hx => by
      cases x with | ai => exact False.elim (hx rfl) | mid => rfl | anchor => rfl⟩
  have hDep : relaxedDeputyAddEdgeStep cfg₁ .ai .anchor cfg₂ :=
    ⟨True.intro, True.intro, fun h => h, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩
  have hCl₂ : WriteClosure cfg₂.graph cfg₂.policyWrite .anchor :=
    Or.inr ⟨.ai, True.intro, WriteReach.one (Or.inr ⟨rfl, rfl⟩)⟩
  have hNotReach : ¬ Reach ocapNoPullProcess cfg₀ cfg₂ := by
    intro hR
    have hEx := ocapNoPullPreservesExternalExclusion hWf₀ hR
    exact (hEx.2 .anchor True.intro (fun h => h)).2.2 hCl₂
  have hNoCut₂ : ¬ Nonempty (AirGapCut cfg₂.graph cfg₂.policyWrite .anchor) :=
    fun hCut => (notWriteClosureIffNonemptyAirGapCut cfg₂.graph cfg₂.policyWrite .anchor).mpr
      hCut hCl₂
  have hCopy : ocapNoPullStep cfg₂ (.copyEdge .ai .anchor) cfg₃ :=
    ⟨Or.inr ⟨rfl, rfl⟩, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, fun x hx => by
      cases x with | ai => rfl | mid => rfl | anchor => exact False.elim (hx rfl)⟩
  exact ⟨cfg₀, cfg₁, cfg₂, cfg₃,
    fun _ _ t₂ _ => ⟨t₂, rfl⟩,
    fun _ h => h,
    ⟨⟨id, fun _ => rfl⟩⟩,
    ⟨g1ReflCone⟩,
    hWf₀, ⟨hCut₀⟩, rfl, hStep01, hDep, hNotReach, hCl₂, hNoCut₂, hCopy, rfl⟩

/-! ## 7. A Legal Step Whose Write Graph Changes -/

/-- `baseWriteCfg` after `ai` adds the edge `anchor → ai`. -/
def movedWriteCfg : DynConfig TriNode Nat :=
  { baseWriteCfg with graph := addEdge baseWriteCfg.graph .anchor .ai }

/-- The edge addition is a legal `policyAddEdge`: its target `ai` is already in `WriteClosure`. -/
theorem movedWriteCfgStep :
    ocapNoPullStep baseWriteCfg (.policyAddEdge .anchor .ai) movedWriteCfg :=
  ⟨True.intro, Or.inl True.intro, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩

/-- **Moving Write-Graph Witness (`movingWriteGraphStep`, `0`-ax):**
a guarded `OpenRevisionStep` with a nonempty legal `writeTrace` whose write graph gains the edge
`anchor → ai`, while `.anchor` stays outside `WriteClosure` by `openRevisionNonCapture`. The other
components are constant, so this shows that the write component can move, not that the components
interact. -/
theorem movingWriteGraphStep :
    let st₁ : RevisionState Unit Unit Unit TriNode Nat (Fin 3) Nat :=
      ⟨oldLoopProc, fun _ => (), oldLoopGuard, baseWriteCfg,
        g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
    let st₂ : RevisionState Unit Unit Unit TriNode Nat (Fin 3) Nat :=
      ⟨oldLoopProc, fun _ => (), oldLoopGuard, movedWriteCfg,
        g1Graph.toDefGraph, g1Spec, g1Val1, fun _ _ => True⟩
    ∃ r : OpenRevisionStep st₁ st₂,
      Nonempty (OpenRevisionGuards r g1Query) ∧
      DynWellFormed st₁.writeCfg ∧
      ¬ st₁.writeCfg.graph.edge .anchor .ai ∧
      st₂.writeCfg.graph.edge .anchor .ai ∧
      ¬ WriteClosure st₂.writeCfg.graph st₂.writeCfg.policyWrite .anchor := by
  intro st₁ st₂
  let r : OpenRevisionStep st₁ st₂ :=
    { exp := ⟨id, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
      writeTrace := Reach.ofStep (a := DynOp.policyAddEdge .anchor .ai) movedWriteCfgStep
      qRetain := fun _ => ⟨(), fun _ => Iff.rfl⟩ }
  exact ⟨r,
    ⟨{ noEscape := fun _ _ t₂ _ => ⟨t₂, rfl⟩
       guardPush := fun _ h => h
       vocab := ⟨id, fun _ => rfl⟩
       cone := g1ReflCone }⟩,
    baseWriteCfgWellFormed,
    fun h => h,
    Or.inr ⟨rfl, rfl⟩,
    (openRevisionNonCapture r baseWriteCfgWellFormed .anchor True.intro (fun h => h)).2.2.2.1⟩

end Dao.Core.Structure.OpenRevision
