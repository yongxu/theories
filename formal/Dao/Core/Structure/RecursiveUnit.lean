import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.JointKernel
import Dao.Core.Kernel.Unit
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Structure.ZiOperator
import Dao.Core.Structure.HorizonAtlas
import Dao.Core.Structure.CoupledWeb
import Dao.Core.Structure.MacroUnit
import Dao.Core.Structure.UnifiedDynamicsBus
import Dao.Core.Structure.SpineBus

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Cross-Scale Recursive Closure

**Main theorem.** `macroScaleUnitKernelIff`: under `ExactHorizon`, `PooledBudget`,
`LocalStepsGlue`, and `MacroLedgerCoherence`, the live viability kernel of the composed macro
`ScaleUnit` at `C.horizon s` coincides with `AboveFloor C s` together with the viability kernel of
`g ∘ C.horizon` on `gluedProcess C`.

Constructive (`Init` + `Dao.Core.*` only) module. It puts a ledger on
the horizon readings, which `Dao.Core.Structure.MacroUnit` leaves out, so that the composite is
again a `ScaleUnit`. Progress is still a premise here, as it is there:

1. **`ScaleUnit S A O R`:** self-contained unit bundling a transition process `proc : Process S A`,
   observation map `obs : S → O`, ordered-scale ledger (`scale : OrderedScale R`, `stock`,
   `supply`, `draw`, `floor`), safety predicate `guard : S → Prop`, `guardFloor`, and upper
   conservation `dissipativeUpper`, with explicit universe parameters `{u v w q}`.
   - Adapters out: `scaleUnitToDynSys`, `scaleUnitToTriple`, `scaleUnitToDynSysMatchesTriple`.
   - Adapters in: `tripleToScaleUnit` (via the trivial `unitOrderedScale`), `ziToScaleUnit`
     (plus `ziToScaleUnitRetentive`), `framedWebToScaleUnit` (via `MacroUnit.gluedZi`, plus
     `framedWebToScaleUnitRetentive`), and `framedWebToCoupling`.
2. **`FramedCoupling` & `composeScaleUnits`:**
   - Couples an indexed family `units : Idx → ScaleUnit MicroS Act MicroO R` through site
     projections, partner-dependent local actions, a `HorizonAtlas`, a move-indexed `frame`,
     a horizon reading `horizon : JointS → H`, and a macro ledger `MacroLedger H Act R`.
   - Under `MacroLedgerCoherence`, `composeScaleUnits` returns a genuine `ScaleUnit H Act H R`
     carrying the macro `OrderedScale R` ledger directly on readings `H` — **no universe bump**
     (when `MicroS`, `MicroO`, `JointS`, `H` share universe `u`, input and output live in the
     exact same type instantiation `ScaleUnit.{u, v, u, q}`).
   - `composeScaleUnitsRetentive`: the composite is `ScaleUnit.Retentive`, so it can be a site of
     a further `FramedCoupling`, given that level's own coupling and ledger coherence.
     `towerRetentive` says the same for every finite depth (`Tower`). Only `Retentive` is carried
     through depth this way; H1–H3 below must be checked again at each level.
3. **Core Theorems:**
   - `macroProgressFromSites`: under `SiteDrivenGlue`, above the floor, `Offers`,
     `CanStep (gluedProcess C)`, and `CanStep (macroProcess C)`. The premise is stated in terms of
     site steps rather than `allowed`; under the other four fields its last field `localSteps` is
     equivalent to one-step progress (`localStepsIffProgressAt`), so it is a patch-by-patch form
     of that premise, not a derivation of it from each site being able to step.
   - `SiteDrivenGlue.toLocalStepsGlue`: `SiteDrivenGlue` implies `LocalStepsGlue`.
   - `rawMacroKernelIff`: exact equivalence between micro joint viability/body and macro reading
     viability under minimal hypotheses (`ExactHorizon`, `PooledBudget`, `LocalStepsGlue`, and
     the stock/floor components of `MacroLedgerCoherence`).
   - `macroScaleUnitKernelIff` & `macroScaleUnitBodyIff` (plus `macroScaleUnitKernelIffOfSites`):
     exact viability and `Unit.Triple.body` equivalences stated directly on
     `composeScaleUnits C hLed g`. They relate one coupling's joint states to its readings; no
     theorem here composes them across levels.
4. **`threeLevelNestedScaleClosure`:** concrete, lossy 3-level hierarchy
   (Micro → Meso → Macro, 4 micro token stores grouped into 2 open meso hubs coupled by a closed
   macro link atlas) applying the **exact same `composeScaleUnits` operator twice**, with:
   - lossy observations at BOTH transitions (`(2, 1) ~ (1, 2) ↦ 3` and `(3, 2) ~ (2, 3) ↦ 5`),
   - non-constant guards at both levels,
   - an inhabited `Unit.Triple.body` and live viability kernel at the closed top level only,
   - at each transition one `hold` move, `(1, 1) → (0, 2)` and `(2, 2) → (1, 3)`, that takes one
     site below its floor on a failing site budget and leaves the pool at its floor,
   - the kernel equivalence instantiated only at Meso→Macro: `PooledBudget` is false for the
     Micro→Meso coupling (`microPooledBudgetFails`).
   Limits of the witness: only `hold` is offered at the top, so `macroUnit` is a self-loop on each
   positive reading (`macroStepIff`), and `openMicroUnit` and `mesoUnit`, taken alone, have empty
   viability kernels (`microKernelEmpty`, `mesoKernelEmpty`).
5. **Four independent dropped-premise sharpness countermodels** (each proving the other three
   hypotheses hold, the dropped hypothesis fails, and `MacroKernelIff` fails):
   - `dropExactHorizonCountermodel` (hidden site step splits fiber under `Prod.fst`),
   - `dropPooledBudgetCountermodel` (unfed draining token store),
   - `dropLocalStepsGlueCountermodel` (Möbius 3-cycle twist obstruction),
   - `dropMacroLedgerCoherenceCountermodel` (mismatched macro floor).

## Classical Mathematical Counterparts (Zero Fake Novelty)

All results are constructive formalizations of standard mathematics over existing
`Dao.Core.*` interfaces:
- Endofunctorial / operadic composition of transition systems with resource ledgers
  (`ScaleUnit`, `FramedCoupling`, `composeScaleUnits`).
- Exact lumping / bisimulation quotients and observation-compatible projections
  (`ExactHorizon`, `FiberLift`, `macroProcess`).
- Invariance kernels, where every run stays in the guard (`ViabilityKernel`, which despite its
  name is not Aubin's viability kernel, `JointKernel`, `Unit.Triple.body`).
- Ordered commutative monoid / ledger pooling (`OrderedScale`, `sumPairedLe`,
  `MacroLedgerCoherence`).
- Sheaf-style local-to-global gluing and holonomy obstructions (`HorizonAtlas`,
  `SiteDrivenGlue`, `LocalStepsGlue`, `mobiusAtlas`).

## Scope & Honesty

This module proves internal mathematical equivalences and finite countermodels over abstract
`Dao.Core.*` interfaces. It does **not** prove:
- that any empirical, physical, biological, or social system satisfies `ScaleUnit`,
  `ExactHorizon`, `PooledBudget`, `SiteDrivenGlue`, `LocalStepsGlue`, or `MacroLedgerCoherence`
  (`验 ⊭`);
- which horizons, guards, ledgers, or normative goals should be chosen (`独 ⊭`).
-/

namespace Dao.Core.Structure.RecursiveUnit

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Structure.ZiOperator
open Dao.Core.Structure.HorizonAtlas
open Dao.Core.Structure.CoupledWeb
open Dao.Core.Structure.MacroUnit
open Dao.Core.Structure.UnifiedDynamicsBus
open Dao.Core.Structure.SpineBus

universe i u v w p c a q

/-! ## 1. `ScaleUnit` & Adapters -/

/-- A self-contained unit carrying transition dynamics `proc`, observation map `obs`, an
ordered-scale ledger (`scale`, `stock`, `supply`, `draw`, `floor`), safety predicate `guard`,
floor soundness `guardFloor`, and upper conservation `dissipativeUpper`. Explicit universe
parameters `{u v w q}` allow `composeScaleUnits` to stay in the exact same universe instantiation
when state and observation share a universe. -/
structure ScaleUnit (S : Type u) (A : Type v) (O : Type w) (R : Type q) where
  proc : Process S A
  obs : S → O
  scale : OrderedScale R
  stock : S → R
  supply : S → A → R
  draw : S → A → R
  floor : R
  guard : S → Prop
  guardFloor : ∀ s, guard s → scale.le floor (stock s)
  dissipativeUpper : ∀ s a s', proc.step s a s' →
    scale.le (scale.add (stock s') (draw s a)) (scale.add (stock s) (supply s a))

/-- `s` has stock at or above `U.floor`. -/
def ScaleUnit.AboveFloor {S : Type u} {A : Type v} {O : Type w} {R : Type q}
    (U : ScaleUnit S A O R) (s : S) : Prop :=
  U.scale.le U.floor (U.stock s)

/-- Lower conservation law (`前储 + 补 ≤ 后储 + 耗`), mirroring `ZiOperator.ZiRetentive`. -/
def ScaleUnit.Retentive {S : Type u} {A : Type v} {O : Type w} {R : Type q}
    (U : ScaleUnit S A O R) : Prop :=
  ∀ s a s', U.proc.step s a s' →
    U.scale.le (U.scale.add (U.stock s) (U.supply s a)) (U.scale.add (U.stock s') (U.draw s a))

/-- Coinductive persistence basin of a `ScaleUnit`. -/
def ScaleUnit.ViableBasin {S : Type u} {A : Type v} {O : Type w} {R : Type q}
    (U : ScaleUnit S A O R) (s : S) : Prop :=
  ViabilityKernel U.proc U.guard s

/-- Canonical embedding of `ScaleUnit` into `UnifiedDynamicsBus.DynSys`. -/
def scaleUnitToDynSys {S : Type u} {A : Type v} {O : Type w} {R : Type q}
    (U : ScaleUnit S A O R) : DynSys S A O where
  proc := U.proc
  obs := U.obs
  guard := U.guard

/-- Canonical embedding of `ScaleUnit` into `Dao.Core.Kernel.Unit.Triple`. -/
def scaleUnitToTriple {S : Type u} {A : Type v} {O : Type w} {R : Type q}
    (U : ScaleUnit S A O R) : Triple S A O where
  proc := U.proc
  window := U.obs
  guard := U.guard

/-- `scaleUnitToDynSys` and `scaleUnitToTriple` share identical process, observation, and live
viability kernel (`Triple.body`). -/
theorem scaleUnitToDynSysMatchesTriple {S : Type u} {A : Type v} {O : Type w} {R : Type q}
    (U : ScaleUnit S A O R) (s : S) :
    (scaleUnitToTriple U).body s ↔
      dynSysJointKernel
        ⟨(scaleUnitToDynSys U).proc, (scaleUnitToDynSys U).obs,
         fun x => (scaleUnitToDynSys U).guard x ∧ CanStep (scaleUnitToDynSys U).proc x⟩ s :=
  Iff.rfl

/-- Trivial one-element `OrderedScale` on `Unit`, used to embed ledger-free `Triple`s without
adding assumptions. -/
def unitOrderedScale : OrderedScale Unit where
  zero := ()
  add := fun _ _ => ()
  le := fun _ _ => True
  leRefl := fun _ => trivial
  leTrans := fun _ _ => trivial
  zeroAdd := fun _ => rfl
  addZero := fun _ => rfl
  addLeAdd := fun _ _ => trivial

/-- Canonical embedding of `Unit.Triple` into `ScaleUnit` over `unitOrderedScale`. -/
def tripleToScaleUnit {S : Type u} {A : Type v} {O : Type w}
    (T : Triple S A O) : ScaleUnit S A O Unit where
  proc := T.proc
  obs := T.window
  scale := unitOrderedScale
  stock := fun _ => ()
  supply := fun _ _ => ()
  draw := fun _ _ => ()
  floor := ()
  guard := T.guard
  guardFloor := fun _ _ => trivial
  dissipativeUpper := fun _ _ _ _ => trivial

/-- `tripleToScaleUnit` is a section of `scaleUnitToTriple`. -/
theorem scaleUnitToTriple_tripleToScaleUnit {S : Type u} {A : Type v} {O : Type w}
    (T : Triple S A O) :
    scaleUnitToTriple (tripleToScaleUnit T) = T :=
  rfl

/-- Canonical embedding of `ZiOperator.Zi` into `ScaleUnit` (forgets channels and stratum). -/
def ziToScaleUnit {S : Type u} {O : Type w} {A : Type v} {Ch CV : Type p} {R : Type q}
    (Z : Zi S O A Ch CV R) : ScaleUnit S A O R where
  proc := Z.toProcess
  obs := Z.horizon
  scale := Z.scale
  stock := Z.storage
  supply := Z.supply
  draw := Z.draw
  floor := Z.floor
  guard := Z.guard
  guardFloor := Z.guardFloor
  dissipativeUpper := Z.dissipativeUpper

/-- `ZiRetentive` transfers verbatim along `ziToScaleUnit`. -/
theorem ziToScaleUnitRetentive {S : Type u} {O : Type w} {A : Type v} {Ch CV : Type p} {R : Type q}
    (Z : Zi S O A Ch CV R) (hRet : ZiRetentive Z) : (ziToScaleUnit Z).Retentive :=
  hRet

/-- `ziToScaleUnit` preserves the coinductive persistence basin. -/
theorem ziToScaleUnitBasinIff {S : Type u} {O : Type w} {A : Type v} {Ch CV : Type p} {R : Type q}
    (Z : Zi S O A Ch CV R) (s : S) :
    (ziToScaleUnit Z).ViableBasin s ↔ Z.ViableBasin s :=
  kernelIffGfp

/-- Canonical embedding of `MacroUnit.FramedWeb` into `ScaleUnit` via `MacroUnit.gluedZi`. -/
def framedWebToScaleUnit
    {Idx : Type i} {MicroS MicroO : Type p} {JointS : Type u} {MacroO : Type w}
    {Act : Type v} {Ch CV : Type c} {Patch : Type i} {Claim : Type u} {AtlasVal : Type v}
    {R : Type q}
    (W : FramedWeb Idx MicroS MicroO JointS MacroO Act Ch CV Patch Claim AtlasVal R) :
    ScaleUnit JointS Act MacroO R :=
  ziToScaleUnit (gluedZi W)

/-- `framedWebToScaleUnit W` is always `Retentive`, via `CoupledWeb.coupledZiWebMacroRetentive`. -/
theorem framedWebToScaleUnitRetentive
    {Idx : Type i} {MicroS MicroO : Type p} {JointS : Type u} {MacroO : Type w}
    {Act : Type v} {Ch CV : Type c} {Patch : Type i} {Claim : Type u} {AtlasVal : Type v}
    {R : Type q}
    (W : FramedWeb Idx MicroS MicroO JointS MacroO Act Ch CV Patch Claim AtlasVal R) :
    (framedWebToScaleUnit W).Retentive :=
  fun s a s' hStep => coupledZiWebMacroRetentive W.toCoupledZiWeb s a s' (gluedStepIsMacroStep W hStep)

/-- Transport a `ScaleUnit`'s upper conservation across `U.scale = sc`. -/
theorem scaleUnitUpperAtScale {S : Type u} {A : Type v} {O : Type w} {R : Type q}
    (U : ScaleUnit S A O R) (sc : OrderedScale R) (hSync : U.scale = sc)
    {s s' : S} {a : A} (hStep : U.proc.step s a s') :
    sc.le (sc.add (U.stock s') (U.draw s a)) (sc.add (U.stock s) (U.supply s a)) :=
  Eq.subst
    (motive := fun t : OrderedScale R =>
      t.le (t.add (U.stock s') (U.draw s a)) (t.add (U.stock s) (U.supply s a)))
    hSync (U.dissipativeUpper s a s' hStep)

/-- Transport a `ScaleUnit`'s lower conservation across `U.scale = sc`. -/
theorem scaleUnitLowerAtScale {S : Type u} {A : Type v} {O : Type w} {R : Type q}
    (U : ScaleUnit S A O R) (sc : OrderedScale R) (hSync : U.scale = sc)
    (hRet : U.Retentive) {s s' : S} {a : A} (hStep : U.proc.step s a s') :
    sc.le (sc.add (U.stock s) (U.supply s a)) (sc.add (U.stock s') (U.draw s a)) :=
  Eq.subst
    (motive := fun t : OrderedScale R =>
      t.le (t.add (U.stock s) (U.supply s a)) (t.add (U.stock s') (U.draw s a)))
    hSync (hRet s a s' hStep)

/-! ## 2. `FramedCoupling` & Endomorphic `composeScaleUnits` -/

/-- Macro-level ledger carried on horizon readings `H`. -/
structure MacroLedger (H : Type w) (A : Type v) (R : Type q) where
  stock : H → R
  supply : H → A → R
  draw : H → A → R
  floor : R

/-- A framed coupling over an indexed family of `ScaleUnit`s sharing ordered scale `scale`.
Each site `i ∈ sites` has its own `proc.step` relation; `patchSites` assigns sites to patches
for `SiteDrivenGlue`; `horizon : JointS → H` projects joint states onto macro readings `H`;
`macroLedger` gives the macro `OrderedScale R` ledger on `H`. -/
structure FramedCoupling
    (Idx : Type i) (MicroS : Type u) (MicroO : Type w)
    (JointS : Type u) (Act : Type v) (H : Type w)
    (Patch : Type p) (Claim : Type c) (AtlasVal : Type a) (R : Type q) where
  sites : List Idx
  scale : OrderedScale R
  interchange : Interchange scale
  cancellative : RightCancellative scale
  units : Idx → ScaleUnit MicroS Act MicroO R
  projSite : Idx → JointS → MicroS
  localAct : Idx → JointS → Act → Act
  scaleSync : ∀ idx : Idx, (units idx).scale = scale
  siteRetentive : ∀ idx : Idx, idx ∈ sites → (units idx).Retentive
  jointNext : JointS → Act → JointS
  allowed : JointS → Act → Prop
  horizon : JointS → H
  atlas : HorizonAtlas Patch Claim AtlasVal
  patchSites : Patch → Idx → Prop
  frame : JointS → Act → Claim → AtlasVal
  macroLedger : MacroLedger H Act R
  siteStepConsistent : ∀ idx, idx ∈ sites → ∀ s act, allowed s act →
    (units idx).proc.step (projSite idx s) (localAct idx s act) (projSite idx (jointNext s act))

section Coupling

variable {Idx : Type i} {MicroS : Type u} {MicroO : Type w}
  {JointS : Type u} {Act : Type v} {H : Type w}
  {Patch : Type p} {Claim : Type c} {AtlasVal : Type a} {R : Type q}
  (C : FramedCoupling Idx MicroS MicroO JointS Act H Patch Claim AtlasVal R)

/-- Site `idx`'s own `proc.step` realizes joint move `(s, act)`. -/
def SiteRealizes (s : JointS) (act : Act) (idx : Idx) : Prop :=
  (C.units idx).proc.step (C.projSite idx s) (C.localAct idx s act) (C.projSite idx (C.jointNext s act))

/-- Move `(s, act)` is offered: `C.allowed s act` and every patch admits `C.frame s act`. -/
def Offers (s : JointS) (act : Act) : Prop :=
  C.allowed s act ∧ ∀ k, C.atlas.admissible k (C.frame s act)

/-- Patch `k` admits move `(s, act)`: every site belonging to `k` realizes `(s, act)` via its own
`proc.step` relation, and `k` admits `C.frame s act`. -/
def PatchStepAdmissible (k : Patch) (s : JointS) (act : Act) : Prop :=
  (∀ idx, idx ∈ C.sites → C.patchSites k idx → SiteRealizes C s act idx) ∧
  C.atlas.admissible k (C.frame s act)

/-- The glued process of `C`. -/
def gluedProcess : Process JointS Act where
  step s act s' := Offers C s act ∧ s' = C.jointNext s act

/-- The observed macro process on horizon readings `H`. -/
def macroProcess : Process H Act :=
  observedProcess (gluedProcess C) C.horizon

/-- Pooled stock across `C.sites`. -/
def pooledStock (s : JointS) : R :=
  C.scale.sum C.sites (fun idx => (C.units idx).stock (C.projSite idx s))

/-- Pooled supply across `C.sites`. -/
def pooledSupply (s : JointS) (act : Act) : R :=
  C.scale.sum C.sites (fun idx => (C.units idx).supply (C.projSite idx s) (C.localAct idx s act))

/-- Pooled draw across `C.sites`. -/
def pooledDraw (s : JointS) (act : Act) : R :=
  C.scale.sum C.sites (fun idx => (C.units idx).draw (C.projSite idx s) (C.localAct idx s act))

/-- Pooled floor across `C.sites`. -/
def pooledFloor : R :=
  C.scale.sum C.sites (fun idx => (C.units idx).floor)

/-- Micro joint state `s` is at or above the pooled floor. -/
def AboveFloor (s : JointS) : Prop :=
  C.scale.le (pooledFloor C) (pooledStock C s)

/-- Macro reading `h` is at or above `C.macroLedger.floor`. -/
def rawMacroAboveFloor (h : H) : Prop :=
  C.scale.le C.macroLedger.floor (C.macroLedger.stock h)

/-- Upper conservation pooled across `C.sites` for every step of `gluedProcess C`. -/
theorem pooledUpper {s s' : JointS} {act : Act} (hStep : (gluedProcess C).step s act s') :
    C.scale.le (C.scale.add (pooledStock C s') (pooledDraw C s act))
      (C.scale.add (pooledStock C s) (pooledSupply C s act)) :=
  Eq.subst
    (motive := fun t : JointS =>
      C.scale.le (C.scale.add (pooledStock C t) (pooledDraw C s act))
        (C.scale.add (pooledStock C s) (pooledSupply C s act)))
    hStep.2.symm
    (C.scale.sumPairedLe C.interchange
      (fun idx => (C.units idx).stock (C.projSite idx (C.jointNext s act)))
      (fun idx => (C.units idx).draw (C.projSite idx s) (C.localAct idx s act))
      (fun idx => (C.units idx).stock (C.projSite idx s))
      (fun idx => (C.units idx).supply (C.projSite idx s) (C.localAct idx s act))
      C.sites
      (fun idx hMem =>
        scaleUnitUpperAtScale (C.units idx) C.scale (C.scaleSync idx)
          (C.siteStepConsistent idx hMem s act hStep.1.1)))

/-- Lower conservation pooled across `C.sites` for every step of `gluedProcess C`. -/
theorem pooledLower {s s' : JointS} {act : Act} (hStep : (gluedProcess C).step s act s') :
    C.scale.le (C.scale.add (pooledStock C s) (pooledSupply C s act))
      (C.scale.add (pooledStock C s') (pooledDraw C s act)) :=
  Eq.subst
    (motive := fun t : JointS =>
      C.scale.le (C.scale.add (pooledStock C s) (pooledSupply C s act))
        (C.scale.add (pooledStock C t) (pooledDraw C s act)))
    hStep.2.symm
    (C.scale.sumPairedLe C.interchange
      (fun idx => (C.units idx).stock (C.projSite idx s))
      (fun idx => (C.units idx).supply (C.projSite idx s) (C.localAct idx s act))
      (fun idx => (C.units idx).stock (C.projSite idx (C.jointNext s act)))
      (fun idx => (C.units idx).draw (C.projSite idx s) (C.localAct idx s act))
      C.sites
      (fun idx hMem =>
        scaleUnitLowerAtScale (C.units idx) C.scale (C.scaleSync idx)
          (C.siteRetentive idx hMem)
          (C.siteStepConsistent idx hMem s act hStep.1.1)))

/-! ### 2.1 The Four Explicit Hypotheses -/

/-- **H1 (`ExactHorizon`):** dynamical exact lumping of `gluedProcess C` through `C.horizon`
(equivalent to `FiberLift (gluedProcess C) C.horizon`). The floor condition lives solely in
`MacroLedgerCoherence` so there is no overlap or redundancy between H1 and H4. -/
structure ExactHorizon : Prop where
  offer : ∀ x y, C.horizon x = C.horizon y → ∀ act, Offers C x act → Offers C y act
  next : ∀ x y, C.horizon x = C.horizon y → ∀ act, Offers C x act →
    C.horizon (C.jointNext x act) = C.horizon (C.jointNext y act)

/-- **H2 (`PooledBudget`):** at every offered move, pooled draw is at most pooled supply. -/
def PooledBudget : Prop :=
  ∀ s act, Offers C s act → C.scale.le (pooledDraw C s act) (pooledSupply C s act)

/-- **H3 (`LocalStepsGlue`):** patch-local admissibility, gluing of allowed moves, and agreeing
local moves above the floor. -/
structure LocalStepsGlue : Prop where
  atlasLocal : AtlasLocal C.atlas
  merge : ∀ (s : JointS) (σ : Patch → Act), (∀ k, C.allowed s (σ k)) →
    (∀ k₁ k₂ cl, C.atlas.covers k₁ cl → C.atlas.covers k₂ cl →
      C.frame s (σ k₁) cl = C.frame s (σ k₂) cl) →
    ∃ act, C.allowed s act ∧ ∀ k cl, C.atlas.covers k cl → C.frame s act cl = C.frame s (σ k) cl
  moves : ∀ s, AboveFloor C s →
    ∃ σ : Patch → Act, (∀ k, C.allowed s (σ k) ∧ C.atlas.admissible k (C.frame s (σ k))) ∧
      ∀ k₁ k₂ cl, C.atlas.covers k₁ cl → C.atlas.covers k₂ cl →
        C.frame s (σ k₁) cl = C.frame s (σ k₂) cl

/-- **H3-Site (`SiteDrivenGlue`):** H3 stated in terms of site steps (`SiteRealizes`) rather than
`allowed`, with patch-to-site coverage and atlas overlap gluing. The last field `localSteps` assumes,
above the floor, a joint move for each patch, realized by that patch's sites, admitted, and agreeing
on overlaps. Under the other four fields this is equivalent to one-step progress
(`localStepsIffProgressAt`): it is a patch-by-patch form of that premise, not a derivation of it.
Each site being able to step does not supply it: in `dropLocalStepsGlueCoupling` every site can step
from every state, and `SiteDrivenGlue` fails. -/
structure SiteDrivenGlue : Prop where
  atlasLocal : AtlasLocal C.atlas
  sitesCovered : ∀ idx, idx ∈ C.sites → ∃ k, C.patchSites k idx
  allowedOfAllSites : ∀ s act, (∀ idx, idx ∈ C.sites → SiteRealizes C s act idx) → C.allowed s act
  merge : ∀ (s : JointS) (σ : Patch → Act),
    (∀ k idx, idx ∈ C.sites → C.patchSites k idx → SiteRealizes C s (σ k) idx) →
    (∀ k₁ k₂ cl, C.atlas.covers k₁ cl → C.atlas.covers k₂ cl →
      C.frame s (σ k₁) cl = C.frame s (σ k₂) cl) →
    ∃ act,
      (∀ k idx, idx ∈ C.sites → C.patchSites k idx → SiteRealizes C s act idx) ∧
      (∀ k cl, C.atlas.covers k cl → C.frame s act cl = C.frame s (σ k) cl)
  localSteps : ∀ s, AboveFloor C s →
    ∃ σ : Patch → Act,
      (∀ k, PatchStepAdmissible C k s (σ k)) ∧
      (∀ k₁ k₂ cl, C.atlas.covers k₁ cl → C.atlas.covers k₂ cl →
        C.frame s (σ k₁) cl = C.frame s (σ k₂) cl)

/-- **H4 (`MacroLedgerCoherence`):** `C.macroLedger` on readings `H` exactly tracks the pooled
micro ledger along `C.horizon`, ensuring `composeScaleUnits` carries both `dissipativeUpper` and
`Retentive` onto `H`. -/
structure MacroLedgerCoherence : Prop where
  stockEq : ∀ s, C.macroLedger.stock (C.horizon s) = pooledStock C s
  supplyEq : ∀ s act, Offers C s act →
    C.macroLedger.supply (C.horizon s) act = pooledSupply C s act
  drawEq : ∀ s act, Offers C s act →
    C.macroLedger.draw (C.horizon s) act = pooledDraw C s act
  floorEq : C.macroLedger.floor = pooledFloor C

/-- `ExactHorizon` is equivalent to `FiberLift (gluedProcess C) C.horizon`. -/
theorem exactHorizonIffFiberLift :
    ExactHorizon C ↔ FiberLift (gluedProcess C) C.horizon :=
  ⟨fun hP1 s t e act _ hStep =>
     ⟨C.jointNext s act, ⟨hP1.offer t s e.symm act hStep.1, rfl⟩,
      (hP1.next t s e.symm act hStep.1).symm.trans (congrArg C.horizon hStep.2).symm⟩,
   fun hL =>
     ⟨fun x y e act hOff =>
        match hL y x e.symm act (C.jointNext x act) ⟨hOff, rfl⟩ with
        | ⟨_, hy, _⟩ => hy.1,
      fun x y e act hOff =>
        match hL y x e.symm act (C.jointNext x act) ⟨hOff, rfl⟩ with
        | ⟨_, hy, hq⟩ => hq.symm.trans (congrArg C.horizon hy.2)⟩⟩

/-- Pooled stock coherence implies `AboveFloor` agrees with `rawMacroAboveFloor ∘ horizon`. -/
theorem aboveFloorIffMacroOfLedger
    (hStock : ∀ s, C.macroLedger.stock (C.horizon s) = pooledStock C s)
    (hFloor : C.macroLedger.floor = pooledFloor C) (s : JointS) :
    rawMacroAboveFloor C (C.horizon s) ↔ AboveFloor C s :=
  ⟨fun h =>
     Eq.subst (motive := fun r => C.scale.le r (pooledStock C s)) hFloor
       (Eq.subst (motive := fun r => C.scale.le C.macroLedger.floor r) (hStock s) h),
   fun h =>
     Eq.subst (motive := fun r => C.scale.le r (C.macroLedger.stock (C.horizon s))) hFloor.symm
       (Eq.subst (motive := fun r => C.scale.le (pooledFloor C) r) (hStock s).symm h)⟩

/-- `H2` gives invariance of `AboveFloor C` along `gluedProcess C`. -/
theorem gluedFloorInvariant (hP2 : PooledBudget C) : Invariant (gluedProcess C) (AboveFloor C) :=
  fun s act _ hStep hFloor =>
    C.cancellative
      (C.scale.leTrans
        (C.scale.addLeAdd hFloor (hP2 s act hStep.1))
        (pooledLower C hStep))

/-- `H3` yields an offered move at every state above the pooled floor. -/
theorem canStepOfLocalStepsGlue (hP3 : LocalStepsGlue C) (s : JointS) (hs : AboveFloor C s) :
    CanStep (gluedProcess C) s :=
  match hP3.moves s hs with
  | ⟨σ, hσ, hAgree⟩ =>
    match hP3.merge s σ (fun k => (hσ k).1) hAgree with
    | ⟨act, hA, hRestr⟩ =>
      ⟨act, C.jointNext s act,
       ⟨hA, fun k =>
          hP3.atlasLocal k (C.frame s (σ k)) (C.frame s act)
            (fun cl hcl => (hRestr k cl hcl).symm) (hσ k).2⟩, rfl⟩

/-- **`macroProgressFromSites`:** under `SiteDrivenGlue`, at a state above the floor some move is
offered, the glued and the macro process can step, and every site can step. The patch moves given by
`localSteps` are assumed; what is proved is that they glue into one offered move. By
`localStepsIffProgressAt` that assumption is no weaker than the first conclusion. -/
theorem macroProgressFromSites (hGlue : SiteDrivenGlue C) (s : JointS) (hs : AboveFloor C s) :
    (∃ act, Offers C s act) ∧
    CanStep (gluedProcess C) s ∧
    CanStep (macroProcess C) (C.horizon s) ∧
    (∀ idx, idx ∈ C.sites → CanStep (C.units idx).proc (C.projSite idx s)) :=
  match hGlue.localSteps s hs with
  | ⟨σ, hσ, hAgree⟩ =>
    match hGlue.merge s σ (fun k => (hσ k).1) hAgree with
    | ⟨act, hSiteAll, hRestr⟩ =>
      have hAll : ∀ idx, idx ∈ C.sites → SiteRealizes C s act idx :=
        fun idx hMem =>
          match hGlue.sitesCovered idx hMem with
          | ⟨k, hk⟩ => hSiteAll k idx hMem hk
      have hOff : Offers C s act :=
        ⟨hGlue.allowedOfAllSites s act hAll,
         fun k =>
           hGlue.atlasLocal k (C.frame s (σ k)) (C.frame s act)
             (fun cl hcl => (hRestr k cl hcl).symm) (hσ k).2⟩
      ⟨⟨act, hOff⟩,
       ⟨act, C.jointNext s act, hOff, rfl⟩,
       ⟨act, C.horizon (C.jointNext s act), s, C.jointNext s act, rfl, ⟨hOff, rfl⟩, rfl⟩,
       fun idx hMem => ⟨C.localAct idx s act, C.projSite idx (C.jointNext s act), hAll idx hMem⟩⟩

/-- At each state `s`, under the first four fields of `SiteDrivenGlue`, the patch moves asked for by
its fifth field `localSteps` exist if and only if some move is offered at `s`. From left to right the
patch moves, which may differ, are glued into one. From right to left the offered move serves every
patch, and none of the four premises is used. -/
theorem localStepsIffProgressAt
    (hAtlas : AtlasLocal C.atlas)
    (hCovered : ∀ idx, idx ∈ C.sites → ∃ k, C.patchSites k idx)
    (hAllowed : ∀ s act, (∀ idx, idx ∈ C.sites → SiteRealizes C s act idx) → C.allowed s act)
    (hMerge : ∀ (s : JointS) (σ : Patch → Act),
      (∀ k idx, idx ∈ C.sites → C.patchSites k idx → SiteRealizes C s (σ k) idx) →
      (∀ k₁ k₂ cl, C.atlas.covers k₁ cl → C.atlas.covers k₂ cl →
        C.frame s (σ k₁) cl = C.frame s (σ k₂) cl) →
      ∃ act,
        (∀ k idx, idx ∈ C.sites → C.patchSites k idx → SiteRealizes C s act idx) ∧
        (∀ k cl, C.atlas.covers k cl → C.frame s act cl = C.frame s (σ k) cl))
    (s : JointS) :
    (∃ σ : Patch → Act,
      (∀ k, PatchStepAdmissible C k s (σ k)) ∧
      (∀ k₁ k₂ cl, C.atlas.covers k₁ cl → C.atlas.covers k₂ cl →
        C.frame s (σ k₁) cl = C.frame s (σ k₂) cl)) ↔
    ∃ act, Offers C s act :=
  ⟨fun ⟨σ, hσ, hAgree⟩ =>
     match hMerge s σ (fun k => (hσ k).1) hAgree with
     | ⟨act, hSiteAll, hRestr⟩ =>
       ⟨act,
        hAllowed s act (fun idx hMem =>
          match hCovered idx hMem with
          | ⟨k, hk⟩ => hSiteAll k idx hMem hk),
        fun k =>
          hAtlas k (C.frame s (σ k)) (C.frame s act)
            (fun cl hcl => (hRestr k cl hcl).symm) (hσ k).2⟩,
   fun ⟨act, hOff⟩ =>
     ⟨fun _ => act,
      fun k => ⟨fun idx hMem _ => C.siteStepConsistent idx hMem s act hOff.1, hOff.2 k⟩,
      fun _ _ _ _ _ => rfl⟩⟩

/-- `SiteDrivenGlue` implies `LocalStepsGlue`. -/
theorem SiteDrivenGlue.toLocalStepsGlue {C : FramedCoupling Idx MicroS MicroO JointS Act H
    Patch Claim AtlasVal R} (hGlue : SiteDrivenGlue C) : LocalStepsGlue C where
  atlasLocal := hGlue.atlasLocal
  merge := fun s σ hA hAgree =>
    match hGlue.merge s σ (fun k idx hMem _ => C.siteStepConsistent idx hMem s (σ k) (hA k)) hAgree with
    | ⟨act, hSiteAll, hRestr⟩ =>
      ⟨act,
       hGlue.allowedOfAllSites s act (fun idx hMem =>
         match hGlue.sitesCovered idx hMem with
         | ⟨k, hk⟩ => hSiteAll k idx hMem hk),
       hRestr⟩
  moves := fun s hs =>
    match (macroProgressFromSites C hGlue s hs).1 with
    | ⟨act, hOff⟩ => ⟨fun _ => act, fun k => ⟨hOff.1, hOff.2 k⟩, fun _ _ _ _ _ => rfl⟩

/-- **`composeScaleUnits`:** endomorphic composition operator returning a `ScaleUnit H Act H R`
with a genuine macro `OrderedScale R` ledger directly on horizon readings `H`.
No universe bump occurs: when `MicroS`, `MicroO`, `JointS`, `H` share universe `u`, input and
output live in the exact same type instantiation `ScaleUnit.{u, v, u, q}`. -/
def composeScaleUnits (hLed : MacroLedgerCoherence C) (g : H → Prop) : ScaleUnit H Act H R where
  proc := macroProcess C
  obs := id
  scale := C.scale
  stock := C.macroLedger.stock
  supply := C.macroLedger.supply
  draw := C.macroLedger.draw
  floor := C.macroLedger.floor
  guard := fun h => rawMacroAboveFloor C h ∧ g h
  guardFloor := fun _ h => h.1
  dissipativeUpper := fun hA act hB hStep =>
    match hStep with
    | ⟨s₁, s₂, h₁, hGlue, h₂⟩ =>
      have hUp := pooledUpper C hGlue
      have e₁ : C.macroLedger.stock hA = pooledStock C s₁ :=
        (congrArg C.macroLedger.stock h₁.symm).trans (hLed.stockEq s₁)
      have e₂ : C.macroLedger.stock hB = pooledStock C s₂ :=
        (congrArg C.macroLedger.stock h₂.symm).trans (hLed.stockEq s₂)
      have eD : C.macroLedger.draw hA act = pooledDraw C s₁ act :=
        (congrArg (fun x => C.macroLedger.draw x act) h₁.symm).trans (hLed.drawEq s₁ act hGlue.1)
      have eS : C.macroLedger.supply hA act = pooledSupply C s₁ act :=
        (congrArg (fun x => C.macroLedger.supply x act) h₁.symm).trans (hLed.supplyEq s₁ act hGlue.1)
      Eq.subst (motive := fun r =>
        C.scale.le (C.scale.add (C.macroLedger.stock hB) (C.macroLedger.draw hA act))
          (C.scale.add r (C.macroLedger.supply hA act)))
        e₁.symm
        (Eq.subst (motive := fun r =>
          C.scale.le (C.scale.add r (C.macroLedger.draw hA act))
            (C.scale.add (pooledStock C s₁) (C.macroLedger.supply hA act)))
          e₂.symm
          (Eq.subst (motive := fun r =>
            C.scale.le (C.scale.add (pooledStock C s₂) r)
              (C.scale.add (pooledStock C s₁) (C.macroLedger.supply hA act)))
            eD.symm
            (Eq.subst (motive := fun r =>
              C.scale.le (C.scale.add (pooledStock C s₂) (pooledDraw C s₁ act))
                (C.scale.add (pooledStock C s₁) r))
              eS.symm
              hUp)))

/-- **`composeScaleUnitsRetentive`:** `composeScaleUnits` preserves `ScaleUnit.Retentive`: the sites
are `Retentive` by `FramedCoupling.siteRetentive`, and so is the composite. Its output can therefore
be a site of another `FramedCoupling`, once that level's own coupling and ledger coherence are given. -/
theorem composeScaleUnitsRetentive (hLed : MacroLedgerCoherence C) (g : H → Prop) :
    (composeScaleUnits C hLed g).Retentive := by
  intro hA act hB hStep
  obtain ⟨s₁, s₂, h₁, hGlue, h₂⟩ := hStep
  have hLow := pooledLower C hGlue
  have e₁ : C.macroLedger.stock hA = pooledStock C s₁ :=
    (congrArg C.macroLedger.stock h₁.symm).trans (hLed.stockEq s₁)
  have e₂ : C.macroLedger.stock hB = pooledStock C s₂ :=
    (congrArg C.macroLedger.stock h₂.symm).trans (hLed.stockEq s₂)
  have eS : C.macroLedger.supply hA act = pooledSupply C s₁ act :=
    (congrArg (fun x => C.macroLedger.supply x act) h₁.symm).trans (hLed.supplyEq s₁ act hGlue.1)
  have eD : C.macroLedger.draw hA act = pooledDraw C s₁ act :=
    (congrArg (fun x => C.macroLedger.draw x act) h₁.symm).trans (hLed.drawEq s₁ act hGlue.1)
  exact Eq.subst (motive := fun r =>
    C.scale.le (C.scale.add r (C.macroLedger.supply hA act))
      (C.scale.add (C.macroLedger.stock hB) (C.macroLedger.draw hA act)))
    e₁.symm
    (Eq.subst (motive := fun r =>
      C.scale.le (C.scale.add (pooledStock C s₁) r)
        (C.scale.add (C.macroLedger.stock hB) (C.macroLedger.draw hA act)))
      eS.symm
      (Eq.subst (motive := fun r =>
        C.scale.le (C.scale.add (pooledStock C s₁) (pooledSupply C s₁ act))
          (C.scale.add r (C.macroLedger.draw hA act)))
        e₂.symm
        (Eq.subst (motive := fun r =>
          C.scale.le (C.scale.add (pooledStock C s₁) (pooledSupply C s₁ act))
            (C.scale.add (pooledStock C s₂) r))
          eD.symm
          hLow)))

/-- The `Unit.Triple` of `C` at a reading-level guard `g`. -/
def triple (g : H → Prop) : Triple JointS Act H :=
  ⟨gluedProcess C, C.horizon, fun s => AboveFloor C s ∧ g (C.horizon s)⟩

/-- End-to-end equivalence predicate tested by the 4 sharpness countermodels. -/
def MacroKernelIff (g : H → Prop) (s : JointS) : Prop :=
  ViabilityKernel (macroProcess C)
      (fun h => (rawMacroAboveFloor C h ∧ g h) ∧ CanStep (macroProcess C) h) (C.horizon s) ↔
    AboveFloor C s ∧ ViabilityKernel (gluedProcess C) (fun x => g (C.horizon x)) s

/-- Minimal-hypothesis version of the macro kernel theorem (only `stockEq` and `floorEq` from
`MacroLedgerCoherence` are needed for the iff itself; `supplyEq` and `drawEq` are used by
`composeScaleUnits` and `composeScaleUnitsRetentive`). -/
theorem rawMacroKernelIff
    (hP1 : ExactHorizon C) (hP2 : PooledBudget C) (hP3 : LocalStepsGlue C)
    (hStock : ∀ s, C.macroLedger.stock (C.horizon s) = pooledStock C s)
    (hFloor : C.macroLedger.floor = pooledFloor C)
    (g : H → Prop) (s : JointS) : MacroKernelIff C g s :=
  have hL : FiberLift (gluedProcess C) C.horizon := (exactHorizonIffFiberLift C).mp hP1
  have hRead : ∀ x, rawMacroAboveFloor C (C.horizon x) ↔ AboveFloor C x :=
    aboveFloorIffMacroOfLedger C hStock hFloor
  have h1 := (liveKernelIffObserved hL (fun h => rawMacroAboveFloor C h ∧ g h) s).symm
  have h2 :
      ViabilityKernel (gluedProcess C)
        (fun x => (rawMacroAboveFloor C (C.horizon x) ∧ g (C.horizon x)) ∧
          CanStep (gluedProcess C) x) s ↔
      ViabilityKernel (gluedProcess C)
        (fun x => (AboveFloor C x ∧ g (C.horizon x)) ∧ CanStep (gluedProcess C) x) s :=
    ⟨ViabilityKernel.mono (fun x hx => ⟨⟨(hRead x).mp hx.1.1, hx.1.2⟩, hx.2⟩),
     ViabilityKernel.mono (fun x hx => ⟨⟨(hRead x).mpr hx.1.1, hx.1.2⟩, hx.2⟩)⟩
  have h3 := floorLiveKernelIff (gluedFloorInvariant C hP2) (canStepOfLocalStepsGlue C hP3)
    (fun x => g (C.horizon x)) s
  h1.trans (h2.trans h3)

/-- **`macroScaleUnitKernelIff`:** under `ExactHorizon`, `PooledBudget`, `LocalStepsGlue`, and
`MacroLedgerCoherence`, viability of `(composeScaleUnits C hLed g)` at `C.horizon s` matches
micro joint viability at `s` exactly. -/
theorem macroScaleUnitKernelIff
    (hP1 : ExactHorizon C) (hP2 : PooledBudget C) (hP3 : LocalStepsGlue C)
    (hLed : MacroLedgerCoherence C) (g : H → Prop) (s : JointS) :
    ViabilityKernel (composeScaleUnits C hLed g).proc
        (fun h => (composeScaleUnits C hLed g).guard h ∧
          CanStep (composeScaleUnits C hLed g).proc h)
        (C.horizon s) ↔
      AboveFloor C s ∧ ViabilityKernel (gluedProcess C) (fun x => g (C.horizon x)) s :=
  rawMacroKernelIff C hP1 hP2 hP3 hLed.stockEq hLed.floorEq g s

/-- Corollary of `macroScaleUnitKernelIff` with H3 supplied by `SiteDrivenGlue`. -/
theorem macroScaleUnitKernelIffOfSites
    (hP1 : ExactHorizon C) (hP2 : PooledBudget C) (hGlue : SiteDrivenGlue C)
    (hLed : MacroLedgerCoherence C) (g : H → Prop) (s : JointS) :
    ViabilityKernel (composeScaleUnits C hLed g).proc
        (fun h => (composeScaleUnits C hLed g).guard h ∧
          CanStep (composeScaleUnits C hLed g).proc h)
        (C.horizon s) ↔
      AboveFloor C s ∧ ViabilityKernel (gluedProcess C) (fun x => g (C.horizon x)) s :=
  macroScaleUnitKernelIff C hP1 hP2 hGlue.toLocalStepsGlue hLed g s

/-- **`macroScaleUnitBodyIff`:** under `ExactHorizon`, `PooledBudget`, `LocalStepsGlue`, and
`MacroLedgerCoherence`, `(triple C g)` is `AsWhole` and its `Unit.Triple.body` matches both micro
joint viability and the live viability kernel of `composeScaleUnits C hLed g`. -/
theorem macroScaleUnitBodyIff
    (hP1 : ExactHorizon C) (hP2 : PooledBudget C) (hP3 : LocalStepsGlue C)
    (hLed : MacroLedgerCoherence C) (g : H → Prop) (s : JointS) :
    (triple C g).AsWhole ∧
    ((triple C g).body s ↔
      AboveFloor C s ∧ ViabilityKernel (gluedProcess C) (fun x => g (C.horizon x)) s) ∧
    ((triple C g).body s ↔
      ViabilityKernel (composeScaleUnits C hLed g).proc
        (fun h => (composeScaleUnits C hLed g).guard h ∧
          CanStep (composeScaleUnits C hLed g).proc h)
        (C.horizon s)) :=
  have hL : FiberLift (gluedProcess C) C.horizon := (exactHorizonIffFiberLift C).mp hP1
  have hRead : ∀ x, rawMacroAboveFloor C (C.horizon x) ↔ AboveFloor C x :=
    aboveFloorIffMacroOfLedger C hLed.stockEq hLed.floorEq
  have hFloorConst : ∀ x y, C.horizon x = C.horizon y → AboveFloor C x → AboveFloor C y :=
    fun x y hEq hx => (hRead y).mp (Eq.subst (motive := rawMacroAboveFloor C) hEq ((hRead x).mpr hx))
  have hBody :
      (triple C g).body s ↔
        AboveFloor C s ∧ ViabilityKernel (gluedProcess C) (fun x => g (C.horizon x)) s :=
    (kernelIffJointOfFiberLift hL
      (G := fun x => (AboveFloor C x ∧ g (C.horizon x)) ∧ CanStep (gluedProcess C) x)
      (fun x hx y hEq =>
        ⟨⟨hFloorConst x y hEq hx.1.1, Eq.subst (motive := g) hEq hx.1.2⟩,
         canStepClosedOfFiberLift hL x hx.2 y hEq⟩) s).symm.trans
      (floorLiveKernelIff (gluedFloorInvariant C hP2) (canStepOfLocalStepsGlue C hP3)
        (fun x => g (C.horizon x)) s)
  ⟨hL, hBody, hBody.trans (macroScaleUnitKernelIff C hP1 hP2 hP3 hLed g s).symm⟩

end Coupling

/-- `Tower n U`: `U` is built by `n` nested applications of `composeScaleUnits`, starting from
`Retentive` units, each over at least one site. Every level supplies its own `FramedCoupling` and its own `MacroLedgerCoherence`;
neither is inherited from the level below. Index types of the couplings are kept in `Type`. -/
inductive Tower {S : Type u} {A : Type v} {R : Type q} : Nat → ScaleUnit S A S R → Prop where
  | base (U : ScaleUnit S A S R) (hRet : U.Retentive) : Tower 0 U
  | up {n : Nat} {Idx Patch Claim AtlasVal : Type} {JointS : Type u}
      (C : FramedCoupling Idx S S JointS A S Patch Claim AtlasVal R)
      (hLed : MacroLedgerCoherence C) (g : S → Prop) (hNonempty : ∃ idx, idx ∈ C.sites)
      (hSites : ∀ idx, idx ∈ C.sites → Tower n (C.units idx)) :
      Tower (n + 1) (composeScaleUnits C hLed g)

/-- A tower of any finite depth ends in a `Retentive` unit. One application of
`composeScaleUnitsRetentive` is enough, because each `FramedCoupling` already requires its sites to
be `Retentive`. Nothing is said about `ExactHorizon`, `PooledBudget`, H3 or the kernel equivalence,
which are not carried from one level to the next. -/
theorem towerRetentive {S : Type u} {A : Type v} {R : Type q} :
    ∀ {n : Nat} {U : ScaleUnit S A S R}, Tower n U → U.Retentive
  | _, _, .base _ hRet => hRet
  | _, _, .up C hLed g _ _ => composeScaleUnitsRetentive C hLed g

/-- Canonical embedding of `MacroUnit.FramedWeb` into `FramedCoupling` (single patch covering all
sites, parameterized by a reading-level `MacroLedger`). Setting `allowed s act := W.allowed s act ∧
GlobalSection W.atlas` requires no extra premise for `siteStepConsistent` and preserves `Offers`
verbatim (`framedWebToCouplingOffersIff`). -/
def framedWebToCoupling
    {Idx : Type i} {MicroS MicroO JointS MacroO : Type u}
    {Act : Type v} {Ch CV : Type c} {Patch : Type i} {Claim : Type u} {AtlasVal : Type v}
    {R : Type q}
    (W : FramedWeb Idx MicroS MicroO JointS MacroO Act Ch CV Patch Claim AtlasVal R)
    (led : MacroLedger MacroO Act R) :
    FramedCoupling Idx MicroS MicroO JointS Act MacroO Patch Claim AtlasVal R where
  sites := W.sites
  scale := W.scale
  interchange := W.interchange
  cancellative := W.cancellative
  units := fun idx => ziToScaleUnit (W.microUnits idx)
  projSite := W.projSite
  localAct := W.localAct
  scaleSync := W.scaleSync
  siteRetentive := W.siteRetentive
  jointNext := W.jointNext
  allowed := fun s act => W.allowed s act ∧ GlobalSection W.atlas
  horizon := W.macroHorizon
  atlas := W.atlas
  patchSites := fun _ _ => True
  frame := W.frame
  macroLedger := led
  siteStepConsistent := fun idx hMem s act hAllow =>
    W.siteStepConsistent idx hMem s act hAllow.1 hAllow.2

/-- `framedWebToCoupling` preserves `Offers` (hence `gluedProcess` and `macroProcess`) verbatim. -/
theorem framedWebToCouplingOffersIff
    {Idx : Type i} {MicroS MicroO JointS MacroO : Type u}
    {Act : Type v} {Ch CV : Type c} {Patch : Type i} {Claim : Type u} {AtlasVal : Type v}
    {R : Type q}
    (W : FramedWeb Idx MicroS MicroO JointS MacroO Act Ch CV Patch Claim AtlasVal R)
    (led : MacroLedger MacroO Act R) (s : JointS) (act : Act) :
    Offers (framedWebToCoupling W led) s act ↔ MacroUnit.Offers W s act :=
  ⟨fun ⟨⟨hA, _⟩, hAdm⟩ => ⟨hA, hAdm⟩,
   fun ⟨hA, hAdm⟩ => ⟨⟨hA, ⟨W.frame s act, hAdm⟩⟩, hAdm⟩⟩

/-! ## 3. Three-Level Nested Scale Closure (Micro → Meso → Macro) -/

/-- Token store action alphabet shared across all three scales (Micro, Meso, Macro). -/
inductive TokenAct where
  | give
  | take
  | hold

/-- Exact `Nat` step relation for an open token store: `give` decrements, `take` increments,
and `hold` preserves (allowing a passive partner to idle while the active partner gives or takes). -/
def idleTokenStep (m : Nat) (act : TokenAct) (m' : Nat) : Prop :=
  match act with
  | .give => m' + 1 = m
  | .take => m' = m + 1
  | .hold => m' = m

/-- Supply of a token store under `TokenAct`. -/
def tokenActSupply : TokenAct → Nat
  | .give => 0
  | .take => 1
  | .hold => 1

/-- Draw of a token store under `TokenAct`. -/
def tokenActDraw : TokenAct → Nat
  | .give => 1
  | .take => 0
  | .hold => 1

/-- Level-0 open micro token store (`ScaleUnit Nat TokenAct Nat Nat`, floor `1`). -/
def openMicroUnit : ScaleUnit Nat TokenAct Nat Nat where
  proc := ⟨idleTokenStep⟩
  obs := id
  scale := natOrderedScale
  stock := id
  supply := fun _ act => tokenActSupply act
  draw := fun _ act => tokenActDraw act
  floor := 1
  guard := fun m => 1 ≤ m
  guardFloor := fun _ h => h
  dissipativeUpper := fun _ act _ h =>
    match act, h with
    | .give, h => Nat.le_of_eq h
    | .take, h => Nat.le_of_eq h
    | .hold, h => Nat.le_of_eq (congrArg (· + 1) h)

/-- `openMicroUnit` is `Retentive`. -/
theorem openMicroRetentive : openMicroUnit.Retentive :=
  fun _ act _ h =>
    match act, h with
    | .give, h => Nat.le_of_eq h.symm
    | .take, h => Nat.le_of_eq h.symm
    | .hold, h => Nat.le_of_eq (congrArg (· + 1) h.symm)

/-- If `give` always takes one token away, every store can be run down to `0`. -/
private theorem reachZeroOfGive {P : Process Nat TokenAct} (hGive : ∀ m, P.step (m + 1) .give m) :
    ∀ m, Reach P m 0
  | 0 => Reach.refl P 0
  | m + 1 => Reach.trans (Reach.ofStep (hGive m)) (reachZeroOfGive hGive m)

/-- `openMicroUnit`, taken alone, has an empty viability kernel: `give` can always drain it. -/
theorem microKernelEmpty (m : Nat) :
    ¬ ViabilityKernel openMicroUnit.proc openMicroUnit.guard m :=
  fun hK => Nat.not_succ_le_zero 0 (hK 0 (reachZeroOfGive (fun _ => rfl) m))

/-- Left store gives iff it is nonempty. -/
def pairLeftGives : Nat × Nat → Bool
  | (0, _) => false
  | (_ + 1, _) => true

/-- Joint next state of a two-store pair under `TokenAct`:
- `give`: decrements left if nonempty, else right (net total `-1`).
- `take`: increments left (net total `+1`).
- `hold`: transfers one token from the nonempty side to the other (net total unchanged). -/
def pairNext (s : Nat × Nat) (act : TokenAct) : Nat × Nat :=
  match act with
  | .give =>
    match s with
    | (0, 0) => (0, 0)
    | (0, m + 1) => (0, m)
    | (k + 1, m) => (k, m)
  | .take => (s.1 + 1, s.2)
  | .hold =>
    match s with
    | (0, 0) => (0, 0)
    | (0, m + 1) => (1, m)
    | (k + 1, m) => (k, m + 1)

/-- Projection to left (`false`) or right (`true`) store. -/
def pairProj (idx : Bool) (s : Nat × Nat) : Nat :=
  match idx with
  | false => s.1
  | true => s.2

/-- Local action sent to each store in a two-store pair under `TokenAct`. -/
def pairLocalAct (idx : Bool) (s : Nat × Nat) (act : TokenAct) : TokenAct :=
  match act, idx with
  | .give, false => match pairLeftGives s with | true => .give | false => .hold
  | .give, true  => match pairLeftGives s with | true => .hold | false => .give
  | .take, false => .take
  | .take, true  => .hold
  | .hold, false => match pairLeftGives s with | true => .give | false => .take
  | .hold, true  => match pairLeftGives s with | true => .take | false => .give

/-- A pair allows `give` and `hold` iff total ≥ 1, and always allows `take`. -/
def pairAllowed (s : Nat × Nat) (act : TokenAct) : Prop :=
  match act with
  | .give => 1 ≤ s.1 + s.2
  | .take => True
  | .hold => 1 ≤ s.1 + s.2

/-- Every allowed joint action is realized by both stores' own `openMicroUnit.proc.step`. -/
theorem pairSiteStep : ∀ (idx : Bool) (s : Nat × Nat) (act : TokenAct), pairAllowed s act →
    openMicroUnit.proc.step (pairProj idx s) (pairLocalAct idx s act) (pairProj idx (pairNext s act))
  | _, (0, 0), .give, h => absurd h (Nat.not_succ_le_zero 0)
  | false, (0, _ + 1), .give, _ => rfl
  | true, (0, _ + 1), .give, _ => rfl
  | false, (_ + 1, _), .give, _ => rfl
  | true, (_ + 1, _), .give, _ => rfl
  | false, (_, _), .take, _ => rfl
  | true, (_, _), .take, _ => rfl
  | _, (0, 0), .hold, h => absurd h (Nat.not_succ_le_zero 0)
  | false, (0, _ + 1), .hold, _ => rfl
  | true, (0, _ + 1), .hold, _ => rfl
  | false, (_ + 1, _), .hold, _ => rfl
  | true, (_ + 1, _), .hold, _ => rfl

/-- Open-link atlas forbidding simultaneous `(give, give)` across the two port ends. -/
def openPairAtlas : HorizonAtlas Unit Bool TokenAct where
  covers _ _ := True
  admissible _ sec := ¬ (sec false = .give ∧ sec true = .give)

/-- Zero-axiom `TokenAct` distinctness helpers. -/
private def tokenActIsGive : TokenAct → Bool
  | .give => true
  | .take => false
  | .hold => false

private def tokenActIsTake : TokenAct → Bool
  | .give => false
  | .take => true
  | .hold => false

private theorem pairNextSum : ∀ (s : Nat × Nat) (act : TokenAct),
    match act with
    | .give => 1 ≤ s.1 + s.2 → (pairNext s .give).1 + (pairNext s .give).2 + 1 = s.1 + s.2
    | .take => (pairNext s .take).1 + (pairNext s .take).2 = s.1 + s.2 + 1
    | .hold => (pairNext s .hold).1 + (pairNext s .hold).2 = s.1 + s.2
  | (0, 0), .give => fun h => absurd h (Nat.not_succ_le_zero 0)
  | (0, _ + 1), .give => fun _ => rfl
  | (k + 1, m), .give => fun _ => (Nat.succ_add k m).symm
  | (k, m), .take => Nat.succ_add k m
  | (0, 0), .hold => rfl
  | (0, m + 1), .hold => (Nat.add_comm 1 m).trans (Nat.zero_add (m + 1)).symm
  | (k + 1, m), .hold => (Nat.succ_add k m).symm

/-- Exact pooled supply of a two-store pair (includes the idling partner's neutral `1`). -/
def pairMacroSupply : TokenAct → Nat
  | .give => 1
  | .take => 2
  | .hold => 1

/-- Exact pooled draw of a two-store pair (includes the idling partner's neutral `1`). -/
def pairMacroDraw : TokenAct → Nat
  | .give => 2
  | .take => 1
  | .hold => 1

/-- **Level-0 → Level-1 coupling (`microCouplingExact`):** two `openMicroUnit` stores whose
horizon is their sum (`lossy`), with pooled floor `2` and exact pooled macro ledger. -/
def microCouplingExact :
    FramedCoupling Bool Nat Nat (Nat × Nat) TokenAct Nat Unit Bool TokenAct Nat where
  sites := [false, true]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  units := fun _ => openMicroUnit
  projSite := pairProj
  localAct := pairLocalAct
  scaleSync := fun _ => rfl
  siteRetentive := fun _ _ => openMicroRetentive
  jointNext := pairNext
  allowed := pairAllowed
  horizon := fun s => s.1 + s.2
  atlas := openPairAtlas
  patchSites := fun _ _ => True
  frame := fun s act idx => pairLocalAct idx s act
  macroLedger := ⟨id, fun _ act => pairMacroSupply act, fun _ act => pairMacroDraw act, 2⟩
  siteStepConsistent := fun idx _ => pairSiteStep idx

/-- `microCouplingExact` satisfies `MacroLedgerCoherence`. -/
theorem microLedgerCoherent : MacroLedgerCoherence microCouplingExact where
  stockEq := fun _ => rfl
  supplyEq := fun s act _ =>
    match act, s with
    | .give, (0, _) => rfl
    | .give, (_ + 1, _) => rfl
    | .take, (_, _) => rfl
    | .hold, (0, _) => rfl
    | .hold, (_ + 1, _) => rfl
  drawEq := fun s act _ =>
    match act, s with
    | .give, (0, _) => rfl
    | .give, (_ + 1, _) => rfl
    | .take, (_, _) => rfl
    | .hold, (0, _) => rfl
    | .hold, (_ + 1, _) => rfl
  floorEq := rfl

/-- **Meso unit (`mesoUnit`):** output of the FIRST application of `composeScaleUnits`, in the
EXACT same type `ScaleUnit Nat TokenAct Nat Nat` as `openMicroUnit`! -/
def mesoUnit : ScaleUnit Nat TokenAct Nat Nat :=
  composeScaleUnits microCouplingExact microLedgerCoherent (fun h => 2 ≤ h)

/-- `mesoUnit` is automatically `Retentive`, via `composeScaleUnitsRetentive`. -/
theorem mesoUnitRetentive : mesoUnit.Retentive :=
  composeScaleUnitsRetentive microCouplingExact microLedgerCoherent (fun h => 2 ≤ h)

/-- Every `TokenAct` is admitted by `openPairAtlas` on `microCouplingExact`. -/
private theorem microOffersIff (s : Nat × Nat) (act : TokenAct) :
    Offers microCouplingExact s act ↔ pairAllowed s act :=
  ⟨fun h => h.1,
   fun hA => ⟨hA, fun _ ⟨hL, hR⟩ =>
     match act, s, hL, hR with
     | .give, (0, _), hL, _ => Bool.noConfusion (congrArg tokenActIsGive hL)
     | .give, (_ + 1, _), _, hR => Bool.noConfusion (congrArg tokenActIsGive hR)
     | .take, (_, _), hL, _ => Bool.noConfusion (congrArg tokenActIsGive hL)
     | .hold, (0, _), hL, _ => Bool.noConfusion (congrArg tokenActIsGive hL)
     | .hold, (_ + 1, _), _, hR => Bool.noConfusion (congrArg tokenActIsGive hR)⟩⟩

/-- H2 fails at Micro → Meso: from `(1, 0)`, `give` is offered with pooled draw `2` against pooled
supply `1`. So `macroScaleUnitKernelIff` and `macroScaleUnitBodyIff` do not apply to
`microCouplingExact`. -/
theorem microPooledBudgetFails : ¬ PooledBudget microCouplingExact :=
  fun hP2 =>
    Nat.not_succ_le_self 1 (hP2 (1, 0) .give ((microOffersIff (1, 0) .give).mpr (Nat.le_refl 1)))

/-- Closed-link atlas for Level 1 → Level 2: forbids uncompensated net `give`/`take`, allowing
ONLY balanced inter-meso exchange (`(give, take)` or `(take, give)`). -/
def closedExchangeAtlas : HorizonAtlas Unit Bool TokenAct where
  covers _ _ := True
  admissible _ sec := (sec false = .give ∧ sec true = .take) ∨ (sec false = .take ∧ sec true = .give)

/-- At Level 2 (`mesoCoupling`), `allowed` is defined strictly as simultaneous realization by
both meso units' own `mesoUnit.proc.step` relations! -/
def mesoAllowed (s : Nat × Nat) (act : TokenAct) : Prop :=
  ∀ idx, idx ∈ [false, true] →
    mesoUnit.proc.step (pairProj idx s) (pairLocalAct idx s act) (pairProj idx (pairNext s act))

/-- **Level-1 → Level-2 coupling (`mesoCoupling`):** couples two copies of **`mesoUnit`**
(each of type `ScaleUnit Nat TokenAct Nat Nat`, floor `2`), with horizon their grand sum
(lossy!), pooled floor `4`, and `closedExchangeAtlas`. -/
def mesoCoupling :
    FramedCoupling Bool Nat Nat (Nat × Nat) TokenAct Nat Unit Bool TokenAct Nat where
  sites := [false, true]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  units := fun _ => mesoUnit
  projSite := pairProj
  localAct := pairLocalAct
  scaleSync := fun _ => rfl
  siteRetentive := fun _ _ => mesoUnitRetentive
  jointNext := pairNext
  allowed := mesoAllowed
  horizon := fun s => s.1 + s.2
  atlas := closedExchangeAtlas
  patchSites := fun _ _ => True
  frame := fun s act idx => pairLocalAct idx s act
  macroLedger := ⟨id, fun _ _ => 3, fun _ _ => 3, 4⟩
  siteStepConsistent := fun idx hMem _ _ hAllow => hAllow idx hMem

/-- Concrete witness that `mesoUnit.proc.step m give (m - 1)` holds for `1 ≤ m`. -/
theorem mesoStepGive {m : Nat} (hm : 1 ≤ m) : mesoUnit.proc.step m .give (m - 1) :=
  ⟨(m, 0), (m - 1, 0), Nat.add_zero m,
   ⟨(microOffersIff (m, 0) .give).mpr (Eq.subst (motive := fun n => 1 ≤ n) (Nat.add_zero m).symm hm),
    match m, hm with
    | 0, hm => absurd hm (Nat.not_succ_le_zero 0)
    | _ + 1, _ => rfl⟩,
   Nat.add_zero (m - 1)⟩

/-- Concrete witness that `mesoUnit.proc.step m take (m + 1)` holds for every `m`. -/
theorem mesoStepTake (m : Nat) : mesoUnit.proc.step m .take (m + 1) :=
  ⟨(m, 0), (m + 1, 0), Nat.add_zero m,
   ⟨(microOffersIff (m, 0) .take).mpr trivial, rfl⟩,
   Nat.add_zero (m + 1)⟩

/-- `mesoUnit`, taken alone, has an empty viability kernel: `give` can always drain it. -/
theorem mesoKernelEmpty (m : Nat) : ¬ ViabilityKernel mesoUnit.proc mesoUnit.guard m :=
  fun hK =>
    Nat.not_succ_le_zero 1
      (hK 0 (reachZeroOfGive (fun n => mesoStepGive (Nat.succ_le_succ (Nat.zero_le n))) m)).2

/-- On `mesoCoupling`, a move is offered iff it is `hold` and the grand total is at least `1`. -/
theorem mesoOffersIff (s : Nat × Nat) (act : TokenAct) :
    Offers mesoCoupling s act ↔ act = .hold ∧ 1 ≤ s.1 + s.2 := by
  constructor
  · intro ⟨hAllow, hAdm⟩
    match act with
    | .hold =>
      have hStep := hAllow true (List.Mem.tail _ (List.Mem.head _))
      match s, hStep with
      | (0, 0), ⟨s₁, _, hq, hGl, _⟩ =>
        have h1 : 1 ≤ s₁.1 + s₁.2 := (microOffersIff s₁ .give).mp hGl.1
        exact absurd (Eq.subst (motive := fun n => 1 ≤ n) hq h1) (Nat.not_succ_le_zero 0)
      | (0, m + 1), _ => exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le (0 + m))⟩
      | (k + 1, m), _ =>
        exact ⟨rfl, Eq.subst (motive := fun n => 1 ≤ n) (Nat.succ_add k m).symm
          (Nat.succ_le_succ (Nat.zero_le (k + m)))⟩
    | .give =>
      match s, hAdm () with
      | (0, _), Or.inl ⟨hL, _⟩ => exact Bool.noConfusion (congrArg tokenActIsGive hL)
      | (0, _), Or.inr ⟨hL, _⟩ => exact Bool.noConfusion (congrArg tokenActIsTake hL)
      | (_ + 1, _), Or.inl ⟨_, hR⟩ => exact Bool.noConfusion (congrArg tokenActIsTake hR)
      | (_ + 1, _), Or.inr ⟨_, hR⟩ => exact Bool.noConfusion (congrArg tokenActIsGive hR)
    | .take =>
      match s, hAdm () with
      | (_, _), Or.inl ⟨_, hR⟩ => exact Bool.noConfusion (congrArg tokenActIsTake hR)
      | (_, _), Or.inr ⟨_, hR⟩ => exact Bool.noConfusion (congrArg tokenActIsGive hR)
  · rintro ⟨rfl, hPos⟩
    match s, hPos with
    | (0, 0), hPos => exact absurd hPos (Nat.not_succ_le_zero 0)
    | (0, m + 1), _ =>
      refine ⟨?_, fun _ => Or.inr ⟨rfl, rfl⟩⟩
      intro idx _
      match idx with
      | false => exact mesoStepTake 0
      | true => exact mesoStepGive (Nat.succ_le_succ (Nat.zero_le m))
    | (k + 1, m), _ =>
      refine ⟨?_, fun _ => Or.inl ⟨rfl, rfl⟩⟩
      intro idx _
      match idx with
      | false => exact mesoStepGive (Nat.succ_le_succ (Nat.zero_le k))
      | true => exact mesoStepTake m

/-- `mesoCoupling` satisfies H1 (`ExactHorizon`). -/
theorem mesoExactHorizon : ExactHorizon mesoCoupling where
  offer := fun x y hEq act h =>
    match (mesoOffersIff x act).mp h with
    | ⟨ha, hx⟩ =>
      (mesoOffersIff y act).mpr ⟨ha, Eq.subst (motive := fun n => 1 ≤ n) hEq hx⟩
  next := fun x y hEq act h =>
    match act, (mesoOffersIff x act).mp h with
    | _, ⟨rfl, _⟩ => (pairNextSum x .hold).trans (hEq.trans (pairNextSum y .hold).symm)

/-- `mesoCoupling` satisfies H2 (`PooledBudget`): pooled draw `3 ≤ 3` pooled supply. -/
theorem mesoPooledBudget : PooledBudget mesoCoupling :=
  fun s act h =>
    match act, (mesoOffersIff s act).mp h with
    | _, ⟨rfl, _⟩ =>
      match s with
      | (0, _) => Nat.le_refl 3
      | (_ + 1, _) => Nat.le_refl 3

/-- `mesoCoupling` satisfies H3-Site (`SiteDrivenGlue`). `allowed` is by definition realization by
both sites (`mesoAllowed`). The field `localSteps` is filled from progress already known through
`mesoOffersIff`: `hold` is offered, and it is used for the one patch. -/
theorem mesoSiteDrivenGlue : SiteDrivenGlue mesoCoupling where
  atlasLocal := fun _ _ _ hSame hAdm =>
    match hAdm with
    | Or.inl ⟨hL, hR⟩ => Or.inl ⟨(hSame false trivial).symm.trans hL, (hSame true trivial).symm.trans hR⟩
    | Or.inr ⟨hL, hR⟩ => Or.inr ⟨(hSame false trivial).symm.trans hL, (hSame true trivial).symm.trans hR⟩
  sitesCovered := fun _ _ => ⟨(), trivial⟩
  allowedOfAllSites := fun _ _ hAll => hAll
  merge := fun _ σ hSites _ => ⟨σ (), fun _ => hSites (), fun _ _ _ => rfl⟩
  localSteps := fun s hs =>
    have hOff : Offers mesoCoupling s .hold :=
      (mesoOffersIff s .hold).mpr ⟨rfl, Nat.le_trans (by exact Nat.succ_le_succ (Nat.zero_le 3)) hs⟩
    ⟨fun _ => .hold, fun k => ⟨fun idx hMem _ => hOff.1 idx hMem, hOff.2 k⟩, fun _ _ _ _ _ => rfl⟩

/-- `mesoCoupling` satisfies H4 (`MacroLedgerCoherence`). -/
theorem mesoLedgerCoherent : MacroLedgerCoherence mesoCoupling where
  stockEq := fun _ => rfl
  supplyEq := fun s act h =>
    match act, (mesoOffersIff s act).mp h with
    | _, ⟨rfl, _⟩ =>
      match s with
      | (0, _) => rfl
      | (_ + 1, _) => rfl
  drawEq := fun s act h =>
    match act, (mesoOffersIff s act).mp h with
    | _, ⟨rfl, _⟩ =>
      match s with
      | (0, _) => rfl
      | (_ + 1, _) => rfl
  floorEq := rfl

/-- **Macro unit (`macroUnit`):** output of the SECOND application of the **EXACT same**
`composeScaleUnits` operator, with non-constant guard `fun h => 5 ≤ h` (strictly above floor `4`). -/
def macroUnit : ScaleUnit Nat TokenAct Nat Nat :=
  composeScaleUnits mesoCoupling mesoLedgerCoherent (fun h => 5 ≤ h)

/-- `macroUnit` is automatically `Retentive`, via `composeScaleUnitsRetentive`. -/
theorem macroUnitRetentive : macroUnit.Retentive :=
  composeScaleUnitsRetentive mesoCoupling mesoLedgerCoherent (fun h => 5 ≤ h)

/-- The steps of `macroUnit` are exactly the `hold` self-loops on positive readings. The joint
process below it does move: `hold` passes a token between the two hubs, which the total forgets. -/
theorem macroStepIff (h h' : Nat) (act : TokenAct) :
    macroUnit.proc.step h act h' ↔ act = .hold ∧ 1 ≤ h ∧ h' = h :=
  ⟨fun ⟨s, _, hs, ⟨hOff, ht⟩, hq⟩ =>
     match act, (mesoOffersIff s act).mp hOff with
     | _, ⟨rfl, hPos⟩ =>
       ⟨rfl, Eq.subst (motive := fun n => 1 ≤ n) hs hPos,
        hq.symm.trans ((congrArg mesoCoupling.horizon ht).trans ((pairNextSum s .hold).trans hs))⟩,
   fun hStep =>
     match act, h', hStep with
     | _, _, ⟨rfl, hPos, rfl⟩ =>
       ⟨(0, h), pairNext (0, h) .hold, Nat.zero_add h,
        ⟨(mesoOffersIff (0, h) .hold).mpr
          ⟨rfl, Eq.subst (motive := fun n => 1 ≤ n) (Nat.zero_add h).symm hPos⟩, rfl⟩,
        (pairNextSum (0, h) .hold).trans (Nat.zero_add h)⟩⟩

/-- **`threeLevelNestedScaleClosure`:** concrete, lossy 3-level recursive closure
(Micro → Meso → Macro) applying the **EXACT same `composeScaleUnits` operator twice**:
1. Lossy observations at BOTH transitions:
   - Micro → Meso: `(2, 1)` and `(1, 2)` both map to `3`;
   - Meso → Macro: `(3, 2)` and `(2, 3)` both map to `5`.
2. Non-constant guards at both levels (`mesoUnit.guard`: `2` vs `1`; `macroUnit.guard`: `5` vs `4`).
3. `Unit.Triple.body` of `mesoCoupling` holds at `(2, 3)` and the live viability kernel of
   `macroUnit` at its reading `5`, matched by `macroScaleUnitBodyIff`.
4. One `hold` move at each transition where a site's budget fails and the pool stays at its floor:
   - Micro → Meso: `(1, 1) —hold→ (0, 2)` drops micro 0 below its floor `1` and has individual
     draw `1 > 0` supply, while pooled stock is `2 ≥ 2`;
   - Meso → Macro: `(2, 2) —hold→ (1, 3)` drops meso 0 below its floor `2` and has individual
     draw `2 > 1` supply, while pooled stock is `4 ≥ 4`.
   At Micro → Meso this holds at the displayed move only: `PooledBudget microCouplingExact` is false
   (`microPooledBudgetFails`; `give` draws `2` against supply `1`). At Meso → Macro `PooledBudget`
   holds at every offered move (`mesoPooledBudget`).
5. The macro process can step at reading `5`, by `macroProgressFromSites` and `mesoSiteDrivenGlue`.
6. Both `mesoUnit` and `macroUnit` are `Retentive` `ScaleUnit Nat TokenAct Nat Nat` objects.

Scope: the kernel equivalence is instantiated only at Meso → Macro. At the top level only `hold` is
offered, so `macroUnit` is a self-loop on each positive reading (`macroStepIff`). `openMicroUnit` and
`mesoUnit`, taken alone, have empty viability kernels because `give` can always drain them
(`microKernelEmpty`, `mesoKernelEmpty`). The inhabited kernel is that of the closed top level only.
The joint states at the top are pairs of meso readings, not four-tuples of micro stores. -/
theorem threeLevelNestedScaleClosure :
    -- (1) Lossy observations at both transitions
    (microCouplingExact.horizon (2, 1) = microCouplingExact.horizon (1, 2) ∧
      ((2, 1) : Nat × Nat) ≠ (1, 2)) ∧
    (mesoCoupling.horizon (3, 2) = mesoCoupling.horizon (2, 3) ∧
      ((3, 2) : Nat × Nat) ≠ (2, 3)) ∧
    -- (2) Non-constant guards at both meso and macro levels
    (mesoUnit.guard 2 ∧ ¬ mesoUnit.guard 1) ∧
    (macroUnit.guard 5 ∧ ¬ macroUnit.guard 4) ∧
    -- (3) Inhabited body and viable kernel, matched end-to-end
    ((triple mesoCoupling (fun h => 5 ≤ h)).AsWhole ∧
      (triple mesoCoupling (fun h => 5 ≤ h)).body (2, 3) ∧
      ViabilityKernel macroUnit.proc (fun h => macroUnit.guard h ∧ CanStep macroUnit.proc h) 5) ∧
    -- (4) One `hold` move per transition: one site's guard and budget fail, the pool is at its floor
    ((gluedProcess microCouplingExact).step (1, 1) .hold (0, 2) ∧
      ¬ openMicroUnit.guard (pairProj false (0, 2)) ∧
      ¬ openMicroUnit.draw 1 (pairLocalAct false (1, 1) .hold) ≤
          openMicroUnit.supply 1 (pairLocalAct false (1, 1) .hold) ∧
      AboveFloor microCouplingExact (0, 2)) ∧
    ((gluedProcess mesoCoupling).step (2, 2) .hold (1, 3) ∧
      ¬ mesoUnit.guard (pairProj false (1, 3)) ∧
      ¬ mesoUnit.draw 2 (pairLocalAct false (2, 2) .hold) ≤
          mesoUnit.supply 2 (pairLocalAct false (2, 2) .hold) ∧
      AboveFloor mesoCoupling (1, 3)) ∧
    -- (5) The macro process can step at the reading of `(2, 3)`
    CanStep (macroProcess mesoCoupling) (mesoCoupling.horizon (2, 3)) ∧
    -- (6) Retentiveness preserved across both levels
    (mesoUnit.Retentive ∧ macroUnit.Retentive) := by
  have hBody := macroScaleUnitBodyIff mesoCoupling mesoExactHorizon mesoPooledBudget
    mesoSiteDrivenGlue.toLocalStepsGlue mesoLedgerCoherent (fun h => 5 ≤ h) (2, 3)
  have hStay5 : ViabilityKernel (gluedProcess mesoCoupling)
      (fun x => 5 ≤ mesoCoupling.horizon x) (2, 3) :=
    ViabilityCert.kernel (P := gluedProcess mesoCoupling)
      (guard := fun x => 5 ≤ mesoCoupling.horizon x) (K := fun x => mesoCoupling.horizon x = 5)
      ⟨fun _ hx => Nat.le_of_eq hx.symm,
       fun s act _ hStep hs =>
         match act, (mesoOffersIff s act).mp hStep.1 with
         | _, ⟨rfl, _⟩ =>
           (congrArg mesoCoupling.horizon hStep.2).trans ((pairNextSum s .hold).trans hs)⟩
      rfl
  have hInBody : (triple mesoCoupling (fun h => 5 ≤ h)).body (2, 3) :=
    hBody.2.1.mpr ⟨Nat.le_succ 4, hStay5⟩
  exact ⟨
    ⟨rfl, fun h => Nat.succ_ne_self 1 (congrArg Prod.fst h)⟩,
    ⟨rfl, fun h => Nat.succ_ne_self 2 (congrArg Prod.fst h)⟩,
    ⟨⟨Nat.le_refl 2, Nat.le_refl 2⟩, fun h => Nat.not_succ_le_self 1 h.1⟩,
    ⟨⟨Nat.le_succ 4, Nat.le_refl 5⟩, fun h => Nat.not_succ_le_self 4 h.2⟩,
    ⟨hBody.1, hInBody, hBody.2.2.mp hInBody⟩,
    ⟨⟨(microOffersIff (1, 1) .hold).mpr (Nat.le_succ 1), rfl⟩,
     Nat.not_succ_le_zero 0, Nat.not_succ_le_zero 0, Nat.le_refl 2⟩,
    ⟨⟨(mesoOffersIff (2, 2) .hold).mpr ⟨rfl, Nat.succ_le_succ (Nat.zero_le 3)⟩, rfl⟩,
     fun h => Nat.not_succ_le_self 1 h.1,
     Nat.not_succ_le_self 1,
     Nat.le_refl 4⟩,
    (macroProgressFromSites mesoCoupling mesoSiteDrivenGlue (2, 3) (Nat.le_succ 4)).2.2.1,
    ⟨mesoUnitRetentive, macroUnitRetentive⟩⟩

/-! ## 4. Four Independent Dropped-Premise Sharpness Countermodels -/

/-- One-patch atlas admitting every section. -/
def openOneAtlas (V : Type a) : HorizonAtlas Unit Unit V where
  covers _ _ := True
  admissible _ _ := True

/-- Constant-ledger free `ScaleUnit` on `S` with actions `A`. -/
def freeScaleUnit (S : Type u) (A : Type v) : ScaleUnit S A S Nat where
  proc := ⟨fun _ _ _ => True⟩
  obs := id
  scale := natOrderedScale
  stock := fun _ => 1
  supply := fun _ _ => 1
  draw := fun _ _ => 1
  floor := 1
  guard := fun _ => True
  guardFloor := fun _ _ => Nat.le_refl 1
  dissipativeUpper := fun _ _ _ _ => Nat.le_refl 2

theorem freeScaleUnitRetentive (S : Type u) (A : Type v) : (freeScaleUnit S A).Retentive :=
  fun _ _ _ _ => Nat.le_refl 2

/-- Gated `ScaleUnit` on `Bool` that steps only when action matches state (`act = b`). -/
def gatedBoolUnit : ScaleUnit Bool Bool Bool Nat where
  proc := ⟨fun b act b' => act = b ∧ b' = b⟩
  obs := id
  scale := natOrderedScale
  stock := fun _ => 1
  supply := fun _ _ => 1
  draw := fun _ _ => 1
  floor := 1
  guard := fun _ => True
  guardFloor := fun _ _ => Nat.le_refl 1
  dissipativeUpper := fun _ _ _ _ => Nat.le_refl 2

theorem gatedBoolUnitRetentive : gatedBoolUnit.Retentive :=
  fun _ _ _ _ => Nat.le_refl 2

/-- **Countermodel 1 carrier (drops `ExactHorizon`):**
Site `false` flips `s.1` on `act = true`, while Site `true` (`gatedBoolUnit`) requires `act = s.2`.
The horizon `Prod.fst` forgets `s.2`, so `(false, true)` and `(false, false)` share one reading
while offering different moves — directly from Site `true`'s own `proc.step`. -/
def dropExactHorizonCoupling :
    FramedCoupling Bool Bool Bool (Bool × Bool) Bool Bool Unit Unit Bool Nat where
  sites := [false, true]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  units := fun idx => match idx with
    | false => freeScaleUnit Bool Bool
    | true => gatedBoolUnit
  projSite := fun idx s => match idx with
    | false => s.1
    | true => s.2
  localAct := fun _ _ act => act
  scaleSync := fun idx => match idx with
    | false => rfl
    | true => rfl
  siteRetentive := fun idx _ => match idx with
    | false => freeScaleUnitRetentive Bool Bool
    | true => gatedBoolUnitRetentive
  jointNext := fun s act => (cond act (!s.1) s.1, s.2)
  allowed := fun s act => act = s.2
  horizon := Prod.fst
  atlas := openOneAtlas Bool
  patchSites := fun _ _ => True
  frame := fun _ act _ => act
  macroLedger := ⟨fun _ => 2, fun _ _ => 2, fun _ _ => 2, 2⟩
  siteStepConsistent := fun idx _ _ _ hAllow =>
    match idx with
    | false => trivial
    | true => ⟨hAllow, rfl⟩

/-- **Sharpness 1 — dropping `ExactHorizon` breaks `MacroKernelIff`:**
H2 (`PooledBudget`), H3 (`SiteDrivenGlue` and `LocalStepsGlue`), and H4 (`MacroLedgerCoherence`)
ALL hold; only H1 (`ExactHorizon`) fails, and `MacroKernelIff` fails at `g h := h = false` and
`(false, false)`. -/
theorem dropExactHorizonCountermodel :
    PooledBudget dropExactHorizonCoupling ∧
    SiteDrivenGlue dropExactHorizonCoupling ∧
    LocalStepsGlue dropExactHorizonCoupling ∧
    MacroLedgerCoherence dropExactHorizonCoupling ∧
    ¬ ExactHorizon dropExactHorizonCoupling ∧
    ¬ MacroKernelIff dropExactHorizonCoupling (fun h => h = false) (false, false) :=
  have hGlue : SiteDrivenGlue dropExactHorizonCoupling :=
    { atlasLocal := fun _ _ _ _ _ => trivial
      sitesCovered := fun _ _ => ⟨(), trivial⟩
      allowedOfAllSites := fun _ _ hAll => (hAll true (List.Mem.tail _ (List.Mem.head _))).1
      merge := fun _ σ hSites _ =>
        ⟨σ (), fun _ => hSites (), fun _ _ _ => rfl⟩
      localSteps := fun s _ =>
        ⟨fun _ => s.2,
         fun _ => ⟨fun idx _ _ => match idx with
           | false => trivial
           | true => ⟨rfl, rfl⟩, trivial⟩,
         fun _ _ _ _ _ => rfl⟩ }
  have hStay : ViabilityKernel (gluedProcess dropExactHorizonCoupling)
      (fun x => dropExactHorizonCoupling.horizon x = false) (false, false) :=
    ViabilityCert.kernel (P := gluedProcess dropExactHorizonCoupling)
      (guard := fun x => dropExactHorizonCoupling.horizon x = false)
      (K := fun x => x = (false, false))
      ⟨fun _ hx => congrArg Prod.fst hx,
       fun _ act _ hStep hs =>
         have ha : act = false := Eq.subst (motive := fun x : Bool × Bool => act = x.2) hs hStep.1.1
         hStep.2.trans
           ((Eq.subst (motive := fun x => dropExactHorizonCoupling.jointNext x act = (false, false))
             hs.symm
             (Eq.subst (motive := fun a =>
               dropExactHorizonCoupling.jointNext (false, false) a = (false, false))
               ha.symm rfl)))⟩
      rfl
  ⟨fun _ _ _ => Nat.le_refl 2,
   hGlue,
   hGlue.toLocalStepsGlue,
   ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩,
   fun hP1 => Bool.noConfusion (hP1.offer (false, true) (false, false) rfl true ⟨rfl, fun _ => trivial⟩).1,
   fun hIff =>
     have hK := hIff.mpr ⟨Nat.le_refl 2, hStay⟩
     Bool.noConfusion
       (hK true (Reach.ofStep (a := true)
         ⟨(false, true), (true, true), rfl, ⟨⟨rfl, fun _ => trivial⟩, rfl⟩, rfl⟩)).1.2⟩

/-- Unfed draining token store on `Nat` (`draw = 1 > 0 = supply`). -/
def drainMicroUnit : ScaleUnit Nat Unit Nat Nat where
  proc := ⟨fun m _ m' => m' + 1 = m⟩
  obs := id
  scale := natOrderedScale
  stock := id
  supply := fun _ _ => 0
  draw := fun _ _ => 1
  floor := 1
  guard := fun m => 1 ≤ m
  guardFloor := fun _ h => h
  dissipativeUpper := fun _ _ _ h => Nat.le_of_eq h

/-- **Countermodel 2 carrier (drops `PooledBudget`):**
One unfed `drainMicroUnit` store that always gives a token away (`draw = 1 > 0 = supply`). -/
def dropPooledBudgetCoupling :
    FramedCoupling Unit Nat Nat Nat Unit Nat Unit Unit Unit Nat where
  sites := [()]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  units := fun _ => drainMicroUnit
  projSite := fun _ s => s
  localAct := fun _ _ _ => ()
  scaleSync := fun _ => rfl
  siteRetentive := fun _ _ _ _ _ h => Nat.le_of_eq h.symm
  jointNext := fun s _ => s - 1
  allowed := fun s _ => 1 ≤ s
  horizon := id
  atlas := openOneAtlas Unit
  patchSites := fun _ _ => True
  frame := fun _ _ _ => ()
  macroLedger := ⟨id, fun _ _ => 0, fun _ _ => 1, 1⟩
  siteStepConsistent := fun _ _ _ _ hAllow => subAddCancel hAllow

/-- **Sharpness 2 — dropping `PooledBudget` breaks `MacroKernelIff`:**
H1 (`ExactHorizon`), H3 (`SiteDrivenGlue` and `LocalStepsGlue`), and H4 (`MacroLedgerCoherence`)
ALL hold; only H2 (`PooledBudget`) fails, and `MacroKernelIff` fails at `1`. -/
theorem dropPooledBudgetCountermodel :
    ExactHorizon dropPooledBudgetCoupling ∧
    SiteDrivenGlue dropPooledBudgetCoupling ∧
    LocalStepsGlue dropPooledBudgetCoupling ∧
    MacroLedgerCoherence dropPooledBudgetCoupling ∧
    ¬ PooledBudget dropPooledBudgetCoupling ∧
    ¬ MacroKernelIff dropPooledBudgetCoupling (fun _ => True) 1 :=
  have hGlue : SiteDrivenGlue dropPooledBudgetCoupling :=
    { atlasLocal := fun _ _ _ _ _ => trivial
      sitesCovered := fun _ _ => ⟨(), trivial⟩
      allowedOfAllSites := fun _ _ hAll =>
        have hSt : _ := hAll () (List.Mem.head _)
        Eq.subst (motive := fun n => 1 ≤ n) hSt (Nat.succ_le_succ (Nat.zero_le _))
      merge := fun _ σ hSites _ => ⟨σ (), fun _ => hSites (), fun _ _ _ => rfl⟩
      localSteps := fun _ hs =>
        ⟨fun _ => (), fun _ => ⟨fun _ _ _ => subAddCancel hs, trivial⟩, fun _ _ _ _ _ => rfl⟩ }
  ⟨⟨fun _ _ hEq act h => Eq.subst (motive := fun t => Offers dropPooledBudgetCoupling t act) hEq h,
    fun _ _ hEq _ _ => congrArg (fun t => t - 1) hEq⟩,
   hGlue,
   hGlue.toLocalStepsGlue,
   ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩,
   fun hP2 => Nat.not_succ_le_zero 0 (hP2 1 () ⟨Nat.le_refl 1, fun _ => trivial⟩),
   fun hIff =>
     have hK := hIff.mpr ⟨Nat.le_refl 1, fun _ _ => trivial⟩
     Nat.not_succ_le_zero 0
       (hK 0 (Reach.ofStep (a := ()) ⟨1, 0, rfl, ⟨⟨Nat.le_refl 1, fun _ => trivial⟩, rfl⟩, rfl⟩)).1.1⟩

/-- **Countermodel 3 carrier (drops `LocalStepsGlue`):**
Three `freeScaleUnit` sites whose joint move is a section of `HorizonAtlas.mobiusAtlas`. -/
def dropLocalStepsGlueCoupling :
    FramedCoupling TriPatch Bool Bool Bool (TriClaim → Bool) Bool
      TriPatch TriClaim Bool Nat where
  sites := [.p0, .p1, .p2]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  units := fun _ => freeScaleUnit Bool (TriClaim → Bool)
  projSite := fun _ s => s
  localAct := fun _ _ act => act
  scaleSync := fun _ => rfl
  siteRetentive := fun _ _ => freeScaleUnitRetentive Bool (TriClaim → Bool)
  jointNext := fun s _ => s
  allowed := fun _ _ => True
  horizon := id
  atlas := mobiusAtlas
  patchSites := fun k idx => k = idx
  frame := fun _ act => act
  macroLedger := ⟨fun _ => 3, fun _ _ => 3, fun _ _ => 3, 3⟩
  siteStepConsistent := fun _ _ _ _ _ => trivial

/-- **Sharpness 3 — dropping `LocalStepsGlue` breaks `MacroKernelIff`:**
H1 (`ExactHorizon`), H2 (`PooledBudget`), and H4 (`MacroLedgerCoherence`) ALL hold;
H3 (`LocalStepsGlue`, hence also `SiteDrivenGlue`) fails via the Möbius 3-cycle twist, and
`MacroKernelIff` fails at every state. -/
theorem dropLocalStepsGlueCountermodel :
    ExactHorizon dropLocalStepsGlueCoupling ∧
    PooledBudget dropLocalStepsGlueCoupling ∧
    MacroLedgerCoherence dropLocalStepsGlueCoupling ∧
    ¬ LocalStepsGlue dropLocalStepsGlueCoupling ∧
    ¬ SiteDrivenGlue dropLocalStepsGlueCoupling ∧
    ∀ s : Bool, ¬ MacroKernelIff dropLocalStepsGlueCoupling (fun _ => True) s :=
  have hNo : ¬ GlobalSection mobiusAtlas := mobiusTricycleLocallyValidNoGlobal.2.2.1
  have hNotP3 : ¬ LocalStepsGlue dropLocalStepsGlueCoupling := fun hP3 =>
    match canStepOfLocalStepsGlue dropLocalStepsGlueCoupling hP3 true (Nat.le_refl 3) with
    | ⟨act, _, hStep⟩ => hNo ⟨act, hStep.1.2⟩
  ⟨⟨fun _ _ hEq act h => Eq.subst (motive := fun t => Offers dropLocalStepsGlueCoupling t act) hEq h,
    fun _ _ hEq _ _ => hEq⟩,
   fun _ _ _ => Nat.le_refl 3,
   ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩,
   hNotP3,
   fun hGlue => hNotP3 hGlue.toLocalStepsGlue,
   fun s hIff =>
     have hK := hIff.mpr ⟨Nat.le_refl 3, fun _ _ => trivial⟩
     match (hK s (Reach.refl _ s)).2 with
     | ⟨act, _, s₁, _, _, hStep, _⟩ => hNo ⟨dropLocalStepsGlueCoupling.frame s₁ act, hStep.1.2⟩⟩

/-- **Countermodel 4 carrier (drops `MacroLedgerCoherence`):**
One `freeScaleUnit` with floor `1`, paired with a corrupted `macroLedger` whose floor is `2`. -/
def dropMacroLedgerCoherenceCoupling :
    FramedCoupling Unit Bool Bool Bool Unit Bool Unit Unit Unit Nat where
  sites := [()]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  units := fun _ => freeScaleUnit Bool Unit
  projSite := fun _ s => s
  localAct := fun _ _ act => act
  scaleSync := fun _ => rfl
  siteRetentive := fun _ _ => freeScaleUnitRetentive Bool Unit
  jointNext := fun s _ => s
  allowed := fun _ _ => True
  horizon := id
  atlas := openOneAtlas Unit
  patchSites := fun _ _ => True
  frame := fun _ _ _ => ()
  macroLedger := ⟨fun _ => 1, fun _ _ => 1, fun _ _ => 1, 2⟩
  siteStepConsistent := fun _ _ _ _ _ => trivial

/-- **Sharpness 4 — dropping `MacroLedgerCoherence` breaks `MacroKernelIff`:**
H1 (`ExactHorizon`), H2 (`PooledBudget`), and H3 (`SiteDrivenGlue` and `LocalStepsGlue`) ALL hold;
only H4 (`MacroLedgerCoherence`) fails (`macroLedger.floor = 2 ≠ 1 = pooledFloor`), and
`MacroKernelIff` fails at `true`. -/
theorem dropMacroLedgerCoherenceCountermodel :
    ExactHorizon dropMacroLedgerCoherenceCoupling ∧
    PooledBudget dropMacroLedgerCoherenceCoupling ∧
    SiteDrivenGlue dropMacroLedgerCoherenceCoupling ∧
    LocalStepsGlue dropMacroLedgerCoherenceCoupling ∧
    ¬ MacroLedgerCoherence dropMacroLedgerCoherenceCoupling ∧
    ¬ MacroKernelIff dropMacroLedgerCoherenceCoupling (fun _ => True) true :=
  have hGlue : SiteDrivenGlue dropMacroLedgerCoherenceCoupling :=
    { atlasLocal := fun _ _ _ _ _ => trivial
      sitesCovered := fun _ _ => ⟨(), trivial⟩
      allowedOfAllSites := fun _ _ _ => trivial
      merge := fun _ σ _ _ => ⟨σ (), fun _ _ _ _ => trivial, fun _ _ _ => rfl⟩
      localSteps := fun _ _ =>
        ⟨fun _ => (), fun _ => ⟨fun _ _ _ => trivial, trivial⟩, fun _ _ _ _ _ => rfl⟩ }
  ⟨⟨fun _ _ hEq act h =>
      Eq.subst (motive := fun t => Offers dropMacroLedgerCoherenceCoupling t act) hEq h,
    fun _ _ hEq _ _ => hEq⟩,
   fun _ _ _ => Nat.le_refl 1,
   hGlue,
   hGlue.toLocalStepsGlue,
   fun hLed => Nat.succ_ne_self 1 hLed.floorEq,
   fun hIff =>
     have hK := hIff.mpr ⟨Nat.le_refl 1, fun _ _ => trivial⟩
     Nat.not_succ_le_self 1 (hK true (Reach.refl _ true)).1.1⟩

end Dao.Core.Structure.RecursiveUnit
