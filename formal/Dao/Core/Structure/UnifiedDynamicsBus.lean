import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Structure.TransformDynamicsBridge
import Dao.Core.Communication.CrossModelTransfer

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Unified Dynamics Bus (`Dao.Core.Structure.UnifiedDynamicsBus`)

Strict `#[]` zero-axiom (`Init`-only; zero `sorry`, zero `propext`, zero `Classical.choice`,
zero `Quot.sound`, zero `.injEq` exemptions) morphism bus unifying:

1. **Unified Dynamics Morphism Bus (`DynSys`, `DynHom`):**
   - `DynSys` bundles a state carrier `S`, action alphabet `A`, observation space `O`,
     transition relation `proc : Process S A`, observation map `obs : S → O`, and safety guard
     `guard : S → Prop`.
   - `DynHom D₁ D₂` carries `onState : S₁ → S₂`, `onObs : O₁ → O₂`, forward step simulation
     `StepForward D₁.proc D₂.proc onState` (yielding `CrossModelTransfer.BackwardSim`),
     observation commutation `onObs ∘ D₁.obs = D₂.obs ∘ onState`, and guard pullback
     `∀ s, D₂.guard (onState s) → D₁.guard s`.
   - Universal theorems: `DynHom.id`, `DynHom.comp`, `dynHomTransfersViability` (via
     `CrossModelTransfer.backwardSimTransfersBoxSafe`), `dynHomTransfersViabilityComp`,
     `dynHomTransfersGfp` (via `Fixpoint.kernelIffGfp`), `dynHomPushesFiberSplitToTarget`,
     `dynHomReflectsFiberSplit`, `dynHomReflectsViabilitySplit`,
     `dynSysReadsOffIffKerClosed` / `dynSysExactSummaryIffKerClosed` / `dynHomSummaryDescendsIff`
     (reusing `Observation.readsOffIffFibers` and `Observation.exactSummaryIffClosedFibers`), and
     `dynHomPreservesPrefixSplit` (reusing `FiniteLog.splitPassesBad`).
   - Sharpness counterexamples: `dynHomDropGuardPullbackFailsViability` and
     `dynHomDropStepForwardFailsViability`.
   - Three explicit `DynSys` instantiations:
     (a) nondeterministic `Process` (`dynSysOfProcess`, `dynSysOfProcessViabilityIff`);
     (b) `OrderedScale` dissipative step systems (`dynSysOfDissipative`,
         `dynSysOfDissipativeMonotone`, `dissipativeWeightDynHom`);
     (c) `CarrierGroupSys` equivariant systems (`dynSysOfGroupSys`, `groupActDynHom`,
         `equivHomToDynHom`, `equivHomDynHomMatchesBridge`,
         `sbSysBreaksGroupActDynHomOnlyAtObs`).
2. **Irreversible Monoid Actions (`MonoidStruct`, `MonoidAction`, `GroupStruct.toMonoidStruct`):**
   - `MonoidReach` preorder (`monoidReachRefl`, `monoidReachTrans`), contrasting with
     `groupOrbitReachSymmetric`.
   - `MonoidEquivHom`, `monoidStepEquivariantReach`, `monoidEquivHomPreservesReach`,
     `monoidActPullsBackViability`, `monoidEquivHomTransfersViability`, and
     `monoidOrbitProcessViabilityIff`.
   - Explicit sharpness witness `monoidOrbitNotSymmetricWitness` (`natSubAction`, a dissipative
     monoid action on `natOrderedScale`): forward `MonoidGuardInvariant` holds and `MonoidReach`
     is a preorder, yet `MonoidReach` fails symmetry, bidirectional `guard (m·s) ↔ guard s` fails,
     and `natAddMonoid` admits no inverse — strictly separating irreversible monoids from
     `TransformDynamicsBridge.guardInvariantIff`.
3. **Discrete Semigroup Flow & Conservation (`DiscreteFlow`):**
   - `DiscreteFlow.flow` satisfies `flowZero`, `flowSucc`, `flowStepComm`, `flowAdd`, instantiates
     `MonoidAction Nat S` (`toMonoidAction`), and embeds into `DynSys` (`toDynSys`,
     `flowReachIffMonoidReach`).
   - `commutingActionPreservesFlow`, `commutingActionPreservesFixedPoints`,
     `commutingGroupActionPreservesFlow`, `commutingActionPreservesObsEquiv`,
     `observableConservedAlongFlow`, `orbitConstantConservedWhenStepInOrbit`, and
     `centralizerConservesOrbitFlow`.
   - Positive commuting companion `swapCommFlowWitness` and explicit non-commuting generator
     counterexample `nonCommutingBreaksConservation` on the same `ℤ/2` coordinate-swap action
     and `ℤ/2`-invariant observable `obs (a, b) := (a == b)`.

Not proved (Rule 2): that any empirical process, physical conservation law, or real-world
abstraction satisfies a given `DynHom`, `MonoidAction`, `DiscreteDissipative`, or `DiscreteFlow`.
-/

namespace Dao.Core.Structure.UnifiedDynamicsBus

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Communication.CrossModelTransfer
open Dao.Core.Structure.GroupFactorization
open Dao.Core.Structure.TransformDynamicsBridge

universe u v w z u' v' w' z' u'' v'' w'' z''

/-! ## 1. Unified Dynamics Morphism Bus (`DynSys` / `DynHom`) -/

/-- Unified dynamical system: transition relation `proc`, observation map `obs`, and guard. -/
structure DynSys (S : Type u) (A : Type v) (O : Type w) where
  proc : Process S A
  obs : S → O
  guard : S → Prop

/-- Observation kernel equivalence relation of a `DynSys`. -/
def DynSys.Ker {S : Type u} {A : Type v} {O : Type w} (D : DynSys S A O) (s t : S) : Prop :=
  D.obs s = D.obs t

/-- Admitted infinite trajectories of a `DynSys` (following `D.proc` at every step). -/
def DynSys.AdmittedTraj {S : Type u} {A : Type v} {O : Type w}
    (D : DynSys S A O) (tr : Nat → S) : Prop :=
  ∀ n, ∃ a, D.proc.step (tr n) a (tr (n + 1))

/-- Forever-safe trajectories of a `DynSys` (satisfying `D.guard` at every step). -/
def DynSys.SafeTraj {S : Type u} {A : Type v} {O : Type w}
    (D : DynSys S A O) (tr : Nat → S) : Prop :=
  ∀ n, D.guard (tr n)

/-- Horizon-`T` observed prefix stream of a trajectory of `D`. -/
def DynSys.obsPrefix {S : Type u} {A : Type v} {O : Type w}
    (D : DynSys S A O) (T : Nat) (tr : Nat → S) : List O :=
  (Dao.Core.Kernel.Arithmetic.steps 0 (T + 1)).map (fun n => D.obs (tr n))

/-- Morphism of dynamical systems: forward step preservation (hence `BackwardSim D₁.proc D₂.proc`),
commuting observation map, and guard pullback. Action alphabets share universe `w` to plug
directly into `CrossModelTransfer.BackwardSim`. -/
structure DynHom
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    (D₁ : DynSys S₁ A₁ O₁) (D₂ : DynSys S₂ A₂ O₂) where
  onState : S₁ → S₂
  onObs : O₁ → O₂
  stepForward : StepForward D₁.proc D₂.proc onState
  obsComm : ∀ s, onObs (D₁.obs s) = D₂.obs (onState s)
  guardPull : ∀ s, D₂.guard (onState s) → D₁.guard s

/-- Identity morphism on a `DynSys`. -/
def DynHom.id {S : Type u} {A : Type w} {O : Type v} (D : DynSys S A O) : DynHom D D where
  onState s := s
  onObs o := o
  stepForward _ a _ hStep := ⟨a, hStep⟩
  obsComm _ := rfl
  guardPull _ hG := hG

/-- Composition of `DynHom` morphisms (`g ∘ f`). -/
def DynHom.comp
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {S₃ : Type u''} {A₃ : Type w} {O₃ : Type v''}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂} {D₃ : DynSys S₃ A₃ O₃}
    (g : DynHom D₂ D₃) (f : DynHom D₁ D₂) : DynHom D₁ D₃ where
  onState s := g.onState (f.onState s)
  onObs o := g.onObs (f.onObs o)
  stepForward s a s' hStep :=
    let ⟨b, hb⟩ := f.stepForward s a s' hStep
    g.stepForward (f.onState s) b (f.onState s') hb
  obsComm s := (congrArg g.onObs (f.obsComm s)).trans (g.obsComm (f.onState s))
  guardPull s hG := f.guardPull s (g.guardPull (f.onState s) hG)

/-- Every `DynHom` induces a `CrossModelTransfer.BackwardSim` from `D₁.proc` into `D₂.proc`. -/
theorem DynHom.backwardSim
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂) :
    BackwardSim D₁.proc D₂.proc (fun s₂ s₁ => s₂ = f.onState s₁) := by
  intro x a x' hStep s₂ hRel
  obtain ⟨b, hStep₂⟩ := f.stepForward x a x' hStep
  exact ⟨b, f.onState x',
    Eq.subst (motive := fun z => D₂.proc.step z b (f.onState x')) hRel.symm hStep₂, rfl⟩

/-- **Universal Viability Transfer (`0`-ax):**
every `DynHom` transfers `ViabilityKernel` backwards from target `D₂` to source `D₁`, reusing
`CrossModelTransfer.backwardSimTransfersBoxSafe`. -/
theorem dynHomTransfersViability
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂) {s₀ : S₁}
    (hKern₂ : ViabilityKernel D₂.proc D₂.guard (f.onState s₀)) :
    ViabilityKernel D₁.proc D₁.guard s₀ :=
  backwardSimTransfersBoxSafe f.backwardSim
    (fun _ s₁ hRel hG => f.guardPull s₁ (Eq.subst (motive := D₂.guard) hRel hG))
    rfl hKern₂

/-- Functorial viability transfer along a composite `DynHom.comp g f`. -/
theorem dynHomTransfersViabilityComp
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {S₃ : Type u''} {A₃ : Type w} {O₃ : Type v''}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂} {D₃ : DynSys S₃ A₃ O₃}
    (g : DynHom D₂ D₃) (f : DynHom D₁ D₂) {s₀ : S₁}
    (hKern₃ : ViabilityKernel D₃.proc D₃.guard (g.onState (f.onState s₀))) :
    ViabilityKernel D₂.proc D₂.guard (f.onState s₀) ∧
    ViabilityKernel D₁.proc D₁.guard s₀ :=
  ⟨dynHomTransfersViability g hKern₃, dynHomTransfersViability (g.comp f) hKern₃⟩

/-- `Gfp` form of `dynHomTransfersViability` via `Fixpoint.kernelIffGfp`. -/
theorem dynHomTransfersGfp
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂) {s₀ : S₁}
    (hGfp₂ : Gfp (guardBoxOp (stepRel D₂.proc) D₂.guard) (f.onState s₀)) :
    Gfp (guardBoxOp (stepRel D₁.proc) D₁.guard) s₀ :=
  kernelIffGfp.mp (dynHomTransfersViability f (kernelIffGfp.mpr hGfp₂))

/-- Pushing a `FiberSplit` from source observation to target observation along a `DynHom`. -/
theorem dynHomPushesFiberSplitToTarget
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂) {P₂ : S₂ → Prop}
    (hSplit : FiberSplit D₁.obs (fun s => P₂ (f.onState s))) :
    FiberSplit D₂.obs P₂ :=
  match hSplit with
  | ⟨x, y, hEq, hx, hy⟩ =>
    ⟨f.onState x, f.onState y,
     (f.obsComm x).symm.trans ((congrArg f.onObs hEq).trans (f.obsComm y)),
     hx, hy⟩

/-- **Fiber-Split Reflection Along a `DynHom` (`0`-ax):**
(1) when `f.onObs` is injective, any `FiberSplit` under the composite observation `D₂.obs ∘ f.onState`
    reflects back to a `FiberSplit` under `D₁.obs`;
(2) when in addition `f.onState` is surjective, any `FiberSplit` of `P₂` under `D₂.obs` reflects
    back to a `FiberSplit` of `P₂ ∘ f.onState` under `D₁.obs`. -/
theorem dynHomReflectsFiberSplit
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂)
    (hObsInj : ∀ a b, f.onObs a = f.onObs b → a = b) :
    (∀ P₁ : S₁ → Prop,
      FiberSplit (fun s => D₂.obs (f.onState s)) P₁ → FiberSplit D₁.obs P₁) ∧
    ((∀ y : S₂, ∃ s : S₁, f.onState s = y) →
      ∀ P₂ : S₂ → Prop,
        FiberSplit D₂.obs P₂ → FiberSplit D₁.obs (fun s => P₂ (f.onState s))) := by
  refine ⟨?_, ?_⟩
  · intro P₁ ⟨x, y, hEq, hx, hy⟩
    have hObs : f.onObs (D₁.obs x) = f.onObs (D₁.obs y) :=
      (f.obsComm x).trans (hEq.trans (f.obsComm y).symm)
    exact ⟨x, y, hObsInj (D₁.obs x) (D₁.obs y) hObs, hx, hy⟩
  · intro hSurj P₂ ⟨y₁, y₂, hEq, hy₁, hy₂⟩
    obtain ⟨x₁, hx₁⟩ := hSurj y₁
    obtain ⟨x₂, hx₂⟩ := hSurj y₂
    have hEqX : D₂.obs (f.onState x₁) = D₂.obs (f.onState x₂) := by
      rw [hx₁, hx₂]
      exact hEq
    have hObs : f.onObs (D₁.obs x₁) = f.onObs (D₁.obs x₂) :=
      (f.obsComm x₁).trans (hEqX.trans (f.obsComm x₂).symm)
    exact ⟨x₁, x₂, hObsInj (D₁.obs x₁) (D₁.obs x₂) hObs,
      Eq.subst (motive := P₂) hx₁.symm hy₁,
      fun h => hy₂ (Eq.subst (motive := P₂) hx₂ h)⟩

/-- If `D₁.obs` splits the pulled-back target `ViabilityKernel`, then `D₂.obs` already splits
`ViabilityKernel D₂.proc D₂.guard` and refutes every `D₂.Ker`-closed exact certificate. -/
theorem dynHomReflectsViabilitySplit
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂)
    (hSplit : FiberSplit D₁.obs (fun s => ViabilityKernel D₂.proc D₂.guard (f.onState s))) :
    FiberSplit D₂.obs (ViabilityKernel D₂.proc D₂.guard) ∧
    (∀ cert : S₂ → Prop, Closed D₂.Ker cert →
      ¬ ((∀ y, ViabilityKernel D₂.proc D₂.guard y → cert y) ∧
         (∀ y, cert y → ViabilityKernel D₂.proc D₂.guard y))) := by
  have hTgt : FiberSplit D₂.obs (ViabilityKernel D₂.proc D₂.guard) :=
    dynHomPushesFiberSplitToTarget f hSplit
  refine ⟨hTgt, ?_⟩
  intro cert hClosed
  exact fiberSplitRefutesClosedCert hTgt cert hClosed

/-- A predicate reads off `D.obs` iff it is closed under `D.Ker` (reusing
`Observation.readsOffIffFibers`). -/
theorem dynSysReadsOffIffKerClosed
    {S : Type u} {A : Type v} {O : Type w} (D : DynSys S A O) (P : S → Prop) :
    (∃ d : O → Prop, ∀ s, P s ↔ d (D.obs s)) ↔ Closed D.Ker P :=
  (readsOffIffFibers D.obs P).trans
    ⟨fun h x hx y hEq => (h x y hEq).mp hx,
     fun h x y hEq => ⟨fun hx => h x hx y hEq, fun hy => h y hy x hEq.symm⟩⟩

/-- **Exact-Summary Descent iff `Ker` Closure (`0`-ax):**
reuses `Observation.exactSummaryIffClosedFibers` directly on `D.Ker`. -/
theorem dynSysExactSummaryIffKerClosed
    {S : Type u} {A : Type v} {O : Type w} {C : Type z}
    (D : DynSys S A O) (live : C → S → Prop) :
    ExactSummary live D.obs ↔ ∀ c, Closed D.Ker (live c) :=
  exactSummaryIffClosedFibers live D.obs

/-- Along a `DynHom f`, a family `live` on `D₁` admits an exact summary through target
observation `D₂.obs ∘ f.onState` iff each `live c` is closed under the pushed kernel
`fun s t => f.onObs (D₁.obs s) = f.onObs (D₁.obs t)`; when `f.onObs` is injective, this is
equivalent to `ExactSummary live D₁.obs`. -/
theorem dynHomSummaryDescendsIff
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'} {C : Type z}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂) (live : C → S₁ → Prop) :
    (ExactSummary live (fun s => D₂.obs (f.onState s)) ↔
      ∀ c, Closed (fun s t => f.onObs (D₁.obs s) = f.onObs (D₁.obs t)) (live c)) ∧
    ((∀ a b, f.onObs a = f.onObs b → a = b) →
      (ExactSummary live (fun s => D₂.obs (f.onState s)) ↔ ExactSummary live D₁.obs)) := by
  have hKerEq : ∀ s t,
      D₂.obs (f.onState s) = D₂.obs (f.onState t) ↔ f.onObs (D₁.obs s) = f.onObs (D₁.obs t) :=
    fun s t =>
      ⟨fun h => (f.obsComm s).trans (h.trans (f.obsComm t).symm),
       fun h => (f.obsComm s).symm.trans (h.trans (f.obsComm t))⟩
  have hMain : ExactSummary live (fun s => D₂.obs (f.onState s)) ↔
      ∀ c, Closed (fun s t => f.onObs (D₁.obs s) = f.onObs (D₁.obs t)) (live c) :=
    (exactSummaryIffClosedFibers live (fun s => D₂.obs (f.onState s))).trans
      ⟨fun h c x hx y hEq => h c x hx y ((hKerEq x y).mpr hEq),
       fun h c x hx y hEq => h c x hx y ((hKerEq x y).mp hEq)⟩
  refine ⟨hMain, ?_⟩
  intro hObsInj
  refine hMain.trans (Iff.trans ?_ (dynSysExactSummaryIffKerClosed D₁ live).symm)
  exact ⟨fun h c x hx y hEq => h c x hx y (congrArg f.onObs hEq),
         fun h c x hx y hEq => h c x hx y (hObsInj _ _ hEq)⟩

/-- When a `DynHom` also preserves `guard` forward (`D₁.guard s → D₂.guard (f.onState s)`),
any `FiniteLog.PrefixSplit` on `D₁` pushes forward to `D₂` and defeats every sound prefix alarm
on `D₂` via `FiniteLog.splitPassesBad`. -/
theorem dynHomPreservesPrefixSplit
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂)
    (hGuardFwd : ∀ s, D₁.guard s → D₂.guard (f.onState s))
    {T : Nat}
    (hSplit : PrefixSplit D₁.obsPrefix D₁.AdmittedTraj D₁.SafeTraj T) :
    PrefixSplit D₂.obsPrefix D₂.AdmittedTraj D₂.SafeTraj T ∧
    (∀ alarm : List O₂ → Bool,
      SoundAlarm D₂.obsPrefix D₂.AdmittedTraj D₂.SafeTraj T alarm →
      ∃ b, D₂.AdmittedTraj b ∧ ¬ D₂.SafeTraj b ∧ alarm (D₂.obsPrefix T b) = false) := by
  have mapPrefix : ∀ (tr : Nat → S₁) (l : List Nat),
      (l.map (fun n => D₁.obs (tr n))).map f.onObs =
        l.map (fun n => D₂.obs (f.onState (tr n))) := by
    intro tr l
    induction l with
    | nil => rfl
    | cons n ns ih =>
      show f.onObs (D₁.obs (tr n)) :: (ns.map (fun k => D₁.obs (tr k))).map f.onObs =
        D₂.obs (f.onState (tr n)) :: ns.map (fun k => D₂.obs (f.onState (tr k)))
      rw [f.obsComm (tr n), ih]
  obtain ⟨g, b, hgAdm, hbAdm, hEq, hgSafe, hbBad⟩ := hSplit
  have hAdmMap : ∀ tr, D₁.AdmittedTraj tr → D₂.AdmittedTraj (fun n => f.onState (tr n)) := by
    intro tr hA n
    obtain ⟨a, hStep⟩ := hA n
    exact f.stepForward (tr n) a (tr (n + 1)) hStep
  have hEq₂ : D₂.obsPrefix T (fun n => f.onState (g n)) =
      D₂.obsPrefix T (fun n => f.onState (b n)) := by
    calc D₂.obsPrefix T (fun n => f.onState (g n))
        = (D₁.obsPrefix T g).map f.onObs := (mapPrefix g _).symm
      _ = (D₁.obsPrefix T b).map f.onObs := congrArg (List.map f.onObs) hEq
      _ = D₂.obsPrefix T (fun n => f.onState (b n)) := mapPrefix b _
  have hSplit₂ : PrefixSplit D₂.obsPrefix D₂.AdmittedTraj D₂.SafeTraj T :=
    ⟨fun n => f.onState (g n), fun n => f.onState (b n),
     hAdmMap g hgAdm, hAdmMap b hbAdm, hEq₂,
     fun n => hGuardFwd (g n) (hgSafe n),
     fun hS => hbBad fun n => f.guardPull (b n) (hS n)⟩
  exact ⟨hSplit₂, fun alarm hSound => splitPassesBad hSplit₂ alarm hSound⟩

/-! ### Sharpness Counterexamples for `DynHom` Hypotheses -/

/-- Dropping `guardPull` breaks `dynHomTransfersViability` even when `stepForward` and `obsComm`
hold (both systems are trivial identity loops on `Bool`). -/
theorem dynHomDropGuardPullbackFailsViability :
    let D₁ : DynSys Bool Unit Bool := ⟨⟨fun s _ t => t = s⟩, id, fun s => s = true⟩
    let D₂ : DynSys Bool Unit Bool := ⟨⟨fun s _ t => t = s⟩, id, fun _ => True⟩
    StepForward D₁.proc D₂.proc id ∧
    (∀ s, id (D₁.obs s) = D₂.obs (id s)) ∧
    ViabilityKernel D₂.proc D₂.guard (id false) ∧
    ¬ ViabilityKernel D₁.proc D₁.guard false :=
  ⟨fun _ _ _ h => ⟨(), h⟩,
   fun _ => rfl,
   fun _ _ => trivial,
   fun hK => Bool.noConfusion (hK false (Reach.refl _ _) : false = true)⟩

/-- Dropping `stepForward` breaks `dynHomTransfersViability` even when `obsComm` and `guardPull`
hold (source can step from `true` to unsafe `false`, while target only loops at `true`). -/
theorem dynHomDropStepForwardFailsViability :
    let D₁ : DynSys Bool Unit Bool := ⟨⟨fun _ _ t => t = false⟩, id, fun s => s = true⟩
    let D₂ : DynSys Bool Unit Bool := ⟨⟨fun s _ t => t = s⟩, id, fun s => s = true⟩
    (∀ s, id (D₁.obs s) = D₂.obs (id s)) ∧
    (∀ s, D₂.guard (id s) → D₁.guard s) ∧
    ViabilityKernel D₂.proc D₂.guard (id true) ∧
    ¬ ViabilityKernel D₁.proc D₁.guard true := by
  refine ⟨fun _ => rfl, fun _ h => h, ?_, ?_⟩
  · intro t hReach
    have hInv : Invariant (⟨fun (s : Bool) (_ : Unit) (t : Bool) => t = s⟩ : Process Bool Unit)
        (fun s => s = true) :=
      fun _ _ _ hStep hs => hStep.trans hs
    exact hInv.reach hReach rfl
  · intro hK
    exact Bool.noConfusion (hK false (Reach.ofStep (a := ()) rfl) : false = true)

/-! ### Explicit `DynSys` Instantiations: `(a) Process`, `(b) OrderedScale`, `(c) CarrierGroupSys` -/

/-- (a) Instantiate `DynSys` from any nondeterministic `Process`. -/
def dynSysOfProcess {S : Type u} {A : Type v} {O : Type w}
    (P : Process S A) (obs : S → O) (guard : S → Prop) : DynSys S A O where
  proc := P
  obs := obs
  guard := guard

theorem dynSysOfProcessViabilityIff {S : Type u} {A : Type v} {O : Type w}
    (P : Process S A) (obs : S → O) (guard : S → Prop) (s : S) :
    ViabilityKernel (dynSysOfProcess P obs guard).proc
        (dynSysOfProcess P obs guard).guard s ↔
      Gfp (guardBoxOp (stepRel P) guard) s :=
  kernelIffGfp

/-- (b) Instantiate `DynSys` from a `DiscreteDissipative` step system over an `OrderedScale`. -/
def dynSysOfDissipative {V : Type u} (M : OrderedScale V)
    {X : Type v} {U : Type w} {Y : Type z} {O : Type u'}
    (D : DiscreteDissipative V M X U Y) (Allowed : X → U → Prop)
    (obs : X → O) (R : V) : DynSys X U O where
  proc := D.toProcess Allowed
  obs := obs
  guard := D.sublevel R

/-- Under `RightCancellative M` and paired neutrality, `dynSysOfDissipative` is monotonically
non-increasing in `D.storage` along every step and every `Reach` path, and every sublevel state
lies in its `ViabilityKernel` (and `Gfp`). -/
theorem dynSysOfDissipativeMonotone {V : Type u} (M : OrderedScale V)
    {X : Type v} {U : Type w} {Y : Type z} {O : Type u'}
    (D : DiscreteDissipative V M X U Y) (Allowed : X → U → Prop)
    (obs : X → O) (R : V)
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) :
    (∀ x u x', (dynSysOfDissipative M D Allowed obs R).proc.step x u x' →
      M.le (D.storage x') (D.storage x)) ∧
    (∀ x x', Reach (dynSysOfDissipative M D Allowed obs R).proc x x' →
      M.le (D.storage x') (D.storage x)) ∧
    (∀ x, D.sublevel R x →
      ViabilityKernel (dynSysOfDissipative M D Allowed obs R).proc
        (dynSysOfDissipative M D Allowed obs R).guard x ∧
      Gfp (guardBoxOp (D.allowedStepRel Allowed) (D.sublevel R)) x) := by
  refine ⟨fun _ _ _ hStep => D.storageStepLe hCancel hNeutral hStep, ?_, ?_⟩
  · intro x x' hReach
    have hInv : Invariant (D.toProcess Allowed) (fun y => M.le (D.storage y) (D.storage x)) :=
      fun _ _ _ hStep hy => M.leTrans (D.storageStepLe hCancel hNeutral hStep) hy
    exact hInv.reach hReach (M.leRefl (D.storage x))
  · intro x hx
    have hGfp := (neutralPairGfpViability D R hCancel hNeutral (fun _ h => h) hx).1
    exact ⟨kernelIffGfp.mpr hGfp, hGfp⟩

/-- Rescaling a `DiscreteDissipative` system by an order-reflecting `Weight M` induces a
canonical `DynHom` into the weighted system. -/
def dissipativeWeightDynHom {V : Type u} (M : OrderedScale V)
    {X : Type v} {U : Type w} {Y : Type z} {O : Type u'}
    (D : DiscreteDissipative V M X U Y) (Allowed : X → U → Prop)
    (obs : X → O) (R : V) (φ : Weight M)
    (hReflect : ∀ v, M.le (φ.map v) (φ.map R) → M.le v R) :
    DynHom (dynSysOfDissipative M D Allowed obs R)
      (dynSysOfDissipative M (D.weighted φ) Allowed obs (φ.map R)) where
  onState x := x
  onObs o := o
  stepForward _ u _ hStep := ⟨u, hStep⟩
  obsComm _ := rfl
  guardPull x hG := hReflect (D.storage x) hG

/-- (c) Instantiate `DynSys` from a `CarrierGroupSys` with transition process, observation,
and guard. -/
def dynSysOfGroupSys {G : Type u} {S : Type v} {A : Type w} {O : Type z}
    (_sys : CarrierGroupSys G S) (P : Process S A)
    (obs : S → O) (guard : S → Prop) : DynSys S A O where
  proc := P
  obs := obs
  guard := guard

/-- Every group element `g` acting on a `StepEquivariant` + `GuardInvariant` system with
equivariant observation defines a `DynHom` endomorphism on `dynSysOfGroupSys`. -/
def groupActDynHom {G : Type u} {S : Type v} {A : Type w} {O : Type z}
    (sys : CarrierGroupSys G S) (actA : G → A → A) (actO : G → O → O)
    (P : Process S A) (obs : S → O) (guard : S → Prop)
    (hEqv : StepEquivariant sys actA P)
    (hGuard : GuardInvariant sys guard)
    (hObs : ∀ g s, obs (sys.act g s) = actO g (obs s))
    (g : G) :
    DynHom (dynSysOfGroupSys sys P obs guard) (dynSysOfGroupSys sys P obs guard) where
  onState s := sys.act g s
  onObs o := actO g o
  stepForward s a t hStep := ⟨actA g a, hEqv g s a t hStep⟩
  obsComm s := (hObs g s).symm
  guardPull s hG := (guardInvariantIff hGuard g s).mp hG

/-- Applying `dynHomTransfersViability` to `groupActDynHom` directly recovers
`TransformDynamicsBridge.viabilityKernelInvariantIff`. -/
theorem groupActDynHomViabilityIff {G : Type u} {S : Type v} {A : Type w} {O : Type z}
    (sys : CarrierGroupSys G S) (actA : G → A → A) (actO : G → O → O)
    (P : Process S A) (obs : S → O) (guard : S → Prop)
    (hEqv : StepEquivariant sys actA P)
    (hGuard : GuardInvariant sys guard)
    (hObs : ∀ g s, obs (sys.act g s) = actO g (obs s))
    (g : G) (s : S) :
    ViabilityKernel P guard (sys.act g s) ↔ ViabilityKernel P guard s :=
  ⟨fun h => dynHomTransfersViability (groupActDynHom sys actA actO P obs guard hEqv hGuard hObs g) h,
   fun h => viabilityKernelInvariant hEqv hGuard g s h⟩

/-- Every `GroupFactorization.EquivHom` with `StepForward`, observation commutation, and guard
pullback lifts canonically into a `DynHom`. -/
def equivHomToDynHom
    {G₁ : Type u} {S₁ : Type v} {G₂ : Type u'} {S₂ : Type v'}
    {A₁ : Type w} {A₂ : Type w} {O₁ : Type z} {O₂ : Type z'}
    {sys₁ : CarrierGroupSys G₁ S₁} {sys₂ : CarrierGroupSys G₂ S₂}
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂}
    {obs₁ : S₁ → O₁} {obs₂ : S₂ → O₂}
    {guard₁ : S₁ → Prop} {guard₂ : S₂ → Prop}
    (f : EquivHom sys₁ sys₂) (onObs : O₁ → O₂)
    (hFwd : StepForward P₁ P₂ f.onState)
    (hObs : ∀ s, onObs (obs₁ s) = obs₂ (f.onState s))
    (hPull : ∀ s, guard₂ (f.onState s) → guard₁ s) :
    DynHom (dynSysOfGroupSys sys₁ P₁ obs₁ guard₁) (dynSysOfGroupSys sys₂ P₂ obs₂ guard₂) where
  onState := f.onState
  onObs := onObs
  stepForward := hFwd
  obsComm := hObs
  guardPull := hPull

/-- `dynHomTransfersViability` on `equivHomToDynHom` agrees with
`TransformDynamicsBridge.equivHomTransfersViability`. -/
theorem equivHomDynHomMatchesBridge
    {G₁ : Type u} {S₁ : Type v} {G₂ : Type u'} {S₂ : Type v'}
    {A₁ : Type w} {A₂ : Type w} {O₁ : Type z} {O₂ : Type z'}
    {sys₁ : CarrierGroupSys G₁ S₁} {sys₂ : CarrierGroupSys G₂ S₂}
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂}
    {obs₁ : S₁ → O₁} {obs₂ : S₂ → O₂}
    {guard₁ : S₁ → Prop} {guard₂ : S₂ → Prop}
    (f : EquivHom sys₁ sys₂) (onObs : O₁ → O₂)
    (hFwd : StepForward P₁ P₂ f.onState)
    (hObs : ∀ s, onObs (obs₁ s) = obs₂ (f.onState s))
    (hPull : ∀ s, guard₂ (f.onState s) → guard₁ s)
    {s₀ : S₁} (hKern₂ : ViabilityKernel P₂ guard₂ (f.onState s₀)) :
    ViabilityKernel P₁ guard₁ s₀ :=
  dynHomTransfersViability (equivHomToDynHom f onObs hFwd hObs hPull) hKern₂

/-- Connecting `TransformDynamicsBridge.sbSys` to `DynHom`: the `ℤ/2` flip preserves dynamics
and guard yet admits NO `onObs : Bool → Bool` making `sbSys.act true` a `DynHom` endomorphism. -/
theorem sbSysBreaksGroupActDynHomOnlyAtObs :
    StepEquivariant sbSys (fun _ a => a) sbProc ∧
    GuardInvariant sbSys sbGuard ∧
    ¬ ∃ onObs : Bool → Bool,
      ∀ s : Bool × SbPhase, onObs (sbObs s) = sbObs (sbSys.act true s) := by
  refine ⟨sbProcEquivariant, sbGuardInvariant, ?_⟩
  rintro ⟨onObs, hComm⟩
  have h2 : onObs true = false := hComm (true, .good)
  have h3 : onObs true = true := hComm (true, .warn)
  exact Bool.noConfusion (h2.symm.trans h3 : false = true)

/-! ## 2. Irreversible Monoid Actions (`MonoidStruct`, `MonoidAction`) -/

/-- A monoid on carrier `M` (associative binary operation with two-sided identity; no inverses). -/
structure MonoidStruct (M : Type u) where
  mul : M → M → M
  one : M
  mulAssoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  oneMul : ∀ a, mul one a = a
  mulOne : ∀ a, mul a one = a

/-- Forget inverses: every `GroupFactorization.GroupStruct` yields a `MonoidStruct`. -/
def GroupStruct.toMonoidStruct {G : Type u} (grp : GroupStruct G) : MonoidStruct G where
  mul := grp.mul
  one := grp.one
  mulAssoc := grp.mulAssoc
  oneMul := grp.oneMul
  mulOne := grp.mulOne

/-- Left action of a monoid `M` on a state carrier `S`. -/
structure MonoidAction (M : Type u) (S : Type v) where
  mon : MonoidStruct M
  act : M → S → S
  actOne : ∀ s, act mon.one s = s
  actMul : ∀ m n s, act (mon.mul m n) s = act m (act n s)

/-- Forget inverses: every `CarrierGroupSys` yields a `MonoidAction`. -/
def carrierGroupToMonoidAction {G : Type u} {S : Type v} (sys : CarrierGroupSys G S) :
    MonoidAction G S where
  mon := GroupStruct.toMonoidStruct sys.grp
  act := sys.act
  actOne := sys.actOne
  actMul := sys.actMul

/-- Forward monoid orbit reachability: `t` lies in the forward `M`-orbit of `s`. -/
def MonoidReach {M : Type u} {S : Type v} (ma : MonoidAction M S) (s t : S) : Prop :=
  ∃ m, ma.act m s = t

/-- `MonoidReach` is reflexive. -/
theorem monoidReachRefl {M : Type u} {S : Type v} (ma : MonoidAction M S) (s : S) :
    MonoidReach ma s s :=
  ⟨ma.mon.one, ma.actOne s⟩

/-- `MonoidReach` is transitive (so `MonoidReach` is always a preorder). -/
theorem monoidReachTrans {M : Type u} {S : Type v} (ma : MonoidAction M S)
    {s t u : S} (h1 : MonoidReach ma s t) (h2 : MonoidReach ma t u) :
    MonoidReach ma s u := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  refine ⟨ma.mon.mul n m, ?_⟩
  calc ma.act (ma.mon.mul n m) s
      = ma.act n (ma.act m s) := ma.actMul n m s
    _ = ma.act n t := congrArg (ma.act n) hm
    _ = u := hn

/-- Contrast with groups: for any `CarrierGroupSys`, orbit reachability is symmetric. -/
theorem groupOrbitReachSymmetric {G : Type u} {S : Type v} (sys : CarrierGroupSys G S)
    {s t : S} (h : MonoidReach (carrierGroupToMonoidAction sys) s t) :
    MonoidReach (carrierGroupToMonoidAction sys) t s := by
  obtain ⟨g, hg⟩ := h
  refine ⟨sys.grp.inv g, ?_⟩
  calc sys.act (sys.grp.inv g) t
      = sys.act (sys.grp.inv g) (sys.act g s) := congrArg (sys.act (sys.grp.inv g)) hg.symm
    _ = s := actInvMulCancel sys g s

/-- Monoid-equivariance of a process `P` under `ma`. -/
def MonoidStepEquivariant {M : Type u} {S : Type v} {A : Type w}
    (ma : MonoidAction M S) (actA : M → A → A) (P : Process S A) : Prop :=
  ∀ m s a t, P.step s a t → P.step (ma.act m s) (actA m a) (ma.act m t)

/-- Forward monoid-invariance of a guard `guard`. -/
def MonoidGuardInvariant {M : Type u} {S : Type v}
    (ma : MonoidAction M S) (guard : S → Prop) : Prop :=
  ∀ m s, guard s → guard (ma.act m s)

/-- `MonoidGuardInvariant` pushes `guard` forward along every `MonoidReach` arrow. -/
theorem monoidGuardInvariantReach {M : Type u} {S : Type v}
    {ma : MonoidAction M S} {guard : S → Prop}
    (hInv : MonoidGuardInvariant ma guard) {s t : S}
    (hR : MonoidReach ma s t) (hs : guard s) : guard t := by
  obtain ⟨m, hm⟩ := hR
  exact Eq.subst (motive := guard) hm (hInv m s hs)

/-- `MonoidStepEquivariant` lifts directly to finite process reachability `Reach`. -/
theorem monoidStepEquivariantReach {M : Type u} {S : Type v} {A : Type w}
    {ma : MonoidAction M S} {actA : M → A → A} {P : Process S A}
    (hEqv : MonoidStepEquivariant ma actA P) (m : M) {s t : S} (hReach : Reach P s t) :
    Reach P (ma.act m s) (ma.act m t) := by
  have inv : Invariant P (fun x => Reach P (ma.act m s) (ma.act m x)) :=
    fun x a y hStep hx => hx.trans (Reach.ofStep (hEqv m x a y hStep))
  exact inv.reach hReach (Reach.refl P (ma.act m s))

/-- Equivariant morphism between two monoid actions (generalizing `GroupFactorization.EquivHom`). -/
structure MonoidEquivHom {M₁ : Type u} {S₁ : Type v} {M₂ : Type u'} {S₂ : Type v'}
    (ma₁ : MonoidAction M₁ S₁) (ma₂ : MonoidAction M₂ S₂) where
  onMon : M₁ → M₂
  onState : S₁ → S₂
  mapOne : onMon ma₁.mon.one = ma₂.mon.one
  mapMul : ∀ a b, onMon (ma₁.mon.mul a b) = ma₂.mon.mul (onMon a) (onMon b)
  equivariant : ∀ m s, onState (ma₁.act m s) = ma₂.act (onMon m) (onState s)

/-- Every `GroupFactorization.EquivHom` lifts to a `MonoidEquivHom`. -/
def equivHomToMonoidEquivHom
    {G₁ : Type u} {S₁ : Type v} {G₂ : Type u'} {S₂ : Type v'}
    {sys₁ : CarrierGroupSys G₁ S₁} {sys₂ : CarrierGroupSys G₂ S₂}
    (f : EquivHom sys₁ sys₂) :
    MonoidEquivHom (carrierGroupToMonoidAction sys₁) (carrierGroupToMonoidAction sys₂) where
  onMon := f.onGroup
  onState := f.onState
  mapOne := onGroupOne f
  mapMul := f.mapMul
  equivariant := f.equivariant

/-- Every `MonoidEquivHom` preserves forward monoid orbit reachability. -/
theorem monoidEquivHomPreservesReach
    {M₁ : Type u} {S₁ : Type v} {M₂ : Type u'} {S₂ : Type v'}
    {ma₁ : MonoidAction M₁ S₁} {ma₂ : MonoidAction M₂ S₂}
    (f : MonoidEquivHom ma₁ ma₂) {s t : S₁} (hR : MonoidReach ma₁ s t) :
    MonoidReach ma₂ (f.onState s) (f.onState t) := by
  obtain ⟨m, hm⟩ := hR
  refine ⟨f.onMon m, ?_⟩
  calc ma₂.act (f.onMon m) (f.onState s)
      = f.onState (ma₁.act m s) := (f.equivariant m s).symm
    _ = f.onState t := congrArg f.onState hm

/-- Without inverses, `MonoidStepEquivariant` still pulls `ViabilityKernel` BACK from `ma.act m s₀`
to `s₀` whenever `guard` reflects `ma.act m` (reusing `backwardSimTransfersBoxSafe`). -/
theorem monoidActPullsBackViability {M : Type u} {S : Type v} {A : Type w}
    {ma : MonoidAction M S} {actA : M → A → A} {P : Process S A} {guard : S → Prop}
    (hEqv : MonoidStepEquivariant ma actA P) (m : M)
    (hReflect : ∀ s, guard (ma.act m s) → guard s)
    {s₀ : S} (hKern : ViabilityKernel P guard (ma.act m s₀)) :
    ViabilityKernel P guard s₀ := by
  have hBwd : BackwardSim P P (fun t s => t = ma.act m s) := by
    intro x a x' hStep t hRel
    exact ⟨actA m a, ma.act m x',
      Eq.subst (motive := fun z => P.step z (actA m a) (ma.act m x')) hRel.symm
        (hEqv m x a x' hStep), rfl⟩
  exact backwardSimTransfersBoxSafe hBwd
    (fun _ s hRel hG => hReflect s (Eq.subst (motive := guard) hRel hG))
    rfl hKern

/-- Viability transfer across a `MonoidEquivHom` (reusing `backwardSimTransfersBoxSafe`). -/
theorem monoidEquivHomTransfersViability
    {M₁ : Type u} {S₁ : Type v} {M₂ : Type u'} {S₂ : Type v'}
    {A₁ : Type w} {A₂ : Type w}
    {ma₁ : MonoidAction M₁ S₁} {ma₂ : MonoidAction M₂ S₂}
    (f : MonoidEquivHom ma₁ ma₂)
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂}
    {guard₁ : S₁ → Prop} {guard₂ : S₂ → Prop}
    (hFwd : StepForward P₁ P₂ f.onState)
    (hPull : ∀ s, guard₂ (f.onState s) → guard₁ s)
    {s₀ : S₁} (hKern₂ : ViabilityKernel P₂ guard₂ (f.onState s₀)) :
    ViabilityKernel P₁ guard₁ s₀ :=
  dynHomTransfersViability
    (D₁ := ⟨P₁, fun _ => (), guard₁⟩) (D₂ := ⟨P₂, fun _ => (), guard₂⟩)
    ⟨f.onState, id, hFwd, fun _ => rfl, hPull⟩ hKern₂

/-- Viewing a `MonoidAction` itself as a transition system whose actions are monoid elements. -/
def monoidOrbitProcess {M : Type u} {S : Type v} (ma : MonoidAction M S) : Process S M where
  step s m t := t = ma.act m s

theorem monoidOrbitReachIff {M : Type u} {S : Type v} (ma : MonoidAction M S) (s t : S) :
    Reach (monoidOrbitProcess ma) s t ↔ MonoidReach ma s t := by
  constructor
  · intro hReach
    have inv : Invariant (monoidOrbitProcess ma) (MonoidReach ma s) :=
      fun x m y hStep hx => monoidReachTrans ma hx ⟨m, hStep.symm⟩
    exact inv.reach hReach (monoidReachRefl ma s)
  · rintro ⟨m, hm⟩
    exact Reach.ofStep (a := m) hm.symm

/-- For the monoid orbit process itself, forward `MonoidGuardInvariant` yields both an exact
characterization `ViabilityKernel ↔ guard` and forward `MonoidGuardInvariant` of `ViabilityKernel`. -/
theorem monoidOrbitProcessViabilityIff {M : Type u} {S : Type v}
    (ma : MonoidAction M S) {guard : S → Prop}
    (hInv : MonoidGuardInvariant ma guard) :
    (∀ s, ViabilityKernel (monoidOrbitProcess ma) guard s ↔ guard s) ∧
    MonoidGuardInvariant ma (ViabilityKernel (monoidOrbitProcess ma) guard) := by
  have hIff : ∀ s, ViabilityKernel (monoidOrbitProcess ma) guard s ↔ guard s := fun s =>
    ⟨fun hK => hK s (Reach.refl _ _),
     fun hs t hReach => monoidGuardInvariantReach hInv ((monoidOrbitReachIff ma s t).mp hReach) hs⟩
  exact ⟨hIff, fun m s hK => (hIff (ma.act m s)).mpr (hInv m s ((hIff s).mp hK))⟩

/-! ### Sharpness Witness: Irreversible Dissipative Monoid Action -/

/-- Additive monoid `(Nat, +, 0)` (no inverses). -/
def natAddMonoid : MonoidStruct Nat where
  mul := Nat.add
  one := 0
  mulAssoc := Nat.add_assoc
  oneMul := Nat.zero_add
  mulOne := Nat.add_zero

/-- Zero-axiom subtraction associativity: `s - (n + m) = s - n - m`. -/
private theorem natSubSub (s n : Nat) : ∀ m : Nat, s - (n + m) = s - n - m
  | 0 => rfl
  | m + 1 => congrArg Nat.pred (natSubSub s n m)

/-- Dissipative monoid action of `(Nat, +, 0)` on `Nat` by truncated subtraction `m · s := s - m`. -/
def natSubAction : MonoidAction Nat Nat where
  mon := natAddMonoid
  act m s := s - m
  actOne _ := rfl
  actMul m n s := (congrArg (s - ·) (Nat.add_comm m n)).trans (natSubSub s n m)

/-- Guard selecting depleted / safe states (`s = 0`). -/
def natDepletedGuard (s : Nat) : Prop :=
  s = 0

/-- **`monoidOrbitNotSymmetricWitness` (`0`-ax sharpness separation):**
On the dissipative monoid action `natSubAction` (`m · s = s - m` on `natOrderedScale`):
1. Every action step is monotonically non-increasing (`natOrderedScale.le (act m s) s`).
2. `MonoidReach natSubAction` is a preorder (reflexive & transitive), yet NOT symmetric
   (`MonoidReach 2 0` holds, `¬ MonoidReach 0 2`).
3. `natDepletedGuard` satisfies forward `MonoidGuardInvariant`, yet bidirectional
   `guard (m · s) ↔ guard s` FAILS at `m = 2, s = 2` (and `ViabilityKernel` of
   `monoidOrbitProcess natSubAction` holds at `act 2 2 = 0` yet fails at `2`) —
   strictly separating irreversible monoids from `TransformDynamicsBridge.guardInvariantIff`.
4. `natAddMonoid` cannot be extended to any `GroupStruct` (`1` has no left inverse). -/
theorem monoidOrbitNotSymmetricWitness :
    (∀ m s : Nat, natOrderedScale.le (natSubAction.act m s) s) ∧
    (∀ s, MonoidReach natSubAction s s) ∧
    (∀ s t u, MonoidReach natSubAction s t → MonoidReach natSubAction t u →
      MonoidReach natSubAction s u) ∧
    MonoidReach natSubAction 2 0 ∧
    ¬ MonoidReach natSubAction 0 2 ∧
    MonoidGuardInvariant natSubAction natDepletedGuard ∧
    ¬ (∀ m s, natDepletedGuard (natSubAction.act m s) ↔ natDepletedGuard s) ∧
    ViabilityKernel (monoidOrbitProcess natSubAction) natDepletedGuard (natSubAction.act 2 2) ∧
    ¬ ViabilityKernel (monoidOrbitProcess natSubAction) natDepletedGuard 2 ∧
    (¬ ∃ grp : GroupStruct Nat, grp.mul = natAddMonoid.mul ∧ grp.one = natAddMonoid.one) := by
  have hGuardInv : MonoidGuardInvariant natSubAction natDepletedGuard := by
    intro m s hs
    show s - m = 0
    rw [hs]
    exact Nat.zero_sub m
  have hViabIff := (monoidOrbitProcessViabilityIff natSubAction hGuardInv).1
  refine ⟨fun m s => Nat.sub_le s m,
          monoidReachRefl natSubAction,
          fun _ _ _ => monoidReachTrans natSubAction,
          ⟨2, rfl⟩,
          ?_,
          hGuardInv,
          ?_,
          (hViabIff 0).mpr rfl,
          fun hK => Nat.noConfusion ((hViabIff 2).mp hK),
          ?_⟩
  · rintro ⟨m, hm⟩
    have h0 : 0 - m = 0 := Nat.zero_sub m
    exact Nat.noConfusion (hm.symm.trans h0)
  · intro hBi
    exact Nat.noConfusion ((hBi 2 2).mp rfl)
  · rintro ⟨grp, hMul, hOne⟩
    have hInv : grp.inv 1 + 1 = 0 := by
      have h := grp.invMul 1
      rw [hMul, hOne] at h
      exact h
    exact Nat.noConfusion hInv

/-! ## 3. Discrete Semigroup Flow & Conservation (`DiscreteFlow`) -/

/-- Discrete-time semigroup flow generated by iterating a deterministic step map `step : S → S`. -/
structure DiscreteFlow (S : Type u) where
  step : S → S

/-- Iterate `F.step` `n` times. -/
def DiscreteFlow.flow {S : Type u} (F : DiscreteFlow S) : Nat → S → S
  | 0, s => s
  | n + 1, s => F.step (F.flow n s)

theorem DiscreteFlow.flowZero {S : Type u} (F : DiscreteFlow S) (s : S) :
    F.flow 0 s = s :=
  rfl

theorem DiscreteFlow.flowSucc {S : Type u} (F : DiscreteFlow S) (n : Nat) (s : S) :
    F.flow (n + 1) s = F.step (F.flow n s) :=
  rfl

theorem DiscreteFlow.flowStepComm {S : Type u} (F : DiscreteFlow S) (n : Nat) (s : S) :
    F.flow (n + 1) s = F.flow n (F.step s) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg F.step ih

/-- Exact discrete semigroup flow law: `flow (m + n) s = flow m (flow n s)`. -/
theorem DiscreteFlow.flowAdd {S : Type u} (F : DiscreteFlow S) (m n : Nat) (s : S) :
    F.flow (m + n) s = F.flow m (F.flow n s) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    rw [Nat.succ_add]
    exact congrArg F.step ih

/-- Every `DiscreteFlow` is canonically a `MonoidAction` of `(Nat, +, 0)`. -/
def DiscreteFlow.toMonoidAction {S : Type u} (F : DiscreteFlow S) : MonoidAction Nat S where
  mon := natAddMonoid
  act := F.flow
  actOne := F.flowZero
  actMul := F.flowAdd

/-- Underlying deterministic `Process` of a `DiscreteFlow`. -/
def DiscreteFlow.toProcess {S : Type u} (F : DiscreteFlow S) : Process S Unit where
  step s _ t := t = F.step s

/-- View a `DiscreteFlow` with observation and guard as a `DynSys`. -/
def DiscreteFlow.toDynSys {S : Type u} {O : Type v}
    (F : DiscreteFlow S) (obs : S → O) (guard : S → Prop) : DynSys S Unit O where
  proc := F.toProcess
  obs := obs
  guard := guard

/-- Process reachability along `F.toProcess` coincides with `MonoidReach F.toMonoidAction`. -/
theorem DiscreteFlow.flowReachIffMonoidReach {S : Type u} (F : DiscreteFlow S) (s t : S) :
    Reach F.toProcess s t ↔ MonoidReach F.toMonoidAction s t := by
  constructor
  · intro hReach
    have inv : Invariant F.toProcess (fun x => ∃ n, F.flow n s = x) := by
      rintro x _ y hy ⟨n, rfl⟩
      exact ⟨n + 1, hy.symm⟩
    exact inv.reach hReach ⟨0, rfl⟩
  · rintro ⟨n, hn⟩
    have hPath : ∀ k, Reach F.toProcess s (F.flow k s) := by
      intro k
      induction k with
      | zero => exact Reach.refl _ _
      | succ j ih => exact ih.trans (Reach.ofStep (a := ()) rfl)
    exact Eq.subst (motive := Reach F.toProcess s) hn (hPath n)

/-- **Commuting Action Preserves Flow (`0`-ax):**
any transformation `g` commuting with the step generator `F.step` commutes with `F.flow n` for
every `n : Nat`. -/
theorem commutingActionPreservesFlow {S : Type u} (F : DiscreteFlow S) (g : S → S)
    (hComm : ∀ s, g (F.step s) = F.step (g s)) :
    ∀ (n : Nat) (s : S), g (F.flow n s) = F.flow n (g s) := by
  intro n s
  induction n with
  | zero => rfl
  | succ k ih =>
    calc g (F.flow (k + 1) s)
        = g (F.step (F.flow k s)) := rfl
      _ = F.step (g (F.flow k s)) := hComm (F.flow k s)
      _ = F.step (F.flow k (g s)) := congrArg F.step ih
      _ = F.flow (k + 1) (g s) := rfl

/-- Any commuting transformation `g` leaves its fixed-point set `{s | g s = s}` invariant under
`F.flow n` for all `n : Nat`. -/
theorem commutingActionPreservesFixedPoints {S : Type u} (F : DiscreteFlow S) (g : S → S)
    (hComm : ∀ s, g (F.step s) = F.step (g s)) {s : S} (hFix : g s = s) (n : Nat) :
    g (F.flow n s) = F.flow n s :=
  (commutingActionPreservesFlow F g hComm n s).trans (congrArg (F.flow n) hFix)

/-- If a `CarrierGroupSys` commutes with `F.step`, then:
(1) every `g ∈ G` commutes with `F.flow n` for all `n : Nat`;
(2) `F.toProcess` is `StepEquivariant` under `sys`;
(3) every `G`-invariant guard has a `G`-invariant `ViabilityKernel`. -/
theorem commutingGroupActionPreservesFlow {G : Type u} {S : Type v}
    (sys : CarrierGroupSys G S) (F : DiscreteFlow S)
    (hComm : ∀ g s, sys.act g (F.step s) = F.step (sys.act g s)) :
    (∀ g n s, sys.act g (F.flow n s) = F.flow n (sys.act g s)) ∧
    StepEquivariant sys (fun _ a => a) F.toProcess ∧
    (∀ guard : S → Prop, GuardInvariant sys guard →
      GuardInvariant sys (ViabilityKernel F.toProcess guard)) := by
  have hEqv : StepEquivariant sys (fun _ a => a) F.toProcess := by
    intro g s _ t hStep
    show sys.act g t = F.step (sys.act g s)
    exact (congrArg (sys.act g) hStep).trans (hComm g s)
  exact ⟨fun g n s => commutingActionPreservesFlow F (sys.act g) (hComm g) n s,
         hEqv,
         fun _ hG => viabilityKernelInvariant hEqv hG⟩

/-- If `g` commutes with `F.step` and `obs` is `g`-invariant, then `obs` cannot distinguish the
flows of `s` and `g s` at any step `n : Nat`. -/
theorem commutingActionPreservesObsEquiv {S : Type u} {O : Type v}
    (F : DiscreteFlow S) (g : S → S) (obs : S → O)
    (hComm : ∀ s, g (F.step s) = F.step (g s))
    (hObsInv : ∀ s, obs (g s) = obs s) (n : Nat) (s : S) :
    obs (F.flow n (g s)) = obs (F.flow n s) :=
  (congrArg obs (commutingActionPreservesFlow F g hComm n s).symm).trans (hObsInv (F.flow n s))

/-- **Observable Conservation Along `flow n` (`0`-ax):**
any observable constant across one step of `F` is conserved along `F.flow n` for all `n : Nat`. -/
theorem observableConservedAlongFlow {S : Type u} {O : Type v}
    (F : DiscreteFlow S) (obs : S → O)
    (hStepInv : ∀ s, obs (F.step s) = obs s) :
    ∀ (n : Nat) (s : S), obs (F.flow n s) = obs s := by
  intro n s
  induction n with
  | zero => rfl
  | succ k ih =>
    exact (hStepInv (F.flow k s)).trans ih

/-- **Orbit-Constant Observable Conservation (`0`-ax):**
if `obs` is constant along every orbit of a `MonoidAction ma` and every step of `F` remains in
the current `ma`-orbit, then `obs` is conserved along `F.flow n` for all `n : Nat`. -/
theorem orbitConstantConservedWhenStepInOrbit {M : Type u} {S : Type v} {O : Type w}
    (ma : MonoidAction M S) (F : DiscreteFlow S) (obs : S → O)
    (hOrbConst : ∀ m s, obs (ma.act m s) = obs s)
    (hStepInOrb : ∀ s, MonoidReach ma s (F.step s)) :
    ∀ (n : Nat) (s : S), obs (F.flow n s) = obs s :=
  observableConservedAlongFlow F obs fun s =>
    let ⟨m, hm⟩ := hStepInOrb s
    (congrArg obs hm.symm).trans (hOrbConst m s)

/-- For a flow generated by acting with `m₀ : M`, every element `g` commuting with `m₀` preserves
the flow at all times `n`, and every `ma`-orbit-constant observable is conserved along `flow n`. -/
theorem centralizerConservesOrbitFlow {M : Type u} {S : Type v} {O : Type w}
    (ma : MonoidAction M S) (m₀ : M) (obs : S → O)
    (hOrbConst : ∀ m s, obs (ma.act m s) = obs s) :
    let F : DiscreteFlow S := ⟨ma.act m₀⟩
    (∀ g, ma.mon.mul g m₀ = ma.mon.mul m₀ g →
      ∀ n s, ma.act g (F.flow n s) = F.flow n (ma.act g s)) ∧
    (∀ n s, obs (F.flow n s) = obs s) := by
  intro F
  refine ⟨?_, orbitConstantConservedWhenStepInOrbit ma F obs hOrbConst fun s => ⟨m₀, rfl⟩⟩
  intro g hCent
  apply commutingActionPreservesFlow F (ma.act g)
  intro s
  calc ma.act g (ma.act m₀ s)
      = ma.act (ma.mon.mul g m₀) s := (ma.actMul g m₀ s).symm
    _ = ma.act (ma.mon.mul m₀ g) s := congrArg (fun k => ma.act k s) hCent
    _ = ma.act m₀ (ma.act g s) := ma.actMul m₀ g s

/-! ### Positive Companion & Non-Commuting Conservation Counterexample (`ℤ/2` Swap on `Bool × Bool`) -/

/-- `ℤ/2` acting on `Bool × Bool` by coordinate swap (`true ↦ fun (a, b) => (b, a)`). -/
def swapGroupSys : CarrierGroupSys Bool (Bool × Bool) where
  grp := boolXorGroup
  act g p := if g then (p.2, p.1) else p
  actOne _ := rfl
  actMul g h p := by
    cases p with
    | mk a b => cases g <;> cases h <;> rfl

/-- `ℤ/2`-swap-invariant observable: coordinate equality (`a == b`). -/
def swapInvObs (p : Bool × Bool) : Bool :=
  boolXor p.1 p.2 |> Bool.not

/-- Commuting flow on `Bool × Bool`: flips both coordinates simultaneously. -/
def swapCommFlow : DiscreteFlow (Bool × Bool) where
  step p := (!p.1, !p.2)

/-- Non-commuting flow on `Bool × Bool`: clamps the second coordinate to `true`. -/
def swapBreakFlow : DiscreteFlow (Bool × Bool) where
  step p := (p.1, true)

/-- Positive companion on the `ℤ/2` swap action: `swapCommFlow` commutes with swap, preserves
`swapGroupSys.act true`-fixed points, and conserves `swapInvObs` for all `n : Nat` and `s`. -/
theorem swapCommFlowWitness :
    (∀ s, swapInvObs (swapGroupSys.act true s) = swapInvObs s) ∧
    (∀ g n s, swapGroupSys.act g (swapCommFlow.flow n s) =
      swapCommFlow.flow n (swapGroupSys.act g s)) ∧
    (∀ n s, swapInvObs (swapCommFlow.flow n s) = swapInvObs s) ∧
    (∀ n s, swapGroupSys.act true s = s →
      swapGroupSys.act true (swapCommFlow.flow n s) = swapCommFlow.flow n s) := by
  have hObsInv : ∀ s, swapInvObs (swapGroupSys.act true s) = swapInvObs s := by
    intro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  have hComm : ∀ g s, swapGroupSys.act g (swapCommFlow.step s) =
      swapCommFlow.step (swapGroupSys.act g s) := by
    intro g ⟨a, b⟩
    cases g <;> cases a <;> cases b <;> rfl
  have hStepInv : ∀ s, swapInvObs (swapCommFlow.step s) = swapInvObs s := by
    intro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  exact ⟨hObsInv,
         (commutingGroupActionPreservesFlow swapGroupSys swapCommFlow hComm).1,
         observableConservedAlongFlow swapCommFlow swapInvObs hStepInv,
         fun n _ hFix => commutingActionPreservesFixedPoints swapCommFlow
           (swapGroupSys.act true) (hComm true) hFix n⟩

/-- **`nonCommutingBreaksConservation` (`0`-ax counterexample):**
On the exact same `ℤ/2` coordinate-swap action `swapGroupSys` and `swap`-invariant observable
`swapInvObs`, replacing `swapCommFlow` with the non-commuting generator `swapBreakFlow` breaks
EVERY consequence simultaneously at step `n = 1`:
1. `swapGroupSys.act true` fails to commute with `swapBreakFlow.step` at `(false, false)`;
2. the fixed point `(false, false)` escapes the fixed-point set of `swapGroupSys.act true`;
3. `swapInvObs` is NOT conserved along `swapBreakFlow.flow 1 (false, false)`;
4. the symmetric pair `(false, true)` and `swapGroupSys.act true (false, true) = (true, false)`
   evolve to `swapInvObs`-distinguishable states after 1 step. -/
theorem nonCommutingBreaksConservation :
    (∀ s, swapInvObs (swapGroupSys.act true s) = swapInvObs s) ∧
    (swapGroupSys.act true (swapBreakFlow.step (false, false)) ≠
      swapBreakFlow.step (swapGroupSys.act true (false, false))) ∧
    (swapGroupSys.act true (false, false) = (false, false)) ∧
    (swapGroupSys.act true (swapBreakFlow.flow 1 (false, false)) ≠
      swapBreakFlow.flow 1 (false, false)) ∧
    (swapInvObs (swapBreakFlow.flow 1 (false, false)) ≠ swapInvObs (false, false)) ∧
    (swapInvObs (swapBreakFlow.flow 1 (swapGroupSys.act true (false, true))) ≠
      swapInvObs (swapBreakFlow.flow 1 (false, true))) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · intro h
    exact Bool.noConfusion (congrArg Prod.fst h : true = false)
  · intro h
    exact Bool.noConfusion (congrArg Prod.fst h : true = false)
  · intro h
    exact Bool.noConfusion (h : false = true)
  · intro h
    exact Bool.noConfusion (h : true = false)

end Dao.Core.Structure.UnifiedDynamicsBus
