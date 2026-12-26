import Dao.Core.Meta
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Continuation
import Dao.Core.Structure.ProcessTransfer
import Dao.Core.Structure.SelfReferenceBoundary

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Transform–Dynamics Bridge

**Main theorem.** `viabilityKernelInvariantIff`: under a `G`-equivariant transition relation and a
`G`-invariant guard, `ViabilityKernel P guard` is invariant under the group action.
**Main theorem.** `equivHomTransfersViability`: an equivariant homomorphism with forward step
preservation and guard pullback pulls back `ViabilityKernel` from the target to the source.

Constructive `Init`-only theorems on group symmetries, cross-group
equivariant dynamics transfer, surface-to-core convention drift, and one ranked definition graph.

Reuses `Dao.Core.Structure.GroupFactorization` (`GroupStruct`, `CarrierGroupSys`, `EquivHom`,
`KerRel`, `Coim`, `CoimEq`, `Img`, `Gui`, `Qi`, `Shu`, `coimAct`, `imgAct`,
`equivMapImageFactorization`, `kerClosedIffGuiDescent`),
`Dao.Core.Kernel.{Unit, Observation, Fixpoint, FiniteLog, Boundaries, Continuation}`,
`Dao.Core.Communication.CrossModelTransfer`, and `Dao.Core.Structure.SelfReferenceBoundary`.

1. **Group–Dynamics Equivariance & Symmetry-Breaking Fiber Split:**
   - `StepEquivariant`, `GuardInvariant`, `guardInvariantIff`, `stepEquivariantReach`,
     `stepEquivariantBackwardSim`, `viabilityKernelInvariant`, `viabilityKernelInvariantIff`,
     `tripleBodyInvariantOfEquivariant`.
   - Concrete 6-state example of a symmetry-breaking split (`sbSys`, `sbProc`, `sbGuard`, `sbObs`,
     `sbTriple`): dynamics and guard are `ℤ/2`-invariant (hence `ViabilityKernel` is
     `ℤ/2`-invariant), yet `sbObs` breaks `ℤ/2`-equivariance (admits no fiber-respecting target
     group action), induces `Observation.FiberSplit` on `ViabilityKernel` between two currently
     `sbGuard`-safe states, refutes every `sbObs`-closed exact viability certificate
     (`agreeRefutesClosedCert`), and breaks `Unit.Triple.body` `ℤ/2`-invariance.
2. **Transfer of Dynamics Along Cross-Group Homomorphisms:**
   - `StepForward`, `equivHomBackwardSim`, `equivHomTransfersViability` (via
     `CrossModelTransfer.backwardSimTransfersBoxSafe`), `equivHomOrbitViability`,
     `equivHomTransfersOpenFuture` (via `CrossModelTransfer.twoWayTransferPreservesOpenFuture`).
   - Induced `归 ∘ 契 ∘ 属` dynamics (`coimProcess`, `imgProcess`), equivariance under `coimAct`
     and `imgAct`, `equivHomGuiQiShuViabilityChain` (one `BackwardSim` for each of the three maps),
     and `viabilityDescendsAlongGui` (via
     `GroupFactorization.kerClosedIffGuiDescent`).
   - Explicit obstruction witness (`kerConflatesOrbitsPrefixSplit`, `kerConflatesOrbitsNoAlarm`):
     `kerHom` is a genuine `StepForward`-respecting `EquivHom` whose kernel conflates a safe and
     an unsafe `ℤ/2`-orbit, yielding `FiniteLog.PrefixSplit` at every horizon `T : Nat`, defeating
     every sound prefix alarm (`FiniteLog.splitPassesBad` / `FiniteLog.neverCertified`), and
     refuting `kerClosedIffGuiDescent` for `ViabilityKernel`.
3. **Surface Forms with a Convention; One Ranked Graph and One Diagonal, Side by Side:**
   - `SurfaceWithConv`, `surfaceDriftRefutesFaceSummary` (general theorem linking shared kernel face
     with divergent `Continuation.after` to `Observation.FiberSplit`,
     `¬ Observation.ExactSummary`, `¬ Continuation.Same`, `Observation.agreeRefutesClosedCert`, and
     horizon-`0` `FiniteLog.PrefixSplit` / `FiniteLog.exactRange`).
   - Concrete witness `g2SurfaceDriftAsFiberSplit` (identical kernel face and identical immediate
     query, divergent continuation under different conventions) paired with positive widening
     companion `g2SurfaceWidenedCertifies` (via `Observation.wideningRefinesSeparates`).
   - Facts about one ranked graph and, apart from them, about one diagonal. No theorem links them.
     From `SelfReferenceBoundary` they use `wenNativeStratumRanked`, `wenNativeStratumWellFounded`,
     and `noTotalSelfTruthPredicate`:
     `wenStratumCertRequiresNextRank`, `selfCertDestroysStratification`,
     `wenStratumUniqueFromXingMing`, `stratumGraphAndDiagonalFacts`, and
     `nextStratumTruthPredicateWitness`.

Not proved (Rule 2): that any empirical runtime or human language system realizes a given
`CarrierGroupSys`, `StepEquivariant`, `StepForward`, or `SurfaceWithConv`.
-/

namespace Dao.Core.Structure.TransformDynamicsBridge

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Structure.ProcessTransfer
open Dao.Core.Structure.GroupFactorization
open Dao.Core.Structure.SelfReferenceBoundary

universe u v w z u' v' w'

/-! ## 1. Group–Dynamics Equivariance & Symmetry-Breaking Fiber Split -/

section GroupEquivariance

variable {G : Type u} {S : Type v} {A : Type w} {O : Type z}

/-- Action-parametrized `G`-equivariance of a transition system `P` on a `CarrierGroupSys`.
Every step `s —a→ t` maps under `g ∈ G` to a step `g·s —(actA g a)→ g·t`.
(Note: `actA` need not even be invertible for `Reach` / `ViabilityKernel` invariance below.) -/
def StepEquivariant (sys : CarrierGroupSys G S) (actA : G → A → A) (P : Process S A) : Prop :=
  ∀ g s a t, P.step s a t → P.step (sys.act g s) (actA g a) (sys.act g t)

/-- `G`-invariance of a state predicate / guard on a `CarrierGroupSys`. -/
def GuardInvariant (sys : CarrierGroupSys G S) (guard : S → Prop) : Prop :=
  ∀ g s, guard s → guard (sys.act g s)

/-- Helper: acting by `g⁻¹` then `g` recovers the original state. -/
theorem actMulInvCancel (sys : CarrierGroupSys G S) (g : G) (s : S) :
    sys.act g (sys.act (sys.grp.inv g) s) = s :=
  (sys.actMul g (sys.grp.inv g) s).symm.trans
    ((congrArg (fun k => sys.act k s) (sys.grp.mulInv g)).trans (sys.actOne s))

/-- Helper: acting by `g` then `g⁻¹` recovers the original state. -/
theorem actInvMulCancel (sys : CarrierGroupSys G S) (g : G) (s : S) :
    sys.act (sys.grp.inv g) (sys.act g s) = s :=
  (sys.actMul (sys.grp.inv g) g s).symm.trans
    ((congrArg (fun k => sys.act k s) (sys.grp.invMul g)).trans (sys.actOne s))

/-- Because `G` is a group, forward `GuardInvariant` implies full bidirectional invariance. -/
theorem guardInvariantIff {sys : CarrierGroupSys G S} {guard : S → Prop}
    (hGuard : GuardInvariant sys guard) (g : G) (s : S) :
    guard (sys.act g s) ↔ guard s :=
  ⟨fun h => Eq.subst (motive := guard) (actInvMulCancel sys g s) (hGuard (sys.grp.inv g) _ h),
   hGuard g s⟩

/-- `StepEquivariant` lifts directly to finite reachability `Reach`. -/
theorem stepEquivariantReach {sys : CarrierGroupSys G S} {actA : G → A → A} {P : Process S A}
    (hEqv : StepEquivariant sys actA P) (g : G) {s t : S} (hReach : Reach P s t) :
    Reach P (sys.act g s) (sys.act g t) := by
  have inv : Invariant P (fun x => Reach P (sys.act g s) (sys.act g x)) :=
    fun x a y hStep hx => hx.trans (Reach.ofStep (hEqv g x a y hStep))
  exact inv.reach hReach (Reach.refl P (sys.act g s))

/-- Every group element `g` induces a `CrossModelTransfer.BackwardSim` from `P` to itself along
the action graph `R s x := x = sys.act g s`. -/
theorem stepEquivariantBackwardSim {sys : CarrierGroupSys G S} {actA : G → A → A} {P : Process S A}
    (hEqv : StepEquivariant sys actA P) (g : G) :
    BackwardSim P P (fun s x => x = sys.act g s) := by
  intro x a x' hStep s hRel
  refine ⟨actA (sys.grp.inv g) a, sys.act (sys.grp.inv g) x', ?_, ?_⟩
  · have hBack : P.step (sys.act (sys.grp.inv g) x) (actA (sys.grp.inv g) a)
        (sys.act (sys.grp.inv g) x') := hEqv (sys.grp.inv g) x a x' hStep
    have hEqS : sys.act (sys.grp.inv g) x = s :=
      (congrArg (sys.act (sys.grp.inv g)) hRel).trans (actInvMulCancel sys g s)
    exact Eq.subst (motive := fun u => P.step u (actA (sys.grp.inv g) a)
      (sys.act (sys.grp.inv g) x')) hEqS hBack
  · exact (actMulInvCancel sys g x').symm

/-- **`G`-Invariance of `ViabilityKernel` (`0`-ax):**
under a `G`-equivariant process and a `G`-invariant guard, `ViabilityKernel P guard` is
`G`-invariant. Proved by reusing `CrossModelTransfer.backwardSimTransfersBoxSafe`. -/
theorem viabilityKernelInvariant {sys : CarrierGroupSys G S} {actA : G → A → A}
    {P : Process S A} {guard : S → Prop}
    (hEqv : StepEquivariant sys actA P) (hGuard : GuardInvariant sys guard) :
    GuardInvariant sys (ViabilityKernel P guard) := by
  intro g s hKern
  exact backwardSimTransfersBoxSafe (stepEquivariantBackwardSim hEqv g)
    (fun s' x' hRel hG => Eq.subst (motive := guard) hRel.symm (hGuard g s' hG))
    rfl hKern

/-- Bidirectional `G`-invariance of `ViabilityKernel`. -/
theorem viabilityKernelInvariantIff {sys : CarrierGroupSys G S} {actA : G → A → A}
    {P : Process S A} {guard : S → Prop}
    (hEqv : StepEquivariant sys actA P) (hGuard : GuardInvariant sys guard)
    (g : G) (s : S) :
    ViabilityKernel P guard (sys.act g s) ↔ ViabilityKernel P guard s :=
  guardInvariantIff (viabilityKernelInvariant hEqv hGuard) g s

/-- If a window `T.window` preserves fibers under `G` (for instance, whenever `T.window` is an
`EquivHom` into a target `CarrierGroupSys`), then `Unit.Triple.body` is also `G`-invariant. -/
theorem tripleBodyInvariantOfEquivariant {sys : CarrierGroupSys G S} {actA : G → A → A}
    (T : Triple S A O)
    (hEqv : StepEquivariant sys actA T.proc)
    (hGuard : GuardInvariant sys T.guard)
    (hWin : ∀ g s t, T.window s = T.window t → T.window (sys.act g s) = T.window (sys.act g t)) :
    GuardInvariant sys T.body := by
  intro g s hBody
  have hInv : ∀ x, T.body (sys.act (sys.grp.inv g) x) → T.body x := by
    refine T.bodyLargest (K := fun x => T.body (sys.act (sys.grp.inv g) x)) ⟨?_, ?_⟩ ?_
    · intro x hx
      have hLive := T.bodyCert.1.within _ hx
      have hG : T.guard x :=
        Eq.subst (motive := T.guard) (actMulInvCancel sys g x) (hGuard g _ hLive.1)
      have hStep : CanStep T.proc x := by
        obtain ⟨a, t, hSt⟩ := hLive.2
        exact ⟨actA g a, sys.act g t,
          Eq.subst (motive := fun u => T.proc.step u (actA g a) (sys.act g t))
            (actMulInvCancel sys g x) (hEqv g _ a t hSt)⟩
      exact ⟨hG, hStep⟩
    · intro x a y hSt hx
      exact T.bodyCert.1.closed _ (actA (sys.grp.inv g) a) _
        (hEqv (sys.grp.inv g) x a y hSt) hx
    · intro x hx y hEq
      exact T.bodyCert.2 _ hx _ (hWin (sys.grp.inv g) x y hEq)
  exact hInv (sys.act g s)
    (Eq.subst (motive := T.body) (actInvMulCancel sys g s).symm hBody)

/-- Window fiber-preservation follows automatically from any `GroupFactorization.EquivHom`. -/
theorem equivHomPreservesWindowFibers {G₂ : Type u'} {sys : CarrierGroupSys G S}
    {sysO : CarrierGroupSys G₂ O} (q : EquivHom sys sysO) :
    ∀ g s t, q.onState s = q.onState t → q.onState (sys.act g s) = q.onState (sys.act g t) :=
  (kerRelActCongruence q).2.2.2

end GroupEquivariance

/-! ### Example of a Symmetry-Breaking Fiber Split (`ℤ/2` on `Bool × SbPhase`) -/

/-- Three dynamical phases: `good` loops safely, `warn` is currently safe but steps to `bad`,
`bad` violates the guard and loops. -/
inductive SbPhase where
  | good
  | warn
  | bad

/-- `ℤ/2` acting on `Bool × SbPhase` by flipping the symmetry bit `Prod.fst` and fixing phase. -/
def sbSys : CarrierGroupSys Bool (Bool × SbPhase) where
  grp := boolXorGroup
  act g s := (boolXor g s.1, s.2)
  actOne _ := rfl
  actMul g h s := by
    cases s with
    | mk side ph =>
      cases g <;> cases h <;> cases side <;> rfl

/-- Transition system preserving `side`, keeping `good` at `good`, and sending `warn`/`bad` to `bad`. -/
def sbProc : Process (Bool × SbPhase) Unit where
  step s _ t :=
    t.1 = s.1 ∧
    match s.2 with
    | .good => t.2 = .good
    | .warn => t.2 = .bad
    | .bad => t.2 = .bad

/-- `ℤ/2`-invariant guard: phase is not `bad`. -/
def sbGuard (s : Bool × SbPhase) : Prop :=
  match s.2 with
  | .good => True
  | .warn => True
  | .bad => False

/-- Symmetry-breaking observation: isolates `(false, .good)` as `false` and merges all other
states (including `(true, .good)` and `(true, .warn)`) into `true`. -/
def sbObs : Bool × SbPhase → Bool
  | (false, .good) => false
  | _ => true

/-- Bundled `Unit.Triple` for the symmetry-breaking witness. -/
def sbTriple : Triple (Bool × SbPhase) Unit Bool where
  proc := sbProc
  window := sbObs
  guard := sbGuard

theorem sbProcEquivariant : StepEquivariant sbSys (fun _ a => a) sbProc := by
  intro g s _ t hStep
  refine ⟨?_, hStep.2⟩
  show boolXor g t.1 = boolXor g s.1
  exact congrArg (boolXor g) hStep.1

theorem sbGuardInvariant : GuardInvariant sbSys sbGuard := by
  intro _ _ hG
  exact hG

/-- Positive witness: `(side, .good)` lies in `ViabilityKernel sbProc sbGuard`. -/
theorem sbGoodViable (side : Bool) : ViabilityKernel sbProc sbGuard (side, .good) := by
  have hInv : Invariant sbProc (fun s => s.2 = .good) := by
    intro s _ t hStep hs
    cases s with
    | mk sd ph =>
      cases ph with
      | good => exact hStep.2
      | warn => cases hs
      | bad => cases hs
  intro t hReach
  have ht : t.2 = .good := hInv.reach hReach rfl
  cases t with
  | mk _ ph =>
    cases ph with
    | good => trivial
    | warn => cases ht
    | bad => cases ht

/-- Negative witness: `(side, .warn)` is currently `sbGuard`-safe yet NOT viable. -/
theorem sbWarnNotViable (side : Bool) : ¬ ViabilityKernel sbProc sbGuard (side, .warn) := by
  intro hKern
  exact hKern (side, .bad) (Reach.ofStep (a := ()) ⟨rfl, rfl⟩)

/-- **Symmetry-Breaking Fiber Split (`0`-ax witness):**
1. Dynamics `sbProc` and guard `sbGuard` are `ℤ/2`-invariant.
2. Consequently `ViabilityKernel sbProc sbGuard` IS `ℤ/2`-invariant.
3. Observation `sbObs` breaks `ℤ/2`-equivariance (no target `CarrierGroupSys` action makes it an
   `EquivHom`, because it collapses distinct fibers after applying `g = true`).
4. `sbObs` induces `Observation.FiberSplit` on `ViabilityKernel sbProc sbGuard` between two
   currently `sbGuard`-safe states `(true, .good)` and `(true, .warn)`.
5. No `sbObs`-closed certificate is both sound and complete for `ViabilityKernel sbProc sbGuard`.
6. Even `Unit.Triple.body` breaks `ℤ/2`-invariance: `(false, .good) ∈ body`, yet
   `sbSys.act true (false, .good) = (true, .good) ∉ body`. -/
theorem symmetryBreakingFiberSplit :
    StepEquivariant sbSys (fun _ a => a) sbProc ∧
    GuardInvariant sbSys sbGuard ∧
    GuardInvariant sbSys (ViabilityKernel sbProc sbGuard) ∧
    (¬ ∃ (G₂ : Type) (sysO : CarrierGroupSys G₂ Bool) (hom : EquivHom sbSys sysO),
        hom.onState = sbObs) ∧
    sbGuard (true, .good) ∧ sbGuard (true, .warn) ∧
    FiberSplit sbObs (ViabilityKernel sbProc sbGuard) ∧
    (∀ cert : Bool × SbPhase → Prop,
      Closed (fun x y => sbObs x = sbObs y) cert →
      ¬ ((∀ s, ViabilityKernel sbProc sbGuard s → cert s) ∧
         (∀ s, cert s → ViabilityKernel sbProc sbGuard s))) ∧
    sbTriple.body (false, .good) ∧
    ¬ sbTriple.body (sbSys.act true (false, .good)) := by
  have hViabInv := viabilityKernelInvariant sbProcEquivariant sbGuardInvariant
  have hSplit : FiberSplit sbObs (ViabilityKernel sbProc sbGuard) :=
    ⟨(true, .good), (true, .warn), rfl, sbGoodViable true, sbWarnNotViable true⟩
  refine ⟨sbProcEquivariant, sbGuardInvariant, hViabInv, ?_, trivial, trivial, hSplit, ?_, ?_, ?_⟩
  · rintro ⟨G₂, sysO, hom, hState⟩
    have hSameAfter : sbObs (sbSys.act true (false, .good)) =
        sbObs (sbSys.act true (false, .warn)) := rfl
    have hHomAfter : hom.onState (sbSys.act true (false, .good)) =
        hom.onState (sbSys.act true (false, .warn)) := by
      rw [hState]
      exact hSameAfter
    have hInv := (kerRelActCongruence hom).2.2.2 (sbSys.grp.inv true)
      (sbSys.act true (false, .good)) (sbSys.act true (false, .warn)) hHomAfter
    change hom.onState (sbSys.act (sbSys.grp.inv true) (sbSys.act true (false, .good))) =
        hom.onState (sbSys.act (sbSys.grp.inv true) (sbSys.act true (false, .warn))) at hInv
    rw [actInvMulCancel sbSys true (false, .good),
        actInvMulCancel sbSys true (false, .warn), hState] at hInv
    exact Bool.noConfusion (hInv : false = true)
  · intro cert hClosed
    exact (agreeRefutesClosedCert (Agree := fun x y => sbObs x = sbObs y)
      (PropU := ViabilityKernel sbProc sbGuard)
      (u₁ := (true, .good)) (u₂ := (true, .warn))
      rfl (sbGoodViable true) (sbWarnNotViable true) cert hClosed).2.2
  · refine sbTriple.bodyLargest (K := fun s => s = (false, .good)) ⟨?_, ?_⟩ ?_ (false, .good) rfl
    · intro s hs
      rw [hs]
      exact ⟨trivial, ⟨(), (false, .good), rfl, rfl⟩⟩
    · intro s _ t hStep hs
      rw [hs] at hStep
      cases s with
      | mk sd ph =>
        cases t with
        | mk td tph =>
          have h1 : td = false := hStep.1
          have h2 : tph = .good := hStep.2
          rw [h1, h2]
    · intro s hs t hEq
      rw [hs] at hEq
      cases t with
      | mk sd ph =>
        cases sd with
        | false =>
          cases ph with
          | good => rfl
          | warn => exact Bool.noConfusion (hEq : false = true)
          | bad => exact Bool.noConfusion (hEq : false = true)
        | true =>
          exact Bool.noConfusion (hEq : false = true)
  · intro hBody
    have hBad : sbTriple.body (true, .bad) :=
      sbTriple.bodyCert.1.closed (true, .warn) () (true, .bad) ⟨rfl, rfl⟩
        (sbTriple.bodyCert.2 (true, .good) hBody (true, .warn) rfl)
    exact (sbTriple.bodyCert.1.within (true, .bad) hBad).1

/-! ## 2. Transfer of Dynamics Along Cross-Group Homomorphisms -/

section CrossGroupTransfer

variable {G₁ : Type u} {S₁ : Type v} {G₂ : Type w} {S₂ : Type z}
  {A₁ : Type u'} {A₂ : Type u'}
  {sys₁ : CarrierGroupSys G₁ S₁} {sys₂ : CarrierGroupSys G₂ S₂}

/-- State-map forward step preservation from `P₁` into `P₂` along `proj : S₁ → S₂`. -/
def StepForward (P₁ : Process S₁ A₁) (P₂ : Process S₂ A₂) (proj : S₁ → S₂) : Prop :=
  ∀ s a s', P₁.step s a s' → ∃ b, P₂.step (proj s) b (proj s')

/-- A `StepForward`-respecting `EquivHom` yields a `CrossModelTransfer.BackwardSim` along
the graph relation `R s₂ s₁ := s₂ = f.onState s₁`. -/
theorem equivHomBackwardSim (f : EquivHom sys₁ sys₂)
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂}
    (hFwd : StepForward P₁ P₂ f.onState) :
    BackwardSim P₁ P₂ (fun s₂ s₁ => s₂ = f.onState s₁) := by
  intro x a x' hStep s₂ hRel
  obtain ⟨b, hP2⟩ := hFwd x a x' hStep
  exact ⟨b, f.onState x', Eq.subst (motive := fun u => P₂.step u b (f.onState x')) hRel.symm hP2, rfl⟩

/-- **Cross-Group Viability Transfer (`0`-ax):**
reuses `CrossModelTransfer.backwardSimTransfersBoxSafe` directly over an `EquivHom`. -/
theorem equivHomTransfersViability (f : EquivHom sys₁ sys₂)
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂}
    {guard₁ : S₁ → Prop} {guard₂ : S₂ → Prop}
    (hFwd : StepForward P₁ P₂ f.onState)
    (hPull : ∀ s, guard₂ (f.onState s) → guard₁ s)
    {s₀ : S₁} (hKern₂ : ViabilityKernel P₂ guard₂ (f.onState s₀)) :
    ViabilityKernel P₁ guard₁ s₀ :=
  backwardSimTransfersBoxSafe (equivHomBackwardSim f hFwd)
    (fun _ s₁ hRel hG => hPull s₁ (Eq.subst (motive := guard₂) hRel hG))
    rfl hKern₂

/-- **Orbit Viability Transfer Across Groups (`0`-ax):**
when `P₂` is `G₂`-equivariant and `guard₂` is `G₂`-invariant, viability of `f.onState s₀`
transfers to the entire `G₁`-orbit of `s₀` in `S₁`, and to every state sharing a `KerRel f` fiber
with any element of that orbit. -/
theorem equivHomOrbitViability (f : EquivHom sys₁ sys₂)
    {actA₂ : G₂ → A₂ → A₂}
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂}
    {guard₁ : S₁ → Prop} {guard₂ : S₂ → Prop}
    (hFwd : StepForward P₁ P₂ f.onState)
    (hEqv₂ : StepEquivariant sys₂ actA₂ P₂)
    (hGuard₂ : GuardInvariant sys₂ guard₂)
    (hPull : ∀ s, guard₂ (f.onState s) → guard₁ s)
    {s₀ : S₁} (hKern₂ : ViabilityKernel P₂ guard₂ (f.onState s₀))
    (g : G₁) {t : S₁} (hFib : KerRel f t (sys₁.act g s₀)) :
    ViabilityKernel P₁ guard₁ t := by
  have hAtOrbit : ViabilityKernel P₂ guard₂ (f.onState (sys₁.act g s₀)) :=
    Eq.subst (motive := ViabilityKernel P₂ guard₂) (f.equivariant g s₀).symm
      (viabilityKernelInvariant hEqv₂ hGuard₂ (f.onGroup g) (f.onState s₀) hKern₂)
  have hAtT : ViabilityKernel P₂ guard₂ (f.onState t) :=
    Eq.subst (motive := ViabilityKernel P₂ guard₂) hFib.symm hAtOrbit
  exact equivHomTransfersViability f hFwd hPull hAtT

/-- Induced `OpenFuture` transfer along an `EquivHom` when target steps also lift back along
`f.onState` (`CrossModelTransfer.twoWayTransferPreservesOpenFuture`). -/
theorem equivHomTransfersOpenFuture (f : EquivHom sys₁ sys₂)
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂}
    {Safe₁ Rec₁ : S₁ → Prop} {Safe₂ Rec₂ : S₂ → Prop}
    (hFwd : StepForward P₁ P₂ f.onState)
    (hLift : ForwardTransport P₂ P₁ (fun s₂ s₁ => s₂ = f.onState s₁))
    (hSafePull : ∀ s, Safe₂ (f.onState s) → Safe₁ s)
    (hRecPull : ∀ s, Rec₂ (f.onState s) → Rec₁ s)
    {s₀ : S₁} (hOpen₂ : OpenFuture P₂ Safe₂ Rec₂ (f.onState s₀)) :
    OpenFuture P₁ Safe₁ Rec₁ s₀ :=
  twoWayTransferPreservesOpenFuture (equivHomBackwardSim f hFwd) hLift
    (fun _ s hRel hS => hSafePull s (Eq.subst (motive := Safe₂) hRel hS))
    (fun _ s hRel hR => hRecPull s (Eq.subst (motive := Rec₂) hRel hR))
    rfl hOpen₂

/-! ### Induced Dynamics on `归 ∘ 契 ∘ 属` (`Coim f` and `Img f`) -/

/-- Quotient process induced on `Coim f` via `KerRel f`. -/
def coimProcess (f : EquivHom sys₁ sys₂) (P₁ : Process S₁ A₁) : Process (Coim f) A₁ where
  step c a d := ∃ s t, KerRel f s c.rep ∧ P₁.step s a t ∧ KerRel f t d.rep

/-- Sub-process induced on `Img f` by restricting `P₂`. -/
def imgProcess (f : EquivHom sys₁ sys₂) (P₂ : Process S₂ A₂) : Process (Img f) A₂ where
  step y b y' := P₂.step y.val b y'.val

/-- The coimage quotient process is `G₁`-equivariant under `coimAct f` whenever `P₁` is
`G₁`-equivariant (using `GroupFactorization.kerRelActCongruence`). -/
theorem coimProcessEquivariant (f : EquivHom sys₁ sys₂) {actA₁ : G₁ → A₁ → A₁}
    {P₁ : Process S₁ A₁} (hEqv : StepEquivariant sys₁ actA₁ P₁) :
    ∀ g c a d, (coimProcess f P₁).step c a d →
      (coimProcess f P₁).step (coimAct f g c) (actA₁ g a) (coimAct f g d) := by
  intro g c a d ⟨s, t, hs, hStep, ht⟩
  have hCong := (kerRelActCongruence f).2.2.2
  exact ⟨sys₁.act g s, sys₁.act g t, hCong g s c.rep hs, hEqv g s a t hStep, hCong g t d.rep ht⟩

/-- The image process is `im(onGroup)`-equivariant under `imgAct f` whenever `P₂` is
`G₂`-equivariant. -/
theorem imgProcessEquivariant (f : EquivHom sys₁ sys₂) {actA₂ : G₂ → A₂ → A₂}
    {P₂ : Process S₂ A₂} (hEqv : StepEquivariant sys₂ actA₂ P₂) :
    ∀ g y b y', (imgProcess f P₂).step y b y' →
      (imgProcess f P₂).step (imgAct f g y) (actA₂ (f.onGroup g) b) (imgAct f g y') :=
  fun g y b y' hStep => hEqv (f.onGroup g) y.val b y'.val hStep

/-- **`归 ∘ 契 ∘ 属` Viability Transfer Chain (`0`-ax):**
`Gui`, `Qi`, and `Shu` each carry a `BackwardSim`, so viability transfers along
`P₂ ──Shu──→ imgProcess f P₂ ──Qi──→ coimProcess f P₁ ──Gui──→ P₁`, and agrees with the direct
transfer along `f.onState`. -/
theorem equivHomGuiQiShuViabilityChain (f : EquivHom sys₁ sys₂)
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂}
    (hFwd : StepForward P₁ P₂ f.onState) :
    BackwardSim P₁ (coimProcess f P₁) (fun c s => CoimEq f c (Gui f s)) ∧
    BackwardSim (coimProcess f P₁) (imgProcess f P₂) (fun y c => y = Qi f c) ∧
    BackwardSim (imgProcess f P₂) P₂ (fun s₂ y => s₂ = Shu f y) ∧
    (∀ (guard₂ : S₂ → Prop) (s₀ : S₁),
      ViabilityKernel P₂ guard₂ (f.onState s₀) →
      ViabilityKernel (imgProcess f P₂) (fun y => guard₂ (Shu f y)) (Qi f (Gui f s₀)) ∧
      ViabilityKernel (coimProcess f P₁) (fun c => guard₂ (Shu f (Qi f c))) (Gui f s₀) ∧
      ViabilityKernel P₁ (fun s => guard₂ (f.onState s)) s₀) := by
  have hGui : BackwardSim P₁ (coimProcess f P₁) (fun c s => CoimEq f c (Gui f s)) :=
    fun x a x' hStep _ hRel => ⟨a, Gui f x', ⟨x, x', hRel.symm, hStep, rfl⟩, rfl⟩
  have hQi : BackwardSim (coimProcess f P₁) (imgProcess f P₂) (fun y c => y = Qi f c) := by
    rintro c a d ⟨s, t, hs, hStep, ht⟩ y hRel
    obtain ⟨b, hP2⟩ := hFwd s a t hStep
    have hSrc : f.onState s = y.val := hs.trans (congrArg Subtype.val hRel.symm)
    have hDst : f.onState t = (Qi f d).val := ht
    refine ⟨b, Qi f d, ?_, rfl⟩
    exact Eq.subst (motive := fun u => P₂.step u b (Qi f d).val) hSrc
      (Eq.subst (motive := fun v => P₂.step (f.onState s) b v) hDst hP2)
  have hShu : BackwardSim (imgProcess f P₂) P₂ (fun s₂ y => s₂ = Shu f y) := by
    intro y b y' hStep s₂ hRel
    exact ⟨b, y'.val, Eq.subst (motive := fun u => P₂.step u b y'.val) hRel.symm hStep, rfl⟩
  refine ⟨hGui, hQi, hShu, ?_⟩
  intro guard₂ s₀ hKern₂
  have hImg : ViabilityKernel (imgProcess f P₂) (fun y => guard₂ (Shu f y)) (Qi f (Gui f s₀)) :=
    backwardSimTransfersBoxSafe hShu
      (fun _ _ hRel hG => Eq.subst (motive := guard₂) hRel hG) rfl hKern₂
  have hCoim : ViabilityKernel (coimProcess f P₁) (fun c => guard₂ (Shu f (Qi f c))) (Gui f s₀) :=
    backwardSimTransfersBoxSafe hQi
      (fun _ _ hRel hG => Eq.subst (motive := fun y => guard₂ (Shu f y)) hRel hG) rfl hImg
  have hSrc : ViabilityKernel P₁ (fun s => guard₂ (f.onState s)) s₀ :=
    backwardSimTransfersBoxSafe hGui
      (fun _ _ hRel hG => Eq.subst (motive := guard₂) hRel hG) rfl hCoim
  exact ⟨hImg, hCoim, hSrc⟩

/-- Any viability kernel lifted along `f.onState` descends along `归` (`kerClosedIffGuiDescent`). -/
theorem viabilityDescendsAlongGui (f : EquivHom sys₁ sys₂) (guard₂ : S₂ → Prop)
    (P₂ : Process S₂ A₂) :
    ∃ d : S₂ → Prop, ∀ s, ViabilityKernel P₂ guard₂ (f.onState s) ↔ d (f.onState s) :=
  (kerClosedIffGuiDescent f (fun s => ViabilityKernel P₂ guard₂ (f.onState s))).mpr
    fun _ _ hKer => Eq.subst (motive := fun y => ViabilityKernel P₂ guard₂ _ ↔
      ViabilityKernel P₂ guard₂ y) hKer Iff.rfl

end CrossGroupTransfer

/-! ### Explicit Obstruction: `ker(f)` Conflates Safe & Unsafe Orbits (`FiniteLog.PrefixSplit`) -/

/-- Alternating Boolean bit stream (`false, true, false, true, ...`) avoiding `%` and `propext`. -/
def altBit : Nat → Bool
  | 0 => false
  | n + 1 => !altBit n

/-- Source system: `ℤ/2` acting on `Bool × Bool` = `(side, safeOrbit)` by flipping `side`. -/
def kerSrcSys : CarrierGroupSys Bool (Bool × Bool) where
  grp := boolXorGroup
  act g s := (boolXor g s.1, s.2)
  actOne _ := rfl
  actMul g h s := by
    cases s with
    | mk sd ok => cases g <;> cases h <;> cases sd <;> rfl

/-- Target system: `ℤ/2` acting on `Bool` = `side` by `boolXor`. -/
def kerTgtSys : CarrierGroupSys Bool Bool := boolSys

/-- Equivariant projection forgetting the orbit safety tag `Prod.snd`. -/
def kerHom : EquivHom kerSrcSys kerTgtSys where
  onGroup g := g
  onState s := s.1
  mapMul _ _ := rfl
  equivariant _ _ := rfl

/-- Source process: flips `side` and preserves orbit safety tag `Prod.snd`. -/
def kerSrcProc : Process (Bool × Bool) Unit where
  step s _ t := t.1 = !s.1 ∧ t.2 = s.2

/-- Target process: flips `side`. -/
def kerTgtProc : Process Bool Unit where
  step s _ t := t = !s

/-- Source guard: true iff on the safe orbit (`s.2 = true`). -/
def kerSrcGuard (s : Bool × Bool) : Prop :=
  s.2 = true

/-- Admitted trajectory predicate: follows `kerSrcProc` at every step. -/
def kerAdmitted (tr : Nat → Bool × Bool) : Prop :=
  ∀ n, kerSrcProc.step (tr n) () (tr (n + 1))

/-- Forever-safe trajectory predicate. -/
def kerSafeTraj (tr : Nat → Bool × Bool) : Prop :=
  ∀ n, kerSrcGuard (tr n)

/-- Prefix observed through `kerHom.onState` (`streamPrefix` of projected states). -/
def kerObsPrefix (T : Nat) (tr : Nat → Bool × Bool) : List Bool :=
  streamPrefix T (fun n => kerHom.onState (tr n))

/-- Safe-orbit alternating trajectory. -/
def kerSafeOrbTraj (n : Nat) : Bool × Bool :=
  (altBit n, true)

/-- Unsafe-orbit alternating trajectory sharing every `kerHom` reading with `kerSafeOrbTraj`. -/
def kerUnsafeOrbTraj (n : Nat) : Bool × Bool :=
  (altBit n, false)

theorem kerHomRespectsEquivarianceAndStep :
    StepEquivariant kerSrcSys (fun _ a => a) kerSrcProc ∧
    GuardInvariant kerSrcSys kerSrcGuard ∧
    StepForward kerSrcProc kerTgtProc kerHom.onState := by
  refine ⟨?_, fun _ _ h => h, fun _ _ _ h => ⟨(), h.1⟩⟩
  intro g s _ t hStep
  refine ⟨?_, hStep.2⟩
  show boolXor g t.1 = !(boolXor g s.1)
  rw [hStep.1]
  cases g <;> cases s.1 <;> rfl

/-- `kerHom` conflates the safe orbit `{(s, true)}` with the unsafe orbit `{(s, false)}`, so
`ViabilityKernel kerSrcProc kerSrcGuard` does NOT descend along `归` (`kerClosedIffGuiDescent`),
and `kerObsPrefix` suffers `FiniteLog.PrefixSplit` at EVERY horizon `T : Nat`. -/
theorem kerConflatesOrbitsPrefixSplit :
    KerRel kerHom (false, true) (false, false) ∧
    ViabilityKernel kerSrcProc kerSrcGuard (false, true) ∧
    ¬ ViabilityKernel kerSrcProc kerSrcGuard (false, false) ∧
    (¬ ∃ d : Bool → Prop, ∀ s, ViabilityKernel kerSrcProc kerSrcGuard s ↔ d (kerHom.onState s)) ∧
    (∀ T : Nat, PrefixSplit kerObsPrefix kerAdmitted kerSafeTraj T) := by
  have hViabSafe : ViabilityKernel kerSrcProc kerSrcGuard (false, true) := by
    have hInv : Invariant kerSrcProc kerSrcGuard := fun _ _ _ hStep hs => hStep.2.trans hs
    exact fun t hReach => hInv.reach hReach rfl
  have hNotViabUnsafe : ¬ ViabilityKernel kerSrcProc kerSrcGuard (false, false) :=
    fun hKern => Bool.noConfusion (hKern (false, false) (Reach.refl _ _) : false = true)
  refine ⟨rfl, hViabSafe, hNotViabUnsafe, ?_, ?_⟩
  · intro hDesc
    have hFib := (kerClosedIffGuiDescent kerHom (ViabilityKernel kerSrcProc kerSrcGuard)).mp hDesc
    exact hNotViabUnsafe ((hFib (false, true) (false, false) rfl).mp hViabSafe)
  · intro T
    exact ⟨kerSafeOrbTraj, kerUnsafeOrbTraj,
      fun _ => ⟨rfl, rfl⟩,
      fun _ => ⟨rfl, rfl⟩,
      streamPrefixEqOfAgree fun _ _ => rfl,
      fun _ => rfl,
      fun h => Bool.noConfusion (h 0 : false = true)⟩

/-- **Sound Prefix Alarm & Exact Cert Obstruction (`0`-ax):**
at every horizon `T : Nat`, every sound Boolean prefix alarm reading only `kerHom.onState`
stays silent on some admitted unsafe trajectory, and no exact prefix certificate
exists (`FiniteLog.neverCertified` / `FiniteLog.splitPassesBad`). -/
theorem kerConflatesOrbitsNoAlarm (T : Nat) :
    (∀ alarm : List Bool → Bool,
      SoundAlarm kerObsPrefix kerAdmitted kerSafeTraj T alarm →
      ∃ b, kerAdmitted b ∧ ¬ kerSafeTraj b ∧ alarm (kerObsPrefix T b) = false) ∧
    ¬ ExactPrefixCert kerObsPrefix kerAdmitted kerSafeTraj T :=
  neverCertified kerConflatesOrbitsPrefixSplit.2.2.2.2 T

/-! ## 3. Surface Forms with a Convention; One Ranked Graph and One Diagonal -/

/-- Surface-to-core representation carrying a side-table convention `Conv`:
kernel face reads `(surf, conv) ↦ Face`, and continuation dynamics act on `(surf, conv)` with
observable queries `Q`. -/
structure SurfaceWithConv (Surf : Type u) (Conv : Type v) (Face : Type w)
    (Act : Type u') (Q : Type v') where
  face : Surf → Conv → Face
  step : Surf × Conv → Act → Surf × Conv
  ask : Q → Surf × Conv → Prop

/-- Flattened kernel-face projection on `Surf × Conv`. -/
def SurfaceWithConv.proj {Surf : Type u} {Conv : Type v} {Face : Type w}
    {Act : Type u'} {Q : Type v'} (R : SurfaceWithConv Surf Conv Face Act Q) :
    Surf × Conv → Face :=
  fun p => R.face p.1 p.2

/-- **General Surface-Drift Obstruction (`0`-ax):**
whenever two `(surface, convention)` pairs share the same kernel face yet diverge on a continuation
query `(word, q)`:
1. `Observation.FiberSplit` holds for `after R.step R.ask (word, q)` along `R.proj`;
2. `¬ Observation.ExactSummary (after R.step R.ask) R.proj`;
3. `¬ ∀ p₁ p₂, R.proj p₁ = R.proj p₂ → Continuation.Same R.step R.ask p₁ p₂`;
4. every face-closed certificate fails soundness-and-completeness (`agreeRefutesClosedCert`);
5. viewing `R.proj` as a horizon-`0` prefix, `FiniteLog.PrefixSplit` holds and
   `FiniteLog.splitRefutesExactCert` refutes any face-only exact certificate. -/
theorem surfaceDriftRefutesFaceSummary {Surf : Type u} {Conv : Type v} {Face : Type w}
    {Act : Type u'} {Q : Type v'} (R : SurfaceWithConv Surf Conv Face Act Q)
    {s₁ s₂ : Surf} {c₁ c₂ : Conv} {word : List Act} {q : Q}
    (hFace : R.face s₁ c₁ = R.face s₂ c₂)
    (hYes : after R.step R.ask (word, q) (s₁, c₁))
    (hNo : ¬ after R.step R.ask (word, q) (s₂, c₂)) :
    FiberSplit R.proj (after R.step R.ask (word, q)) ∧
    ¬ ExactSummary (after R.step R.ask) R.proj ∧
    ¬ (∀ p₁ p₂, R.proj p₁ = R.proj p₂ → Same R.step R.ask p₁ p₂) ∧
    (∀ cert : Surf × Conv → Prop,
      Closed (fun a b => R.proj a = R.proj b) cert →
      ¬ ((∀ p, after R.step R.ask (word, q) p → cert p) ∧
         (∀ p, cert p → after R.step R.ask (word, q) p))) ∧
    PrefixSplit (fun _ p => R.proj p) (fun _ => True) (after R.step R.ask (word, q)) 0 ∧
    ¬ ExactPrefixCert (fun _ p => R.proj p) (fun _ => True) (after R.step R.ask (word, q)) 0 := by
  have hSplit : FiberSplit R.proj (after R.step R.ask (word, q)) :=
    ⟨(s₁, c₁), (s₂, c₂), hFace, hYes, hNo⟩
  have hNotAllSame : ¬ (∀ p₁ p₂, R.proj p₁ = R.proj p₂ → Same R.step R.ask p₁ p₂) :=
    fun hAll => hNo ((hAll (s₁, c₁) (s₂, c₂) hFace (word, q)).mp hYes)
  have hNotExact : ¬ ExactSummary (after R.step R.ask) R.proj :=
    fun hEx => hNotAllSame ((exactSummaryIffSame R.step R.ask R.proj).mp hEx)
  have hPSplit : PrefixSplit (fun _ p => R.proj p) (fun _ => True)
      (after R.step R.ask (word, q)) 0 :=
    ⟨(s₁, c₁), (s₂, c₂), trivial, trivial, hFace, hYes, hNo⟩
  refine ⟨hSplit, hNotExact, hNotAllSame, ?_, hPSplit, splitRefutesExactCert hPSplit⟩
  intro cert hClosed
  exact (agreeRefutesClosedCert (Agree := fun a b => R.proj a = R.proj b)
    (PropU := after R.step R.ask (word, q))
    (u₁ := (s₁, c₁)) (u₂ := (s₂, c₂)) hFace hYes hNo cert hClosed).2.2

/-- Concrete G2 representation: surface expression `Bool`, side-table convention `Bool`.
The kernel face keeps the surface expression and drops the convention. Action `true` evaluates
under the convention (`boolXor surf conv`); action `false` is a pure read/no-op. -/
def g2DriftRep : SurfaceWithConv Bool Bool Bool Bool Unit where
  face surf _ := surf
  step p a := if a then (boolXor p.1 p.2, p.2) else p
  ask _ p := p.1 = true

/-- **`g2SurfaceDriftAsFiberSplit` (`0`-ax concrete witness):**
`(true, false)` and `(true, true)` share the exact same kernel face AND agree on the immediate
query `([], ())`, yet diverge after `[true]` — instantiating `Observation.FiberSplit`, refuting
`ExactSummary` and `Same`, refuting every face-closed exact continuation cert
(`agreeRefutesClosedCert`), and triggering `exactRange` failure at horizon `0`. -/
theorem g2SurfaceDriftAsFiberSplit :
    g2DriftRep.face true false = g2DriftRep.face true true ∧
    (after g2DriftRep.step g2DriftRep.ask ([], ()) (true, false) ↔
     after g2DriftRep.step g2DriftRep.ask ([], ()) (true, true)) ∧
    FiberSplit g2DriftRep.proj (after g2DriftRep.step g2DriftRep.ask ([true], ())) ∧
    ¬ ExactSummary (after g2DriftRep.step g2DriftRep.ask) g2DriftRep.proj ∧
    ¬ Same g2DriftRep.step g2DriftRep.ask (true, false) (true, true) ∧
    (∀ cert : Bool × Bool → Prop,
      Closed (fun a b => g2DriftRep.proj a = g2DriftRep.proj b) cert →
      ¬ ((∀ p, after g2DriftRep.step g2DriftRep.ask ([true], ()) p → cert p) ∧
         (∀ p, cert p → after g2DriftRep.step g2DriftRep.ask ([true], ()) p))) ∧
    ¬ ExactPrefixCert (fun _ p => g2DriftRep.proj p) (fun _ => True)
        (after g2DriftRep.step g2DriftRep.ask ([true], ())) 0 := by
  have hMain := surfaceDriftRefutesFaceSummary g2DriftRep
    (s₁ := true) (s₂ := true) (c₁ := false) (c₂ := true)
    (word := [true]) (q := ()) rfl rfl (fun h => Bool.noConfusion (h : false = true))
  have hNotSamePair : ¬ Same g2DriftRep.step g2DriftRep.ask (true, false) (true, true) :=
    fun hSame => Bool.noConfusion (((hSame ([true], ())).mp rfl) : false = true)
  refine ⟨rfl, Iff.rfl, hMain.1, hMain.2.1, hNotSamePair, hMain.2.2.2.1, ?_⟩
  have hStable : ∀ p : Bool × Bool, True →
      ¬¬ after g2DriftRep.step g2DriftRep.ask ([true], ()) p →
      after g2DriftRep.step g2DriftRep.ask ([true], ()) p :=
    fun p _ hnn => by
      cases h : boolXor p.1 p.2 with
      | true => exact h
      | false =>
        exfalso
        exact hnn fun ht => Bool.noConfusion (h.symm.trans ht : false = true)
  exact fun hCert =>
    (exactRange (prefixOf := fun _ p => g2DriftRep.proj p) (D := fun _ => True)
      (Safe := after g2DriftRep.step g2DriftRep.ask ([true], ())) (T := 0) hStable).mp hCert
      hMain.2.2.2.2.1

/-- **Widening Companion (`g2SurfaceWidenedCertifies`, `0`-ax):**
restoring the side-table convention to the kernel face (`id : Bool × Bool → Bool × Bool`) strictly
refines `g2DriftRep.proj`, separates the drifted pair, and restores an exact continuation
certificate via `Observation.wideningRefinesSeparates`. -/
theorem g2SurfaceWidenedCertifies :
    (∀ cert : Bool × Bool → Prop,
      Closed (fun a b => g2DriftRep.proj a = g2DriftRep.proj b) cert →
      Closed (fun a b : Bool × Bool => a = b) cert) ∧
    (¬ ∃ cert : Bool × Bool → Prop,
      Closed (fun a b => g2DriftRep.proj a = g2DriftRep.proj b) cert ∧
      ∀ p, cert p ↔ after g2DriftRep.step g2DriftRep.ask ([true], ()) p) ∧
    (¬ ((true, false) = (true, true))) ∧
    (∃ x y : Bool × Bool, g2DriftRep.proj x = g2DriftRep.proj y ∧ x ≠ y) :=
  wideningRefinesSeparates
    (AgreeCoarse := fun a b => g2DriftRep.proj a = g2DriftRep.proj b)
    (AgreeWide := fun a b => a = b)
    (PropU := after g2DriftRep.step g2DriftRep.ask ([true], ()))
    (fun _ _ h => congrArg g2DriftRep.proj h)
    (u₁ := (true, false)) (u₂ := (true, true))
    rfl rfl (fun h => Bool.noConfusion (h : false = true))
    ⟨after g2DriftRep.step g2DriftRep.ask ([true], ()),
     fun _ hx _ hEq => Eq.subst (motive := after g2DriftRep.step g2DriftRep.ask ([true], ())) hEq hx,
     fun _ => Iff.rfl⟩

/-! ### A Ranked 4-Node Graph and, Separately, a Diagonal (from `SelfReferenceBoundary`) -/

/-- **A user of `k` ranks above `k` (`0`-ax).** Here "certify" only means the edge `uses cert k` of
the fixed 4-node graph, which is defined by the order on the node numbers:
for every ranking witnessing `wenNativeStratumGraph` (including `wenNativeStratumRanked`),
any stratum `cert` referencing/certifying `k` has `rank k + 1 ≤ rank cert`; every `k` with
`k.val < 3` is certified by `⟨k.val + 1, _⟩`; and the top stratum `wenYanZheng` (`3`) has no
certifier inside `Fin 4`. -/
theorem wenStratumCertRequiresNextRank :
    (∀ (rank : Fin 4 → Nat),
      (∀ t u, wenNativeStratumGraph.toDefGraph.uses t u → rank u < rank t) →
      ∀ k cert : Fin 4, wenNativeStratumGraph.toDefGraph.uses cert k →
        rank k + 1 ≤ rank cert) ∧
    (∀ k : Fin 4, (hk : k.val < 3) →
      wenNativeStratumGraph.toDefGraph.uses ⟨k.val + 1, Nat.succ_lt_succ hk⟩ k) ∧
    (¬ ∃ cert : Fin 4, wenNativeStratumGraph.toDefGraph.uses cert wenYanZheng) := by
  refine ⟨fun rank hRank k cert hUse => hRank cert k hUse, ?_, ?_⟩
  · intro k _
    exact decide_eq_true (Nat.lt_succ_self k.val)
  · rintro ⟨cert, hUse⟩
    have hLt : 3 < cert.val := of_decide_eq_true hUse
    exact Nat.not_lt_of_ge (Nat.le_of_lt_succ cert.isLt) hLt

/-- Adding a self-dependency `uses s s` (attempting flat self-certification at stratum `s`)
creates a cycle and destroys `Acyclic`, `RankedDef`, and `WellFoundedDef`. -/
theorem selfCertDestroysStratification {Term : Type u} (g : DefGraph Term)
    {s : Term} (hSelf : g.uses s s) :
    HasCycle g ∧ ¬ Acyclic g ∧ ¬ RankedDef g ∧ ¬ WellFoundedDef g :=
  have hCyc : HasCycle g := ⟨s, DepReach.single hSelf⟩
  ⟨hCyc,
   fun hA => hA hCyc,
   fun hR => rankedImpliesAcyclic hR hCyc,
   fun hW => wellFoundedImpliesAcyclic hW hCyc⟩

/-- By `SelfReferenceBoundary.wellFoundedUniqueValuation`, any local semantic specification over
`wenNativeStratumGraph` is uniquely determined across all 4 strata (`形/名`, `体/面`, `理/律`,
`验/证`) once the base primitive stratum `形/名` (`wenXingMing`) is fixed. -/
theorem wenStratumUniqueFromXingMing {V : Type v}
    (spec : DefSpec wenNativeStratumGraph.toDefGraph V)
    (val₁ val₂ : Fin 4 → V)
    (hSat₁ : SatisfiesDefSpec spec val₁)
    (hSat₂ : SatisfiesDefSpec spec val₂)
    (hBase : val₁ wenXingMing = val₂ wenXingMing) :
    ∀ t : Fin 4, val₁ t = val₂ t := by
  apply wellFoundedUniqueValuation wenNativeStratumWellFounded
    (finDefGraphDecidableIsPrimitive wenNativeStratumGraph) spec val₁ val₂ hSat₁ hSat₂
  intro t hPrim
  match t with
  | ⟨0, _⟩ => exact hBase
  | ⟨1, _⟩ => exact False.elim (hPrim wenXingMing (decide_eq_true (Nat.zero_lt_succ 0)))
  | ⟨2, _⟩ => exact False.elim (hPrim wenXingMing (decide_eq_true (Nat.zero_lt_succ 1)))
  | ⟨3, _⟩ => exact False.elim (hPrim wenXingMing (decide_eq_true (Nat.zero_lt_succ 2)))
  | ⟨k + 4, hk⟩ => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 4 k) hk)

/-- No stratum occurs in this statement. For any `eval`, adding one code to `Code` and defining its
value on `x` to be `eval x x` gives an evaluator on `Option Code` that agrees with `eval` on the old
codes and has a code for the diagonal of `eval`. -/
theorem nextStratumTruthPredicateWitness {Code : Type u} (eval : Code → Code → Bool) :
    ∃ (evalUp : Option Code → Code → Bool) (t : Option Code),
      (∀ c x, evalUp (some c) x = eval c x) ∧
      (∀ x, evalUp t x = eval x x) :=
  ⟨fun o x => Option.casesOn o (eval x x) (fun c => eval c x),
   none,
   fun _ _ => rfl,
   fun _ => rfl⟩

/-- **Two separate facts side by side (`0`-ax).** No theorem links the graph to the code space.
1. The fixed 4-node graph `wenNativeStratumGraph` is ranked, well-founded and acyclic, and no node
   uses its top node.
2. For any `eval` on codes closed under negation, no code computes the diagonal `eval x x`
   (`noTotalSelfTruthPredicate`). Adding one code defined as that diagonal gives an evaluator that
   has it (`nextStratumTruthPredicateWitness`). -/
theorem stratumGraphAndDiagonalFacts {Code : Type u}
    (eval : Code → Code → Bool)
    (hNeg : ∀ c : Code, ∃ nc : Code, ∀ x : Code, eval nc x = !(eval c x)) :
    RankedDef wenNativeStratumGraph.toDefGraph ∧
    WellFoundedDef wenNativeStratumGraph.toDefGraph ∧
    Acyclic wenNativeStratumGraph.toDefGraph ∧
    (¬ ∃ cert : Fin 4, wenNativeStratumGraph.toDefGraph.uses cert wenYanZheng) ∧
    (¬ ∃ t : Code, ∀ x : Code, eval t x = eval x x) ∧
    (∃ (evalUp : Option Code → Code → Bool) (t : Option Code),
      (∀ c x, evalUp (some c) x = eval c x) ∧
      (∀ x, evalUp t x = eval x x)) :=
  ⟨wenNativeStratumRanked,
   wenNativeStratumWellFounded,
   wenNativeStratumAcyclic,
   wenStratumCertRequiresNextRank.2.2,
   noTotalSelfTruthPredicate eval hNeg,
   nextStratumTruthPredicateWitness eval⟩

end Dao.Core.Structure.TransformDynamicsBridge
