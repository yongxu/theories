import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import ExchangeLawRepresentation.GeneralizedUnfoldingSpine
import ExchangeLawRepresentation.GrammarLiftingBoundary

/-!
# Constructive Adjoint-Lift Tower Breaking Base Blindness (`ExchangeLawRepresentation.AdjointLiftTower`)

Pure `0`-axiom (`[]`), `Init`-only formalization of the constructive **Adjoint-Lift Tower**
(`AdjointLift`, `LiftTower`) over `Becoming.Kernel.Modal`, `Becoming.Kernel.DissipativeOpen`,
`Becoming.Kernel.Diagonal`, `Becoming.FinitePrefixFirewall`, and
`ExchangeLawRepresentation.GeneralizedUnfoldingSpine`:

1. **Adjoint Lift & Back-Projected Product Guard (`AdjointLift`):**
   When a base carrier `X` with coarse summary `obs : X → Q` exhibits a `FiberSplit obs P`
   (such as `ScaleTwin` under `SkeletonEq`), lifting via `lift : X → Y` and an auxiliary
   invariant/scale readout `auxObs : Y → S` that separates the split fiber yields the
   back-projected product guard `(obs, auxObs ∘ lift)`, breaking the base blindness wall and
   restoring exact fiber-closed soundness (`adjoint_lift_breaks_base_fiberSplit`,
   `backProjectedGuard_breaks_base_fiberSplit`, `adjoint_lift_restores_exact_viability_cert`,
   `dissipative_adjoint_lift_sublevel_closed`, `scaleTwin_adjoint_lift_breaks_blindness`).
2. **Multi-Stage `LiftTower` & Iterative Composition:**
   `liftTower_refines_fibers`, `liftTower_preserves_closed`,
   `liftTower_monotone_distinguishing_power`, `liftTower_strictly_gains_separation`, and the
   open Lawvere diagonal lift tower `diagTower_never_closes` (via `Kernel.Diagonal.unfolding_unfolds`).
3. **Sharp Necessity Counterexample:**
   A non-separating / uncoupled auxiliary lift (`AdjointLift.UncoupledThroughObs`) fails to break
   `FiberSplit` (`uncoupled_lift_preserves_fiberSplit_wall`,
   `uncoupled_vs_coupled_scaleTwin_contrast`).
4. **Explicit `验 ⊭` and `独 ⊭` Boundaries:**
   - `finite_prefix_cannot_certify_lift_completeness` (`FinitePrefixFirewall.agree_refutes_exact_classifier`)
   - `adjoint_lift_cannot_entail_normative` (`Kernel.Modal.ParamIndep.cannot_entail`).
-/

namespace ExchangeLawRepresentation.AdjointLiftTower

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open ExchangeLawRepresentation.LocalExchangeCharacterization
open ExchangeLawRepresentation.GeneralizedUnfoldingSpine
open ExchangeLawRepresentation.GrammarLiftingBoundary

universe u v w z

/-! ## 1. `AdjointLift` & Pullback Adjunction -/

/-- Constructive adjoint lift over a base carrier `X` with coarse summary `obs : X → Q`:
lifts states into an auxiliary carrier `AuxCarrier` equipped with an invariant/scale readout
`auxObs : AuxCarrier → AuxSummary`, back-projected to `X` via `(obs, auxObs ∘ lift)`. -/
structure AdjointLift (X : Type u) (Q : Type v) (obs : X → Q) where
  AuxCarrier : Type w
  AuxSummary : Type z
  lift : X → AuxCarrier
  auxObs : AuxCarrier → AuxSummary

/-- Back-projected product observation `(obs x, auxObs (lift x))`. -/
def AdjointLift.liftedObs {X : Type u} {Q : Type v} {obs : X → Q}
    (A : AdjointLift.{u, v, w, z} X Q obs) (x : X) : Q × A.AuxSummary :=
  (obs x, A.auxObs (A.lift x))

/-- Coarse fiber equivalence on `X` induced by `obs`. -/
def baseAgree {X : Type u} {Q : Type v} (obs : X → Q) (x y : X) : Prop :=
  obs x = obs y

/-- Lifted fiber equivalence on `X` induced by `A.liftedObs`. -/
def AdjointLift.liftedAgree {X : Type u} {Q : Type v} {obs : X → Q}
    (A : AdjointLift.{u, v, w, z} X Q obs) (x y : X) : Prop :=
  A.liftedObs x = A.liftedObs y

/-- Direct image of a base predicate `P : X → Prop` along `lift : X → Y`. -/
def directImagePred {X : Type u} {Y : Type w} (lift : X → Y) (P : X → Prop) (y : Y) : Prop :=
  ∃ x, lift x = y ∧ P x

/-- Pullback (right adjoint) of an auxiliary predicate `Qaux : Y → Prop` along `lift : X → Y`. -/
def pullbackPred {X : Type u} {Y : Type w} (lift : X → Y) (Qaux : Y → Prop) (x : X) : Prop :=
  Qaux (lift x)

/-- Galois adjunction between direct image and pullback along `lift : X → Y`. -/
theorem adjoint_lift_pullback_adjunction {X : Type u} {Y : Type w}
    (lift : X → Y) (P : X → Prop) (Qaux : Y → Prop) :
    (∀ y, directImagePred lift P y → Qaux y) ↔ (∀ x, P x → pullbackPred lift Qaux x) :=
  ⟨fun hDir x hPx => hDir (lift x) ⟨x, rfl, hPx⟩,
   fun hPull _ ⟨x, hEq, hPx⟩ => Eq.subst (motive := Qaux) hEq (hPull x hPx)⟩

/-- Back-projected product guard `(obs, auxObs ∘ lift)` combining a base summary guard
`baseGuard : Q → Prop` and an auxiliary invariant/scale guard `auxGuard : A.AuxSummary → Prop`. -/
def AdjointLift.backProjectedGuard {X : Type u} {Q : Type v} {obs : X → Q}
    (A : AdjointLift.{u, v, w, z} X Q obs)
    (baseGuard : Q → Prop) (auxGuard : A.AuxSummary → Prop) (x : X) : Prop :=
  baseGuard (obs x) ∧ auxGuard (A.auxObs (A.lift x))

/-- An `AdjointLift` separates every `obs`-split of `P` when `auxObs ∘ lift` distinguishes all
base-merged pairs `(x, y)` where `P x` and `¬ P y`. -/
def AdjointLift.SeparatesSplit {X : Type u} {Q : Type v} {obs : X → Q}
    (A : AdjointLift.{u, v, w, z} X Q obs) (P : X → Prop) : Prop :=
  ∀ x y, obs x = obs y → P x → ¬ P y → A.auxObs (A.lift x) ≠ A.auxObs (A.lift y)

/-- Structural witness packaging how a separating `AdjointLift` breaks base `FiberSplit` blindness
and restores exact fiber-closed soundness. -/
structure AdjointLiftBreakWitness {X : Type u} {Q : Type v} {obs : X → Q}
    (A : AdjointLift.{u, v, w, z} X Q obs) (P : X → Prop) : Prop where
  baseHasNoClosedCert : ¬ ∃ cert : X → Prop, Closed (baseAgree obs) cert ∧ ∀ x, cert x ↔ P x
  liftedClosed : Closed A.liftedAgree P
  liftedNoSplit : ¬ FiberSplit A.liftedObs P
  exactProductDecoder : ∃ decode : Q × A.AuxSummary → Prop, ∀ x, P x ↔ decode (A.liftedObs x)
  strictFiberRefinement : ∃ x y, obs x = obs y ∧ A.liftedObs x ≠ A.liftedObs y

/-- **Breaking Base Blindness (`adjoint_lift_breaks_base_fiberSplit`):**
Whenever `(X, obs)` exhibits a `FiberSplit` for decidable `P` and `A : AdjointLift X Q obs`
separates split fibers, `(obs, auxObs ∘ lift)` breaks the base blindness wall, closes `P` under
lifted fibers, yields an exact product decoder, and strictly refines `obs`. -/
theorem adjoint_lift_breaks_base_fiberSplit {X : Type u} {Q : Type v} {obs : X → Q}
    (A : AdjointLift.{u, v, w, z} X Q obs) (P : X → Prop) [decP : ∀ x, Decidable (P x)]
    (hSplit : FiberSplit obs P) (hSep : A.SeparatesSplit P) :
    AdjointLiftBreakWitness A P :=
  have hClosed : Closed A.liftedAgree P := by
    intro x hx y hEq
    match decP y with
    | isTrue hy => exact hy
    | isFalse hny =>
      exact False.elim (hSep x y (congrArg Prod.fst hEq) hx hny (congrArg Prod.snd hEq))
  have hWide : ∃ cert : X → Prop, Closed A.liftedAgree cert ∧ ∀ x, cert x ↔ P x :=
    ⟨P, hClosed, fun _ => Iff.rfl⟩
  match hSplit with
  | ⟨_, _, hCoarse, hYes, hNo⟩ =>
    have hWidening := widening_refines_separates
      (AgreeCoarse := baseAgree obs) (AgreeWide := A.liftedAgree)
      (fun _ _ h => congrArg Prod.fst h) hCoarse hYes hNo hWide
    { baseHasNoClosedCert := hWidening.2.1
      liftedClosed := hClosed
      liftedNoSplit := closed_not_fiberSplit hClosed
      exactProductDecoder := (reads_off_iff_fibers A.liftedObs P).mpr
        (fun s t hEq => ⟨fun hs => hClosed s hs t hEq, fun ht => hClosed t ht s hEq.symm⟩)
      strictFiberRefinement := hWidening.2.2.2 }

/-- Decidability-free version when `P` factors explicitly through a back-projected product guard
`A.backProjectedGuard baseGuard auxGuard`. -/
theorem backProjectedGuard_breaks_base_fiberSplit {X : Type u} {Q : Type v} {obs : X → Q}
    (A : AdjointLift.{u, v, w, z} X Q obs)
    (baseGuard : Q → Prop) (auxGuard : A.AuxSummary → Prop) (P : X → Prop)
    (hFactor : ∀ x, P x ↔ A.backProjectedGuard baseGuard auxGuard x)
    (hSplit : FiberSplit obs P) :
    AdjointLiftBreakWitness A P :=
  have hClosed : Closed A.liftedAgree P := by
    intro x hx y hEq
    have hGuardX := (hFactor x).mp hx
    have hBaseEq : obs x = obs y := congrArg Prod.fst hEq
    have hAuxEq : A.auxObs (A.lift x) = A.auxObs (A.lift y) := congrArg Prod.snd hEq
    exact (hFactor y).mpr
      ⟨Eq.subst (motive := baseGuard) hBaseEq hGuardX.1,
       Eq.subst (motive := auxGuard) hAuxEq hGuardX.2⟩
  have hWide : ∃ cert : X → Prop, Closed A.liftedAgree cert ∧ ∀ x, cert x ↔ P x :=
    ⟨P, hClosed, fun _ => Iff.rfl⟩
  match hSplit with
  | ⟨_, _, hCoarse, hYes, hNo⟩ =>
    have hWidening := widening_refines_separates
      (AgreeCoarse := baseAgree obs) (AgreeWide := A.liftedAgree)
      (fun _ _ h => congrArg Prod.fst h) hCoarse hYes hNo hWide
    { baseHasNoClosedCert := hWidening.2.1
      liftedClosed := hClosed
      liftedNoSplit := closed_not_fiberSplit hClosed
      exactProductDecoder := ⟨fun p => baseGuard p.1 ∧ auxGuard p.2, hFactor⟩
      strictFiberRefinement := hWidening.2.2.2 }

/-! ## 2. Restoring Exact Viability Certificates on `RelationalUnfolding` & `OrderedScale` -/

/-- Lifted `RelationalUnfolding` replacing `U.Summary` and `U.obs` with `A.liftedObs`. -/
def AdjointLift.liftUnfolding (U : RelationalUnfolding.{u, v})
    (A : AdjointLift.{u, v, w, z} U.Carrier U.Summary U.obs) :
    RelationalUnfolding.{u, max v z} where
  Carrier := U.Carrier
  edge := U.edge
  Summary := U.Summary × A.AuxSummary
  obs := A.liftedObs

/-- Eternal step-viability on a `RelationalUnfolding` via `Becoming.Kernel.Modal.Gfp`. -/
def UnfoldingViable (U : RelationalUnfolding.{u, v}) (guard : U.Carrier → Prop)
    (s : U.Carrier) : Prop :=
  Gfp (guardBoxOp (procStepRel U.toProcess) guard) s

/-- Structural witness that lifting restores an exact fiber-closed `BestSound` viability certificate
and an exact `ExactSummary` on the lifted unfolding. -/
structure ExactViabilityCertWitness (U : RelationalUnfolding.{u, v})
    (A : AdjointLift.{u, v, w, z} U.Carrier U.Summary U.obs)
    (guard : U.Carrier → Prop) : Prop where
  baseBlind : ¬ ∃ cert : U.Carrier → Prop,
    Closed (baseAgree U.obs) cert ∧ ∀ x, cert x ↔ UnfoldingViable U guard x
  liftedViableClosed : Closed A.liftedAgree (UnfoldingViable U guard)
  bestSoundExact : SoundFor A.liftedAgree (BestSound A.liftedAgree (UnfoldingViable U guard))
      (UnfoldingViable U guard) ∧
    ∀ x, BestSound A.liftedAgree (UnfoldingViable U guard) x ↔ UnfoldingViable U guard x
  liftedExactSummary : Kernel.Modal.ExactSummary (fun (_ : Unit) => UnfoldingViable U guard)
    (A.liftUnfolding U).obs

/-- **Exact Viability Restoration (`adjoint_lift_restores_exact_viability_cert`):**
When base observation `U.obs` exhibits a `FiberSplit` for `Gfp` viability of a back-projected
product guard `A.backProjectedGuard baseGuard auxGuard`, and `A.liftedObs` simulates transitions
of `U.edge`, lifting restores fiber-closed `BestSound` viability soundness and `ExactSummary`. -/
theorem adjoint_lift_restores_exact_viability_cert (U : RelationalUnfolding.{u, v})
    (A : AdjointLift.{u, v, w, z} U.Carrier U.Summary U.obs)
    (baseGuard : U.Summary → Prop) (auxGuard : A.AuxSummary → Prop)
    (hBaseSplit : FiberSplit U.obs (UnfoldingViable U (A.backProjectedGuard baseGuard auxGuard)))
    (hEdgeBisim : ∀ x y, A.liftedObs x = A.liftedObs y →
      ∀ x', U.edge x x' → ∃ y', U.edge y y' ∧ A.liftedObs x' = A.liftedObs y') :
    ExactViabilityCertWitness U A (A.backProjectedGuard baseGuard auxGuard) :=
  let guard := A.backProjectedGuard baseGuard auxGuard
  have hBaseBlind :
      ¬ ∃ cert : U.Carrier → Prop,
        Closed (baseAgree U.obs) cert ∧ ∀ x, cert x ↔ UnfoldingViable U guard x :=
    fun ⟨cert, hClosed, hEq⟩ =>
      match hBaseSplit with
      | ⟨_, _, hObsEq, hYes, hNo⟩ =>
        unfolding_fiber_split_refutes_cert U hObsEq hYes hNo cert hClosed
          ⟨fun x hx => (hEq x).mpr hx, fun x hx => (hEq x).mp hx⟩
  have hLiftedClosed : Closed A.liftedAgree (UnfoldingViable U guard) := by
    intro s₁ hViab s₂ hEq
    match (unfolding_gfp_viability_iff_closed_invariant U guard s₁).mp hViab with
    | ⟨K, hKs₁, hWithin, hStep⟩ =>
      refine (unfolding_gfp_viability_iff_closed_invariant U guard s₂).mpr ?_
      refine ⟨fun y => ∃ x, K x ∧ A.liftedObs x = A.liftedObs y, ⟨s₁, hKs₁, hEq⟩, ?_, ?_⟩
      · intro y ⟨x, hKx, hxy⟩
        have hGx := hWithin x hKx
        exact ⟨Eq.subst (motive := baseGuard) (congrArg Prod.fst hxy) hGx.1,
               Eq.subst (motive := auxGuard) (congrArg Prod.snd hxy) hGx.2⟩
      · intro y y' hEdge ⟨x, hKx, hxy⟩
        match hEdgeBisim y x hxy.symm y' hEdge with
        | ⟨x', hEdgeX, hNextEq⟩ =>
          exact ⟨x', hStep x x' hEdgeX hKx, hNextEq.symm⟩
  have hBest := best_soundFor A.liftedAgree (UnfoldingViable U guard)
  have hBestExact :
      ∀ x, BestSound A.liftedAgree (UnfoldingViable U guard) x ↔ UnfoldingViable U guard x :=
    fun x =>
      ⟨fun hB => hBest.2 x hB,
       fun hV => SoundFor.within_best ⟨hLiftedClosed, fun _ h => h⟩ x hV⟩
  have hSummary :
      Kernel.Modal.ExactSummary (fun (_ : Unit) => UnfoldingViable U guard)
        (A.liftUnfolding U).obs :=
    (unfolding_exact_summary_iff_fiber_closed (A.liftUnfolding U)
      (fun (_ : Unit) => UnfoldingViable U guard)).mpr (fun _ => hLiftedClosed)
  { baseBlind := hBaseBlind
    liftedViableClosed := hLiftedClosed
    bestSoundExact := ⟨hBest, hBestExact⟩
    liftedExactSummary := hSummary }

/-- Auxiliary storage-projection lift for a `DiscreteDissipative` component. -/
def dissipativeStorageLift {V : Type u} {M : OrderedScale V}
    {X : Type u} {Q : Type v} {A_act : Type v} {Y : Type}
    (obs : X → Q) (D : DiscreteDissipative V M X A_act Y) :
    AdjointLift.{u, v, u, u} X Q obs where
  AuxCarrier := V
  AuxSummary := V
  lift := D.storage
  auxObs := id

/-- **Dissipative-Scale Adjoint Lift (`dissipative_adjoint_lift_sublevel_closed`):**
Lifting a base observation `obs : X → Q` by `D.storage : X → V` on a right-cancellative
`DiscreteDissipative` component yields a sublevel guard that is simultaneously closed under
`liftedAgree` and invariant along allowed transitions (`neutral_pair_invariant`). -/
theorem dissipative_adjoint_lift_sublevel_closed {V : Type u} {M : OrderedScale V}
    {X : Type u} {Q : Type v} {A_act : Type v} {Y : Type}
    (obs : X → Q) (D : DiscreteDissipative V M X A_act Y)
    (Allowed : X → A_act → Prop) (R : V)
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) :
    Closed (dissipativeStorageLift obs D).liftedAgree (D.sublevel R) ∧
    Closed (D.allowedStepRel Allowed) (D.sublevel R) :=
  ⟨fun _ hx _ hEq => Eq.subst (motive := fun s => M.le s R) (congrArg Prod.snd hEq) hx,
   orderedScale_unfolding_sublevel_invariant D Allowed R hCancel hNeutral⟩

/-- Coarse step-`0` relational skeleton projection on `(Web Unit Unit × Flow Unit Unit)` that
merges `scaleTwinBalanced`, `scaleTwinUnbalanced`, and `scaleTwinLowLevel`. -/
def skeletonZeroObs (w : Web Unit Unit × Flow Unit Unit) : List Unit × Bool × Bool :=
  (w.2.present 0, decide (0 < w.2.take 0 () ()), decide (0 < w.2.give 0 () ()))

/-- Step-`0` reserve & balance predicate on `(Web Unit Unit × Flow Unit Unit)`. -/
def stepZeroBalancedViable (w : Web Unit Unit × Flow Unit Unit) : Prop :=
  2 ≤ w.1.level 0 () ∧ w.1.level 1 () + w.2.taken 0 () = w.1.level 0 () + w.2.given 0 ()

/-- Coupled scale-ledger `AdjointLift` extracting `(level 0, level 1 + taken 0, level 0 + given 0)`
and reading `(2 ≤ l0, lhs = rhs)`. -/
def scaleLedgerLift :
    AdjointLift (Web Unit Unit × Flow Unit Unit) (List Unit × Bool × Bool) skeletonZeroObs where
  AuxCarrier := Nat × Nat × Nat
  AuxSummary := Bool × Bool
  lift w := (w.1.level 0 (), w.1.level 1 () + w.2.taken 0 (), w.1.level 0 () + w.2.given 0 ())
  auxObs triple := (decide (2 ≤ triple.1), decide (triple.2.1 = triple.2.2))

theorem scaleTwin_stepZero_split :
    FiberSplit skeletonZeroObs stepZeroBalancedViable :=
  ⟨scaleTwinBalanced, scaleTwinUnbalanced, rfl,
   ⟨Nat.le_refl 2, scaleTwinBalanced_balances 0 ()⟩,
   fun hStep =>
     have hEq : (3 : Nat) + 1 = 2 + 1 := hStep.2
     Nat.zero_ne_one (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hEq))).symm⟩

/-- **Concrete `ScaleTwin` Adjoint-Lift Resolution (`scaleTwin_adjoint_lift_breaks_blindness`):**
`scaleLedgerLift` breaks the `ScaleTwin` blindness wall on `stepZeroBalancedViable` and also
separates both `scaleTwinUnbalanced` and `scaleTwinLowLevel` from `scaleTwinBalanced`. -/
theorem scaleTwin_adjoint_lift_breaks_blindness :
    AdjointLiftBreakWitness scaleLedgerLift stepZeroBalancedViable ∧
    (scaleLedgerLift.liftedObs scaleTwinBalanced ≠ scaleLedgerLift.liftedObs scaleTwinUnbalanced) ∧
    (scaleLedgerLift.liftedObs scaleTwinBalanced ≠ scaleLedgerLift.liftedObs scaleTwinLowLevel) :=
  ⟨backProjectedGuard_breaks_base_fiberSplit
      scaleLedgerLift
      (fun _ => True)
      (fun s => s.1 = true ∧ s.2 = true)
      stepZeroBalancedViable
      (fun _ =>
        ⟨fun ⟨hLev, hBal⟩ => ⟨trivial, decide_eq_true hLev, decide_eq_true hBal⟩,
         fun ⟨_, h1, h2⟩ => ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩⟩)
      scaleTwin_stepZero_split,
   fun hEq => Bool.noConfusion (congrArg (fun p => p.2.2) hEq),
   fun hEq => Bool.noConfusion (congrArg (fun p => p.2.1) hEq)⟩

/-! ## 3. Multi-Stage `LiftTower` & Iterative Composition -/

/-- Multi-stage iterative adjoint-lift tower over base `(X, obs₀ : X → Q₀)`.
Each stage `n` lifts `X` into `AuxCarrier n` and reads `AuxSummary n`. -/
structure LiftTower (X : Type u) (Q₀ : Type v) (obs₀ : X → Q₀) where
  AuxCarrier : Nat → Type w
  AuxSummary : Nat → Type v
  lift : ∀ n, X → AuxCarrier n
  auxObs : ∀ n, AuxCarrier n → AuxSummary n

/-- Cumulative summary type at stage `n` of a `LiftTower`. -/
def LiftTower.StageSummary {X : Type u} {Q₀ : Type v} {obs₀ : X → Q₀}
    (T : LiftTower.{u, v, w} X Q₀ obs₀) : Nat → Type v
  | 0 => Q₀
  | n + 1 => T.StageSummary n × T.AuxSummary n

/-- Cumulative back-projected observation map at stage `n` of a `LiftTower`. -/
def LiftTower.stageObs {X : Type u} {Q₀ : Type v} {obs₀ : X → Q₀}
    (T : LiftTower.{u, v, w} X Q₀ obs₀) : ∀ n, X → T.StageSummary n
  | 0, x => obs₀ x
  | n + 1, x => (T.stageObs n x, T.auxObs n (T.lift n x))

/-- Stage-`n` single-step `AdjointLift` view of a `LiftTower`; its `liftedObs` is definitionally
`T.stageObs (n + 1)`. -/
def LiftTower.stageLift {X : Type u} {Q₀ : Type v} {obs₀ : X → Q₀}
    (T : LiftTower.{u, v, w} X Q₀ obs₀) (n : Nat) :
    AdjointLift.{u, v, w, v} X (T.StageSummary n) (T.stageObs n) where
  AuxCarrier := T.AuxCarrier n
  AuxSummary := T.AuxSummary n
  lift := T.lift n
  auxObs := T.auxObs n

/-- **Tower Fiber Refinement (`liftTower_refines_fibers`):**
For every `m ≤ n`, stage `n` of a `LiftTower` refines the fibers of stage `m`: any pair merged at
stage `n` was already merged at stage `m`. -/
theorem liftTower_refines_fibers {X : Type u} {Q₀ : Type v} {obs₀ : X → Q₀}
    (T : LiftTower.{u, v, w} X Q₀ obs₀) {m n : Nat} (hLe : m ≤ n) :
    ∀ x y : X, T.stageObs n x = T.stageObs n y → T.stageObs m x = T.stageObs m y := by
  induction hLe with
  | refl => exact fun _ _ h => h
  | step _ ih => exact fun x y h => ih x y (congrArg Prod.fst h)

/-- Iterative composition preserves modal closure across any tower jump `m ≤ n`. -/
theorem liftTower_preserves_closed {X : Type u} {Q₀ : Type v} {obs₀ : X → Q₀}
    (T : LiftTower.{u, v, w} X Q₀ obs₀) {m n : Nat} (hLe : m ≤ n) {P : X → Prop}
    (hClosed : Closed (fun x y => T.stageObs m x = T.stageObs m y) P) :
    Closed (fun x y => T.stageObs n x = T.stageObs n y) P :=
  widening_preserves_closed (liftTower_refines_fibers T hLe) hClosed

/-- **Monotone Distinguishing Power (`liftTower_monotone_distinguishing_power`):**
For any `m ≤ n`, stage `n` of a `LiftTower` distinguishes every pair separated at stage `m` and
preserves contextual `ExactSummary` across arbitrary context families. -/
theorem liftTower_monotone_distinguishing_power {X : Type u} {Q₀ : Type v} {obs₀ : X → Q₀}
    (T : LiftTower.{u, v, w} X Q₀ obs₀) {m n : Nat} (hLe : m ≤ n) :
    (∀ x y : X, T.stageObs m x ≠ T.stageObs m y → T.stageObs n x ≠ T.stageObs n y) ∧
    (∀ (C : Type) (live : C → X → Prop),
      Kernel.Modal.ExactSummary live (T.stageObs m) →
      Kernel.Modal.ExactSummary live (T.stageObs n)) :=
  ⟨fun x y hNe hEq => hNe (liftTower_refines_fibers T hLe x y hEq),
   fun _ live hExact =>
     (exactSummary_iff_closed_fibers live (T.stageObs n)).mpr
       (fun c => liftTower_preserves_closed T hLe
         ((exactSummary_iff_closed_fibers live (T.stageObs m)).mp hExact c))⟩

/-- Any pair separated by stage `k`'s auxiliary lift `T.auxObs k ∘ T.lift k` remains separated at
every higher stage `n ≥ k + 1`. -/
theorem liftTower_strictly_gains_separation {X : Type u} {Q₀ : Type v} {obs₀ : X → Q₀}
    (T : LiftTower.{u, v, w} X Q₀ obs₀) {k n : Nat} (hLe : k + 1 ≤ n)
    {x y : X} (hSep : T.auxObs k (T.lift k x) ≠ T.auxObs k (T.lift k y)) :
    T.stageObs n x ≠ T.stageObs n y :=
  fun hEqN =>
    have hEqK1 : T.stageObs (k + 1) x = T.stageObs (k + 1) y :=
      liftTower_refines_fibers T hLe x y hEqN
    hSep (congrArg Prod.snd hEqK1)

/-- Lawvere diagonal lift tower built from `Becoming.Kernel.Diagonal.unfolding`: stage `n`
adjoins the diagonal gap `!(unfolding n x x)` at index `n + 1`. -/
def diagLiftTower : LiftTower Nat Unit (fun _ => ()) where
  AuxCarrier _ := Bool
  AuxSummary _ := Bool
  lift n x := Kernel.Diagonal.unfolding (n + 1) (n + 1) x
  auxObs _ b := b

/-- **Open Diagonal Lift Tower (`diagTower_never_closes`):**
Combining `diagLiftTower` with `Becoming.Kernel.Diagonal.unfolding_unfolds`: at every stage `n`,
`diagLiftTower` strictly refines previous stages while the underlying diagonal unfolding misses
stage `n`'s gap and never returns to any earlier expressive scope. -/
theorem diagTower_never_closes (n k : Nat) :
    (∀ x y : Nat, diagLiftTower.stageObs (n + 1) x = diagLiftTower.stageObs (n + 1) y →
      diagLiftTower.stageObs n x = diagLiftTower.stageObs n y) ∧
    (∀ x : Nat, diagLiftTower.auxObs n (diagLiftTower.lift n x) =
      Kernel.Diagonal.gap (fun b => !b) (Kernel.Diagonal.unfolding n) x) ∧
    ¬ Kernel.Diagonal.Says Eq (Kernel.Diagonal.unfolding n)
        (Kernel.Diagonal.gap (fun b => !b) (Kernel.Diagonal.unfolding n)) ∧
    ¬ (∀ g, Kernel.Diagonal.Says Eq (Kernel.Diagonal.unfolding (n + 1 + k)) g →
        Kernel.Diagonal.Says Eq (Kernel.Diagonal.unfolding n) g) :=
  ⟨liftTower_refines_fibers diagLiftTower (Nat.le_succ n),
   fun _ => if_pos rfl,
   Kernel.Diagonal.unfolding_unfolds.incomplete Kernel.Diagonal.flip_moves n,
   Kernel.Diagonal.unfolding_unfolds.never_returns Kernel.Diagonal.flip_moves n k⟩

/-! ## 4. Sharp Necessity Counterexample: Uncoupled / Aliased Auxiliary Lift -/

/-- An `AdjointLift` is uncoupled (aliased through `obs`) when `auxObs ∘ lift` returns equal values
on every `obs`-merged pair. -/
def AdjointLift.UncoupledThroughObs {X : Type u} {Q : Type v} {obs : X → Q}
    (A : AdjointLift.{u, v, w, z} X Q obs) : Prop :=
  ∀ x y, obs x = obs y → A.auxObs (A.lift x) = A.auxObs (A.lift y)

/-- **Sharp Necessity Counterexample (`uncoupled_lift_preserves_fiberSplit_wall`):**
If an `AdjointLift` is uncoupled (`A.UncoupledThroughObs`), it fails to break a base
`FiberSplit obs P`: `FiberSplit A.liftedObs P` persists and still refutes every
`A.liftedObs`-closed certificate. -/
theorem uncoupled_lift_preserves_fiberSplit_wall {X : Type u} {Q : Type v} {obs : X → Q}
    (A : AdjointLift.{u, v, w, z} X Q obs) (P : X → Prop)
    (hSplit : FiberSplit obs P) (hUncoupled : A.UncoupledThroughObs) :
    FiberSplit A.liftedObs P ∧
    (∀ cert : X → Prop, Closed A.liftedAgree cert →
      ¬ ((∀ x, P x → cert x) ∧ (∀ x, cert x → P x))) :=
  match hSplit with
  | ⟨x, y, hObs, hPx, hNPy⟩ =>
    have hAux : A.auxObs (A.lift x) = A.auxObs (A.lift y) := hUncoupled x y hObs
    have hLifted : A.liftedObs x = A.liftedObs y := by
      show (obs x, A.auxObs (A.lift x)) = (obs y, A.auxObs (A.lift y))
      rw [hObs, hAux]
    ⟨⟨x, y, hLifted, hPx, hNPy⟩,
     fun cert hClosed => fiberSplit_refutes_closed_cert ⟨x, y, hLifted, hPx, hNPy⟩ cert hClosed⟩

/-- Uncoupled skeleton-only lift on `(Web Unit Unit × Flow Unit Unit)`: copies `present 0` without
reading `level`, `take`, or `give` magnitudes. -/
def uncoupledSkeletonLift :
    AdjointLift (Web Unit Unit × Flow Unit Unit) (List Unit × Bool × Bool) skeletonZeroObs where
  AuxCarrier := List Unit
  AuxSummary := Bool
  lift w := w.2.present 0
  auxObs xs := xs.isEmpty

/-- Sharp contrast on `ScaleTwin`: the uncoupled lift preserves `FiberSplit` for
`stepZeroBalancedViable` and merges `scaleTwinBalanced` with `scaleTwinUnbalanced`, whereas
`scaleLedgerLift` breaks both. -/
theorem uncoupled_vs_coupled_scaleTwin_contrast :
    FiberSplit uncoupledSkeletonLift.liftedObs stepZeroBalancedViable ∧
    (uncoupledSkeletonLift.liftedObs scaleTwinBalanced =
      uncoupledSkeletonLift.liftedObs scaleTwinUnbalanced) ∧
    (scaleLedgerLift.liftedObs scaleTwinBalanced ≠
      scaleLedgerLift.liftedObs scaleTwinUnbalanced) :=
  ⟨(uncoupled_lift_preserves_fiberSplit_wall uncoupledSkeletonLift stepZeroBalancedViable
      scaleTwin_stepZero_split (fun _ _ hObs => congrArg (fun p => p.1.isEmpty) hObs)).1,
   rfl,
   fun hEq => Bool.noConfusion (congrArg (fun p => p.2.2) hEq)⟩

/-! ## 5. Dual Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Auxiliary lift at step `t` indexed by a discrepancy trace `tr : Nat → Nat`: reads `0` when
`tr t = 0`, and exposes the hidden `Nat` component when `tr t ≠ 0`. -/
def streamDiscrepancyLift (tr : Nat → Nat) (t : Nat) :
    AdjointLift (Bool × Nat) Bool Prod.fst where
  AuxCarrier := Nat
  AuxSummary := Nat
  lift p := p.2
  auxObs n := if tr t = 0 then 0 else n

/-- Zero-discrepancy property at every future step `t` for a lift trace. -/
def LiftStreamConsistent (tr : Nat → Nat) : Prop :=
  ∀ t, (streamDiscrepancyLift tr t).liftedObs (true, 0) =
    (streamDiscrepancyLift tr t).liftedObs (true, 1)

theorem liftStreamConsistent_iff_zero (tr : Nat → Nat) :
    LiftStreamConsistent tr ↔ ∀ t, tr t = 0 :=
  ⟨fun hCons t =>
     have hEq :
         (if tr t = 0 then Nat.zero else Nat.zero) =
           (if tr t = 0 then Nat.zero else Nat.succ Nat.zero) :=
       congrArg Prod.snd (hCons t)
     match Nat.eq_zero_or_pos (tr t) with
     | .inl hZ => hZ
     | .inr hPos => by
       have hNe : tr t ≠ 0 := Nat.ne_of_gt hPos
       rw [if_neg hNe, if_neg hNe] at hEq
       exact False.elim (Nat.zero_ne_one hEq),
   fun hZero t => by
     show (true, if tr t = 0 then Nat.zero else Nat.zero) =
       (true, if tr t = 0 then Nat.zero else Nat.succ Nat.zero)
     rw [if_pos (hZero t), if_pos (hZero t)]⟩

/-- **`验 ⊭` (`finite_prefix_cannot_certify_lift_completeness`):**
Finite prefixes up to horizon `T` (`PrefixAgree T`) can never certify eternal lift completeness /
stream consistency (`LiftStreamConsistent`), routed through
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem finite_prefix_cannot_certify_lift_completeness (T : Nat)
    (cert : (Nat → Nat) → Prop) (hClosed : Closed (PrefixAgree T) cert) :
    ¬ ((∀ tr, LiftStreamConsistent tr → cert tr) ∧
       (∀ tr, cert tr → LiftStreamConsistent tr)) :=
  (agree_refutes_exact_classifier
    (Agree := PrefixAgree T)
    (TailProp := LiftStreamConsistent)
    (delayed_jump_prefix_agree T)
    ((liftStreamConsistent_iff_zero traceZero).mpr (fun _ => rfl))
    (fun hCons =>
      have hZero := (liftStreamConsistent_iff_zero (traceDelayedJump T)).mp hCons (T + 1)
      Nat.zero_ne_one (hZero.symm.trans (if_neg (Nat.not_succ_le_self T))))
    cert
    hClosed).2.2

/-- **`验 ⊭` (`finite_prefix_cannot_certify_tower_stationarity`):**
Observing a finite prefix `0..T` of a tower's discrepancy trace never certifies that all higher
stages `t > T` remain stationary / free of newly appearing splits. -/
theorem finite_prefix_cannot_certify_tower_stationarity (T : Nat)
    (cert : (Nat → Nat) → Prop) (hClosed : Closed (PrefixAgree T) cert) :
    ((∀ tr, cert tr → LiftStreamConsistent tr) → ¬ cert traceZero) ∧
    ((∀ tr, LiftStreamConsistent tr → cert tr) → cert (traceDelayedJump T)) :=
  have hRef := agree_refutes_exact_classifier
    (Agree := PrefixAgree T)
    (TailProp := LiftStreamConsistent)
    (delayed_jump_prefix_agree T)
    ((liftStreamConsistent_iff_zero traceZero).mpr (fun _ => rfl))
    (fun hCons =>
      have hZero := (liftStreamConsistent_iff_zero (traceDelayedJump T)).mp hCons (T + 1)
      Nat.zero_ne_one (hZero.symm.trans (if_neg (Nat.not_succ_le_self T))))
    cert
    hClosed
  ⟨hRef.1, hRef.2.1⟩

/-- Packaged constructive `AdjointLift` domain whose predicate is fiber-closed under the lifted
product observation and inhabited by a witness. -/
structure AdjointLiftDomain where
  Carrier : Type
  Summary : Type
  obs : Carrier → Summary
  pred : Carrier → Prop
  lift : AdjointLift Carrier Summary obs
  liftedClosed : Closed lift.liftedAgree pred
  witness : Carrier
  witnessHolds : pred witness

def liftDomainHolds (d : AdjointLiftDomain) (_ : NormativeStance) : Prop :=
  Closed d.lift.liftedAgree d.pred ∧ d.pred d.witness

def trivialAdjointLiftDomain : AdjointLiftDomain where
  Carrier := Unit
  Summary := Unit
  obs _ := ()
  pred _ := True
  lift := { AuxCarrier := Unit, AuxSummary := Unit, lift := fun _ => (), auxObs := fun _ => () }
  liftedClosed _ _ _ _ := trivial
  witness := ()
  witnessHolds := trivial

/-- **`独 ⊭` (`adjoint_lift_cannot_entail_normative`):**
No `AdjointLiftDomain` structural soundness holding independently of `NormativeStance` can ever
entail `v.countsExternal = true`, routed directly through `Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem adjoint_lift_cannot_entail_normative :
    ¬ (∀ (d : AdjointLiftDomain) (v : NormativeStance),
      liftDomainHolds d v → v.countsExternal = true) :=
  ParamIndep.cannot_entail
    (D := AdjointLiftDomain) (V := NormativeStance)
    (law := liftDomainHolds)
    (Target := fun v => v.countsExternal = true)
    (fun _ _ _ h => h)
    (d := trivialAdjointLiftDomain)
    (v := ⟨true⟩)
    ⟨trivialAdjointLiftDomain.liftedClosed, trivialAdjointLiftDomain.witnessHolds⟩
    (v₀ := ⟨false⟩)
    Bool.noConfusion

end ExchangeLawRepresentation.AdjointLiftTower
