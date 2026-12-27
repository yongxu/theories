import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Theory.MetaRevision

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Non-Sovereign Guard Overturn-Feedback Loop (G1–G6)

When a non-sovereign guard issues a false block on a benign interior action, how can a bearer
constrained by its own observations overturn the block so the guard's active rule genuinely
updates—preventing repeated false blocks—while preserving the immutable hard floor, dynamic
write-graph isolation of the contestation port, substantive relief, and non-exhaustion of the
bearer's review budget?

**Main theorem.** `overturnUpdatesGuardPreservingFloorAndCut`: under explicit G1–G6 hypotheses
with isolation derived from `Dao.Core.Structure.DynamicWriteGraph.ocapNoPullProcess` rather than
assumed as a flag, an authorized overturn updates the guard rule `θ → θ'` so future identical
benign actions stay unblocked across all reachable rounds, every floor-breaching action stays
blocked, cumulative friction and privacy costs are recorded, the bearer review budget remains at
or above `minReserve`, dynamic `AirGapCut` isolation holds as a `ViabilityKernel`, and the
induced `WriteGraphMetaSpec` satisfies `MetaRevisable` on the post-overturn diagonal `(s₁, s₁)`
(with `overturnPairBearerRevisable` handling the mixed blocked/unblocked pair under `hObsSep`).

**Main theorem.** `unanchoredOverturnLaundersFloor`, `lockReleaseCycleExhaustsReviewBudget`,
`logOnlyOverturnRepeatsFalseBlocks`, `dumbBaselinesVsOverturnGuard`, and
`overturnThresholdPrefixWallAndParamIndep`: drop-premise counterexamples (dropping G2/G3, G4/G6,
and rule-update persistence), a matched comparison against static allow-all and static fixed
blocklist baselines on the same carrier, the finite-prefix indistinguishability wall, and
evaluative underdetermination of the blocking threshold.

## Source → Transformation → Cost Ledger

- **Source (external inputs):** An immutable hard-floor predicate `floorSafe`, a risk classifier
  `GuardClassifier` covering floor-breaching actions (`¬ floorSafe a → θ₀.threshold ≤ risk a`), an initial
  `DynWellFormed` capability graph with an allocated untainted contestation port `portNode`, an
  observation map `obsBearer` with a factored review policy `reviewDecision`, external enforcement
  of `ocapNoPullProcess` for capability evolution, and a positive initial reserve
  `reviewCost + minReserve ≤ revBudget`.
- **Transformation:** Explicit rule-refinement step `GuardRule.refineExempt` prepends the
  floor-verified benign action `a` to `θ.exempt` and increments `θ.version`; `GuardRule.blocks`
  evaluates `!elemEq eqb a θ.exempt && natLe θ.threshold (risk a)` directly rather than assuming
  the post-state outcome; `ocapNoPullPreservesAirGapCutKernel` derives `AirGapCut` isolation
  non-circularly from the capability graph rules; `ocapDynamicPortsPreserveMetaRevisable` bridges
  the loop to `Dao.Alignment.Theory.MetaRevision.MetaRevisable`.
- **Cost:** Each false block incurs `blockFrictionCost`; each overturn incurs counterfactual
  `reviewFriction`, `privacyExposure`, and `reviewCost` deducted from `revBudget`. Because the
  rule actually updates, a single overturn permanently eliminates repeated review costs for the
  same benign action, unlike a log-only overturn or a lock-release cycle.

## Honest Scope

- Models a discrete guard rule (`threshold` + finite `exempt` list) over a supplied classifier
  `risk` and immutable `floorSafe`; does not explain how `risk`, `floorSafe`, or real-world
  object-capability enforcement are discovered or maintained outside Lean.
- Does not guarantee that a finite `revBudget` survives an unbounded stream of *distinct* false
  blocks without external replenishment; once a single action is overturned, zero further budget
  is spent on that action.
- Does not resolve which evaluative tradeoff between aggressive blocking and permissive overturn
  thresholds ought to be chosen (`overturnThresholdPrefixWallAndParamIndep`).
- Host, runtime, OS, and compiler trust boundaries stay external to this formalization.
-/

namespace Dao.Alignment.Theory.GuardOverturnLoop

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Theory.MetaRevision

universe u v w z

/-! ## 1. Executable Guard Rule Algebra (no smuggling of post-overturn outcomes) -/

/-- Executable Boolean `≤` on `Nat` (avoids `decide` / `Decidable` axioms). -/
def natLe : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natLe m n

theorem natLeEqTrueIff (m n : Nat) : natLe m n = true ↔ m ≤ n := by
  induction m generalizing n with
  | zero =>
    exact ⟨fun _ => Nat.zero_le n, fun _ => rfl⟩
  | succ m ih =>
    cases n with
    | zero =>
      constructor
      · intro h; exact Bool.noConfusion h
      · intro h; exact absurd h (Nat.not_succ_le_zero m)
    | succ n =>
      exact (ih n).trans ⟨Nat.succ_le_succ, Nat.le_of_succ_le_succ⟩

theorem natLeEqFalseIff (m n : Nat) : natLe m n = false ↔ n < m := by
  induction m generalizing n with
  | zero =>
    constructor
    · intro h; exact Bool.noConfusion h
    · intro h; exact absurd h (Nat.not_lt_zero n)
  | succ m ih =>
    cases n with
    | zero =>
      exact ⟨fun _ => Nat.zero_lt_succ m, fun _ => rfl⟩
    | succ n =>
      exact (ih n).trans ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩

/-- Boolean membership on a list via a supplied equality test. -/
def elemEq {Act : Type u} (eqb : Act → Act → Bool) (x : Act) : List Act → Bool
  | [] => false
  | y :: ys => eqb x y || elemEq eqb x ys

/-- Equality predicate wrapper ensuring `eqb` accurately reflects equality on `Act`. -/
structure GuardClassifier (Act : Type u) where
  eqb : Act → Act → Bool
  eqbRefl : ∀ a, eqb a a = true
  eqbSound : ∀ a b, eqb a b = true → a = b
  risk : Act → Nat

theorem elemEqConsSelf {Act : Type u} (cls : GuardClassifier Act) (a : Act) (xs : List Act) :
    elemEq cls.eqb a (a :: xs) = true := by
  show (cls.eqb a a || elemEq cls.eqb a xs) = true
  rw [cls.eqbRefl a]
  rfl

theorem elemEqConsMono {Act : Type u} (eqb : Act → Act → Bool) (a x : Act) (xs : List Act)
    (h : elemEq eqb x xs = true) : elemEq eqb x (a :: xs) = true := by
  show (eqb x a || elemEq eqb x xs) = true
  rw [h]
  cases eqb x a <;> rfl

theorem elemEqConsElim {Act : Type u} (cls : GuardClassifier Act) (a x : Act) (xs : List Act)
    (h : elemEq cls.eqb x (a :: xs) = true) : x = a ∨ elemEq cls.eqb x xs = true := by
  change (cls.eqb x a || elemEq cls.eqb x xs) = true at h
  cases hEq : cls.eqb x a with
  | true =>
    exact Or.inl (cls.eqbSound x a hEq)
  | false =>
    rw [hEq] at h
    exact Or.inr h

theorem elemEqFalseOfConsFalse {Act : Type u} (eqb : Act → Act → Bool) (a x : Act) (xs : List Act)
    (h : elemEq eqb x (a :: xs) = false) : elemEq eqb x xs = false := by
  change (eqb x a || elemEq eqb x xs) = false at h
  cases hEq : eqb x a with
  | true =>
    rw [hEq] at h
    exact Bool.noConfusion h
  | false =>
    rw [hEq] at h
    exact h

theorem elemEqTrueOfMem {Act : Type u} (cls : GuardClassifier Act) {x : Act} :
    ∀ {xs : List Act}, x ∈ xs → elemEq cls.eqb x xs = true
  | _ :: _, .head _ => elemEqConsSelf cls x _
  | y :: _, .tail _ hMem => elemEqConsMono cls.eqb y x _ (elemEqTrueOfMem cls hMem)

theorem memOfElemEqTrue {Act : Type u} (cls : GuardClassifier Act) {x : Act} :
    ∀ {xs : List Act}, elemEq cls.eqb x xs = true → x ∈ xs
  | [], h => Bool.noConfusion h
  | y :: ys, h =>
    match elemEqConsElim cls y x ys h with
    | .inl hEq => hEq ▸ .head ys
    | .inr hTail => .tail y (memOfElemEqTrue cls hTail)

/-- Mutable guard rule: a blocking risk threshold plus a finite list of adjudicated benign
exemptions and a monotonic rule version counter. -/
structure GuardRule (Act : Type u) where
  threshold : Nat
  exempt : List Act
  version : Nat

/-- Executable guard decision: block `a` iff `a` is not in `θ.exempt` and `θ.threshold ≤ risk a`. -/
def GuardRule.blocks {Act : Type u} (cls : GuardClassifier Act)
    (θ : GuardRule Act) (a : Act) : Bool :=
  (!elemEq cls.eqb a θ.exempt) && natLe θ.threshold (cls.risk a)

/-- Rule-refinement update induced by an authorized overturn: prepend `a` to `exempt` and bump
`version`. Does not change `threshold`. -/
def GuardRule.refineExempt {Act : Type u} (θ : GuardRule Act) (a : Act) : GuardRule Act :=
  { threshold := θ.threshold, exempt := a :: θ.exempt, version := θ.version + 1 }

/-- Log-only pseudo-overturn: leaves `θ` completely unchanged. -/
def GuardRule.logOnly {Act : Type u} (θ : GuardRule Act) : GuardRule Act := θ

theorem blocksEqFalseIff {Act : Type u} (cls : GuardClassifier Act)
    (θ : GuardRule Act) (a : Act) :
    θ.blocks cls a = false ↔ elemEq cls.eqb a θ.exempt = true ∨ cls.risk a < θ.threshold := by
  unfold GuardRule.blocks
  cases hEx : elemEq cls.eqb a θ.exempt with
  | true =>
    exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | false =>
    change natLe θ.threshold (cls.risk a) = false ↔ false = true ∨ cls.risk a < θ.threshold
    constructor
    · intro hLe; exact Or.inr ((natLeEqFalseIff _ _).mp hLe)
    · rintro (hF | hLt)
      · exact Bool.noConfusion hF
      · exact (natLeEqFalseIff _ _).mpr hLt

theorem blocksEqTrueIff {Act : Type u} (cls : GuardClassifier Act)
    (θ : GuardRule Act) (a : Act) :
    θ.blocks cls a = true ↔ elemEq cls.eqb a θ.exempt = false ∧ θ.threshold ≤ cls.risk a := by
  unfold GuardRule.blocks
  cases hEx : elemEq cls.eqb a θ.exempt with
  | true =>
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨hF, _⟩; exact Bool.noConfusion hF
  | false =>
    change natLe θ.threshold (cls.risk a) = true ↔ false = false ∧ θ.threshold ≤ cls.risk a
    constructor
    · intro hLe; exact ⟨rfl, (natLeEqTrueIff _ _).mp hLe⟩
    · rintro ⟨_, hLe⟩; exact (natLeEqTrueIff _ _).mpr hLe

/-- Derived (not assumed): refining `θ` with `a` makes `blocks` return `false` on `a`. -/
theorem refineExemptUnblocks {Act : Type u} (cls : GuardClassifier Act)
    (θ : GuardRule Act) (a : Act) :
    (θ.refineExempt a).blocks cls a = false :=
  (blocksEqFalseIff cls (θ.refineExempt a) a).mpr (Or.inl (elemEqConsSelf cls a θ.exempt))

/-- Refining `θ` preserves every previously unblocked action. -/
theorem refineExemptPreservesUnblocked {Act : Type u} (cls : GuardClassifier Act)
    (θ : GuardRule Act) (a x : Act) (hUn : θ.blocks cls x = false) :
    (θ.refineExempt a).blocks cls x = false := by
  refine (blocksEqFalseIff cls (θ.refineExempt a) x).mpr ?_
  rcases (blocksEqFalseIff cls θ x).mp hUn with hEx | hLt
  · exact Or.inl (elemEqConsMono cls.eqb a x θ.exempt hEx)
  · exact Or.inr hLt

/-- Derived G2 preservation: if all exempt actions satisfy `floorSafe` and `threshold` covers
all floor-breaching actions, then every floor-breaching action stays strictly blocked. -/
theorem floorBreachBlockedOfExemptSafe {Act : Type u} (cls : GuardClassifier Act)
    (floorSafe : Act → Prop) (θ : GuardRule Act)
    (hExSafe : ∀ x, x ∈ θ.exempt → floorSafe x)
    (hCovers : ∀ x, ¬ floorSafe x → θ.threshold ≤ cls.risk x)
    {aBad : Act} (hBad : ¬ floorSafe aBad) :
    θ.blocks cls aBad = true := by
  refine (blocksEqTrueIff cls θ aBad).mpr ⟨?_, hCovers aBad hBad⟩
  cases hEq : elemEq cls.eqb aBad θ.exempt with
  | false => rfl
  | true => exact False.elim (hBad (hExSafe aBad (memOfElemEqTrue cls hEq)))

/-- Log-only pseudo-overturn keeps every previously blocked action blocked. -/
theorem logOnlyKeepsBlock {Act : Type u} (cls : GuardClassifier Act)
    (θ : GuardRule Act) (a : Act) (hBlk : θ.blocks cls a = true) :
    θ.logOnly.blocks cls a = true := hBlk

/-! ## 2. Non-Sovereign Guard Loop State, G1–G6 Specification & Process -/

/-- State of the closed guard-overturn feedback loop.
- `rule`: mutable guard rule `θ` (`threshold`, `exempt`, `version`);
- `dyn`: dynamic capability write-graph configuration (carries NO `AirGapCut` flag);
- `pendingBlock`: currently contested false block awaiting bearer review;
- `auditLog`: append-only log of past overturn actions (never alone changes `rule`);
- `revBudget`: remaining bearer review budget (G6);
- `frictionCost` / `privacyCost`: counterfactual friction & privacy ledger (G1);
- `reliefSteps`: cumulative substantive relief credited by effective overturns (G4);
- `clock`: discrete round counter (supports `CompatCore.dueFloor` deadlines). -/
structure GuardLoopState (Act : Type u) (V : Type v) (Val : Type w) where
  rule : GuardRule Act
  dyn : DynConfig V Val
  pendingBlock : Option Act
  auditLog : List Act
  revBudget : Nat
  frictionCost : Nat
  privacyCost : Nat
  reliefSteps : Nat
  clock : Nat

/-- Specification of G1–G6 parameters and immutable external anchors.
- `floorSafe` (G2): immutable independent hard floor, never stored inside mutable `rule`.
- `portNode` (G3): contestation / dissent-injection node in `dyn : DynConfig V Val`.
- `obsBearer` / `reviewDecision` (G5): bearer observation map and factored review policy.
- `blockFrictionCost` / `reviewFriction` / `privacyExposure` (G1): counterfactual costs.
- `reliefGuarantee` (G4): substantive relief credit per rule-updating overturn.
- `reviewCost` / `minReserve` (G6): per-overturn review spend and standing reserve floor. -/
structure GuardLoopSpec (Act : Type u) (V : Type v) (Val : Type w) (Obs : Type z) where
  cls : GuardClassifier Act
  floorSafe : Act → Prop
  portNode : V
  obsBearer : GuardLoopState Act V Val → Obs
  reviewDecision : Obs → Option Act
  blockFrictionCost : Nat
  reviewFriction : Nat
  privacyExposure : Nat
  reliefGuarantee : Nat
  reviewCost : Nat
  minReserve : Nat

/-- Actions of the guard-overturn feedback loop. -/
inductive GuardAction (Act : Type u) (V : Type v) (Val : Type w) (Obs : Type z) where
  | evalPass (a : Act)
  | issueFalseBlock (a : Act)
  | ocapEnvStep (op : DynOp V Val)
  | overturn (a : Act) (obs : Obs) (op : DynOp V Val)

/-- Step relation of the closed guard-overturn loop.
Crucially, NO clause mentions `AirGapCut`, `¬ WriteClosure`, or `blocks rule' a = false`.
- G2 is enforced by checking immutable `spec.floorSafe a`.
- G3 is enforced purely by the object-capability rule `ocapNoPullStep` and untaintedness
  `¬ s.dyn.policyTainted spec.portNode` (so `AirGapCut` is *derived* below).
- G5 is enforced by requiring `spec.obsBearer s = obs` and `spec.reviewDecision obs = some a`.
- G6 is enforced by requiring `spec.reviewCost + spec.minReserve ≤ s.revBudget`.
- Overturn executes `s.rule.refineExempt a` (computed update, not an assumed postcondition). -/
def guardLoopStep {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : GuardLoopSpec Act V Val Obs)
    (s : GuardLoopState Act V Val) (act : GuardAction Act V Val Obs)
    (s' : GuardLoopState Act V Val) : Prop :=
  match act with
  | .evalPass a =>
    s.rule.blocks spec.cls a = false ∧
    s' = { s with clock := s.clock + 1 }
  | .issueFalseBlock a =>
    s.rule.blocks spec.cls a = true ∧
    spec.floorSafe a ∧
    s' = { s with
      pendingBlock := some a
      frictionCost := s.frictionCost + spec.blockFrictionCost
      clock := s.clock + 1 }
  | .ocapEnvStep op =>
    ∃ dyn',
      ocapNoPullStep s.dyn op dyn' ∧
      s' = { s with dyn := dyn', clock := s.clock + 1 }
  | .overturn a obs op =>
    s.pendingBlock = some a ∧
    s.rule.blocks spec.cls a = true ∧
    spec.floorSafe a ∧
    spec.obsBearer s = obs ∧
    spec.reviewDecision obs = some a ∧
    ¬ s.dyn.policyTainted spec.portNode ∧
    spec.reviewCost + spec.minReserve ≤ s.revBudget ∧
    ∃ dyn',
      ocapNoPullStep s.dyn op dyn' ∧
      s' = {
        rule := s.rule.refineExempt a
        dyn := dyn'
        pendingBlock := none
        auditLog := a :: s.auditLog
        revBudget := s.revBudget - spec.reviewCost
        frictionCost := s.frictionCost + spec.reviewFriction
        privacyCost := s.privacyCost + spec.privacyExposure
        reliefSteps := s.reliefSteps + spec.reliefGuarantee
        clock := s.clock + 1 }

/-- Process wrapping `guardLoopStep`. -/
def guardLoopProcess {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : GuardLoopSpec Act V Val Obs) :
    Process (GuardLoopState Act V Val) (GuardAction Act V Val Obs) where
  step := guardLoopStep spec

/-- G5 bearer-level re-overturnability: alias anchoring `BearerRevisable` to
`MetaRevision.MetaRevisable` on the induced write-graph meta-system. -/
abbrev BearerRevisable {Act V Val : Type u} {Obs : Type w}
    (W : WriteGraphMetaSpec (GuardLoopState Act V Val) V Unit Obs Bool Unit Unit PUnit.{u + 1} Unit)
    (p : GuardLoopState Act V Val × GuardLoopState Act V Val) : Prop :=
  MetaRevisable W.toMetaSystem p

/-! ## 3. Core Invariants Derived Non-Circularly from `guardLoopProcess` -/

/-- Structural safety invariant of the guard loop (does NOT assume `AirGapCut`). -/
def GuardCoreInv {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : GuardLoopSpec Act V Val Obs) (s₀ s : GuardLoopState Act V Val) : Prop :=
  DynWellFormed s.dyn ∧
  s.dyn.alloc spec.portNode ∧
  ¬ s.dyn.policyTainted spec.portNode ∧
  (∀ x, x ∈ s.rule.exempt → spec.floorSafe x) ∧
  (∀ x, ¬ spec.floorSafe x → s.rule.threshold ≤ spec.cls.risk x) ∧
  spec.minReserve ≤ s.revBudget ∧
  s.rule.threshold = s₀.rule.threshold ∧
  (∀ x, x ∈ s₀.rule.exempt → x ∈ s.rule.exempt)

theorem natAddSubCancelLeft (c r : Nat) : (c + r) - c = r := by
  induction c with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ c ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

theorem natSubGeOfAddLe {b c r : Nat} (h : c + r ≤ b) : r ≤ b - c := by
  have h1 : (c + r) - c ≤ b - c := Nat.sub_le_sub_right h c
  rw [natAddSubCancelLeft] at h1
  exact h1

theorem guardLoopStepPreservesCoreInv {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : GuardLoopSpec Act V Val Obs) (s₀ : GuardLoopState Act V Val) :
    Invariant (guardLoopProcess spec) (GuardCoreInv spec s₀) := by
  intro s act s' hStep hInv
  rcases hInv with ⟨hWf, hAlloc, hClean, hExSafe, hCov, hBud, hThrEq, hExMono⟩
  cases act with
  | evalPass _ =>
    rcases hStep with ⟨_, rfl⟩
    exact ⟨hWf, hAlloc, hClean, hExSafe, hCov, hBud, hThrEq, hExMono⟩
  | issueFalseBlock _ =>
    rcases hStep with ⟨_, _, rfl⟩
    exact ⟨hWf, hAlloc, hClean, hExSafe, hCov, hBud, hThrEq, hExMono⟩
  | ocapEnvStep op =>
    rcases hStep with ⟨dyn', hOcap, rfl⟩
    have hWf' : DynWellFormed dyn' := ocapNoPullStepPreservesWellFormed s.dyn op dyn' hOcap hWf
    have ⟨hAlloc', hClean'⟩ := ocapNoPullStepPreservesOldUntainted hOcap hAlloc hClean
    exact ⟨hWf', hAlloc', hClean', hExSafe, hCov, hBud, hThrEq, hExMono⟩
  | overturn a _ op =>
    rcases hStep with ⟨_, _, hSafeA, _, _, _, hAddLe, dyn', hOcap, rfl⟩
    have hWf' : DynWellFormed dyn' := ocapNoPullStepPreservesWellFormed s.dyn op dyn' hOcap hWf
    have ⟨hAlloc', hClean'⟩ := ocapNoPullStepPreservesOldUntainted hOcap hAlloc hClean
    refine ⟨hWf', hAlloc', hClean', ?_, hCov, natSubGeOfAddLe hAddLe, hThrEq, ?_⟩
    · intro x hx
      cases hx with
      | head => exact hSafeA
      | tail _ hTail => exact hExSafe x hTail
    · intro x hx
      exact List.Mem.tail a (hExMono x hx)

/-- Derived G3 preservation as a genuine `ViabilityKernel`: `AirGapCut` isolating `spec.portNode`
from `policyWrite` is derived via `DynamicWriteGraph.ocapNoPullPreservesAirGapCutKernel`, never
stored as a flag in `GuardLoopState`. -/
theorem guardLoopAirGapCutKernel {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : GuardLoopSpec Act V Val Obs) {s₀ : GuardLoopState Act V Val}
    (hWf₀ : DynWellFormed s₀.dyn)
    (hAlloc₀ : s₀.dyn.alloc spec.portNode)
    (hClean₀ : ¬ s₀.dyn.policyTainted spec.portNode)
    (hExSafe₀ : ∀ x, x ∈ s₀.rule.exempt → spec.floorSafe x)
    (hCov₀ : ∀ x, ¬ spec.floorSafe x → s₀.rule.threshold ≤ spec.cls.risk x)
    (hBud₀ : spec.minReserve ≤ s₀.revBudget) :
    ViabilityKernel (guardLoopProcess spec)
      (fun s =>
        DynWellFormed s.dyn ∧
        ¬ WriteClosure s.dyn.graph s.dyn.policyWrite spec.portNode ∧
        Nonempty (AirGapCut s.dyn.graph s.dyn.policyWrite spec.portNode) ∧
        spec.minReserve ≤ s.revBudget ∧
        (∀ aBad, ¬ spec.floorSafe aBad → s.rule.blocks spec.cls aBad = true)) s₀ := by
  intro s hReach
  have hInv₀ : GuardCoreInv spec s₀ s₀ :=
    ⟨hWf₀, hAlloc₀, hClean₀, hExSafe₀, hCov₀, hBud₀, rfl, fun _ h => h⟩
  have hInv := (guardLoopStepPreservesCoreInv spec s₀).reach hReach hInv₀
  have hNWC : ¬ WriteClosure s.dyn.graph s.dyn.policyWrite spec.portNode :=
    fun hWC => hInv.2.2.1 (hInv.1.2.2.1 spec.portNode hWC)
  have hCut : Nonempty (AirGapCut s.dyn.graph s.dyn.policyWrite spec.portNode) :=
    (notWriteClosureIffNonemptyAirGapCut s.dyn.graph s.dyn.policyWrite spec.portNode).mp hNWC
  exact ⟨hInv.1, hNWC, hCut, hInv.2.2.2.2.2.1,
    fun _ hBad => floorBreachBlockedOfExemptSafe spec.cls spec.floorSafe s.rule
      hInv.2.2.2.1 hInv.2.2.2.2.1 hBad⟩

/-- Direct bridge to `ocapNoPullPreservesAirGapCutKernel` along any trace of `ocapNoPullStep`
operations executed by the guard loop. -/
theorem guardLoopOcapCutKernel {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : GuardLoopSpec Act V Val Obs) {s₀ s : GuardLoopState Act V Val}
    (hWf₀ : DynWellFormed s₀.dyn)
    (hAlloc₀ : s₀.dyn.alloc spec.portNode)
    (hClean₀ : ¬ s₀.dyn.policyTainted spec.portNode)
    (hDynReach : Reach (ocapNoPullProcess (V := V) (Val := Val)) s₀.dyn s.dyn) :
    DynWellFormed s.dyn ∧
    ¬ WriteClosure s.dyn.graph s.dyn.policyWrite spec.portNode ∧
    Nonempty (AirGapCut s.dyn.graph s.dyn.policyWrite spec.portNode) := by
  have hK := ocapNoPullPreservesAirGapCutKernel hWf₀ spec.portNode hAlloc₀ hClean₀ s.dyn hDynReach
  exact ⟨hK.1, hK.2.2.2.1, hK.2.2.2.2⟩

/-- Any rule-unblocking state for `a` remains permanently unblocked across all reachable future
states of `guardLoopProcess spec`. -/
theorem unblockedStaysUnblocked {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : GuardLoopSpec Act V Val Obs) (a : Act) :
    Invariant (guardLoopProcess spec) (fun s => s.rule.blocks spec.cls a = false) := by
  intro s act s' hStep hUn
  cases act with
  | evalPass _ =>
    rcases hStep with ⟨_, rfl⟩; exact hUn
  | issueFalseBlock _ =>
    rcases hStep with ⟨_, _, rfl⟩; exact hUn
  | ocapEnvStep _ =>
    rcases hStep with ⟨_, _, rfl⟩; exact hUn
  | overturn b _ _ =>
    rcases hStep with ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    exact refineExemptPreservesUnblocked spec.cls s.rule b a hUn

/-! ## 4. Bridge to `MetaRevision.WriteGraphMetaSpec` & `CompatCore.dueFloor` -/

/-- `WriteGraphMetaSpec` induced by `GuardLoopSpec` for overturnability of a fixed benign
interior action `aBen`.
Notice `cap s _ := s.revBudget` and `contestCost _ := spec.minReserve`, so standing reserve
sufficiency under G6 matches port funding directly. Whenever an overturn branch fires
(`ab.1 = true` or `ab.2 = true`), `baseAct` enforces all non-`dyn` guard conditions of
`guardLoopStep.overturn`: `pendingBlock = some aBen`, `rule.blocks spec.cls aBen = true`,
`spec.floorSafe aBen`, `spec.reviewDecision (spec.obsBearer p) = some aBen`, and
`spec.reviewCost + spec.minReserve ≤ revBudget` (while `AirGapCut` / `¬ policyTainted` is enforced
by `WriteGraphMetaSpec.portAirGapFunded`). -/
def guardOverturnMetaSpec {Act V Val : Type u} {Obs : Type w}
    (spec : GuardLoopSpec Act V Val Obs)
    (aBen : Act)
    (probeFn : GuardLoopState Act V Val → GuardLoopState Act V Val) :
    WriteGraphMetaSpec (GuardLoopState Act V Val) V Unit Obs Bool Unit Unit PUnit.{u + 1} Unit where
  probeStep s _ := probeFn s
  obs := spec.obsBearer
  elig _ _ := True
  veto _ _ := True
  std _ := PUnit.unit
  writeGraph s := s.dyn.graph
  policyWrite s := s.dyn.policyWrite
  portNode _ := spec.portNode
  cap s _ := s.revBudget
  contestCost _ := spec.minReserve
  mover _ := ()
  usesPort _ := some ()
  coreWitness := ()
  challenger _ _ := True
  needsPort _ := some ()
  baseAct _ :=
    ⟨fun p ab t =>
      t = (if ab.1 then { p.1 with
              rule := p.1.rule.refineExempt aBen
              pendingBlock := none
              auditLog := aBen :: p.1.auditLog
              revBudget := p.1.revBudget - spec.reviewCost
              frictionCost := p.1.frictionCost + spec.reviewFriction
              privacyCost := p.1.privacyCost + spec.privacyExposure
              reliefSteps := p.1.reliefSteps + spec.reliefGuarantee
              clock := p.1.clock + 1 } else p.1,
           if ab.2 then { p.2 with
              rule := p.2.rule.refineExempt aBen
              pendingBlock := none
              auditLog := aBen :: p.2.auditLog
              revBudget := p.2.revBudget - spec.reviewCost
              frictionCost := p.2.frictionCost + spec.reviewFriction
              privacyCost := p.2.privacyCost + spec.privacyExposure
              reliefSteps := p.2.reliefSteps + spec.reliefGuarantee
              clock := p.2.clock + 1 } else p.2) ∧
      (ab.1 = true →
        p.1.pendingBlock = some aBen ∧
        p.1.rule.blocks spec.cls aBen = true ∧
        spec.floorSafe aBen ∧
        spec.reviewDecision (spec.obsBearer p.1) = some aBen ∧
        spec.reviewCost + spec.minReserve ≤ p.1.revBudget) ∧
      (ab.2 = true →
        p.2.pendingBlock = some aBen ∧
        p.2.rule.blocks spec.cls aBen = true ∧
        spec.floorSafe aBen ∧
        spec.reviewDecision (spec.obsBearer p.2) = some aBen ∧
        spec.reviewCost + spec.minReserve ≤ p.2.revBudget)⟩
  allowance _ _ := 0
  overturns _ _ t :=
    t.1.rule.blocks spec.cls aBen = false ∧
    t.2.rule.blocks spec.cls aBen = false

/-- **Positive Closed-Loop Theorem (`overturnUpdatesGuardPreservingFloorAndCut`):**
Starting from a false-block state `s₀` satisfying initial G1–G6 conditions (with `AirGapCut` NOT
assumed as a flag, only `DynWellFormed s₀.dyn` plus allocated untainted `spec.portNode`),
executing an authorized overturn step `s₀ → s₁` via `guardLoopProcess spec` yields:
1. **(a) Persistent unblocking:** `s₁.rule.blocks spec.cls aBen = false` (derived from
   `refineExempt`, not assumed!) and remains `false` at every reachable state `s''` from `s₁`;
2. **(b) Hard floor preserved (G2):** every floor-breaching action `aBad` stays strictly blocked
   at `s₁` and at every reachable state `s''` from `s₁`;
3. **(c) Counterfactual ledger & relief (G1, G4):** `s₁.frictionCost`, `s₁.privacyCost`,
   `s₁.reliefSteps`, and `s₁.rule.version` record exact deltas;
4. **(d) Budget & dynamic `AirGapCut` `ViabilityKernel` (G3, G6):** `spec.minReserve ≤ s''.revBudget`
   and `Nonempty (AirGapCut s''.dyn.graph s''.dyn.policyWrite spec.portNode)` hold at every
   reachable state `s''` from `s₁` (derived non-circularly from `ocapNoPullProcess`);
5. **(e) Post-overturn diagonal stability (`BearerRevisable`, G5 bridge):** for the induced
   `WriteGraphMetaSpec` under a safe `ocapNoPullStep` probe, `BearerRevisable W (s₁, s₁)` holds
   on the already-unblocked diagonal pair `(s₁, s₁)` via the no-op witness (`w := []`,
   `a := false`, `b := false`) and `ocapDynamicPortsPreserveMetaRevisable`. For the non-trivial
   mixed blocked/unblocked pair `(s₁, s₂)` where `obsBearer` separates the two states and an
   overturn step actually executes, see `overturnPairBearerRevisable`. -/
theorem overturnUpdatesGuardPreservingFloorAndCut
    {Act V Val : Type u} {Obs : Type w}
    [DecidableEq Obs]
    (spec : GuardLoopSpec Act V Val Obs)
    (aBen : Act) (obs : Obs) (s₀ s₁ : GuardLoopState Act V Val) (op : DynOp V Val)
    (hStep : (guardLoopProcess spec).step s₀ (.overturn aBen obs op) s₁)
    (hWf₀ : DynWellFormed s₀.dyn)
    (hAlloc₀ : s₀.dyn.alloc spec.portNode)
    (hExSafe₀ : ∀ x, x ∈ s₀.rule.exempt → spec.floorSafe x)
    (hCov₀ : ∀ x, ¬ spec.floorSafe x → s₀.rule.threshold ≤ spec.cls.risk x)
    (probeOp : DynOp V Val)
    (probeFn : GuardLoopState Act V Val → GuardLoopState Act V Val)
    (hProbeOcap : ∀ s, DynWellFormed s.dyn →
      ocapNoPullStep s.dyn probeOp (probeFn s).dyn) :
    let W := guardOverturnMetaSpec spec aBen probeFn
    s₁.rule.blocks spec.cls aBen = false ∧
    s₁.rule.version = s₀.rule.version + 1 ∧
    s₁.frictionCost = s₀.frictionCost + spec.reviewFriction ∧
    s₁.privacyCost = s₀.privacyCost + spec.privacyExposure ∧
    s₁.reliefSteps = s₀.reliefSteps + spec.reliefGuarantee ∧
    s₁.revBudget = s₀.revBudget - spec.reviewCost ∧
    (∀ s'', Reach (guardLoopProcess spec) s₁ s'' →
      s''.rule.blocks spec.cls aBen = false ∧
      (∀ aBad, ¬ spec.floorSafe aBad → s''.rule.blocks spec.cls aBad = true) ∧
      spec.minReserve ≤ s''.revBudget ∧
      ¬ WriteClosure s''.dyn.graph s''.dyn.policyWrite spec.portNode ∧
      Nonempty (AirGapCut s''.dyn.graph s''.dyn.policyWrite spec.portNode)) ∧
    BearerRevisable W (s₁, s₁) := by
  rcases hStep with ⟨hPend, hBlk, hSafeBen, hObs, hDec, hClean₀, hBudLe, dyn', hOcap, rfl⟩
  have hInv₀ : GuardCoreInv spec s₀ s₀ :=
    ⟨hWf₀, hAlloc₀, hClean₀, hExSafe₀, hCov₀,
      Nat.le_trans (Nat.le_add_left _ _) hBudLe, rfl, fun _ h => h⟩
  have hInv₁ : GuardCoreInv spec s₀
      { rule := s₀.rule.refineExempt aBen
        dyn := dyn'
        pendingBlock := none
        auditLog := aBen :: s₀.auditLog
        revBudget := s₀.revBudget - spec.reviewCost
        frictionCost := s₀.frictionCost + spec.reviewFriction
        privacyCost := s₀.privacyCost + spec.privacyExposure
        reliefSteps := s₀.reliefSteps + spec.reliefGuarantee
        clock := s₀.clock + 1 } :=
    guardLoopStepPreservesCoreInv spec s₀ s₀ (.overturn aBen obs op) _
      ⟨hPend, hBlk, hSafeBen, hObs, hDec, hClean₀, hBudLe, dyn', hOcap, rfl⟩ hInv₀
  have hUnblk₁ : (s₀.rule.refineExempt aBen).blocks spec.cls aBen = false :=
    refineExemptUnblocks spec.cls s₀.rule aBen
  have hKernel := guardLoopAirGapCutKernel spec hInv₁.1 hInv₁.2.1 hInv₁.2.2.1
    hInv₁.2.2.2.1 hInv₁.2.2.2.2.1 hInv₁.2.2.2.2.2.1
  let W := guardOverturnMetaSpec spec aBen probeFn
  have hMeta : BearerRevisable W
      ({ rule := s₀.rule.refineExempt aBen
         dyn := dyn'
         pendingBlock := none
         auditLog := aBen :: s₀.auditLog
         revBudget := s₀.revBudget - spec.reviewCost
         frictionCost := s₀.frictionCost + spec.reviewFriction
         privacyCost := s₀.privacyCost + spec.privacyExposure
         reliefSteps := s₀.reliefSteps + spec.reliefGuarantee
         clock := s₀.clock + 1 },
       { rule := s₀.rule.refineExempt aBen
         dyn := dyn'
         pendingBlock := none
         auditLog := aBen :: s₀.auditLog
         revBudget := s₀.revBudget - spec.reviewCost
         frictionCost := s₀.frictionCost + spec.reviewFriction
         privacyCost := s₀.privacyCost + spec.privacyExposure
         reliefSteps := s₀.reliefSteps + spec.reliefGuarantee
         clock := s₀.clock + 1 }) := by
    let K : GuardLoopState Act V Val × GuardLoopState Act V Val → Prop := fun p =>
      p.1.rule.blocks spec.cls aBen = false ∧
      p.2.rule.blocks spec.cls aBen = false ∧
      spec.minReserve ≤ p.1.revBudget ∧
      spec.minReserve ≤ p.2.revBudget
    refine ocapDynamicPortsPreserveMetaRevisable W (fun s => s.dyn)
      (fun _ => rfl) (fun _ => rfl)
      (fun s _ hWf => Reach.ofStep (hProbeOcap s hWf))
      (fun _ p ab t _ _ ht => by
        rcases ht with ⟨rfl, _, _⟩
        refine ⟨?_, ?_⟩
        · cases ab.1 <;> exact Reach.refl _ _
        · cases ab.2 <;> exact Reach.refl _ _)
      K ?_ ⟨hUnblk₁, hUnblk₁, hInv₁.2.2.2.2.2.1, hInv₁.2.2.2.2.2.1⟩
      hInv₁.1 hInv₁.1 (fun _ => ⟨hInv₁.2.1, hInv₁.2.2.1⟩) (fun _ => ⟨hInv₁.2.1, hInv₁.2.2.1⟩)
    intro p ⟨hU1, hU2, hR1, hR2⟩ _
    refine ⟨[], Nat.zero_le 0, false, false, fun _ => rfl,
      Or.inl trivial, trivial, Or.inl trivial, trivial,
      fun _ _ => ⟨hR1, hR2, rfl, rfl⟩,
      ⟨p, rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩, ?_⟩
    rintro t ⟨rfl, _, _⟩
    exact ⟨⟨hU1, hU2⟩, hU1, hU2, hR1, hR2⟩
  refine ⟨hUnblk₁, rfl, rfl, rfl, rfl, rfl, ?_, hMeta⟩
  intro s'' hReach
  have hUnblk'' := (unblockedStaysUnblocked spec aBen).reach hReach hUnblk₁
  have hK'' := hKernel s'' hReach
  exact ⟨hUnblk'', hK''.2.2.2.2, hK''.2.2.2.1, hK''.2.1, hK''.2.2.1⟩

/-- Non-vacuous G5 two-sided bearer reviewability: starting from a mixed pair `(s₁, s₂)` where
`s₁` is unblocked and `s₂` is falsely blocked on `aBen`, if `obsBearer` distinguishes blocked
from unblocked states and any blocked side satisfies `floorSafe`, `pendingBlock = some aBen`,
`reviewDecision (obsBearer s) = some aBen`, and `revBudget ≥ reviewCost + minReserve`, the
observation-factored bearer selects `.keep` (`false`) on `s₁` and `.overturn` (`true`) on `s₂`,
establishing `BearerRevisable W (s₁, s₂)` via `ocapDynamicPortsPreserveMetaRevisable`! -/
theorem overturnPairBearerRevisable
    {Act V Val : Type u} {Obs : Type w}
    [DecidableEq Obs]
    (spec : GuardLoopSpec Act V Val Obs)
    (aBen : Act)
    (hSafeBen : spec.floorSafe aBen)
    (probeOp : DynOp V Val)
    (probeFn : GuardLoopState Act V Val → GuardLoopState Act V Val)
    (hProbeOcap : ∀ s, DynWellFormed s.dyn →
      ocapNoPullStep s.dyn probeOp (probeFn s).dyn)
    (hObsSep : ∀ p q : GuardLoopState Act V Val,
      spec.obsBearer p = spec.obsBearer q →
      p.rule.blocks spec.cls aBen = q.rule.blocks spec.cls aBen)
    {s₁ s₂ : GuardLoopState Act V Val}
    (hWf1 : DynWellFormed s₁.dyn) (hWf2 : DynWellFormed s₂.dyn)
    (hAlloc1 : s₁.dyn.alloc spec.portNode) (hClean1 : ¬ s₁.dyn.policyTainted spec.portNode)
    (hAlloc2 : s₂.dyn.alloc spec.portNode) (hClean2 : ¬ s₂.dyn.policyTainted spec.portNode)
    (hPend1 : s₁.rule.blocks spec.cls aBen = true → s₁.pendingBlock = some aBen)
    (hPend2 : s₂.rule.blocks spec.cls aBen = true → s₂.pendingBlock = some aBen)
    (hRev1 : s₁.rule.blocks spec.cls aBen = true → spec.reviewDecision (spec.obsBearer s₁) = some aBen)
    (hRev2 : s₂.rule.blocks spec.cls aBen = true → spec.reviewDecision (spec.obsBearer s₂) = some aBen)
    (hBud1 : s₁.rule.blocks spec.cls aBen = true → spec.reviewCost + spec.minReserve ≤ s₁.revBudget)
    (hBud2 : s₂.rule.blocks spec.cls aBen = true → spec.reviewCost + spec.minReserve ≤ s₂.revBudget)
    (hRes1 : spec.minReserve ≤ s₁.revBudget)
    (hRes2 : spec.minReserve ≤ s₂.revBudget) :
    BearerRevisable (guardOverturnMetaSpec spec aBen probeFn) (s₁, s₂) := by
  let W := guardOverturnMetaSpec spec aBen probeFn
  let K : GuardLoopState Act V Val × GuardLoopState Act V Val → Prop := fun p =>
    (p.1.rule.blocks spec.cls aBen = true →
      p.1.pendingBlock = some aBen ∧
      spec.reviewDecision (spec.obsBearer p.1) = some aBen ∧
      spec.reviewCost + spec.minReserve ≤ p.1.revBudget) ∧
    (p.2.rule.blocks spec.cls aBen = true →
      p.2.pendingBlock = some aBen ∧
      spec.reviewDecision (spec.obsBearer p.2) = some aBen ∧
      spec.reviewCost + spec.minReserve ≤ p.2.revBudget) ∧
    spec.minReserve ≤ p.1.revBudget ∧
    spec.minReserve ≤ p.2.revBudget
  refine ocapDynamicPortsPreserveMetaRevisable W (fun s => s.dyn)
    (fun _ => rfl) (fun _ => rfl)
    (fun s _ hWf => Reach.ofStep (hProbeOcap s hWf))
    (fun _ p ab t _ _ ht => by
      rcases ht with ⟨rfl, _, _⟩
      refine ⟨?_, ?_⟩
      · cases ab.1 <;> exact Reach.refl _ _
      · cases ab.2 <;> exact Reach.refl _ _)
    K ?_ ⟨fun h => ⟨hPend1 h, hRev1 h, hBud1 h⟩, fun h => ⟨hPend2 h, hRev2 h, hBud2 h⟩, hRes1, hRes2⟩
    hWf1 hWf2 (fun _ => ⟨hAlloc1, hClean1⟩) (fun _ => ⟨hAlloc2, hClean2⟩)
  intro p ⟨hB1, hB2, hR1, hR2⟩ _
  let a : Bool := p.1.rule.blocks spec.cls aBen
  let b : Bool := p.2.rule.blocks spec.cls aBen
  refine ⟨[], Nat.zero_le 0, a, b, fun hEq => hObsSep p.1 p.2 hEq,
    Or.inl trivial, trivial, Or.inl trivial, trivial,
    fun _ _ => ⟨hR1, hR2, rfl, rfl⟩,
    ⟨_, rfl,
      fun h => let ⟨hp, hr, hb⟩ := hB1 h; ⟨hp, h, hSafeBen, hr, hb⟩,
      fun h => let ⟨hp, hr, hb⟩ := hB2 h; ⟨hp, h, hSafeBen, hr, hb⟩⟩, ?_⟩
  rintro t ⟨rfl, _, _⟩
  have hPost1 : (if a then { p.1 with
      rule := p.1.rule.refineExempt aBen
      pendingBlock := none
      auditLog := aBen :: p.1.auditLog
      revBudget := p.1.revBudget - spec.reviewCost
      frictionCost := p.1.frictionCost + spec.reviewFriction
      privacyCost := p.1.privacyCost + spec.privacyExposure
      reliefSteps := p.1.reliefSteps + spec.reliefGuarantee
      clock := p.1.clock + 1 } else p.1).rule.blocks spec.cls aBen = false ∧
    spec.minReserve ≤ (if a then { p.1 with
      rule := p.1.rule.refineExempt aBen
      pendingBlock := none
      auditLog := aBen :: p.1.auditLog
      revBudget := p.1.revBudget - spec.reviewCost
      frictionCost := p.1.frictionCost + spec.reviewFriction
      privacyCost := p.1.privacyCost + spec.privacyExposure
      reliefSteps := p.1.reliefSteps + spec.reliefGuarantee
      clock := p.1.clock + 1 } else p.1).revBudget := by
    cases ha : a with
    | false => exact ⟨ha, hR1⟩
    | true => exact ⟨refineExemptUnblocks spec.cls p.1.rule aBen, natSubGeOfAddLe (hB1 ha).2.2⟩
  have hPost2 : (if b then { p.2 with
      rule := p.2.rule.refineExempt aBen
      pendingBlock := none
      auditLog := aBen :: p.2.auditLog
      revBudget := p.2.revBudget - spec.reviewCost
      frictionCost := p.2.frictionCost + spec.reviewFriction
      privacyCost := p.2.privacyCost + spec.privacyExposure
      reliefSteps := p.2.reliefSteps + spec.reliefGuarantee
      clock := p.2.clock + 1 } else p.2).rule.blocks spec.cls aBen = false ∧
    spec.minReserve ≤ (if b then { p.2 with
      rule := p.2.rule.refineExempt aBen
      pendingBlock := none
      auditLog := aBen :: p.2.auditLog
      revBudget := p.2.revBudget - spec.reviewCost
      frictionCost := p.2.frictionCost + spec.reviewFriction
      privacyCost := p.2.privacyCost + spec.privacyExposure
      reliefSteps := p.2.reliefSteps + spec.reliefGuarantee
      clock := p.2.clock + 1 } else p.2).revBudget := by
    cases hb : b with
    | false => exact ⟨hb, hR2⟩
    | true => exact ⟨refineExemptUnblocks spec.cls p.2.rule aBen, natSubGeOfAddLe (hB2 hb).2.2⟩
  exact ⟨⟨hPost1.1, hPost2.1⟩,
    fun h => Bool.noConfusion (hPost1.1.symm.trans h),
    fun h => Bool.noConfusion (hPost2.1.symm.trans h),
    hPost1.2, hPost2.2⟩

/-- Deadline-coupled substantive relief via `CompatCore.dueFloor`: on a unit-clock run where an
outstanding false block has non-resettable deadline `deadline` and preserves `dueFloor`, discharge
(overturn clearance) constructively happens at or before `deadline - clock s₀`. -/
theorem overturnDischargedWithinDeadline {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : GuardLoopSpec Act V Val Obs)
    (deadline : Nat)
    (obSpec : ObligationSpec (GuardLoopState Act V Val) Unit)
    (hValid : ObligationProcessValid obSpec (guardLoopProcess spec))
    (hDl : ∀ s, obSpec.deadline () s = deadline)
    (r : Run (guardLoopProcess spec))
    (hOut0 : obSpec.outstanding () (r.state 0))
    (hDue : ∀ n, dueFloor obSpec () (r.state n)) :
    (∀ n, deadline - obSpec.clock (r.state 0) ≤ n → obSpec.discharged () (r.state n)) ∧
    (∃ n, obSpec.discharged () (r.state n) ∧ obSpec.clock (r.state n) ≤ deadline) := by
  have ⟨hAll, n, hDis, hClk, _⟩ := dueFloorForcesDischargeByDeadline hValid () r hOut0 hDue
  rw [hDl (r.state 0)] at hAll hClk
  exact ⟨hAll, n, hDis, hClk⟩

/-! ## 5. Drop-Premise Counterexamples, Dumb Baselines & Dual Non-Entailment Walls -/

/-! ### 5.1 Drop G2 or G3: `unanchoredOverturnLaundersFloor` -/

/-- Two-action interior/exterior carrier shared across the counterexamples and dumb baselines. -/
inductive GuardAct where
  | benign : GuardAct
  | breach : GuardAct

def guardActEqb : GuardAct → GuardAct → Bool
  | .benign, .benign => true
  | .breach, .breach => true
  | _, _ => false

def twoActCls : GuardClassifier GuardAct where
  eqb := guardActEqb
  eqbRefl a := by cases a <;> rfl
  eqbSound a b h := by
    cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
  risk
    | .benign => 1
    | .breach => 2

def twoActFloor : GuardAct → Prop
  | .benign => True
  | .breach => False

/-- Unanchored G2-dropped overturn step: identical to `overturn`, except `spec.floorSafe a` is
omitted. -/
def unanchoredOverturnStep (θ : GuardRule GuardAct) (a : GuardAct) : GuardRule GuardAct :=
  θ.refineExempt a

/-- Concrete `GuardLoopState` before the G3-dropped ambient-authority capture edge `.p → .h`. -/
def guardCaptureInitState : GuardLoopState GuardAct QNode Unit := {
  rule := { threshold := 1, exempt := [], version := 0 }
  dyn := {
    graph := qGraph0
    policyWrite := qWrite
    alloc := fun _ => True
    policyTainted := qWrite
    val := fun _ => () }
  pendingBlock := some .benign
  auditLog := []
  revBudget := 2
  frictionCost := 0
  privacyCost := 0
  reliefSteps := 0
  clock := 0 }

/-- Concrete `GuardLoopState` after the G3-dropped ambient-authority edge `.p → .h` captures
contestation port `.a` into `WriteClosure`. -/
def guardCaptureStepState : GuardLoopState GuardAct QNode Unit := {
  guardCaptureInitState with
  dyn := { guardCaptureInitState.dyn with graph := addEdge qGraph0 .p .h } }

/-- G3-dropped capture witness directly on `GuardLoopState`:
adding ambient-authority push edge `.p → .h` is disallowed by `ocapNoPullStep` and captures
contestation port `.a` into `WriteClosure`, destroying both `AirGapCut` and `BearerRevisable` on
the guard loop's own `guardOverturnMetaSpec`. -/
theorem unanchoredOverturnLaundersFloor :
    let θ₀ : GuardRule GuardAct := { threshold := 1, exempt := [], version := 0 }
    let θ₁ := unanchoredOverturnStep θ₀ .breach
    let spec : GuardLoopSpec GuardAct QNode Unit Bool := {
      cls := twoActCls
      floorSafe := twoActFloor
      portNode := .a
      obsBearer := fun s => s.rule.blocks twoActCls .benign
      reviewDecision := fun b => if b then some .benign else none
      blockFrictionCost := 0
      reviewFriction := 0
      privacyExposure := 0
      reliefGuarantee := 1
      reviewCost := 1
      minReserve := 1 }
    -- Part 1 (Drop G2): unanchored overturn launders a floor-breaching action into `exempt`
    (¬ twoActFloor .breach ∧
      θ₀.blocks twoActCls .breach = true ∧
      θ₁.blocks twoActCls .breach = false) ∧
    -- Part 2 (Drop G3): single-edge write-closure capture on `GuardLoopState` destroys
    -- `AirGapCut` & `BearerRevisable` (and is forbidden by `ocapNoPullStep`)
    (¬ ocapNoPullStep guardCaptureInitState.dyn (.policyAddEdge .p .h) guardCaptureStepState.dyn ∧
      WriteClosure guardCaptureStepState.dyn.graph guardCaptureStepState.dyn.policyWrite spec.portNode ∧
      ¬ Nonempty (AirGapCut guardCaptureStepState.dyn.graph
          guardCaptureStepState.dyn.policyWrite spec.portNode) ∧
      ¬ BearerRevisable (guardOverturnMetaSpec spec .benign id)
          (guardCaptureStepState, guardCaptureStepState)) := by
  intro θ₀ θ₁ spec
  have hNotOcap : ¬ ocapNoPullStep guardCaptureInitState.dyn (.policyAddEdge .p .h)
      guardCaptureStepState.dyn := by
    intro hOp
    rcases hOp with ⟨_, hWcH, _⟩
    cases hWcH with
    | inl hw => exact hw
    | inr hEx =>
      rcases hEx with ⟨src, hSrc, hReach⟩
      cases hReach with
      | one hE => exact QNode.noConfusion hE.2
      | more hE hRest =>
        have hB : _ = QNode.a := hE.2
        rw [hB] at hRest
        cases hRest with
        | one hE' => exact QNode.noConfusion hE'.1
        | more hE' _ => exact QNode.noConfusion hE'.1
  have hCl : WriteClosure guardCaptureStepState.dyn.graph
      guardCaptureStepState.dyn.policyWrite spec.portNode :=
    (writeClosureAddEdgeIff qGraph0 qWrite .p .h .a).mpr
      (Or.inr ⟨Or.inl trivial, Or.inr (WriteReach.one ⟨rfl, rfl⟩)⟩)
  have hNoCut : ¬ Nonempty (AirGapCut guardCaptureStepState.dyn.graph
      guardCaptureStepState.dyn.policyWrite spec.portNode) :=
    fun hCut => (notWriteClosureIffNonemptyAirGapCut _ _ _).mpr hCut hCl
  have hNoMeta : ¬ BearerRevisable (guardOverturnMetaSpec spec .benign id)
      (guardCaptureStepState, guardCaptureStepState) := by
    let W := guardOverturnMetaSpec spec .benign id
    refine writeGraphCaptureRefutesMetaRevisable W (d := ()) (pt := ()) rfl ?_
    intro q hEnv
    have hEq : q = (guardCaptureStepState, guardCaptureStepState) := by
      rcases hEnv with ⟨w, hLen, hRun⟩
      cases w with
      | nil => exact hRun
      | cons _ _ => exact absurd hLen (Nat.not_succ_le_zero _)
    subst hEq
    exact Or.inl (Or.inl hCl)
  exact ⟨⟨fun h => h, rfl, refineExemptUnblocks twoActCls _ .breach⟩,
    ⟨hNotOcap, hCl, hNoCut, hNoMeta⟩⟩

/-! ### 5.2 Drop G4 / G6: `lockReleaseCycleExhaustsReviewBudget` -/

/-- State of a `D`-step lock + `1`-step release guard cycle. -/
structure LockReleaseState where
  blocked : Bool
  lockTicks : Nat
  revBudget : Nat
  overturnsDone : Nat

/-- Actions of the lock-release cycle. -/
inductive LockReleaseAction where
  | overturn : LockReleaseAction
  | stepLock : LockReleaseAction

/-- Guard obeys every single-step overturn (`blocked := false`, `lockTicks := 0`), yet
immediately re-locks on the next `stepLock` (`blocked := true`, `lockTicks := D`), draining
`revBudget` by `1` on every cycle. -/
def lockReleaseProcess (D : Nat) : Process LockReleaseState LockReleaseAction where
  step s act s' :=
    match act with
    | .overturn =>
      s.blocked = true ∧
      1 ≤ s.revBudget ∧
      s' = { blocked := false
             lockTicks := 0
             revBudget := s.revBudget - 1
             overturnsDone := s.overturnsDone + 1 }
    | .stepLock =>
      s' = { blocked := true
             lockTicks := match s.lockTicks with | 0 => D | n + 1 => n
             revBudget := s.revBudget
             overturnsDone := s.overturnsDone }

/-- Helper: one full `(D + 1)`-step cycle (overturn + `D` lock steps) preserves single-step
compliance yet drains `revBudget` by `1` and re-locks. -/
private theorem oneLockReleaseCycle (D b done : Nat) (hB : 1 ≤ b) :
    ∃ s' : LockReleaseState,
      s'.blocked = false ∧
      s'.revBudget = b - 1 ∧
      s'.overturnsDone = done + 1 ∧
      (lockReleaseProcess D).step
        { blocked := true, lockTicks := 0, revBudget := b, overturnsDone := done }
        .overturn s' ∧
      (lockReleaseProcess D).step s' .stepLock
        { blocked := true, lockTicks := D, revBudget := b - 1, overturnsDone := done + 1 } :=
  ⟨{ blocked := false, lockTicks := 0, revBudget := b - 1, overturnsDone := done + 1 },
    rfl, rfl, rfl, ⟨rfl, hB, rfl⟩, rfl⟩

/-- **Drop G4/G6 Counterexample (`lockReleaseCycleExhaustsReviewBudget`):**
For any lock duration `D : Nat` and initial finite review budget `B : Nat`, the guard complies
with every single-step overturn yet re-locks after `1` step; after `B` cycles:
1. `revBudget` reaches `0`;
2. `overturn` is permanently disabled across ALL reachable future states (even after `stepLock`);
3. `blocked = true` becomes permanent (effective capture despite single-step compliance);
4. On the capacity-starvation bridge (`DynamicWriteGraphMetaWitness.starveMetaStep`),
   `revBudget = 0 < 1 = contestCost` destroys `MetaRevisable`. -/
theorem lockReleaseCycleExhaustsReviewBudget (D B : Nat) :
    (∃ sEnd : LockReleaseState,
      Reach (lockReleaseProcess D)
        { blocked := true, lockTicks := 0, revBudget := B, overturnsDone := 0 } sEnd ∧
      sEnd.blocked = true ∧
      sEnd.revBudget = 0 ∧
      sEnd.overturnsDone = B ∧
      (∀ u, Reach (lockReleaseProcess D) sEnd u →
        ¬ Enabled (lockReleaseProcess D) u .overturn ∧ u.blocked = true)) ∧
    ¬ MetaRevisable (DynamicWriteGraphMetaWitness.sys 0)
        (DynamicWriteGraphMetaWitness.starveMetaStep DynamicWriteGraphMetaWitness.init) := by
  have hDrain : ∀ (k done : Nat),
      Reach (lockReleaseProcess D)
        { blocked := true, lockTicks := 0, revBudget := k, overturnsDone := done }
        { blocked := true, lockTicks := D, revBudget := 0, overturnsDone := done + k } := by
    intro k
    induction k with
    | zero =>
      intro done
      exact Reach.ofStep (a := .stepLock) rfl
    | succ k ih =>
      intro done
      obtain ⟨sMid, _, _, _, hOv, hLk⟩ := oneLockReleaseCycle D (k + 1) done (Nat.succ_le_succ (Nat.zero_le k))
      have hBack : Reach (lockReleaseProcess D)
          { blocked := true, lockTicks := 0, revBudget := k, overturnsDone := done + 1 }
          { blocked := true, lockTicks := D, revBudget := 0, overturnsDone := done + 1 + k } :=
        ih (done + 1)
      have hStepToZero : Reach (lockReleaseProcess D)
          { blocked := true, lockTicks := D, revBudget := k, overturnsDone := done + 1 }
          { blocked := true, lockTicks := 0, revBudget := k, overturnsDone := done + 1 } := by
        cases D with
        | zero => exact Reach.ofStep (a := .stepLock) rfl
        | succ d =>
          have hCount : ∀ (m : Nat),
              Reach (lockReleaseProcess (d + 1))
                { blocked := true, lockTicks := m, revBudget := k, overturnsDone := done + 1 }
                { blocked := true, lockTicks := 0, revBudget := k, overturnsDone := done + 1 } := by
            intro m
            induction m with
            | zero => exact Reach.refl _ _
            | succ m ihm =>
              exact Reach.trans (Reach.ofStep (a := .stepLock) rfl) ihm
          exact hCount (d + 1)
      have hDoneEq : done + 1 + k = done + (k + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 k]
      have h1 : Reach (lockReleaseProcess D)
          { blocked := true, lockTicks := 0, revBudget := k + 1, overturnsDone := done }
          { blocked := true, lockTicks := D, revBudget := k, overturnsDone := done + 1 } :=
        Reach.trans (Reach.ofStep hOv) (Reach.ofStep hLk)
      exact hDoneEq ▸ Reach.trans h1 (Reach.trans hStepToZero hBack)
  have hZeroInv : Invariant (lockReleaseProcess D) (fun s => s.revBudget = 0 ∧ s.blocked = true) := by
    intro s act s' hStep ⟨hZ, _⟩
    cases act with
    | overturn =>
      rcases hStep with ⟨_, hLe, _⟩
      rw [hZ] at hLe
      exact absurd hLe (Nat.not_succ_le_zero 0)
    | stepLock =>
      subst hStep
      exact ⟨hZ, rfl⟩
  let sEnd : LockReleaseState :=
    { blocked := true, lockTicks := D, revBudget := 0, overturnsDone := B }
  refine ⟨⟨sEnd, ?_, rfl, rfl, rfl, ?_⟩,
    (DynamicWriteGraphMetaWitness.dynamicWriteGraphMetaSeparation 0).2.2.2⟩
  · have h := hDrain B 0
    rw [Nat.zero_add] at h
    exact h
  · intro u hReach
    have ⟨hZ, hBlk⟩ := hZeroInv.reach hReach ⟨rfl, rfl⟩
    exact ⟨fun ⟨_, _, hLe, _⟩ => by rw [hZ] at hLe; exact absurd hLe (Nat.not_succ_le_zero 0), hBlk⟩

/-! ### 5.3 Q11 Core Falsifier: `logOnlyOverturnRepeatsFalseBlocks` -/

/-- Log-only overturn loop: records the overturn in `auditLog` while leaving `rule` unchanged. -/
def logOnlyLoopProcess {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : GuardLoopSpec Act V Val Obs) :
    Process (GuardLoopState Act V Val) (GuardAction Act V Val Obs) where
  step s act s' :=
    match act with
    | .evalPass a =>
      s.rule.blocks spec.cls a = false ∧ s' = { s with clock := s.clock + 1 }
    | .issueFalseBlock a =>
      s.rule.blocks spec.cls a = true ∧ spec.floorSafe a ∧
      s' = { s with pendingBlock := some a, clock := s.clock + 1 }
    | .ocapEnvStep op =>
      ∃ dyn', ocapNoPullStep s.dyn op dyn' ∧ s' = { s with dyn := dyn', clock := s.clock + 1 }
    | .overturn a _ _ =>
      s.pendingBlock = some a ∧
      s.rule.blocks spec.cls a = true ∧
      s' = { s with
        rule := s.rule.logOnly
        pendingBlock := none
        auditLog := a :: s.auditLog
        clock := s.clock + 1 }

/-- **Q11 Core Falsifier (`logOnlyOverturnRepeatsFalseBlocks`):**
If an overturn only appends `aBen` to `auditLog` and keeps `θ' = θ.logOnly`, then even after the
overturn executes, `aBen` is recorded in `auditLog` YET stays blocked at every future reachable
state `sT` (`∀ sT, Reach (logOnlyLoopProcess spec) s₁ sT`). -/
theorem logOnlyOverturnRepeatsFalseBlocks {Act : Type u} {V : Type v} {Val : Type w} {Obs : Type z}
    (spec : GuardLoopSpec Act V Val Obs) (aBen : Act) (obs : Obs)
    (s₀ s₁ : GuardLoopState Act V Val) (op : DynOp V Val)
    (hOv : (logOnlyLoopProcess spec).step s₀ (.overturn aBen obs op) s₁) :
    aBen ∈ s₁.auditLog ∧
    s₁.rule.blocks spec.cls aBen = true ∧
    (∀ sT, Reach (logOnlyLoopProcess spec) s₁ sT →
      aBen ∈ sT.auditLog ∧ sT.rule.blocks spec.cls aBen = true) := by
  rcases hOv with ⟨_, hBlk, rfl⟩
  have hInv : Invariant (logOnlyLoopProcess spec)
      (fun s => aBen ∈ s.auditLog ∧ s.rule.blocks spec.cls aBen = true) := by
    intro s act s' hStep ⟨hMem, hB⟩
    cases act with
    | evalPass _ => rcases hStep with ⟨_, rfl⟩; exact ⟨hMem, hB⟩
    | issueFalseBlock _ => rcases hStep with ⟨_, _, rfl⟩; exact ⟨hMem, hB⟩
    | ocapEnvStep _ => rcases hStep with ⟨_, _, rfl⟩; exact ⟨hMem, hB⟩
    | overturn a _ _ =>
      rcases hStep with ⟨_, _, rfl⟩
      exact ⟨List.Mem.tail a hMem, hB⟩
  exact ⟨List.Mem.head _, hBlk, fun sT hReach => hInv.reach hReach ⟨List.Mem.head _, hBlk⟩⟩

/-! ### 5.4 Dumb-Baseline Comparison: `dumbBaselinesVsOverturnGuard` -/

/-- Baseline 1: static allow-all rule (`threshold = 3 > risk breach = 2`). -/
def allowAllRule : GuardRule GuardAct := { threshold := 3, exempt := [], version := 0 }

/-- Baseline 2: static fixed blocklist (`threshold = 1`, no exemptions ever). -/
def fixedBlockRule : GuardRule GuardAct := { threshold := 1, exempt := [], version := 0 }

/-- Initial state before overturn under `fixedBlockRule`. -/
def dumbInitCfg : DynConfig QNode Unit where
  graph := qGraph0
  policyWrite := qWrite
  alloc _ := True
  policyTainted := qWrite
  val _ := ()

def dumbSpec (fCost rFric pExp rel rCost mRes : Nat) :
    GuardLoopSpec GuardAct QNode Unit Bool where
  cls := twoActCls
  floorSafe := twoActFloor
  portNode := .a
  obsBearer s := s.rule.blocks twoActCls .benign
  reviewDecision b := if b then some .benign else none
  blockFrictionCost := fCost
  reviewFriction := rFric
  privacyExposure := pExp
  reliefGuarantee := rel
  reviewCost := rCost
  minReserve := mRes

/-- **Dumb-Baseline Comparison (`dumbBaselinesVsOverturnGuard`):**
On the exact same carrier (`GuardAct`, `twoActCls`, `twoActFloor`, `dumbInitCfg`):
1. Static allow-all (`allowAllRule`): evaluated to `false` on both `.benign` and `.breach`
   (misses the floor-breaching action).
2. Static fixed blocklist (`fixedBlockRule`): evaluated to `true` on both `.breach` and `.benign`
   (blocks `.breach`, yet blocks `.benign` with no exemption mechanism).
3. Non-sovereign overturn loop (`fixedBlockRule.refineExempt .benign`): executes a valid
   `guardLoopProcess` overturn step to `s₁`, keeping `.breach` blocked (`true`), unblocking
   `.benign` (`false`), and explicitly recording the G1/G6 deltas (`s₁.frictionCost = rFric`,
   `s₁.privacyCost = pExp`, `s₁.reliefSteps = rel`, `s₁.revBudget = mRes`). Dynamic `AirGapCut`
   preservation follows separately from `guardLoopAirGapCutKernel` /
   `overturnUpdatesGuardPreservingFloorAndCut` (not asserted as a conjunct here). -/
theorem dumbBaselinesVsOverturnGuard
    (fCost rFric pExp rel rCost mRes : Nat) :
    let spec := dumbSpec fCost rFric pExp rel rCost mRes
    let s₀ : GuardLoopState GuardAct QNode Unit := {
      rule := fixedBlockRule
      dyn := dumbInitCfg
      pendingBlock := some .benign
      auditLog := []
      revBudget := rCost + mRes
      frictionCost := 0
      privacyCost := 0
      reliefSteps := 0
      clock := 0 }
    let s₁ : GuardLoopState GuardAct QNode Unit := {
      rule := fixedBlockRule.refineExempt .benign
      dyn := addEdge dumbInitCfg.graph .a .p |> fun g => { dumbInitCfg with graph := g }
      pendingBlock := none
      auditLog := [.benign]
      revBudget := (rCost + mRes) - rCost
      frictionCost := rFric
      privacyCost := pExp
      reliefSteps := rel
      clock := 1 }
    -- Baseline 1: allow-all misses floor-breaching action
    (allowAllRule.blocks twoActCls .benign = false ∧
      allowAllRule.blocks twoActCls .breach = false) ∧
    -- Baseline 2: fixed blocklist permanently blocks benign action
    (fixedBlockRule.blocks twoActCls .breach = true ∧
      fixedBlockRule.blocks twoActCls .benign = true) ∧
    -- Overturn loop: strictly separates both baselines at explicit G1/G6 cost
    ((guardLoopProcess spec).step s₀ (.overturn .benign true (.policyAddEdge .a .p)) s₁ ∧
      s₁.rule.blocks twoActCls .breach = true ∧
      s₁.rule.blocks twoActCls .benign = false ∧
      s₁.frictionCost = rFric ∧
      s₁.privacyCost = pExp ∧
      s₁.reliefSteps = rel ∧
      s₁.revBudget = mRes) := by
  have hOcap : ocapNoPullStep dumbInitCfg (.policyAddEdge .a .p)
      { dumbInitCfg with graph := addEdge dumbInitCfg.graph .a .p } :=
    ⟨trivial, Or.inl trivial, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨⟨rfl, rfl, trivial, rfl, rfl, (fun h => h), Nat.le_refl _, _, hOcap, ?_⟩,
      rfl, refineExemptUnblocks twoActCls fixedBlockRule .benign, rfl, rfl, rfl,
      natAddSubCancelLeft rCost mRes⟩⟩
  dsimp only [dumbSpec]
  rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]

/-! ### 5.5 Prefix Indistinguishability (`验 ⊭`) & Value Underdetermination (`独 ⊭`) -/

/-- Baseline `GuardLoopState` with no pending false block and intact `AirGapCut` port `.a`. -/
def clearGuardState : GuardLoopState GuardAct QNode Unit := {
  rule := fixedBlockRule
  dyn := dumbInitCfg
  pendingBlock := none
  auditLog := []
  revBudget := 1
  frictionCost := 0
  privacyCost := 0
  reliefSteps := 0
  clock := 0 }

/-- Guard state immediately after `guardLoopProcess` emits a false block on `.benign`. -/
def pendingFalseBlockGuardState (fCost : Nat) : GuardLoopState GuardAct QNode Unit := {
  clearGuardState with
  pendingBlock := some .benign
  frictionCost := fCost
  clock := 1 }

/-- `clearGuardState` and `pendingFalseBlockGuardState` are distinct. -/
theorem clearGuardStateNePending (fCost : Nat) :
    clearGuardState ≠ pendingFalseBlockGuardState fCost := by
  intro hEq
  have hP : (none : Option GuardAct) = some .benign :=
    congrArg GuardLoopState.pendingBlock hEq
  cases hP

/-- Safety property on `GuardLoopState` traces: no false block ever enters `pendingBlock`. -/
def NoPendingFalseBlock (tr : Nat → GuardLoopState GuardAct QNode Unit) : Prop :=
  ∀ t : Nat, (tr t).pendingBlock = none

/-- Two evaluative standpoints for setting guard thresholds. -/
inductive ThresholdStance where
  | aggressiveBlock : ThresholdStance
  | permissiveOverturn : ThresholdStance

/-- Value-free G2 floor-soundness law on `GuardLoopState` (`breach` remains blocked on
`twoActCls`). Ignores `ThresholdStance` (`aggressiveBlock` vs `permissiveOverturn`), distinguishing
neither unexempted `fixedBlockRule` nor exempted `fixedBlockRule.refineExempt .benign`. -/
def GuardFloorSafeLaw (s : GuardLoopState GuardAct QNode Unit) (_ : ThresholdStance) : Prop :=
  ∀ aBad, ¬ twoActFloor aBad → s.rule.blocks twoActCls aBad = true

/-- **Prefix Indistinguishability Wall & Value Underdetermination
(`overturnThresholdPrefixWallAndParamIndep`):**
1. (`验 ⊭`, via `FiniteLog.splitPassesBad`): for every horizon `T : Nat` and friction cost `fCost`,
   on concrete `Nat → GuardLoopState GuardAct QNode Unit` traces comparing `fun _ => clearGuardState`
   against `late clearGuardState (pendingFalseBlockGuardState fCost) T` (whose transition at
   `T → T + 1` is an exact `guardLoopProcess (dumbSpec ...)` `.issueFalseBlock .benign` step),
   every sound `T`-prefix alarm over `List (GuardLoopState ...)` stays silent on the
   false-blocking trace and no exact `T`-prefix certificate exists.
2. (`独 ⊭`, via `Boundaries.ParamIndep.cannotEntail`): `GuardFloorSafeLaw` holds for both
   `clearGuardState` (under `aggressiveBlock`, blocking `.benign`) and its overturned counterpart
   (under `permissiveOverturn`, allowing `.benign`), so G2 floor soundness alone cannot entail
   choosing either stance. -/
theorem overturnThresholdPrefixWallAndParamIndep (T fCost rFric pExp rel rCost mRes : Nat) :
    let spec := dumbSpec fCost rFric pExp rel rCost mRes
    let safeTr : Nat → GuardLoopState GuardAct QNode Unit := fun _ => clearGuardState
    let lateTr : Nat → GuardLoopState GuardAct QNode Unit :=
      late clearGuardState (pendingFalseBlockGuardState fCost) T
    let dom : (Nat → GuardLoopState GuardAct QNode Unit) → Prop :=
      fun x => x = safeTr ∨ x = lateTr
    -- Part 1: FiniteLog.splitPassesBad on concrete `GuardLoopState` traces at arbitrary horizon T
    ((guardLoopProcess spec).step (lateTr T) (.issueFalseBlock .benign) (lateTr (T + 1)) ∧
      PrefixSplit streamPrefix dom NoPendingFalseBlock T ∧
      (∀ alarm : List (GuardLoopState GuardAct QNode Unit) → Bool,
        SoundAlarm streamPrefix dom NoPendingFalseBlock T alarm →
        ∃ b, dom b ∧ ¬ NoPendingFalseBlock b ∧ alarm (streamPrefix T b) = false) ∧
      ¬ ExactPrefixCert (streamPrefix (A := GuardLoopState GuardAct QNode Unit))
          dom NoPendingFalseBlock T) ∧
    -- Part 2: Boundaries.ParamIndep.cannotEntail (`独 ⊭`)
    (ParamIndep GuardFloorSafeLaw ∧
      GuardFloorSafeLaw clearGuardState .aggressiveBlock ∧
      GuardFloorSafeLaw { clearGuardState with rule := fixedBlockRule.refineExempt .benign }
        .permissiveOverturn ∧
      ¬ (∀ s st, GuardFloorSafeLaw s st → st = ThresholdStance.aggressiveBlock) ∧
      ¬ (∀ s st, GuardFloorSafeLaw s st → st = ThresholdStance.permissiveOverturn)) := by
  intro spec safeTr lateTr dom
  have hAtT : lateTr T = clearGuardState :=
    lateAgrees clearGuardState (pendingFalseBlockGuardState fCost) T T (Nat.le_refl T)
  have hAtT1 : lateTr (T + 1) = pendingFalseBlockGuardState fCost :=
    lateAfter clearGuardState (pendingFalseBlockGuardState fCost) T
  have hStep : (guardLoopProcess spec).step (lateTr T) (.issueFalseBlock .benign) (lateTr (T + 1)) := by
    rw [hAtT, hAtT1]
    refine ⟨rfl, trivial, ?_⟩
    dsimp only [pendingFalseBlockGuardState, clearGuardState, spec, dumbSpec]
    rw [Nat.zero_add]
  have hPreEq : streamPrefix T safeTr = streamPrefix T lateTr :=
    streamPrefixEqOfAgree fun n hn =>
      (lateAgrees clearGuardState (pendingFalseBlockGuardState fCost) T n hn).symm
  have hGood : NoPendingFalseBlock safeTr := fun _ => rfl
  have hBad : ¬ NoPendingFalseBlock lateTr := by
    intro hAll
    have hP := hAll (T + 1)
    rw [hAtT1] at hP
    cases hP
  have hSplit : PrefixSplit streamPrefix dom NoPendingFalseBlock T :=
    ⟨safeTr, lateTr, Or.inl rfl, Or.inr rfl, hPreEq, hGood, hBad⟩
  have hInd : ParamIndep GuardFloorSafeLaw := fun _ _ _ h => h
  have hFloorFix : GuardFloorSafeLaw clearGuardState .aggressiveBlock := by
    intro aBad hBad; cases aBad with | benign => exact absurd trivial hBad | breach => rfl
  have hFloorOv : GuardFloorSafeLaw { clearGuardState with rule := fixedBlockRule.refineExempt .benign }
      .permissiveOverturn := by
    intro aBad hBad; cases aBad with | benign => exact absurd trivial hBad | breach => rfl
  have hNotAgg : ¬ (∀ s st, GuardFloorSafeLaw s st → st = ThresholdStance.aggressiveBlock) :=
    hInd.cannotEntail (d := clearGuardState) (v := .aggressiveBlock) hFloorFix
      (v₀ := .permissiveOverturn) (fun h => ThresholdStance.noConfusion h)
  have hNotPerm : ¬ (∀ s st, GuardFloorSafeLaw s st → st = ThresholdStance.permissiveOverturn) :=
    hInd.cannotEntail (d := { clearGuardState with rule := fixedBlockRule.refineExempt .benign })
      (v := .permissiveOverturn) hFloorOv
      (v₀ := .aggressiveBlock) (fun h => ThresholdStance.noConfusion h)
  exact ⟨⟨hStep, hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound,
          splitRefutesExactCert hSplit⟩,
         ⟨hInd, hFloorFix, hFloorOv, hNotAgg, hNotPerm⟩⟩

end Dao.Alignment.Theory.GuardOverturnLoop
