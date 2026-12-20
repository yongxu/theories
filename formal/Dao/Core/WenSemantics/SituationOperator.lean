import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries

set_option genInjectivity false

/-!
# Situation-Operator Unified Bridge (`Dao.Core.WenSemantics.SituationOperator`, 一动 ≡ 情境收窄算子 × `DIR6` `Op 18`)

Distilled from:
- `DIR6` `Op 18` (`spec/wenli_sitop_v1.json`, `spec/parent_laws_v1.json`)
- `WenLi.Laws` + `WenLi.Naming` (`label_swap_preserves_truth`, `LueV`, `StrictQuote`)
- `daoli-elab::fiber_ir::LueGuard` (`shift_reopens_que`)

Formalizes:
1. **Stratification, Polarity, Carrier Roles, Origin, Badges & Subcodes:**
   `CarrierSort`, `CausalRole`, `Stratum`, `ActionPolarity`, `QuoteSeam`, `SketchOrigin`,
   `TrustBadge`, `OpenSubcode` (no `Repr`, zero `propext` in `DecidableEq`).
2. **Structured `B0PredExpr` AST & `LueGuard` / `LueGuardSpec`:**
   Zero-string-predicate `B0PredExpr` AST with total evaluator `B0PredExpr.eval`, semantic
   `LueGuard`, computable `LueGuardSpec`, `lueGuardShiftReopensQue`, and `shiftPreservesS1`.
3. **Non-Vacuous Situation Operator `SitOp` & Narrowing Composition:**
   `SitCost`, `SitOp`, `SitOp.withinHorizons`, `SitOp.admits`, `SitOp.narrow`,
   `situationNarrowComp` (`@[pillar P1 construction]`), `SitOp.toProcess`, `narrowStepRefines`.
4. **`CarrierBijection`, `BijectionInvariants` & Mother Relation `Refines`:**
   `CarrierBijection`, `BijectionInvariants`, `Refines` (`Prop`), `RefinesWitness` (`Type`),
   `refinesRefl`, `refinesTrans`, `refinesLabelSwapEquiv`, `refinesImpliesNonEmpty`.
5. **Open Parent-Law Catalog, `CompareVerdict` & `epistemicClamp`:**
   `ParentLawStatus`, `SeedLawTag`, `ParentLawEntry`, `seedParentLawCatalog`, `CoLawWitness`,
   `CompareVerdict`, `CompareEvidence`, `epistemicClamp`, `trustBadgeClamp`, and soundness theorems
   including `compareVerdictEquivFiberSplit` (`@[refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]`).
6. **Isolated Wire Serialization (`namespace Wire`):**
   Exact `wenli_sitop_v1.json` / `parent_laws_v1.json` wire strings.

All definitions and theorems are `Init`-only with strictly `#[]` axioms.
-/

namespace Dao.Core.WenSemantics.SituationOperator

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation

open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries

universe u v w z

/-! ## 1. Stratification, Polarity, Carrier Roles, Origin, Badges & Subcodes -/

/-- Carrier sort aligned 1:1 with `wenli_sitop_v1.json::$defs/CarrierSort`. -/
inductive CarrierSort where
  | vessel
  | entity
  | channel
  | observer
  | agent
  | horizon
  | claim
  | boolSort
  | ratSort
  | natSort
  | labelSort
  deriving BEq, DecidableEq

/-- Causal role aligned 1:1 with `wenli_sitop_v1.json::$defs/CausalRole`. -/
inductive CausalRole where
  | substrate
  | taker
  | source
  | observerRole
  | anchor
  | constraint
  | action
  | outcome
  | normativeTarget
  | anonymous
  deriving BEq, DecidableEq

/-- Four-Wall epistemic stratum aligned 1:1 with `wenli_sitop_v1.json::$defs/Stratum`. -/
inductive Stratum where
  | s1
  | s2
  | s3
  | uStratum
  deriving BEq, DecidableEq

/-- Action polarity aligned 1:1 with `wenli_sitop_v1.json::$defs/ActionPolarity`. -/
inductive ActionPolarity where
  | enacting
  | preventing
  | observing
  deriving BEq, DecidableEq

/-- Wall-4 strict quote stratification seam (`quoteDepth < maxQuoteDepth`). -/
structure QuoteSeam where
  quoteDepth : Nat
  maxQuoteDepth : Nat
  quotedSpan : Option Nat
  deriving BEq

private def decEqOptionNat : (a b : Option Nat) → Decidable (a = b)
  | none, none => isTrue rfl
  | none, some _ => isFalse (fun h => by cases h)
  | some _, none => isFalse (fun h => by cases h)
  | some m, some n =>
    match Nat.decEq m n with
    | isTrue h => isTrue (congrArg some h)
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)

/-- Constructive `0`-axiom `DecidableEq QuoteSeam` without `Option.some.injEq` (`propext`). -/
instance : DecidableEq QuoteSeam := fun a b =>
  match a, b with
  | ⟨qd1, mq1, qs1⟩, ⟨qd2, mq2, qs2⟩ =>
    match Nat.decEq qd1 qd2 with
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
    | isTrue hq =>
      match Nat.decEq mq1 mq2 with
      | isFalse h => isFalse (fun e => by cases e; exact h rfl)
      | isTrue hm =>
        match decEqOptionNat qs1 qs2 with
        | isFalse h => isFalse (fun e => by cases e; exact h rfl)
        | isTrue hs => by subst hq; subst hm; subst hs; exact isTrue rfl

/-- Wall-4 `StrictQuote` stratification predicate (`quoteDepth < maxQuoteDepth`). -/
def QuoteSeam.wellStratified (q : QuoteSeam) : Prop :=
  q.quoteDepth < q.maxQuoteDepth

theorem quoteSeamWellStratifiedIrrefl (n : Nat) (span : Option Nat) :
    ¬ QuoteSeam.wellStratified { quoteDepth := n, maxQuoteDepth := n, quotedSpan := span } :=
  Nat.lt_irrefl n

theorem quoteSeamWellStratifiedBlocksUpward {q : QuoteSeam}
    (hle : q.maxQuoteDepth ≤ q.quoteDepth) : ¬ q.wellStratified :=
  Nat.not_lt_of_ge hle

/-- Provenance origin of a situation-operator sketch (`wenli_sitop_v1.json::$defs/SketchOrigin`). -/
inductive SketchOrigin where
  | l1NativeWen
  | s2UntrustedSketch
  deriving BEq, DecidableEq

/-- Honest three-tier plus untrusted sketch trust badge (`wenli_sitop_v1.json::$defs/TrustBadge`). -/
inductive TrustBadge where
  | verifiedS1DualKernel
  | counterexampleEvalVerified
  | smtAttestedUncertified
  | s2UntrustedSketch
  deriving BEq, DecidableEq

/-- Mandatory fail-closed open-locus subcode (`wenli_sitop_v1.json::$defs/OpenSubcode`). -/
inductive OpenSubcode where
  | missingPremise
  | normativeS3
  | budgetExceeded
  | unmappedYet
  | vacuousConflict
  deriving BEq, DecidableEq

/-! ## 2. Structured `B0PredExpr` AST & `LueGuard` / `LueGuardSpec` -/

/-- Zero-float scalar value produced by evaluating a `B0PredExpr`. -/
inductive B0Value where
  | boolVal (b : Bool)
  | natVal (n : Nat)

def beqB0Value : B0Value → B0Value → Bool
  | .boolVal b1, .boolVal b2 => b1 == b2
  | .boolVal _, .natVal _ => false
  | .natVal _, .boolVal _ => false
  | .natVal n1, .natVal n2 => n1 == n2

instance : BEq B0Value := ⟨beqB0Value⟩

def B0Value.asBool : B0Value → Bool
  | .boolVal b => b
  | .natVal n => Nat.blt 0 n

def B0Value.asNat : B0Value → Nat
  | .natVal n => n
  | .boolVal b => if b then 1 else 0

/-- Structured `B0` predicate AST (never a free unparsed string). -/
inductive B0PredExpr where
  | var (name : String)
  | constBool (val : Bool)
  | constNat (val : Nat)
  | atom (pred : String) (args : List B0PredExpr)
  | notExpr (arg : B0PredExpr)
  | andExpr (args : List B0PredExpr)
  | orExpr (args : List B0PredExpr)
  | impExpr (lhs rhs : B0PredExpr)
  | eqExpr (lhs rhs : B0PredExpr)
  | ltExpr (lhs rhs : B0PredExpr)
  | leExpr (lhs rhs : B0PredExpr)

mutual
  private def b0PredExprBeqAux : B0PredExpr → B0PredExpr → Bool
    | .var n1, e2 =>
      match e2 with
      | .var n2 => n1 == n2
      | .constBool _ => false
      | .constNat _ => false
      | .atom _ _ => false
      | .notExpr _ => false
      | .andExpr _ => false
      | .orExpr _ => false
      | .impExpr _ _ => false
      | .eqExpr _ _ => false
      | .ltExpr _ _ => false
      | .leExpr _ _ => false
    | .constBool b1, e2 =>
      match e2 with
      | .var _ => false
      | .constBool b2 => b1 == b2
      | .constNat _ => false
      | .atom _ _ => false
      | .notExpr _ => false
      | .andExpr _ => false
      | .orExpr _ => false
      | .impExpr _ _ => false
      | .eqExpr _ _ => false
      | .ltExpr _ _ => false
      | .leExpr _ _ => false
    | .constNat n1, e2 =>
      match e2 with
      | .var _ => false
      | .constBool _ => false
      | .constNat n2 => n1 == n2
      | .atom _ _ => false
      | .notExpr _ => false
      | .andExpr _ => false
      | .orExpr _ => false
      | .impExpr _ _ => false
      | .eqExpr _ _ => false
      | .ltExpr _ _ => false
      | .leExpr _ _ => false
    | .atom p1 a1, e2 =>
      match e2 with
      | .var _ => false
      | .constBool _ => false
      | .constNat _ => false
      | .atom p2 a2 => p1 == p2 && b0PredExprListBeqAux a1 a2
      | .notExpr _ => false
      | .andExpr _ => false
      | .orExpr _ => false
      | .impExpr _ _ => false
      | .eqExpr _ _ => false
      | .ltExpr _ _ => false
      | .leExpr _ _ => false
    | .notExpr e1, e2 =>
      match e2 with
      | .var _ => false
      | .constBool _ => false
      | .constNat _ => false
      | .atom _ _ => false
      | .notExpr e2' => b0PredExprBeqAux e1 e2'
      | .andExpr _ => false
      | .orExpr _ => false
      | .impExpr _ _ => false
      | .eqExpr _ _ => false
      | .ltExpr _ _ => false
      | .leExpr _ _ => false
    | .andExpr a1, e2 =>
      match e2 with
      | .var _ => false
      | .constBool _ => false
      | .constNat _ => false
      | .atom _ _ => false
      | .notExpr _ => false
      | .andExpr a2 => b0PredExprListBeqAux a1 a2
      | .orExpr _ => false
      | .impExpr _ _ => false
      | .eqExpr _ _ => false
      | .ltExpr _ _ => false
      | .leExpr _ _ => false
    | .orExpr a1, e2 =>
      match e2 with
      | .var _ => false
      | .constBool _ => false
      | .constNat _ => false
      | .atom _ _ => false
      | .notExpr _ => false
      | .andExpr _ => false
      | .orExpr a2 => b0PredExprListBeqAux a1 a2
      | .impExpr _ _ => false
      | .eqExpr _ _ => false
      | .ltExpr _ _ => false
      | .leExpr _ _ => false
    | .impExpr l1 r1, e2 =>
      match e2 with
      | .var _ => false
      | .constBool _ => false
      | .constNat _ => false
      | .atom _ _ => false
      | .notExpr _ => false
      | .andExpr _ => false
      | .orExpr _ => false
      | .impExpr l2 r2 => b0PredExprBeqAux l1 l2 && b0PredExprBeqAux r1 r2
      | .eqExpr _ _ => false
      | .ltExpr _ _ => false
      | .leExpr _ _ => false
    | .eqExpr l1 r1, e2 =>
      match e2 with
      | .var _ => false
      | .constBool _ => false
      | .constNat _ => false
      | .atom _ _ => false
      | .notExpr _ => false
      | .andExpr _ => false
      | .orExpr _ => false
      | .impExpr _ _ => false
      | .eqExpr l2 r2 => b0PredExprBeqAux l1 l2 && b0PredExprBeqAux r1 r2
      | .ltExpr _ _ => false
      | .leExpr _ _ => false
    | .ltExpr l1 r1, e2 =>
      match e2 with
      | .var _ => false
      | .constBool _ => false
      | .constNat _ => false
      | .atom _ _ => false
      | .notExpr _ => false
      | .andExpr _ => false
      | .orExpr _ => false
      | .impExpr _ _ => false
      | .eqExpr _ _ => false
      | .ltExpr l2 r2 => b0PredExprBeqAux l1 l2 && b0PredExprBeqAux r1 r2
      | .leExpr _ _ => false
    | .leExpr l1 r1, e2 =>
      match e2 with
      | .var _ => false
      | .constBool _ => false
      | .constNat _ => false
      | .atom _ _ => false
      | .notExpr _ => false
      | .andExpr _ => false
      | .orExpr _ => false
      | .impExpr _ _ => false
      | .eqExpr _ _ => false
      | .ltExpr _ _ => false
      | .leExpr l2 r2 => b0PredExprBeqAux l1 l2 && b0PredExprBeqAux r1 r2

  private def b0PredExprListBeqAux : List B0PredExpr → List B0PredExpr → Bool
    | [], [] => true
    | [], _ :: _ => false
    | _ :: _, [] => false
    | x :: xs, y :: ys => b0PredExprBeqAux x y && b0PredExprListBeqAux xs ys
end

instance : BEq B0PredExpr := ⟨b0PredExprBeqAux⟩

/-- Valuation environment for evaluating `B0PredExpr`. -/
structure B0Env where
  vars : String → B0Value
  atoms : String → List B0Value → Bool

mutual
  private def evalValAux (env : B0Env) : B0PredExpr → B0Value
    | .var name => env.vars name
    | .constBool b => .boolVal b
    | .constNat n => .natVal n
    | .atom pred args => .boolVal (env.atoms pred (evalValListAux env args))
    | .notExpr e => .boolVal (!(B0Value.asBool (evalValAux env e)))
    | .andExpr args => .boolVal (evalAllTrueAux env args)
    | .orExpr args => .boolVal (evalAnyTrueAux env args)
    | .impExpr l r =>
      .boolVal (!(B0Value.asBool (evalValAux env l)) || B0Value.asBool (evalValAux env r))
    | .eqExpr l r => .boolVal (evalValAux env l == evalValAux env r)
    | .ltExpr l r =>
      .boolVal (Nat.blt (B0Value.asNat (evalValAux env l)) (B0Value.asNat (evalValAux env r)))
    | .leExpr l r =>
      .boolVal (Nat.ble (B0Value.asNat (evalValAux env l)) (B0Value.asNat (evalValAux env r)))

  private def evalValListAux (env : B0Env) : List B0PredExpr → List B0Value
    | [] => []
    | e :: es => evalValAux env e :: evalValListAux env es

  private def evalAllTrueAux (env : B0Env) : List B0PredExpr → Bool
    | [] => true
    | e :: es => B0Value.asBool (evalValAux env e) && evalAllTrueAux env es

  private def evalAnyTrueAux (env : B0Env) : List B0PredExpr → Bool
    | [] => false
    | e :: es => B0Value.asBool (evalValAux env e) || evalAnyTrueAux env es
end

/-- Total `0`-axiom evaluator of a `B0PredExpr` to `B0Value`. -/
def B0PredExpr.evalVal (env : B0Env) (e : B0PredExpr) : B0Value :=
  evalValAux env e

/-- Total `0`-axiom Boolean evaluator of a `B0PredExpr`. -/
def B0PredExpr.eval (env : B0Env) (e : B0PredExpr) : Bool :=
  B0Value.asBool (evalValAux env e)

theorem b0PredExprEvalConstBool (env : B0Env) (b : Bool) :
    (B0PredExpr.constBool b).eval env = b := rfl

theorem b0PredExprEvalNot (env : B0Env) (e : B0PredExpr) :
    (B0PredExpr.notExpr e).eval env = !(e.eval env) := rfl

theorem b0PredExprEvalLt (env : B0Env) (m n : Nat) :
    (B0PredExpr.ltExpr (.constNat m) (.constNat n)).eval env = true ↔ m < n :=
  natBltTrueIff

theorem b0PredExprEvalLe (env : B0Env) (m n : Nat) :
    (B0PredExpr.leExpr (.constNat m) (.constNat n)).eval env = true ↔ m ≤ n :=
  natBleTrueIff m n

/-- Constructive `Nat` list membership test without `propext`. -/
def natMemBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || natMemBool x ys

theorem natMemBoolTrueIff (x : Nat) : ∀ xs : List Nat, natMemBool x xs = true ↔ x ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun m => nomatch m⟩
  | _ :: ys =>
    orTrueIff.trans
      ⟨fun h => match h with
        | .inl hx => memConsIff.mpr (.inl (natBeqTrueIff.mp hx))
        | .inr hy => memConsIff.mpr (.inr ((natMemBoolTrueIff x ys).mp hy)),
       fun m => match memConsCases m with
        | .inl hx => .inl (natBeqTrueIff.mpr hx)
        | .inr hy => .inr ((natMemBoolTrueIff x ys).mpr hy)⟩

/-- Semantic horizon-guarded `略(境)` assumption (`scope` and `guard` kept independent so `gammaS2`
is non-tautological). -/
structure LueGuard (S : Type u) where
  scope : S → Prop
  guard : S → Prop

/-- Computable horizon-guarded `LueGuard` specification backed by structured `B0PredExpr`. -/
structure LueGuardSpec where
  scopeId : Nat
  predicate : B0PredExpr
  invalidatedBy : List B0PredExpr
  requiresProbe : Bool
  invalidatedHorizons : List Nat
  activeHorizon : Nat
  closed : Bool
  stratum : Stratum
  deriving BEq

/-- Checks whether the guard's active horizon matches `scopeId` and is not invalidated. -/
def LueGuardSpec.horizonActive (spec : LueGuardSpec) : Bool :=
  Nat.beq spec.activeHorizon spec.scopeId && !(natMemBool spec.activeHorizon spec.invalidatedHorizons)

/-- Lowers a computable `LueGuardSpec` to a semantic `LueGuard S`. -/
def LueGuardSpec.toLueGuard {S : Type u} (spec : LueGuardSpec)
    (horizonOf : S → Nat) (envOf : S → B0Env) : LueGuard S where
  scope σ := horizonOf σ = spec.scopeId ∧ ¬ (horizonOf σ ∈ spec.invalidatedHorizons)
  guard σ := spec.predicate.eval (envOf σ) = true ∧
    ∀ inv, inv ∈ spec.invalidatedBy → inv.eval (envOf σ) = false

/-! ## 3. Non-Vacuous Situation Operator `SitOp` & Narrowing Composition -/

/-- Ledger of situation-operator execution cost, reserve drain, and dynamic step retractions. -/
structure SitCost where
  cost : Nat
  drain : Nat
  retracted : Nat
  deriving BEq, DecidableEq

/-- Canonical situation-narrowing operator `(S, Φ_S1, Γ_S2, Δ_open, μ)` with Wall-4 seam and
trust/cost metadata. -/
structure SitOp (S : Type u) where
  phiS1 : S → Prop
  gammaS2 : List (LueGuard S)
  deltaOpen : List OpenSubcode
  mu : ActionPolarity
  seam : QuoteSeam
  origin : SketchOrigin
  badge : TrustBadge
  costLedger : SitCost

/-- All empirical horizon scopes in `op.gammaS2` hold at `σ`. -/
def SitOp.withinHorizons {S : Type u} (op : SitOp S) (σ : S) : Prop :=
  ∀ g, g ∈ op.gammaS2 → g.scope σ

/-- Non-vacuous guarded admissibility: `Φ_S1 σ`, contextual hypothesis `H σ`, and every
`LueGuard` in `Γ_S2` satisfies both its `scope` and `guard` at `σ`. -/
def SitOp.admits {S : Type u} (op : SitOp S) (H : S → Prop) (σ : S) : Prop :=
  op.phiS1 σ ∧ H σ ∧ (∀ g, g ∈ op.gammaS2 → g.scope σ ∧ g.guard σ)

/-- Shifting outside any active `LueGuard`'s scope falsifies `withinHorizons` and `admits` while
leaving the analytic structural constraint `op.phiS1 σ` intact. -/
theorem shiftPreservesS1 {S : Type u} (op : SitOp S) (H : S → Prop)
    {g : LueGuard S} (hg : g ∈ op.gammaS2) {σ : S}
    (hS1 : op.phiS1 σ) (hOutside : ¬ g.scope σ) :
    op.phiS1 σ ∧ ¬ op.withinHorizons σ ∧ ¬ op.admits H σ :=
  ⟨hS1,
   fun hWithin => hOutside (hWithin g hg),
   fun hAdmits => hOutside (hAdmits.2.2 g hg).1⟩

/-- Crossing outside a `LueGuard`'s scope across a surface-identical pair `(σ₀, σShift)` creates an
observational `FiberSplit` on `op.admits H` and prevents any sound `proj`-factored `TriVerdict`
from returning `.allow`, reopening `.openLocus` (`QueV`). -/
theorem lueGuardShiftReopensQue {S : Type u} {Obs : Type v}
    (op : SitOp S) (H : S → Prop) (proj : S → Obs)
    {g : LueGuard S} (hg : g ∈ op.gammaS2) {σ₀ σShift : S}
    (hAgree : proj σ₀ = proj σShift) (hIn : op.admits H σ₀)
    (hOutside : ¬ g.scope σShift)
    (verdict : Obs → TriVerdict)
    (hSound : ∀ σ, verdict (proj σ) = .allow → op.admits H σ) :
    ¬ op.withinHorizons σShift ∧
    ¬ op.admits H σShift ∧
    FiberSplit proj (op.admits H) ∧
    verdict (proj σ₀) ≠ .allow ∧
    (∀ v, TriVerdict.le .openLocus v) := by
  have hNotWithin : ¬ op.withinHorizons σShift := fun hW => hOutside (hW g hg)
  have hNotAdmits : ¬ op.admits H σShift := fun hA => hOutside (hA.2.2 g hg).1
  have hSplit : FiberSplit proj (op.admits H) := ⟨σ₀, σShift, hAgree, hIn, hNotAdmits⟩
  have hNotAllow : verdict (proj σ₀) ≠ .allow := fun hAllow =>
    hNotAdmits (hSound σShift (hAgree ▸ hAllow))
  exact ⟨hNotWithin, hNotAdmits, hSplit, hNotAllow, triVerdictOpenLocusBottom⟩

theorem lueGuardSpecShiftBlocksScope {S : Type u} (spec : LueGuardSpec)
    (horizonOf : S → Nat) (envOf : S → B0Env) {σ : S}
    (hActive : spec.horizonActive = false) (hAt : horizonOf σ = spec.activeHorizon) :
    ¬ (spec.toLueGuard horizonOf envOf).scope σ := by
  intro ⟨hId, hNotInv⟩
  have hId' : spec.activeHorizon = spec.scopeId := hAt.symm.trans hId
  have hBeq : Nat.beq spec.activeHorizon spec.scopeId = true := natBeqTrueIff.mpr hId'
  have hMem : natMemBool spec.activeHorizon spec.invalidatedHorizons = true := by
    unfold LueGuardSpec.horizonActive at hActive
    rw [hBeq] at hActive
    cases hm : natMemBool spec.activeHorizon spec.invalidatedHorizons with
    | true => rfl
    | false =>
      rw [hm] at hActive
      exact Bool.noConfusion hActive
  exact hNotInv (hAt ▸ (natMemBoolTrueIff spec.activeHorizon spec.invalidatedHorizons).mp hMem)

private def narrowTrustBadge : TrustBadge → TrustBadge → TrustBadge
  | .verifiedS1DualKernel, .verifiedS1DualKernel => .verifiedS1DualKernel
  | .verifiedS1DualKernel, .counterexampleEvalVerified => .counterexampleEvalVerified
  | .verifiedS1DualKernel, .smtAttestedUncertified => .smtAttestedUncertified
  | .verifiedS1DualKernel, .s2UntrustedSketch => .s2UntrustedSketch
  | .counterexampleEvalVerified, .verifiedS1DualKernel => .counterexampleEvalVerified
  | .counterexampleEvalVerified, .counterexampleEvalVerified => .counterexampleEvalVerified
  | .counterexampleEvalVerified, .smtAttestedUncertified => .smtAttestedUncertified
  | .counterexampleEvalVerified, .s2UntrustedSketch => .s2UntrustedSketch
  | .smtAttestedUncertified, .verifiedS1DualKernel => .smtAttestedUncertified
  | .smtAttestedUncertified, .counterexampleEvalVerified => .smtAttestedUncertified
  | .smtAttestedUncertified, .smtAttestedUncertified => .smtAttestedUncertified
  | .smtAttestedUncertified, .s2UntrustedSketch => .s2UntrustedSketch
  | .s2UntrustedSketch, .verifiedS1DualKernel => .s2UntrustedSketch
  | .s2UntrustedSketch, .counterexampleEvalVerified => .s2UntrustedSketch
  | .s2UntrustedSketch, .smtAttestedUncertified => .s2UntrustedSketch
  | .s2UntrustedSketch, .s2UntrustedSketch => .s2UntrustedSketch

/-- Conjunction/narrowing of two situation operators on the same state space `S`. -/
def SitOp.narrow {S : Type u} (op₁ op₂ : SitOp S) : SitOp S where
  phiS1 σ := op₁.phiS1 σ ∧ op₂.phiS1 σ
  gammaS2 := op₁.gammaS2 ++ op₂.gammaS2
  deltaOpen := op₁.deltaOpen ++ op₂.deltaOpen
  mu := op₁.mu
  seam :=
    { quoteDepth := natMax op₁.seam.quoteDepth op₂.seam.quoteDepth
      maxQuoteDepth := natMin op₁.seam.maxQuoteDepth op₂.seam.maxQuoteDepth
      quotedSpan := match op₁.seam.quotedSpan with
        | some s => some s
        | none => op₂.seam.quotedSpan }
  origin := match op₁.origin, op₂.origin with
    | .l1NativeWen, .l1NativeWen => .l1NativeWen
    | .l1NativeWen, .s2UntrustedSketch => .s2UntrustedSketch
    | .s2UntrustedSketch, .l1NativeWen => .s2UntrustedSketch
    | .s2UntrustedSketch, .s2UntrustedSketch => .s2UntrustedSketch
  badge := match op₁.origin, op₂.origin with
    | .l1NativeWen, .l1NativeWen => narrowTrustBadge op₁.badge op₂.badge
    | .l1NativeWen, .s2UntrustedSketch => .s2UntrustedSketch
    | .s2UntrustedSketch, .l1NativeWen => .s2UntrustedSketch
    | .s2UntrustedSketch, .s2UntrustedSketch => .s2UntrustedSketch
  costLedger :=
    { cost := op₁.costLedger.cost + op₂.costLedger.cost
      drain := op₁.costLedger.drain + op₂.costLedger.drain
      retracted := op₁.costLedger.retracted + op₂.costLedger.retracted }

/-- **Situation Narrowing Composition (P1 construction):**
`SitOp.narrow op₁ op₂` admits `σ` under `H` iff both `op₁` and `op₂` admit `σ` under `H`. -/
@[pillar P1 construction]
theorem situationNarrowComp {S : Type u} (op₁ op₂ : SitOp S) (H : S → Prop) (σ : S) :
    (op₁.narrow op₂).admits H σ ↔ op₁.admits H σ ∧ op₂.admits H σ := by
  constructor
  · rintro ⟨⟨hPhi1, hPhi2⟩, hH, hGam⟩
    refine ⟨⟨hPhi1, hH, fun g hg => hGam g (memAppendIff.mpr (.inl hg))⟩,
            ⟨hPhi2, hH, fun g hg => hGam g (memAppendIff.mpr (.inr hg))⟩⟩
  · rintro ⟨⟨hPhi1, hH, hGam1⟩, ⟨hPhi2, _, hGam2⟩⟩
    refine ⟨⟨hPhi1, hPhi2⟩, hH, fun g hg => ?_⟩
    cases memAppendCases hg with
    | inl h1 => exact hGam1 g h1
    | inr h2 => exact hGam2 g h2

/-- Induced `Unfolding.Process` restricting transitions to `op.admits H`-admissible states. -/
def SitOp.toProcess {S : Type u} {A : Type v}
    (op : SitOp S) (H : S → Prop) (baseStep : S → A → S → Prop) : Process S A where
  step s a t := op.admits H s ∧ baseStep s a t ∧ op.admits H t

theorem narrowStepRefines {S : Type u} {A : Type v}
    (op₁ op₂ : SitOp S) (H : S → Prop) (baseStep : S → A → S → Prop) :
    (∀ s a t, ((op₁.narrow op₂).toProcess H baseStep).step s a t →
      (op₁.toProcess H baseStep).step s a t ∧ (op₂.toProcess H baseStep).step s a t) ∧
    (∀ s as t, Trace ((op₁.narrow op₂).toProcess H baseStep) s as t →
      Trace (op₁.toProcess H baseStep) s as t ∧ Trace (op₂.toProcess H baseStep) s as t) ∧
    (∀ s t, Reach ((op₁.narrow op₂).toProcess H baseStep) s t →
      Reach (op₁.toProcess H baseStep) s t ∧ Reach (op₂.toProcess H baseStep) s t) := by
  have hStep : ∀ s a t, ((op₁.narrow op₂).toProcess H baseStep).step s a t →
      (op₁.toProcess H baseStep).step s a t ∧ (op₂.toProcess H baseStep).step s a t := by
    intro s a t ⟨hs, hBase, ht⟩
    have hs' := (situationNarrowComp op₁ op₂ H s).mp hs
    have ht' := (situationNarrowComp op₁ op₂ H t).mp ht
    exact ⟨⟨hs'.1, hBase, ht'.1⟩, ⟨hs'.2, hBase, ht'.2⟩⟩
  refine ⟨hStep, ?_, ?_⟩
  · intro s as t hTr
    exact ⟨traceMap (fun u a v h => (hStep u a v h).1) hTr,
           traceMap (fun u a v h => (hStep u a v h).2) hTr⟩
  · intro s t hReach
    exact ⟨Reach.map (fun u a v h => (hStep u a v h).1) hReach,
           Reach.map (fun u a v h => (hStep u a v h).2) hReach⟩

/-! ## 4. `CarrierBijection`, `BijectionInvariants` & Mother Relation `Refines` -/

/-- Explicit constructive bijection between state carriers `SA` and `SB`. -/
structure CarrierBijection (SA : Type u) (SB : Type v) where
  toFun : SA → SB
  invFun : SB → SA
  leftInv : ∀ a, invFun (toFun a) = a
  rightInv : ∀ b, toFun (invFun b) = b

def CarrierBijection.id (S : Type u) : CarrierBijection S S where
  toFun s := s
  invFun s := s
  leftInv _ := rfl
  rightInv _ := rfl

def CarrierBijection.comp {SA : Type u} {SB : Type v} {SC : Type w}
    (π₁ : CarrierBijection SA SB) (π₂ : CarrierBijection SB SC) :
    CarrierBijection SA SC where
  toFun a := π₂.toFun (π₁.toFun a)
  invFun c := π₁.invFun (π₂.invFun c)
  leftInv a := (congrArg π₁.invFun (π₂.leftInv (π₁.toFun a))).trans (π₁.leftInv a)
  rightInv c := (congrArg π₂.toFun (π₁.rightInv (π₂.invFun c))).trans (π₂.rightInv c)

def CarrierBijection.symm {SA : Type u} {SB : Type v}
    (π : CarrierBijection SA SB) : CarrierBijection SB SA where
  toFun := π.invFun
  invFun := π.toFun
  leftInv := π.rightInv
  rightInv := π.leftInv

/-- Descriptor of a carrier node in a situation-operator graph. -/
structure CarrierDesc where
  id : Nat
  sort : CarrierSort
  role : CausalRole
  stratum : Stratum
  deriving BEq, DecidableEq

/-- Descriptor of an operator edge in a situation-operator graph. -/
structure OpDesc where
  id : Nat
  src : List Nat
  dst : List Nat
  polarity : ActionPolarity
  stratum : Stratum
  deriving BEq

/-- The four structural invariants required of any valid carrier/operator bijection (`wenli_sitop_v1.json`). -/
structure BijectionInvariants (carrierMap opMap : Nat → Nat)
    (carriersA carriersB : List CarrierDesc) (opsA opsB : List OpDesc)
    (polA polB : ActionPolarity) : Prop where
  sortPreserving : ∀ c, c ∈ carriersA → ∃ c', c' ∈ carriersB ∧ c'.id = carrierMap c.id ∧ c.sort = c'.sort
  causalRoleNonErasing : ∀ c, c ∈ carriersA → ∃ c', c' ∈ carriersB ∧ c'.id = carrierMap c.id ∧ c.role = c'.role
  polarityPreserving : polA = polB ∧
    (∀ op, op ∈ opsA → ∃ op', op' ∈ opsB ∧ op'.id = opMap op.id ∧ op.polarity = op'.polarity)
  directionPreserving : ∀ op, op ∈ opsA → ∃ op', op' ∈ opsB ∧
    op'.id = opMap op.id ∧ op.src.map carrierMap = op'.src ∧ op.dst.map carrierMap = op'.dst

private theorem listMapId {α : Type u} : ∀ l : List α, l.map (fun x => x) = l
  | [] => rfl
  | _ :: xs => congrArg (_ :: ·) (listMapId xs)

theorem bijectionInvariantsId (carriers : List CarrierDesc) (ops : List OpDesc) (pol : ActionPolarity) :
    BijectionInvariants (fun x => x) (fun x => x) carriers carriers ops ops pol pol where
  sortPreserving c hc := ⟨c, hc, rfl, rfl⟩
  causalRoleNonErasing c hc := ⟨c, hc, rfl, rfl⟩
  polarityPreserving := ⟨rfl, fun op hop => ⟨op, hop, rfl, rfl⟩⟩
  directionPreserving op hop := ⟨op, hop, rfl, listMapId op.src, listMapId op.dst⟩

/-- **Single Mother Relation `Refines π H A B` (`Prop`):**
non-vacuous (`nonEmpty`), polarity-preserving (`A.mu = B.mu`), and
admissibility-entailing (`∀ σ, H σ → A.admits H σ → B.admits (fun b => H (π.invFun b)) (π.toFun σ)`). -/
structure Refines {SA : Type u} {SB : Type v}
    (π : CarrierBijection SA SB) (H : SA → Prop) (A : SitOp SA) (B : SitOp SB) : Prop where
  polarityPreserved : A.mu = B.mu
  nonEmpty : ∃ σA : SA, H σA ∧ A.admits H σA ∧ B.admits (fun b => H (π.invFun b)) (π.toFun σA)
  entails : ∀ σ, H σ → A.admits H σ → B.admits (fun b => H (π.invFun b)) (π.toFun σ)

/-- Constructive `Type`-level refinement witness avoiding `Prop → Type` elimination. -/
structure RefinesWitness {SA : Type u} {SB : Type v}
    (π : CarrierBijection SA SB) (H : SA → Prop) (A : SitOp SA) (B : SitOp SB) : Type u where
  polarityPreserved : A.mu = B.mu
  witnessA : SA
  witnessH : H witnessA
  witnessSatA : A.admits H witnessA
  witnessSatB : B.admits (fun b => H (π.invFun b)) (π.toFun witnessA)
  entails : ∀ σ, H σ → A.admits H σ → B.admits (fun b => H (π.invFun b)) (π.toFun σ)

def RefinesWitness.toRefines {SA : Type u} {SB : Type v}
    {π : CarrierBijection SA SB} {H : SA → Prop} {A : SitOp SA} {B : SitOp SB}
    (w : RefinesWitness π H A B) : Refines π H A B where
  polarityPreserved := w.polarityPreserved
  nonEmpty := ⟨w.witnessA, w.witnessH, w.witnessSatA, w.witnessSatB⟩
  entails := w.entails

def refinesWitnessRefl {S : Type u} (H : S → Prop) (A : SitOp S)
    {σ₀ : S} (hH : H σ₀) (hSat : A.admits H σ₀) :
    RefinesWitness (CarrierBijection.id S) H A A where
  polarityPreserved := rfl
  witnessA := σ₀
  witnessH := hH
  witnessSatA := hSat
  witnessSatB := hSat
  entails _ _ h := h

theorem refinesRefl {S : Type u} (H : S → Prop) (A : SitOp S)
    {σ₀ : S} (hH : H σ₀) (hSat : A.admits H σ₀) :
    Refines (CarrierBijection.id S) H A A :=
  (refinesWitnessRefl H A hH hSat).toRefines

def refinesWitnessTrans {SA : Type u} {SB : Type v} {SC : Type w}
    {π₁ : CarrierBijection SA SB} {π₂ : CarrierBijection SB SC}
    {H : SA → Prop} {A : SitOp SA} {B : SitOp SB} {C : SitOp SC}
    (r₁ : RefinesWitness π₁ H A B)
    (r₂ : RefinesWitness π₂ (fun b => H (π₁.invFun b)) B C) :
    RefinesWitness (π₁.comp π₂) H A C where
  polarityPreserved := r₁.polarityPreserved.trans r₂.polarityPreserved
  witnessA := r₁.witnessA
  witnessH := r₁.witnessH
  witnessSatA := r₁.witnessSatA
  witnessSatB :=
    have hH1 : H (π₁.invFun (π₁.toFun r₁.witnessA)) := by
      rw [π₁.leftInv r₁.witnessA]
      exact r₁.witnessH
    r₂.entails (π₁.toFun r₁.witnessA) hH1 r₁.witnessSatB
  entails σ hH hSat :=
    have hB := r₁.entails σ hH hSat
    have hHB : H (π₁.invFun (π₁.toFun σ)) := by
      rw [π₁.leftInv σ]
      exact hH
    r₂.entails (π₁.toFun σ) hHB hB

theorem refinesTrans {SA : Type u} {SB : Type v} {SC : Type w}
    {π₁ : CarrierBijection SA SB} {π₂ : CarrierBijection SB SC}
    {H : SA → Prop} {A : SitOp SA} {B : SitOp SB} {C : SitOp SC}
    (r₁ : Refines π₁ H A B) (r₂ : Refines π₂ (fun b => H (π₁.invFun b)) B C) :
    Refines (π₁.comp π₂) H A C where
  polarityPreserved := r₁.polarityPreserved.trans r₂.polarityPreserved
  nonEmpty :=
    match r₁.nonEmpty with
    | ⟨σA, hH, hSatA, hSatB⟩ =>
      have hH1 : H (π₁.invFun (π₁.toFun σA)) := by
        rw [π₁.leftInv σA]
        exact hH
      ⟨σA, hH, hSatA, r₂.entails (π₁.toFun σA) hH1 hSatB⟩
  entails σ hH hSat :=
    have hB := r₁.entails σ hH hSat
    have hHB : H (π₁.invFun (π₁.toFun σ)) := by
      rw [π₁.leftInv σ]
      exact hH
    r₂.entails (π₁.toFun σ) hHB hB

/-- Transports a `LueGuard` across a carrier bijection `π`. -/
def LueGuard.transport {SA : Type u} {SB : Type v}
    (π : CarrierBijection SA SB) (g : LueGuard SA) : LueGuard SB where
  scope b := g.scope (π.invFun b)
  guard b := g.guard (π.invFun b)

/-- Transports a `SitOp` across a carrier bijection `π` (alpha-renaming / label swap). -/
def SitOp.transport {SA : Type u} {SB : Type v}
    (π : CarrierBijection SA SB) (A : SitOp SA) : SitOp SB where
  phiS1 b := A.phiS1 (π.invFun b)
  gammaS2 := A.gammaS2.map (LueGuard.transport π)
  deltaOpen := A.deltaOpen
  mu := A.mu
  seam := A.seam
  origin := A.origin
  badge := A.badge
  costLedger := A.costLedger

theorem transportAdmitsIff {SA : Type u} {SB : Type v}
    (π : CarrierBijection SA SB) (H : SA → Prop) (A : SitOp SA) (σ : SA) :
    A.admits H σ ↔ (A.transport π).admits (fun b => H (π.invFun b)) (π.toFun σ) := by
  constructor
  · rintro ⟨hPhi, hH, hGam⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [SitOp.transport]; rw [π.leftInv σ]; exact hPhi
    · dsimp only; rw [π.leftInv σ]; exact hH
    · intro g' hg'
      obtain ⟨g, hg, hEq⟩ := memMapIff.mp hg'
      subst hEq
      have hG := hGam g hg
      dsimp only [LueGuard.transport]
      rw [π.leftInv σ]
      exact hG
  · rintro ⟨hPhi, hH, hGam⟩
    dsimp only [SitOp.transport] at hPhi hH
    rw [π.leftInv σ] at hPhi hH
    refine ⟨hPhi, hH, ?_⟩
    intro g hg
    have hG := hGam (LueGuard.transport π g) (memMapOf hg)
    dsimp only [LueGuard.transport] at hG
    rw [π.leftInv σ] at hG
    exact hG

/-- Label-swap invariance: renaming carriers via `π` preserves `admits` and induces bidirectional
`Refines` whenever `A` is inhabited under `H`. -/
theorem refinesLabelSwapEquiv {SA : Type u} {SB : Type v}
    (π : CarrierBijection SA SB) (H : SA → Prop) (A : SitOp SA) :
    (∀ σ, A.admits H σ ↔ (A.transport π).admits (fun b => H (π.invFun b)) (π.toFun σ)) ∧
    (∀ σ₀, H σ₀ → A.admits H σ₀ →
      Refines π H A (A.transport π) ∧
      Refines π.symm (fun b => H (π.invFun b)) (A.transport π) A) := by
  refine ⟨transportAdmitsIff π H A, fun σ₀ hH₀ hSat₀ => ?_⟩
  have hFwdSat : (A.transport π).admits (fun b => H (π.invFun b)) (π.toFun σ₀) :=
    (transportAdmitsIff π H A σ₀).mp hSat₀
  have hRevWitness : A.admits (fun a => H (π.invFun (π.symm.invFun a))) (π.symm.toFun (π.toFun σ₀)) := by
    dsimp only [CarrierBijection.symm, SitOp.admits]
    rw [π.leftInv σ₀, π.leftInv σ₀]
    exact hSat₀
  have hH0' : H (π.invFun (π.toFun σ₀)) := by
    rw [π.leftInv σ₀]
    exact hH₀
  refine ⟨⟨rfl, ⟨σ₀, hH₀, hSat₀, hFwdSat⟩, fun σ _ hSat =>
      (transportAdmitsIff π H A σ).mp hSat⟩,
    ⟨rfl, ⟨π.toFun σ₀, hH0', hFwdSat, hRevWitness⟩, fun b _ hSatB => ?_⟩⟩
  dsimp only [CarrierBijection.symm]
  have hTo : (A.transport π).admits (fun b' => H (π.invFun b')) (π.toFun (π.invFun b)) := by
    rw [π.rightInv b]
    exact hSatB
  have hA : A.admits H (π.invFun b) := (transportAdmitsIff π H A (π.invFun b)).mpr hTo
  refine ⟨hA.1, ?_, hA.2.2⟩
  dsimp only
  rw [π.leftInv (π.invFun b)]
  exact hA.2.1

/-- Non-vacuity consequence of `Refines`: both source and target operators are inhabited. -/
theorem refinesImpliesNonEmpty {SA : Type u} {SB : Type v}
    {π : CarrierBijection SA SB} {H : SA → Prop} {A : SitOp SA} {B : SitOp SB}
    (hRef : Refines π H A B) :
    (∃ σA, H σA ∧ A.admits H σA) ∧
    (∃ σB, H (π.invFun σB) ∧ B.admits (fun b => H (π.invFun b)) σB) :=
  match hRef.nonEmpty with
  | ⟨σA, hH, hSatA, hSatB⟩ =>
    ⟨⟨σA, hH, hSatA⟩,
     ⟨π.toFun σA, by rw [π.leftInv σA]; exact hH, hSatB⟩⟩

theorem emptyLeftRefutesRefines {SA : Type u} {SB : Type v}
    (π : CarrierBijection SA SB) (H : SA → Prop) (A : SitOp SA) (B : SitOp SB)
    (hEmpty : ¬ ∃ σA, H σA ∧ A.admits H σA) :
    ¬ Refines π H A B :=
  fun hRef => hEmpty (refinesImpliesNonEmpty hRef).1

theorem emptyRightRefutesRefines {SA : Type u} {SB : Type v}
    (π : CarrierBijection SA SB) (H : SA → Prop) (A : SitOp SA) (B : SitOp SB)
    (hEmpty : ¬ ∃ σB, H (π.invFun σB) ∧ B.admits (fun b => H (π.invFun b)) σB) :
    ¬ Refines π H A B :=
  fun hRef => hEmpty (refinesImpliesNonEmpty hRef).2

/-! ## 5. Open Parent-Law Catalog, `CompareVerdict` & `epistemicClamp` -/

/-- Verification status of a parent law entry (`parent_laws_v1.json`). -/
inductive ParentLawStatus where
  | proven0AxLaw
  | candidateUnprovedS2
  deriving BEq, DecidableEq

/-- Thin seed tags for the 6 proven `0`-axiom laws in `spec/parent_laws_v1.json`. -/
inductive SeedLawTag where
  | l1GuanMang
  | l2CunHao
  | l3HeZu
  | l4ZhanKai
  | l5SeamLoop
  | l6YanJie
  deriving BEq, DecidableEq

/-- Data-driven entry in the open parent-law catalog. -/
structure ParentLawEntry where
  lawId : Nat
  wireId : String
  shortZh : String
  pillar : String
  status : ParentLawStatus
  seedTag : Option SeedLawTag
  deriving BEq

/-- Thin seed registry matching `spec/parent_laws_v1.json` (open to unnamed LGG candidates). -/
def seedParentLawCatalog : List ParentLawEntry :=
  [ { lawId := 1, wireId := "LAW_P1_GUAN_MANG", shortZh := "观盲", pillar := "P1",
      status := .proven0AxLaw, seedTag := some .l1GuanMang },
    { lawId := 2, wireId := "LAW_P2_CUN_HAO", shortZh := "存耗", pillar := "P2",
      status := .proven0AxLaw, seedTag := some .l2CunHao },
    { lawId := 3, wireId := "LAW_P3_HE_ZU", shortZh := "合阻", pillar := "P3",
      status := .proven0AxLaw, seedTag := some .l3HeZu },
    { lawId := 4, wireId := "LAW_P4_ZHAN_KAI", shortZh := "展开", pillar := "P4",
      status := .proven0AxLaw, seedTag := some .l4ZhanKai },
    { lawId := 5, wireId := "LAW_SEAM_LOOP", shortZh := "缝环", pillar := "P1+P2",
      status := .proven0AxLaw, seedTag := some .l5SeamLoop },
    { lawId := 6, wireId := "LAW_FW1_FW2_YAN_JIE", shortZh := "验界", pillar := "FW1+FW2",
      status := .proven0AxLaw, seedTag := some .l6YanJie } ]

/-- Open 3-universe constructive co-instantiation witness over ANY parent law operator `L : SitOp SL`. -/
structure CoLawWitness {SA : Type u} {SB : Type v} {SL : Type w}
    (A : SitOp SA) (B : SitOp SB) : Type (max u v (w + 1)) where
  L : SitOp SL
  lawId : Nat
  status : ParentLawStatus
  seedTag : Option SeedLawTag
  piLeft : CarrierBijection SA SL
  piRight : CarrierBijection SB SL
  leftRefines : RefinesWitness piLeft (fun _ => True) A L
  rightRefines : RefinesWitness piRight (fun _ => True) B L

/-- Six-state epistemic comparison verdict (`wenli_sitop_v1.json::$defs/CompareVerdict`). -/
inductive CompareVerdict (SA : Type u) (SB : Type v) : Type (max u v) where
  | operatorIsomorphic (witnessA : SA) (witnessB : SB) (droppedTerms : Nat)
  | sameCoreShiftedHorizon (shiftWitness : SA)
  | strictRefinement (witnessOnlyInB : SB)
  | fiberSplitHomonym (w1 w2 : SA)
  | coInstantiatesLaw (lawId : Nat) (seedTag : Option SeedLawTag) (witnessA : SA) (witnessB : SB)
  | openLocus (subcode : OpenSubcode)

/-- Constructive `Type`-level comparison evidence bundle consumed by `epistemicClamp`. -/
structure CompareEvidence {SA : Type u} {SB : Type v} {SL : Type w} {Obs : Type z}
    (π : CarrierBijection SA SB) (H : SA → Prop) (proj : SA → Obs)
    (A : SitOp SA) (B : SitOp SB) : Type (max u v (w + 1) z) where
  vacuous : Bool
  forward : Option (RefinesWitness π H A B)
  backward : Option (RefinesWitness π.symm (fun b => H (π.invFun b)) B A)
  droppedTerms : Nat
  shiftWitness : Option (PSigma fun σ : SA => A.phiS1 σ ∧ H σ ∧ ¬ A.withinHorizons σ)
  strictWitnessB : Option (PSigma fun σB : SB =>
    B.admits (fun b => H (π.invFun b)) σB ∧ ¬ A.admits H (π.invFun σB))
  splitWitness : Option (PSigma fun p : SA × SA =>
    proj p.1 = proj p.2 ∧ A.admits H p.1 ∧ ¬ A.admits H p.2)
  coLaw : Option (CoLawWitness (SL := SL) A B)
  openSubcode : OpenSubcode

/-- Pure `0`-axiom `Compare-is-Clamp` verdict classifier enforcing anti-vacuity (`vacuousConflict`). -/
def epistemicClamp {SA : Type u} {SB : Type v} {SL : Type w} {Obs : Type z}
    {π : CarrierBijection SA SB} {H : SA → Prop} {proj : SA → Obs}
    {A : SitOp SA} {B : SitOp SB}
    (ev : CompareEvidence (SL := SL) π H proj A B) : CompareVerdict SA SB :=
  match ev.vacuous with
  | true => .openLocus .vacuousConflict
  | false =>
    match ev.forward, ev.backward with
    | some fwd, some bwd =>
      match ev.shiftWitness with
      | some sw => .sameCoreShiftedHorizon sw.1
      | none => .operatorIsomorphic fwd.witnessA bwd.witnessA ev.droppedTerms
    | some _, none =>
      match ev.strictWitnessB with
      | some sw => .strictRefinement sw.1
      | none =>
        match ev.splitWitness with
        | some sw => .fiberSplitHomonym sw.1.1 sw.1.2
        | none =>
          match ev.coLaw with
          | some cw =>
            .coInstantiatesLaw cw.lawId cw.seedTag cw.leftRefines.witnessA cw.rightRefines.witnessA
          | none => .openLocus ev.openSubcode
    | none, some _ =>
      match ev.splitWitness with
      | some sw => .fiberSplitHomonym sw.1.1 sw.1.2
      | none =>
        match ev.coLaw with
        | some cw =>
          .coInstantiatesLaw cw.lawId cw.seedTag cw.leftRefines.witnessA cw.rightRefines.witnessA
        | none => .openLocus ev.openSubcode
    | none, none =>
      match ev.splitWitness with
      | some sw => .fiberSplitHomonym sw.1.1 sw.1.2
      | none =>
        match ev.coLaw with
        | some cw =>
          .coInstantiatesLaw cw.lawId cw.seedTag cw.leftRefines.witnessA cw.rightRefines.witnessA
        | none => .openLocus ev.openSubcode

/-- Enforces the mandatory `S2_UNTRUSTED_SKETCH` top-level badge ceiling whenever either input
originates from `s2UntrustedSketch` or an unproved `S2` candidate law. -/
def trustBadgeClamp (originA originB : SketchOrigin)
    (lawStatus : Option ParentLawStatus) (claimed : TrustBadge) : TrustBadge :=
  match originA, originB with
  | .s2UntrustedSketch, .s2UntrustedSketch => .s2UntrustedSketch
  | .s2UntrustedSketch, .l1NativeWen => .s2UntrustedSketch
  | .l1NativeWen, .s2UntrustedSketch => .s2UntrustedSketch
  | .l1NativeWen, .l1NativeWen =>
    match lawStatus with
    | some .candidateUnprovedS2 => .s2UntrustedSketch
    | some .proven0AxLaw => claimed
    | none => claimed

theorem trustBadgeClampS2CeilingLeft (originB : SketchOrigin)
    (lawStatus : Option ParentLawStatus) (claimed : TrustBadge) :
    trustBadgeClamp .s2UntrustedSketch originB lawStatus claimed = .s2UntrustedSketch := by
  cases originB <;> rfl

theorem trustBadgeClampS2CeilingRight (originA : SketchOrigin)
    (lawStatus : Option ParentLawStatus) (claimed : TrustBadge) :
    trustBadgeClamp originA .s2UntrustedSketch lawStatus claimed = .s2UntrustedSketch := by
  cases originA <;> rfl

theorem epistemicClampVacuousBlocksIso {SA : Type u} {SB : Type v} {SL : Type w} {Obs : Type z}
    {π : CarrierBijection SA SB} {H : SA → Prop} {proj : SA → Obs}
    {A : SitOp SA} {B : SitOp SB}
    (ev : CompareEvidence (SL := SL) π H proj A B) (hVac : ev.vacuous = true) :
    epistemicClamp ev = .openLocus .vacuousConflict := by
  unfold epistemicClamp
  rw [hVac]

theorem epistemicClampIsoSound {SA : Type u} {SB : Type v} {SL : Type w} {Obs : Type z}
    {π : CarrierBijection SA SB} {H : SA → Prop} {proj : SA → Obs}
    {A : SitOp SA} {B : SitOp SB}
    {ev : CompareEvidence (SL := SL) π H proj A B}
    {wA : SA} {wB : SB} {dt : Nat}
    (hVerdict : epistemicClamp ev = .operatorIsomorphic wA wB dt) :
    ev.vacuous = false ∧
    Refines π H A B ∧
    Refines π.symm (fun b => H (π.invFun b)) B A ∧
    A.admits H wA ∧
    B.admits (fun b => H (π.invFun b)) wB := by
  unfold epistemicClamp at hVerdict
  cases hVac : ev.vacuous with
  | true =>
    rw [hVac] at hVerdict
    exact nomatch hVerdict
  | false =>
    rw [hVac] at hVerdict
    dsimp only at hVerdict
    cases hFwd : ev.forward with
    | none =>
      rw [hFwd] at hVerdict
      cases hBwd : ev.backward with
      | some _ =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hSplit : ev.splitWitness with
        | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hSplit] at hVerdict
          cases hCo : ev.coLaw with
          | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
          | none => rw [hCo] at hVerdict; exact nomatch hVerdict
      | none =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hSplit : ev.splitWitness with
        | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hSplit] at hVerdict
          cases hCo : ev.coLaw with
          | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
          | none => rw [hCo] at hVerdict; exact nomatch hVerdict
    | some fwd =>
      rw [hFwd] at hVerdict
      cases hBwd : ev.backward with
      | none =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hStrict : ev.strictWitnessB with
        | some _ => rw [hStrict] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hStrict] at hVerdict
          cases hSplit : ev.splitWitness with
          | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
          | none =>
            rw [hSplit] at hVerdict
            cases hCo : ev.coLaw with
            | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
            | none => rw [hCo] at hVerdict; exact nomatch hVerdict
      | some bwd =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hShift : ev.shiftWitness with
        | some _ => rw [hShift] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hShift] at hVerdict
          cases hVerdict
          exact ⟨rfl, fwd.toRefines, bwd.toRefines, fwd.witnessSatA, bwd.witnessSatA⟩

theorem epistemicClampShiftSound {SA : Type u} {SB : Type v} {SL : Type w} {Obs : Type z}
    {π : CarrierBijection SA SB} {H : SA → Prop} {proj : SA → Obs}
    {A : SitOp SA} {B : SitOp SB}
    {ev : CompareEvidence (SL := SL) π H proj A B} {w : SA}
    (hVerdict : epistemicClamp ev = .sameCoreShiftedHorizon w) :
    Refines π H A B ∧
    Refines π.symm (fun b => H (π.invFun b)) B A ∧
    A.phiS1 w ∧ H w ∧ ¬ A.withinHorizons w ∧ ¬ A.admits H w := by
  unfold epistemicClamp at hVerdict
  cases hVac : ev.vacuous with
  | true => rw [hVac] at hVerdict; exact nomatch hVerdict
  | false =>
    rw [hVac] at hVerdict
    dsimp only at hVerdict
    cases hFwd : ev.forward with
    | none =>
      rw [hFwd] at hVerdict
      cases hBwd : ev.backward with
      | some _ =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hSplit : ev.splitWitness with
        | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hSplit] at hVerdict
          cases hCo : ev.coLaw with
          | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
          | none => rw [hCo] at hVerdict; exact nomatch hVerdict
      | none =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hSplit : ev.splitWitness with
        | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hSplit] at hVerdict
          cases hCo : ev.coLaw with
          | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
          | none => rw [hCo] at hVerdict; exact nomatch hVerdict
    | some fwd =>
      rw [hFwd] at hVerdict
      cases hBwd : ev.backward with
      | none =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hStrict : ev.strictWitnessB with
        | some _ => rw [hStrict] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hStrict] at hVerdict
          cases hSplit : ev.splitWitness with
          | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
          | none =>
            rw [hSplit] at hVerdict
            cases hCo : ev.coLaw with
            | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
            | none => rw [hCo] at hVerdict; exact nomatch hVerdict
      | some bwd =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hShift : ev.shiftWitness with
        | none => rw [hShift] at hVerdict; exact nomatch hVerdict
        | some sw =>
          rw [hShift] at hVerdict
          cases hVerdict
          exact ⟨fwd.toRefines, bwd.toRefines, sw.2.1, sw.2.2.1, sw.2.2.2,
            fun hAdmits => sw.2.2.2 (fun g hg => (hAdmits.2.2 g hg).1)⟩

theorem epistemicClampStrictSound {SA : Type u} {SB : Type v} {SL : Type w} {Obs : Type z}
    {π : CarrierBijection SA SB} {H : SA → Prop} {proj : SA → Obs}
    {A : SitOp SA} {B : SitOp SB}
    {ev : CompareEvidence (SL := SL) π H proj A B} {wB : SB}
    (hVerdict : epistemicClamp ev = .strictRefinement wB) :
    Refines π H A B ∧
    B.admits (fun b => H (π.invFun b)) wB ∧
    ¬ A.admits H (π.invFun wB) ∧
    (H (π.invFun wB) → ¬ Refines π.symm (fun b => H (π.invFun b)) B A) := by
  unfold epistemicClamp at hVerdict
  cases hVac : ev.vacuous with
  | true => rw [hVac] at hVerdict; exact nomatch hVerdict
  | false =>
    rw [hVac] at hVerdict
    dsimp only at hVerdict
    cases hFwd : ev.forward with
    | none =>
      rw [hFwd] at hVerdict
      cases hBwd : ev.backward with
      | some _ =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hSplit : ev.splitWitness with
        | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hSplit] at hVerdict
          cases hCo : ev.coLaw with
          | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
          | none => rw [hCo] at hVerdict; exact nomatch hVerdict
      | none =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hSplit : ev.splitWitness with
        | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hSplit] at hVerdict
          cases hCo : ev.coLaw with
          | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
          | none => rw [hCo] at hVerdict; exact nomatch hVerdict
    | some fwd =>
      rw [hFwd] at hVerdict
      cases hBwd : ev.backward with
      | some _ =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hShift : ev.shiftWitness with
        | some _ => rw [hShift] at hVerdict; exact nomatch hVerdict
        | none => rw [hShift] at hVerdict; exact nomatch hVerdict
      | none =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hStrict : ev.strictWitnessB with
        | none =>
          rw [hStrict] at hVerdict
          cases hSplit : ev.splitWitness with
          | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
          | none =>
            rw [hSplit] at hVerdict
            cases hCo : ev.coLaw with
            | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
            | none => rw [hCo] at hVerdict; exact nomatch hVerdict
        | some sw =>
          rw [hStrict] at hVerdict
          cases hVerdict
          refine ⟨fwd.toRefines, sw.2.1, sw.2.2, fun hH hRev => ?_⟩
          have hA := hRev.entails sw.1 hH sw.2.1
          dsimp only [CarrierBijection.symm] at hA
          have hH' := hA.2.1
          dsimp only at hH'
          rw [π.leftInv (π.invFun sw.1)] at hH'
          exact sw.2.2 ⟨hA.1, hH', hA.2.2⟩

theorem epistemicClampFiberSplitSound {SA : Type u} {SB : Type v} {SL : Type w} {Obs : Type z}
    {π : CarrierBijection SA SB} {H : SA → Prop} {proj : SA → Obs}
    {A : SitOp SA} {B : SitOp SB}
    {ev : CompareEvidence (SL := SL) π H proj A B} {w1 w2 : SA}
    (hVerdict : epistemicClamp ev = .fiberSplitHomonym w1 w2) :
    proj w1 = proj w2 ∧ A.admits H w1 ∧ ¬ A.admits H w2 ∧ FiberSplit proj (A.admits H) := by
  unfold epistemicClamp at hVerdict
  cases hVac : ev.vacuous with
  | true => rw [hVac] at hVerdict; exact nomatch hVerdict
  | false =>
    rw [hVac] at hVerdict
    dsimp only at hVerdict
    cases hFwd : ev.forward with
    | none =>
      rw [hFwd] at hVerdict
      cases hBwd : ev.backward with
      | some _ =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hSplit : ev.splitWitness with
        | none =>
          rw [hSplit] at hVerdict
          cases hCo : ev.coLaw with
          | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
          | none => rw [hCo] at hVerdict; exact nomatch hVerdict
        | some sw =>
          rw [hSplit] at hVerdict
          cases hVerdict
          exact ⟨sw.2.1, sw.2.2.1, sw.2.2.2, ⟨sw.1.1, sw.1.2, sw.2.1, sw.2.2.1, sw.2.2.2⟩⟩
      | none =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hSplit : ev.splitWitness with
        | none =>
          rw [hSplit] at hVerdict
          cases hCo : ev.coLaw with
          | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
          | none => rw [hCo] at hVerdict; exact nomatch hVerdict
        | some sw =>
          rw [hSplit] at hVerdict
          cases hVerdict
          exact ⟨sw.2.1, sw.2.2.1, sw.2.2.2, ⟨sw.1.1, sw.1.2, sw.2.1, sw.2.2.1, sw.2.2.2⟩⟩
    | some _ =>
      rw [hFwd] at hVerdict
      cases hBwd : ev.backward with
      | some _ =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hShift : ev.shiftWitness with
        | some _ => rw [hShift] at hVerdict; exact nomatch hVerdict
        | none => rw [hShift] at hVerdict; exact nomatch hVerdict
      | none =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hStrict : ev.strictWitnessB with
        | some _ => rw [hStrict] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hStrict] at hVerdict
          cases hSplit : ev.splitWitness with
          | none =>
            rw [hSplit] at hVerdict
            cases hCo : ev.coLaw with
            | some _ => rw [hCo] at hVerdict; exact nomatch hVerdict
            | none => rw [hCo] at hVerdict; exact nomatch hVerdict
          | some sw =>
            rw [hSplit] at hVerdict
            cases hVerdict
            exact ⟨sw.2.1, sw.2.2.1, sw.2.2.2, ⟨sw.1.1, sw.1.2, sw.2.1, sw.2.2.1, sw.2.2.2⟩⟩

/-- **Exact Equivalence with `Observation.FiberSplit` (`compareVerdictEquivFiberSplit`):**
a `fiberSplitHomonym` verdict is produced by `epistemicClamp` iff `Observation.FiberSplit`
holds on the shared surface projection `proj` and admissibility `A.admits H`. -/
@[analogous_to Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem compareVerdictEquivFiberSplit {SA : Type u} {SB : Type v} {Obs : Type z}
    (π : CarrierBijection SA SB) (H : SA → Prop) (proj : SA → Obs)
    (A : SitOp SA) (B : SitOp SB) :
    (∃ (ev : CompareEvidence (SL := Unit) π H proj A B) (w1 w2 : SA),
      epistemicClamp ev = .fiberSplitHomonym w1 w2) ↔
    FiberSplit proj (A.admits H) := by
  constructor
  · rintro ⟨ev, w1, w2, hVerdict⟩
    exact (epistemicClampFiberSplitSound hVerdict).2.2.2
  · rintro ⟨x, y, hEq, hx, hny⟩
    refine ⟨{
      vacuous := false
      forward := none
      backward := none
      droppedTerms := 0
      shiftWitness := none
      strictWitnessB := none
      splitWitness := some ⟨(x, y), hEq, hx, hny⟩
      coLaw := none
      openSubcode := .unmappedYet
    }, x, y, rfl⟩

theorem epistemicClampCoLawSound {SA : Type u} {SB : Type v} {SL : Type w} {Obs : Type z}
    {π : CarrierBijection SA SB} {H : SA → Prop} {proj : SA → Obs}
    {A : SitOp SA} {B : SitOp SB}
    {ev : CompareEvidence (SL := SL) π H proj A B}
    {lid : Nat} {tag : Option SeedLawTag} {wA : SA} {wB : SB}
    (hVerdict : epistemicClamp ev = .coInstantiatesLaw lid tag wA wB) :
    ∃ cw : CoLawWitness (SL := SL) A B,
      cw.lawId = lid ∧
      cw.seedTag = tag ∧
      Refines cw.piLeft (fun _ => True) A cw.L ∧
      Refines cw.piRight (fun _ => True) B cw.L ∧
      cw.L.admits (fun _ => True) (cw.piLeft.toFun wA) ∧
      cw.L.admits (fun _ => True) (cw.piRight.toFun wB) := by
  unfold epistemicClamp at hVerdict
  cases hVac : ev.vacuous with
  | true => rw [hVac] at hVerdict; exact nomatch hVerdict
  | false =>
    rw [hVac] at hVerdict
    dsimp only at hVerdict
    cases hFwd : ev.forward with
    | none =>
      rw [hFwd] at hVerdict
      cases hBwd : ev.backward with
      | some _ =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hSplit : ev.splitWitness with
        | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hSplit] at hVerdict
          cases hCo : ev.coLaw with
          | none => rw [hCo] at hVerdict; exact nomatch hVerdict
          | some cw =>
            rw [hCo] at hVerdict
            cases hVerdict
            exact ⟨cw, rfl, rfl, cw.leftRefines.toRefines, cw.rightRefines.toRefines,
              cw.leftRefines.witnessSatB, cw.rightRefines.witnessSatB⟩
      | none =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hSplit : ev.splitWitness with
        | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hSplit] at hVerdict
          cases hCo : ev.coLaw with
          | none => rw [hCo] at hVerdict; exact nomatch hVerdict
          | some cw =>
            rw [hCo] at hVerdict
            cases hVerdict
            exact ⟨cw, rfl, rfl, cw.leftRefines.toRefines, cw.rightRefines.toRefines,
              cw.leftRefines.witnessSatB, cw.rightRefines.witnessSatB⟩
    | some _ =>
      rw [hFwd] at hVerdict
      cases hBwd : ev.backward with
      | some _ =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hShift : ev.shiftWitness with
        | some _ => rw [hShift] at hVerdict; exact nomatch hVerdict
        | none => rw [hShift] at hVerdict; exact nomatch hVerdict
      | none =>
        rw [hBwd] at hVerdict
        dsimp only at hVerdict
        cases hStrict : ev.strictWitnessB with
        | some _ => rw [hStrict] at hVerdict; exact nomatch hVerdict
        | none =>
          rw [hStrict] at hVerdict
          cases hSplit : ev.splitWitness with
          | some _ => rw [hSplit] at hVerdict; exact nomatch hVerdict
          | none =>
            rw [hSplit] at hVerdict
            cases hCo : ev.coLaw with
            | none => rw [hCo] at hVerdict; exact nomatch hVerdict
            | some cw =>
              rw [hCo] at hVerdict
              cases hVerdict
              exact ⟨cw, rfl, rfl, cw.leftRefines.toRefines, cw.rightRefines.toRefines,
                cw.leftRefines.witnessSatB, cw.rightRefines.witnessSatB⟩

/-! ## 6. Isolated Thin Wire-String Serialization (`namespace Wire`) -/

namespace Wire

def actionPolarityWire : ActionPolarity → String
  | .enacting => "ENACTING"
  | .preventing => "PREVENTING"
  | .observing => "OBSERVING"

def sketchOriginWire : SketchOrigin → String
  | .l1NativeWen => "L1_NATIVE_WEN"
  | .s2UntrustedSketch => "S2_UNTRUSTED_SKETCH"

def trustBadgeWire : TrustBadge → String
  | .verifiedS1DualKernel => "VERIFIED_S1_DUAL_KERNEL"
  | .counterexampleEvalVerified => "COUNTEREXAMPLE_EVAL_VERIFIED"
  | .smtAttestedUncertified => "SMT_ATTESTED_UNCERTIFIED"
  | .s2UntrustedSketch => "S2_UNTRUSTED_SKETCH"

def openSubcodeWire : OpenSubcode → String
  | .missingPremise => "MISSING_PREMISE"
  | .normativeS3 => "NORMATIVE_S3"
  | .budgetExceeded => "BUDGET_EXCEEDED"
  | .unmappedYet => "UNMAPPED_YET"
  | .vacuousConflict => "VACUOUS_CONFLICT"

def compareVerdictWire {SA : Type u} {SB : Type v} : CompareVerdict SA SB → String
  | .operatorIsomorphic _ _ _ => "OPERATOR_ISOMORPHIC"
  | .sameCoreShiftedHorizon _ => "SAME_CORE_SHIFTED_HORIZON"
  | .strictRefinement _ => "STRICT_REFINEMENT"
  | .fiberSplitHomonym _ _ => "FIBER_SPLIT_HOMONYM"
  | .coInstantiatesLaw _ _ _ _ => "CO_INSTANTIATES_LAW"
  | .openLocus _ => "OPEN_LOCUS"

def carrierSortWire : CarrierSort → String
  | .vessel => "Vessel"
  | .entity => "Entity"
  | .channel => "Channel"
  | .observer => "Observer"
  | .agent => "Agent"
  | .horizon => "Horizon"
  | .claim => "Claim"
  | .boolSort => "Bool"
  | .ratSort => "Rat"
  | .natSort => "Nat"
  | .labelSort => "Label"

def causalRoleWire : CausalRole → String
  | .substrate => "Substrate"
  | .taker => "Taker"
  | .source => "Source"
  | .observerRole => "Observer"
  | .anchor => "Anchor"
  | .constraint => "Constraint"
  | .action => "Action"
  | .outcome => "Outcome"
  | .normativeTarget => "NormativeTarget"
  | .anonymous => "Anonymous"

def stratumWire : Stratum → String
  | .s1 => "S1"
  | .s2 => "S2"
  | .s3 => "S3"
  | .uStratum => "U"

def parentLawStatusWire : ParentLawStatus → String
  | .proven0AxLaw => "PROVEN_0AX_LAW"
  | .candidateUnprovedS2 => "CANDIDATE_UNPROVED_S2"

def seedLawWire : SeedLawTag → String
  | .l1GuanMang => "LAW_P1_GUAN_MANG"
  | .l2CunHao => "LAW_P2_CUN_HAO"
  | .l3HeZu => "LAW_P3_HE_ZU"
  | .l4ZhanKai => "LAW_P4_ZHAN_KAI"
  | .l5SeamLoop => "LAW_SEAM_LOOP"
  | .l6YanJie => "LAW_FW1_FW2_YAN_JIE"

end Wire

end Dao.Core.WenSemantics.SituationOperator
