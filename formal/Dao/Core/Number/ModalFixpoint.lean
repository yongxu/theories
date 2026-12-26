import Dao.Core.Meta
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Guarantee
import Dao.Core.Number.NumberGenesis

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Positive Modal μ-Calculus, Constructive Duality and Kleene Approximants

**Main theorem.** `notMuReachIffNuAvoid`: given a complementary atom pair `t` and `notT`, the negation of the least-fixed-point reachability formula holds at `s` exactly when the greatest-fixed-point avoidance invariant holds at `s`.

**Main theorem.** `notNuSafeConverseImpliesDeMorgan`: exhibits a two-branch state `SplitState` where the converse implication `¬ν(G ∧ □X) → μ(¬G ∨ ◇X)` implies De Morgan's law `¬(P ∧ Q) → ¬P ∨ ¬Q` for arbitrary `P, Q : Prop`.

## Honest Scope, Assumptions & Boundaries

This module gives a constructive (`Init`-only, without `funext` or `.injEq`) positive modal μ-calculus with explicit
nested `μ`/`ν` variable binders, interpreted directly via the impredicative Knaster–Tarski
operators `Dao.Core.Kernel.Fixpoint.Lfp` and `Dao.Core.Kernel.Fixpoint.Gfp`.

Four explicit boundaries govern this formalization:

- **(a) Why `¬ν(G ∧ □X) ↔ μ(¬G ∨ ◇X)` is NOT provable constructively.**
  The implication `μ(¬G ∨ ◇X) → ¬ν(G ∧ □X)` holds constructively (`muBadImpliesNotNuSafe`),
  because reachability of a bad state refutes any post-fixed invariant staying inside `G`.
  The converse is intuitionistically unprovable: `notNuSafeConverseImpliesDeMorgan` exhibits a
  two-branch state (`SplitState`) whose converse forces `¬(P ∧ Q) → ¬P ∨ ¬Q` for arbitrary
  propositions `P, Q`. By contrast, the swapped duality `¬μ(T ∨ ◇X) ↔ ν(¬T ∧ □X)` IS
  constructively exact (`notMuReachIffNuAvoid`), because negating a least fixed point directly
  furnishes a coinductive invariant.

- **(b) Deadlock vacuity of `Box`.**
  `Observation.Box R P s` holds vacuously whenever `s` has no `R`-successor
  (`boxVacuousAtDeadlock`). By contrast, `Guarantee.Can L d s P` requires an explicit enabled
  action (`∃ a, Enabled (L.move d) s a ∧ ...`) and therefore fails at deadlocks
  (`guaranteeCanFalseAtDeadlock`). In the infinite-branching separation witness (§3), every
  non-target state has an explicit outgoing transition (`infBranchProgress`), so the witness does
  not rely on deadlock vacuity.

- **(c) Relation to `Guarantee.Test`.**
  `Guarantee.Test` uses simultaneous equation-family recursion (`V → Test D C V`) over an
  arbitrary (possibly infinite) index family `I → Test D C V`, with request modality
  `ensure d f` quantified existentially over enabled actions and universally over outcomes.
  `MuFormula` uses finitary syntax with explicit nested `μ`/`ν` binders and action-indexed
  `box`/`diamond` modalities. When a request `d` has at most one enabled action at `s` (necessarily
  `a`; deadlocks remain allowed), `Guarantee.Can L d s P` agrees with
  `Enabled (L.move d) s a ∧ Box (actRel (L.move d) a) P s`
  (`guaranteeCanEqEnabledBoxOnSingleAct`).

- **(d) Zero `Nat` / `List` / `Fin` discipline (handwritten code vs transitive/generated).**
  No handwritten declaration in this file mentions `Nat`, `List`, or `Fin`. Kleene approximants
  (§3) are parameterized over an arbitrary constructive Lawvere object `N : InitialUnfolding A`
  from `Dao.Core.Number.NumberGenesis`. **Explicit transitive `List` exception:** the compatibility
  theorem `nuGuardBoxEqViabilityKernel` (§2) invokes `Fixpoint.ViabilityKernel` /
  `kernelIffGfp`, which reference `Unfolding.Reach` and hence `Unfolding.Trace` indexed by
  `List Action`; the independent modal semantics in §1 and §3 do not depend on `Trace`. Moreover,
  `genSizeOf` / `genSizeOfSpec` remain at Lean `v4.30.0-rc2` defaults (`true`), so
  compiler-generated `Nat`-valued `SizeOf` declarations exist for data inductives; `collectAxioms`
  does not exclude those. Variable equality is supplied explicitly as `eqV : Var → Var → Bool` with
  a reflection proof `ReflectsEq eqV` rather than classical `DecidableEq`. All environment and
  fixed-point equalities are stated pointwise via `↔` (without `funext`).

## Assumed / Not Proved
- Impredicative `Prop` fixed points (`Lfp`, `Gfp`) live in `Prop`; a purely predicative
  replacement is left open.
- No syntactic negation or normalization-to-positive-form procedure is given; `atom` takes an
  arbitrary interpretation `atomVal : Atom → S → Prop`, and `notMuReachIffNuAvoid` assumes an
  explicit complementary atom `notT` satisfying `∀ u, atomVal notT u ↔ ¬ atomVal t u`.
-/

namespace Dao.Core.Number.ModalFixpoint

open Dao.Core.Kernel
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Number.NumberGenesis

universe u v w z

/-! ## §1. Positive Modal μ-Calculus Syntax & Environment Semantics -/

/-- Action-indexed one-step relation induced by `P : Process S Act`. -/
def actRel {S : Type u} {Act : Type v} (P : Process S Act) (a : Act) (s t : S) : Prop :=
  P.step s a t

/-- On a single-action process (`Act = Unit`), `actRel P ()` coincides with `stepRel P`. -/
theorem actRelUnitIffStepRel {S : Type u} (P : Process S Unit) (s t : S) :
    actRel P () s t ↔ stepRel P s t :=
  ⟨fun h => ⟨(), h⟩, fun ⟨⟨⟩, h⟩ => h⟩

/-- Positive modal μ-calculus formulas with explicit nested `μ`/`ν` variable binders. -/
inductive MuFormula (Act : Type v) (Atom : Type w) (Var : Type z) : Type (max v w z) where
  | atom (c : Atom)
  | top
  | bot
  | var (x : Var)
  | conj (φ ψ : MuFormula Act Atom Var)
  | disj (φ ψ : MuFormula Act Atom Var)
  | box (a : Act) (φ : MuFormula Act Atom Var)
  | diamond (a : Act) (φ : MuFormula Act Atom Var)
  | lfp (x : Var) (φ : MuFormula Act Atom Var)
  | gfp (x : Var) (φ : MuFormula Act Atom Var)

/-- Predicate environment mapping recursion variables to state predicates. -/
abbrev Env (S : Type u) (Var : Type z) : Type (max u z) :=
  Var → S → Prop

/-- Pointwise inclusion order on predicate environments. -/
def EnvLE {S : Type u} {Var : Type z} (ρ σ : Env S Var) : Prop :=
  ∀ x s, ρ x s → σ x s

/-- Pointwise equivalence on predicate environments (zero `propext`/`funext`). -/
def EnvEquiv {S : Type u} {Var : Type z} (ρ σ : Env S Var) : Prop :=
  ∀ x s, ρ x s ↔ σ x s

theorem envLERefl {S : Type u} {Var : Type z} (ρ : Env S Var) : EnvLE ρ ρ :=
  fun _ _ h => h

theorem envLETrans {S : Type u} {Var : Type z} {ρ σ τ : Env S Var}
    (h₁ : EnvLE ρ σ) (h₂ : EnvLE σ τ) : EnvLE ρ τ :=
  fun x s h => h₂ x s (h₁ x s h)

/-- Explicit boolean equality reflection on variable names (avoids classical `DecidableEq`). -/
def ReflectsEq {Var : Type z} (eqV : Var → Var → Bool) : Prop :=
  ∀ x y : Var, eqV x y = true ↔ x = y

/-- Update environment `ρ` at variable `x` with predicate `X` using explicit `eqV`. -/
def updateEnv {S : Type u} {Var : Type z} (eqV : Var → Var → Bool)
    (ρ : Env S Var) (x : Var) (X : S → Prop) : Env S Var :=
  fun y =>
    match eqV y x with
    | true => X
    | false => ρ y

theorem lookupUpdateSelf {S : Type u} {Var : Type z} {eqV : Var → Var → Bool}
    (hEq : ReflectsEq eqV) (ρ : Env S Var) (x : Var) (X : S → Prop) (s : S) :
    updateEnv eqV ρ x X x s ↔ X s :=
  have hTrue : eqV x x = true := (hEq x x).mpr rfl
  Eq.subst
    (motive := fun b => (match b with | true => X | false => ρ x) s ↔ X s)
    hTrue.symm
    Iff.rfl

theorem lookupUpdateOther {S : Type u} {Var : Type z} {eqV : Var → Var → Bool}
    (hEq : ReflectsEq eqV) (ρ : Env S Var) {x y : Var} (hNe : y ≠ x)
    (X : S → Prop) (s : S) :
    updateEnv eqV ρ x X y s ↔ ρ y s := by
  unfold updateEnv
  cases h : eqV y x with
  | false => exact Iff.rfl
  | true => exact False.elim (hNe ((hEq y x).mp h))

theorem updateMono {S : Type u} {Var : Type z} (eqV : Var → Var → Bool)
    {ρ σ : Env S Var} (hLE : EnvLE ρ σ) (x : Var) {X Y : S → Prop}
    (hSub : ∀ s, X s → Y s) :
    EnvLE (updateEnv eqV ρ x X) (updateEnv eqV σ x Y) :=
  fun y s h =>
    Bool.casesOn (motive := fun b =>
        (match b with | true => X | false => ρ y) s →
        (match b with | true => Y | false => σ y) s)
      (eqV y x)
      (fun hρ => hLE y s hρ)
      (fun hX => hSub s hX)
      h

theorem updateCongr {S : Type u} {Var : Type z} (eqV : Var → Var → Bool)
    {ρ σ : Env S Var} (hEqv : EnvEquiv ρ σ) (x : Var) {X Y : S → Prop}
    (hXY : ∀ s, X s ↔ Y s) :
    EnvEquiv (updateEnv eqV ρ x X) (updateEnv eqV σ x Y) :=
  fun y s =>
    ⟨updateMono eqV (fun v t => (hEqv v t).mp) x (fun t => (hXY t).mp) y s,
     updateMono eqV (fun v t => (hEqv v t).mpr) x (fun t => (hXY t).mpr) y s⟩

theorem updateShadow {S : Type u} {Var : Type z} {eqV : Var → Var → Bool}
    (ρ : Env S Var) (x : Var) (X Y : S → Prop) :
    EnvEquiv (updateEnv eqV (updateEnv eqV ρ x X) x Y) (updateEnv eqV ρ x Y) := by
  intro y s
  unfold updateEnv
  cases eqV y x with
  | false => exact Iff.rfl
  | true => exact Iff.rfl

/-- Denotational semantics of `MuFormula` via `Fixpoint.Lfp` and `Fixpoint.Gfp`. -/
def evalMu {S : Type u} {Act : Type v} {Atom : Type w} {Var : Type z}
    (P : Process S Act) (atomVal : Atom → S → Prop) (eqV : Var → Var → Bool)
    (env : Env S Var) : MuFormula Act Atom Var → S → Prop
  | .atom c, s => atomVal c s
  | .top, _ => True
  | .bot, _ => False
  | .var x, s => env x s
  | .conj φ ψ, s => evalMu P atomVal eqV env φ s ∧ evalMu P atomVal eqV env ψ s
  | .disj φ ψ, s => evalMu P atomVal eqV env φ s ∨ evalMu P atomVal eqV env ψ s
  | .box a φ, s => Box (actRel P a) (evalMu P atomVal eqV env φ) s
  | .diamond a φ, s => Diamond (actRel P a) (evalMu P atomVal eqV env φ) s
  | .lfp x φ, s => Lfp (fun X => evalMu P atomVal eqV (updateEnv eqV env x X) φ) s
  | .gfp x φ, s => Gfp (fun X => evalMu P atomVal eqV (updateEnv eqV env x X) φ) s

/-- Plain monotonicity of `evalMu` in the environment (does not assume `ReflectsEq`). -/
theorem evalMuMono {S : Type u} {Act : Type v} {Atom : Type w} {Var : Type z}
    (P : Process S Act) (atomVal : Atom → S → Prop) (eqV : Var → Var → Bool) :
    ∀ (φ : MuFormula Act Atom Var) {ρ σ : Env S Var},
      EnvLE ρ σ → ∀ s, evalMu P atomVal eqV ρ φ s → evalMu P atomVal eqV σ φ s
  | .atom _, _, _, _, _, h => h
  | .top, _, _, _, _, h => h
  | .bot, _, _, _, _, h => h
  | .var x, _, _, hLE, s, h => hLE x s h
  | .conj φ ψ, _, _, hLE, s, h =>
    ⟨evalMuMono P atomVal eqV φ hLE s h.1, evalMuMono P atomVal eqV ψ hLE s h.2⟩
  | .disj φ ψ, _, _, hLE, s, h =>
    match h with
    | .inl hφ => .inl (evalMuMono P atomVal eqV φ hLE s hφ)
    | .inr hψ => .inr (evalMuMono P atomVal eqV ψ hLE s hψ)
  | .box _ φ, _, _, hLE, _, h =>
    boxMono (evalMuMono P atomVal eqV φ hLE) h
  | .diamond _ φ, _, _, hLE, _, h =>
    diamondMono (evalMuMono P atomVal eqV φ hLE) h
  | .lfp x φ, _, _, hLE, s, h =>
    lfpMono (fun _ u hu => evalMuMono P atomVal eqV φ (updateMono eqV hLE x (fun _ hx => hx)) u hu) s h
  | .gfp x φ, _, _, hLE, s, h =>
    gfpMono (fun _ u hu => evalMuMono P atomVal eqV φ (updateMono eqV hLE x (fun _ hx => hx)) u hu) s h

/-- Pointwise environment equivalence preserves `evalMu`. -/
theorem evalMuCongr {S : Type u} {Act : Type v} {Atom : Type w} {Var : Type z}
    (P : Process S Act) (atomVal : Atom → S → Prop) (eqV : Var → Var → Bool)
    (φ : MuFormula Act Atom Var) {ρ σ : Env S Var} (hEqv : EnvEquiv ρ σ) (s : S) :
    evalMu P atomVal eqV ρ φ s ↔ evalMu P atomVal eqV σ φ s :=
  ⟨evalMuMono P atomVal eqV φ (fun x u => (hEqv x u).mp) s,
   evalMuMono P atomVal eqV φ (fun x u => (hEqv x u).mpr) s⟩

/-- Every `MuFormula` body induces a monotone predicate transformer. -/
theorem evalMuOpMono {S : Type u} {Act : Type v} {Atom : Type w} {Var : Type z}
    (P : Process S Act) (atomVal : Atom → S → Prop) (eqV : Var → Var → Bool)
    (env : Env S Var) (x : Var) (φ : MuFormula Act Atom Var) :
    MonotoneOp (fun X => evalMu P atomVal eqV (updateEnv eqV env x X) φ) :=
  fun _ _ hSub s h => evalMuMono P atomVal eqV φ (updateMono eqV (envLERefl env) x hSub) s h

/-- Fixed-point unfolding for `μx. φ` via `Fixpoint.lfpFixed`. -/
theorem evalMuUnfoldLfp {S : Type u} {Act : Type v} {Atom : Type w} {Var : Type z}
    (P : Process S Act) (atomVal : Atom → S → Prop) (eqV : Var → Var → Bool)
    (env : Env S Var) (x : Var) (φ : MuFormula Act Atom Var) (s : S) :
    evalMu P atomVal eqV env (.lfp x φ) s ↔
      evalMu P atomVal eqV (updateEnv eqV env x (evalMu P atomVal eqV env (.lfp x φ))) φ s :=
  lfpFixed (evalMuOpMono P atomVal eqV env x φ) s

/-- Fixed-point unfolding for `νx. φ` via `Fixpoint.gfpFixed`. -/
theorem evalMuUnfoldGfp {S : Type u} {Act : Type v} {Atom : Type w} {Var : Type z}
    (P : Process S Act) (atomVal : Atom → S → Prop) (eqV : Var → Var → Bool)
    (env : Env S Var) (x : Var) (φ : MuFormula Act Atom Var) (s : S) :
    evalMu P atomVal eqV env (.gfp x φ) s ↔
      evalMu P atomVal eqV (updateEnv eqV env x (evalMu P atomVal eqV env (.gfp x φ))) φ s :=
  gfpFixed (evalMuOpMono P atomVal eqV env x φ) s

/-- Syntactic test for whether variable `v` occurs free in `φ` (via explicit `eqV`). -/
def hasFreeVar {Act : Type v} {Atom : Type w} {Var : Type z}
    (eqV : Var → Var → Bool) (v : Var) : MuFormula Act Atom Var → Bool
  | .atom _ => false
  | .top => false
  | .bot => false
  | .var x => eqV v x
  | .conj φ ψ => hasFreeVar eqV v φ || hasFreeVar eqV v ψ
  | .disj φ ψ => hasFreeVar eqV v φ || hasFreeVar eqV v ψ
  | .box _ φ => hasFreeVar eqV v φ
  | .diamond _ φ => hasFreeVar eqV v φ
  | .lfp x φ =>
    match eqV v x with
    | true => false
    | false => hasFreeVar eqV v φ
  | .gfp x φ =>
    match eqV v x with
    | true => false
    | false => hasFreeVar eqV v φ

private theorem boolOrEqFalse {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false :=
  Bool.casesOn (motive := fun x => (x || b) = false → x = false ∧ b = false)
    a
    (fun hb => ⟨rfl, hb⟩)
    (fun hb => Bool.noConfusion hb)
    h

private theorem eqVNeOfFalse {Var : Type z} {eqV : Var → Var → Bool}
    (hEq : ReflectsEq eqV) {x y : Var} (h : eqV x y = false) : x ≠ y :=
  fun hXY => Bool.noConfusion (h.symm.trans ((hEq x y).mpr hXY))

private theorem updateCommNe {S : Type u} {Var : Type z} {eqV : Var → Var → Bool}
    (hEq : ReflectsEq eqV) (ρ : Env S Var) {x y : Var} (hNe : x ≠ y)
    (X Y : S → Prop) :
    EnvEquiv (updateEnv eqV (updateEnv eqV ρ x X) y Y)
             (updateEnv eqV (updateEnv eqV ρ y Y) x X) := by
  intro w s
  unfold updateEnv
  cases hWY : eqV w y with
  | false =>
    cases eqV w x with
    | false => exact Iff.rfl
    | true => exact Iff.rfl
  | true =>
    cases hWX : eqV w x with
    | false => exact Iff.rfl
    | true => exact False.elim (hNe (((hEq w x).mp hWX).symm.trans ((hEq w y).mp hWY)))

/-- Updating a variable that does not occur free in `φ` leaves `evalMu` pointwise unchanged. -/
theorem evalMuUpdateUnused {S : Type u} {Act : Type v} {Atom : Type w} {Var : Type z}
    (P : Process S Act) (atomVal : Atom → S → Prop) (eqV : Var → Var → Bool)
    (hEq : ReflectsEq eqV) :
    ∀ (φ : MuFormula Act Atom Var) (ρ : Env S Var) (v : Var) (X : S → Prop),
      hasFreeVar eqV v φ = false →
      ∀ s, evalMu P atomVal eqV (updateEnv eqV ρ v X) φ s ↔ evalMu P atomVal eqV ρ φ s
  | .atom _, _, _, _, _, _ => Iff.rfl
  | .top, _, _, _, _, _ => Iff.rfl
  | .bot, _, _, _, _, _ => Iff.rfl
  | .var x, ρ, v, X, hF, s =>
    let _ := x; let _ := v
    lookupUpdateOther hEq ρ (eqVNeOfFalse hEq hF).symm X s
  | .conj φ ψ, ρ, v, X, hF, s =>
    have hAB := boolOrEqFalse hF
    have hφ := evalMuUpdateUnused P atomVal eqV hEq φ ρ v X hAB.1 s
    have hψ := evalMuUpdateUnused P atomVal eqV hEq ψ ρ v X hAB.2 s
    ⟨fun h => ⟨hφ.mp h.1, hψ.mp h.2⟩, fun h => ⟨hφ.mpr h.1, hψ.mpr h.2⟩⟩
  | .disj φ ψ, ρ, v, X, hF, s =>
    have hAB := boolOrEqFalse hF
    have hφ := evalMuUpdateUnused P atomVal eqV hEq φ ρ v X hAB.1 s
    have hψ := evalMuUpdateUnused P atomVal eqV hEq ψ ρ v X hAB.2 s
    ⟨fun h => match h with | .inl h₁ => .inl (hφ.mp h₁) | .inr h₂ => .inr (hψ.mp h₂),
     fun h => match h with | .inl h₁ => .inl (hφ.mpr h₁) | .inr h₂ => .inr (hψ.mpr h₂)⟩
  | .box _ φ, ρ, v, X, hF, _ =>
    ⟨boxMono (fun t ht => (evalMuUpdateUnused P atomVal eqV hEq φ ρ v X hF t).mp ht),
     boxMono (fun t ht => (evalMuUpdateUnused P atomVal eqV hEq φ ρ v X hF t).mpr ht)⟩
  | .diamond _ φ, ρ, v, X, hF, _ =>
    ⟨diamondMono (fun t ht => (evalMuUpdateUnused P atomVal eqV hEq φ ρ v X hF t).mp ht),
     diamondMono (fun t ht => (evalMuUpdateUnused P atomVal eqV hEq φ ρ v X hF t).mpr ht)⟩
  | .lfp x φ, ρ, v, X, hF, s =>
    have step : ∀ Y u,
        evalMu P atomVal eqV (updateEnv eqV (updateEnv eqV ρ v X) x Y) φ u ↔
        evalMu P atomVal eqV (updateEnv eqV ρ x Y) φ u :=
      fun Y u =>
        Bool.casesOn (motive := fun b => eqV v x = b →
            (match b with | true => false | false => hasFreeVar eqV v φ) = false →
            (evalMu P atomVal eqV (updateEnv eqV (updateEnv eqV ρ v X) x Y) φ u ↔
             evalMu P atomVal eqV (updateEnv eqV ρ x Y) φ u))
          (eqV v x)
          (fun hFalse hBody =>
            have hNe : v ≠ x := eqVNeOfFalse hEq hFalse
            (evalMuCongr P atomVal eqV φ (updateCommNe hEq ρ hNe X Y) u).trans
              (evalMuUpdateUnused P atomVal eqV hEq φ (updateEnv eqV ρ x Y) v X hBody u))
          (fun hTrue _ =>
            have hEqVX : v = x := (hEq v x).mp hTrue
            evalMuCongr P atomVal eqV φ
              (Eq.subst (motive := fun z =>
                  EnvEquiv (updateEnv eqV (updateEnv eqV ρ z X) x Y) (updateEnv eqV ρ x Y))
                hEqVX.symm
                (updateShadow ρ x X Y))
              u)
          rfl
          hF
    ⟨lfpMono (fun Y u hu => (step Y u).mp hu) s,
     lfpMono (fun Y u hu => (step Y u).mpr hu) s⟩
  | .gfp x φ, ρ, v, X, hF, s =>
    have step : ∀ Y u,
        evalMu P atomVal eqV (updateEnv eqV (updateEnv eqV ρ v X) x Y) φ u ↔
        evalMu P atomVal eqV (updateEnv eqV ρ x Y) φ u :=
      fun Y u =>
        Bool.casesOn (motive := fun b => eqV v x = b →
            (match b with | true => false | false => hasFreeVar eqV v φ) = false →
            (evalMu P atomVal eqV (updateEnv eqV (updateEnv eqV ρ v X) x Y) φ u ↔
             evalMu P atomVal eqV (updateEnv eqV ρ x Y) φ u))
          (eqV v x)
          (fun hFalse hBody =>
            have hNe : v ≠ x := eqVNeOfFalse hEq hFalse
            (evalMuCongr P atomVal eqV φ (updateCommNe hEq ρ hNe X Y) u).trans
              (evalMuUpdateUnused P atomVal eqV hEq φ (updateEnv eqV ρ x Y) v X hBody u))
          (fun hTrue _ =>
            have hEqVX : v = x := (hEq v x).mp hTrue
            evalMuCongr P atomVal eqV φ
              (Eq.subst (motive := fun z =>
                  EnvEquiv (updateEnv eqV (updateEnv eqV ρ z X) x Y) (updateEnv eqV ρ x Y))
                hEqVX.symm
                (updateShadow ρ x X Y))
              u)
          rfl
          hF
    ⟨gfpMono (fun Y u hu => (step Y u).mp hu) s,
     gfpMono (fun Y u hu => (step Y u).mpr hu) s⟩

/-- A formula is closed (under `eqV`) when no variable occurs free. -/
def IsClosed {Act : Type v} {Atom : Type w} {Var : Type z}
    (eqV : Var → Var → Bool) (φ : MuFormula Act Atom Var) : Prop :=
  ∀ v : Var, hasFreeVar eqV v φ = false

/-! ### Concrete Shadowing & Mixed-Nesting Witness -/

inductive WitnessState : Type where
  | sGood : WitnessState
  | sBad : WitnessState
  | sTrap : WitnessState

inductive WitnessVar : Type where
  | varX : WitnessVar
  | varY : WitnessVar

inductive WitnessAtom : Type where
  | atGood : WitnessAtom
  | atTarget : WitnessAtom

def witnessEqVar : WitnessVar → WitnessVar → Bool
  | .varX, .varX => true
  | .varY, .varY => true
  | _, _ => false

theorem witnessEqVarReflects : ReflectsEq witnessEqVar :=
  fun x y =>
    match x, y with
    | .varX, .varX => ⟨fun _ => rfl, fun _ => rfl⟩
    | .varY, .varY => ⟨fun _ => rfl, fun _ => rfl⟩
    | .varX, .varY => ⟨fun h => Bool.noConfusion h, fun h => WitnessVar.noConfusion h⟩
    | .varY, .varX => ⟨fun h => Bool.noConfusion h, fun h => WitnessVar.noConfusion h⟩

def witnessStep : WitnessState → WitnessState → Prop
  | .sGood, .sBad => True
  | .sBad, .sGood => True
  | .sTrap, .sTrap => True
  | _, _ => False

def witnessProcess : Process WitnessState Unit :=
  ⟨fun s _ t => witnessStep s t⟩

def witnessAtomVal : WitnessAtom → WitnessState → Prop
  | .atGood, .sGood => True
  | .atTarget, .sGood => True
  | _, _ => False

/-- Shadowed formula: `μX. (μX. atTarget ∨ ⟨⟩ X)`. -/
def shadowReachFormula : MuFormula Unit WitnessAtom WitnessVar :=
  .lfp .varX (.lfp .varX (.disj (.atom .atTarget) (.diamond () (.var .varX))))

/-- Shadowed atomic formula: `μX. (μX. atTarget)`. -/
def shadowAtomFormula : MuFormula Unit WitnessAtom WitnessVar :=
  .lfp .varX (.lfp .varX (.atom .atTarget))

/-- Mixed-nesting Büchi formula: `νX. (μY. (atGood ∧ ⟨⟩ X) ∨ ⟨⟩ Y)`. -/
def nestedBuchiFormula : MuFormula Unit WitnessAtom WitnessVar :=
  .gfp .varX (.lfp .varY (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
                                (.diamond () (.var .varY))))

theorem witnessEnvEquivOfTwo (ρ σ : Env WitnessState WitnessVar)
    (hX : ∀ s, ρ .varX s ↔ σ .varX s) (hY : ∀ s, ρ .varY s ↔ σ .varY s) :
    EnvEquiv ρ σ :=
  fun v s =>
    match v with
    | .varX => hX s
    | .varY => hY s

/-- A closed witness formula has identical truth value in any two environments. -/
theorem witnessClosedInvariant (φ : MuFormula Unit WitnessAtom WitnessVar)
    (hCl : IsClosed witnessEqVar φ) (ρ σ : Env WitnessState WitnessVar) (s : WitnessState) :
    evalMu witnessProcess witnessAtomVal witnessEqVar ρ φ s ↔
      evalMu witnessProcess witnessAtomVal witnessEqVar σ φ s :=
  have h1 : evalMu witnessProcess witnessAtomVal witnessEqVar
      (updateEnv witnessEqVar ρ .varX (σ .varX)) φ s ↔
      evalMu witnessProcess witnessAtomVal witnessEqVar ρ φ s :=
    evalMuUpdateUnused witnessProcess witnessAtomVal witnessEqVar witnessEqVarReflects
      φ ρ .varX (σ .varX) (hCl .varX) s
  have h2 : evalMu witnessProcess witnessAtomVal witnessEqVar
      (updateEnv witnessEqVar (updateEnv witnessEqVar ρ .varX (σ .varX)) .varY (σ .varY)) φ s ↔
      evalMu witnessProcess witnessAtomVal witnessEqVar
        (updateEnv witnessEqVar ρ .varX (σ .varX)) φ s :=
    evalMuUpdateUnused witnessProcess witnessAtomVal witnessEqVar witnessEqVarReflects
      φ (updateEnv witnessEqVar ρ .varX (σ .varX)) .varY (σ .varY) (hCl .varY) s
  have h3 : EnvEquiv
      (updateEnv witnessEqVar (updateEnv witnessEqVar ρ .varX (σ .varX)) .varY (σ .varY)) σ :=
    witnessEnvEquivOfTwo _ σ
      (fun u =>
        (lookupUpdateOther witnessEqVarReflects (updateEnv witnessEqVar ρ .varX (σ .varX))
          (fun h => WitnessVar.noConfusion h) (σ .varY) u).trans
        (lookupUpdateSelf witnessEqVarReflects ρ .varX (σ .varX) u))
      (fun u =>
        lookupUpdateSelf witnessEqVarReflects (updateEnv witnessEqVar ρ .varX (σ .varX))
          .varY (σ .varY) u)
  (h1.symm.trans h2.symm).trans (evalMuCongr witnessProcess witnessAtomVal witnessEqVar φ h3 s)

/-- Non-trivial witness exercising BOTH variable shadowing (`μX. (μX. atTarget)` and
`μX. (μX. atTarget ∨ ⟨⟩ X)`) and mixed nesting (`νX. (μY. ...)`): inner binding wins over an
ambient `varX := True` environment, `sGood`/`sBad` satisfy the Büchi formula, `sTrap` refutes
both formulas, and arbitrary environment edits leave all three closed formulas invariant. -/
theorem nestedShadowingFormulaWitness :
    let trueEnv : Env WitnessState WitnessVar := fun _ _ => True
    let falseEnv : Env WitnessState WitnessVar := fun _ _ => False
    -- (1) Inner binding wins in `μX. (μX. atTarget ∨ ⟨⟩ X)`: false at `sTrap` even under `varX := True`
    (¬ evalMu witnessProcess witnessAtomVal witnessEqVar trueEnv shadowReachFormula .sTrap) ∧
    -- whereas the unshadowed body IS true at `sTrap` under `varX := True`
    evalMu witnessProcess witnessAtomVal witnessEqVar trueEnv
      (.disj (.atom .atTarget) (.diamond () (.var .varX))) .sTrap ∧
    -- (2) `μX. (μX. atTarget)` agrees with `atTarget` and ignores outer `varX := True`
    (evalMu witnessProcess witnessAtomVal witnessEqVar trueEnv shadowAtomFormula .sGood ∧
     ¬ evalMu witnessProcess witnessAtomVal witnessEqVar trueEnv shadowAtomFormula .sTrap) ∧
    -- (3) Mixed nesting `νX. (μY. (atGood ∧ ⟨⟩ X) ∨ ⟨⟩ Y)` holds on the `sGood ↔ sBad` cycle and fails at `sTrap`
    (evalMu witnessProcess witnessAtomVal witnessEqVar falseEnv nestedBuchiFormula .sGood ∧
     evalMu witnessProcess witnessAtomVal witnessEqVar falseEnv nestedBuchiFormula .sBad ∧
     ¬ evalMu witnessProcess witnessAtomVal witnessEqVar trueEnv nestedBuchiFormula .sTrap) ∧
    -- (4) Arbitrary environment edits leave closed formulas pointwise invariant
    (∀ ρ σ s,
      (evalMu witnessProcess witnessAtomVal witnessEqVar ρ shadowReachFormula s ↔
       evalMu witnessProcess witnessAtomVal witnessEqVar σ shadowReachFormula s) ∧
      (evalMu witnessProcess witnessAtomVal witnessEqVar ρ shadowAtomFormula s ↔
       evalMu witnessProcess witnessAtomVal witnessEqVar σ shadowAtomFormula s) ∧
      (evalMu witnessProcess witnessAtomVal witnessEqVar ρ nestedBuchiFormula s ↔
       evalMu witnessProcess witnessAtomVal witnessEqVar σ nestedBuchiFormula s)) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- shadowReachFormula is False at sTrap under trueEnv
    intro hOuter
    have hInner :=
      (evalMuUnfoldLfp witnessProcess witnessAtomVal witnessEqVar (fun _ _ => True)
        .varX (.lfp .varX (.disj (.atom .atTarget) (.diamond () (.var .varX)))) .sTrap).mp hOuter
    let envOuter := updateEnv witnessEqVar (fun _ _ => True) .varX
      (evalMu witnessProcess witnessAtomVal witnessEqVar (fun _ _ => True) shadowReachFormula)
    exact lfpLeast
      (F := fun X => evalMu witnessProcess witnessAtomVal witnessEqVar
        (updateEnv witnessEqVar envOuter .varX X)
        (.disj (.atom .atTarget) (.diamond () (.var .varX))))
      (K := fun s => s = WitnessState.sTrap → False)
      (fun u hu hEq =>
        match u, hu, hEq with
        | .sTrap, Or.inl hAt, _ => hAt
        | .sTrap, Or.inr ⟨y, hStep, hNotTrap⟩, _ =>
          match y, hStep with
          | .sTrap, _ => hNotTrap rfl)
      WitnessState.sTrap hInner rfl
  · -- Unshadowed body holds at sTrap under trueEnv
    exact .inr ⟨.sTrap, trivial, trivial⟩
  · -- shadowAtomFormula holds at sGood
    exact fun K hPre => hPre .sGood fun K' hPre' => hPre' .sGood trivial
  · -- shadowAtomFormula is False at sTrap
    intro hOuter
    have hInner :=
      (evalMuUnfoldLfp witnessProcess witnessAtomVal witnessEqVar (fun _ _ => True)
        .varX (.lfp .varX (.atom .atTarget)) .sTrap).mp hOuter
    let envOuter := updateEnv witnessEqVar (fun _ _ => True) .varX
      (evalMu witnessProcess witnessAtomVal witnessEqVar (fun _ _ => True) shadowAtomFormula)
    exact lfpLeast
      (F := fun X => evalMu witnessProcess witnessAtomVal witnessEqVar
        (updateEnv witnessEqVar envOuter .varX X) (.atom .atTarget))
      (K := fun s => s = WitnessState.sTrap → False)
      (fun u hu hEq =>
        match u, hu, hEq with
        | .sTrap, hAt, _ => hAt)
      WitnessState.sTrap hInner rfl
  · -- nestedBuchiFormula holds at sGood
    let K : WitnessState → Prop := fun s =>
      match s with
      | .sGood => True
      | .sBad => True
      | .sTrap => False
    have hPost : PostFixed
        (fun X => evalMu witnessProcess witnessAtomVal witnessEqVar
          (updateEnv witnessEqVar (fun _ _ => False) .varX X)
          (.lfp .varY (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
                             (.diamond () (.var .varY))))) K :=
      fun u hu =>
        match u, hu with
        | .sGood, _ =>
          lfpPrefixed (evalMuOpMono witnessProcess witnessAtomVal witnessEqVar
            (updateEnv witnessEqVar (fun _ _ => False) .varX K) .varY
            (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
                   (.diamond () (.var .varY))))
            .sGood
            (.inl ⟨trivial, ⟨.sBad, trivial, trivial⟩⟩)
        | .sBad, _ =>
          lfpPrefixed (evalMuOpMono witnessProcess witnessAtomVal witnessEqVar
            (updateEnv witnessEqVar (fun _ _ => False) .varX K) .varY
            (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
                   (.diamond () (.var .varY))))
            .sBad
            (.inr ⟨.sGood, trivial,
              lfpPrefixed (evalMuOpMono witnessProcess witnessAtomVal witnessEqVar
                (updateEnv witnessEqVar (fun _ _ => False) .varX K) .varY
                (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
                       (.diamond () (.var .varY))))
                .sGood
                (.inl ⟨trivial, ⟨.sBad, trivial, trivial⟩⟩)⟩)
    exact gfpGreatest hPost .sGood trivial
  · -- nestedBuchiFormula holds at sBad
    let K : WitnessState → Prop := fun s =>
      match s with
      | .sGood => True
      | .sBad => True
      | .sTrap => False
    have hPost : PostFixed
        (fun X => evalMu witnessProcess witnessAtomVal witnessEqVar
          (updateEnv witnessEqVar (fun _ _ => False) .varX X)
          (.lfp .varY (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
                             (.diamond () (.var .varY))))) K :=
      fun u hu =>
        match u, hu with
        | .sGood, _ =>
          lfpPrefixed (evalMuOpMono witnessProcess witnessAtomVal witnessEqVar
            (updateEnv witnessEqVar (fun _ _ => False) .varX K) .varY
            (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
                   (.diamond () (.var .varY))))
            .sGood
            (.inl ⟨trivial, ⟨.sBad, trivial, trivial⟩⟩)
        | .sBad, _ =>
          lfpPrefixed (evalMuOpMono witnessProcess witnessAtomVal witnessEqVar
            (updateEnv witnessEqVar (fun _ _ => False) .varX K) .varY
            (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
                   (.diamond () (.var .varY))))
            .sBad
            (.inr ⟨.sGood, trivial,
              lfpPrefixed (evalMuOpMono witnessProcess witnessAtomVal witnessEqVar
                (updateEnv witnessEqVar (fun _ _ => False) .varX K) .varY
                (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
                       (.diamond () (.var .varY))))
                .sGood
                (.inl ⟨trivial, ⟨.sBad, trivial, trivial⟩⟩)⟩)
    exact gfpGreatest hPost .sBad trivial
  · -- nestedBuchiFormula is False at sTrap
    intro hGfp
    have hInner :=
      (evalMuUnfoldGfp witnessProcess witnessAtomVal witnessEqVar (fun _ _ => True)
        .varX (.lfp .varY (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
                                 (.diamond () (.var .varY)))) .sTrap).mp hGfp
    let envOuter := updateEnv witnessEqVar (fun _ _ => True) .varX
      (evalMu witnessProcess witnessAtomVal witnessEqVar (fun _ _ => True) nestedBuchiFormula)
    exact lfpLeast
      (F := fun X => evalMu witnessProcess witnessAtomVal witnessEqVar
        (updateEnv witnessEqVar envOuter .varY X)
        (.disj (.conj (.atom .atGood) (.diamond () (.var .varX)))
               (.diamond () (.var .varY))))
      (K := fun s => s = WitnessState.sTrap → False)
      (fun u hu hEq =>
        match u, hu, hEq with
        | .sTrap, Or.inl ⟨hAt, _⟩, _ => hAt
        | .sTrap, Or.inr ⟨y, hStep, hNotTrap⟩, _ =>
          match y, hStep with
          | .sTrap, _ => hNotTrap rfl)
      WitnessState.sTrap hInner rfl
  · -- Environment invariance for all three closed formulas
    intro ρ σ s
    exact ⟨witnessClosedInvariant shadowReachFormula
            (fun v => match v with | .varX => rfl | .varY => rfl) ρ σ s,
           witnessClosedInvariant shadowAtomFormula
            (fun v => match v with | .varX => rfl | .varY => rfl) ρ σ s,
           witnessClosedInvariant nestedBuchiFormula
            (fun v => match v with | .varX => rfl | .varY => rfl) ρ σ s⟩

/-! ## §2. Bridge with `Fixpoint`, `Guarantee`, and Constructive Duality -/

/-- `⟦νX. G ∧ [step] X⟧` coincides with `Fixpoint.ViabilityKernel` on single-action processes. -/
theorem nuGuardBoxEqViabilityKernel {S : Type u} {Atom : Type w} {Var : Type z}
    (P : Process S Unit) (atomVal : Atom → S → Prop)
    (eqV : Var → Var → Bool) (hEq : ReflectsEq eqV)
    (env : Env S Var) (v : Var) (g : Atom) (s : S) :
    evalMu P atomVal eqV env (.gfp v (.conj (.atom g) (.box () (.var v)))) s ↔
      ViabilityKernel P (atomVal g) s := by
  have hOp : ∀ X u,
      evalMu P atomVal eqV (updateEnv eqV env v X) (.conj (.atom g) (.box () (.var v))) u ↔
        guardBoxOp (stepRel P) (atomVal g) X u :=
    fun X u =>
      ⟨fun ⟨hg, hBox⟩ =>
         ⟨hg, fun y hStep =>
           (lookupUpdateSelf hEq env v X y).mp
             (hBox y ((actRelUnitIffStepRel P u y).mpr hStep))⟩,
       fun ⟨hg, hBox⟩ =>
         ⟨hg, fun y hStep =>
           (lookupUpdateSelf hEq env v X y).mpr
             (hBox y ((actRelUnitIffStepRel P u y).mp hStep))⟩⟩
  exact
    ⟨fun h => kernelIffGfp.mpr (gfpMono (fun X u hu => (hOp X u).mp hu) s h),
     fun h => gfpMono (fun X u hu => (hOp X u).mpr hu) s (kernelIffGfp.mp h)⟩

/-- Inductive finite-step reachability of a target predicate `T` along relation `R`
(zero `Nat`/`List`). -/
inductive ReachTarget {S : Type u} (R : S → S → Prop) (T : S → Prop) : S → Prop where
  | here {s : S} : T s → ReachTarget R T s
  | step {s t : S} : R s t → ReachTarget R T t → ReachTarget R T s

/-- `⟦μX. Target ∨ ⟨a⟩ X⟧` coincides with `ReachTarget (actRel P a) Target`. -/
theorem muReachTargetEqEventually {S : Type u} {Act : Type v} {Atom : Type w} {Var : Type z}
    (P : Process S Act) (atomVal : Atom → S → Prop)
    (eqV : Var → Var → Bool) (hEq : ReflectsEq eqV)
    (env : Env S Var) (v : Var) (t : Atom) (a : Act) (s : S) :
    evalMu P atomVal eqV env (.lfp v (.disj (.atom t) (.diamond a (.var v)))) s ↔
      ReachTarget (actRel P a) (atomVal t) s := by
  let F : (S → Prop) → S → Prop :=
    fun X => evalMu P atomVal eqV (updateEnv eqV env v X) (.disj (.atom t) (.diamond a (.var v)))
  have hMono : MonotoneOp F :=
    evalMuOpMono P atomVal eqV env v (.disj (.atom t) (.diamond a (.var v)))
  constructor
  · intro hLfp
    exact lfpLeast
      (K := ReachTarget (actRel P a) (atomVal t))
      (fun u hu =>
        match hu with
        | .inl hT => .here hT
        | .inr ⟨y, hStep, hVar⟩ =>
          .step hStep ((lookupUpdateSelf hEq env v (ReachTarget (actRel P a) (atomVal t)) y).mp hVar))
      s hLfp
  · intro hReach
    induction hReach with
    | here hT => exact lfpPrefixed hMono _ (.inl hT)
    | step hStep _ ih =>
      exact lfpPrefixed hMono _ (.inr ⟨_, hStep, (lookupUpdateSelf hEq env v (Lfp F) _).mpr ih⟩)

/-- Single-action specialization of `muReachTargetEqEventually` using `stepRel P`. -/
theorem muReachTargetUnitEqEventually {S : Type u} {Atom : Type w} {Var : Type z}
    (P : Process S Unit) (atomVal : Atom → S → Prop)
    (eqV : Var → Var → Bool) (hEq : ReflectsEq eqV)
    (env : Env S Var) (v : Var) (t : Atom) (s : S) :
    evalMu P atomVal eqV env (.lfp v (.disj (.atom t) (.diamond () (.var v)))) s ↔
      ReachTarget (stepRel P) (atomVal t) s := by
  refine (muReachTargetEqEventually P atomVal eqV hEq env v t () s).trans ⟨?_, ?_⟩
  · intro h
    induction h with
    | here hT => exact .here hT
    | step hStep _ ih => exact .step ((actRelUnitIffStepRel P _ _).mp hStep) ih
  · intro h
    induction h with
    | here hT => exact .here hT
    | step hStep _ ih => exact .step ((actRelUnitIffStepRel P _ _).mpr hStep) ih

/-- Constructive exact duality: `¬μX. (T ∨ ⟨a⟩ X) ↔ νX. (¬T ∧ [a] X)` (strictly `#[]`, zero LEM). -/
theorem notMuReachIffNuAvoid {S : Type u} {Act : Type v} {Atom : Type w} {Var : Type z}
    (P : Process S Act) (atomVal : Atom → S → Prop)
    (eqV : Var → Var → Bool) (hEq : ReflectsEq eqV)
    (env : Env S Var) (v : Var) (t notT : Atom) (a : Act)
    (hNeg : ∀ u, atomVal notT u ↔ ¬ atomVal t u) (s : S) :
    ¬ evalMu P atomVal eqV env (.lfp v (.disj (.atom t) (.diamond a (.var v)))) s ↔
      evalMu P atomVal eqV env (.gfp v (.conj (.atom notT) (.box a (.var v)))) s := by
  let F : (S → Prop) → S → Prop :=
    fun X => evalMu P atomVal eqV (updateEnv eqV env v X) (.disj (.atom t) (.diamond a (.var v)))
  let G : (S → Prop) → S → Prop :=
    fun X => evalMu P atomVal eqV (updateEnv eqV env v X) (.conj (.atom notT) (.box a (.var v)))
  have hMonoF : MonotoneOp F :=
    evalMuOpMono P atomVal eqV env v (.disj (.atom t) (.diamond a (.var v)))
  have hMonoG : MonotoneOp G :=
    evalMuOpMono P atomVal eqV env v (.conj (.atom notT) (.box a (.var v)))
  constructor
  · intro hNotLfp
    exact gfpGreatest (F := G) (K := fun u => ¬ Lfp F u)
      (fun u hNotU =>
        ⟨(hNeg u).mpr (fun hT => hNotU (lfpPrefixed hMonoF u (.inl hT))),
         fun y hStep =>
           (lookupUpdateSelf hEq env v (fun z => ¬ Lfp F z) y).mpr
             (fun hLfpY =>
               hNotU (lfpPrefixed hMonoF u (.inr ⟨y, hStep,
                 (lookupUpdateSelf hEq env v (Lfp F) y).mpr hLfpY⟩)))⟩)
      s hNotLfp
  · intro hGfp
    have hImpl : Lfp F s → ¬ Gfp G s :=
      lfpLeast (F := F) (K := fun u => ¬ Gfp G u)
        (fun u hFu hGfpU =>
          have hUnf := gfpPostfixed hMonoG u hGfpU
          match hFu with
          | .inl hT => ((hNeg u).mp hUnf.1) hT
          | .inr ⟨y, hStep, hVar⟩ =>
            have hNotGfpY : ¬ Gfp G y :=
              (lookupUpdateSelf hEq env v (fun z => ¬ Gfp G z) y).mp hVar
            have hGfpY : Gfp G y :=
              (lookupUpdateSelf hEq env v (Gfp G) y).mp (hUnf.2 y hStep)
            hNotGfpY hGfpY)
        s
    exact fun hLfp => hImpl hLfp hGfp

/-- Constructive one-way soundness: `μX. (¬G ∨ ⟨a⟩ X) → ¬νX. (G ∧ [a] X)`. -/
theorem muBadImpliesNotNuSafe {S : Type u} {Act : Type v} {Atom : Type w} {Var : Type z}
    (P : Process S Act) (atomVal : Atom → S → Prop)
    (eqV : Var → Var → Bool) (hEq : ReflectsEq eqV)
    (env : Env S Var) (v : Var) (g notG : Atom) (a : Act)
    (hNeg : ∀ u, atomVal notG u ↔ ¬ atomVal g u) (s : S) :
    evalMu P atomVal eqV env (.lfp v (.disj (.atom notG) (.diamond a (.var v)))) s →
      ¬ evalMu P atomVal eqV env (.gfp v (.conj (.atom g) (.box a (.var v)))) s :=
  lfpLeast
    (F := fun X => evalMu P atomVal eqV (updateEnv eqV env v X)
      (.disj (.atom notG) (.diamond a (.var v))))
    (K := fun u => ¬ evalMu P atomVal eqV env (.gfp v (.conj (.atom g) (.box a (.var v)))) u)
    (fun u hFu hGfpU =>
      have hMonoG := evalMuOpMono P atomVal eqV env v (.conj (.atom g) (.box a (.var v)))
      have hUnf := gfpPostfixed hMonoG u hGfpU
      match hFu with
      | .inl hNotG => ((hNeg u).mp hNotG) hUnf.1
      | .inr ⟨y, hStep, hVar⟩ =>
        have hNotGfpY :=
          (lookupUpdateSelf hEq env v
            (fun z => ¬ evalMu P atomVal eqV env (.gfp v (.conj (.atom g) (.box a (.var v)))) z)
            y).mp hVar
        have hGfpY :=
          (lookupUpdateSelf hEq env v
            (evalMu P atomVal eqV env (.gfp v (.conj (.atom g) (.box a (.var v)))))
            y).mp (hUnf.2 y hStep)
        hNotGfpY hGfpY)
    s

/-- Two-branch state space showing why the converse of `muBadImpliesNotNuSafe` implies
the intuitionistically unprovable De Morgan law `¬(P ∧ Q) → ¬P ∨ ¬Q`. -/
inductive SplitState : Type where
  | root : SplitState
  | left : SplitState
  | right : SplitState

def splitStep : SplitState → SplitState → Prop
  | .root, .left => True
  | .root, .right => True
  | _, _ => False

def splitProcess : Process SplitState Unit :=
  ⟨fun x _ y => splitStep x y⟩

/-- Two-branch root counterexample: the converse `¬ν(G ∧ □X) → μ(¬G ∨ ◇X)` on `splitProcess`
immediately implies `¬(P ∧ Q) → ¬P ∨ ¬Q` for arbitrary `P, Q : Prop`. -/
theorem notNuSafeConverseImpliesDeMorgan (P Q : Prop) :
    let atomVal : Bool → SplitState → Prop := fun b s =>
      match b, s with
      | true, .root => True
      | true, .left => P
      | true, .right => Q
      | false, .root => False
      | false, .left => ¬ P
      | false, .right => ¬ Q
    (¬ Gfp (guardBoxOp (actRel splitProcess ()) (atomVal true)) .root →
      Lfp (fun X u => atomVal false u ∨ Diamond (actRel splitProcess ()) X u) .root) →
    (¬ (P ∧ Q) → ¬ P ∨ ¬ Q) := by
  intro atomVal hConv hNotPQ
  let F : (SplitState → Prop) → SplitState → Prop :=
    fun X u => atomVal false u ∨ Diamond (actRel splitProcess ()) X u
  have hMonoF : MonotoneOp F :=
    fun _ _ hSub _ h =>
      match h with
      | .inl hBad => .inl hBad
      | .inr hDia => .inr (diamondMono hSub hDia)
  have hNotSafe : ¬ Gfp (guardBoxOp (actRel splitProcess ()) (atomVal true)) .root :=
    fun hSafe =>
      have hRoot := gfpPostfixed (guardBoxOpMono (actRel splitProcess ()) (atomVal true)) .root hSafe
      have hL := gfpPostfixed (guardBoxOpMono (actRel splitProcess ()) (atomVal true)) .left
        (hRoot.2 .left trivial)
      have hR := gfpPostfixed (guardBoxOpMono (actRel splitProcess ()) (atomVal true)) .right
        (hRoot.2 .right trivial)
      hNotPQ ⟨hL.1, hR.1⟩
  have hBad : Lfp F .root := hConv hNotSafe
  match lfpPostfixed hMonoF .root hBad with
  | .inl hFalse => exact False.elim hFalse
  | .inr ⟨y, hStep, hY⟩ =>
    match y, hStep with
    | .left, _ =>
      match lfpPostfixed hMonoF .left hY with
      | .inl hNotP => exact .inl hNotP
      | .inr ⟨_, hStep', _⟩ => exact False.elim hStep'
    | .right, _ =>
      match lfpPostfixed hMonoF .right hY with
      | .inl hNotQ => exact .inr hNotQ
      | .inr ⟨_, hStep', _⟩ => exact False.elim hStep'

/-- Deadlock vacuity of `Observation.Box`: when no `a`-step is enabled at `s`, `Box` holds for
every postcondition `Q`. -/
theorem boxVacuousAtDeadlock {S : Type u} {Act : Type v}
    (P : Process S Act) (a : Act) (s : S) (Q : S → Prop)
    (hDead : ¬ Enabled P s a) :
    Box (actRel P a) Q s :=
  fun y hStep => False.elim (hDead ⟨y, hStep⟩)

/-- By contrast, `Guarantee.Can` is strictly false at any state with no enabled action. -/
theorem guaranteeCanFalseAtDeadlock {S A D C : Type u}
    (L : Guarantee.System S A D C) (d : D) (s : S) (P : S → Prop)
    (hDead : ∀ a, ¬ Enabled (L.move d) s a) :
    ¬ Guarantee.Can L d s P :=
  fun ⟨a, hEn, _⟩ => hDead a hEn

/-- Semantic bridge to `Guarantee.Test`: when request `d` has at most one enabled action at `s`
(necessarily `a`; `hUnique` permits deadlocks, so the conclusion retains `Enabled`),
`Guarantee.Can L d s P` coincides with `Enabled (L.move d) s a ∧ Box (actRel (L.move d) a) P s`.
In general, `Guarantee.Can` quantifies existentially over enabled actions, so `hUnique` is a
sufficient condition for this single-`Box` reduction (not claimed universally necessary). -/
theorem guaranteeCanEqEnabledBoxOnSingleAct {S A D C : Type u}
    (L : Guarantee.System S A D C) (d : D) (s : S) (a : A) (P : S → Prop)
    (hUnique : ∀ a', Enabled (L.move d) s a' → a' = a) :
    Guarantee.Can L d s P ↔
      Enabled (L.move d) s a ∧ Box (actRel (L.move d) a) P s :=
  ⟨fun ⟨a', hEn', hAll'⟩ =>
     have hEq : a' = a := hUnique a' hEn'
     Eq.subst
       (motive := fun x => Enabled (L.move d) s x ∧ Box (actRel (L.move d) x) P s)
       hEq
       ⟨hEn', hAll'⟩,
   fun ⟨hEn, hBox⟩ => ⟨a, hEn, hBox⟩⟩

/-! ## §3. Kleene Approximants over `InitialUnfolding N` & Infinite-Branching Separation -/

/-- Kleene least-fixed-point approximants parameterized over an arbitrary Lawvere object
`N : InitialUnfolding A` in the same universe `u` as the state carrier `S`
(zero `Nat`, since `(S → Prop) : Type u`). -/
def lfpApprox {S : Type u} {A : Type u} (N : InitialUnfolding A)
    (F : (S → Prop) → S → Prop) : A → S → Prop :=
  N.fold (fun _ => False) F

theorem lfpApproxZero {S : Type u} {A : Type u} (N : InitialUnfolding A)
    (F : (S → Prop) → S → Prop) (s : S) :
    lfpApprox N F N.zero s ↔ False :=
  Eq.subst
    (motive := fun P => P s ↔ False)
    (N.foldZero (fun _ => False) F).symm
    Iff.rfl

theorem lfpApproxStep {S : Type u} {A : Type u} (N : InitialUnfolding A)
    (F : (S → Prop) → S → Prop) (n : A) (s : S) :
    lfpApprox N F (N.step n) s ↔ F (lfpApprox N F n) s :=
  Eq.subst
    (motive := fun P => P s ↔ F (lfpApprox N F n) s)
    (N.foldStep (fun _ => False) F n).symm
    Iff.rfl

theorem lfpApproxLeLfp {S : Type u} {A : Type u} (N : InitialUnfolding A)
    {F : (S → Prop) → S → Prop} (hMono : MonotoneOp F) :
    ∀ n s, lfpApprox N F n s → Lfp F s :=
  N.induct (fun n => ∀ s, lfpApprox N F n s → Lfp F s)
    (fun s h => False.elim ((lfpApproxZero N F s).mp h))
    (fun n ih s h =>
      lfpPrefixed hMono s
        (hMono (lfpApprox N F n) (Lfp F) ih s ((lfpApproxStep N F n s).mp h)))

theorem lfpApproxStepMono {S : Type u} {A : Type u} (N : InitialUnfolding A)
    {F : (S → Prop) → S → Prop} (hMono : MonotoneOp F) :
    ∀ n s, lfpApprox N F n s → lfpApprox N F (N.step n) s :=
  N.induct (fun n => ∀ s, lfpApprox N F n s → lfpApprox N F (N.step n) s)
    (fun s h => False.elim ((lfpApproxZero N F s).mp h))
    (fun n ih s h =>
      (lfpApproxStep N F (N.step n) s).mpr
        (hMono (lfpApprox N F n) (lfpApprox N F (N.step n)) ih s
          ((lfpApproxStep N F n s).mp h)))

/-- For ANY branching relation `R` (no determinism required), `μX. (T ∨ ◇X)` is reached at some
finite stage `n : A` of the `InitialUnfolding N` Kleene iteration. -/
theorem muDiamondIffExistsApprox {S : Type u} {A : Type u} (N : InitialUnfolding A)
    (R : S → S → Prop) (T : S → Prop) (s : S) :
    Lfp (fun X u => T u ∨ Diamond R X u) s ↔
      ∃ n : A, lfpApprox N (fun X u => T u ∨ Diamond R X u) n s := by
  let F : (S → Prop) → S → Prop := fun X u => T u ∨ Diamond R X u
  have hMono : MonotoneOp F :=
    fun _ _ hSub _ h =>
      match h with
      | .inl hT => .inl hT
      | .inr hDia => .inr (diamondMono hSub hDia)
  constructor
  · intro hLfp
    exact lfpLeast (F := F) (K := fun u => ∃ n : A, lfpApprox N F n u)
      (fun u hu =>
        match hu with
        | .inl hT => ⟨N.step N.zero, (lfpApproxStep N F N.zero u).mpr (.inl hT)⟩
        | .inr ⟨y, hR, ⟨n, hn⟩⟩ =>
          ⟨N.step n, (lfpApproxStep N F n u).mpr (.inr ⟨y, hR, hn⟩)⟩)
      s hLfp
  · rintro ⟨n, hn⟩
    exact lfpApproxLeLfp N hMono n s hn

/-- Infinite-branching state space parameterized over any `N : InitialUnfolding A`:
`root` branches to every `chain n`, and `chain (step n)` steps down to `chain n`. -/
inductive InfBranchState (A : Type u) : Type u where
  | root : InfBranchState A
  | chain : A → InfBranchState A

def infBranchStep {A : Type u} (N : InitialUnfolding A) :
    InfBranchState A → InfBranchState A → Prop
  | .root, .chain _ => True
  | .chain m, .chain n => m = N.step n
  | _, _ => False

def infBranchTarget {A : Type u} (N : InitialUnfolding A) : InfBranchState A → Prop
  | .root => False
  | .chain n => n = N.zero

/-- Progress property: every non-target state has an outgoing transition (no non-target deadlocks). -/
theorem infBranchProgress {A : Type u} (N : InitialUnfolding A)
    (s : InfBranchState A) (hNot : ¬ infBranchTarget N s) :
    ∃ s' : InfBranchState A, infBranchStep N s s' :=
  match s with
  | .root => ⟨.chain N.zero, trivial⟩
  | .chain n =>
    match N.casesDecomp n with
    | .inl hZ => False.elim (hNot hZ)
    | .inr ⟨y, hStep⟩ => ⟨.chain y, hStep⟩

/-- Infinite-branching separation witness: for ANY `N : InitialUnfolding A`, the formula
`μX. (Target ∨ □X)` holds at `.root` even though NO finite Kleene stage `k : A` suffices! -/
theorem infBranchingExceedsOmegaWitness {A : Type u} (N : InitialUnfolding A) :
    let F : (InfBranchState A → Prop) → InfBranchState A → Prop :=
      fun X s => infBranchTarget N s ∨ Box (infBranchStep N) X s
    Lfp F .root ∧ ∀ k : A, ¬ lfpApprox N F k .root := by
  intro F
  constructor
  · intro K hPre
    have hChain : ∀ n : A, K (.chain n) :=
      N.induct (fun n => K (.chain n))
        (hPre (.chain N.zero) (.inl rfl))
        (fun y ih =>
          hPre (.chain (N.step y))
            (.inr (fun s' hStep =>
              match s', hStep with
              | .chain m, hEq =>
                have hYM : y = m := N.stepInj hEq
                Eq.subst (motive := fun z => K (.chain z)) hYM ih)))
    exact hPre .root (.inr (fun s' hStep =>
      match s', hStep with
      | .chain n, _ => hChain n))
  · have hNotChain : ∀ k : A, ¬ lfpApprox N F k (.chain k) :=
      N.induct (fun k => ¬ lfpApprox N F k (.chain k))
        (fun h => (lfpApproxZero N F (.chain N.zero)).mp h)
        (fun n ih h =>
          match (lfpApproxStep N F n (.chain (N.step n))).mp h with
          | .inl hEq => N.stepNeZero n hEq
          | .inr hBox => ih (hBox (.chain n) rfl))
    intro k
    match N.casesDecomp k with
    | .inl hZ =>
      intro h
      exact (lfpApproxZero N F .root).mp
        (Eq.subst (motive := fun z => lfpApprox N F z .root) hZ h)
    | .inr ⟨n, hEq⟩ =>
      intro h
      have hStep : lfpApprox N F (N.step n) .root :=
        Eq.subst (motive := fun z => lfpApprox N F z .root) hEq h
      match (lfpApproxStep N F n .root).mp hStep with
      | .inl hFalse => exact False.elim hFalse
      | .inr hBox => exact hNotChain n (hBox (.chain n) trivial)

end Dao.Core.Number.ModalFixpoint
