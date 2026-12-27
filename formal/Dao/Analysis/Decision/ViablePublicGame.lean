import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.OneOperator
import Dao.Core.Meta
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Decision.GameEquilibrium
import Mathlib.Data.Finset.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Tactic

/-!
# Stateful Viable Coalition Self-Generation Fixed-Point Equivalence

Unifies `Dao.Core.Kernel.Fixpoint.ViabilityKernel` and `Dao.Core.Kernel.OneOperator.CanKeep`
with `Dao.Analysis.Decision.GameEquilibrium.SelfGenSet` for stateful repeated systems with
imperfect public monitoring and a hard state floor predicate.

**Main theorem.** `memViableSelfGenIffViableCoalitionPpe`: a state-payoff pair `(s₀, v₀)` belongs
to the greatest viable self-generating set `ViableSelfGenSet G k` if and only if there exists a
stateful one-period `k`-strong coalition Public Perfect Equilibrium `(σ, V)` with `V [] = v₀`
whose closed-loop support process stays inside `ViabilityKernel` for `G.floor`.

**Main theorem.** `viableSelfGenSubStateSelfGenAndCanKeep`: every element `(s₀, v₀)` of
`ViableSelfGenSet G k` lies inside the unconstrained equilibrium set `StateSelfGenSet G k` and
satisfies open-loop controlled `CanKeep (stateTriple G) s₀`.

**Main theorem.** `statelessEquivSelfGenSet`: on a trivial `PUnit` state space with `floor _ := True`,
`ViableSelfGenSet` reduces identically to `GameEquilibrium.SelfGenSet`.

**Main theorem.** `viablePublicGameSharpness`: four concrete finite witnesses strictly separating
unconstrained coalition equilibria, open-loop viable trajectories, unilateral viable equilibria,
and jointly viable coalition equilibria:
1. a `k = 2` coalition equilibrium violating `floor` (`ViableSelfGenSet` empty);
2. a system with both open-loop `CanKeep` and an unconstrained `k = 1` equilibrium whose
   `ViableSelfGenSet` is empty (patience below threshold);
3. a `k = 1` viable equilibrium whose `k = 2` viable coalition equilibrium set is empty;
4. a jointly viable `k = 2` coalition equilibrium at sufficient patience `δ = 1/2`.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:** stateful stage returns `stageReturn`, action-controlled public monitoring `sigDist`,
  deterministic state transition `step : S → Y → S` driven by the public outcome `y`, floor
  predicate `floor : S → Prop`, discount factor `δ ∈ (0, 1)`, and coalition cap `k : ℕ+`.
- **Transformation:** Knaster–Tarski greatest fixed point `viableApsOp` couples one-period
  Bellman self-generation and coalition incentive compatibility with forward invariance of
  `floor` along all positive-probability public outcomes.
- **Costs and limits:** viability is NOT smuggled into stage returns; achieving simultaneous
  viability and coalition incentive compatibility requires sufficient patience `δ` and resilience
  against coalitions up to size `k` (witnessed by `viablePublicGameSharpness`). Private
  monitoring and unobserved state transitions are out of scope.
-/

namespace Dao.Analysis.Decision.ViablePublicGame

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.Unit
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Decision.GameEquilibrium

/-! ## 1. Stateful Public Repeated System and Kernel Bridges -/

/-- Stateful finite repeated system with imperfect public monitoring, public-outcome-driven
state transition `step : S → Y → S`, and hard state floor `floor : S → Prop`. -/
structure ViablePublicSystem (n : ℕ) (S : Type) (A : Fin n → Type) (Y : Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y] where
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  bound : ℝ
  hbound : 0 ≤ bound
  stageReturn : S → Fin n → (∀ i, A i) → ℝ
  hstageBound : ∀ s i a, |stageReturn s i a| ≤ bound
  sigDist : S → (∀ i, A i) → FinDist Y
  step : S → Y → S
  floor : S → Prop

/-- A public strategy assigns an action profile to every finite public signal history. -/
abbrev StatefulStrategy {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (_G : ViablePublicSystem n S A Y) : Type :=
  List Y → (∀ i, A i)

/-- Physical state reached from `s₀` along public signal history `h`. -/
def stateAlong {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (h : List Y) : S :=
  h.foldl G.step s₀

theorem stateAlongNil {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) :
    stateAlong G s₀ [] = s₀ := rfl

theorem stateAlongAppend {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (h : List Y) (y : Y) :
    stateAlong G s₀ (h ++ [y]) = G.step (stateAlong G s₀ h) y := by
  unfold stateAlong
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Closed-loop positive-probability support process induced by strategy `σ` on history-state
pairs `(h, s)`. -/
def closedLoopProcess {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (σ : StatefulStrategy G) :
    Process (List Y × S) Y where
  step hs y hs' :=
    0 < (G.sigDist hs.2 (σ hs.1)).w y ∧ hs' = (hs.1 ++ [y], G.step hs.2 y)

private theorem traceClosedLoopStateEq {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (σ : StatefulStrategy G) (s₀ : S) :
    ∀ {hs hs' : List Y × S} {as : List Y},
      Trace (closedLoopProcess G σ) hs as hs' →
      hs.2 = stateAlong G s₀ hs.1 →
      hs'.2 = stateAlong G s₀ hs'.1
  | _, _, [], .nil _, hEq => hEq
  | hs, hs', y :: ys, .cons hStep hRest, hEq => by
    rcases hStep with ⟨_, rfl⟩
    refine traceClosedLoopStateEq G σ s₀ hRest ?_
    dsimp only
    rw [stateAlongAppend, hEq]

theorem reachClosedLoopStateEq {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (σ : StatefulStrategy G)
    (s₀ : S) {hs : List Y × S}
    (hR : Reach (closedLoopProcess G σ) ([], s₀) hs) :
    hs.2 = stateAlong G s₀ hs.1 := by
  rcases hR with ⟨as, hTr⟩
  exact traceClosedLoopStateEq G σ s₀ hTr rfl

/-- Open-loop controlled support process on physical states `S`. -/
def stateProcess {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) : Process S (∀ i, A i) where
  step s α s' := ∃ y : Y, 0 < (G.sigDist s α).w y ∧ s' = G.step s y

/-- Open-loop `OneOperator.Triple` for physical state viability of `G`. -/
def stateTriple {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) : Triple S (∀ i, A i) S where
  proc := stateProcess G
  window := id
  guard := G.floor

theorem existsPosWeight {Y : Type} [Fintype Y] (μ : FinDist Y) :
    ∃ y : Y, 0 < μ.w y := by
  by_contra hAll
  push Not at hAll
  have hZero : ∀ y : Y, μ.w y = 0 := fun y => le_antisymm (hAll y) (μ.nonneg y)
  have hSum : ∑ y : Y, μ.w y = 0 := Finset.sum_eq_zero fun y _ => hZero y
  linarith [μ.sumEqOne]

/-! ## 2. Stateful Discounted Returns, Coalition IC, and Unconstrained Self-Generation -/

/-- One-period continuation-discounted return at physical state `s`. -/
noncomputable def stateDiscountedReturn {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s : S) (α : ∀ i, A i)
    (w : Y → BoxVec n G.bound) (i : Fin n) : ℝ :=
  (1 - G.δ) * G.stageReturn s i α + G.δ * ∑ y : Y, (G.sigDist s α).w y * (w y).1 i

theorem absStateDiscountedReturnLe {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s : S) (α : ∀ i, A i)
    (w : Y → BoxVec n G.bound) (i : Fin n) :
    |stateDiscountedReturn G s α w i| ≤ G.bound := by
  unfold stateDiscountedReturn
  have h1δ : 0 ≤ 1 - G.δ := by linarith [G.hδ1]
  have hδ0 : 0 ≤ G.δ := le_of_lt G.hδ0
  have hsum : |∑ y : Y, (G.sigDist s α).w y * (w y).1 i| ≤ G.bound := by
    calc |∑ y : Y, (G.sigDist s α).w y * (w y).1 i|
        ≤ ∑ y : Y, |(G.sigDist s α).w y * (w y).1 i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Y, (G.sigDist s α).w y * |(w y).1 i| :=
          Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg ((G.sigDist s α).nonneg y)]
      _ ≤ ∑ y : Y, (G.sigDist s α).w y * G.bound :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ((w y).2 i) ((G.sigDist s α).nonneg y)
      _ = (∑ y : Y, (G.sigDist s α).w y) * G.bound := (Finset.sum_mul _ _ _).symm
      _ = G.bound := by rw [(G.sigDist s α).sumEqOne, one_mul]
  calc |(1 - G.δ) * G.stageReturn s i α + G.δ * ∑ y : Y, (G.sigDist s α).w y * (w y).1 i|
      ≤ |(1 - G.δ) * G.stageReturn s i α| + |G.δ * ∑ y : Y, (G.sigDist s α).w y * (w y).1 i| :=
        abs_add_le _ _
    _ = (1 - G.δ) * |G.stageReturn s i α| + G.δ * |∑ y : Y, (G.sigDist s α).w y * (w y).1 i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1δ, abs_of_nonneg hδ0]
    _ ≤ (1 - G.δ) * G.bound + G.δ * G.bound :=
        add_le_add (mul_le_mul_of_nonneg_left (G.hstageBound s i α) h1δ)
          (mul_le_mul_of_nonneg_left hsum hδ0)
    _ = G.bound := by ring

/-- Stateful unilateral one-period incentive compatibility at state `s`. -/
def StateUnilateralIC {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s : S) (α : ∀ i, A i)
    (w : Y → BoxVec n G.bound) : Prop :=
  ∀ (i : Fin n) (a' : A i),
    stateDiscountedReturn G s (Function.update α i a') w i ≤
      stateDiscountedReturn G s α w i

/-- Stateful one-period `k`-strong coalition incentive compatibility at state `s`. -/
def StateCoalitionStrongIC {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ) (s : S) (α : ∀ i, A i)
    (w : Y → BoxVec n G.bound) : Prop :=
  ∀ (C : Finset (Fin n)), 1 ≤ C.card → C.card ≤ k →
    ∀ (α' : ∀ i, A i), (∀ j, j ∉ C → α' j = α j) →
      ¬ (∀ i ∈ C, stateDiscountedReturn G s α w i < stateDiscountedReturn G s α' w i)

theorem stateCoalitionStrongICOneIffUnilateralIC {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s : S) (α : ∀ i, A i) (w : Y → BoxVec n G.bound) :
    StateCoalitionStrongIC G 1 s α w ↔ StateUnilateralIC G s α w := by
  constructor
  · intro hC i a'
    by_contra hlt
    replace hlt : stateDiscountedReturn G s α w i <
        stateDiscountedReturn G s (Function.update α i a') w i := lt_of_not_ge hlt
    have hcard : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    refine hC {i} (le_of_eq hcard.symm) (le_of_eq hcard) (Function.update α i a') ?_ ?_
    · intro j hj
      have hne : j ≠ i := by simpa using hj
      exact Function.update_of_ne hne a' α
    · intro j hj
      have hji : j = i := by simpa using hj
      subst hji
      exact hlt
  · intro hU C h1 hle α' hagree hstrict
    have hcard : C.card = 1 := le_antisymm hle h1
    rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩
    have hα' : α' = Function.update α i (α' i) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hagree j (by simpa using hji)
    have hlt : stateDiscountedReturn G s α w i <
        stateDiscountedReturn G s (Function.update α i (α' i)) w i := by
      rw [← hα']
      exact hstrict i (Finset.mem_singleton_self i)
    exact not_lt_of_ge (hU i (α' i)) hlt

/-- Unconstrained stateful APS self-generation operator `B_k(W)` on state-payoff pairs. -/
def stateApsOp {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+)
    (W : Set (S × BoxVec n G.bound)) : Set (S × BoxVec n G.bound) :=
  { sv | ∃ (α : ∀ i, A i) (w : Y → BoxVec n G.bound),
      (∀ y, (G.step sv.1 y, w y) ∈ W) ∧
      (∀ i, sv.2.1 i = stateDiscountedReturn G sv.1 α w i) ∧
      StateUnilateralIC G sv.1 α w ∧
      StateCoalitionStrongIC G k sv.1 α w }

theorem stateApsOpMono {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) : Monotone (stateApsOp G k) := by
  intro _ _ hsub _ ⟨α, w, hw, heq, hU, hC⟩
  exact ⟨α, w, fun y => hsub (hw y), heq, hU, hC⟩

def stateApsOrderHom {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) :
    Set (S × BoxVec n G.bound) →o Set (S × BoxVec n G.bound) where
  toFun := stateApsOp G k
  monotone' := stateApsOpMono G k

/-- Unconstrained greatest stateful self-generating equilibrium set. -/
def StateSelfGenSet {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) : Set (S × BoxVec n G.bound) :=
  OrderHom.gfp (stateApsOrderHom G k)

theorem stateSelfGenSetEqOp {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) :
    StateSelfGenSet G k = stateApsOp G k (StateSelfGenSet G k) :=
  (stateApsOrderHom G k).map_gfp.symm

theorem stateSelfGenIffCoreGfp {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) (sv : S × BoxVec n G.bound) :
    sv ∈ StateSelfGenSet G k ↔ Gfp (fun W u => u ∈ stateApsOp G k W) sv :=
  Iff.rfl

/-- Discounted `T`-horizon expected return from initial state `s₀` and public history `h`. -/
noncomputable def stateHorizonReturn {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (σ : StatefulStrategy G)
    (h : List Y) (T : ℕ) (i : Fin n) : ℝ :=
  Nat.rec (motive := fun _ => List Y → Fin n → ℝ)
    (fun _ _ => 0)
    (fun _ rec h' i' =>
      (1 - G.δ) * G.stageReturn (stateAlong G s₀ h') i' (σ h') +
        G.δ * ∑ y : Y, (G.sigDist (stateAlong G s₀ h') (σ h')).w y * rec (h' ++ [y]) i')
    T h i

theorem stateHorizonReturnZero {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (σ : StatefulStrategy G) (h : List Y) (i : Fin n) :
    stateHorizonReturn G s₀ σ h 0 i = 0 := rfl

theorem stateHorizonReturnSucc {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (σ : StatefulStrategy G)
    (h : List Y) (T : ℕ) (i : Fin n) :
    stateHorizonReturn G s₀ σ h (T + 1) i =
      (1 - G.δ) * G.stageReturn (stateAlong G s₀ h) i (σ h) +
        G.δ * ∑ y : Y,
          (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
            stateHorizonReturn G s₀ σ (h ++ [y]) T i := rfl

/-- Infinite-horizon discounted return `v` at public history `h` from initial state `s₀`. -/
def StatefulInfiniteReturn {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (σ : StatefulStrategy G)
    (h : List Y) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, Filter.Tendsto (fun T : ℕ => stateHorizonReturn G s₀ σ h T i) Filter.atTop (nhds (v i))

theorem absStateHorizonReturnSubValLe {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (σ : StatefulStrategy G)
    (V : List Y → BoxVec n G.bound)
    (hBell : ∀ h i,
      (V h).1 i = stateDiscountedReturn G (stateAlong G s₀ h) (σ h) (fun y => V (h ++ [y])) i) :
    ∀ T h i, |stateHorizonReturn G s₀ σ h T i - (V h).1 i| ≤ G.bound * G.δ ^ T
  | 0, h, i => by
    rw [stateHorizonReturnZero, zero_sub, abs_neg, pow_zero, mul_one]
    exact (V h).2 i
  | T + 1, h, i => by
    rw [stateHorizonReturnSucc, hBell h i]
    unfold stateDiscountedReturn
    have hdiff :
        ((1 - G.δ) * G.stageReturn (stateAlong G s₀ h) i (σ h) +
          G.δ * ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
            stateHorizonReturn G s₀ σ (h ++ [y]) T i) -
        ((1 - G.δ) * G.stageReturn (stateAlong G s₀ h) i (σ h) +
          G.δ * ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y * (V (h ++ [y])).1 i) =
        G.δ * ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
          (stateHorizonReturn G s₀ σ (h ++ [y]) T i - (V (h ++ [y])).1 i) := by
      have hfactor :
          ((1 - G.δ) * G.stageReturn (stateAlong G s₀ h) i (σ h) +
            G.δ * ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
              stateHorizonReturn G s₀ σ (h ++ [y]) T i) -
          ((1 - G.δ) * G.stageReturn (stateAlong G s₀ h) i (σ h) +
            G.δ * ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y * (V (h ++ [y])).1 i) =
          G.δ * ((∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
              stateHorizonReturn G s₀ σ (h ++ [y]) T i) -
            (∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y * (V (h ++ [y])).1 i)) := by ring
      rw [hfactor, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun y _ => (mul_sub _ _ _).symm
    rw [hdiff, abs_mul, abs_of_nonneg (le_of_lt G.hδ0)]
    have hsum :
        |∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
            (stateHorizonReturn G s₀ σ (h ++ [y]) T i - (V (h ++ [y])).1 i)| ≤
          G.bound * G.δ ^ T := by
      calc |∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
              (stateHorizonReturn G s₀ σ (h ++ [y]) T i - (V (h ++ [y])).1 i)|
          ≤ ∑ y : Y, |(G.sigDist (stateAlong G s₀ h) (σ h)).w y *
              (stateHorizonReturn G s₀ σ (h ++ [y]) T i - (V (h ++ [y])).1 i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
              |stateHorizonReturn G s₀ σ (h ++ [y]) T i - (V (h ++ [y])).1 i| :=
            Finset.sum_congr rfl fun y _ => by
              rw [abs_mul, abs_of_nonneg ((G.sigDist (stateAlong G s₀ h) (σ h)).nonneg y)]
        _ ≤ ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y * (G.bound * G.δ ^ T) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left
                (absStateHorizonReturnSubValLe G s₀ σ V hBell T (h ++ [y]) i)
                ((G.sigDist (stateAlong G s₀ h) (σ h)).nonneg y)
        _ = (∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y) * (G.bound * G.δ ^ T) :=
            (Finset.sum_mul _ _ _).symm
        _ = G.bound * G.δ ^ T := by rw [(G.sigDist (stateAlong G s₀ h) (σ h)).sumEqOne, one_mul]
    calc G.δ * |∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
            (stateHorizonReturn G s₀ σ (h ++ [y]) T i - (V (h ++ [y])).1 i)|
        ≤ G.δ * (G.bound * G.δ ^ T) := mul_le_mul_of_nonneg_left hsum (le_of_lt G.hδ0)
      _ = G.bound * G.δ ^ (T + 1) := by rw [pow_succ]; ring

theorem statefulInfiniteReturnOfBellman {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (σ : StatefulStrategy G)
    (V : List Y → BoxVec n G.bound)
    (hBell : ∀ h i,
      (V h).1 i = stateDiscountedReturn G (stateAlong G s₀ h) (σ h) (fun y => V (h ++ [y])) i)
    (h : List Y) :
    StatefulInfiniteReturn G s₀ σ h (V h).1 := by
  intro i
  have hpow : Filter.Tendsto (fun T : ℕ => G.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1
  have hbound : Filter.Tendsto (fun T : ℕ => G.bound * G.δ ^ T) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hpow.const_mul G.bound
  have hzero : Filter.Tendsto (fun T : ℕ => |stateHorizonReturn G s₀ σ h T i - (V h).1 i|)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun T => absStateHorizonReturnSubValLe G s₀ σ V hBell T h i) hbound
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero)

theorem statefulBellmanOfInfiniteReturn {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (σ : StatefulStrategy G)
    (V : List Y → BoxVec n G.bound)
    (hInf : ∀ h, StatefulInfiniteReturn G s₀ σ h (V h).1) (h : List Y) (i : Fin n) :
    (V h).1 i = stateDiscountedReturn G (stateAlong G s₀ h) (σ h) (fun y => V (h ++ [y])) i := by
  have hshift : Filter.Tendsto (fun T : ℕ => stateHorizonReturn G s₀ σ h (T + 1) i)
      Filter.atTop (nhds ((V h).1 i)) :=
    (hInf h i).comp (Filter.tendsto_add_atTop_nat 1)
  have hsum : Filter.Tendsto
      (fun T : ℕ => ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
        stateHorizonReturn G s₀ σ (h ++ [y]) T i)
      Filter.atTop
      (nhds (∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y * (V (h ++ [y])).1 i)) :=
    tendsto_finsetSum Finset.univ fun y _ =>
      (hInf (h ++ [y]) i).const_mul ((G.sigDist (stateAlong G s₀ h) (σ h)).w y)
  have hrhs : Filter.Tendsto (fun T : ℕ => stateHorizonReturn G s₀ σ h (T + 1) i)
      Filter.atTop (nhds (stateDiscountedReturn G (stateAlong G s₀ h) (σ h) (fun y => V (h ++ [y])) i)) := by
    have hfun : (fun T : ℕ => stateHorizonReturn G s₀ σ h (T + 1) i) =
        (fun T : ℕ => (1 - G.δ) * G.stageReturn (stateAlong G s₀ h) i (σ h) +
          G.δ * ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ h)).w y *
            stateHorizonReturn G s₀ σ (h ++ [y]) T i) := funext fun T => stateHorizonReturnSucc G s₀ σ h T i
    rw [hfun]
    exact tendsto_const_nhds.add (hsum.const_mul G.δ)
  exact tendsto_nhds_unique hshift hrhs

/-- Stateful Public Perfect Equilibrium (unilateral IC at every public history). -/
def IsStatefulPublicPerfectEq {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (σ : StatefulStrategy G)
    (V : List Y → BoxVec n G.bound) : Prop :=
  (∀ h, StatefulInfiniteReturn G s₀ σ h (V h).1) ∧
  (∀ h, StateUnilateralIC G (stateAlong G s₀ h) (σ h) (fun y => V (h ++ [y])))

/-- Stateful one-period `k`-strong coalition Public Perfect Equilibrium. -/
def IsStatefulCoalitionPpe {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) (s₀ : S) (σ : StatefulStrategy G)
    (V : List Y → BoxVec n G.bound) : Prop :=
  IsStatefulPublicPerfectEq G s₀ σ V ∧
  (∀ h, StateCoalitionStrongIC G k (stateAlong G s₀ h) (σ h) (fun y => V (h ++ [y])))

theorem stateHorizonReturnLeOfUnilateralDev {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (σ σ' : StatefulStrategy G)
    (V : List Y → BoxVec n G.bound)
    (hPpe : IsStatefulPublicPerfectEq G s₀ σ V) (i : Fin n)
    (hdev : ∀ h j, j ≠ i → σ' h j = σ h j) :
    ∀ T h, stateHorizonReturn G s₀ σ' h T i ≤ (V h).1 i + G.bound * G.δ ^ T
  | 0, h => by
    rw [stateHorizonReturnZero, pow_zero, mul_one]
    have hneg := (abs_le.mp ((V h).2 i)).1
    linarith
  | T + 1, h => by
    rw [stateHorizonReturnSucc]
    have hupd : σ' h = Function.update (σ h) i (σ' h i) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hdev h j hji
    have hsum :
        ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ' h)).w y *
            stateHorizonReturn G s₀ σ' (h ++ [y]) T i ≤
          (∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ' h)).w y * (V (h ++ [y])).1 i) +
            G.bound * G.δ ^ T := by
      calc ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ' h)).w y *
              stateHorizonReturn G s₀ σ' (h ++ [y]) T i
          ≤ ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ' h)).w y *
              ((V (h ++ [y])).1 i + G.bound * G.δ ^ T) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left
                (stateHorizonReturnLeOfUnilateralDev G s₀ σ σ' V hPpe i hdev T (h ++ [y]))
                ((G.sigDist (stateAlong G s₀ h) (σ' h)).nonneg y)
        _ = (∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ' h)).w y * (V (h ++ [y])).1 i) +
              (∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ' h)).w y) * (G.bound * G.δ ^ T) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = (∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ' h)).w y * (V (h ++ [y])).1 i) +
              G.bound * G.δ ^ T := by
            rw [(G.sigDist (stateAlong G s₀ h) (σ' h)).sumEqOne, one_mul]
    have hIc : stateDiscountedReturn G (stateAlong G s₀ h) (σ' h) (fun y => V (h ++ [y])) i ≤ (V h).1 i := by
      rw [statefulBellmanOfInfiniteReturn G s₀ σ V hPpe.1 h i, hupd]
      exact hPpe.2 h i (σ' h i)
    have hmul :
        G.δ * ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ' h)).w y *
            stateHorizonReturn G s₀ σ' (h ++ [y]) T i ≤
          G.δ * ((∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ' h)).w y * (V (h ++ [y])).1 i) +
            G.bound * G.δ ^ T) :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt G.hδ0)
    have hev : stateDiscountedReturn G (stateAlong G s₀ h) (σ' h) (fun y => V (h ++ [y])) i =
        (1 - G.δ) * G.stageReturn (stateAlong G s₀ h) i (σ' h) +
          G.δ * ∑ y : Y, (G.sigDist (stateAlong G s₀ h) (σ' h)).w y * (V (h ++ [y])).1 i := rfl
    have hpow : G.δ * (G.bound * G.δ ^ T) = G.bound * G.δ ^ (T + 1) := by
      rw [pow_succ]; ring
    linarith

/-- Stateful One-Shot Deviation Principle against arbitrary history-dependent unilateral
deviations. -/
theorem statefulOneShotDeviationPrinciple {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (s₀ : S) (σ σ' : StatefulStrategy G)
    (V : List Y → BoxVec n G.bound)
    (hPpe : IsStatefulPublicPerfectEq G s₀ σ V) (i : Fin n)
    (hdev : ∀ h j, j ≠ i → σ' h j = σ h j)
    (h : List Y) (v' : Fin n → ℝ) (hInf' : StatefulInfiniteReturn G s₀ σ' h v') :
    v' i ≤ (V h).1 i := by
  have hpow : Filter.Tendsto (fun T : ℕ => G.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1
  have htail : Filter.Tendsto (fun T : ℕ => (V h).1 i + G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V h).1 i)) := by
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hpow.const_mul G.bound)
  exact le_of_tendsto_of_tendsto' (hInf' i) htail
    (fun T => stateHorizonReturnLeOfUnilateralDev G s₀ σ σ' V hPpe i hdev T h)

theorem statefulCoalitionPpeValuesSelfGenerating {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) (s₀ : S)
    (σ : StatefulStrategy G) (V : List Y → BoxVec n G.bound)
    (hCppe : IsStatefulCoalitionPpe G k s₀ σ V) :
    ∀ h : List Y, (stateAlong G s₀ h, V h) ∈ StateSelfGenSet G k := by
  let W : Set (S × BoxVec n G.bound) := { sv | ∃ h : List Y, stateAlong G s₀ h = sv.1 ∧ V h = sv.2 }
  have hW : W ⊆ stateApsOp G k W := by
    intro sv ⟨h, hS, hV⟩
    refine ⟨σ h, fun y => V (h ++ [y]), ?_, ?_, ?_, ?_⟩
    · intro y
      exact ⟨h ++ [y], by rw [stateAlongAppend, hS], rfl⟩
    · intro i
      rw [← hV, ← hS]
      exact statefulBellmanOfInfiniteReturn G s₀ σ V hCppe.1.1 h i
    · rw [← hS]
      exact hCppe.1.2 h
    · rw [← hS]
      exact hCppe.2 h
  intro h
  exact (stateSelfGenIffCoreGfp G k _).mpr
    (gfpGreatest (K := W) (fun _ hu => hW hu) _ ⟨h, rfl, rfl⟩)

/-! ## 3. Joint Viable Self-Generation Operator and Fixed-Point Equivalence -/

/-- Joint viable APS operator: requires `G.floor sv.1`, forward invariance in `W` on all
positive-probability public outcomes, unconstrained continuation equilibrium off-support in
`StateSelfGenSet G k`, Bellman consistency, and `k`-coalition incentive compatibility. -/
def viableApsOp {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+)
    (W : Set (S × BoxVec n G.bound)) : Set (S × BoxVec n G.bound) :=
  { sv | G.floor sv.1 ∧
    ∃ (α : ∀ i, A i) (w : Y → BoxVec n G.bound),
      (∀ y, 0 < (G.sigDist sv.1 α).w y → (G.step sv.1 y, w y) ∈ W) ∧
      (∀ y, (G.step sv.1 y, w y) ∈ StateSelfGenSet G k) ∧
      (∀ i, sv.2.1 i = stateDiscountedReturn G sv.1 α w i) ∧
      StateUnilateralIC G sv.1 α w ∧
      StateCoalitionStrongIC G k sv.1 α w }

theorem viableApsOpMono {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) : Monotone (viableApsOp G k) := by
  intro _ _ hsub _ ⟨hF, α, w, hOn, hAll, heq, hU, hC⟩
  exact ⟨hF, α, w, fun y hp => hsub (hOn y hp), hAll, heq, hU, hC⟩

def viableApsOrderHom {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) :
    Set (S × BoxVec n G.bound) →o Set (S × BoxVec n G.bound) where
  toFun := viableApsOp G k
  monotone' := viableApsOpMono G k

/-- Greatest jointly viable and `k`-coalition self-generating state-payoff set. -/
def ViableSelfGenSet {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) : Set (S × BoxVec n G.bound) :=
  OrderHom.gfp (viableApsOrderHom G k)

theorem viableSelfGenSetEqOp {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) :
    ViableSelfGenSet G k = viableApsOp G k (ViableSelfGenSet G k) :=
  (viableApsOrderHom G k).map_gfp.symm

theorem viableSelfGenIffCoreGfp {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) (sv : S × BoxVec n G.bound) :
    sv ∈ ViableSelfGenSet G k ↔ Gfp (fun W u => u ∈ viableApsOp G k W) sv :=
  Iff.rfl

/-- **Viable Self-Generation Fixed-Point Equivalence (`memViableSelfGenIffViableCoalitionPpe`,
P3 construction):** refines `Dao.Core.Kernel.Fixpoint.gfpFixed`: `(s₀, v₀) ∈ ViableSelfGenSet G k`
if and only if there exists a stateful one-period `k`-strong coalition Public Perfect Equilibrium
`(σ, V)` with `V [] = v₀` whose closed-loop support process stays inside `ViabilityKernel` for
`G.floor`. -/
@[pillar P3 construction, refines Dao.Core.Kernel.Fixpoint.gfpFixed]
theorem memViableSelfGenIffViableCoalitionPpe {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) (s₀ : S) (v₀ : BoxVec n G.bound) :
    (s₀, v₀) ∈ ViableSelfGenSet G k ↔
      ∃ (σ : StatefulStrategy G) (V : List Y → BoxVec n G.bound),
        V [] = v₀ ∧
        IsStatefulCoalitionPpe G k s₀ σ V ∧
        ViabilityKernel (closedLoopProcess G σ) (fun hs => G.floor hs.2) ([], s₀) := by
  constructor
  · intro hv₀
    let Wv := ViableSelfGenSet G k
    let Ws := StateSelfGenSet G k
    have hMonoV : MonotoneOp (fun W u => u ∈ viableApsOp G k W) :=
      fun _ _ hsub _ hu => viableApsOpMono G k (fun {_} hx => hsub _ hx) hu
    have hMonoS : MonotoneOp (fun W u => u ∈ stateApsOp G k W) :=
      fun _ _ hsub _ hu => stateApsOpMono G k (fun {_} hx => hsub _ hx) hu
    have hWvFixed : ∀ sv, sv ∈ Wv → sv ∈ viableApsOp G k Wv := fun sv h =>
      (gfpFixed hMonoV sv).mp ((viableSelfGenIffCoreGfp G k sv).mp h)
    have hWsFixed : ∀ sv, sv ∈ Ws → sv ∈ stateApsOp G k Ws := fun sv h =>
      (gfpFixed hMonoS sv).mp ((stateSelfGenIffCoreGfp G k sv).mp h)
    let Sv := { sv : S × BoxVec n G.bound // sv ∈ Wv }
    let Ss := { sv : S × BoxVec n G.bound // sv ∈ Ws }
    let actV : Sv → (∀ i, A i) := fun x => Classical.choose (hWvFixed x.1 x.2).2
    let contV : Sv → (Y → BoxVec n G.bound) :=
      fun x => Classical.choose (Classical.choose_spec (hWvFixed x.1 x.2).2)
    have hSpecV : ∀ x : Sv,
        G.floor x.1.1 ∧
        (∀ y, 0 < (G.sigDist x.1.1 (actV x)).w y → (G.step x.1.1 y, contV x y) ∈ Wv) ∧
        (∀ y, (G.step x.1.1 y, contV x y) ∈ Ws) ∧
        (∀ i, x.1.2.1 i = stateDiscountedReturn G x.1.1 (actV x) (contV x) i) ∧
        StateUnilateralIC G x.1.1 (actV x) (contV x) ∧
        StateCoalitionStrongIC G k x.1.1 (actV x) (contV x) :=
      fun x => ⟨(hWvFixed x.1 x.2).1,
        Classical.choose_spec (Classical.choose_spec (hWvFixed x.1 x.2).2)⟩
    let actS : Ss → (∀ i, A i) := fun x => Classical.choose (hWsFixed x.1 x.2)
    let contS : Ss → (Y → BoxVec n G.bound) :=
      fun x => Classical.choose (Classical.choose_spec (hWsFixed x.1 x.2))
    have hSpecS : ∀ x : Ss,
        (∀ y, (G.step x.1.1 y, contS x y) ∈ Ws) ∧
        (∀ i, x.1.2.1 i = stateDiscountedReturn G x.1.1 (actS x) (contS x) i) ∧
        StateUnilateralIC G x.1.1 (actS x) (contS x) ∧
        StateCoalitionStrongIC G k x.1.1 (actS x) (contS x) :=
      fun x => Classical.choose_spec (Classical.choose_spec (hWsFixed x.1 x.2))
    let stepMode : Sum Sv Ss → Y → Sum Sv Ss := fun m y =>
      match m with
      | Sum.inl x =>
        if hp : 0 < (G.sigDist x.1.1 (actV x)).w y then
          Sum.inl ⟨(G.step x.1.1 y, contV x y), (hSpecV x).2.1 y hp⟩
        else
          Sum.inr ⟨(G.step x.1.1 y, contV x y), (hSpecV x).2.2.1 y⟩
      | Sum.inr x =>
        Sum.inr ⟨(G.step x.1.1 y, contS x y), (hSpecS x).1 y⟩
    let modeAt : List Y → Sum Sv Ss := fun h => h.foldl stepMode (Sum.inl ⟨(s₀, v₀), hv₀⟩)
    let stateOf : Sum Sv Ss → S := fun m => match m with | Sum.inl x => x.1.1 | Sum.inr x => x.1.1
    let valOf : Sum Sv Ss → BoxVec n G.bound :=
      fun m => match m with | Sum.inl x => x.1.2 | Sum.inr x => x.1.2
    let actOf : Sum Sv Ss → (∀ i, A i) :=
      fun m => match m with | Sum.inl x => actV x | Sum.inr x => actS x
    let contOf : Sum Sv Ss → (Y → BoxVec n G.bound) :=
      fun m => match m with | Sum.inl x => contV x | Sum.inr x => contS x
    let σ : StatefulStrategy G := fun h => actOf (modeAt h)
    let V : List Y → BoxVec n G.bound := fun h => valOf (modeAt h)
    have hModeAppend : ∀ h y, modeAt (h ++ [y]) = stepMode (modeAt h) y := by
      intro h y
      show (h ++ [y]).foldl stepMode (Sum.inl ⟨(s₀, v₀), hv₀⟩) = stepMode (modeAt h) y
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hStateStep : ∀ m y, stateOf (stepMode m y) = G.step (stateOf m) y := by
      intro m y
      cases m with
      | inl x =>
        dsimp only [stepMode, stateOf]
        split_ifs <;> rfl
      | inr x => rfl
    have hValStep : ∀ m y, valOf (stepMode m y) = contOf m y := by
      intro m y
      cases m with
      | inl x =>
        dsimp only [stepMode, valOf, contOf]
        split_ifs <;> rfl
      | inr x => rfl
    have hStateEq : ∀ h, stateOf (modeAt h) = stateAlong G s₀ h := by
      intro h
      induction h using List.reverseRecOn with
      | nil => rfl
      | append_singleton h' y ih =>
        rw [hModeAppend, hStateStep, ih, stateAlongAppend]
    have hVNext : ∀ h y, V (h ++ [y]) = contOf (modeAt h) y := by
      intro h y
      show valOf (modeAt (h ++ [y])) = contOf (modeAt h) y
      rw [hModeAppend, hValStep]
    have hBell : ∀ h i,
        (V h).1 i = stateDiscountedReturn G (stateAlong G s₀ h) (σ h) (fun y => V (h ++ [y])) i := by
      intro h i
      have hfun : (fun y => V (h ++ [y])) = contOf (modeAt h) := funext (hVNext h)
      rw [hfun, ← hStateEq h]
      cases hm : modeAt h with
      | inl x =>
        dsimp only [V, σ, stateOf, valOf, actOf, contOf]
        rw [hm]
        exact (hSpecV x).2.2.2.1 i
      | inr x =>
        dsimp only [V, σ, stateOf, valOf, actOf, contOf]
        rw [hm]
        exact (hSpecS x).2.1 i
    have hCppe : IsStatefulCoalitionPpe G k s₀ σ V := by
      refine ⟨⟨fun h => statefulInfiniteReturnOfBellman G s₀ σ V hBell h, fun h => ?_⟩, fun h => ?_⟩
      · have hfun : (fun y => V (h ++ [y])) = contOf (modeAt h) := funext (hVNext h)
        rw [hfun, ← hStateEq h]
        cases hm : modeAt h with
        | inl x =>
          dsimp only [σ, stateOf, actOf, contOf]
          rw [hm]
          exact (hSpecV x).2.2.2.2.1
        | inr x =>
          dsimp only [σ, stateOf, actOf, contOf]
          rw [hm]
          exact (hSpecS x).2.2.1
      · have hfun : (fun y => V (h ++ [y])) = contOf (modeAt h) := funext (hVNext h)
        rw [hfun, ← hStateEq h]
        cases hm : modeAt h with
        | inl x =>
          dsimp only [σ, stateOf, actOf, contOf]
          rw [hm]
          exact (hSpecV x).2.2.2.2.2
        | inr x =>
          dsimp only [σ, stateOf, actOf, contOf]
          rw [hm]
          exact (hSpecS x).2.2.2
    have hViab : ViabilityKernel (closedLoopProcess G σ) (fun hs => G.floor hs.2) ([], s₀) := by
      let K : (List Y × S) → Prop := fun hs => ∃ x : Sv, modeAt hs.1 = Sum.inl x ∧ x.1.1 = hs.2
      have hCert : ViabilityCert (closedLoopProcess G σ) (fun hs => G.floor hs.2) K :=
        { within := fun hs ⟨x, _, hxS⟩ => hxS ▸ (hSpecV x).1
          closed := fun hs y hs' hStep ⟨x, hxM, hxS⟩ => by
            rcases hStep with ⟨hPos, rfl⟩
            have hAct : σ hs.1 = actV x := by
              show actOf (modeAt hs.1) = actV x
              rw [hxM]
            have hPosX : 0 < (G.sigDist x.1.1 (actV x)).w y := by
              rw [hxS, ← hAct]
              exact hPos
            refine ⟨⟨(G.step x.1.1 y, contV x y), (hSpecV x).2.1 y hPosX⟩, ?_, ?_⟩
            · dsimp only
              rw [hModeAppend, hxM]
              dsimp only [stepMode]
              rw [dif_pos hPosX]
            · simp [hxS] }
      exact hCert.kernel ⟨⟨(s₀, v₀), hv₀⟩, rfl, rfl⟩
    exact ⟨σ, V, rfl, hCppe, hViab⟩
  · rintro ⟨σ, V, hV0, hCppe, hViab⟩
    have hAllState := statefulCoalitionPpeValuesSelfGenerating G k s₀ σ V hCppe
    let W : Set (S × BoxVec n G.bound) :=
      { sv | ∃ h : List Y, Reach (closedLoopProcess G σ) ([], s₀) (h, sv.1) ∧ V h = sv.2 }
    have hW : W ⊆ viableApsOp G k W := by
      intro sv ⟨h, hReach, hVh⟩
      have hState : sv.1 = stateAlong G s₀ h := reachClosedLoopStateEq G σ s₀ hReach
      have hFl : G.floor sv.1 := hViab (h, sv.1) hReach
      refine ⟨hFl, σ h, fun y => V (h ++ [y]), ?_, ?_, ?_, ?_, ?_⟩
      · intro y hPos
        have hStep : (closedLoopProcess G σ).step (h, sv.1) y (h ++ [y], G.step sv.1 y) := ⟨hPos, rfl⟩
        exact ⟨h ++ [y], Reach.trans hReach (Reach.ofStep hStep), rfl⟩
      · intro y
        have hS := hAllState (h ++ [y])
        rw [stateAlongAppend, ← hState] at hS
        exact hS
      · intro i
        rw [← hVh, hState]
        exact statefulBellmanOfInfiniteReturn G s₀ σ V hCppe.1.1 h i
      · rw [hState]
        exact hCppe.1.2 h
      · rw [hState]
        exact hCppe.2 h
    exact (viableSelfGenIffCoreGfp G k (s₀, v₀)).mpr
      (gfpGreatest (K := W) (fun _ hu => hW hu) (s₀, v₀) ⟨[], Reach.refl _ _, hV0⟩)

/-- **Factor-Inclusion Bridge (`viableSelfGenSubStateSelfGenAndCanKeep`):**
every jointly viable equilibrium state-payoff pair lies inside the unconstrained stateful
equilibrium set `StateSelfGenSet G k` AND guarantees open-loop controlled `CanKeep (stateTriple G) s₀`. -/
theorem viableSelfGenSubStateSelfGenAndCanKeep {n : ℕ} {S : Type} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : ViablePublicSystem n S A Y) (k : ℕ+) (s₀ : S) (v₀ : BoxVec n G.bound)
    (hMem : (s₀, v₀) ∈ ViableSelfGenSet G k) :
    (s₀, v₀) ∈ StateSelfGenSet G k ∧ CanKeep (stateTriple G) s₀ := by
  obtain ⟨σ, V, hV0, hCppe, _⟩ := (memViableSelfGenIffViableCoalitionPpe G k s₀ v₀).mp hMem
  have hInState : (s₀, v₀) ∈ StateSelfGenSet G k := by
    have h0 := statefulCoalitionPpeValuesSelfGenerating G k s₀ σ V hCppe []
    rwa [stateAlongNil, hV0] at h0
  have hCanKeep : CanKeep (stateTriple G) s₀ := by
    let K : S → Prop := fun s => ∃ v : BoxVec n G.bound, (s, v) ∈ ViableSelfGenSet G k
    have hKPost : ∀ s, K s → chooseOp (stateTriple G) K s := by
      intro s ⟨v, hv⟩
      have hUnf : (s, v) ∈ viableApsOp G k (ViableSelfGenSet G k) := by
        rwa [← viableSelfGenSetEqOp G k]
      rcases hUnf with ⟨hFl, α, w, hOn, _, _, _, _⟩
      obtain ⟨y₀, hy₀⟩ := existsPosWeight (G.sigDist s α)
      refine ⟨α, fun r hr => ?_⟩
      have hEq : s = r := hr
      subst hEq
      refine ⟨hFl, ⟨G.step s y₀, y₀, hy₀, rfl⟩, fun s' ⟨y, hyPos, hEq'⟩ => ?_⟩
      subst hEq'
      exact ⟨w y, hOn y hyPos⟩
    exact (canKeepIff (stateTriple G) s₀).mpr ⟨K, ⟨v₀, hMem⟩, hKPost⟩
  exact ⟨hInState, hCanKeep⟩

/-- Embedding any stateless `PublicSystem` into `ViablePublicSystem` over `PUnit` with trivial
floor `True`. -/
def ofPublicSystem {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) : ViablePublicSystem n PUnit A Y where
  δ := G.δ
  hδ0 := G.hδ0
  hδ1 := G.hδ1
  bound := G.bound
  hbound := G.hbound
  stageReturn _ := G.stageReturn
  hstageBound _ := G.hstageBound
  sigDist _ := G.sigDist
  step _ _ := PUnit.unit
  floor _ := True

/-- **Stateless Embedding Equivalence (`statelessEquivSelfGenSet`):**
on `ofPublicSystem G`, `ViableSelfGenSet` reduces identically to `GameEquilibrium.SelfGenSet`. -/
theorem statelessEquivSelfGenSet {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (v₀ : BoxVec n G.bound) :
    (PUnit.unit, v₀) ∈ ViableSelfGenSet (ofPublicSystem G) k ↔ v₀ ∈ SelfGenSet G k := by
  have h1 := memViableSelfGenIffViableCoalitionPpe (ofPublicSystem G) k PUnit.unit v₀
  have h2 := memSelfGenIffPpe G k v₀
  exact h1.trans
    ⟨fun ⟨σ, V, h0, hCppe, _⟩ => h2.mpr ⟨σ, V, h0, hCppe⟩,
     fun h => let ⟨σ, V, h0, hCppe⟩ := h2.mp h; ⟨σ, V, h0, hCppe, fun _ _ => trivial⟩⟩

/-! ## 4. Non-Vacuous 4-Way Sharpness Witnesses -/

private def boolPairAct (b₀ b₁ : Bool) : Fin 2 → Bool :=
  fun i => if i.1 = 0 then b₀ else b₁

/-- Concrete 2-player stateful commons system parameterized by patience `δ ∈ (0, 1)`.
At viable state `s = true`: `(true, true)` keeps `s' = true` with stage return `(2, 2)`;
any other profile transitions to absorbing collapsed state `false` (`stageReturn = 0`) with
one-shot defection payoff `(3, 0)`, `(0, 3)`, or `(1, 1)`. -/
noncomputable def commonsGame (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    ViablePublicSystem 2 Bool (fun _ => Bool) Bool where
  δ := δ
  hδ0 := h0
  hδ1 := h1
  bound := 3
  hbound := by norm_num
  stageReturn s i α :=
    if s then
      match α 0, α 1 with
      | true, true => 2
      | false, true => if i = 0 then 3 else 0
      | true, false => if i = 0 then 0 else 3
      | false, false => 1
    else 0
  hstageBound s i α := by
    cases s
    · norm_num
    · cases α 0 <;> cases α 1 <;> fin_cases i <;> simp <;> norm_num
  sigDist s α :=
    if s && α 0 && α 1 then diracDist true else diracDist false
  step s y := s && y
  floor s := s = true

/-- Concrete 2-player coalition-temptation system (`δ = 1/2`):
at `s = true`, `(true, true)` keeps `s' = true` with `(1, 1)`; unilateral defections yield `(0, 0)`
and collapse to `false`; joint coalition defection `(false, false)` yields `(3, 3)` and collapses
to `false`. -/
noncomputable def coalitionGame : ViablePublicSystem 2 Bool (fun _ => Bool) Bool where
  δ := 1 / 2
  hδ0 := by norm_num
  hδ1 := by norm_num
  bound := 3
  hbound := by norm_num
  stageReturn s i α :=
    if s then
      match α 0, α 1 with
      | true, true => 1
      | false, false => 3
      | _, _ => 0
    else 0
  hstageBound s i α := by
    cases s
    · norm_num
    · cases α 0 <;> cases α 1 <;> norm_num
  sigDist s α :=
    if s && α 0 && α 1 then diracDist true else diracDist false
  step s y := s && y
  floor s := s = true

private def mkBox2 (x : ℝ) (hx : |x| ≤ 3) : BoxVec 2 3 :=
  ⟨fun _ => x, fun _ => hx⟩

private theorem sumDiracBool {f : Bool → ℝ} (b : Bool) :
    ∑ y : Bool, (diracDist b).w y * f y = f b := by
  cases b <;> simp [diracDist]

private theorem stateDiscountedReturnDirac {G : ViablePublicSystem 2 Bool (fun _ => Bool) Bool}
    {s : Bool} {α : Fin 2 → Bool} {b : Bool} {w : Bool → BoxVec 2 G.bound} {i : Fin 2}
    (hSig : G.sigDist s α = diracDist b) :
    stateDiscountedReturn G s α w i = (1 - G.δ) * G.stageReturn s i α + G.δ * (w b).1 i := by
  unfold stateDiscountedReturn
  rw [hSig, sumDiracBool]

private theorem falseStateUniqueValue {G : ViablePublicSystem 2 Bool (fun _ => Bool) Bool}
    (hStageFalse : ∀ i α, G.stageReturn false i α = 0)
    (hSigFalse : ∀ α, G.sigDist false α = diracDist false)
    (hStepFalse : ∀ y, G.step false y = false)
    {k : ℕ+} {v : BoxVec 2 G.bound}
    (hMem : (false, v) ∈ StateSelfGenSet G k) :
    ∀ i : Fin 2, v.1 i = 0 := by
  have hBoundPow : ∀ m : ℕ, ∀ u : BoxVec 2 G.bound, (false, u) ∈ StateSelfGenSet G k →
      ∀ i : Fin 2, |u.1 i| ≤ G.δ ^ m * G.bound := by
    intro m
    induction m with
    | zero =>
      intro u _ i
      simpa using u.2 i
    | succ m ih =>
      intro u hu i
      have hUnf : (false, u) ∈ stateApsOp G k (StateSelfGenSet G k) := by
        rwa [← stateSelfGenSetEqOp G k]
      rcases hUnf with ⟨α, w, hw, heq, _, _⟩
      have hwFalse : (false, w false) ∈ StateSelfGenSet G k := by
        have := hw false
        rwa [hStepFalse] at this
      have hEqU : u.1 i = G.δ * (w false).1 i := by
        have h1 := heq i
        rw [stateDiscountedReturnDirac (hSigFalse α), hStageFalse i α] at h1
        linarith
      rw [hEqU, abs_mul, abs_of_nonneg (le_of_lt G.hδ0)]
      calc G.δ * |(w false).1 i|
          ≤ G.δ * (G.δ ^ m * G.bound) := mul_le_mul_of_nonneg_left (ih (w false) hwFalse i) (le_of_lt G.hδ0)
        _ = G.δ ^ (m + 1) * G.bound := by rw [pow_succ]; ring
  intro i
  by_contra hNe
  have hPos : 0 < |v.1 i| := abs_pos.mpr hNe
  have hTend : Filter.Tendsto (fun m : ℕ => G.δ ^ m * G.bound) Filter.atTop (nhds 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1).mul_const G.bound
  have hLe : |v.1 i| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hTend (fun m => hBoundPow m v hMem i)
  linarith

private theorem viableOnTrueForcesTrueTrueAndConstVal
    {G : ViablePublicSystem 2 Bool (fun _ => Bool) Bool}
    (c : ℝ)
    (hStageTT : ∀ i α, α 0 = true → α 1 = true → G.stageReturn true i α = c)
    (hSigTrue : ∀ α, G.sigDist true α = if α 0 && α 1 then diracDist true else diracDist false)
    (hStepTrue : ∀ y, G.step true y = y)
    (hFloor : ∀ s, G.floor s ↔ s = true)
    {k : ℕ+} {v : BoxVec 2 G.bound}
    (hMem : (true, v) ∈ ViableSelfGenSet G k) :
    ∀ i : Fin 2, v.1 i = c := by
  have hDiffPow : ∀ m : ℕ, ∀ u : BoxVec 2 G.bound, (true, u) ∈ ViableSelfGenSet G k →
      ∀ i : Fin 2, |u.1 i - c| ≤ G.δ ^ m * (G.bound + |c|) := by
    intro m
    induction m with
    | zero =>
      intro u _ i
      rw [pow_zero, one_mul]
      have h1 : |u.1 i - c| ≤ |u.1 i| + |c| := abs_sub _ _
      linarith [u.2 i]
    | succ m ih =>
      intro u hu i
      have hUnf : (true, u) ∈ viableApsOp G k (ViableSelfGenSet G k) := by
        rwa [← viableSelfGenSetEqOp G k]
      rcases hUnf with ⟨_, α, w, hOn, _, heq, _, _⟩
      have hBoth : α 0 = true ∧ α 1 = true := by
        by_contra hNot
        have hF : (α 0 && α 1) = false := by
          cases h0' : α 0 <;> cases h1' : α 1 <;> simp_all
        have hPosF : 0 < (G.sigDist true α).w false := by
          rw [hSigTrue α, hF]; simp [diracDist]
        have hMemF := hOn false hPosF
        rw [hStepTrue] at hMemF
        have hUnfF : (false, w false) ∈ viableApsOp G k (ViableSelfGenSet G k) := by
          rwa [← viableSelfGenSetEqOp G k]
        exact Bool.noConfusion ((hFloor false).mp hUnfF.1)
      have hSigTT : G.sigDist true α = diracDist true := by
        rw [hSigTrue α, hBoth.1, hBoth.2]; rfl
      have hPosT : 0 < (G.sigDist true α).w true := by
        rw [hSigTT]; simp [diracDist]
      have hwTrue : (true, w true) ∈ ViableSelfGenSet G k := by
        have := hOn true hPosT
        rwa [hStepTrue] at this
      have hEqU : u.1 i = (1 - G.δ) * c + G.δ * (w true).1 i := by
        have h1 := heq i
        rw [stateDiscountedReturnDirac hSigTT, hStageTT i α hBoth.1 hBoth.2] at h1
        exact h1
      have hSub : u.1 i - c = G.δ * ((w true).1 i - c) := by linarith
      rw [hSub, abs_mul, abs_of_nonneg (le_of_lt G.hδ0)]
      calc G.δ * |(w true).1 i - c|
          ≤ G.δ * (G.δ ^ m * (G.bound + |c|)) :=
            mul_le_mul_of_nonneg_left (ih (w true) hwTrue i) (le_of_lt G.hδ0)
        _ = G.δ ^ (m + 1) * (G.bound + |c|) := by rw [pow_succ]; ring
  intro i
  by_contra hNe
  have hPos : 0 < |v.1 i - c| := abs_pos.mpr (sub_ne_zero.mpr hNe)
  have hTend : Filter.Tendsto (fun m : ℕ => G.δ ^ m * (G.bound + |c|)) Filter.atTop (nhds 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1).mul_const (G.bound + |c|)
  have hLe : |v.1 i - c| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hTend (fun m => hDiffPow m v hMem i)
  linarith

private theorem zeroMemStateSelfGenOfFalse {G : ViablePublicSystem 2 Bool (fun _ => Bool) Bool}
    (hStageFalse : ∀ i α, G.stageReturn false i α = 0)
    (hSigFalse : ∀ α, G.sigDist false α = diracDist false)
    (hStepFalse : ∀ y, G.step false y = false)
    (k : ℕ+) :
    (false, ⟨fun _ => 0, fun _ => by simpa using G.hbound⟩) ∈ StateSelfGenSet G k := by
  let z : BoxVec 2 G.bound := ⟨fun _ => 0, fun _ => by simpa using G.hbound⟩
  let W : Set (Bool × BoxVec 2 G.bound) := {(false, z)}
  have hW : W ⊆ stateApsOp G k W := by
    intro sv hsv
    rcases hsv with rfl
    refine ⟨boolPairAct false false, fun _ => z, ?_, ?_, ?_, ?_⟩
    · intro y
      show (G.step false y, z) ∈ W
      rw [hStepFalse y]; rfl
    · intro i
      rw [stateDiscountedReturnDirac (hSigFalse _), hStageFalse]
      simp [z]
    · intro i a'
      rw [stateDiscountedReturnDirac (hSigFalse _), stateDiscountedReturnDirac (hSigFalse _),
          hStageFalse, hStageFalse]
    · intro C h1 _ α' _ hStrict
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
      have hLt := hStrict i hi
      rw [stateDiscountedReturnDirac (hSigFalse _), stateDiscountedReturnDirac (hSigFalse _),
          hStageFalse, hStageFalse] at hLt
      simp [z] at hLt
  exact (stateSelfGenIffCoreGfp G k _).mpr
    (gfpGreatest (K := W) (fun _ hu => hW hu) _ rfl)

/-- **Four-Way Concrete Sharpness (`viablePublicGameSharpness`):**
strictly separates unconstrained coalition equilibria, open-loop `CanKeep` trajectories,
unilateral viable equilibria, and jointly viable coalition equilibria:
1. `coalitionGame` (`k = 2`): `(true, (3/2, 3/2)) ∈ StateSelfGenSet coalitionGame 2` (unconstrained
   coalition PPE that collapses `s = true → false`), yet `ViableSelfGenSet coalitionGame 2` is
   empty at `s = true`.
2. `commonsGame (1/4)` (`k = 1`): `CanKeep (stateTriple _) true` holds AND
   `(true, (3/4, 3/4)) ∈ StateSelfGenSet _ 1`, yet `ViableSelfGenSet _ 1` is empty at `s = true`.
3. `coalitionGame` (`k = 1` vs `k = 2`): `(true, (1, 1)) ∈ ViableSelfGenSet coalitionGame 1`,
   yet `ViableSelfGenSet coalitionGame 2` is empty at `s = true`.
4. `commonsGame (1/2)` (`k = 2`): `(true, (2, 2)) ∈ ViableSelfGenSet (commonsGame (1/2)) 2`
   (simultaneously viable and `k = 2` coalition-IC). -/
theorem viablePublicGameSharpness :
    let Glow := commonsGame (1 / 4) (by norm_num) (by norm_num)
    let Ghigh := commonsGame (1 / 2) (by norm_num) (by norm_num)
    let v32 : BoxVec 2 coalitionGame.bound := mkBox2 (3 / 2) (by norm_num)
    let v34 : BoxVec 2 Glow.bound := mkBox2 (3 / 4) (by norm_num)
    let v1 : BoxVec 2 coalitionGame.bound := mkBox2 1 (by norm_num)
    let v2 : BoxVec 2 Ghigh.bound := mkBox2 2 (by norm_num)
    -- (1) Unconstrained k=2 coalition PPE violates floor (no viable k=2 PPE exists)
    ((true, v32) ∈ StateSelfGenSet coalitionGame 2 ∧
      ∀ v, (true, v) ∉ ViableSelfGenSet coalitionGame 2) ∧
    -- (2) Open-loop CanKeep + unconstrained k=1 PPE, yet no viable k=1 PPE exists
    (CanKeep (stateTriple Glow) true ∧
      (true, v34) ∈ StateSelfGenSet Glow 1 ∧
      ∀ v, (true, v) ∉ ViableSelfGenSet Glow 1) ∧
    -- (3) Viable unilateral (k=1) PPE exists, yet no viable k=2 coalition PPE exists
    ((true, v1) ∈ ViableSelfGenSet coalitionGame 1 ∧
      ∀ v, (true, v) ∉ ViableSelfGenSet coalitionGame 2) ∧
    -- (4) Jointly viable + k=2 coalition PPE exists at δ = 1/2
    ((true, v2) ∈ ViableSelfGenSet Ghigh 2) := by
  intro Glow Ghigh v32 v34 v1 v2
  let zCoal : BoxVec 2 coalitionGame.bound := ⟨fun _ => 0, fun _ => by change |(0 : ℝ)| ≤ 3; norm_num⟩
  let zLow : BoxVec 2 Glow.bound := ⟨fun _ => 0, fun _ => by change |(0 : ℝ)| ≤ 3; norm_num⟩
  let zHigh : BoxVec 2 Ghigh.bound := ⟨fun _ => 0, fun _ => by change |(0 : ℝ)| ≤ 3; norm_num⟩
  have hZCoal1 : (false, zCoal) ∈ StateSelfGenSet coalitionGame 1 :=
    zeroMemStateSelfGenOfFalse (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 1
  have hZCoal2 : (false, zCoal) ∈ StateSelfGenSet coalitionGame 2 :=
    zeroMemStateSelfGenOfFalse (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 2
  have hZLow1 : (false, zLow) ∈ StateSelfGenSet Glow 1 :=
    zeroMemStateSelfGenOfFalse (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 1
  have hZHigh2 : (false, zHigh) ∈ StateSelfGenSet Ghigh 2 :=
    zeroMemStateSelfGenOfFalse (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 2
  have hCoalNo2 : ∀ v, (true, v) ∉ ViableSelfGenSet coalitionGame 2 := by
    intro v hv
    have hvEq : ∀ i : Fin 2, v.1 i = 1 :=
      viableOnTrueForcesTrueTrueAndConstVal 1
        (fun i α h0 h1 => by simp [coalitionGame, h0, h1])
        (fun α => by simp [coalitionGame])
        (fun y => by simp [coalitionGame])
        (fun _ => Iff.rfl) hv
    have hUnf : (true, v) ∈ viableApsOp coalitionGame 2 (ViableSelfGenSet coalitionGame 2) := by
      rwa [← viableSelfGenSetEqOp coalitionGame 2]
    rcases hUnf with ⟨_, α, w, _, hAll, heq, _, hC⟩
    have hwFalse : ∀ i : Fin 2, (w false).1 i = 0 :=
      falseStateUniqueValue (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (hAll false)
    have hDev : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        stateDiscountedReturn coalitionGame true α w i <
          stateDiscountedReturn coalitionGame true (boolPairAct false false) w i := by
      intro i _
      have hCurr : stateDiscountedReturn coalitionGame true α w i = 1 := by
        rw [← heq i, hvEq i]
      have hSig : coalitionGame.sigDist true (boolPairAct false false) = diracDist false := by
        simp [coalitionGame, boolPairAct]
      have hSt : coalitionGame.stageReturn true i (boolPairAct false false) = 3 := by
        simp [coalitionGame, boolPairAct]
      have hNew : stateDiscountedReturn coalitionGame true (boolPairAct false false) w i = 3 / 2 := by
        rw [stateDiscountedReturnDirac hSig, hSt, hwFalse i]
        change (1 - (1 / 2 : ℝ)) * 3 + (1 / 2 : ℝ) * 0 = 3 / 2
        norm_num
      linarith
    exact hC Finset.univ (by decide) (by decide) (boolPairAct false false)
      (fun j hj => (hj (Finset.mem_univ j)).elim) hDev
  -- (1) (true, v32) ∈ StateSelfGenSet coalitionGame 2
  have hCoalState2 : (true, v32) ∈ StateSelfGenSet coalitionGame 2 := by
    let W : Set (Bool × BoxVec 2 coalitionGame.bound) := {(true, v32), (false, zCoal)}
    have hW : W ⊆ stateApsOp coalitionGame 2 W := by
      intro sv hsv
      rcases hsv with rfl | rfl
      · let w : Bool → BoxVec 2 coalitionGame.bound := fun y => if y then v32 else zCoal
        have hSigFF : coalitionGame.sigDist true (boolPairAct false false) = diracDist false := by
          simp [coalitionGame, boolPairAct]
        have hStFF : ∀ i : Fin 2, coalitionGame.stageReturn true i (boolPairAct false false) = 3 := fun _ => by
          simp [coalitionGame, boolPairAct]
        have hValFF : ∀ i : Fin 2, stateDiscountedReturn coalitionGame true (boolPairAct false false) w i = 3 / 2 := fun i => by
          rw [stateDiscountedReturnDirac hSigFF, hStFF i]
          show (1 - (1 / 2 : ℝ)) * 3 + (1 / 2 : ℝ) * 0 = 3 / 2
          norm_num
        have hAnyLe : ∀ (α' : Fin 2 → Bool) (i : Fin 2),
            stateDiscountedReturn coalitionGame true α' w i ≤ 3 / 2 := by
          intro α' i
          cases h0 : α' 0 <;> cases h1' : α' 1
          · have hSig : coalitionGame.sigDist true α' = diracDist false := by simp [coalitionGame, h0]
            have hSt : coalitionGame.stageReturn true i α' = 3 := by simp [coalitionGame, h0, h1']
            rw [stateDiscountedReturnDirac hSig, hSt]; show (1 - (1 / 2 : ℝ)) * 3 + (1 / 2 : ℝ) * 0 ≤ 3 / 2; norm_num
          · have hSig : coalitionGame.sigDist true α' = diracDist false := by simp [coalitionGame, h0]
            have hSt : coalitionGame.stageReturn true i α' = 0 := by simp [coalitionGame, h0, h1']
            rw [stateDiscountedReturnDirac hSig, hSt]; show (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 0 ≤ 3 / 2; norm_num
          · have hSig : coalitionGame.sigDist true α' = diracDist false := by simp [coalitionGame, h0, h1']
            have hSt : coalitionGame.stageReturn true i α' = 0 := by simp [coalitionGame, h0, h1']
            rw [stateDiscountedReturnDirac hSig, hSt]; show (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 0 ≤ 3 / 2; norm_num
          · have hSig : coalitionGame.sigDist true α' = diracDist true := by simp [coalitionGame, h0, h1']
            have hSt : coalitionGame.stageReturn true i α' = 1 := by simp [coalitionGame, h0, h1']
            rw [stateDiscountedReturnDirac hSig, hSt]; show (1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * (3 / 2) ≤ 3 / 2; norm_num
        refine ⟨boolPairAct false false, w, ?_, fun i => (hValFF i).symm, ?_, ?_⟩
        · intro y; cases y; exact Or.inr rfl; exact Or.inl rfl
        · intro i a'; rw [hValFF i]; exact hAnyLe _ i
        · intro C h1 _ α' _ hStrict
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
          have hLt := hStrict i hi
          rw [hValFF i] at hLt
          linarith [hAnyLe α' i]
      · refine ⟨boolPairAct false false, fun _ => zCoal, fun _ => Or.inr rfl, ?_, ?_, ?_⟩
        · intro i; rw [stateDiscountedReturnDirac (show coalitionGame.sigDist false _ = diracDist false from rfl)]; simp [coalitionGame, zCoal]
        · intro i a'; rw [stateDiscountedReturnDirac (show coalitionGame.sigDist false _ = diracDist false from rfl), stateDiscountedReturnDirac (show coalitionGame.sigDist false _ = diracDist false from rfl)]; simp [coalitionGame, zCoal]
        · intro C h1 _ α' _ hStrict
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
          have hLt := hStrict i hi
          rw [stateDiscountedReturnDirac (show coalitionGame.sigDist false _ = diracDist false from rfl), stateDiscountedReturnDirac (show coalitionGame.sigDist false _ = diracDist false from rfl)] at hLt
          simp [coalitionGame, zCoal] at hLt
    exact (stateSelfGenIffCoreGfp coalitionGame 2 _).mpr
      (gfpGreatest (K := W) (fun _ hu => hW hu) _ (Or.inl rfl))
  -- (2) Glow: CanKeep true, (true, v34) ∈ StateSelfGenSet Glow 1, ViableSelfGenSet Glow 1 empty at true
  have hLowCanKeep : CanKeep (stateTriple Glow) true := by
    let K : Bool → Prop := fun s => s = true
    have hPost : ∀ s, K s → chooseOp (stateTriple Glow) K s := by
      intro s hs; subst hs
      refine ⟨boolPairAct true true, fun r hr => ?_⟩
      have hEq : true = r := hr
      subst hEq
      refine ⟨rfl, ⟨true, true, by simp [Glow, commonsGame, boolPairAct, diracDist], rfl⟩, ?_⟩
      rintro s' ⟨y, hyPos, hEq'⟩
      have hs' : s' = y := hEq'
      subst hs'
      cases s'
      · simp [Glow, commonsGame, boolPairAct, diracDist] at hyPos
      · rfl
    exact (canKeepIff (stateTriple Glow) true).mpr ⟨K, rfl, hPost⟩
  have hLowState1 : (true, v34) ∈ StateSelfGenSet Glow 1 := by
    let W : Set (Bool × BoxVec 2 Glow.bound) := {(true, v34), (false, zLow)}
    have hW : W ⊆ stateApsOp Glow 1 W := by
      intro sv hsv
      rcases hsv with rfl | rfl
      · let w : Bool → BoxVec 2 Glow.bound := fun y => if y then v34 else zLow
        have hSigFF : Glow.sigDist true (boolPairAct false false) = diracDist false := by
          simp [Glow, commonsGame, boolPairAct]
        have hStFF : ∀ i : Fin 2, Glow.stageReturn true i (boolPairAct false false) = 1 := fun _ => by
          simp [Glow, commonsGame, boolPairAct]
        have hValFF : ∀ i : Fin 2, stateDiscountedReturn Glow true (boolPairAct false false) w i = 3 / 4 := fun i => by
          rw [stateDiscountedReturnDirac hSigFF, hStFF i]
          show (1 - (1 / 4 : ℝ)) * 1 + (1 / 4 : ℝ) * 0 = 3 / 4
          norm_num
        have hU : StateUnilateralIC Glow true (boolPairAct false false) w := by
          intro i a'
          rw [hValFF i]
          fin_cases i <;> cases a'
          · exact le_of_eq (hValFF 0)
          · change stateDiscountedReturn Glow true (Function.update (boolPairAct false false) 0 true) w 0 ≤ 3 / 4
            have hS1 : Glow.sigDist true (Function.update (boolPairAct false false) 0 true) = diracDist false := by
              simp [Glow, commonsGame, boolPairAct]
            have hR1 : Glow.stageReturn true 0 (Function.update (boolPairAct false false) 0 true) = 0 := by
              simp [Glow, commonsGame, boolPairAct]
            rw [stateDiscountedReturnDirac hS1, hR1]
            show (1 - (1 / 4 : ℝ)) * 0 + (1 / 4 : ℝ) * 0 ≤ 3 / 4
            norm_num
          · exact le_of_eq (hValFF 1)
          · change stateDiscountedReturn Glow true (Function.update (boolPairAct false false) 1 true) w 1 ≤ 3 / 4
            have hS1 : Glow.sigDist true (Function.update (boolPairAct false false) 1 true) = diracDist false := by
              simp [Glow, commonsGame, boolPairAct]
            have hR1 : Glow.stageReturn true 1 (Function.update (boolPairAct false false) 1 true) = 0 := by
              simp [Glow, commonsGame, boolPairAct]
            rw [stateDiscountedReturnDirac hS1, hR1]
            show (1 - (1 / 4 : ℝ)) * 0 + (1 / 4 : ℝ) * 0 ≤ 3 / 4
            norm_num
        refine ⟨boolPairAct false false, w, ?_, fun i => (hValFF i).symm, hU,
          (stateCoalitionStrongICOneIffUnilateralIC Glow true _ w).mpr hU⟩
        intro y; cases y; exact Or.inr rfl; exact Or.inl rfl
      · have hU : StateUnilateralIC Glow false (boolPairAct false false) (fun _ => zLow) := by
          intro i a'
          rw [stateDiscountedReturnDirac (show Glow.sigDist false _ = diracDist false from rfl),
              stateDiscountedReturnDirac (show Glow.sigDist false _ = diracDist false from rfl)]
          simp [Glow, commonsGame, zLow]
        refine ⟨boolPairAct false false, fun _ => zLow, fun _ => Or.inr rfl, ?_, hU,
          (stateCoalitionStrongICOneIffUnilateralIC Glow false _ _).mpr hU⟩
        intro i
        rw [stateDiscountedReturnDirac (show Glow.sigDist false _ = diracDist false from rfl)]
        simp [Glow, commonsGame, zLow]
    exact (stateSelfGenIffCoreGfp Glow 1 _).mpr
      (gfpGreatest (K := W) (fun _ hu => hW hu) _ (Or.inl rfl))
  have hLowNo1 : ∀ v, (true, v) ∉ ViableSelfGenSet Glow 1 := by
    intro v hv
    have hvEq : ∀ i : Fin 2, v.1 i = 2 :=
      viableOnTrueForcesTrueTrueAndConstVal 2
        (fun i α h0 h1 => by simp [Glow, commonsGame, h0, h1])
        (fun α => by simp [Glow, commonsGame])
        (fun y => by simp [Glow, commonsGame])
        (fun _ => Iff.rfl) hv
    have hUnf : (true, v) ∈ viableApsOp Glow 1 (ViableSelfGenSet Glow 1) := by
      rwa [← viableSelfGenSetEqOp Glow 1]
    rcases hUnf with ⟨_, α, w, hOn, hAll, heq, hU, _⟩
    have hBoth : α 0 = true ∧ α 1 = true := by
      by_contra hNot
      have hPosF : 0 < (Glow.sigDist true α).w false := by
        simp [Glow, commonsGame, hNot, diracDist]
      have hMemF := hOn false hPosF
      have hStepT : Glow.step true false = false := rfl
      rw [hStepT] at hMemF
      rw [viableSelfGenSetEqOp Glow 1] at hMemF
      exact Bool.noConfusion hMemF.1
    have hwFalse : ∀ i : Fin 2, (w false).1 i = 0 :=
      falseStateUniqueValue (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (hAll false)
    have hDev := hU 0 false
    have hCurr : stateDiscountedReturn Glow true α w 0 = 2 := by rw [← heq 0, hvEq 0]
    have hSig : Glow.sigDist true (Function.update α 0 false) = diracDist false := by
      simp [Glow, commonsGame]
    have hSt : Glow.stageReturn true 0 (Function.update α 0 false) = 3 := by
      simp [Glow, commonsGame, hBoth.2]
    have hNew : stateDiscountedReturn Glow true (Function.update α 0 false) w 0 = 9 / 4 := by
      rw [stateDiscountedReturnDirac hSig, hSt, hwFalse 0]
      show (1 - (1 / 4 : ℝ)) * 3 + (1 / 4 : ℝ) * 0 = 9 / 4
      norm_num
    linarith
  -- (3) (true, v1) ∈ ViableSelfGenSet coalitionGame 1
  have hCoalViab1 : (true, v1) ∈ ViableSelfGenSet coalitionGame 1 := by
    let W : Set (Bool × BoxVec 2 coalitionGame.bound) := {(true, v1)}
    let w : Bool → BoxVec 2 coalitionGame.bound := fun y => if y then v1 else zCoal
    have hSigTT : coalitionGame.sigDist true (boolPairAct true true) = diracDist true := by
      simp [coalitionGame, boolPairAct]
    have hStTT : ∀ i : Fin 2, coalitionGame.stageReturn true i (boolPairAct true true) = 1 := fun _ => by
      simp [coalitionGame, boolPairAct]
    have hValTT : ∀ i : Fin 2, stateDiscountedReturn coalitionGame true (boolPairAct true true) w i = 1 := fun i => by
      rw [stateDiscountedReturnDirac hSigTT, hStTT i]
      show (1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 1 = 1
      norm_num
    have hU : StateUnilateralIC coalitionGame true (boolPairAct true true) w := by
      intro i a'
      rw [hValTT i]
      fin_cases i <;> cases a'
      · change stateDiscountedReturn coalitionGame true (Function.update (boolPairAct true true) 0 false) w 0 ≤ 1
        have hS1 : coalitionGame.sigDist true (Function.update (boolPairAct true true) 0 false) = diracDist false := by
          simp [coalitionGame, boolPairAct]
        have hR1 : coalitionGame.stageReturn true 0 (Function.update (boolPairAct true true) 0 false) = 0 := by
          simp [coalitionGame, boolPairAct]
        rw [stateDiscountedReturnDirac hS1, hR1]
        show (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 0 ≤ 1
        norm_num
      · exact le_of_eq (hValTT 0)
      · change stateDiscountedReturn coalitionGame true (Function.update (boolPairAct true true) 1 false) w 1 ≤ 1
        have hS1 : coalitionGame.sigDist true (Function.update (boolPairAct true true) 1 false) = diracDist false := by
          simp [coalitionGame, boolPairAct]
        have hR1 : coalitionGame.stageReturn true 1 (Function.update (boolPairAct true true) 1 false) = 0 := by
          simp [coalitionGame, boolPairAct]
        rw [stateDiscountedReturnDirac hS1, hR1]
        show (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 0 ≤ 1
        norm_num
      · exact le_of_eq (hValTT 1)
    have hStateV1 : (true, v1) ∈ StateSelfGenSet coalitionGame 1 := by
      let Ws : Set (Bool × BoxVec 2 coalitionGame.bound) := {(true, v1), (false, zCoal)}
      have hWs : Ws ⊆ stateApsOp coalitionGame 1 Ws := by
        intro sv hsv
        rcases hsv with rfl | rfl
        · refine ⟨boolPairAct true true, w, ?_, fun i => (hValTT i).symm, hU,
            (stateCoalitionStrongICOneIffUnilateralIC coalitionGame true _ w).mpr hU⟩
          intro y; cases y; exact Or.inr rfl; exact Or.inl rfl
        · have hUf : StateUnilateralIC coalitionGame false (boolPairAct false false) (fun _ => zCoal) := by
            intro i a'
            rw [stateDiscountedReturnDirac (show coalitionGame.sigDist false _ = diracDist false from rfl),
                stateDiscountedReturnDirac (show coalitionGame.sigDist false _ = diracDist false from rfl)]
            simp [coalitionGame, zCoal]
          refine ⟨boolPairAct false false, fun _ => zCoal, fun _ => Or.inr rfl, ?_, hUf,
            (stateCoalitionStrongICOneIffUnilateralIC coalitionGame false _ _).mpr hUf⟩
          intro i
          rw [stateDiscountedReturnDirac (show coalitionGame.sigDist false _ = diracDist false from rfl)]
          simp [coalitionGame, zCoal]
      exact (stateSelfGenIffCoreGfp coalitionGame 1 _).mpr
        (gfpGreatest (K := Ws) (fun _ hu => hWs hu) _ (Or.inl rfl))
    have hW : W ⊆ viableApsOp coalitionGame 1 W := by
      intro sv hsv; rcases hsv with rfl
      refine ⟨rfl, boolPairAct true true, w, ?_, ?_, fun i => (hValTT i).symm, hU,
        (stateCoalitionStrongICOneIffUnilateralIC coalitionGame true _ w).mpr hU⟩
      · intro y hyPos; cases y
        · simp [coalitionGame, boolPairAct, diracDist] at hyPos
        · rfl
      · intro y; cases y; exact hZCoal1; exact hStateV1
    exact (viableSelfGenIffCoreGfp coalitionGame 1 _).mpr
      (gfpGreatest (K := W) (fun _ hu => hW hu) _ rfl)
  -- (4) (true, v2) ∈ ViableSelfGenSet Ghigh 2
  have hHighViab2 : (true, v2) ∈ ViableSelfGenSet Ghigh 2 := by
    let W : Set (Bool × BoxVec 2 Ghigh.bound) := {(true, v2)}
    let w : Bool → BoxVec 2 Ghigh.bound := fun y => if y then v2 else zHigh
    have hSigTT : Ghigh.sigDist true (boolPairAct true true) = diracDist true := by
      simp [Ghigh, commonsGame, boolPairAct]
    have hStTT : ∀ i : Fin 2, Ghigh.stageReturn true i (boolPairAct true true) = 2 := fun _ => by
      simp [Ghigh, commonsGame, boolPairAct]
    have hVal : ∀ i : Fin 2, stateDiscountedReturn Ghigh true (boolPairAct true true) w i = 2 := fun i => by
      rw [stateDiscountedReturnDirac hSigTT, hStTT i]
      show (1 - (1 / 2 : ℝ)) * 2 + (1 / 2 : ℝ) * 2 = 2
      norm_num
    have hAnyLe : ∀ (α' : Fin 2 → Bool) (i : Fin 2),
        stateDiscountedReturn Ghigh true α' w i ≤ 2 := by
      intro α' i
      cases h0 : α' 0 <;> cases h1' : α' 1 <;> fin_cases i
      · change stateDiscountedReturn Ghigh true α' w 0 ≤ 2
        have hS : Ghigh.sigDist true α' = diracDist false := by simp [Ghigh, commonsGame, h0]
        have hR : Ghigh.stageReturn true 0 α' = 1 := by simp [Ghigh, commonsGame, h0, h1']
        rw [stateDiscountedReturnDirac hS, hR]; show (1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 0 ≤ 2; norm_num
      · change stateDiscountedReturn Ghigh true α' w 1 ≤ 2
        have hS : Ghigh.sigDist true α' = diracDist false := by simp [Ghigh, commonsGame, h0]
        have hR : Ghigh.stageReturn true 1 α' = 1 := by simp [Ghigh, commonsGame, h0, h1']
        rw [stateDiscountedReturnDirac hS, hR]; show (1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 0 ≤ 2; norm_num
      · change stateDiscountedReturn Ghigh true α' w 0 ≤ 2
        have hS : Ghigh.sigDist true α' = diracDist false := by simp [Ghigh, commonsGame, h0]
        have hR : Ghigh.stageReturn true 0 α' = 3 := by simp [Ghigh, commonsGame, h0, h1']
        rw [stateDiscountedReturnDirac hS, hR]; show (1 - (1 / 2 : ℝ)) * 3 + (1 / 2 : ℝ) * 0 ≤ 2; norm_num
      · change stateDiscountedReturn Ghigh true α' w 1 ≤ 2
        have hS : Ghigh.sigDist true α' = diracDist false := by simp [Ghigh, commonsGame, h0]
        have hR : Ghigh.stageReturn true 1 α' = 0 := by simp [Ghigh, commonsGame, h0, h1']
        rw [stateDiscountedReturnDirac hS, hR]; show (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 0 ≤ 2; norm_num
      · change stateDiscountedReturn Ghigh true α' w 0 ≤ 2
        have hS : Ghigh.sigDist true α' = diracDist false := by simp [Ghigh, commonsGame, h0, h1']
        have hR : Ghigh.stageReturn true 0 α' = 0 := by simp [Ghigh, commonsGame, h0, h1']
        rw [stateDiscountedReturnDirac hS, hR]; show (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 0 ≤ 2; norm_num
      · change stateDiscountedReturn Ghigh true α' w 1 ≤ 2
        have hS : Ghigh.sigDist true α' = diracDist false := by simp [Ghigh, commonsGame, h0, h1']
        have hR : Ghigh.stageReturn true 1 α' = 3 := by simp [Ghigh, commonsGame, h0, h1']
        rw [stateDiscountedReturnDirac hS, hR]; show (1 - (1 / 2 : ℝ)) * 3 + (1 / 2 : ℝ) * 0 ≤ 2; norm_num
      · change stateDiscountedReturn Ghigh true α' w 0 ≤ 2
        have hS : Ghigh.sigDist true α' = diracDist true := by simp [Ghigh, commonsGame, h0, h1']
        have hR : Ghigh.stageReturn true 0 α' = 2 := by simp [Ghigh, commonsGame, h0, h1']
        rw [stateDiscountedReturnDirac hS, hR]; show (1 - (1 / 2 : ℝ)) * 2 + (1 / 2 : ℝ) * 2 ≤ 2; norm_num
      · change stateDiscountedReturn Ghigh true α' w 1 ≤ 2
        have hS : Ghigh.sigDist true α' = diracDist true := by simp [Ghigh, commonsGame, h0, h1']
        have hR : Ghigh.stageReturn true 1 α' = 2 := by simp [Ghigh, commonsGame, h0, h1']
        rw [stateDiscountedReturnDirac hS, hR]; show (1 - (1 / 2 : ℝ)) * 2 + (1 / 2 : ℝ) * 2 ≤ 2; norm_num
    have hU : StateUnilateralIC Ghigh true (boolPairAct true true) w := fun i a' => by
      rw [hVal i]; exact hAnyLe _ i
    have hC : StateCoalitionStrongIC Ghigh 2 true (boolPairAct true true) w := by
      intro C h1 _ α' _ hStrict
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
      have hLt := hStrict i hi
      rw [hVal i] at hLt
      linarith [hAnyLe α' i]
    have hStateV2 : (true, v2) ∈ StateSelfGenSet Ghigh 2 := by
      let Ws : Set (Bool × BoxVec 2 Ghigh.bound) := {(true, v2), (false, zHigh)}
      have hWs : Ws ⊆ stateApsOp Ghigh 2 Ws := by
        intro sv hsv; rcases hsv with rfl | rfl
        · refine ⟨boolPairAct true true, w, ?_, fun i => (hVal i).symm, hU, hC⟩
          intro y; cases y; exact Or.inr rfl; exact Or.inl rfl
        · refine ⟨boolPairAct false false, fun _ => zHigh, fun _ => Or.inr rfl, ?_, ?_, ?_⟩
          · intro i; rw [stateDiscountedReturnDirac (show Ghigh.sigDist false _ = diracDist false from rfl)]; simp [Ghigh, commonsGame, zHigh]
          · intro i a'; rw [stateDiscountedReturnDirac (show Ghigh.sigDist false _ = diracDist false from rfl), stateDiscountedReturnDirac (show Ghigh.sigDist false _ = diracDist false from rfl)]; simp [Ghigh, commonsGame, zHigh]
          · intro C h1 _ α' _ hStrict
            obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
            have hLt := hStrict i hi
            rw [stateDiscountedReturnDirac (show Ghigh.sigDist false _ = diracDist false from rfl), stateDiscountedReturnDirac (show Ghigh.sigDist false _ = diracDist false from rfl)] at hLt
            simp [Ghigh, commonsGame, zHigh] at hLt
      exact (stateSelfGenIffCoreGfp Ghigh 2 _).mpr
        (gfpGreatest (K := Ws) (fun _ hu => hWs hu) _ (Or.inl rfl))
    have hW : W ⊆ viableApsOp Ghigh 2 W := by
      intro sv hsv; rcases hsv with rfl
      refine ⟨rfl, boolPairAct true true, w, ?_, ?_, fun i => (hVal i).symm, hU, hC⟩
      · intro y hyPos; cases y
        · simp [Ghigh, commonsGame, boolPairAct, diracDist] at hyPos
        · rfl
      · intro y; cases y; exact hZHigh2; exact hStateV2
    exact (viableSelfGenIffCoreGfp Ghigh 2 _).mpr
      (gfpGreatest (K := W) (fun _ hu => hW hu) _ rfl)
  exact ⟨⟨hCoalState2, hCoalNo2⟩, ⟨hLowCanKeep, hLowState1, hLowNo1⟩, ⟨hCoalViab1, hCoalNo2⟩, hHighViab2⟩

end Dao.Analysis.Decision.ViablePublicGame
