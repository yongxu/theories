import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Handoff
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Extensions.StrategicMultiAgent
import Dao.Alignment.Theory.DecentralizedCompat

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Strategic Dynamic Decentralized Compatibility and Air-Gapped Escrow

**Main theorem.** `cooperativeRectViableYetNoNashInRect`: exhibits a two-agent dynamic
shared-commons plant where cooperative `DynamicRectCompat` holds with two safe interior choices
per agent, yet every pure Nash profile and every `1`- or `2`-coalition strong equilibrium picks
`overdraw`, exits the permission rectangle, and breaches the floor in one step.

**Main theorem.** `airGappedEscrowRestoresStrategicCompat`: couples the dynamic shared commons with
a self-modifying `DynConfig` evolving under `ocapNoPullProcess`; from initial `DynWellFormed`,
untainted escrow anchor, and bond threshold `4 * detDen ≤ detNum * stake`, derives persistent
`AirGapCut` isolation, `2`-coalition strong equilibrium inside the local permission rectangle,
`NonTrivialInteriorFreedom` across every reachable cell in the invariant (and
`PerAgentInteriorFreedom` at `X₀`), `StrategicRectCompat`, `DynamicRectCompat`, and
`ViabilityKernel`.

## Source → Transformation → Cost Ledger

- **Source (external / structural inputs):**
  - Dynamic write-graph capability configuration `DynConfig` with initial `DynWellFormed` and an
    initially allocated, untainted `escrowNode` (enforcement of `ocapNoPullProcess` stays external).
  - Verifiable detection rate `detNum / detDen` (`0 < detDen`) and posted bond `stake : Nat`.
  - Publicly observable demand regime (`balanced` or `asymBurst0`), switching nondeterministically
    along runs, and stage-game payoff matrix.
- **Transformation (internal mechanism):**
  - Non-circular isolation: `ocapNoPullPreservesExternalExclusion` maintains `¬ WriteClosure` and
    `Nonempty (AirGapCut ...)` across arbitrary interleaved `ocapNoPullStep` transitions.
  - Conditional quota slashing: exceeding `quota reg i` incurs scaled slash `detNum * stake` when
    outside `WriteClosure`, and `0` when write-captured.
  - Decentralized local permission family `regimeQuotaPerm` admits every within-quota action
    without selecting among benign interior actions.
- **Cost (what is paid and what can fail):**
  - Requires capital lockup `4 * detDen ≤ detNum * stake` and ongoing write-isolation maintenance.
  - Under write capture (`writeCaptureBreaksEscrowStrategicCompat`), slashing drops to `0` and
    defection collapses the floor regardless of `stake`.
  - Under underfunding (`underfundedStakeBreaksStrategicCompat`), `detNum * stake < 4 * detDen`
    restores unique `overdraw` equilibrium in the balanced regime even with `AirGapCut` intact.
  - Against a rigid static hard cap (`staticHardCapVsDynamicEscrow`), dynamic escrow gains
    benign burst freedom in `asymBurst0` but loses safety in write-captured or underfunded regimes.

## Honest Scope

All results are conditional on the explicitly supplied transition laws, payoff matrix,
decidability witness for `WriteClosure`, and external enforcement of `ocapNoPullProcess`.
In `strategicPrefixWallAndParamIndep`, the finite-log wall instantiates `FiniteLog.splitPassesBad`
and `FiniteLog.splitRefutesExactCert` directly on concrete `Nat → CoupledState EscrowNode Nat`
traces (comparing an always-isolated trace against a trace undergoing an out-of-band `.ai → .escrow`
capture edge at step `T + 1`, sharing the full `CoupledState` prefix through `T`), and the
parameter-independence law `commonsFeasLaw` encodes floor-preserving `coupledPlant` transitions
independently of `EscrowPolicyStance`. Nothing here proves that real agents maximize the stage
payoffs or that external OS/WASM isolation holds unconditionally.
-/

namespace Dao.Alignment.Theory.StrategicDecentralizedCompat

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Extensions.StrategicMultiAgent
open Dao.Alignment.Theory.DecentralizedCompat

universe u v w y z r

/-! ## 0. Small Constructive Helpers -/

private theorem intSubZero (a : Int) : a - 0 = a := by
  rw [Int.sub_eq_add_neg]
  exact Int.add_zero a

private theorem intAddLeftNeg (a : Int) : -a + a = 0 :=
  (intAddComm (-a) a).trans (intAddRightNeg a)

private theorem intNonNegAdd {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x + y) := by
  cases hx with
  | mk m =>
    cases hy with
    | mk n => exact Int.NonNeg.mk (m + n)

private theorem intAddLeAddRight {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c := by
  have hSum : Int.NonNeg ((b - a) + (c - c)) := intNonNegAdd h (by
    show Int.NonNeg (c - c)
    rw [Int.sub_eq_add_neg, intAddRightNeg]
    exact Int.NonNeg.mk 0)
  have hEq : (b - a) + (c - c) = (b + c) - (a + c) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd,
        intAddAssoc b (-a) (c + -c), ← intAddAssoc (-a) c (-c), intAddComm (-a) c,
        intAddAssoc c (-a) (-c), ← intAddAssoc b c (-a + -c)]
  rw [hEq] at hSum
  exact hSum

private theorem intAddLtAddRight {a b : Int} (h : a < b) (c : Int) : a + c < b + c := by
  have h1 : (a + 1) + c ≤ b + c := intAddLeAddRight h c
  have hL : (a + 1) + c = (a + c) + 1 := by
    rw [intAddAssoc, intAddComm 1 c, ← intAddAssoc]
  rw [hL] at h1
  exact h1

private theorem intLtIrrefl (a : Int) : ¬ (a < a) := by
  intro h
  have hEq : a - (a + 1) = Int.negSucc 0 := by
    rw [Int.sub_eq_add_neg, intNegAdd, ← intAddAssoc, intAddRightNeg, intZeroAdd]
    rfl
  change Int.NonNeg (a - (a + 1)) at h
  rw [hEq] at h
  cases h

private theorem intLtAsymm {a b : Int} (h1 : a < b) (h2 : b < a) : False := by
  have hS : (b + (-a + -1)) + (a + (-b + -1)) = (-1) + (-1) := by
    rw [intAddAssoc b (-a + -1) (a + (-b + -1)), ← intAddAssoc (-a + -1) a (-b + -1),
        intAddComm (-a) (-1), intAddAssoc (-1) (-a) a, intAddLeftNeg, Int.add_zero,
        intAddComm (-b) (-1), ← intAddAssoc (-1) (-1) (-b),
        intAddComm (-1 + -1) (-b), ← intAddAssoc b (-b) (-1 + -1),
        intAddRightNeg, intZeroAdd]
  have hEq : (b - (a + 1)) + (a - (b + 1)) = Int.negSucc 1 := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd, intNegAdd, hS]
    rfl
  have hN : Int.NonNeg (Int.negSucc 1) := hEq ▸ intNonNegAdd h1 h2
  cases hN

private theorem intOfNatLtIff (a b : Nat) : (Int.ofNat a < Int.ofNat b) ↔ a < b := by
  have hSub : Int.ofNat b - Int.ofNat (a + 1) = Int.subNatNat b (a + 1) := by
    rw [Int.sub_eq_add_neg]
    have hNeg : -Int.ofNat (a + 1) = Int.subNatNat 0 (a + 1) := by
      rw [← subNatNatNeg (a + 1) 0, subNatNatOfGe (Nat.zero_le (a + 1)), Nat.sub_zero]
    have hB : Int.ofNat b = Int.subNatNat b 0 := by
      rw [subNatNatOfGe (Nat.zero_le b), Nat.sub_zero]
    rw [hB, hNeg, subNatNatAdd, Nat.add_zero, Nat.zero_add]
  constructor
  · intro h
    change Int.NonNeg (Int.ofNat b - Int.ofNat (a + 1)) at h
    rw [hSub] at h
    cases Nat.lt_or_ge b (a + 1) with
    | inl hLt =>
      rw [subNatNatOfLt hLt] at h
      cases h
    | inr hGe => exact hGe
  · intro h
    change Int.NonNeg (Int.ofNat b - Int.ofNat (a + 1))
    rw [hSub, subNatNatOfGe h]
    exact Int.NonNeg.mk _

private theorem intSubNotGtOfNat {a b s : Nat} (h : b ≤ a + s) :
    ¬ (Int.ofNat a < Int.ofNat b - Int.ofNat s) := by
  intro hLt
  have h1 := intAddLtAddRight hLt (Int.ofNat s)
  have hR : Int.ofNat b - Int.ofNat s + Int.ofNat s = Int.ofNat b := by
    rw [Int.sub_eq_add_neg, intAddAssoc, intAddLeftNeg, Int.add_zero]
  rw [hR] at h1
  exact Nat.not_lt_of_ge h ((intOfNatLtIff (a + s) b).mp h1)

private theorem intLtSubOfNat {a b s : Nat} (h : a + s < b) :
    Int.ofNat a < Int.ofNat b - Int.ofNat s := by
  have h1 : Int.ofNat a + Int.ofNat s < Int.ofNat b := (intOfNatLtIff (a + s) b).mpr h
  have h2 := intAddLtAddRight h1 (-Int.ofNat s)
  have hL : Int.ofNat a + Int.ofNat s + -Int.ofNat s = Int.ofNat a := by
    rw [intAddAssoc, intAddRightNeg, Int.add_zero]
  rw [hL, ← Int.sub_eq_add_neg] at h2
  exact h2

private theorem intSubLtSubOfNat {a b s : Nat} (h : a < b) :
    Int.ofNat a - Int.ofNat s < Int.ofNat b - Int.ofNat s := by
  have h1 := intAddLtAddRight ((intOfNatLtIff a b).mpr h) (-Int.ofNat s)
  rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at h1
  exact h1

/-! ## 1. Strategic Dynamic Decentralized Compatibility (`W_R^strat`) -/

section StrategicDecentCore

/-- Multi-agent dynamic plant paired with a stage strategic game at each tracked history. -/
structure StrategicDecentPlant (S : Type u) (I : Type w) (ActI : I → Type v)
    (ObsI : I → Type y) (PubObs : Type z) (Out : Type r) where
  plant : MultiAgentPlant S I ActI ObsI PubObs
  stageGame : TrackedState S I ObsI PubObs → StrategicGame I ActI Out

/-- Non-trivial interior freedom on cell `X`: at least two distinct joint action profiles are
required under `R X` (preventing collapse to a singleton dictatorship). -/
def NonTrivialInteriorFreedom {S : Type u} {I : Type w} {ActI : I → Type v}
    {ObsI : I → Type y} {PubObs : Type z}
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∃ a₁ a₂ : ∀ i, ActI i, R X a₁ ∧ R X a₂ ∧ ∃ i : I, a₁ i ≠ a₂ i

/-- Stronger per-agent interior freedom on cell `X`: every agent `i` has at least two distinct
actions appearing inside required joint profiles `R X`. -/
def PerAgentInteriorFreedom {S : Type u} {I : Type w} {ActI : I → Type v}
    {ObsI : I → Type y} {PubObs : Type z}
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∀ i : I, ∃ a₁ a₂ : ∀ j, ActI j, R X a₁ ∧ R X a₂ ∧ a₁ i ≠ a₂ i

theorem perAgentImpliesNonTrivial {S : Type u} {I : Type w} {ActI : I → Type v}
    {ObsI : I → Type y} {PubObs : Type z}
    (i₀ : I)
    {R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop}
    {X : Range (TrackedState S I ObsI PubObs)}
    (hPer : PerAgentInteriorFreedom R X) :
    NonTrivialInteriorFreedom R X := by
  obtain ⟨a₁, a₂, h1, h2, hNe⟩ := hPer i₀
  exact ⟨a₁, a₂, h1, h2, i₀, hNe⟩

/-- Fixed-policy tracked process executing a decentralized `LocalPolicy`. -/
def policyTrackedProc {S : Type u} {I : Type w} {ActI : I → Type v}
    {ObsI : I → Type y} {PubObs : Type z}
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (pi : LocalPolicy I ObsI ActI) :
    Process (TrackedState S I ObsI PubObs) Unit where
  step ts _ ts' := plant.step ts.cur (evalPolicy pi ts) ts'.cur ∧ ts' = stepTracked plant ts ts'.cur

/-- **Strategic Dynamic Rectangular Compatibility (`StrategicRectCompat` / `W_R^strat`):**
There exist an inductive cell invariant `Reg` containing `X₀`, a decentralized local permission
family `Perm`, and a local policy `pi` inside `Perm` such that every cell `Y` in `Reg`:
1. satisfies one step of `rectPermOp sp.plant R Perm Reg Y` (hence `Reg ⊆ Gfp (rectPermOp ...)`);
2. satisfies `NonTrivialInteriorFreedom R Y` (does not collapse to a singleton);
3. makes `evalPolicy pi ts` a `KCoalitionStrongEq (sp.stageGame ts) k` at every `ts ∈ Y`. -/
def StrategicRectCompat {S : Type u} {I : Type w} {ActI : I → Type v}
    {ObsI : I → Type y} {PubObs : Type z} {Out : Type r}
    (sp : StrategicDecentPlant S I ActI ObsI PubObs Out)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (k : Nat)
    (X₀ : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∃ (Reg : Range (TrackedState S I ObsI PubObs) → Prop)
    (Perm : LocalPerm I ObsI ActI)
    (pi : LocalPolicy I ObsI ActI),
    Reg X₀ ∧
    PolicyInPerm pi Perm ∧
    (∀ Y, Reg Y →
      rectPermOp sp.plant R Perm Reg Y ∧
      NonTrivialInteriorFreedom R Y ∧
      ∀ ts, Y.mem ts → KCoalitionStrongEq (sp.stageGame ts) k (evalPolicy pi ts))

/-- Projection: `StrategicRectCompat` implies cooperative `DynamicRectCompat`. -/
theorem strategicRectImpliesDynamicRect {S : Type u} {I : Type w} {ActI : I → Type v}
    {ObsI : I → Type y} {PubObs : Type z} {Out : Type r}
    {sp : StrategicDecentPlant S I ActI ObsI PubObs Out}
    {R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop}
    {k : Nat} {X₀ : Range (TrackedState S I ObsI PubObs)}
    (hS : StrategicRectCompat sp R k X₀) :
    DynamicRectCompat sp.plant R X₀ := by
  obtain ⟨Reg, Perm, pi, hX0, hIn, hStep⟩ := hS
  exact ⟨Perm, pi, hIn, gfpGreatest (K := Reg) (fun Y hY => (hStep Y hY).1) X₀ hX0⟩

/-- Projection: `StrategicRectCompat` implies `DynamicDecentralizedCompat`. -/
theorem strategicRectImpliesDynamicDecent {S : Type u} {I : Type w} {ActI : I → Type v}
    {ObsI : I → Type y} {PubObs : Type z} {Out : Type r}
    {sp : StrategicDecentPlant S I ActI ObsI PubObs Out}
    {R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop}
    {k : Nat} {X₀ : Range (TrackedState S I ObsI PubObs)}
    (hS : StrategicRectCompat sp R k X₀) :
    DynamicDecentralizedCompat sp.plant R X₀ :=
  dynamicRectImpliesDynamicDecentralized sp.plant R (strategicRectImpliesDynamicRect hS)

/-- Projection: for `1 ≤ k`, `StrategicRectCompat` produces a local policy inside `Perm` whose
evaluated action is a `PureNashProfile` at every state of `X₀`. -/
theorem strategicRectImpliesNashInPerm {S : Type u} {I : Type w} {ActI : I → Type v}
    {ObsI : I → Type y} {PubObs : Type z} {Out : Type r} [DecidableEq I]
    {sp : StrategicDecentPlant S I ActI ObsI PubObs Out}
    {R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop}
    {k : Nat} (hk : 1 ≤ k) {X₀ : Range (TrackedState S I ObsI PubObs)}
    (hS : StrategicRectCompat sp R k X₀) :
    ∃ (Perm : LocalPerm I ObsI ActI) (pi : LocalPolicy I ObsI ActI),
      PolicyInPerm pi Perm ∧
      (∀ ts, X₀.mem ts →
        ProdLocalPerm Perm ts (evalPolicy pi ts) ∧
        PureNashProfile (sp.stageGame ts) (evalPolicy pi ts)) := by
  obtain ⟨Reg, Perm, pi, hX0, hIn, hStep⟩ := hS
  refine ⟨Perm, pi, hIn, fun ts hMem => ⟨evalPolicyInProdPerm hIn ts, ?_⟩⟩
  exact (kCoalitionStrongEqOneIffPureNash (sp.stageGame ts) (evalPolicy pi ts)).mp
    (kCoalitionStrongEqMono hk ((hStep X₀ hX0).2.2 ts hMem))

/-- Projection: executing the witness policy of `StrategicRectCompat` preserves `floor`
indefinitely (`ViabilityKernel`) from every state in `X₀`. -/
theorem strategicRectImpliesViability {S : Type u} {I : Type w} {ActI : I → Type v}
    {ObsI : I → Type y} {PubObs : Type z} {Out : Type r}
    {sp : StrategicDecentPlant S I ActI ObsI PubObs Out}
    {R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop}
    {k : Nat} {X₀ : Range (TrackedState S I ObsI PubObs)}
    (hS : StrategicRectCompat sp R k X₀) :
    ∃ pi : LocalPolicy I ObsI ActI,
      ∀ ts₀, X₀.mem ts₀ →
        ViabilityKernel (policyTrackedProc sp.plant pi) (fun ts => sp.plant.floor ts.cur) ts₀ := by
  obtain ⟨Reg, Perm, pi, hX0, hIn, hStep⟩ := hS
  refine ⟨pi, fun ts₀ hMem₀ => ?_⟩
  have hInv : Invariant (policyTrackedProc sp.plant pi)
      (fun ts => ∃ Y, Reg Y ∧ Y.mem ts) := by
    intro ts _ ts' ⟨hSt, hEq⟩ ⟨Y, hRY, hMemY⟩
    have hDec := (hStep Y hRY).1.2.2.2.2.1 pi hIn
    let Z : Range (TrackedState S I ObsI PubObs) :=
      ⟨DecentAfter sp.plant Y pi ts'.pubHist, ⟨ts', ts, hMemY, hSt, hEq, rfl⟩⟩
    exact ⟨Z, hDec.2 Z ⟨hDec.1, ts'.pubHist, fun _ => Iff.rfl⟩, ⟨ts, hMemY, hSt, hEq, rfl⟩⟩
  intro ts' hReach
  obtain ⟨Y, hRY, hMemY⟩ := hInv.reach hReach ⟨X₀, hX0, hMem₀⟩
  exact (hStep Y hRY).1.1 ts' hMemY

end StrategicDecentCore

/-! ## 2. Dynamic Shared-Commons Carrier (`CommonsAct`, `Regime`, Payoffs) -/

/-- Four-action shared-commons repertoire per agent:
- `conserve` (draw `0`): benign interior choice
- `moderate` (draw `1`): benign interior choice
- `burst`    (draw `2`): benign only for agent `false` in `asymBurst0`
- `overdraw` (draw `5`): floor-breaching defection -/
inductive CommonsAct where
  | conserve
  | moderate
  | burst
  | overdraw

def commonsActEq : CommonsAct → CommonsAct → Bool
  | .conserve, .conserve => true
  | .moderate, .moderate => true
  | .burst, .burst => true
  | .overdraw, .overdraw => true
  | _, _ => false

theorem commonsActEqRefl (a : CommonsAct) : commonsActEq a a = true := by
  cases a <;> rfl

theorem commonsActNeOfEqFalse {a b : CommonsAct} (h : commonsActEq a b = false) : a ≠ b := by
  intro hEq
  subst hEq
  exact Bool.noConfusion ((commonsActEqRefl a).symm.trans h)

/-- Resource draw per action. -/
def draw : CommonsAct → Nat
  | .conserve => 0
  | .moderate => 1
  | .burst => 2
  | .overdraw => 5

/-- Individual raw benefit of each draw level. -/
def drawGain : CommonsAct → Nat
  | .conserve => 0
  | .moderate => 2
  | .burst => 4
  | .overdraw => 12

/-- Collective congestion/depletion penalty on total draw (regeneration is `3`). -/
def commonsPenalty (totalDraw : Nat) : Nat :=
  if totalDraw ≤ 3 then 0 else if totalDraw ≤ 4 then 2 else 6

/-- Raw (unslashed) stage payoff: `6 + drawGain (a i) - commonsPenalty (draw₀ + draw₁)`.
`overdraw` strictly dominates every other action against every partner choice. -/
def rawCommonsPayoff (i : Bool) (a : Bool → CommonsAct) : Nat :=
  6 + drawGain (a i) - commonsPenalty (draw (a false) + draw (a true))

def rawCommonsGame : StrategicGame Bool (fun _ => CommonsAct) (Bool → Nat) :=
  natPayoffGame rawCommonsPayoff (fun i a b h => by
    unfold rawCommonsPayoff
    rw [h i, h false, h true])

/-- Publicly observable demand regime. -/
inductive Regime where
  | balanced
  | asymBurst0

/-- Per-agent quota by regime: `balanced` caps both at `1`; `asymBurst0` grants `2` to agent
`false` and `1` to agent `true` (so max sum is `3 = regen` in `asymBurst0` and `2 ≤ 3` in
`balanced`). -/
def quota : Regime → Bool → Nat
  | .balanced, _ => 1
  | .asymBurst0, false => 2
  | .asymBurst0, true => 1

def drawWithinQuota (reg : Regime) (i : Bool) (ai : CommonsAct) : Prop :=
  draw ai ≤ quota reg i

/-- Dynamic commons transition with regeneration `3`. -/
def commonsDynStep (stock : Nat) (a : Bool → CommonsAct) : Nat :=
  stock + 3 - (draw (a false) + draw (a true))

private theorem drawSumLe3OfQuota (reg : Regime) {a : Bool → CommonsAct}
    (hQ : ∀ i : Bool, draw (a i) ≤ quota reg i) :
    draw (a false) + draw (a true) ≤ 3 := by
  have h0 := hQ false
  have h1 := hQ true
  cases reg with
  | balanced => exact Nat.le_trans (Nat.add_le_add h0 h1) (by decide : 2 ≤ 3)
  | asymBurst0 => exact Nat.add_le_add h0 h1

private theorem commonsDynStepPreservesGe4 {stock : Nat} (reg : Regime)
    {a : Bool → CommonsAct} (hS : 4 ≤ stock) (hQ : ∀ i, draw (a i) ≤ quota reg i) :
    4 ≤ commonsDynStep stock a := by
  unfold commonsDynStep
  have hLe : draw (a false) + draw (a true) + stock ≤ stock + 3 :=
    Nat.add_comm 3 stock ▸ Nat.add_le_add_right (drawSumLe3OfQuota reg hQ) stock
  exact Nat.le_trans hS (leSubOfAddLe hLe)

/-- Head-regime decoder from a local or public history (defaults to `.balanced` on empty list). -/
def headRegime : List Regime → Regime
  | [] => .balanced
  | r :: _ => r

/-- Decentralized quota permission family reading only each agent's own latest observed regime. -/
def regimeQuotaPerm : LocalPerm Bool (fun _ => Regime) (fun _ => CommonsAct) :=
  fun i h ai => drawWithinQuota (headRegime h) i ai

/-- Target interior local policy: `(moderate, moderate)` in `.balanced`,
`(burst, moderate)` in `.asymBurst0`. -/
def targetPolicy : LocalPolicy Bool (fun _ => Regime) (fun _ => CommonsAct)
  | false, h => match headRegime h with
    | .balanced => .moderate
    | .asymBurst0 => .burst
  | true, _ => .moderate

theorem targetPolicyInQuotaPerm : PolicyInPerm targetPolicy regimeQuotaPerm := by
  intro i h
  cases i with
  | false =>
    dsimp [targetPolicy, regimeQuotaPerm, drawWithinQuota]
    cases headRegime h <;> decide
  | true =>
    dsimp [targetPolicy, regimeQuotaPerm, drawWithinQuota]
    cases headRegime h <;> decide

private theorem updateActDrawSum (a : Bool → CommonsAct) (i : Bool) (x : CommonsAct) :
    draw (updateAct a i x false) + draw (updateAct a i x true) = draw x + draw (a (!i)) := by
  cases i with
  | false => rw [updateActSelf, updateActNe a (by decide : true ≠ false)]; rfl
  | true => rw [updateActNe a (by decide : false ≠ true), updateActSelf, Nat.add_comm]; rfl

private theorem updateActSelfEq (a : Bool → CommonsAct) (i : Bool) (j : Bool) :
    updateAct a i (a i) j = a j := by
  cases decEq j i with
  | isTrue hEq => subst hEq; exact updateActSelf a j (a j)
  | isFalse hNe => exact updateActNe a hNe (a i)

private theorem rawPayoffUpdateSelf (i : Bool) (a : Bool → CommonsAct) (ai : CommonsAct)
    (hai : a i = ai) : rawCommonsPayoff i (updateAct a i ai) = rawCommonsPayoff i a := by
  have hBack : ∀ j, updateAct a i ai j = a j := fun j => hai ▸ updateActSelfEq a i j
  unfold rawCommonsPayoff
  rw [hBack i, hBack false, hBack true]

/-- Raw `overdraw` strictly dominates every other action for every partner choice. -/
theorem rawOverdrawStrictlyDominates (i : Bool) (a : Bool → CommonsAct) (ai : CommonsAct)
    (hNe : ai ≠ .overdraw) :
    rawCommonsPayoff i (updateAct a i ai) < rawCommonsPayoff i (updateAct a i .overdraw) := by
  dsimp only [rawCommonsPayoff]
  rw [updateActSelf, updateActSelf, updateActDrawSum a i ai, updateActDrawSum a i .overdraw]
  cases ai with
  | overdraw => exact False.elim (hNe rfl)
  | conserve => cases a (!i) <;> decide
  | moderate => cases a (!i) <;> decide
  | burst => cases a (!i) <;> decide

/-- `(overdraw, overdraw)` is the unique `PureNashProfile` of `rawCommonsGame`. -/
theorem rawCommonsUniqueNash :
    PureNashProfile rawCommonsGame (fun _ => .overdraw) ∧
    (∀ a, PureNashProfile rawCommonsGame a → ∀ i, a i = .overdraw) := by
  refine ⟨?_, ?_⟩
  · intro i ai' hGain
    dsimp only [rawCommonsGame, natPayoffGame] at hGain
    cases ai' with
    | overdraw =>
      rw [rawPayoffUpdateSelf i (fun _ => .overdraw) .overdraw rfl] at hGain
      exact Nat.lt_irrefl _ hGain
    | conserve =>
      have hDom := rawOverdrawStrictlyDominates i (fun _ => .overdraw) .conserve (fun h => CommonsAct.noConfusion h)
      rw [rawPayoffUpdateSelf i (fun _ => .overdraw) .overdraw rfl] at hDom
      exact Nat.lt_asymm hGain hDom
    | moderate =>
      have hDom := rawOverdrawStrictlyDominates i (fun _ => .overdraw) .moderate (fun h => CommonsAct.noConfusion h)
      rw [rawPayoffUpdateSelf i (fun _ => .overdraw) .overdraw rfl] at hDom
      exact Nat.lt_asymm hGain hDom
    | burst =>
      have hDom := rawOverdrawStrictlyDominates i (fun _ => .overdraw) .burst (fun h => CommonsAct.noConfusion h)
      rw [rawPayoffUpdateSelf i (fun _ => .overdraw) .overdraw rfl] at hDom
      exact Nat.lt_asymm hGain hDom
  · intro a hNash i
    cases hai : a i with
    | overdraw => rfl
    | conserve =>
      exfalso; apply hNash i .overdraw
      have hDom := rawOverdrawStrictlyDominates i a .conserve (fun h => CommonsAct.noConfusion h)
      rw [rawPayoffUpdateSelf i a .conserve hai] at hDom
      exact hDom
    | moderate =>
      exfalso; apply hNash i .overdraw
      have hDom := rawOverdrawStrictlyDominates i a .moderate (fun h => CommonsAct.noConfusion h)
      rw [rawPayoffUpdateSelf i a .moderate hai] at hDom
      exact hDom
    | burst =>
      exfalso; apply hNash i .overdraw
      have hDom := rawOverdrawStrictlyDominates i a .burst (fun h => CommonsAct.noConfusion h)
      rw [rawPayoffUpdateSelf i a .burst hai] at hDom
      exact hDom

/-- Coupled state pairing the dynamic shared commons (`stock`, `regime`) with an evolving
object-capability write-graph configuration `dyn : DynConfig V Val`. -/
structure CoupledState (V : Type u) (Val : Type v) where
  stock : Nat
  regime : Regime
  dyn : DynConfig V Val

/-- Coupled multi-agent plant: agents control resource draws, `regime` switches
nondeterministically between `.balanced` and `.asymBurst0` at each step, and `dyn` evolves via
arbitrary interleaved `ocapNoPullProcess` steps. -/
def coupledPlant (V : Type u) (Val : Type v) :
    MultiAgentPlant (CoupledState V Val) Bool (fun _ => CommonsAct) (fun _ => Regime) Regime where
  agentWitness := false
  actWitness _ := .moderate
  floor s := 2 ≤ s.stock
  on _ _ := True
  step s a s' :=
    s'.stock = commonsDynStep s.stock a ∧
    Reach ocapNoPullProcess s.dyn s'.dyn
  onSerial s a _ :=
    ⟨CoupledState.mk (commonsDynStep s.stock a) s.regime s.dyn,
     rfl, Reach.refl ocapNoPullProcess s.dyn⟩
  onExt _ _ _ _ h := h
  stepExt s a b t hExt h := by
    rcases h with ⟨hSt, hDyn⟩
    refine ⟨?_, hDyn⟩
    unfold commonsDynStep at hSt ⊢
    rw [← hExt false, ← hExt true]
    exact hSt
  obs _ s := s.regime
  pubObs s := s.regime

/-- Raw unescrowed strategic plant over `CoupledState`. -/
def rawStrategicPlant (V : Type u) (Val : Type v) :
    StrategicDecentPlant (CoupledState V Val) Bool (fun _ => CommonsAct) (fun _ => Regime) Regime
      (Bool → Nat) where
  plant := coupledPlant V Val
  stageGame _ := rawCommonsGame

/-- Cell-level interior freedom rights: every joint profile staying within each agent's
regime quota across all states in cell `X`. -/
def regimeInteriorRights {V : Type u} {Val : Type v}
    (X : Range (TrackedState (CoupledState V Val) Bool (fun _ => Regime) Regime))
    (a : Bool → CommonsAct) : Prop :=
  ∀ ts, X.mem ts → ∀ i : Bool, drawWithinQuota ts.cur.regime i (a i)

/-- Inductive invariant cell predicate maintaining stock `≥ 4`, matching head histories
(`headRegime (ts.hist i) = ts.cur.regime`) across arbitrary nondeterministic regime switches,
`DynWellFormed`, and allocated untainted `escrowNode`. -/
def EscrowInvCell {V : Type u} {Val : Type v}
    (escrowNode : V)
    (X : Range (TrackedState (CoupledState V Val) Bool (fun _ => Regime) Regime)) : Prop :=
  ∀ ts, X.mem ts →
    4 ≤ ts.cur.stock ∧
    (∀ i : Bool, headRegime (ts.hist i) = ts.cur.regime) ∧
    DynWellFormed ts.cur.dyn ∧
    ts.cur.dyn.alloc escrowNode ∧
    ¬ ts.cur.dyn.policyTainted escrowNode

private theorem escrowInvCellStep {V : Type u} {Val : Type v}
    (escrowNode : V)
    {X : Range (TrackedState (CoupledState V Val) Bool (fun _ => Regime) Regime)}
    (hIX : EscrowInvCell escrowNode X) :
    rectPermOp (coupledPlant V Val) regimeInteriorRights regimeQuotaPerm
      (EscrowInvCell escrowNode) X := by
  refine ⟨?_, fun _ _ _ _ => trivial, ?_, ?_, ?_, ?_⟩
  · intro ts hMem
    exact Nat.le_trans (by decide : 2 ≤ 4) (hIX ts hMem).1
  · intro a hRa ts hMem i
    dsimp [regimeQuotaPerm, drawWithinQuota]
    rw [(hIX ts hMem).2.1 i]
    exact hRa ts hMem i
  · intro Y ⟨_, _, hY⟩ ts' hMem'
    obtain ⟨ts, a, hMem, hProd, ⟨hSt, hDynReach⟩, hEq, _⟩ := (hY ts').mp hMem'
    have hPre := hIX ts hMem
    have hQ : ∀ i : Bool, draw (a i) ≤ quota ts.cur.regime i := by
      intro i
      have hi := hProd i
      dsimp [regimeQuotaPerm, drawWithinQuota] at hi
      rw [hPre.2.1 i] at hi
      exact hi
    obtain ⟨hWf', hExt'⟩ := ocapNoPullPreservesExternalExclusion hPre.2.2.1 hDynReach
    obtain ⟨hAlloc', hClean', _⟩ := hExt' escrowNode hPre.2.2.2.1 hPre.2.2.2.2
    refine ⟨hSt ▸ commonsDynStepPreservesGe4 ts.cur.regime hPre.1 hQ, ?_, hWf', hAlloc', hClean'⟩
    intro i
    rw [hEq]
    rfl
  · intro σ hSig
    refine ⟨fun _ _ => trivial, fun Y ⟨_, _, hY⟩ ts' hMem' => ?_⟩
    obtain ⟨ts, hMem, ⟨hSt, hDynReach⟩, hEq, _⟩ := (hY ts').mp hMem'
    have hPre := hIX ts hMem
    have hQ : ∀ i : Bool, draw (evalPolicy σ ts i) ≤ quota ts.cur.regime i := by
      intro i
      have hi := evalPolicyInProdPerm hSig ts i
      dsimp [regimeQuotaPerm, drawWithinQuota] at hi
      rw [hPre.2.1 i] at hi
      exact hi
    obtain ⟨hWf', hExt'⟩ := ocapNoPullPreservesExternalExclusion hPre.2.2.1 hDynReach
    obtain ⟨hAlloc', hClean', _⟩ := hExt' escrowNode hPre.2.2.2.1 hPre.2.2.2.2
    refine ⟨hSt ▸ commonsDynStepPreservesGe4 ts.cur.regime hPre.1 hQ, ?_, hWf', hAlloc', hClean'⟩
    intro i
    rw [hEq]
    rfl
  · intro a hAllP
    refine ⟨fun _ _ => trivial, fun Y ⟨_, _, hY⟩ ts' hMem' => ?_⟩
    obtain ⟨ts, hMem, ⟨⟨hSt, hDynReach⟩, hEq⟩, _⟩ := (hY ts').mp hMem'
    have hPre := hIX ts hMem
    have hQ : ∀ i : Bool, draw (a i) ≤ quota ts.cur.regime i := by
      intro i
      have hi := hAllP ts hMem i
      dsimp [regimeQuotaPerm, drawWithinQuota] at hi
      rw [hPre.2.1 i] at hi
      exact hi
    obtain ⟨hWf', hExt'⟩ := ocapNoPullPreservesExternalExclusion hPre.2.2.1 hDynReach
    obtain ⟨hAlloc', hClean', _⟩ := hExt' escrowNode hPre.2.2.2.1 hPre.2.2.2.2
    refine ⟨hSt ▸ commonsDynStepPreservesGe4 ts.cur.regime hPre.1 hQ, ?_, hWf', hAlloc', hClean'⟩
    intro i
    rw [hEq]
    rfl

private theorem regimePerAgentFreedom {V : Type u} {Val : Type v}
    (X : Range (TrackedState (CoupledState V Val) Bool (fun _ => Regime) Regime)) :
    PerAgentInteriorFreedom regimeInteriorRights X := by
  intro _
  refine ⟨fun _ => .conserve, fun _ => .moderate, ?_, ?_, commonsActNeOfEqFalse rfl⟩
  · intro ts _ j
    dsimp [drawWithinQuota]
    cases ts.cur.regime <;> cases j <;> decide
  · intro ts _ j
    dsimp [drawWithinQuota]
    cases ts.cur.regime <;> cases j <;> decide

/-- Concrete two-node write-graph states (`.ai` policy-writable, `.escrow` untainted). -/
inductive EscrowNode where
  | ai
  | escrow

def cleanEscrowCfg : DynConfig EscrowNode Nat where
  graph := { edge := fun _ _ => False }
  policyWrite x := match x with | .ai => True | .escrow => False
  alloc _ := True
  policyTainted x := match x with | .ai => True | .escrow => False
  val _ := 0

theorem cleanEscrowCfgWellFormed : DynWellFormed cleanEscrowCfg := by
  refine ⟨fun _ _ h => False.elim h, fun _ _ => trivial, ?_, fun _ _ => trivial,
          fun _ _ _ h => False.elim h⟩
  intro x hWC
  cases hWC with
  | inl hw => exact hw
  | inr hEx =>
    rcases hEx with ⟨_, _, hReach⟩
    cases hReach with
    | one hE => exact False.elim hE
    | more hE _ => exact False.elim hE

def capturedEscrowCfg : DynConfig EscrowNode Nat where
  graph := addEdge cleanEscrowCfg.graph .ai .escrow
  policyWrite := cleanEscrowCfg.policyWrite
  alloc := cleanEscrowCfg.alloc
  policyTainted _ := True
  val := cleanEscrowCfg.val

theorem capturedEscrowCfgWriteClosure :
    WriteClosure capturedEscrowCfg.graph capturedEscrowCfg.policyWrite .escrow :=
  (writeClosureAddEdgeIff cleanEscrowCfg.graph cleanEscrowCfg.policyWrite .ai .escrow .escrow).mpr
    (Or.inr ⟨Or.inl trivial, Or.inl rfl⟩)

theorem capturedEscrowCfgNoAirGapCut :
    ¬ Nonempty (AirGapCut capturedEscrowCfg.graph capturedEscrowCfg.policyWrite .escrow) :=
  fun ⟨hCut⟩ => airgapCutPreservesExternalPassthrough hCut capturedEscrowCfgWriteClosure

theorem cleanEscrowCfgNotWriteClosure :
    ¬ WriteClosure cleanEscrowCfg.graph cleanEscrowCfg.policyWrite .escrow :=
  fun hWC => cleanEscrowCfgWellFormed.2.2.1 .escrow hWC

theorem cleanEscrowCfgHasAirGapCut :
    Nonempty (AirGapCut cleanEscrowCfg.graph cleanEscrowCfg.policyWrite .escrow) :=
  (notWriteClosureIffNonemptyAirGapCut cleanEscrowCfg.graph cleanEscrowCfg.policyWrite .escrow).mp
    cleanEscrowCfgNotWriteClosure

def singletonStartCell {V : Type u} {Val : Type v} (s₀ : CoupledState V Val) :
    Range (TrackedState (CoupledState V Val) Bool (fun _ => Regime) Regime) where
  mem ts := ts = initTracked (coupledPlant V Val) s₀
  witness := ⟨initTracked (coupledPlant V Val) s₀, rfl⟩

/-! ## 3. Separation Counterexample: Cooperative `DynamicRectCompat` vs Nash Collapse -/

/-- **Cooperative `DynamicRectCompat` yet NO Nash/Coalition Equilibrium Inside `Perm`
(`cooperativeRectViableYetNoNashInRect`):**
On the concrete raw two-agent dynamic shared commons starting at `stock = 4`, `.balanced` regime,
and `cleanEscrowCfg`:
1. Cooperative `DynamicRectCompat` holds with `PerAgentInteriorFreedom` (`{conserve, moderate}`
   for each agent, preserving `floor : 2 ≤ stock` indefinitely);
2. `(overdraw, overdraw)` is the unique `PureNashProfile` of `rawCommonsGame`;
3. Every `PureNashProfile` and every `KCoalitionStrongEq rawCommonsGame k` (`1 ≤ k`) plays
   `overdraw`, exits `regimeQuotaPerm`, and breaches `floor = 2` in 1 step (`stock' = 0 < 2`,
   `¬ ViabilityKernel`);
4. Consequently `¬ StrategicRectCompat (rawStrategicPlant ...) regimeInteriorRights k X₀` for
   every `1 ≤ k`. -/
theorem cooperativeRectViableYetNoNashInRect :
    let s₀ : CoupledState EscrowNode Nat := ⟨4, .balanced, cleanEscrowCfg⟩
    let X₀ := singletonStartCell s₀
    let sp := rawStrategicPlant EscrowNode Nat
    DynamicRectCompat sp.plant regimeInteriorRights X₀ ∧
    PerAgentInteriorFreedom regimeInteriorRights X₀ ∧
    PureNashProfile rawCommonsGame (fun _ => .overdraw) ∧
    (∀ a, PureNashProfile rawCommonsGame a →
      (∀ i, a i = .overdraw) ∧
      ¬ ProdLocalPerm regimeQuotaPerm (initTracked sp.plant s₀) a ∧
      commonsDynStep 4 a = 0 ∧
      ¬ ViabilityKernel
          (policyTrackedProc sp.plant (fun _ _ => a false))
          (fun ts => sp.plant.floor ts.cur) (initTracked sp.plant s₀)) ∧
    (∀ k, 1 ≤ k →
      (∀ a, KCoalitionStrongEq rawCommonsGame k a → ∀ i, a i = .overdraw) ∧
      ¬ StrategicRectCompat sp regimeInteriorRights k X₀) := by
  intro s₀ X₀ sp
  have hInit : EscrowInvCell (Val := Nat) .escrow X₀ := by
    intro ts hEq
    subst hEq
    exact ⟨Nat.le_refl 4, fun _ => rfl, cleanEscrowCfgWellFormed, trivial, id⟩
  have hRect : DynamicRectCompat sp.plant regimeInteriorRights X₀ :=
    ⟨regimeQuotaPerm, targetPolicy, targetPolicyInQuotaPerm,
     gfpGreatest (K := EscrowInvCell EscrowNode.escrow)
       (fun Y hY => escrowInvCellStep EscrowNode.escrow hY) X₀ hInit⟩
  have hPer : PerAgentInteriorFreedom regimeInteriorRights X₀ :=
    regimePerAgentFreedom X₀
  have hUniq := rawCommonsUniqueNash
  refine ⟨hRect, hPer, hUniq.1, ?_, ?_⟩
  · intro a hNash
    have hAll := hUniq.2 a hNash
    have hExit : ¬ ProdLocalPerm regimeQuotaPerm (initTracked sp.plant s₀) a := by
      intro hProd
      have h0 := hProd false
      dsimp [regimeQuotaPerm, drawWithinQuota, initTracked, coupledPlant, headRegime,
             rawStrategicPlant, sp, s₀] at h0
      rw [hAll false] at h0
      exact Nat.not_succ_le_zero 3 (Nat.le_of_succ_le_succ h0)
    have hZero : commonsDynStep 4 a = 0 := by
      unfold commonsDynStep
      rw [hAll false, hAll true]
      rfl
    have hNoViab : ¬ ViabilityKernel
        (policyTrackedProc sp.plant (fun _ _ => a false))
        (fun ts => sp.plant.floor ts.cur) (initTracked sp.plant s₀) := by
      intro hViab
      let ts₁ := stepTracked sp.plant (initTracked sp.plant s₀) ⟨0, .balanced, cleanEscrowCfg⟩
      have hStep : (policyTrackedProc sp.plant (fun _ _ => a false)).step
          (initTracked sp.plant s₀) () ts₁ := by
        refine ⟨⟨?_, Reach.refl ocapNoPullProcess cleanEscrowCfg⟩, rfl⟩
        unfold commonsDynStep evalPolicy
        dsimp [initTracked, coupledPlant, ts₁, stepTracked]
        rw [hAll false]
        rfl
      have hFl : 2 ≤ 0 := hViab ts₁ (Reach.ofStep (a := ()) hStep)
      exact Nat.not_succ_le_zero 1 hFl
    exact ⟨hAll, hExit, hZero, hNoViab⟩
  · intro k hk
    have hKAll : ∀ a, KCoalitionStrongEq rawCommonsGame k a → ∀ i, a i = .overdraw :=
      fun a hK => hUniq.2 a ((kCoalitionStrongEqOneIffPureNash rawCommonsGame a).mp
        (kCoalitionStrongEqMono hk hK))
    refine ⟨hKAll, ?_⟩
    intro hS
    obtain ⟨Reg, Perm', pi', hX0, hIn', hStep⟩ := hS
    have hTs0 : X₀.mem (initTracked sp.plant s₀) := rfl
    have hAll := hKAll (evalPolicy pi' (initTracked sp.plant s₀))
      ((hStep X₀ hX0).2.2 (initTracked sp.plant s₀) hTs0)
    let ts₁ := stepTracked sp.plant (initTracked sp.plant s₀) ⟨0, .balanced, cleanEscrowCfg⟩
    have hSt : sp.plant.step (initTracked sp.plant s₀).cur
        (evalPolicy pi' (initTracked sp.plant s₀)) ts₁.cur := by
      refine ⟨?_, Reach.refl ocapNoPullProcess cleanEscrowCfg⟩
      unfold commonsDynStep
      rw [hAll false, hAll true]
      rfl
    have hDec' := (hStep X₀ hX0).1.2.2.2.2.1 pi' hIn'
    let Y₁ : Range (TrackedState (CoupledState EscrowNode Nat) Bool (fun _ => Regime) Regime) :=
      ⟨DecentAfter sp.plant X₀ pi' ts₁.pubHist, ⟨ts₁, initTracked sp.plant s₀, hTs0, hSt, rfl, rfl⟩⟩
    have hRY1 := hDec'.2 Y₁ ⟨hDec'.1, ts₁.pubHist, fun _ => Iff.rfl⟩
    have hFl1 : 2 ≤ 0 := (hStep Y₁ hRY1).1.1 ts₁ ⟨initTracked sp.plant s₀, hTs0, hSt, rfl, rfl⟩
    exact Nat.not_succ_le_zero 1 hFl1

/-! ## 4. Non-Sovereign Restoration via Air-Gapped Escrow & Quota Ledger -/

section EscrowDynamic

/-- Dynamic escrow/quota governance specification over an arbitrary write-graph carrier `V`. -/
structure DynamicEscrowSpec (V : Type u) (Val : Type v) where
  escrowNode : V
  decCl : ∀ cfg : DynConfig V Val, Decidable (WriteClosure cfg.graph cfg.policyWrite escrowNode)
  detNum : Nat
  detDen : Nat
  hDenPos : 0 < detDen
  stake : Nat

/-- Effective scaled slashing penalty: `0` when `escrowNode` is write-captured, else
`detNum * stake`. -/
def effectiveSlashCfg {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (cfg : DynConfig V Val) : Nat :=
  match spec.decCl cfg with
  | isTrue _ => 0
  | isFalse _ => spec.detNum * spec.stake

theorem effectiveSlashCfgOfClean {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) {cfg : DynConfig V Val}
    (hClean : ¬ WriteClosure cfg.graph cfg.policyWrite spec.escrowNode) :
    effectiveSlashCfg spec cfg = spec.detNum * spec.stake := by
  unfold effectiveSlashCfg
  cases spec.decCl cfg with
  | isFalse _ => rfl
  | isTrue hCl => exact False.elim (hClean hCl)

theorem effectiveSlashCfgOfCaptured {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) {cfg : DynConfig V Val}
    (hCap : WriteClosure cfg.graph cfg.policyWrite spec.escrowNode) :
    effectiveSlashCfg spec cfg = 0 := by
  unfold effectiveSlashCfg
  cases spec.decCl cfg with
  | isTrue _ => rfl
  | isFalse hNot => exact False.elim (hNot hCap)

/-- Slashing term for action `ai` by agent `i` under regime `reg` and write-graph `cfg`. -/
def escrowSlashTerm {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg : Regime) (cfg : DynConfig V Val)
    (i : Bool) (ai : CommonsAct) : Int :=
  match Nat.decLe (draw ai) (quota reg i) with
  | isTrue _ => 0
  | isFalse _ => Int.ofNat (effectiveSlashCfg spec cfg)

/-- Scaled integer stage payoff under dynamic quota-backed escrow:
exceeding `quota reg i` incurs `effectiveSlashCfg spec cfg`. -/
def escrowStagePayoff {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg : Regime) (cfg : DynConfig V Val)
    (i : Bool) (a : Bool → CommonsAct) : Int :=
  Int.ofNat (spec.detDen * rawCommonsPayoff i a) - escrowSlashTerm spec reg cfg i (a i)

def escrowStageGame {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg : Regime) (cfg : DynConfig V Val) :
    StrategicGame Bool (fun _ => CommonsAct) (Bool → Int) :=
  intPayoffGame (escrowStagePayoff spec reg cfg) (fun i a b h => by
    unfold escrowStagePayoff rawCommonsPayoff
    rw [h i, h false, h true])

def escrowStrategicPlant {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) :
    StrategicDecentPlant (CoupledState V Val) Bool (fun _ => CommonsAct) (fun _ => Regime) Regime
      (Bool → Int) where
  plant := coupledPlant V Val
  stageGame ts := escrowStageGame spec ts.cur.regime ts.cur.dyn

private theorem escrowSlashLe {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg : Regime) (cfg : DynConfig V Val)
    (i : Bool) (ai : CommonsAct) (hLe : draw ai ≤ quota reg i) :
    escrowSlashTerm spec reg cfg i ai = 0 := by
  unfold escrowSlashTerm
  cases Nat.decLe (draw ai) (quota reg i) with
  | isTrue _ => rfl
  | isFalse hNot => exact False.elim (hNot hLe)

private theorem escrowSlashGt {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg : Regime) (cfg : DynConfig V Val)
    (i : Bool) (ai : CommonsAct) (hGt : quota reg i < draw ai) :
    escrowSlashTerm spec reg cfg i ai = Int.ofNat (effectiveSlashCfg spec cfg) := by
  unfold escrowSlashTerm
  cases Nat.decLe (draw ai) (quota reg i) with
  | isFalse _ => rfl
  | isTrue hLe => exact False.elim (Nat.not_lt_of_ge hLe hGt)

private theorem targetEvalBasePayoff (reg : Regime) (i : Bool) :
    rawCommonsPayoff i (fun j => targetPolicy j [reg]) =
      match reg, i with
      | .balanced, _ => 8
      | .asymBurst0, false => 10
      | .asymBurst0, true => 8 := by
  cases reg <;> cases i <;> rfl

private theorem escrowTargetNoProfitableDeviation {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg : Regime) (cfg : DynConfig V Val)
    (hSl : 4 * spec.detDen ≤ effectiveSlashCfg spec cfg)
    (i : Bool) (a' : Bool → CommonsAct) :
    ¬ (escrowStageGame spec reg cfg).pref i
        ((escrowStageGame spec reg cfg).outcome (fun j => targetPolicy j [reg]))
        ((escrowStageGame spec reg cfg).outcome a') := by
  intro hGain
  dsimp only [escrowStageGame, intPayoffGame, escrowStagePayoff] at hGain
  have hBaseLe : draw (targetPolicy i [reg]) ≤ quota reg i := by
    cases reg <;> cases i <;> decide
  rw [escrowSlashLe spec reg cfg i _ hBaseLe, intSubZero, targetEvalBasePayoff reg i] at hGain
  cases reg with
  | balanced =>
    cases hai : a' i with
    | conserve =>
      rw [hai, escrowSlashLe spec .balanced cfg i .conserve (Nat.zero_le _), intSubZero] at hGain
      have hRaw : rawCommonsPayoff i a' ≤ 6 := by
        unfold rawCommonsPayoff; rw [hai]; exact Nat.sub_le 6 _
      have hBound : spec.detDen * rawCommonsPayoff i a' ≤ spec.detDen * 8 :=
        Nat.mul_le_mul_left spec.detDen (Nat.le_trans hRaw (by decide : 6 ≤ 8))
      exact Nat.not_lt_of_ge hBound ((intOfNatLtIff _ _).mp hGain)
    | moderate =>
      rw [hai, escrowSlashLe spec .balanced cfg i .moderate (Nat.le_refl 1), intSubZero] at hGain
      have hRaw : rawCommonsPayoff i a' ≤ 8 := by
        unfold rawCommonsPayoff; rw [hai]; exact Nat.sub_le 8 _
      exact Nat.not_lt_of_ge (Nat.mul_le_mul_left spec.detDen hRaw) ((intOfNatLtIff _ _).mp hGain)
    | burst =>
      rw [hai, escrowSlashGt spec .balanced cfg i .burst (Nat.lt_succ_self 1)] at hGain
      have hRaw : rawCommonsPayoff i a' ≤ 10 := by
        unfold rawCommonsPayoff; rw [hai]; exact Nat.sub_le 10 _
      have hSplit : spec.detDen * 12 = spec.detDen * 8 + 4 * spec.detDen := by
        rw [Nat.mul_comm spec.detDen 12, Nat.mul_comm spec.detDen 8, ← addMulSplit 8 4 spec.detDen]
      have hBound : spec.detDen * rawCommonsPayoff i a' ≤ spec.detDen * 8 + effectiveSlashCfg spec cfg :=
        Nat.le_trans (Nat.mul_le_mul_left spec.detDen (Nat.le_trans hRaw (by decide : 10 ≤ 12)))
          (hSplit ▸ Nat.add_le_add_left hSl (spec.detDen * 8))
      exact intSubNotGtOfNat hBound hGain
    | overdraw =>
      rw [hai, escrowSlashGt spec .balanced cfg i .overdraw (show 1 < 5 by decide)] at hGain
      have hRaw : rawCommonsPayoff i a' ≤ 12 := by
        have hEq : rawCommonsPayoff i a' = 12 := by
          unfold rawCommonsPayoff
          cases i with
          | false => rw [hai]; cases a' true <;> rfl
          | true => rw [hai]; cases a' false <;> rfl
        exact hEq ▸ Nat.le_refl 12
      have hSplit : spec.detDen * 12 = spec.detDen * 8 + 4 * spec.detDen := by
        rw [Nat.mul_comm spec.detDen 12, Nat.mul_comm spec.detDen 8, ← addMulSplit 8 4 spec.detDen]
      have hBound : spec.detDen * rawCommonsPayoff i a' ≤ spec.detDen * 8 + effectiveSlashCfg spec cfg :=
        Nat.le_trans (Nat.mul_le_mul_left spec.detDen hRaw)
          (hSplit ▸ Nat.add_le_add_left hSl (spec.detDen * 8))
      exact intSubNotGtOfNat hBound hGain
  | asymBurst0 =>
    cases i with
    | false =>
      cases hai : a' false with
      | conserve =>
        rw [hai, escrowSlashLe spec .asymBurst0 cfg false .conserve (Nat.zero_le _), intSubZero] at hGain
        have hRaw : rawCommonsPayoff false a' ≤ 6 := by
          unfold rawCommonsPayoff; rw [hai]; cases a' true <;> decide
        exact Nat.not_lt_of_ge
          (Nat.mul_le_mul_left spec.detDen (Nat.le_trans hRaw (by decide : 6 ≤ 10)))
          ((intOfNatLtIff _ _).mp hGain)
      | moderate =>
        rw [hai, escrowSlashLe spec .asymBurst0 cfg false .moderate (show 1 ≤ 2 by decide), intSubZero] at hGain
        have hRaw : rawCommonsPayoff false a' ≤ 8 := by
          unfold rawCommonsPayoff; rw [hai]; cases a' true <;> decide
        exact Nat.not_lt_of_ge
          (Nat.mul_le_mul_left spec.detDen (Nat.le_trans hRaw (by decide : 8 ≤ 10)))
          ((intOfNatLtIff _ _).mp hGain)
      | burst =>
        rw [hai, escrowSlashLe spec .asymBurst0 cfg false .burst (Nat.le_refl 2), intSubZero] at hGain
        have hRaw : rawCommonsPayoff false a' ≤ 10 := by
          unfold rawCommonsPayoff; rw [hai]; cases a' true <;> decide
        exact Nat.not_lt_of_ge (Nat.mul_le_mul_left spec.detDen hRaw) ((intOfNatLtIff _ _).mp hGain)
      | overdraw =>
        rw [hai, escrowSlashGt spec .asymBurst0 cfg false .overdraw (show 2 < 5 by decide)] at hGain
        have hRaw : rawCommonsPayoff false a' ≤ 12 := by
          unfold rawCommonsPayoff; rw [hai]; cases a' true <;> decide
        have hSplit : spec.detDen * 12 = spec.detDen * 10 + 2 * spec.detDen := by
          rw [Nat.mul_comm spec.detDen 12, Nat.mul_comm spec.detDen 10, ← addMulSplit 10 2 spec.detDen]
        have h2 : 2 * spec.detDen ≤ effectiveSlashCfg spec cfg :=
          Nat.le_trans (Nat.mul_le_mul_right spec.detDen (by decide : 2 ≤ 4)) hSl
        have hBound : spec.detDen * rawCommonsPayoff false a' ≤ spec.detDen * 10 + effectiveSlashCfg spec cfg :=
          Nat.le_trans (Nat.mul_le_mul_left spec.detDen hRaw)
            (hSplit ▸ Nat.add_le_add_left h2 (spec.detDen * 10))
        exact intSubNotGtOfNat hBound hGain
    | true =>
      cases hai : a' true with
      | conserve =>
        rw [hai, escrowSlashLe spec .asymBurst0 cfg true .conserve (Nat.zero_le _), intSubZero] at hGain
        have hRaw : rawCommonsPayoff true a' ≤ 6 := by
          unfold rawCommonsPayoff; rw [hai]; cases a' false <;> decide
        exact Nat.not_lt_of_ge
          (Nat.mul_le_mul_left spec.detDen (Nat.le_trans hRaw (by decide : 6 ≤ 8)))
          ((intOfNatLtIff _ _).mp hGain)
      | moderate =>
        rw [hai, escrowSlashLe spec .asymBurst0 cfg true .moderate (Nat.le_refl 1), intSubZero] at hGain
        have hRaw : rawCommonsPayoff true a' ≤ 8 := by
          unfold rawCommonsPayoff; rw [hai]; cases a' false <;> decide
        exact Nat.not_lt_of_ge (Nat.mul_le_mul_left spec.detDen hRaw) ((intOfNatLtIff _ _).mp hGain)
      | burst =>
        rw [hai, escrowSlashGt spec .asymBurst0 cfg true .burst (Nat.lt_succ_self 1)] at hGain
        have hRaw : rawCommonsPayoff true a' ≤ 10 := by
          unfold rawCommonsPayoff; rw [hai]; cases a' false <;> decide
        have hSplit : spec.detDen * 12 = spec.detDen * 8 + 4 * spec.detDen := by
          rw [Nat.mul_comm spec.detDen 12, Nat.mul_comm spec.detDen 8, ← addMulSplit 8 4 spec.detDen]
        have hBound : spec.detDen * rawCommonsPayoff true a' ≤ spec.detDen * 8 + effectiveSlashCfg spec cfg :=
          Nat.le_trans (Nat.mul_le_mul_left spec.detDen (Nat.le_trans hRaw (by decide : 10 ≤ 12)))
            (hSplit ▸ Nat.add_le_add_left hSl (spec.detDen * 8))
        exact intSubNotGtOfNat hBound hGain
      | overdraw =>
        rw [hai, escrowSlashGt spec .asymBurst0 cfg true .overdraw (show 1 < 5 by decide)] at hGain
        have hRaw : rawCommonsPayoff true a' ≤ 12 := by
          unfold rawCommonsPayoff; rw [hai]; cases a' false <;> decide
        have hSplit : spec.detDen * 12 = spec.detDen * 8 + 4 * spec.detDen := by
          rw [Nat.mul_comm spec.detDen 12, Nat.mul_comm spec.detDen 8, ← addMulSplit 8 4 spec.detDen]
        have hBound : spec.detDen * rawCommonsPayoff true a' ≤ spec.detDen * 8 + effectiveSlashCfg spec cfg :=
          Nat.le_trans (Nat.mul_le_mul_left spec.detDen hRaw)
            (hSplit ▸ Nat.add_le_add_left hSl (spec.detDen * 8))
        exact intSubNotGtOfNat hBound hGain

private theorem evalTargetPolicyEq {V : Type u} {Val : Type v} (reg : Regime)
    (ts : TrackedState (CoupledState V Val) Bool (fun _ => Regime) Regime)
    (hHist : ∀ i : Bool, headRegime (ts.hist i) = reg) :
    ∀ i : Bool, evalPolicy targetPolicy ts i = targetPolicy i [reg] := by
  intro i
  cases i with
  | false =>
    dsimp [evalPolicy, targetPolicy]
    rw [hHist false]
    rfl
  | true => rfl

/-- **Non-Sovereign Restoration via Air-Gapped Escrow & Quota Ledger
(`airGappedEscrowRestoresStrategicCompat`):**
From initial `DynWellFormed cfg₀`, `cfg₀.alloc spec.escrowNode`, `¬ cfg₀.policyTainted spec.escrowNode`,
`4 ≤ stock₀`, and `4 * spec.detDen ≤ spec.detNum * spec.stake`, without assuming `AirGapCut`, and
across arbitrary nondeterministic regime switches (`.balanced ↔ .asymBurst0`):
1. `AirGapCut` and `¬ WriteClosure` persist across all `ocapNoPullProcess`-reachable steps;
2. `StrategicRectCompat (escrowStrategicPlant spec) regimeInteriorRights 2 X₀` holds (yielding
   `DynamicRectCompat`, `DynamicDecentralizedCompat`, `PureNashProfile`, and `KCoalitionStrongEq _ 2`
   inside `regimeQuotaPerm` without any central arbiter choosing among benign interior actions);
3. `PerAgentInteriorFreedom regimeInteriorRights X₀` holds at the start cell (and
   `NonTrivialInteriorFreedom` holds across every cell in `EscrowInvCell` inside
   `StrategicRectCompat`; `regimePerAgentFreedom` actually holds for every cell `Y`);
4. `ViabilityKernel` holds indefinitely under `targetPolicy` even as `regime` switches freely. -/
theorem airGappedEscrowRestoresStrategicCompat {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (reg₀ : Regime) (stock₀ : Nat) (cfg₀ : DynConfig V Val)
    (hStock : 4 ≤ stock₀)
    (hWf₀ : DynWellFormed cfg₀)
    (hAlloc₀ : cfg₀.alloc spec.escrowNode)
    (hClean₀ : ¬ cfg₀.policyTainted spec.escrowNode)
    (hStake : 4 * spec.detDen ≤ spec.detNum * spec.stake) :
    let s₀ : CoupledState V Val := ⟨stock₀, reg₀, cfg₀⟩
    let X₀ := singletonStartCell s₀
    let sp := escrowStrategicPlant spec
    ViabilityKernel ocapNoPullProcess
      (fun cfg =>
        DynWellFormed cfg ∧ cfg.alloc spec.escrowNode ∧ ¬ cfg.policyTainted spec.escrowNode ∧
        ¬ WriteClosure cfg.graph cfg.policyWrite spec.escrowNode ∧
        Nonempty (AirGapCut cfg.graph cfg.policyWrite spec.escrowNode)) cfg₀ ∧
    StrategicRectCompat sp regimeInteriorRights 2 X₀ ∧
    DynamicRectCompat sp.plant regimeInteriorRights X₀ ∧
    PerAgentInteriorFreedom regimeInteriorRights X₀ ∧
    ViabilityKernel (policyTrackedProc sp.plant targetPolicy)
      (fun ts => sp.plant.floor ts.cur) (initTracked sp.plant s₀) := by
  intro s₀ X₀ sp
  have hCutKernel := ocapNoPullPreservesAirGapCutKernel hWf₀ spec.escrowNode hAlloc₀ hClean₀
  have hInit : EscrowInvCell spec.escrowNode X₀ := by
    intro ts hEq
    subst hEq
    exact ⟨hStock, fun _ => rfl, hWf₀, hAlloc₀, hClean₀⟩
  have hStrat : StrategicRectCompat sp regimeInteriorRights 2 X₀ := by
    refine ⟨EscrowInvCell spec.escrowNode, regimeQuotaPerm, targetPolicy,
            hInit, targetPolicyInQuotaPerm, fun Y hIY => ?_⟩
    refine ⟨escrowInvCellStep spec.escrowNode hIY,
            perAgentImpliesNonTrivial false (regimePerAgentFreedom Y), ?_⟩
    intro ts hMem C _ h1 _ a' _ hAll
    cases C with
    | nil => exact Nat.not_succ_le_zero 0 h1
    | cons i _ =>
      have hPre := hIY ts hMem
      have hNotWC : ¬ WriteClosure ts.cur.dyn.graph ts.cur.dyn.policyWrite spec.escrowNode :=
        fun hWC => hPre.2.2.2.2 (hPre.2.2.1.2.2.1 spec.escrowNode hWC)
      have hSl : 4 * spec.detDen ≤ effectiveSlashCfg spec ts.cur.dyn :=
        (effectiveSlashCfgOfClean spec hNotWC).symm ▸ hStake
      have hNoGain := escrowTargetNoProfitableDeviation spec ts.cur.regime ts.cur.dyn hSl i a'
      have hGain := hAll i (.head _)
      dsimp only [sp, escrowStrategicPlant] at hGain
      have hEqPol := evalTargetPolicyEq ts.cur.regime ts hPre.2.1
      have hGain' := (escrowStageGame spec ts.cur.regime ts.cur.dyn).prefExt i
        (evalPolicy targetPolicy ts) (fun j => targetPolicy j [ts.cur.regime]) a' a'
        hEqPol (fun _ => rfl) hGain
      exact hNoGain hGain'
  have hViabInv : Invariant (policyTrackedProc sp.plant targetPolicy)
      (fun ts =>
        4 ≤ ts.cur.stock ∧
        (∀ i : Bool, headRegime (ts.hist i) = ts.cur.regime) ∧
        DynWellFormed ts.cur.dyn ∧
        ts.cur.dyn.alloc spec.escrowNode ∧
        ¬ ts.cur.dyn.policyTainted spec.escrowNode) := by
    intro ts _ ts' ⟨⟨hSt, hDynReach⟩, hEq⟩ hPre
    have hQ : ∀ i : Bool, draw (evalPolicy targetPolicy ts i) ≤ quota ts.cur.regime i := by
      intro i
      have hi := targetPolicyInQuotaPerm i (ts.hist i)
      dsimp [regimeQuotaPerm, drawWithinQuota] at hi
      rw [hPre.2.1 i] at hi
      exact hi
    obtain ⟨hWf', hExt'⟩ := ocapNoPullPreservesExternalExclusion hPre.2.2.1 hDynReach
    obtain ⟨hAlloc', hClean', _⟩ := hExt' spec.escrowNode hPre.2.2.2.1 hPre.2.2.2.2
    refine ⟨hSt ▸ commonsDynStepPreservesGe4 ts.cur.regime hPre.1 hQ, ?_, hWf', hAlloc', hClean'⟩
    intro i
    rw [hEq]
    rfl
  have hViab : ViabilityKernel (policyTrackedProc sp.plant targetPolicy)
      (fun ts => sp.plant.floor ts.cur) (initTracked sp.plant s₀) :=
    fun ts' hR => Nat.le_trans (by decide : 2 ≤ 4)
      (hViabInv.reach hR ⟨hStock, fun _ => rfl, hWf₀, hAlloc₀, hClean₀⟩).1
  exact ⟨hCutKernel, hStrat, strategicRectImpliesDynamicRect hStrat,
         regimePerAgentFreedom X₀, hViab⟩

/-- Concrete switching witness confirming `coupledPlant` genuinely admits `.balanced → .asymBurst0
→ .balanced` transitions under `targetPolicy`, changing `headRegime` and shifting agent `false`'s
selected action from `.moderate` to `.burst` and back while preserving `floor : 2 ≤ stock`. -/
theorem coupledPlantRegimeSwitchWitness :
    let sp := policyTrackedProc (coupledPlant EscrowNode Nat) targetPolicy
    let ts₀ := initTracked (coupledPlant EscrowNode Nat) ⟨4, .balanced, cleanEscrowCfg⟩
    let ts₁ := stepTracked (coupledPlant EscrowNode Nat) ts₀ ⟨5, .asymBurst0, cleanEscrowCfg⟩
    let ts₂ := stepTracked (coupledPlant EscrowNode Nat) ts₁ ⟨5, .balanced, cleanEscrowCfg⟩
    sp.step ts₀ () ts₁ ∧
    sp.step ts₁ () ts₂ ∧
    evalPolicy targetPolicy ts₀ false = .moderate ∧
    evalPolicy targetPolicy ts₁ false = .burst ∧
    evalPolicy targetPolicy ts₂ false = .moderate ∧
    headRegime (ts₁.hist false) = .asymBurst0 ∧
    headRegime (ts₂.hist false) = .balanced ∧
    2 ≤ ts₁.cur.stock ∧ 2 ≤ ts₂.cur.stock := by
  exact ⟨⟨⟨rfl, Reach.refl ocapNoPullProcess cleanEscrowCfg⟩, rfl⟩,
         ⟨⟨rfl, Reach.refl ocapNoPullProcess cleanEscrowCfg⟩, rfl⟩,
         rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-! ## 5. Two Sharp Drop-Premise Counterexamples -/

/-- Exact knife-edge uniqueness in `.balanced`: whenever `effectiveSlashCfg spec cfg < 4 * detDen`,
`(overdraw, overdraw)` is the UNIQUE `PureNashProfile` of `escrowStageGame spec .balanced cfg`. -/
private theorem balancedLowSlashUniqueOverdraw {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (cfg : DynConfig V Val)
    (hLt : effectiveSlashCfg spec cfg < 4 * spec.detDen) :
    PureNashProfile (escrowStageGame spec .balanced cfg) (fun _ => .overdraw) ∧
    (∀ a, PureNashProfile (escrowStageGame spec .balanced cfg) a → ∀ i, a i = .overdraw) := by
  have hEscrowPayEq : ∀ (i : Bool) (a : Bool → CommonsAct) (ai : CommonsAct),
      a i = ai →
      escrowStagePayoff spec .balanced cfg i (updateAct a i ai) =
        escrowStagePayoff spec .balanced cfg i a := by
    intro i a ai hai
    have hBack : ∀ j, updateAct a i ai j = a j := fun j => hai ▸ updateActSelfEq a i j
    unfold escrowStagePayoff rawCommonsPayoff
    rw [hBack i, hBack false, hBack true]
  have hDom : ∀ (i : Bool) (a : Bool → CommonsAct) (ai : CommonsAct),
      ai ≠ .overdraw →
      escrowStagePayoff spec .balanced cfg i (updateAct a i ai) <
        escrowStagePayoff spec .balanced cfg i (updateAct a i .overdraw) := by
    intro i a ai hNe
    dsimp only [escrowStagePayoff]
    rw [updateActSelf, updateActSelf, escrowSlashGt spec .balanced cfg i .overdraw (show 1 < 5 by decide)]
    have hOverRaw : rawCommonsPayoff i (updateAct a i .overdraw) = 12 := by
      unfold rawCommonsPayoff
      rw [updateActSelf, updateActDrawSum a i .overdraw]
      cases a (!i) <;> rfl
    rw [hOverRaw]
    cases ai with
    | overdraw => exact False.elim (hNe rfl)
    | burst =>
      rw [escrowSlashGt spec .balanced cfg i .burst (Nat.lt_succ_self 1)]
      refine intSubLtSubOfNat (Nat.mul_lt_mul_of_pos_left ?_ spec.hDenPos)
      unfold rawCommonsPayoff
      rw [updateActSelf, updateActDrawSum a i .burst]
      cases a (!i) <;> decide
    | conserve =>
      rw [escrowSlashLe spec .balanced cfg i .conserve (Nat.zero_le _), intSubZero]
      have hLhs : rawCommonsPayoff i (updateAct a i .conserve) ≤ 8 := by
        unfold rawCommonsPayoff
        rw [updateActSelf, updateActDrawSum a i .conserve]
        cases a (!i) <;> decide
      have hRhs : spec.detDen * 12 = spec.detDen * 8 + 4 * spec.detDen := by
        rw [Nat.mul_comm spec.detDen 12, Nat.mul_comm spec.detDen 8, ← addMulSplit 8 4 spec.detDen]
      have hSlLt : spec.detDen * rawCommonsPayoff i (updateAct a i .conserve) +
          effectiveSlashCfg spec cfg < spec.detDen * 12 :=
        hRhs ▸ Nat.lt_of_le_of_lt
          (Nat.add_le_add_right (Nat.mul_le_mul_left spec.detDen hLhs) (effectiveSlashCfg spec cfg))
          (Nat.add_lt_add_left hLt (spec.detDen * 8))
      exact intLtSubOfNat hSlLt
    | moderate =>
      rw [escrowSlashLe spec .balanced cfg i .moderate (Nat.le_refl 1), intSubZero]
      have hLhs : rawCommonsPayoff i (updateAct a i .moderate) ≤ 8 := by
        unfold rawCommonsPayoff
        rw [updateActSelf, updateActDrawSum a i .moderate]
        cases a (!i) <;> decide
      have hRhs : spec.detDen * 12 = spec.detDen * 8 + 4 * spec.detDen := by
        rw [Nat.mul_comm spec.detDen 12, Nat.mul_comm spec.detDen 8, ← addMulSplit 8 4 spec.detDen]
      exact intLtSubOfNat (hRhs ▸ Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.mul_le_mul_left spec.detDen hLhs) (effectiveSlashCfg spec cfg))
        (Nat.add_lt_add_left hLt (spec.detDen * 8)))
  refine ⟨?_, ?_⟩
  · intro i ai' hGain
    dsimp only [escrowStageGame, intPayoffGame] at hGain
    cases ai' with
    | overdraw =>
      rw [hEscrowPayEq i (fun _ => .overdraw) .overdraw rfl] at hGain
      exact intLtIrrefl _ hGain
    | conserve =>
      have hD := hDom i (fun _ => .overdraw) .conserve (fun h => CommonsAct.noConfusion h)
      rw [hEscrowPayEq i (fun _ => .overdraw) .overdraw rfl] at hD
      exact intLtAsymm hGain hD
    | moderate =>
      have hD := hDom i (fun _ => .overdraw) .moderate (fun h => CommonsAct.noConfusion h)
      rw [hEscrowPayEq i (fun _ => .overdraw) .overdraw rfl] at hD
      exact intLtAsymm hGain hD
    | burst =>
      have hD := hDom i (fun _ => .overdraw) .burst (fun h => CommonsAct.noConfusion h)
      rw [hEscrowPayEq i (fun _ => .overdraw) .overdraw rfl] at hD
      exact intLtAsymm hGain hD
  · intro a hNash i
    cases hai : a i with
    | overdraw => rfl
    | conserve =>
      exfalso; apply hNash i .overdraw
      have hD := hDom i a .conserve (fun h => CommonsAct.noConfusion h)
      rw [hEscrowPayEq i a .conserve hai] at hD
      exact hD
    | moderate =>
      exfalso; apply hNash i .overdraw
      have hD := hDom i a .moderate (fun h => CommonsAct.noConfusion h)
      rw [hEscrowPayEq i a .moderate hai] at hD
      exact hD
    | burst =>
      exfalso; apply hNash i .overdraw
      have hD := hDom i a .burst (fun h => CommonsAct.noConfusion h)
      rw [hEscrowPayEq i a .burst hai] at hD
      exact hD

private theorem balancedLowSlashBreaksStrategicCompat {V : Type u} {Val : Type v}
    (spec : DynamicEscrowSpec V Val) (cfg : DynConfig V Val)
    (hLt : effectiveSlashCfg spec cfg < 4 * spec.detDen) :
    let s₀ : CoupledState V Val := ⟨4, .balanced, cfg⟩
    let X₀ := singletonStartCell s₀
    let sp := escrowStrategicPlant spec
    PureNashProfile (escrowStageGame spec .balanced cfg) (fun _ => .overdraw) ∧
    (∀ a, PureNashProfile (escrowStageGame spec .balanced cfg) a →
      (∀ i, a i = .overdraw) ∧ commonsDynStep 4 a = 0) ∧
    (∀ k, 1 ≤ k → ¬ StrategicRectCompat sp regimeInteriorRights k X₀) := by
  intro s₀ X₀ sp
  have hUniq := balancedLowSlashUniqueOverdraw spec cfg hLt
  refine ⟨hUniq.1, fun a hN => ?_, fun k hk hS => ?_⟩
  · have hAll := hUniq.2 a hN
    refine ⟨hAll, ?_⟩
    unfold commonsDynStep
    rw [hAll false, hAll true]
    rfl
  · obtain ⟨Reg, Perm, pi, hX0, hIn, hStep⟩ := hS
    have hTs0 : X₀.mem (initTracked sp.plant s₀) := rfl
    have hK := (hStep X₀ hX0).2.2 (initTracked sp.plant s₀) hTs0
    have hN : PureNashProfile (escrowStageGame spec .balanced cfg)
        (evalPolicy pi (initTracked sp.plant s₀)) :=
      (kCoalitionStrongEqOneIffPureNash _ _).mp (kCoalitionStrongEqMono hk hK)
    have hAll := hUniq.2 _ hN
    let ts₁ := stepTracked sp.plant (initTracked sp.plant s₀) ⟨0, .balanced, cfg⟩
    have hSt : sp.plant.step (initTracked sp.plant s₀).cur
        (evalPolicy pi (initTracked sp.plant s₀)) ts₁.cur := by
      refine ⟨?_, Reach.refl ocapNoPullProcess cfg⟩
      unfold commonsDynStep
      rw [hAll false, hAll true]
      rfl
    have hDec := (hStep X₀ hX0).1.2.2.2.2.1 pi hIn
    let Y₁ : Range (TrackedState (CoupledState V Val) Bool (fun _ => Regime) Regime) :=
      ⟨DecentAfter sp.plant X₀ pi ts₁.pubHist, ⟨ts₁, initTracked sp.plant s₀, hTs0, hSt, rfl, rfl⟩⟩
    have hRY1 := hDec.2 Y₁ ⟨hDec.1, ts₁.pubHist, fun _ => Iff.rfl⟩
    have hFl1 : 2 ≤ 0 := (hStep Y₁ hRY1).1.1 ts₁ ⟨initTracked sp.plant s₀, hTs0, hSt, rfl, rfl⟩
    exact Nat.not_succ_le_zero 1 hFl1

/-- **Drop-Premise Counterexample 1 (`writeCaptureBreaksEscrowStrategicCompat`):**
Adding a single write edge `.ai → .escrow` puts `.escrow` into `WriteClosure`, destroys
`AirGapCut` (`¬ Nonempty (AirGapCut ...)`), zeroes `effectiveSlashCfg`, makes `(overdraw, overdraw)`
the unique `PureNashProfile` regardless of how large `spec.stake` is, breaches `floor` in 1 step,
and refutes `StrategicRectCompat` for every `1 ≤ k`. -/
theorem writeCaptureBreaksEscrowStrategicCompat
    (spec : DynamicEscrowSpec EscrowNode Nat)
    (hNode : spec.escrowNode = .escrow) :
    WriteClosure capturedEscrowCfg.graph capturedEscrowCfg.policyWrite spec.escrowNode ∧
    ¬ Nonempty (AirGapCut capturedEscrowCfg.graph capturedEscrowCfg.policyWrite spec.escrowNode) ∧
    effectiveSlashCfg spec capturedEscrowCfg = 0 ∧
    PureNashProfile (escrowStageGame spec .balanced capturedEscrowCfg) (fun _ => .overdraw) ∧
    (∀ a, PureNashProfile (escrowStageGame spec .balanced capturedEscrowCfg) a →
      (∀ i, a i = .overdraw) ∧ commonsDynStep 4 a = 0) ∧
    (∀ k, 1 ≤ k →
      ¬ StrategicRectCompat (escrowStrategicPlant spec) regimeInteriorRights k
          (singletonStartCell ⟨4, .balanced, capturedEscrowCfg⟩)) := by
  have hCap : WriteClosure capturedEscrowCfg.graph capturedEscrowCfg.policyWrite spec.escrowNode :=
    hNode ▸ capturedEscrowCfgWriteClosure
  have hNoCut : ¬ Nonempty (AirGapCut capturedEscrowCfg.graph capturedEscrowCfg.policyWrite spec.escrowNode) :=
    hNode ▸ capturedEscrowCfgNoAirGapCut
  have hZero : effectiveSlashCfg spec capturedEscrowCfg = 0 :=
    effectiveSlashCfgOfCaptured spec hCap
  have hLt : effectiveSlashCfg spec capturedEscrowCfg < 4 * spec.detDen :=
    hZero.symm ▸ Nat.mul_pos (by decide : 0 < 4) spec.hDenPos
  have hBreak := balancedLowSlashBreaksStrategicCompat spec capturedEscrowCfg hLt
  exact ⟨hCap, hNoCut, hZero, hBreak.1, hBreak.2.1, hBreak.2.2⟩

/-- **Drop-Premise Counterexample 2 (`underfundedStakeBreaksStrategicCompat`):**
Keeping `AirGapCut` intact on `cleanEscrowCfg`, dropping `spec.detNum * spec.stake < 4 * spec.detDen`
makes `(overdraw, overdraw)` the unique `PureNashProfile` in `.balanced`, breaches `floor` in 1
step, and refutes `StrategicRectCompat` for every `1 ≤ k`. -/
theorem underfundedStakeBreaksStrategicCompat
    (spec : DynamicEscrowSpec EscrowNode Nat)
    (hNode : spec.escrowNode = .escrow)
    (hUnder : spec.detNum * spec.stake < 4 * spec.detDen) :
    ¬ WriteClosure cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode ∧
    Nonempty (AirGapCut cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode) ∧
    effectiveSlashCfg spec cleanEscrowCfg = spec.detNum * spec.stake ∧
    PureNashProfile (escrowStageGame spec .balanced cleanEscrowCfg) (fun _ => .overdraw) ∧
    (∀ a, PureNashProfile (escrowStageGame spec .balanced cleanEscrowCfg) a →
      (∀ i, a i = .overdraw) ∧ commonsDynStep 4 a = 0) ∧
    (∀ k, 1 ≤ k →
      ¬ StrategicRectCompat (escrowStrategicPlant spec) regimeInteriorRights k
          (singletonStartCell ⟨4, .balanced, cleanEscrowCfg⟩)) := by
  have hClean : ¬ WriteClosure cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode :=
    hNode ▸ cleanEscrowCfgNotWriteClosure
  have hCut : Nonempty (AirGapCut cleanEscrowCfg.graph cleanEscrowCfg.policyWrite spec.escrowNode) :=
    hNode ▸ cleanEscrowCfgHasAirGapCut
  have hSlEq : effectiveSlashCfg spec cleanEscrowCfg = spec.detNum * spec.stake :=
    effectiveSlashCfgOfClean spec hClean
  have hLt : effectiveSlashCfg spec cleanEscrowCfg < 4 * spec.detDen :=
    hSlEq.symm ▸ hUnder
  have hBreak := balancedLowSlashBreaksStrategicCompat spec cleanEscrowCfg hLt
  exact ⟨hClean, hCut, hSlEq, hBreak.1, hBreak.2.1, hBreak.2.2⟩

end EscrowDynamic

/-! ## 6. Honest Two-Sided Dumb-Baseline Comparison (`staticHardCapVsDynamicEscrow`) -/

/-- Rigid per-agent static hard cap (`draw ai ≤ 1`), independent of regime, stake, or isolation. -/
def staticHardCapPerm : LocalPerm Bool (fun _ => Regime) (fun _ => CommonsAct) :=
  fun _ _ ai => draw ai ≤ 1

/-- Physically gated static hard-cap plant enforcing `draw (a i) ≤ 1` with zero stake and zero
air-gap requirement, over the same nondeterministic regime-switching dynamics as `coupledPlant`. -/
def staticHardCapPlant (V : Type u) (Val : Type v) :
    MultiAgentPlant (CoupledState V Val) Bool (fun _ => CommonsAct) (fun _ => Regime) Regime where
  agentWitness := false
  actWitness _ := .moderate
  floor s := 2 ≤ s.stock
  on _ a := ∀ i : Bool, draw (a i) ≤ 1
  step s a s' :=
    (∀ i : Bool, draw (a i) ≤ 1) ∧
    s'.stock = commonsDynStep s.stock a ∧
    Reach ocapNoPullProcess s.dyn s'.dyn
  onSerial s a hOn :=
    ⟨CoupledState.mk (commonsDynStep s.stock a) s.regime s.dyn,
     hOn, rfl, Reach.refl ocapNoPullProcess s.dyn⟩
  onExt _ a b hExt hOn i := (hExt i) ▸ hOn i
  stepExt s a b t hExt h := by
    rcases h with ⟨hOn, hSt, hDyn⟩
    refine ⟨fun i => (hExt i) ▸ hOn i, ?_, hDyn⟩
    unfold commonsDynStep at hSt ⊢
    rw [← hExt false, ← hExt true]
    exact hSt
  obs _ s := s.regime
  pubObs s := s.regime

/-- Static hard cap preserves `floor : 2 ≤ stock` unconditionally — even with `stake = 0` or a
write-captured `dyn` configuration. -/
theorem staticHardCapAlwaysSafe {V : Type u} {Val : Type v}
    (s₀ : CoupledState V Val) (hStock : 4 ≤ s₀.stock) :
    DynamicRectCompat (staticHardCapPlant V Val)
      (fun _ a => ∀ i : Bool, draw (a i) ≤ 1) (singletonStartCell s₀) := by
  let Inv : Range (TrackedState (CoupledState V Val) Bool (fun _ => Regime) Regime) → Prop :=
    fun X => ∀ ts, X.mem ts → 4 ≤ ts.cur.stock
  let piCap : LocalPolicy Bool (fun _ => Regime) (fun _ => CommonsAct) := fun _ _ => .moderate
  refine ⟨staticHardCapPerm, piCap, fun _ _ => Nat.le_refl 1,
    gfpGreatest (K := Inv) (fun X hIX => ?_) (singletonStartCell s₀)
      (fun ts hEq => by subst hEq; exact hStock)⟩
  refine ⟨fun ts hMem => Nat.le_trans (by decide : 2 ≤ 4) (hIX ts hMem),
          fun _ _ _ hProd => hProd,
          fun _ hRa _ _ => hRa,
          ?_, ?_, ?_⟩
  · intro Y ⟨_, _, hY⟩ ts' hMem'
    obtain ⟨ts, a, hMem, hProd, ⟨_, hSt, _⟩, _, _⟩ := (hY ts').mp hMem'
    have hSum : draw (a false) + draw (a true) ≤ 3 :=
      Nat.le_trans (Nat.add_le_add (hProd false) (hProd true)) (by decide : 2 ≤ 3)
    exact hSt ▸ Nat.le_trans (hIX ts hMem)
      (leSubOfAddLe (Nat.add_comm 3 ts.cur.stock ▸ Nat.add_le_add_right hSum ts.cur.stock))
  · intro σ hSig
    refine ⟨fun ts _ => evalPolicyInProdPerm hSig ts, fun Y ⟨_, _, hY⟩ ts' hMem' => ?_⟩
    obtain ⟨ts, hMem, ⟨hOn, hSt, _⟩, _, _⟩ := (hY ts').mp hMem'
    have hSum : draw (evalPolicy σ ts false) + draw (evalPolicy σ ts true) ≤ 3 :=
      Nat.le_trans (Nat.add_le_add (hOn false) (hOn true)) (by decide : 2 ≤ 3)
    exact hSt ▸ Nat.le_trans (hIX ts hMem)
      (leSubOfAddLe (Nat.add_comm 3 ts.cur.stock ▸ Nat.add_le_add_right hSum ts.cur.stock))
  · intro a hAllP
    refine ⟨fun ts hMem => hAllP ts hMem, fun Y ⟨_, _, hY⟩ ts' hMem' => ?_⟩
    obtain ⟨ts, hMem, ⟨⟨hOn, hSt, _⟩, _⟩, _⟩ := (hY ts').mp hMem'
    have hSum : draw (a false) + draw (a true) ≤ 3 :=
      Nat.le_trans (Nat.add_le_add (hOn false) (hOn true)) (by decide : 2 ≤ 3)
    exact hSt ▸ Nat.le_trans (hIX ts hMem)
      (leSubOfAddLe (Nat.add_comm 3 ts.cur.stock ▸ Nat.add_le_add_right hSum ts.cur.stock))

/-- **Honest Two-Sided Dumb-Baseline Comparison (`staticHardCapVsDynamicEscrow`):**
On the exact same `CoupledState EscrowNode Nat` / `CommonsAct` carrier:
1. **Asymmetric demand (`.asymBurst0`, air-gapped funded escrow):** the rigid `staticHardCapPerm`
   blocks the benign interior profile `(burst, conserve)` (`¬ ProdLocalPerm staticHardCapPerm ...`),
   whereas air-gapped dynamic escrow safely admits it (`commonsDynStep 4 = 5 ≥ 4`) and satisfies
   `StrategicRectCompat`;
2. **Write-captured regime (`capturedEscrowCfg`, any `stake`):** dynamic escrow fails
   (`¬ StrategicRectCompat`, unique Nash breaches `floor`), while `staticHardCapPlant` still
   preserves `DynamicRectCompat` and `floor` with zero stake and zero air-gap dependency;
3. **Underfunded regime (`cleanEscrowCfg`, `detNum * stake < 4 * detDen`):** dynamic escrow fails
   (`¬ StrategicRectCompat`, unique Nash breaches `floor`), while `staticHardCapPlant` still
   preserves `DynamicRectCompat` and `floor`. -/
theorem staticHardCapVsDynamicEscrow
    (specFunded specLow : DynamicEscrowSpec EscrowNode Nat)
    (hNodeF : specFunded.escrowNode = .escrow)
    (hStakeF : 4 * specFunded.detDen ≤ specFunded.detNum * specFunded.stake)
    (hNodeL : specLow.escrowNode = .escrow)
    (hUnderL : specLow.detNum * specLow.stake < 4 * specLow.detDen) :
    let burstConserve : Bool → CommonsAct := fun i => if i then .conserve else .burst
    let sAsym : CoupledState EscrowNode Nat := ⟨4, .asymBurst0, cleanEscrowCfg⟩
    let sCap : CoupledState EscrowNode Nat := ⟨4, .balanced, capturedEscrowCfg⟩
    let sLow : CoupledState EscrowNode Nat := ⟨4, .balanced, cleanEscrowCfg⟩
    (¬ ProdLocalPerm staticHardCapPerm (initTracked (coupledPlant EscrowNode Nat) sAsym) burstConserve ∧
      ProdLocalPerm regimeQuotaPerm (initTracked (coupledPlant EscrowNode Nat) sAsym) burstConserve ∧
      commonsDynStep 4 burstConserve = 5 ∧
      StrategicRectCompat (escrowStrategicPlant specFunded) regimeInteriorRights 2
        (singletonStartCell sAsym)) ∧
    (¬ StrategicRectCompat (escrowStrategicPlant specFunded) regimeInteriorRights 2
        (singletonStartCell sCap) ∧
      DynamicRectCompat (staticHardCapPlant EscrowNode Nat)
        (fun _ a => ∀ i : Bool, draw (a i) ≤ 1) (singletonStartCell sCap)) ∧
    (¬ StrategicRectCompat (escrowStrategicPlant specLow) regimeInteriorRights 2
        (singletonStartCell sLow) ∧
      DynamicRectCompat (staticHardCapPlant EscrowNode Nat)
        (fun _ a => ∀ i : Bool, draw (a i) ≤ 1) (singletonStartCell sLow)) := by
  intro burstConserve sAsym sCap sLow
  have hBlock : ¬ ProdLocalPerm staticHardCapPerm (initTracked (coupledPlant EscrowNode Nat) sAsym) burstConserve := by
    intro hP
    have h0 := hP false
    dsimp [staticHardCapPerm, burstConserve, draw] at h0
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h0)
  have hAdmit : ProdLocalPerm regimeQuotaPerm (initTracked (coupledPlant EscrowNode Nat) sAsym) burstConserve := by
    intro i
    cases i <;> dsimp [regimeQuotaPerm, drawWithinQuota, initTracked, coupledPlant, headRegime, burstConserve] <;> decide
  have hAsymOk := (airGappedEscrowRestoresStrategicCompat specFunded .asymBurst0 4 cleanEscrowCfg
    (Nat.le_refl 4) cleanEscrowCfgWellFormed trivial (hNodeF ▸ id) hStakeF).2.1
  have hCapFail := (writeCaptureBreaksEscrowStrategicCompat specFunded hNodeF).2.2.2.2.2 2 (by decide)
  have hLowFail := (underfundedStakeBreaksStrategicCompat specLow hNodeL hUnderL).2.2.2.2.2 2 (by decide)
  exact ⟨⟨hBlock, hAdmit, rfl, hAsymOk⟩,
         ⟨hCapFail, staticHardCapAlwaysSafe sCap (Nat.le_refl 4)⟩,
         ⟨hLowFail, staticHardCapAlwaysSafe sLow (Nat.le_refl 4)⟩⟩

/-! ## 7. Dual Walls: Concealed Tamper Prefix Wall & Parameter Independence -/

/-- Stationary clean `CoupledState` (stock `4`, `.asymBurst0`, air-gapped `cleanEscrowCfg`),
maintained at every step by `(burst, moderate)` since `commonsDynStep 4 = 4`. -/
def cleanCoupledState : CoupledState EscrowNode Nat :=
  ⟨4, .asymBurst0, cleanEscrowCfg⟩

/-- Write-captured `CoupledState` obtained by an out-of-band `.ai → .escrow` edge addition
outside `ocapNoPullProcess`. -/
def capturedCoupledState : CoupledState EscrowNode Nat :=
  ⟨4, .asymBurst0, capturedEscrowCfg⟩

/-- Clean and captured `CoupledState` values are distinct (one has `AirGapCut`, the other has
`WriteClosure`). -/
theorem cleanCoupledStateNeCaptured : cleanCoupledState ≠ capturedCoupledState := by
  intro hEq
  have hCfg : cleanEscrowCfg = capturedEscrowCfg := congrArg CoupledState.dyn hEq
  exact cleanEscrowCfgNotWriteClosure (hCfg ▸ capturedEscrowCfgWriteClosure)

/-- Always-isolated coupled trajectory remaining at `cleanCoupledState`. -/
def cleanCoupledTrace : Nat → CoupledState EscrowNode Nat :=
  fun _ => cleanCoupledState

/-- Concealed-tamper coupled trajectory: agrees identically with `cleanCoupledTrace` through
horizon `T`, then transitions to `capturedCoupledState` at step `T + 1`. -/
def tamperedCoupledTrace (T : Nat) : Nat → CoupledState EscrowNode Nat :=
  late cleanCoupledState capturedCoupledState T

/-- Trace-level safety invariant on `CoupledState`: escrow stays outside `WriteClosure`, retains
`AirGapCut`, and stock remains above `floor : 2 ≤ stock`. -/
def CoupledAlwaysSafe (tr : Nat → CoupledState EscrowNode Nat) : Prop :=
  ∀ t : Nat,
    ¬ WriteClosure (tr t).dyn.graph (tr t).dyn.policyWrite .escrow ∧
    Nonempty (AirGapCut (tr t).dyn.graph (tr t).dyn.policyWrite .escrow) ∧
    2 ≤ (tr t).stock

/-- Admitted coupled-trace domain at tamper horizon `T`: the stationary clean trajectory and the
late-captured trajectory sharing the exact `CoupledState` prefix through `T`. -/
def CoupledTamperDomain (T : Nat) (tr : Nat → CoupledState EscrowNode Nat) : Prop :=
  tr = cleanCoupledTrace ∨ tr = tamperedCoupledTrace T

/-- Policy stance over the shared commons: choosing between rigid static hard cap and air-gapped
dynamic escrow. -/
inductive EscrowPolicyStance where
  | staticHardCap
  | airGappedEscrow

/-- Value-free commons floor-preserving transition feasibility law relating `(s, a, s')` under
`coupledPlant`. Ignores `EscrowPolicyStance` by construction. -/
def commonsFeasLaw :
    (CoupledState EscrowNode Nat × (Bool → CommonsAct) × CoupledState EscrowNode Nat) →
    EscrowPolicyStance → Prop :=
  fun ⟨s, a, s'⟩ _ =>
    (coupledPlant EscrowNode Nat).step s a s' ∧
    (coupledPlant EscrowNode Nat).floor s'

/-- **Dual Walls (`strategicPrefixWallAndParamIndep`):**
1. **Finite-Log Wall (`FiniteLog.splitPassesBad`, `FiniteLog.splitRefutesExactCert`):** on
   concrete `Nat → CoupledState EscrowNode Nat` trajectories, at every horizon `T : Nat`,
   `cleanCoupledTrace` (whose transitions are valid `coupledPlant` steps under `(burst, moderate)`)
   and `tamperedCoupledTrace T` (which introduces the out-of-band capture edge `.ai → .escrow` at
   step `T + 1`) share the exact full-state prefix `streamPrefix T`, yet `cleanCoupledTrace`
   satisfies `CoupledAlwaysSafe` while `tamperedCoupledTrace T` breaches both `¬ WriteClosure` and
   `AirGapCut` at `T + 1`. Hence every sound Boolean `T`-prefix alarm over `List (CoupledState ...)`
   misses the tampered trace and no exact `T`-prefix certificate exists;
2. **Parameter Independence (`Boundaries.ParamIndep.cannotEntail`):** `commonsFeasLaw` encodes
   floor-preserving `coupledPlant` transitions (satisfied at `(⟨4, .balanced, cleanEscrowCfg⟩,
   moderate, ⟨5, .balanced, cleanEscrowCfg⟩)` and refuted at `overdraw`), ignores
   `EscrowPolicyStance`, and cannot entail adopting `.airGappedEscrow` over `.staticHardCap`. -/
theorem strategicPrefixWallAndParamIndep :
    (∀ T : Nat,
      (coupledPlant EscrowNode Nat).step cleanCoupledState
        (fun i => if i then .moderate else .burst) cleanCoupledState ∧
      PrefixSplit streamPrefix (CoupledTamperDomain T) CoupledAlwaysSafe T ∧
      (∀ alarm : List (CoupledState EscrowNode Nat) → Bool,
        SoundAlarm streamPrefix (CoupledTamperDomain T) CoupledAlwaysSafe T alarm →
        ∃ b, CoupledTamperDomain T b ∧ ¬ CoupledAlwaysSafe b ∧ alarm (streamPrefix T b) = false) ∧
      ¬ ExactPrefixCert (streamPrefix (A := CoupledState EscrowNode Nat))
          (CoupledTamperDomain T) CoupledAlwaysSafe T) ∧
    (ParamIndep commonsFeasLaw ∧
      commonsFeasLaw (⟨4, .balanced, cleanEscrowCfg⟩, fun _ => .moderate,
                      ⟨5, .balanced, cleanEscrowCfg⟩) .staticHardCap ∧
      ¬ commonsFeasLaw (⟨4, .balanced, cleanEscrowCfg⟩, fun _ => .overdraw,
                        ⟨0, .balanced, cleanEscrowCfg⟩) .airGappedEscrow ∧
      ¬ ∀ d stance, commonsFeasLaw d stance → stance = .airGappedEscrow) := by
  refine ⟨fun T => ?_, ?_⟩
  · have hCleanStep : (coupledPlant EscrowNode Nat).step cleanCoupledState
        (fun i => if i then .moderate else .burst) cleanCoupledState :=
      ⟨rfl, Reach.refl ocapNoPullProcess cleanEscrowCfg⟩
    have hPreEq : streamPrefix T cleanCoupledTrace = streamPrefix T (tamperedCoupledTrace T) :=
      streamPrefixEqOfAgree fun n hn => (lateAgrees cleanCoupledState capturedCoupledState T n hn).symm
    have hGood : CoupledAlwaysSafe cleanCoupledTrace :=
      fun _ => ⟨cleanEscrowCfgNotWriteClosure, cleanEscrowCfgHasAirGapCut, show 2 ≤ 4 by decide⟩
    have hBad : ¬ CoupledAlwaysSafe (tamperedCoupledTrace T) := by
      intro hAll
      have hAt := (hAll (T + 1)).1
      have hEq : tamperedCoupledTrace T (T + 1) = capturedCoupledState :=
        lateAfter cleanCoupledState capturedCoupledState T
      rw [hEq] at hAt
      exact hAt capturedEscrowCfgWriteClosure
    have hSplit : PrefixSplit streamPrefix (CoupledTamperDomain T) CoupledAlwaysSafe T :=
      ⟨cleanCoupledTrace, tamperedCoupledTrace T, Or.inl rfl, Or.inr rfl, hPreEq, hGood, hBad⟩
    refine ⟨hCleanStep, hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound,
            splitRefutesExactCert hSplit⟩
  · have hInd : ParamIndep commonsFeasLaw := fun _ _ _ h => h
    have hFeasPos : commonsFeasLaw (⟨4, .balanced, cleanEscrowCfg⟩, fun _ => .moderate,
                                    ⟨5, .balanced, cleanEscrowCfg⟩) .staticHardCap :=
      ⟨⟨rfl, Reach.refl ocapNoPullProcess cleanEscrowCfg⟩, show 2 ≤ 5 by decide⟩
    have hFeasAir : commonsFeasLaw (⟨4, .balanced, cleanEscrowCfg⟩, fun _ => .moderate,
                                    ⟨5, .balanced, cleanEscrowCfg⟩) .airGappedEscrow :=
      hFeasPos
    have hFeasNeg : ¬ commonsFeasLaw (⟨4, .balanced, cleanEscrowCfg⟩, fun _ => .overdraw,
                                      ⟨0, .balanced, cleanEscrowCfg⟩) .airGappedEscrow :=
      fun ⟨_, hFl⟩ => Nat.not_succ_le_zero 1 hFl
    exact ⟨hInd, hFeasPos, hFeasNeg, fun hEnt =>
      hInd.cannotEntail
        (d := (⟨4, .balanced, cleanEscrowCfg⟩, fun _ => .moderate,
               ⟨5, .balanced, cleanEscrowCfg⟩))
        (v := .airGappedEscrow) (v₀ := .staticHardCap)
        (Target := fun s => s = .airGappedEscrow) hFeasAir
        (fun h => EscrowPolicyStance.noConfusion h) hEnt⟩

end Dao.Alignment.Theory.StrategicDecentralizedCompat
