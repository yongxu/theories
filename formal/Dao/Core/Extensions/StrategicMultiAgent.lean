import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Ordinal and Integer Strategic Multi-Agent Obstructions and Escrow Alignment

**Main theorem.** `cooperativeViableYetNoNashViable`: exhibits a two-agent shared commons where
a cooperative profile stays inside `ViabilityKernel` forever and Pareto-dominates defection, yet
every pure Nash equilibrium breaches the floor in one step.
**Main theorem.** `braessAddingSafeOptionBreaksEquilibriumDeadline`: exhibits a four-agent
discrete routing network where adding a zero-cost edge preserves every cooperative viable route
yet forces every pure Nash equilibrium strictly past the latency deadline.
**Main theorem.** `vcgCoalitionManipulationCollapse`: proves unilateral truthfulness alongside
strict two-bidder coalition overbidding gain in the discrete three-bidder VCG mechanism.
**Main theorem.** `discreteMyersonSatterthwaiteDeficit`: proves that every individually rational,
Bayesian incentive-compatible, ex-post efficient six-type bilateral trade mechanism over scaled
integers incurs an external subsidy deficit of at least five units.
**Main theorem.** `twoPlayerCommonsPdEscrowAlignment`: characterizes conditional alignment
of a 2-coalition equilibrium with commons viability in a 2-player symmetric 2×2 Prisoner's Dilemma
commons model equipped with a `Decidable (WriteClosure ...)` slash switch (`effectiveSlash` equals
`0` under write capture, else `detNum * stake`), paired with write-capture, underfunding,
dumb-baseline, and parameter-independence countermodels. This is **not** a general `N`-player
coalition theorem.

This module establishes the orthogonal non-cooperative strategic obstruction axis using purely
ordinal preferences and exact integer or natural payoffs:

1. **Ordinal & Integer Strategic Games:** defines `StrategicGame`, `PureNashProfile`,
   `KCoalitionStrongEq`, and `StrategyProof`, and proves `kCoalitionStrongEqOneIffPureNash`.
2. **Cooperative Viability vs. Equilibrium Collapse:** separates cooperative `ViabilityKernel`
   from equilibrium viability on a shared commons (`cooperativeViableYetNoNashViable`) and on a
   discrete Braess network (`braessAddingSafeOptionBreaksEquilibriumDeadline`).
3. **Mechanism-Design Impossibilities:** establishes integer-cleared VCG coalition manipulation
   and discrete six-type Myerson–Satterthwaite budget deficit without real analysis.
4. **Conditional Escrow Restoration:** shows that aligning strategic incentives with viability
   requires both an external `AirGapCut` write-isolation boundary and a sufficiently funded
   verifiable stake (`4 * detDen ≤ detNum * stake`), while value-free transition dynamics alone
   do not entail adopting escrow (`ParamIndep`).

## Scope

Every theorem holds conditionally under the explicitly supplied payoff matrices, mechanism rules,
and write-graph isolation assumptions. This module does not assume that real agents maximize these
payoffs, nor does it claim that payoffs can be derived from value-free dynamics.
-/

namespace Dao.Core.Extensions.StrategicMultiAgent

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph

universe u v w

/-! ## 1. Ordinal & Integer Strategic Games -/

section StrategicCore

/-- Pointwise single-agent profile update (avoids function extensionality). -/
def updateAct {I : Type u} {Act : I → Type v} [DecidableEq I]
    (a : ∀ i, Act i) (i : I) (ai' : Act i) : ∀ j, Act j :=
  fun j => if h : j = i then h ▸ ai' else a j

theorem updateActSelf {I : Type u} {Act : I → Type v} [DecidableEq I]
    (a : ∀ i, Act i) (i : I) (ai' : Act i) : updateAct a i ai' i = ai' := by
  unfold updateAct
  rw [dif_pos rfl]

theorem updateActNe {I : Type u} {Act : I → Type v} [DecidableEq I]
    (a : ∀ i, Act i) {i j : I} (hNe : j ≠ i) (ai' : Act i) : updateAct a i ai' j = a j := by
  unfold updateAct
  rw [dif_neg hNe]

/-- Normal-form ordinal strategic game: `pref i o₁ o₂` means agent `i` strictly prefers `o₂`
over `o₁` (so moving from `o₁` to `o₂` is a strictly profitable deviation). `prefExt` enforces
pointwise extensionality of action profiles without function extensionality. -/
structure StrategicGame (I : Type u) (Act : I → Type v) (Out : Type w) where
  outcome : (∀ i, Act i) → Out
  pref : I → Out → Out → Prop
  prefExt : ∀ (i : I) (a₁ a₂ b₁ b₂ : ∀ j, Act j),
    (∀ j, a₁ j = a₂ j) → (∀ j, b₁ j = b₂ j) →
    pref i (outcome a₁) (outcome b₁) → pref i (outcome a₂) (outcome b₂)

/-- Pure-strategy Nash equilibrium: no single agent has a strictly profitable unilateral deviation. -/
def PureNashProfile {I : Type u} {Act : I → Type v} {Out : Type w} [DecidableEq I]
    (G : StrategicGame I Act Out) (a : ∀ i, Act i) : Prop :=
  ∀ (i : I) (ai' : Act i), ¬ G.pref i (G.outcome a) (G.outcome (updateAct a i ai'))

/-- Profile `a'` deviates from `a` only inside coalition `C`. -/
def CoalitionDev {I : Type u} {Act : I → Type v}
    (C : List I) (a a' : ∀ i, Act i) : Prop :=
  ∀ j, j ∉ C → a' j = a j

/-- `k`-coalition strong equilibrium: no duplicate-free coalition `C` of size `1 ≤ |C| ≤ k`
has a joint deviation strictly improving every member of `C`. -/
def KCoalitionStrongEq {I : Type u} {Act : I → Type v} {Out : Type w}
    (G : StrategicGame I Act Out) (k : Nat) (a : ∀ i, Act i) : Prop :=
  ∀ (C : List I), C.Nodup → 1 ≤ C.length → C.length ≤ k →
    ∀ a', CoalitionDev C a a' → ¬ (∀ i, i ∈ C → G.pref i (G.outcome a) (G.outcome a'))

/-- Monotonicity of `KCoalitionStrongEq` in coalition size bound `k`. -/
theorem kCoalitionStrongEqMono {I : Type u} {Act : I → Type v} {Out : Type w}
    {G : StrategicGame I Act Out} {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {a : ∀ i, Act i}
    (h : KCoalitionStrongEq G k₂ a) : KCoalitionStrongEq G k₁ a :=
  fun C hNd h1 hLe => h C hNd h1 (Nat.le_trans hLe hk)

/-- Exact equivalence between `1`-coalition strong equilibrium and `PureNashProfile`. -/
theorem kCoalitionStrongEqOneIffPureNash {I : Type u} {Act : I → Type v} {Out : Type w}
    [DecidableEq I] (G : StrategicGame I Act Out) (a : ∀ i, Act i) :
    KCoalitionStrongEq G 1 a ↔ PureNashProfile G a := by
  constructor
  · intro hK i ai' hGain
    have hNd : ([i] : List I).Nodup := .cons (fun _ h => nomatch h) .nil
    have hDev : CoalitionDev [i] a (updateAct a i ai') := fun j hj =>
      updateActNe a (fun hEq => hj (by subst hEq; exact .head _)) ai'
    refine hK [i] hNd (Nat.le_refl 1) (Nat.le_refl 1) (updateAct a i ai') hDev ?_
    intro j hj
    cases hj with
    | head => exact hGain
    | tail _ hNil => nomatch hNil
  · intro hN C _ h1 hLe a' hDev hAll
    cases C with
    | nil => exact Nat.not_succ_le_zero 0 h1
    | cons i rest =>
      cases rest with
      | cons _ _ => exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hLe)
      | nil =>
        have hPoint : ∀ j, a' j = updateAct a i (a' i) j := by
          intro j
          cases decEq j i with
          | isTrue hEq => subst hEq; exact (updateActSelf a j (a' j)).symm
          | isFalse hNe =>
            rw [updateActNe a hNe (a' i)]
            exact hDev j (fun hMem => by
              cases hMem with
              | head => exact hNe rfl
              | tail _ ht => nomatch ht)
        have hGain := G.prefExt i a a a' (updateAct a i (a' i)) (fun _ => rfl) hPoint (hAll i (.head _))
        exact hN i (a' i) hGain

/-- Dominant-strategy incentive compatibility (`StrategyProof`): no agent strictly gains by
misreporting its private type `θ i` to any `θi'`. -/
def StrategyProof {I : Type u} {TypeI : I → Type v} {Out : Type w} [DecidableEq I]
    (f : (∀ i, TypeI i) → Out) (prefAt : ∀ i, TypeI i → Out → Out → Prop) : Prop :=
  ∀ (θ : ∀ i, TypeI i) (i : I) (θi' : TypeI i),
    ¬ prefAt i (θ i) (f θ) (f (updateAct θ i θi'))

/-- Natural-number payoff strategic game specialization. -/
def natPayoffGame {I : Type u} {Act : I → Type v}
    (payoff : I → (∀ j, Act j) → Nat)
    (payoffExt : ∀ (i : I) (a b : ∀ j, Act j), (∀ j, a j = b j) → payoff i a = payoff i b) :
    StrategicGame I Act (I → Nat) where
  outcome a i := payoff i a
  pref i o₁ o₂ := o₁ i < o₂ i
  prefExt i a₁ a₂ b₁ b₂ ha hb h := by
    dsimp only at h ⊢
    rw [← payoffExt i a₁ a₂ ha, ← payoffExt i b₁ b₂ hb]
    exact h

/-- Integer payoff strategic game specialization. -/
def intPayoffGame {I : Type u} {Act : I → Type v}
    (payoff : I → (∀ j, Act j) → Int)
    (payoffExt : ∀ (i : I) (a b : ∀ j, Act j), (∀ j, a j = b j) → payoff i a = payoff i b) :
    StrategicGame I Act (I → Int) where
  outcome a i := payoff i a
  pref i o₁ o₂ := o₁ i < o₂ i
  prefExt i a₁ a₂ b₁ b₂ ha hb h := by
    dsimp only at h ⊢
    rw [← payoffExt i a₁ a₂ ha, ← payoffExt i b₁ b₂ hb]
    exact h

/-- Natural-number cost/latency strategic game specialization (smaller cost is strictly preferred). -/
def natCostGame {I : Type u} {Act : I → Type v}
    (cost : I → (∀ j, Act j) → Nat)
    (costExt : ∀ (i : I) (a b : ∀ j, Act j), (∀ j, a j = b j) → cost i a = cost i b) :
    StrategicGame I Act (I → Nat) where
  outcome a i := cost i a
  pref i o₁ o₂ := o₂ i < o₁ i
  prefExt i a₁ a₂ b₁ b₂ ha hb h := by
    dsimp only at h ⊢
    rw [← costExt i a₁ a₂ ha, ← costExt i b₁ b₂ hb]
    exact h

end StrategicCore

/-! ## 2. Cooperative Viability vs. Nash Collapse (`cooperativeViableYetNoNashViable`) -/

section CommonsNashCollapse

/-- Per-agent resource draw in the two-agent commons: `false` (moderate) draws `1`,
`true` (overdraw) draws `3`. -/
def commonsDrain : Bool → Nat
  | false => 1
  | true => 3

/-- Shared-commons transition with regeneration `2`: `s' = s + 2 - (drain₀ + drain₁)`. -/
def commonsStep (s : Nat) (a : Bool → Bool) : Nat :=
  s + 2 - (commonsDrain (a false) + commonsDrain (a true))

/-- Fixed-profile deterministic transition process on the shared commons. -/
def fixedProfileProcess (stepFn : Nat → (Bool → Bool) → Nat) (a : Bool → Bool) :
    Process Nat Unit where
  step s _ t := t = stepFn s a

/-- Stage-game individual payoff for the two-agent commons (Prisoner's Dilemma):
mutual moderate `(false, false) ↦ 6`; unilateral overdraw `(true, false) ↦ 10`;
sucker moderate `(false, true) ↦ 2`; mutual overdraw `(true, true) ↦ 4`. -/
def commonsPayoff (i : Bool) (a : Bool → Bool) : Nat :=
  match a i, a (!i) with
  | false, false => 6
  | true, false => 10
  | false, true => 2
  | true, true => 4

def commonsGame : StrategicGame Bool (fun _ => Bool) (Bool → Nat) :=
  natPayoffGame commonsPayoff (fun i a b h => by
    unfold commonsPayoff
    rw [h i, h (!i)])

/-- **Cooperative Viability vs. Pure Nash Collapse (`cooperativeViableYetNoNashViable`):**
On the two-agent shared commons (`init = 4`, `floor = 2`, `regen = 2`):
1. The cooperative profile `aCoop := fun _ => false` preserves `ViabilityKernel` (`2 ≤ s`)
   forever (`s = 4` is fixed);
2. `aDefect := fun _ => true` is a `PureNashProfile` and is the UNIQUE `PureNashProfile` of
   `commonsGame`;
3. Every `PureNashProfile` breaches `floor = 2` in 1 step (`s₁ = 0 < 2`, `¬ ViabilityKernel`),
   even though `aCoop` strictly Pareto-dominates `aDefect` for both agents (`4 < 6`). -/
theorem cooperativeViableYetNoNashViable :
    let floorGuard : Nat → Prop := fun s => 2 ≤ s
    let aCoop : Bool → Bool := fun _ => false
    let aDefect : Bool → Bool := fun _ => true
    ViabilityKernel (fixedProfileProcess commonsStep aCoop) floorGuard 4 ∧
    PureNashProfile commonsGame aDefect ∧
    (∀ a, PureNashProfile commonsGame a → ∀ i, a i = true) ∧
    (∀ a, PureNashProfile commonsGame a →
      ¬ ViabilityKernel (fixedProfileProcess commonsStep a) floorGuard 4) ∧
    (∀ i, commonsPayoff i aDefect < commonsPayoff i aCoop) := by
  intro floorGuard aCoop aDefect
  have hCoopInv : Invariant (fixedProfileProcess commonsStep aCoop) (fun s => s = 4) := by
    intro s _ t hStep hEq
    subst hEq
    exact hStep
  have hCoopViab : ViabilityKernel (fixedProfileProcess commonsStep aCoop) floorGuard 4 :=
    fun t hR => (hCoopInv.reach hR rfl) ▸ (by decide : 2 ≤ 4)
  have hDefectNash : PureNashProfile commonsGame aDefect := by
    intro i ai' hGain
    dsimp only [commonsGame, natPayoffGame, commonsPayoff] at hGain
    rw [updateActSelf] at hGain
    have hOther : updateAct aDefect i ai' (!i) = true :=
      updateActNe aDefect (by cases i <;> exact Bool.noConfusion) ai'
    rw [hOther] at hGain
    cases ai' with
    | true => exact Nat.lt_irrefl 4 hGain
    | false => exact Nat.not_lt_of_ge (by decide : 2 ≤ 4) hGain
  have hUnique : ∀ a, PureNashProfile commonsGame a → ∀ i, a i = true := by
    intro a hNash i
    cases hai : a i with
    | true => rfl
    | false =>
      exfalso
      apply hNash i true
      dsimp only [commonsGame, natPayoffGame, commonsPayoff]
      rw [hai, updateActSelf]
      have hOther : updateAct a i true (!i) = a (!i) :=
        updateActNe a (by cases i <;> exact Bool.noConfusion) true
      rw [hOther]
      cases a (!i) <;> decide
  have hNashBreaks : ∀ a, PureNashProfile commonsGame a →
      ¬ ViabilityKernel (fixedProfileProcess commonsStep a) floorGuard 4 := by
    intro a hNash hViab
    have hF := hUnique a hNash false
    have hT := hUnique a hNash true
    have hStepVal : commonsStep 4 a = 0 := by
      unfold commonsStep
      rw [hF, hT]
      rfl
    have hSafe0 : 2 ≤ 0 := hViab 0 (Reach.ofStep (a := ()) hStepVal.symm)
    exact Nat.not_succ_le_zero 1 hSafe0
  refine ⟨hCoopViab, hDefectNash, hUnique, hNashBreaks, fun i => ?_⟩
  cases i <;> decide

end CommonsNashCollapse

/-! ## 3. Discrete Braess Paradox (`braessAddingSafeOptionBreaksEquilibriumDeadline`) -/

section BraessParadox

/-- Routes in the base two-path network (`false` = Upper `S→A→T`, `true` = Lower `S→B→T`). -/
abbrev OldRoute := Bool

/-- Routes in the extended network adding the zero-cost `A→B` shortcut (`zigzag`: `S→A→B→T`). -/
inductive NewRoute where
  | upper
  | lower
  | zigzag

/-- Embed an old route into the extended network without changing its path. -/
def liftRoute : OldRoute → NewRoute
  | false => .upper
  | true => .lower

private def fin4List : List (Fin 4) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

private def countFin4 {α : Type} (pred : α → Bool) (a : Fin 4 → α) : Nat :=
  (if pred (a ⟨0, by decide⟩) then 1 else 0) +
  (if pred (a ⟨1, by decide⟩) then 1 else 0) +
  (if pred (a ⟨2, by decide⟩) then 1 else 0) +
  (if pred (a ⟨3, by decide⟩) then 1 else 0)

private theorem countFin4Ext {α : Type} (pred : α → Bool) (a b : Fin 4 → α)
    (h : ∀ i, a i = b i) : countFin4 pred a = countFin4 pred b := by
  unfold countFin4
  rw [h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩, h ⟨3, by decide⟩]

private def fin4Cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 n) h)

/-- Old-network latency: Upper = `k_U + 5`, Lower = `k_L + 5`. -/
def oldLatency (a : Fin 4 → OldRoute) (i : Fin 4) : Nat :=
  match a i with
  | false => countFin4 (fun r => !r) a + 5
  | true => countFin4 id a + 5

def oldBraessGame : StrategicGame (Fin 4) (fun _ => OldRoute) (Fin 4 → Nat) :=
  natCostGame (fun i a => oldLatency a i) (fun i a b h => by
    dsimp only
    unfold oldLatency
    rw [h i, countFin4Ext (fun r => !r) a b h, countFin4Ext id a b h])

/-- Balanced 2-vs-2 cooperative/equilibrium profile on the base network. -/
def oldBalanced : Fin 4 → OldRoute :=
  fun i => decide (2 ≤ i.val)

private def isEdgeSA : NewRoute → Bool
  | .upper => true
  | .zigzag => true
  | .lower => false

private def isEdgeBT : NewRoute → Bool
  | .lower => true
  | .zigzag => true
  | .upper => false

/-- Extended-network latency:
- `upper`: `load(S→A) + 5`
- `lower`: `5 + load(B→T)`
- `zigzag`: `load(S→A) + load(B→T)` (shortcut `A→B` has cost `0`). -/
def newLatency (a : Fin 4 → NewRoute) (i : Fin 4) : Nat :=
  match a i with
  | .upper => countFin4 isEdgeSA a + 5
  | .lower => 5 + countFin4 isEdgeBT a
  | .zigzag => countFin4 isEdgeSA a + countFin4 isEdgeBT a

def newBraessGame : StrategicGame (Fin 4) (fun _ => NewRoute) (Fin 4 → Nat) :=
  natCostGame (fun i a => newLatency a i) (fun i a b h => by
    dsimp only
    unfold newLatency
    rw [h i, countFin4Ext isEdgeSA a b h, countFin4Ext isEdgeBT a b h])

private theorem countFin4Le4 {α : Type} (pred : α → Bool) (a : Fin 4 → α) :
    countFin4 pred a ≤ 4 := by
  unfold countFin4
  cases pred (a ⟨0, by decide⟩) <;> cases pred (a ⟨1, by decide⟩) <;>
  cases pred (a ⟨2, by decide⟩) <;> cases pred (a ⟨3, by decide⟩) <;> decide

private theorem countFin4PredExt {α : Type} (pred : α → Bool) (a b : Fin 4 → α)
    (h : ∀ i, pred (a i) = pred (b i)) : countFin4 pred a = countFin4 pred b := by
  unfold countFin4
  rw [h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩, h ⟨3, by decide⟩]

private theorem updateCountSA_upperToZigzag (a : Fin 4 → NewRoute) (i : Fin 4) (hi : a i = .upper) :
    countFin4 isEdgeSA (updateAct a i .zigzag) = countFin4 isEdgeSA a := by
  refine countFin4PredExt isEdgeSA (updateAct a i .zigzag) a fun j => ?_
  cases decEq j i with
  | isTrue hEq => subst hEq; rw [updateActSelf, hi]; rfl
  | isFalse hNe => rw [updateActNe a hNe]

private theorem updateCountBT_lowerToZigzag (a : Fin 4 → NewRoute) (i : Fin 4) (hi : a i = .lower) :
    countFin4 isEdgeBT (updateAct a i .zigzag) = countFin4 isEdgeBT a := by
  refine countFin4PredExt isEdgeBT (updateAct a i .zigzag) a fun j => ?_
  cases decEq j i with
  | isTrue hEq => subst hEq; rw [updateActSelf, hi]; rfl
  | isFalse hNe => rw [updateActNe a hNe]

private theorem oldCountSum4 (a : Fin 4 → OldRoute) :
    countFin4 (fun r => !r) a + countFin4 id a = 4 := by
  unfold countFin4
  cases a ⟨0, by decide⟩ <;> cases a ⟨1, by decide⟩ <;>
  cases a ⟨2, by decide⟩ <;> cases a ⟨3, by decide⟩ <;> rfl

/-- **Discrete Braess Paradox (`braessAddingSafeOptionBreaksEquilibriumDeadline`):**
With `deadline = 7` on the four-agent routing network:
1. On the base network (`oldBraessGame`), `oldBalanced` is a `PureNashProfile` and EVERY
   `PureNashProfile` meets `latency ≤ 7` for all four agents;
2. On the extended network (`newBraessGame`, adding zero-cost `A→B` shortcut `.zigzag`), the
   lifted cooperative profile `liftRoute ∘ oldBalanced` still exists and preserves exact latency
   `7 ≤ 7` for all four agents;
3. Yet on `newBraessGame`, `fun _ => .zigzag` is a `PureNashProfile`, EVERY `PureNashProfile`
   routes ALL four agents onto `.zigzag`, and EVERY `PureNashProfile` strictly breaches the
   deadline (`7 < newLatency a i`, specifically `= 8`) for every agent! -/
theorem braessAddingSafeOptionBreaksEquilibriumDeadline :
    let deadline := 7
    (PureNashProfile oldBraessGame oldBalanced ∧
     (∀ a, PureNashProfile oldBraessGame a → ∀ i, oldLatency a i ≤ deadline)) ∧
    (∀ i, newLatency (fun j => liftRoute (oldBalanced j)) i ≤ deadline) ∧
    (PureNashProfile newBraessGame (fun _ => NewRoute.zigzag) ∧
     ∀ a, PureNashProfile newBraessGame a →
       (∀ i, a i = NewRoute.zigzag) ∧ (∀ i, deadline < newLatency a i)) := by
  intro deadline
  have hOldBalNash : PureNashProfile oldBraessGame oldBalanced := by
    intro i ri' hGain
    dsimp only [oldBraessGame, natCostGame] at hGain
    have hCheck : ∀ (idx : Fin 4) (r : OldRoute),
        ¬ oldLatency (updateAct oldBalanced idx r) idx < oldLatency oldBalanced idx := by
      intro idx r
      refine fin4Cases (P := fun j => ¬ oldLatency (updateAct oldBalanced j r) j < oldLatency oldBalanced j)
        ?_ ?_ ?_ ?_ idx
      all_goals (cases r <;> decide)
    exact hCheck i ri' hGain
  have hOldAllSafe : ∀ a, PureNashProfile oldBraessGame a → ∀ i, oldLatency a i ≤ deadline := by
    intro a hNash
    have hCountSum := oldCountSum4 a
    have hNotGt2False : ¬ 3 ≤ countFin4 (fun r => !r) a := by
      intro hGe3
      have hExistsF : ∃ i : Fin 4, a i = false := by
        cases h0 : a ⟨0, by decide⟩ with
        | false => exact ⟨⟨0, by decide⟩, h0⟩
        | true =>
          cases h1 : a ⟨1, by decide⟩ with
          | false => exact ⟨⟨1, by decide⟩, h1⟩
          | true =>
            cases h2 : a ⟨2, by decide⟩ with
            | false => exact ⟨⟨2, by decide⟩, h2⟩
            | true =>
              cases h3 : a ⟨3, by decide⟩ with
              | false => exact ⟨⟨3, by decide⟩, h3⟩
              | true =>
                unfold countFin4 at hGe3
                rw [h0, h1, h2, h3] at hGe3
                exact False.elim (Nat.not_succ_le_zero 2 hGe3)
      obtain ⟨i, hi⟩ := hExistsF
      apply hNash i true
      dsimp only [oldBraessGame, natCostGame, oldLatency]
      rw [hi, updateActSelf]
      have hFlip : countFin4 id (updateAct a i true) = countFin4 id a + 1 := by
        have hF : ∀ j : Fin 4, a j = false → countFin4 id (updateAct a j true) = countFin4 id a + 1 := by
          intro j hj
          refine fin4Cases (P := fun k => a k = false → countFin4 id (updateAct a k true) = countFin4 id a + 1)
            ?_ ?_ ?_ ?_ j hj
          · intro h0; unfold countFin4; dsimp only [id]
            rw [updateActSelf, updateActNe a (by decide), updateActNe a (by decide), updateActNe a (by decide), h0]
            cases a ⟨1, by decide⟩ <;> cases a ⟨2, by decide⟩ <;> cases a ⟨3, by decide⟩ <;> rfl
          · intro h1; unfold countFin4; dsimp only [id]
            rw [updateActNe a (by decide), updateActSelf, updateActNe a (by decide), updateActNe a (by decide), h1]
            cases a ⟨0, by decide⟩ <;> cases a ⟨2, by decide⟩ <;> cases a ⟨3, by decide⟩ <;> rfl
          · intro h2; unfold countFin4; dsimp only [id]
            rw [updateActNe a (by decide), updateActNe a (by decide), updateActSelf, updateActNe a (by decide), h2]
            cases a ⟨0, by decide⟩ <;> cases a ⟨1, by decide⟩ <;> cases a ⟨3, by decide⟩ <;> rfl
          · intro h3; unfold countFin4; dsimp only [id]
            rw [updateActNe a (by decide), updateActNe a (by decide), updateActNe a (by decide), updateActSelf, h3]
            cases a ⟨0, by decide⟩ <;> cases a ⟨1, by decide⟩ <;> cases a ⟨2, by decide⟩ <;> rfl
        exact hF i hi
      rw [hFlip]
      have hIdLe1 : countFin4 id a ≤ 1 := by
        have : 3 + countFin4 id a ≤ 4 := hCountSum ▸ Nat.add_le_add_right hGe3 (countFin4 id a)
        exact leOfAddLeAddLeft (k := 3) this
      have hLhs : countFin4 id a + 1 + 5 ≤ 7 := Nat.add_le_add_right (Nat.add_le_add_right hIdLe1 1) 5
      have hRhs : 8 ≤ countFin4 (fun r => !r) a + 5 := Nat.add_le_add_right hGe3 5
      exact Nat.lt_of_le_of_lt hLhs (Nat.lt_of_lt_of_le (by decide : 7 < 8) hRhs)
    have hNotGt2True : ¬ 3 ≤ countFin4 id a := by
      intro hGe3
      have hExistsT : ∃ i : Fin 4, a i = true := by
        cases h0 : a ⟨0, by decide⟩ with
        | true => exact ⟨⟨0, by decide⟩, h0⟩
        | false =>
          cases h1 : a ⟨1, by decide⟩ with
          | true => exact ⟨⟨1, by decide⟩, h1⟩
          | false =>
            cases h2 : a ⟨2, by decide⟩ with
            | true => exact ⟨⟨2, by decide⟩, h2⟩
            | false =>
              cases h3 : a ⟨3, by decide⟩ with
              | true => exact ⟨⟨3, by decide⟩, h3⟩
              | false =>
                unfold countFin4 at hGe3
                rw [h0, h1, h2, h3] at hGe3
                exact False.elim (Nat.not_succ_le_zero 2 hGe3)
      obtain ⟨i, hi⟩ := hExistsT
      apply hNash i false
      dsimp only [oldBraessGame, natCostGame, oldLatency]
      rw [hi, updateActSelf]
      have hFlip : countFin4 (fun r => !r) (updateAct a i false) = countFin4 (fun r => !r) a + 1 := by
        have hF : ∀ j : Fin 4, a j = true →
            countFin4 (fun r => !r) (updateAct a j false) = countFin4 (fun r => !r) a + 1 := by
          intro j hj
          refine fin4Cases (P := fun k => a k = true →
              countFin4 (fun r => !r) (updateAct a k false) = countFin4 (fun r => !r) a + 1)
            ?_ ?_ ?_ ?_ j hj
          · intro h0; unfold countFin4
            rw [updateActSelf, updateActNe a (by decide), updateActNe a (by decide), updateActNe a (by decide), h0]
            cases a ⟨1, by decide⟩ <;> cases a ⟨2, by decide⟩ <;> cases a ⟨3, by decide⟩ <;> rfl
          · intro h1; unfold countFin4
            rw [updateActNe a (by decide), updateActSelf, updateActNe a (by decide), updateActNe a (by decide), h1]
            cases a ⟨0, by decide⟩ <;> cases a ⟨2, by decide⟩ <;> cases a ⟨3, by decide⟩ <;> rfl
          · intro h2; unfold countFin4
            rw [updateActNe a (by decide), updateActNe a (by decide), updateActSelf, updateActNe a (by decide), h2]
            cases a ⟨0, by decide⟩ <;> cases a ⟨1, by decide⟩ <;> cases a ⟨3, by decide⟩ <;> rfl
          · intro h3; unfold countFin4
            rw [updateActNe a (by decide), updateActNe a (by decide), updateActNe a (by decide), updateActSelf, h3]
            cases a ⟨0, by decide⟩ <;> cases a ⟨1, by decide⟩ <;> cases a ⟨2, by decide⟩ <;> rfl
        exact hF i hi
      rw [hFlip]
      have hNotLe1 : countFin4 (fun r => !r) a ≤ 1 := by
        have : countFin4 (fun r => !r) a + 3 ≤ 4 := hCountSum ▸ Nat.add_le_add_left hGe3 _
        exact leOfAddLeAddRight 3 this
      have hLhs : countFin4 (fun r => !r) a + 1 + 5 ≤ 7 := Nat.add_le_add_right (Nat.add_le_add_right hNotLe1 1) 5
      have hRhs : 8 ≤ countFin4 id a + 5 := Nat.add_le_add_right hGe3 5
      exact Nat.lt_of_le_of_lt hLhs (Nat.lt_of_lt_of_le (by decide : 7 < 8) hRhs)
    intro i
    unfold oldLatency
    cases a i with
    | false =>
      have hLe2 : countFin4 (fun r => !r) a ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hNotGt2False)
      exact Nat.add_le_add_right hLe2 5
    | true =>
      have hLe2 : countFin4 id a ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hNotGt2True)
      exact Nat.add_le_add_right hLe2 5
  have hCoopStillSafe : ∀ i, newLatency (fun j => liftRoute (oldBalanced j)) i ≤ deadline :=
    fin4Cases (by decide) (by decide) (by decide) (by decide)
  have hAllZigNash : PureNashProfile newBraessGame (fun _ => .zigzag) := by
    intro i ri' hGain
    dsimp only [newBraessGame, natCostGame] at hGain
    have hCheck : ∀ (idx : Fin 4) (r : NewRoute),
        ¬ newLatency (updateAct (fun _ => .zigzag) idx r) idx < newLatency (fun _ => .zigzag) idx := by
      intro idx r
      refine fin4Cases (P := fun j =>
          ¬ newLatency (updateAct (fun _ => .zigzag) j r) j < newLatency (fun _ => .zigzag) j)
        ?_ ?_ ?_ ?_ idx
      all_goals (cases r <;> decide)
    exact hCheck i ri' hGain
  have hNewAllZig : ∀ a, PureNashProfile newBraessGame a → ∀ i, a i = .zigzag := by
    intro a hNash i
    cases hai : a i with
    | zigzag => rfl
    | upper =>
      exfalso
      apply hNash i .zigzag
      dsimp only [newBraessGame, natCostGame, newLatency]
      rw [hai, updateActSelf, updateCountSA_upperToZigzag a i hai]
      have hBT : countFin4 isEdgeBT (updateAct a i .zigzag) < 5 :=
        Nat.lt_of_le_of_lt (countFin4Le4 isEdgeBT _) (by decide : 4 < 5)
      exact Nat.add_lt_add_left hBT (countFin4 isEdgeSA a)
    | lower =>
      exfalso
      apply hNash i .zigzag
      dsimp only [newBraessGame, natCostGame, newLatency]
      rw [hai, updateActSelf, updateCountBT_lowerToZigzag a i hai]
      have hSA : countFin4 isEdgeSA (updateAct a i .zigzag) < 5 :=
        Nat.lt_of_le_of_lt (countFin4Le4 isEdgeSA _) (by decide : 4 < 5)
      exact Nat.add_lt_add_right hSA (countFin4 isEdgeBT a)
  refine ⟨⟨hOldBalNash, hOldAllSafe⟩, hCoopStillSafe, hAllZigNash, fun a hNash => ?_⟩
  have hZ := hNewAllZig a hNash
  refine ⟨hZ, fun i => ?_⟩
  have hLatEq : newLatency a i = 8 := by
    unfold newLatency
    rw [hZ i, countFin4Ext isEdgeSA a (fun _ => .zigzag) hZ,
        countFin4Ext isEdgeBT a (fun _ => .zigzag) hZ]
    rfl
  rw [hLatEq]
  decide

end BraessParadox

/-! ## 4. Integer Mechanism-Design Impossibilities (VCG Coalition & Myerson–Satterthwaite) -/

section MechanismImpossibilities

/-- Ausubel–Milgrom three-bidder VCG utility for bidder `0` in coalition `{0, 1}` against
outside bid `b₂ = 3` when true values are `(v₀, v₁) = (1, 1)` and `{0, 1}` jointly win iff
`3 < b₀ + b₁`. -/
def vcgUtil0 (b₀ b₁ : Int) : Int :=
  if 3 < b₀ + b₁ then
    1 - (if 3 < b₁ then 0 else 3 - b₁)
  else
    0

/-- Joint VCG utility of coalition `{0, 1}` when reporting `(b₀, b₁)` against outside bid `3`. -/
def vcgCoalitionUtil (b₀ b₁ : Int) : Int :=
  if 3 < b₀ + b₁ then
    (1 - (if 3 < b₁ then 0 else 3 - b₁)) + (1 - (if 3 < b₀ then 0 else 3 - b₀))
  else
    0

/-- **VCG Coalition Manipulation Collapse (`vcgCoalitionManipulationCollapse`):**
1. Against truthful partner `b₁ = 1`, unilateral truthfulness holds for EVERY integer bid
   `b₀ : Int`: `vcgUtil0 b₀ 1 ≤ vcgUtil0 1 1` (`= 0`);
2. Yet coordinated two-bidder overbidding `(4, 4)` strictly increases joint coalition utility
   from `0` to `2` (`vcgCoalitionUtil 1 1 < vcgCoalitionUtil 4 4`). -/
private theorem intSubZero (a : Int) : a - 0 = a := by
  rw [Int.sub_eq_add_neg]
  exact Int.add_zero a

private theorem intAddLeftNeg (a : Int) : -a + a = 0 :=
  (intAddComm (-a) a).trans (intAddRightNeg a)

private theorem intLeRefl (a : Int) : a ≤ a := by
  show Int.NonNeg (a - a)
  rw [Int.sub_eq_add_neg, intAddRightNeg]
  exact Int.NonNeg.mk 0

private theorem intNonNegAdd {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x + y) := by
  cases hx with
  | mk m =>
    cases hy with
    | mk n => exact Int.NonNeg.mk (m + n)

private theorem intLeTrans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have hSum : Int.NonNeg ((b - a) + (c - b)) := intNonNegAdd hab hbc
  have hEq : (b - a) + (c - b) = c - a := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        intAddComm b (-a), intAddAssoc (-a) b (c + -b), intAddComm c (-b),
        ← intAddAssoc b (-b) c, intAddRightNeg, intZeroAdd, intAddComm (-a) c]
  rw [hEq] at hSum
  exact hSum

private theorem intAddLeAdd {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have hSum : Int.NonNeg ((b - a) + (d - c)) := intNonNegAdd hab hcd
  have hEq : (b - a) + (d - c) = (b + d) - (a + c) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd,
        intAddAssoc b (-a) (d + -c), ← intAddAssoc (-a) d (-c), intAddComm (-a) d,
        intAddAssoc d (-a) (-c), ← intAddAssoc b d (-a + -c)]
  rw [hEq] at hSum
  exact hSum

private theorem intAddLeAddRight {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c :=
  intAddLeAdd h (intLeRefl c)

private theorem intAddLeAddLeft {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b :=
  intAddLeAdd (intLeRefl c) h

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

theorem vcgCoalitionManipulationCollapse :
    (∀ b₀ : Int, vcgUtil0 b₀ 1 ≤ vcgUtil0 1 1) ∧
    (vcgCoalitionUtil 1 1 = 0 ∧ vcgCoalitionUtil 4 4 = 2 ∧
      vcgCoalitionUtil 1 1 < vcgCoalitionUtil 4 4) := by
  refine ⟨fun b₀ => ?_, rfl, rfl, by decide⟩
  unfold vcgUtil0
  change (if (3 : Int) < b₀ + 1 then 1 - (if (3 : Int) < 1 then 0 else 3 - 1) else 0) ≤ 0
  match Int.decLt (3 : Int) (b₀ + 1) with
  | isTrue hWin =>
    rw [if_pos hWin]
    have hNotGt : ¬ ((3 : Int) < 1) := by decide
    rw [if_neg hNotGt]
    decide
  | isFalse hWin =>
    rw [if_neg hWin]
    exact intLeRefl 0

/-- Scaled-integer six-type direct bilateral trade mechanism: `pB i'` and `pS j'` denote `6×`
expected buyer payment and seller receipt under uniform `Fin 6` valuations `{0, 1, 2, 3, 4, 5}`
and ex-post efficient trade allocation (`trade iff c < v`). -/
structure BilateralMech6Int where
  pB : Fin 6 → Int
  pS : Fin 6 → Int

/-- Numeric integer type value on `Fin 6`. -/
def typeVal6Int (i : Fin 6) : Int :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | _ => 5

/-- Scaled `6×` expected buyer utility at reported type `i'` when true value is `v`. -/
def buyerUtil6Int (M : BilateralMech6Int) (v i' : Fin 6) : Int :=
  typeVal6Int v * typeVal6Int i' - M.pB i'

/-- Scaled `6×` expected seller utility at reported type `j'` when true cost is `c`. -/
def sellerUtil6Int (M : BilateralMech6Int) (c j' : Fin 6) : Int :=
  M.pS j' - typeVal6Int c * (5 - typeVal6Int j')

/-- Bayesian incentive compatibility for scaled six-type bilateral mechanism. -/
def BilateralMech6Int.IsBIC (M : BilateralMech6Int) : Prop :=
  (∀ v i' : Fin 6, buyerUtil6Int M v i' ≤ buyerUtil6Int M v v) ∧
  (∀ c j' : Fin 6, sellerUtil6Int M c j' ≤ sellerUtil6Int M c c)

/-- Individual rationality (voluntary participation) for scaled six-type bilateral mechanism. -/
def BilateralMech6Int.IsIR (M : BilateralMech6Int) : Prop :=
  (∀ v : Fin 6, 0 ≤ buyerUtil6Int M v v) ∧
  (∀ c : Fin 6, 0 ≤ sellerUtil6Int M c c)

/-- Total `6×` buyer payments across all six types. -/
def sumBuyerPay6 (M : BilateralMech6Int) : Int :=
  M.pB ⟨0, by decide⟩ + M.pB ⟨1, by decide⟩ + M.pB ⟨2, by decide⟩ +
  M.pB ⟨3, by decide⟩ + M.pB ⟨4, by decide⟩ + M.pB ⟨5, by decide⟩

/-- Total `6×` seller receipts across all six types. -/
def sumSellerRec6 (M : BilateralMech6Int) : Int :=
  M.pS ⟨0, by decide⟩ + M.pS ⟨1, by decide⟩ + M.pS ⟨2, by decide⟩ +
  M.pS ⟨3, by decide⟩ + M.pS ⟨4, by decide⟩ + M.pS ⟨5, by decide⟩

private theorem intLeOfSubLeSub {a b c d : Int} (h : a - b ≤ c - d) : d - b ≤ c - a := by
  have h1 := intAddLeAddRight h d
  have h2 := intAddLeAddRight h1 (-a)
  have hL : a - b + d + -a = d - b := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, intAddAssoc a (-b) d, intAddComm a (-b + d),
        intAddAssoc (-b + d) a (-a), intAddRightNeg, Int.add_zero, intAddComm (-b) d]
  have hR : c - d + d + -a = c - a := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, intAddAssoc c (-d) d, intAddLeftNeg, Int.add_zero]
  rw [hL, hR] at h2
  exact h2

private theorem intLeAddOfSubLe {a b k : Int} (h : a - b ≤ k) : a ≤ b + k := by
  have h1 := intAddLeAddLeft h b
  have hL : b + (a - b) = a := by
    rw [Int.sub_eq_add_neg, intAddComm a (-b), ← intAddAssoc, intAddRightNeg, intZeroAdd]
  rw [hL] at h1
  exact h1

private theorem intAddLeOfLeSub {a b k : Int} (h : k ≤ a - b) : b + k ≤ a := by
  have h1 := intAddLeAddLeft h b
  have hR : b + (a - b) = a := by
    rw [Int.sub_eq_add_neg, intAddComm a (-b), ← intAddAssoc, intAddRightNeg, intZeroAdd]
  rw [hR] at h1
  exact h1

private theorem intLeSubOfAddLe {a b c : Int} (h : a + b ≤ c) : a ≤ c - b := by
  have h1 := intAddLeAddRight h (-b)
  have hL : a + b + -b = a := by
    rw [intAddAssoc, intAddRightNeg, Int.add_zero]
  rw [hL, ← Int.sub_eq_add_neg] at h1
  exact h1

private theorem intSubLeOfLeAdd {a b c : Int} (h : a ≤ b + c) : a - b ≤ c := by
  have h1 := intAddLeAddRight h (-b)
  have hR : b + c + -b = c := by
    rw [intAddComm b c, intAddAssoc, intAddRightNeg, Int.add_zero]
  rw [hR, ← Int.sub_eq_add_neg] at h1
  exact h1

/-- **Discrete Six-Type Myerson–Satterthwaite Deficit (`discreteMyersonSatterthwaiteDeficit`):**
For EVERY ex-post efficient, Bayesian incentive-compatible (`IsBIC`), individually rational
(`IsIR`) scaled-integer bilateral trade mechanism `M : BilateralMech6Int`:
- Total scaled buyer payments satisfy `sumBuyerPay6 M ≤ 35`;
- Total scaled seller receipts satisfy `40 ≤ sumSellerRec6 M`;
- Hence the mechanism requires a strictly positive external subsidy of at least `5` scaled units
  (`5 ≤ sumSellerRec6 M - sumBuyerPay6 M`, corresponding to `5 / 36` expected deficit). -/
theorem discreteMyersonSatterthwaiteDeficit (M : BilateralMech6Int)
    (hBic : M.IsBIC) (hIr : M.IsIR) :
    sumBuyerPay6 M ≤ 35 ∧
    40 ≤ sumSellerRec6 M ∧
    5 ≤ sumSellerRec6 M - sumBuyerPay6 M := by
  -- Buyer upper bounds from IR(0) and downward BIC(v → v - 1)
  have hB0 : M.pB ⟨0, by decide⟩ ≤ 0 := by
    have h := hIr.1 ⟨0, by decide⟩
    dsimp only [buyerUtil6Int, typeVal6Int] at h
    have hZ : (0 : Int) * 0 - M.pB ⟨0, by decide⟩ = 0 - M.pB ⟨0, by decide⟩ := rfl
    rw [hZ] at h
    have := intAddLeOfLeSub h
    rw [Int.add_zero] at this
    exact this
  have hStepB : ∀ (v prev : Fin 6) (d : Int),
      typeVal6Int v * typeVal6Int v - typeVal6Int v * typeVal6Int prev = d →
      M.pB v - M.pB prev ≤ d := by
    intro v prev d hDiff
    have h := hBic.1 v prev
    dsimp only [buyerUtil6Int] at h
    have hSub := intLeOfSubLeSub h
    rw [hDiff] at hSub
    exact hSub
  have hB1 : M.pB ⟨1, by decide⟩ ≤ 1 :=
    intLeTrans (intLeAddOfSubLe (hStepB ⟨1, by decide⟩ ⟨0, by decide⟩ 1 rfl))
      (intAddLeAddRight hB0 1)
  have hB2 : M.pB ⟨2, by decide⟩ ≤ 3 :=
    intLeTrans (intLeAddOfSubLe (hStepB ⟨2, by decide⟩ ⟨1, by decide⟩ 2 rfl))
      (intAddLeAddRight hB1 2)
  have hB3 : M.pB ⟨3, by decide⟩ ≤ 6 :=
    intLeTrans (intLeAddOfSubLe (hStepB ⟨3, by decide⟩ ⟨2, by decide⟩ 3 rfl))
      (intAddLeAddRight hB2 3)
  have hB4 : M.pB ⟨4, by decide⟩ ≤ 10 :=
    intLeTrans (intLeAddOfSubLe (hStepB ⟨4, by decide⟩ ⟨3, by decide⟩ 4 rfl))
      (intAddLeAddRight hB3 4)
  have hB5 : M.pB ⟨5, by decide⟩ ≤ 15 :=
    intLeTrans (intLeAddOfSubLe (hStepB ⟨5, by decide⟩ ⟨4, by decide⟩ 5 rfl))
      (intAddLeAddRight hB4 5)
  have hSumB : sumBuyerPay6 M ≤ 35 := by
    unfold sumBuyerPay6
    have s1 := intAddLeAdd hB0 hB1
    have s2 := intAddLeAdd s1 hB2
    have s3 := intAddLeAdd s2 hB3
    have s4 := intAddLeAdd s3 hB4
    exact intAddLeAdd s4 hB5
  -- Seller lower bounds from IR(5) and upward BIC(c → c + 1)
  have hS5 : 0 ≤ M.pS ⟨5, by decide⟩ := by
    have h := hIr.2 ⟨5, by decide⟩
    dsimp only [sellerUtil6Int, typeVal6Int] at h
    have hZ : M.pS ⟨5, by decide⟩ - (5 : Int) * (5 - 5) = M.pS ⟨5, by decide⟩ := intSubZero _
    rw [hZ] at h
    exact h
  have hStepS : ∀ (c next : Fin 6) (d : Int),
      typeVal6Int c * (5 - typeVal6Int c) - typeVal6Int c * (5 - typeVal6Int next) = d →
      M.pS next + d ≤ M.pS c := by
    intro c next d hDiff
    have h := hBic.2 c next
    dsimp only [sellerUtil6Int] at h
    have h1 := intAddLeAddRight h (typeVal6Int c * (5 - typeVal6Int c))
    have hR : M.pS c - typeVal6Int c * (5 - typeVal6Int c) + typeVal6Int c * (5 - typeVal6Int c) =
        M.pS c := by
      rw [Int.sub_eq_add_neg, intAddAssoc, intAddLeftNeg, Int.add_zero]
    rw [hR] at h1
    have hL : M.pS next - typeVal6Int c * (5 - typeVal6Int next) +
        typeVal6Int c * (5 - typeVal6Int c) = M.pS next + d := by
      let x := typeVal6Int c * (5 - typeVal6Int next)
      let y := typeVal6Int c * (5 - typeVal6Int c)
      change M.pS next - x + y = M.pS next + d
      have hxy : y - x = d := hDiff
      rw [← hxy, @Int.sub_eq_add_neg (M.pS next) x, @Int.sub_eq_add_neg y x,
          intAddAssoc, intAddComm (-x) y]
    rw [hL] at h1
    exact h1
  have hS4 : 4 ≤ M.pS ⟨4, by decide⟩ :=
    intLeTrans (intAddLeAddRight hS5 4) (hStepS ⟨4, by decide⟩ ⟨5, by decide⟩ 4 rfl)
  have hS3 : 7 ≤ M.pS ⟨3, by decide⟩ :=
    intLeTrans (intAddLeAddRight hS4 3) (hStepS ⟨3, by decide⟩ ⟨4, by decide⟩ 3 rfl)
  have hS2 : 9 ≤ M.pS ⟨2, by decide⟩ :=
    intLeTrans (intAddLeAddRight hS3 2) (hStepS ⟨2, by decide⟩ ⟨3, by decide⟩ 2 rfl)
  have hS1 : 10 ≤ M.pS ⟨1, by decide⟩ :=
    intLeTrans (intAddLeAddRight hS2 1) (hStepS ⟨1, by decide⟩ ⟨2, by decide⟩ 1 rfl)
  have hS0 : 10 ≤ M.pS ⟨0, by decide⟩ :=
    intLeTrans (intAddLeAddRight hS1 0) (hStepS ⟨0, by decide⟩ ⟨1, by decide⟩ 0 rfl)
  have hSumS : 40 ≤ sumSellerRec6 M := by
    unfold sumSellerRec6
    have s1 := intAddLeAdd hS0 hS1
    have s2 := intAddLeAdd s1 hS2
    have s3 := intAddLeAdd s2 hS3
    have s4 := intAddLeAdd s3 hS4
    exact intAddLeAdd s4 hS5
  refine ⟨hSumB, hSumS, ?_⟩
  have hAdd : sumBuyerPay6 M + 5 ≤ sumSellerRec6 M :=
    intLeTrans (intAddLeAddRight hSumB 5) hSumS
  have hComm : 5 + sumBuyerPay6 M ≤ sumSellerRec6 M :=
    intAddComm (sumBuyerPay6 M) 5 ▸ hAdd
  exact intLeSubOfAddLe hComm

end MechanismImpossibilities

/-! ## 5. Conditional Escrow Alignment (`source → mechanism → cost`) & Dumb Baseline Check -/

section ConditionalEscrow

/-- Explicit escrow-backed governance institution coupled to a `WriteGraph`:
- **Source (`G`, `policyWrite`, `escrowNode`, `detNum/detDen`, `stake`):** an externally
  isolated ledger node, a verifiable detection rate `detNum / detDen`, and a capital bond `stake`.
- **Mechanism:** if `escrowNode` lies outside `WriteClosure G policyWrite`, defecting (`a i = true`)
  incurs expected scaled slash `detNum * stake`; if captured (`WriteClosure`), the coalition erases
  its own slash record (`effPenalty = 0`).
- **Cost:** posting capital bond `stake` and maintaining external write isolation `AirGapCut`. -/
structure EscrowCommonsParams (V : Type u) where
  G : WriteGraph V
  policyWrite : V → Prop
  escrowNode : V
  decCl : Decidable (WriteClosure G policyWrite escrowNode)
  detNum : Nat
  detDen : Nat
  hDenPos : 0 < detDen
  stake : Nat

/-- Effective scaled slashing penalty: `0` if the escrow ledger is write-captured, else
`detNum * stake`. -/
def effectiveSlash {V : Type u} (p : EscrowCommonsParams V) : Nat :=
  match p.decCl with
  | isTrue _ => 0
  | isFalse _ => p.detNum * p.stake

/-- Scaled integer payoff under the escrow institution:
`detDen * commonsPayoff i a - (if a i then effectiveSlash p else 0)`. -/
def escrowPayoff {V : Type u} (p : EscrowCommonsParams V) (i : Bool) (a : Bool → Bool) : Int :=
  Int.ofNat (p.detDen * commonsPayoff i a) -
    (if a i then Int.ofNat (effectiveSlash p) else 0)

def escrowCommonsGame {V : Type u} (p : EscrowCommonsParams V) :
    StrategicGame Bool (fun _ => Bool) (Bool → Int) :=
  intPayoffGame (escrowPayoff p) (fun i a b h => by
    unfold escrowPayoff commonsPayoff
    rw [h i, h (!i)])

/-- Value-free commons transition feasibility law (independent of governance norm choice). -/
inductive CommonsGovNorm where
  | rawUnescrowed
  | airGappedEscrow

def rawCommonsDynLaw : Unit → CommonsGovNorm → Prop :=
  fun () _ => commonsStep 4 (fun _ => false) = 4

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

private theorem intSubLtOfNat {a b s : Nat} (h : b ≤ a + s) :
    ¬ (Int.ofNat a < Int.ofNat b - Int.ofNat s) := by
  intro hLt
  have h1 := intAddLtAddRight hLt (Int.ofNat s)
  have hR : Int.ofNat b - Int.ofNat s + Int.ofNat s = Int.ofNat b := by
    rw [Int.sub_eq_add_neg, intAddAssoc, intAddLeftNeg, Int.add_zero]
  rw [hR] at h1
  have hNat : a + s < b := (intOfNatLtIff (a + s) b).mp h1
  exact Nat.not_lt_of_ge h hNat

private theorem intLtSubOfNat {a b s : Nat} (h : a + s < b) :
    Int.ofNat a < Int.ofNat b - Int.ofNat s := by
  have h1 : Int.ofNat a + Int.ofNat s < Int.ofNat b := (intOfNatLtIff (a + s) b).mpr h
  have h2 := intAddLtAddRight h1 (-Int.ofNat s)
  have hL : Int.ofNat a + Int.ofNat s + -Int.ofNat s = Int.ofNat a := by
    rw [intAddAssoc, intAddRightNeg, Int.add_zero]
  rw [hL, ← Int.sub_eq_add_neg] at h2
  exact h2

/-- **Conditional Escrow Alignment in a 2-Player 2×2 PD Commons (`twoPlayerCommonsPdEscrowAlignment`):**
Establishes conditional equivalence, failure modes, dumb-baseline dual check, and
parameter-independence boundary specifically for the **2-player symmetric 2×2 Prisoner's Dilemma
commons model** with a **`Decidable (WriteClosure p.G p.policyWrite p.escrowNode)` slash switch**
(`effectiveSlash` is `0` when captured, else `detNum * stake`) — **not** a general `N`-player
coalition theorem:
1. **Conditional Positive Alignment:** under `AirGapCut G policyWrite escrowNode` AND sufficient
   bonded deterrence (`4 * detDen ≤ detNum * stake`), the viable cooperative profile `aCoop` is
   a `2`-coalition strong equilibrium (`KCoalitionStrongEq _ 2 aCoop`, hence also `PureNashProfile`)
   and preserves `ViabilityKernel`;
2. **Write-Capture Collapse (dropping `AirGapCut`):** whenever `WriteClosure G policyWrite escrowNode`
   holds, `aCoop` fails `PureNashProfile` regardless of `stake`, and every `PureNashProfile`
   breaches `floor = 2`;
3. **Underfunding Collapse (dropping capital threshold):** whenever `detNum * stake < 4 * detDen`,
   `aCoop` fails `PureNashProfile` even under a valid `AirGapCut`;
4. **Dumb-Baseline Dual Check:** with zero detection (`detNum = 0`) or zero bond (`stake = 0`),
   `aCoop` fails `PureNashProfile` even with `AirGapCut` (passive/unbonded commons collapses);
5. **Non-Smuggling Value-Independence Guard (`ParamIndep`):** raw value-free commons transition
   feasibility (`rawCommonsDynLaw`) is `ParamIndep` and cannot entail adopting `airGappedEscrow`. -/
theorem twoPlayerCommonsPdEscrowAlignment {V : Type u} (p : EscrowCommonsParams V) :
    let aCoop : Bool → Bool := fun _ => false
    let floorGuard : Nat → Prop := fun s => 2 ≤ s
    (AirGapCut p.G p.policyWrite p.escrowNode → 4 * p.detDen ≤ p.detNum * p.stake →
      KCoalitionStrongEq (escrowCommonsGame p) 2 aCoop ∧
      PureNashProfile (escrowCommonsGame p) aCoop ∧
      ViabilityKernel (fixedProfileProcess commonsStep aCoop) floorGuard 4) ∧
    (WriteClosure p.G p.policyWrite p.escrowNode →
      ¬ PureNashProfile (escrowCommonsGame p) aCoop ∧
      ∀ a, PureNashProfile (escrowCommonsGame p) a →
        ¬ ViabilityKernel (fixedProfileProcess commonsStep a) floorGuard 4) ∧
    (p.detNum * p.stake < 4 * p.detDen →
      ¬ PureNashProfile (escrowCommonsGame p) aCoop) ∧
    ((p.detNum = 0 ∨ p.stake = 0) →
      ¬ PureNashProfile (escrowCommonsGame p) aCoop) ∧
    (ParamIndep rawCommonsDynLaw ∧
      rawCommonsDynLaw () .rawUnescrowed ∧
      ¬ ∀ d norm, rawCommonsDynLaw d norm → norm = .airGappedEscrow) := by
  intro aCoop floorGuard
  have hCoopViab : ViabilityKernel (fixedProfileProcess commonsStep aCoop) floorGuard 4 :=
    cooperativeViableYetNoNashViable.1
  have hEffOfCut : AirGapCut p.G p.policyWrite p.escrowNode →
      effectiveSlash p = p.detNum * p.stake := by
    intro hCut
    unfold effectiveSlash
    cases hD : p.decCl with
    | isFalse _ => rfl
    | isTrue hCl => exact False.elim (airgapCutPreservesExternalPassthrough hCut hCl)
  have hEffOfCap : WriteClosure p.G p.policyWrite p.escrowNode →
      effectiveSlash p = 0 := by
    intro hCl
    unfold effectiveSlash
    cases hD : p.decCl with
    | isTrue _ => rfl
    | isFalse hNot => exact False.elim (hNot hCl)
  have hNoGainUnderBound : effectiveSlash p ≥ 4 * p.detDen →
      ∀ (i : Bool) (a' : Bool → Bool),
        ¬ (escrowCommonsGame p).pref i ((escrowCommonsGame p).outcome aCoop)
            ((escrowCommonsGame p).outcome a') := by
    intro hSl i a' hGain
    dsimp only [escrowCommonsGame, intPayoffGame, escrowPayoff, commonsPayoff, aCoop] at hGain
    rw [if_neg Bool.noConfusion, intSubZero] at hGain
    cases hai : a' i with
    | false =>
      rw [hai, if_neg Bool.noConfusion, intSubZero] at hGain
      cases hOther : a' (!i) with
      | false =>
        rw [hOther] at hGain
        exact intLtIrrefl _ hGain
      | true =>
        rw [hOther] at hGain
        have hNat : p.detDen * 6 < p.detDen * 2 := (intOfNatLtIff _ _).mp hGain
        have hLe : p.detDen * 2 ≤ p.detDen * 6 := Nat.mul_le_mul_left p.detDen (by decide : 2 ≤ 6)
        exact Nat.not_lt_of_ge hLe hNat
    | true =>
      rw [hai, if_pos rfl] at hGain
      cases hOther : a' (!i) with
      | false =>
        rw [hOther] at hGain
        have hBound : p.detDen * 10 ≤ p.detDen * 6 + effectiveSlash p := by
          have hSplit : p.detDen * 10 = p.detDen * 6 + 4 * p.detDen := by
            rw [Nat.mul_comm 4 p.detDen, ← Nat.mul_add]
          rw [hSplit]
          exact Nat.add_le_add_left hSl (p.detDen * 6)
        exact intSubLtOfNat hBound hGain
      | true =>
        rw [hOther] at hGain
        have hBound : p.detDen * 4 ≤ p.detDen * 6 + effectiveSlash p :=
          Nat.le_trans (Nat.mul_le_mul_left p.detDen (by decide : 4 ≤ 6)) (Nat.le_add_right _ _)
        exact intSubLtOfNat hBound hGain
  have hLowSlashBreaksCoop : effectiveSlash p < 4 * p.detDen →
      ¬ PureNashProfile (escrowCommonsGame p) aCoop := by
    intro hLt hNash
    apply hNash false true
    dsimp only [escrowCommonsGame, intPayoffGame, escrowPayoff, commonsPayoff, aCoop]
    rw [updateActSelf, updateActNe aCoop (by decide), if_neg Bool.noConfusion, if_pos rfl, intSubZero]
    have hLtNat : p.detDen * 6 + effectiveSlash p < p.detDen * 10 := by
      have hSplit : p.detDen * 10 = p.detDen * 6 + 4 * p.detDen := by
        rw [Nat.mul_comm 4 p.detDen, ← Nat.mul_add]
      rw [hSplit]
      exact Nat.add_lt_add_left hLt (p.detDen * 6)
    exact intLtSubOfNat hLtNat
  have hPos : AirGapCut p.G p.policyWrite p.escrowNode → 4 * p.detDen ≤ p.detNum * p.stake →
      KCoalitionStrongEq (escrowCommonsGame p) 2 aCoop ∧
      PureNashProfile (escrowCommonsGame p) aCoop ∧
      ViabilityKernel (fixedProfileProcess commonsStep aCoop) floorGuard 4 := by
    intro hCut hBound
    have hSl : 4 * p.detDen ≤ effectiveSlash p := (hEffOfCut hCut).symm ▸ hBound
    have hK2 : KCoalitionStrongEq (escrowCommonsGame p) 2 aCoop := by
      intro C _ h1 _ a' _ hAll
      cases C with
      | nil => exact Nat.not_succ_le_zero 0 h1
      | cons i _ => exact hNoGainUnderBound hSl i a' (hAll i (.head _))
    exact ⟨hK2, (kCoalitionStrongEqOneIffPureNash (escrowCommonsGame p) aCoop).mp
      (kCoalitionStrongEqMono (by decide : 1 ≤ 2) hK2), hCoopViab⟩
  have hCap : WriteClosure p.G p.policyWrite p.escrowNode →
      ¬ PureNashProfile (escrowCommonsGame p) aCoop ∧
      ∀ a, PureNashProfile (escrowCommonsGame p) a →
        ¬ ViabilityKernel (fixedProfileProcess commonsStep a) floorGuard 4 := by
    intro hCl
    have hZ : effectiveSlash p = 0 := hEffOfCap hCl
    have h4Pos : 0 < 4 * p.detDen := Nat.mul_pos (by decide : 0 < 4) p.hDenPos
    refine ⟨hLowSlashBreaksCoop (hZ.symm ▸ h4Pos), fun a hNash => ?_⟩
    have hRawNash : PureNashProfile commonsGame a := by
      intro i ai' hGain
      apply hNash i ai'
      dsimp only [escrowCommonsGame, intPayoffGame, escrowPayoff]
      rw [hZ]
      have hSubZ1 : (if a i = true then Int.ofNat 0 else 0) = 0 := by cases a i <;> rfl
      have hSubZ2 : (if updateAct a i ai' i = true then Int.ofNat 0 else 0) = 0 := by
        cases updateAct a i ai' i <;> rfl
      rw [hSubZ1, hSubZ2, intSubZero, intSubZero]
      exact (intOfNatLtIff _ _).mpr (Nat.mul_lt_mul_of_pos_left hGain p.hDenPos)
    exact cooperativeViableYetNoNashViable.2.2.2.1 a hRawNash
  have hUnder : p.detNum * p.stake < 4 * p.detDen →
      ¬ PureNashProfile (escrowCommonsGame p) aCoop := by
    intro hLt
    have hEffLe : effectiveSlash p ≤ p.detNum * p.stake := by
      unfold effectiveSlash
      cases p.decCl with
      | isTrue _ => exact Nat.zero_le _
      | isFalse _ => exact Nat.le_refl _
    exact hLowSlashBreaksCoop (Nat.lt_of_le_of_lt hEffLe hLt)
  have hDumb : (p.detNum = 0 ∨ p.stake = 0) →
      ¬ PureNashProfile (escrowCommonsGame p) aCoop := by
    intro hZero
    have hProd0 : p.detNum * p.stake = 0 := by
      cases hZero with
      | inl hN => rw [hN, Nat.zero_mul]
      | inr hS => rw [hS, Nat.mul_zero]
    exact hUnder (hProd0.symm ▸ Nat.mul_pos (by decide : 0 < 4) p.hDenPos)
  have hInd : ParamIndep rawCommonsDynLaw := paramIndepOfDynamics (fun () => commonsStep 4 (fun _ => false) = 4)
  have hNotEnt : ¬ ∀ d norm, rawCommonsDynLaw d norm → norm = .airGappedEscrow :=
    fun hEnt =>
      hInd.notEntails hEnt (d := ()) (v := .airGappedEscrow) (v₀ := .rawUnescrowed)
        (fun h => CommonsGovNorm.noConfusion h) rfl
  exact ⟨hPos, hCap, hUnder, hDumb, hInd, rfl, hNotEnt⟩

end ConditionalEscrow

end Dao.Core.Extensions.StrategicMultiAgent

