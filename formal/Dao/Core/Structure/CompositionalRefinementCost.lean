import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Structure.RefinementDelayPhase

set_option autoImplicit false
set_option genInjectivity false

/-!
# Compositional Observation Latency Ceiling and Multi-Step Revision Corridors

When observation maps are built inductively from atomic probes, adding distinctions simultaneously
refines what the observer sees and lengthens the time required to read it. Against a drift
deadline, this yields a closed-form ceiling on total evaluation latency that does not refer back
to the viability fixed point. On the revision side, individual rule deletions that each preserve
an escape corridor can compose to seal it completely, unless every deletion stays disjoint from a
witnessed corridor.

**Main theorem.** `compositionalLatencyCeiling`: for any drift plant, probe bank, and syntax
term `ObsTerm` whose endogenous evaluation latency meets or exceeds a `CutAt` drift cutoff `N`,
`OneOperator.CanKeep` fails at that state regardless of how finely the term separates states.

**Main theorem.** `endogenousSweetSpotWitness`: on a concrete drift plant with atomic probes,
a single-probe term (latency 1) achieves `OneOperator.CanKeep` while both the constant term
(latency 0, blind fiber split) and a paired term (latency 2, crossing the deadline) fail.

**Main theorem.** `twoLocalFixesSealEscapeWitness`: two rule deletions that each strictly rescue
a doomed state and each individually preserve a bounded escape corridor compose via
`applyRevisions` to permanently block escape for every step bound.

**Main theorem.** `corridorDisjointChainPreservesEscape`: an arbitrary-length list of edge
deletions preserves `BoundedEscape` whenever every deletion in the chain is disjoint from the
corridor.

## Source -> Transformation -> Cost Ledger

- **Observation & latency source:** an external bank of binary probes `P → S → Bool` assembled
  via `ObsTerm` (`const`, `atom`, `pair`), plus physical drift steps (`DriftPlant.drift`).
- **Transformation:** evaluating a syntax tree yields both its reading (`evalObs`) and its
  additive evaluation latency (`evalLatency`); rule revision iterates edge deletion
  (`applyRevisions`).
- **Cost:** every paired probe refines `Refines` while strictly adding the partner's latency
  against the `CutAt` horizon; preserving re-revisability across a chain of revisions requires
  each deletion to avoid the edges of a surviving escape corridor.

## Assumes / Does Not Show

- **Assumes.** Sequential additive probe latency (`const` costs 0, `atom` costs 1, `pair` sums
  its subterms); parallel sensing or shared caching would require a different latency algebra.
  Revisions are supplied externally as edge-deletion predicates on a fixed carrier.
- **Does not show (`验 ⊭`, `独 ⊭`).** Finite-prefix logs cannot detect late drift breaches
  (`endoPrefixAlarmMissesBreach` via `FiniteLog.splitPassesBad`). Nor does any descriptive law
  linking probe latency to drift deadlines select an evaluative priority between observation
  detail, control margin, and re-revision freedom (`compositionalLawIndepOfPriority` via
  `Boundaries.ParamIndep`). This module does not model how probes or revision predicates are
  discovered.
-/

namespace Dao.Core.Structure.CompositionalRefinementCost

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Structure.RefinementDelayPhase

universe u v w

/-! ## 1. Inductive Compositional Observation Algebra with Endogenous Latency -/

/-- Values produced by evaluating an `ObsTerm`. -/
inductive ObsVal where
  | unit
  | bit (b : Bool)
  | both (v₁ v₂ : ObsVal)
  deriving DecidableEq

/-- Inductive syntax tree of compositional observations built over atomic probes `P` on `S`. -/
inductive ObsTerm (S : Type u) (P : Type v) where
  | const
  | atom (p : P)
  | pair (e₁ e₂ : ObsTerm S P)

/-- Observation reading induced structurally from `ObsTerm` and a probe bank `probe`. -/
def evalObs {S : Type u} {P : Type v} (probe : P → S → Bool) : ObsTerm S P → S → ObsVal
  | .const, _ => .unit
  | .atom p, s => .bit (probe p s)
  | .pair e₁ e₂, s => .both (evalObs probe e₁ s) (evalObs probe e₂ s)

/-- Endogenous evaluation latency derived from the same `ObsTerm` syntax tree (sequential cost). -/
def evalLatency {S : Type u} {P : Type v} : ObsTerm S P → Nat
  | .const => 0
  | .atom _ => 1
  | .pair e₁ e₂ => evalLatency e₁ + evalLatency e₂

/-- Control `Triple` pairing a drift plant with an `ObsTerm` at its own endogenous latency. -/
def termTriple {S : Type u} {A : Type v} {P : Type w}
    (M : DriftPlant S A) (probe : P → S → Bool) (e : ObsTerm S P) : Triple S A ObsVal :=
  delayTriple M (evalObs probe e) (evalLatency e)

/-- Every term refines `const`. -/
theorem constRefinedByAll {S : Type u} {P : Type v} (probe : P → S → Bool) (e : ObsTerm S P) :
    Refines (evalObs probe .const) (evalObs probe e) :=
  fun _ _ _ => rfl

/-- Extract the left child of a pair (without wildcard branches). -/
private def ObsVal.leftOrSelf : ObsVal → ObsVal
  | .unit => .unit
  | .bit b => .bit b
  | .both x _ => x

/-- Extract the right child of a pair (without wildcard branches). -/
private def ObsVal.rightOrSelf : ObsVal → ObsVal
  | .unit => .unit
  | .bit b => .bit b
  | .both _ y => y

/-- Extract the bit of an atomic observation (without wildcard branches). -/
private def ObsVal.bitOrFalse : ObsVal → Bool
  | .unit => false
  | .bit b => b
  | .both _ _ => false

/-- Pairing refines its left subterm. -/
theorem pairRefinesLeft {S : Type u} {P : Type v} (probe : P → S → Bool)
    (e₁ e₂ : ObsTerm S P) :
    Refines (evalObs probe e₁) (evalObs probe (.pair e₁ e₂)) :=
  fun _ _ h => congrArg ObsVal.leftOrSelf h

/-- Pairing refines its right subterm. -/
theorem pairRefinesRight {S : Type u} {P : Type v} (probe : P → S → Bool)
    (e₁ e₂ : ObsTerm S P) :
    Refines (evalObs probe e₂) (evalObs probe (.pair e₁ e₂)) :=
  fun _ _ h => congrArg ObsVal.rightOrSelf h

/-- Latency of a pair is the sum of its subterms' latencies. -/
theorem pairLatencyAdd {S : Type u} {P : Type v} (e₁ e₂ : ObsTerm S P) :
    evalLatency (.pair e₁ e₂) = evalLatency e₁ + evalLatency e₂ := rfl

theorem pairLatencyGeLeft {S : Type u} {P : Type v} (e₁ e₂ : ObsTerm S P) :
    evalLatency e₁ ≤ evalLatency (.pair e₁ e₂) :=
  Nat.le_add_right _ _

theorem pairLatencyGeRight {S : Type u} {P : Type v} (e₁ e₂ : ObsTerm S P) :
    evalLatency e₂ ≤ evalLatency (.pair e₁ e₂) :=
  Nat.le_add_left _ _

/-- Pairing with a positive-latency term strictly increases evaluation latency. -/
theorem pairLatencyStrictLeft {S : Type u} {P : Type v} (e₁ e₂ : ObsTerm S P)
    (hPos : 0 < evalLatency e₂) :
    evalLatency e₁ < evalLatency (.pair e₁ e₂) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPos (evalLatency e₁)) (Nat.le_refl _)

/-- At a fixed exogenous delay `τ`, pairing preserves `CanKeep` from either subterm. -/
theorem pairPreservesCanKeepAtFixedDelay {S : Type u} {A : Type v} {P : Type w}
    (M : DriftPlant S A) (probe : P → S → Bool) (τ : Nat) (e₁ e₂ : ObsTerm S P) {s : S}
    (hKeep : CanKeep (delayTriple M (evalObs probe e₁) τ) s) :
    CanKeep (delayTriple M (evalObs probe (.pair e₁ e₂)) τ) s :=
  refinesMonotoneCanKeep (delayProcess M τ) (delayGuard M τ)
    (pairRefinesLeft probe e₁ e₂) hKeep

/-- Whether a term contains at least one atomic probe. -/
def hasAtom {S : Type u} {P : Type v} : ObsTerm S P → Bool
  | .const => false
  | .atom _ => true
  | .pair e₁ e₂ => hasAtom e₁ || hasAtom e₂

theorem evalLatencyPosIffHasAtom {S : Type u} {P : Type v} (e : ObsTerm S P) :
    0 < evalLatency e ↔ hasAtom e = true := by
  induction e with
  | const => exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => Bool.noConfusion h⟩
  | atom _ => exact ⟨fun _ => rfl, fun _ => Nat.succ_pos 0⟩
  | pair e₁ e₂ ih₁ ih₂ =>
    show 0 < evalLatency e₁ + evalLatency e₂ ↔ (hasAtom e₁ || hasAtom e₂) = true
    constructor
    · intro hPos
      cases h₁ : hasAtom e₁ with
      | true => rfl
      | false =>
        have hZero₁ : evalLatency e₁ = 0 :=
          Nat.eq_zero_of_not_pos fun hp => Bool.noConfusion ((ih₁.mp hp).symm.trans h₁)
        rw [hZero₁, Nat.zero_add] at hPos
        exact ih₂.mp hPos
    · intro hOr
      cases h₁ : hasAtom e₁ with
      | true =>
        exact Nat.lt_of_lt_of_le (ih₁.mpr h₁) (Nat.le_add_right _ _)
      | false =>
        rw [h₁] at hOr
        exact Nat.lt_of_lt_of_le (ih₂.mpr hOr) (Nat.le_add_left _ _)

/-! ## 2. Non-Recursive Closed-Form Compositional Depth Ceiling -/

/-- **Compositional Latency Ceiling (`compositionalLatencyCeiling`):**
given an antitone drift margin cutoff `N` at state `s`, **every** `ObsTerm` whose endogenous
latency satisfies `N ≤ evalLatency e` loses `CanKeep` at `s`, regardless of how finely
`evalObs probe e` separates states. -/
theorem compositionalLatencyCeiling {S : Type u} {A : Type v} {P : Type w}
    (M : DriftPlant S A) (probe : P → S → Bool) (e : ObsTerm S P) {s : S} {N : Nat}
    (hAnti : AntitoneNat (fun k => M.floor ≤ M.margin (driftIter M k s)))
    (hCut : CutAt (fun k => M.floor ≤ M.margin (driftIter M k s)) N)
    (hOver : N ≤ evalLatency e) :
    ¬ CanKeep (termTriple M probe e) s :=
  fun hKeep => Nat.not_lt_of_ge hOver
    ((sweetSpotIff M (evalObs probe e) (evalLatency e) N s hAnti hCut).mp hKeep).1

/-- Non-recursive closed-form necessary condition: `CanKeep` forces `evalLatency e < N`. -/
theorem canKeepImpliesLatencyLt {S : Type u} {A : Type v} {P : Type w}
    (M : DriftPlant S A) (probe : P → S → Bool) (e : ObsTerm S P) {s : S} {N : Nat}
    (hAnti : AntitoneNat (fun k => M.floor ≤ M.margin (driftIter M k s)))
    (hCut : CutAt (fun k => M.floor ≤ M.margin (driftIter M k s)) N)
    (hKeep : CanKeep (termTriple M probe e) s) :
    evalLatency e < N :=
  ((sweetSpotIff M (evalObs probe e) (evalLatency e) N s hAnti hCut).mp hKeep).1

/-- **State-uniform ceiling:** if every state hits its antitone margin cutoff at or before `N`,
then every `ObsTerm` with `N ≤ evalLatency e` loses `CanKeep` at **every** state `s : S`. -/
theorem compositionalLatencyCeilingAll {S : Type u} {A : Type v} {P : Type w}
    (M : DriftPlant S A) (probe : P → S → Bool) (e : ObsTerm S P) {N : Nat}
    (hUniform : ∀ s : S,
      AntitoneNat (fun k => M.floor ≤ M.margin (driftIter M k s)) ∧
      ∃ Ns, Ns ≤ N ∧ CutAt (fun k => M.floor ≤ M.margin (driftIter M k s)) Ns)
    (hOver : N ≤ evalLatency e) :
    ∀ s : S, ¬ CanKeep (termTriple M probe e) s := by
  intro s
  obtain ⟨hAnti, Ns, hLe, hCut⟩ := hUniform s
  exact compositionalLatencyCeiling M probe e hAnti hCut (Nat.le_trans hLe hOver)

/-- Once a term crosses the cutoff `N`, pairing it with any further observation still collapses. -/
theorem ceilingBlocksPairing {S : Type u} {A : Type v} {P : Type w}
    (M : DriftPlant S A) (probe : P → S → Bool) (e₁ e₂ : ObsTerm S P) {s : S} {N : Nat}
    (hAnti : AntitoneNat (fun k => M.floor ≤ M.margin (driftIter M k s)))
    (hCut : CutAt (fun k => M.floor ≤ M.margin (driftIter M k s)) N)
    (hOver : N ≤ evalLatency e₁) :
    ¬ CanKeep (termTriple M probe (.pair e₁ e₂)) s ∧
    ¬ CanKeep (termTriple M probe (.pair e₂ e₁)) s :=
  ⟨compositionalLatencyCeiling M probe (.pair e₁ e₂) hAnti hCut
      (Nat.le_trans hOver (pairLatencyGeLeft e₁ e₂)),
   compositionalLatencyCeiling M probe (.pair e₂ e₁) hAnti hCut
      (Nat.le_trans hOver (pairLatencyGeRight e₂ e₁))⟩

/-- Connection to `Deadlines.NoReturnAt` via `RefinementDelayPhase.noReturnBlocksDelay`. -/
theorem noReturnBlocksTerm {S : Type u} {A : Type v} {P : Type w}
    (M : DriftPlant S A) (probe : P → S → Bool) (e : ObsTerm S P)
    {feasible : (Nat → Unit → Nat) → Prop} {s : S} {N : Nat}
    (hAnti : AntitoneNat (fun k => M.floor ≤ M.margin (driftIter M k s)))
    (hCut : CutAt (fun k => M.floor ≤ M.margin (driftIter M k s)) N)
    (hNoRet : NoReturnAt feasible (floorViable M.floor) (driftCourse M s) N)
    (hOver : N ≤ evalLatency e) :
    ¬ Recoverable feasible (floorViable M.floor) (driftCourse M s) (evalLatency e) ∧
    ¬ delayGuard M (evalLatency e) s ∧
    ¬ CanKeep (termTriple M probe e) s :=
  noReturnBlocksDelay M (evalObs probe e) hAnti hCut hNoRet hOver

/-! ## 3. Concrete Endogenous Sweet-Spot Witness (Zero Exogenous Latency Table) -/

/-- Three reserve levels with an irrelevant nuisance bit `detail`. -/
inductive EndoState where
  | full (detail : Bool)
  | worn (detail : Bool)
  | breached (detail : Bool)

def EndoState.detail : EndoState → Bool
  | .full d => d
  | .worn d => d
  | .breached d => d

/-- Drift drops reserve from `full` to `worn` to `breached`; action `true` restores non-breached
states to `full`, while `false` drops to `breached`; safety floor is `1`. -/
def endoPlant : DriftPlant EndoState Bool where
  drift
    | .full d => .worn d
    | .worn d => .breached d
    | .breached d => .breached d
  actuate s a :=
    match a, s with
    | true, .full d => .full d
    | true, .worn d => .full d
    | true, .breached d => .breached d
    | false, s => .breached s.detail
  margin
    | .full _ => 2
    | .worn _ => 1
    | .breached _ => 0
  floor := 1

/-- Atomic probe bank: `isFull` tests reserve level; `nuisance` reads the irrelevant `detail` bit. -/
inductive EndoProbe where
  | isFull
  | nuisance

def endoProbe : EndoProbe → EndoState → Bool
  | .isFull, .full _ => true
  | .isFull, .worn _ => false
  | .isFull, .breached _ => false
  | .nuisance, s => s.detail

theorem endoStartCutAt (d : Bool) :
    AntitoneNat (fun k => endoPlant.floor ≤ endoPlant.margin (driftIter endoPlant k (.full d))) ∧
    CutAt (fun k => endoPlant.floor ≤ endoPlant.margin (driftIter endoPlant k (.full d))) 2 := by
  have hIter : ∀ k : Nat, driftIter endoPlant k (.full d) =
      match k with | 0 => .full d | 1 => .worn d | _ + 2 => .breached d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show endoPlant.drift (driftIter endoPlant k (.full d)) = _
      rw [ih]
      cases k with
      | zero => rfl
      | succ k => cases k <;> rfl
  refine ⟨fun m n hLe hHold => ?_, ?_, ?_⟩
  · change 1 ≤ endoPlant.margin (driftIter endoPlant m (.full d))
    change 1 ≤ endoPlant.margin (driftIter endoPlant n (.full d)) at hHold
    rw [hIter] at hHold ⊢
    cases m with
    | zero => exact Nat.succ_le_succ (Nat.zero_le 1)
    | succ m =>
      cases m with
      | zero => exact Nat.le_refl 1
      | succ m =>
        cases n with
        | zero => exact absurd hLe (Nat.not_succ_le_zero _)
        | succ n =>
          cases n with
          | zero => exact absurd (Nat.le_of_succ_le_succ hLe) (Nat.not_succ_le_zero _)
          | succ n => exact hHold
  · change ¬ (1 ≤ endoPlant.margin (driftIter endoPlant 2 (.full d)))
    rw [hIter]
    exact fun h => Nat.not_succ_le_zero 0 h
  · intro n hn
    change 1 ≤ endoPlant.margin (driftIter endoPlant n (.full d))
    rw [hIter]
    cases n with
    | zero => exact Nat.succ_le_succ (Nat.zero_le 1)
    | succ n =>
      cases n with
      | zero => exact Nat.le_refl 1
      | succ n => exact absurd hn (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

/-- Every state in `endoPlant` hits its antitone cutoff by `N = 2`. -/
theorem endoUniformCutAt :
    ∀ s : EndoState,
      AntitoneNat (fun k => endoPlant.floor ≤ endoPlant.margin (driftIter endoPlant k s)) ∧
      ∃ Ns, Ns ≤ 2 ∧ CutAt (fun k => endoPlant.floor ≤ endoPlant.margin (driftIter endoPlant k s)) Ns
  | .full d =>
    let ⟨hA, hC⟩ := endoStartCutAt d
    ⟨hA, 2, Nat.le_refl 2, hC⟩
  | .worn d => by
    have hIter : ∀ k : Nat, driftIter endoPlant k (.worn d) =
        match k with | 0 => .worn d | _ + 1 => .breached d := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        show endoPlant.drift (driftIter endoPlant k (.worn d)) = _
        rw [ih]
        cases k <;> rfl
    refine ⟨fun m n hLe hHold => ?_, 1, Nat.succ_le_succ (Nat.zero_le 1), ?_, ?_⟩
    · change 1 ≤ endoPlant.margin (driftIter endoPlant m (.worn d))
      change 1 ≤ endoPlant.margin (driftIter endoPlant n (.worn d)) at hHold
      rw [hIter] at hHold ⊢
      cases m with
      | zero => exact Nat.le_refl 1
      | succ m =>
        cases n with
        | zero => exact absurd hLe (Nat.not_succ_le_zero _)
        | succ n => exact hHold
    · change ¬ (1 ≤ endoPlant.margin (driftIter endoPlant 1 (.worn d)))
      rw [hIter]; exact fun h => Nat.not_succ_le_zero 0 h
    · intro n hn
      cases n with
      | zero => exact Nat.le_refl 1
      | succ n => exact absurd hn (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le n)))
  | .breached d => by
    have hIter : ∀ k : Nat, driftIter endoPlant k (.breached d) = .breached d := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        show endoPlant.drift (driftIter endoPlant k (.breached d)) = .breached d
        rw [ih]; rfl
    refine ⟨fun m n _ hHold => ?_, 0, Nat.zero_le 2, ?_, fun _ hn => absurd hn (Nat.not_lt_zero _)⟩
    · change 1 ≤ endoPlant.margin (driftIter endoPlant m (.breached d))
      change 1 ≤ endoPlant.margin (driftIter endoPlant n (.breached d)) at hHold
      rw [hIter] at hHold ⊢
      exact hHold
    change ¬ (1 ≤ endoPlant.margin (driftIter endoPlant 0 (.breached d)))
    rw [hIter]; exact fun h => Nat.not_succ_le_zero 0 h

private theorem endoAtomFullCanKeep (d₀ : Bool) :
    CanKeep (termTriple endoPlant endoProbe (.atom .isFull)) (.full d₀) := by
  refine (canKeepIff (termTriple endoPlant endoProbe (.atom .isFull)) (.full d₀)).mpr
    ⟨fun s => ∃ d, s = .full d, ⟨d₀, rfl⟩, ?_⟩
  rintro r ⟨d, rfl⟩
  refine ⟨true, fun x hx => ?_⟩
  cases x with
  | worn _ => exact absurd (congrArg ObsVal.bitOrFalse hx) Bool.noConfusion
  | breached _ => exact absurd (congrArg ObsVal.bitOrFalse hx) Bool.noConfusion
  | full dx =>
    have hGuard : delayGuard endoPlant 1 (.full dx) := fun k hk => by
      cases k with
      | zero => exact Nat.succ_le_succ (Nat.zero_le 1)
      | succ k =>
        cases k with
        | zero => exact Nat.le_refl 1
        | succ k => exact absurd (Nat.le_of_succ_le_succ hk) (Nat.not_succ_le_zero k)
    refine ⟨hGuard, ⟨.full dx, rfl⟩, fun t ht => ⟨dx, ht⟩⟩

/-- **Endogenous Sweet-Spot Witness (`endogenousSweetSpotWitness`):**
with ZERO exogenous latency assignment, at `s₀ := .full false`:
- depth-0 `.const` (`evalLatency = 0`) fails via blind `FiberSplit` on `delayGuard 0`,
- depth-1 `.atom .isFull` (`evalLatency = 1 < 2`) achieves `CanKeep`,
- depth-2 `.pair (.atom .isFull) (.atom .nuisance)` (`evalLatency = 2 = N`) would succeed at a
  hypothetical latency 1, yet collapses at its own endogenous latency 2. -/
theorem endogenousSweetSpotWitness :
    let e0 : ObsTerm EndoState EndoProbe := .const
    let e1 : ObsTerm EndoState EndoProbe := .atom .isFull
    let e2 : ObsTerm EndoState EndoProbe := .pair (.atom .isFull) (.atom .nuisance)
    let s0 : EndoState := .full false
    evalLatency e0 = 0 ∧ evalLatency e1 = 1 ∧ evalLatency e2 = 2 ∧
    Refines (evalObs endoProbe e0) (evalObs endoProbe e1) ∧
    Refines (evalObs endoProbe e1) (evalObs endoProbe e2) ∧
    (∃ x y, evalObs endoProbe e0 x = evalObs endoProbe e0 y ∧
      evalObs endoProbe e1 x ≠ evalObs endoProbe e1 y) ∧
    (∃ x y, evalObs endoProbe e1 x = evalObs endoProbe e1 y ∧
      evalObs endoProbe e2 x ≠ evalObs endoProbe e2 y) ∧
    FiberSplit (evalObs endoProbe e0) (delayGuard endoPlant 0) ∧
    ¬ CanKeep (termTriple endoPlant endoProbe e0) s0 ∧
    CanKeep (termTriple endoPlant endoProbe e1) s0 ∧
    CanKeep (delayTriple endoPlant (evalObs endoProbe e2) 1) s0 ∧
    ¬ CanKeep (termTriple endoPlant endoProbe e2) s0 := by
  have ⟨hAnti, hCut⟩ := endoStartCutAt false
  have hSplit0 : FiberSplit (evalObs endoProbe .const) (delayGuard endoPlant 0) :=
    ⟨.full false, .breached false, rfl,
     fun k hk => by cases Nat.eq_zero_of_le_zero hk; exact Nat.succ_le_succ (Nat.zero_le 1),
     fun h => Nat.not_succ_le_zero 0 (h 0 (Nat.le_refl 0))⟩
  have hFail0 : ¬ CanKeep (termTriple endoPlant endoProbe .const) (.full false) := fun hKeep =>
    let ⟨_, ok⟩ := (gfpFixed (chooseOpMono (termTriple endoPlant endoProbe .const)) _).mp hKeep
    Nat.not_succ_le_zero 0 ((ok (.breached false) rfl).1 0 (Nat.le_refl 0))
  have hKeep1 := endoAtomFullCanKeep false
  have hKeep2At1 : CanKeep (delayTriple endoPlant (evalObs endoProbe
      (.pair (.atom .isFull) (.atom .nuisance))) 1) (.full false) :=
    pairPreservesCanKeepAtFixedDelay endoPlant endoProbe 1 (.atom .isFull) (.atom .nuisance) hKeep1
  have hFail2 : ¬ CanKeep (termTriple endoPlant endoProbe
      (.pair (.atom .isFull) (.atom .nuisance))) (.full false) :=
    compositionalLatencyCeiling endoPlant endoProbe (.pair (.atom .isFull) (.atom .nuisance))
      hAnti hCut (Nat.le_refl 2)
  refine ⟨rfl, rfl, rfl,
    constRefinedByAll endoProbe (.atom .isFull),
    pairRefinesLeft endoProbe (.atom .isFull) (.atom .nuisance),
    ⟨.full false, .breached false, rfl, by decide⟩,
    ⟨.full false, .full true, rfl, by decide⟩,
    hSplit0, hFail0, hKeep1, hKeep2At1, hFail2⟩

/-! ## 4. Multi-Step Non-Conservative Revision Chains & Corridor Preservation -/

/-- Iterated edge-deletion revision chain applied left to right. -/
def applyRevisions {S : Type u} {A : Type v} (P : Process S A) :
    List (S → A → S → Prop) → Process S A
  | [] => P
  | r :: rs => applyRevisions (removeEdge P r) rs

theorem applyRevisionsStepIff {S : Type u} {A : Type v} (P : Process S A)
    (revs : List (S → A → S → Prop)) (s : S) (a : A) (t : S) :
    (applyRevisions P revs).step s a t ↔ P.step s a t ∧ ∀ r, r ∈ revs → ¬ r s a t := by
  induction revs generalizing P with
  | nil => exact ⟨fun h => ⟨h, fun _ hm => nomatch hm⟩, fun h => h.1⟩
  | cons r rs ih =>
    constructor
    · intro h
      obtain ⟨⟨hStep, hNotR⟩, hRest⟩ := (ih (removeEdge P r)).mp h
      refine ⟨hStep, fun q hq => ?_⟩
      cases hq with
      | head => exact hNotR
      | tail _ hm => exact hRest q hm
    · rintro ⟨hStep, hAll⟩
      exact (ih (removeEdge P r)).mpr
        ⟨⟨hStep, hAll r (.head rs)⟩, fun q hq => hAll q (.tail r hq)⟩

theorem applyRevisionsAppend {S : Type u} {A : Type v} (P : Process S A)
    (rs₁ rs₂ : List (S → A → S → Prop)) :
    applyRevisions P (rs₁ ++ rs₂) = applyRevisions (applyRevisions P rs₁) rs₂ := by
  induction rs₁ generalizing P with
  | nil => rfl
  | cons r rs ih => exact ih (removeEdge P r)

/-- Iterated edge deletion never breaks an existing `ViabilityKernel`. -/
theorem applyRevisionsPreservesViability {S : Type u} {A : Type v}
    (P : Process S A) (revs : List (S → A → S → Prop)) (G : S → Prop) {s : S}
    (hViab : ViabilityKernel P G s) :
    ViabilityKernel (applyRevisions P revs) G s := by
  have hMono : ∀ {x y : S}, Reach (applyRevisions P revs) x y → Reach P x y := by
    intro x y ⟨w, hTr⟩
    induction hTr with
    | nil => exact Reach.refl _ _
    | cons hStep _ ih =>
      exact Reach.trans (Reach.ofStep ((applyRevisionsStepIff P revs _ _ _).mp hStep).1) ih
  exact fun t ht => hViab t (hMono ht)

/-- A revision `r` is disjoint from `Corridor` when it removes no edge staying inside `Corridor`. -/
def DisjointFromCorridor {S : Type u} {A : Type v}
    (Corridor : S → Prop) (r : S → A → S → Prop) : Prop :=
  ∀ x a y, Corridor x → Corridor y → ¬ r x a y

theorem boundedEscapeCorridorHead {S : Type u} {A : Type v} {P : Process S A}
    {Corridor Target : S → Prop} {B : Nat} {s : S}
    (hEsc : BoundedEscape P Corridor Target B s) : Corridor s := by
  cases hEsc with
  | done hc _ => exact hc
  | step hc _ _ => exact hc

/-- Exact characterization of `BoundedEscape` across a multi-step revision chain. -/
theorem boundedEscapeApplyRevisionsIff {S : Type u} {A : Type v}
    (P : Process S A) (revs : List (S → A → S → Prop))
    (Corridor Target : S → Prop) (B : Nat) (s : S) :
    BoundedEscape (applyRevisions P revs) Corridor Target B s ↔
      BoundedEscapeAvoiding P (fun x a y => ∃ r, r ∈ revs ∧ r x a y) Corridor Target B s := by
  constructor
  · intro h
    induction h with
    | done hc ht => exact .done hc ht
    | step hc hst _ ih =>
      obtain ⟨hStep, hAll⟩ := (applyRevisionsStepIff P revs _ _ _).mp hst
      exact .step hc hStep (fun ⟨r, hr, hHit⟩ => hAll r hr hHit) ih
  · intro h
    induction h with
    | done hc ht => exact .done hc ht
    | step hc hst hnb _ ih =>
      exact .step hc ((applyRevisionsStepIff P revs _ _ _).mpr
        ⟨hst, fun r hr hHit => hnb ⟨r, hr, hHit⟩⟩) ih

/-- **Corridor-Disjoint Chain Preservation (`corridorDisjointChainPreservesEscape`):**
an arbitrary-length list of edge deletions `revs` preserves `BoundedEscape` whenever every
revision in `revs` is disjoint from `Corridor`. -/
theorem corridorDisjointChainPreservesEscape {S : Type u} {A : Type v}
    (P : Process S A) (revs : List (S → A → S → Prop))
    (Corridor Target : S → Prop) (B : Nat) (s : S)
    (hDisj : ∀ r, r ∈ revs → DisjointFromCorridor Corridor r)
    (hEsc : BoundedEscape P Corridor Target B s) :
    BoundedEscape (applyRevisions P revs) Corridor Target B s := by
  induction hEsc with
  | done hc ht => exact .done hc ht
  | step hc hst rest ih =>
    have hNextC : Corridor _ := boundedEscapeCorridorHead rest
    exact .step hc
      ((applyRevisionsStepIff P revs _ _ _).mpr
        ⟨hst, fun r hr => hDisj r hr _ _ _ hc hNextC⟩)
      ih

/-! ### Non-Compositionality Wall & Corridor-Disjointness Sharpness -/

/-- States for the two-fix compositionality counterexample. -/
inductive ChainState where
  | r1
  | r2
  | s2
  | hub
  | bad

/-- Actions: `a1` and `a2` rescue `s2` redundantly while leaking `r1` and `r2` to `bad`. -/
inductive ChainAct where
  | a1
  | a2
  | esc

def chainStepBool (s : ChainState) (a : ChainAct) (t : ChainState) : Bool :=
  match s with
  | .r1 => match a with
    | .a1 => match t with
      | .bad => true | .r1 => false | .r2 => false | .s2 => false | .hub => false
    | .a2 => false
    | .esc => match t with
      | .hub => true | .r1 => false | .r2 => false | .s2 => false | .bad => false
  | .r2 => match a with
    | .a1 => false
    | .a2 => match t with
      | .bad => true | .r1 => false | .r2 => false | .s2 => false | .hub => false
    | .esc => match t with
      | .hub => true | .r1 => false | .r2 => false | .s2 => false | .bad => false
  | .s2 => match a with
    | .a1 => match t with
      | .hub => true | .r1 => false | .r2 => false | .s2 => false | .bad => false
    | .a2 => match t with
      | .hub => true | .r1 => false | .r2 => false | .s2 => false | .bad => false
    | .esc => false
  | .hub => match a with
    | .a1 => false
    | .a2 => false
    | .esc => match t with
      | .hub => true | .r1 => false | .r2 => false | .s2 => false | .bad => false
  | .bad => match a with
    | .a1 => false
    | .a2 => false
    | .esc => match t with
      | .bad => true | .r1 => false | .r2 => false | .s2 => false | .hub => false

def chainProc : Process ChainState ChainAct where
  step s a t := chainStepBool s a t = true

def chainGuard (s : ChainState) : Prop := s ≠ .bad
def chainTarget (s : ChainState) : Prop := s = .hub
def chainCorridor (s : ChainState) : Prop := s = .s2 ∨ s = .hub

/-- Two local fixes banning `a1` and `a2` globally (each rescuing one doomed state). -/
def revBanA1 (_ : ChainState) (a : ChainAct) (_ : ChainState) : Prop := a = .a1
def revBanA2 (_ : ChainState) (a : ChainAct) (_ : ChainState) : Prop := a = .a2

/-- Two corridor-disjoint targeted fixes deleting only the leaking edges to `bad`. -/
def revSurg1 (s : ChainState) (a : ChainAct) (t : ChainState) : Prop :=
  s = .r1 ∧ a = .a1 ∧ t = .bad
def revSurg2 (s : ChainState) (a : ChainAct) (t : ChainState) : Prop :=
  s = .r2 ∧ a = .a2 ∧ t = .bad

private theorem chainViableOfBadEdgeRemoved (revs : List (ChainState → ChainAct → ChainState → Prop))
    (s₀ : ChainState) (hSafe : s₀ = .r1 ∨ s₀ = .r2 ∨ s₀ = .hub)
    (hNoR1 : s₀ = .r1 → ∃ r, r ∈ revs ∧ r .r1 .a1 .bad)
    (hNoR2 : s₀ = .r2 → ∃ r, r ∈ revs ∧ r .r2 .a2 .bad) :
    ViabilityKernel (applyRevisions chainProc revs) chainGuard s₀ := by
  refine ViabilityCert.kernel (K := fun s => s = s₀ ∨ s = .hub) ⟨?_, ?_⟩ (Or.inl rfl)
  · intro s hs
    cases hs with
    | inl he =>
      subst he
      rcases hSafe with rfl | rfl | rfl <;> exact fun h => nomatch h
    | inr he => subst he; exact fun h => nomatch h
  · intro s a t hStep hs
    obtain ⟨hBase, hAvoid⟩ := (applyRevisionsStepIff chainProc revs s a t).mp hStep
    cases hs with
    | inl he =>
      subst he
      rcases hSafe with rfl | rfl | rfl
      · cases a <;> cases t <;> first
          | exact Or.inr rfl
          | exact absurd rfl (by decide : chainStepBool .r1 _ _ ≠ true)
          | (obtain ⟨r, hr, hHit⟩ := hNoR1 rfl; exact absurd hHit (hAvoid r hr))
          | exact Bool.noConfusion hBase
      · cases a <;> cases t <;> first
          | exact Or.inr rfl
          | (obtain ⟨r, hr, hHit⟩ := hNoR2 rfl; exact absurd hHit (hAvoid r hr))
          | exact Bool.noConfusion hBase
      · cases a <;> cases t <;> first
          | exact Or.inr rfl
          | exact Bool.noConfusion hBase
    | inr he =>
      subst he
      cases a <;> cases t <;> first
        | exact Or.inr rfl
        | exact Bool.noConfusion hBase

/-- **Non-Compositionality Wall (`twoLocalFixesSealEscapeWitness`):**
`revBanA1` alone strictly rescues `r1` and preserves `s2`'s 1-step escape to `hub`;
`revBanA2` alone strictly rescues `r2` and preserves `s2`'s 1-step escape to `hub`;
yet composing `[revBanA1, revBanA2]` permanently locks `s2` out of `hub` for every bound `B`,
whereas the corridor-disjoint chain `[revSurg1, revSurg2]` rescues both and preserves escape. -/
theorem twoLocalFixesSealEscapeWitness :
    ¬ ViabilityKernel chainProc chainGuard .r1 ∧
    ¬ ViabilityKernel chainProc chainGuard .r2 ∧
    (StrictlyRescues chainProc (applyRevisions chainProc [revBanA1]) chainGuard .r1 ∧
      BoundedEscape (applyRevisions chainProc [revBanA1]) chainCorridor chainTarget 1 .s2) ∧
    (StrictlyRescues chainProc (applyRevisions chainProc [revBanA2]) chainGuard .r2 ∧
      BoundedEscape (applyRevisions chainProc [revBanA2]) chainCorridor chainTarget 1 .s2) ∧
    (¬ DisjointFromCorridor chainCorridor revBanA1 ∧
      ¬ DisjointFromCorridor chainCorridor revBanA2) ∧
    (∀ B, ¬ BoundedEscape (applyRevisions chainProc [revBanA1, revBanA2])
      chainCorridor chainTarget B .s2) ∧
    (StrictlyRescues chainProc (applyRevisions chainProc [revSurg1, revSurg2]) chainGuard .r1 ∧
      StrictlyRescues chainProc (applyRevisions chainProc [revSurg1, revSurg2]) chainGuard .r2 ∧
      BoundedEscape (applyRevisions chainProc [revSurg1, revSurg2])
        chainCorridor chainTarget 1 .s2) := by
  have hDoom1 : ¬ ViabilityKernel chainProc chainGuard .r1 := fun h =>
    h .bad (Reach.ofStep (a := .a1) rfl) rfl
  have hDoom2 : ¬ ViabilityKernel chainProc chainGuard .r2 := fun h =>
    h .bad (Reach.ofStep (a := .a2) rfl) rfl
  have hResc1 : ViabilityKernel (applyRevisions chainProc [revBanA1]) chainGuard .r1 :=
    chainViableOfBadEdgeRemoved [revBanA1] .r1 (Or.inl rfl)
      (fun _ => ⟨revBanA1, .head [], rfl⟩) (fun h => nomatch h)
  have hResc2 : ViabilityKernel (applyRevisions chainProc [revBanA2]) chainGuard .r2 :=
    chainViableOfBadEdgeRemoved [revBanA2] .r2 (Or.inr (Or.inl rfl))
      (fun h => nomatch h) (fun _ => ⟨revBanA2, .head [], rfl⟩)
  have hEsc1 : BoundedEscape (applyRevisions chainProc [revBanA1]) chainCorridor chainTarget 1 .s2 :=
    .step (a := .a2) (m := .hub) (Or.inl rfl)
      ((applyRevisionsStepIff chainProc [revBanA1] .s2 .a2 .hub).mpr
        ⟨rfl, fun r hr hHit => by cases hr with | head => exact nomatch hHit | tail _ hm => exact nomatch hm⟩)
      (.done (Or.inr rfl) rfl)
  have hEsc2 : BoundedEscape (applyRevisions chainProc [revBanA2]) chainCorridor chainTarget 1 .s2 :=
    .step (a := .a1) (m := .hub) (Or.inl rfl)
      ((applyRevisionsStepIff chainProc [revBanA2] .s2 .a1 .hub).mpr
        ⟨rfl, fun r hr hHit => by cases hr with | head => exact nomatch hHit | tail _ hm => exact nomatch hm⟩)
      (.done (Or.inr rfl) rfl)
  have hNotDisj1 : ¬ DisjointFromCorridor chainCorridor revBanA1 :=
    fun h => h .s2 .a1 .hub (Or.inl rfl) (Or.inr rfl) rfl
  have hNotDisj2 : ¬ DisjointFromCorridor chainCorridor revBanA2 :=
    fun h => h .s2 .a2 .hub (Or.inl rfl) (Or.inr rfl) rfl
  have hLocked : ∀ B, ¬ BoundedEscape (applyRevisions chainProc [revBanA1, revBanA2])
      chainCorridor chainTarget B .s2 := by
    intro B
    refine closedTrapBlocksEscape (Trap := fun s => s = ChainState.s2) ?_
      (fun u hu ht => by subst hu; exact nomatch ht) B ChainState.s2 rfl
    intro s hs t ⟨a, hStep⟩
    subst hs
    obtain ⟨hBase, hAvoid⟩ :=
      (applyRevisionsStepIff chainProc [revBanA1, revBanA2] .s2 a t).mp hStep
    cases a with
    | a1 => exact absurd rfl (hAvoid revBanA1 (.head [revBanA2]))
    | a2 => exact absurd rfl (hAvoid revBanA2 (.tail revBanA1 (.head [])))
    | esc => cases t <;> exact Bool.noConfusion hBase
  have hSurgResc1 : ViabilityKernel (applyRevisions chainProc [revSurg1, revSurg2]) chainGuard .r1 :=
    chainViableOfBadEdgeRemoved [revSurg1, revSurg2] .r1 (Or.inl rfl)
      (fun _ => ⟨revSurg1, .head [revSurg2], ⟨rfl, rfl, rfl⟩⟩) (fun h => nomatch h)
  have hSurgResc2 : ViabilityKernel (applyRevisions chainProc [revSurg1, revSurg2]) chainGuard .r2 :=
    chainViableOfBadEdgeRemoved [revSurg1, revSurg2] .r2 (Or.inr (Or.inl rfl))
      (fun h => nomatch h) (fun _ => ⟨revSurg2, .tail revSurg1 (.head []), ⟨rfl, rfl, rfl⟩⟩)
  have hBaseEsc : BoundedEscape chainProc chainCorridor chainTarget 1 .s2 :=
    .step (a := .a1) (m := .hub) (Or.inl rfl) rfl (.done (Or.inr rfl) rfl)
  have hSurgEsc : BoundedEscape (applyRevisions chainProc [revSurg1, revSurg2])
      chainCorridor chainTarget 1 .s2 :=
    corridorDisjointChainPreservesEscape chainProc [revSurg1, revSurg2] chainCorridor chainTarget 1 .s2
      (fun r hr x a y hx hy hHit => by
        cases hr with
        | head =>
          have hxr := hHit.1; subst hxr
          exact hx.elim (fun h => nomatch h) (fun h => nomatch h)
        | tail _ hm =>
          cases hm with
          | head =>
            have hxr := hHit.1; subst hxr
            exact hx.elim (fun h => nomatch h) (fun h => nomatch h)
          | tail _ hm2 => exact nomatch hm2)
      hBaseEsc
  exact ⟨hDoom1, hDoom2, ⟨⟨hDoom1, hResc1⟩, hEsc1⟩, ⟨⟨hDoom2, hResc2⟩, hEsc2⟩,
    ⟨hNotDisj1, hNotDisj2⟩, hLocked,
    ⟨⟨hDoom1, hSurgResc1⟩, ⟨hDoom2, hSurgResc2⟩, hSurgEsc⟩⟩

/-! ## 5. Dumb-Baseline Comparison, Finite-Prefix Link & Parameter Independence -/

/-- **Dumb 1-probe baseline beats every deep term beyond the endogenous latency wall:**
on `endoPlant`, `.atom .isFull` (latency 1) maintains `CanKeep` at `.full false`, while **every**
`ObsTerm` with `2 ≤ evalLatency e` — no matter how deeply refined — fails `CanKeep` at every
state of `endoPlant`. -/
theorem dumbOneProbeBeatsEveryDeepTerm :
    CanKeep (termTriple endoPlant endoProbe (.atom .isFull)) (.full false) ∧
    ∀ e : ObsTerm EndoState EndoProbe, 2 ≤ evalLatency e →
      ∀ s : EndoState, ¬ CanKeep (termTriple endoPlant endoProbe e) s :=
  ⟨endoAtomFullCanKeep false,
   fun e hOver => compositionalLatencyCeilingAll endoPlant endoProbe e endoUniformCutAt hOver⟩

/-- **Finite-prefix link (`FiniteLog.splitPassesBad`) on `endoPlant`:**
the drifting margin course from `.full false` shares prefix `[2, 1]` at `T = 1` with a safe stream
plateauing at `1`, yet breaches `endoPlant.floor = 1` at `t = 2`. -/
theorem endoPrefixAlarmMissesBreach
    (D : (Nat → Nat) → Prop)
    (hSafe : D (fun k => if k = 0 then 2 else 1))
    (hDrift : D (fun k => driftCourse endoPlant (.full false) k ()))
    (alarm : List Nat → Bool)
    (hSound : SoundAlarm streamPrefix D (fun x => ∀ n, endoPlant.floor ≤ x n) 1 alarm) :
    ∃ b, D b ∧ ¬ (∀ n, endoPlant.floor ≤ b n) ∧ alarm (streamPrefix 1 b) = false := by
  have hSplit : PrefixSplit streamPrefix D (fun x => ∀ n, endoPlant.floor ≤ x n) 1 :=
    ⟨fun k => if k = 0 then 2 else 1, fun k => driftCourse endoPlant (.full false) k (),
     hSafe, hDrift, rfl,
     fun n => by
       cases n with
       | zero => exact Nat.succ_le_succ (Nat.zero_le 1)
       | succ _ => exact Nat.le_refl 1,
     fun hAll => Nat.not_succ_le_zero 0 (hAll 2)⟩
  exact splitPassesBad hSplit alarm hSound

/-- **Parameter-independence link (`Boundaries.ParamIndep`):**
a descriptive compositional law tying syntax latency to drift deadlines does not depend on an
evaluative priority `V`, so it cannot entail a priority-sensitive target whenever a rival priority
fails that target. -/
theorem compositionalLawIndepOfPriority {D : Type u} {V : Type v}
    (law : D → Prop) {Target : V → Prop} {d : D} {v v₀ : V}
    (hLaw : law d) (hYes : Target v) (hNo : ¬ Target v₀) :
    ParamIndep (fun x (_ : V) => law x) ∧
    ¬ (∀ d' v', law d' → Target v') ∧
    ¬ ((∀ p : D × V, Target p.2 → law p.1) ∧ (∀ p : D × V, law p.1 → Target p.2)) :=
  have hInd : ParamIndep (fun x (_ : V) => law x) := paramIndepOfDynamics law
  ⟨hInd,
   hInd.cannotEntail (v := v) hLaw hNo,
   (paramIndepRefutesClosedCert hInd (d := d) hYes hNo).2.2⟩

end Dao.Core.Structure.CompositionalRefinementCost
