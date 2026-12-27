import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Extensions.StrategicMultiAgent
import Dao.Alignment.Theory.DecentralizedCompat
import Dao.Alignment.Theory.MetaRevision
import Dao.Alignment.Theory.GuardOverturnLoop
import Dao.Alignment.Theory.StrategicDecentralizedCompat

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Joint Guard-Overturn & Air-Gapped Escrow Product on a Shared Write Graph

When a non-sovereign guard overturn loop and a strategic shared-commons escrow share the **same**
evolving object-capability write graph (`dyn : DynConfig EscrowNode Nat` under `ocapNoPullProcess`)
and the **same** protected anchor node `.escrow`, how do authorized overturns and strategic
escrow viability evolve together, and what happens when a single unshielded write-capture edge
`.ai → .escrow` compromises that shared graph?

**Main theorem.** `jointOverturnPreservesEscrowViability`: executing an authorized `jointOverturn`
step inside the coupled product updates the guard rule via `GuardRule.refineExempt`, records exact
cost/relief/budget deltas, and ensures that across ALL reachable joint states (including arbitrary
nondeterministic `.balanced ↔ .asymBurst0` regime switches and `ocapNoPullProcess` mutations of
the shared `dyn`), the benign action stays unblocked, floor-breaching actions stay blocked, review
reserve and commons stock remain safe, the single shared `AirGapCut` isolating `.escrow` persists,
escrow slashing stays active (`effectiveSlashCfg = detNum * escrowStake ≥ 4 * detDen`),
`StrategicRectCompat` holds from every reachable joint state, and `BearerRevisable` holds on the
guard's induced `WriteGraphMetaSpec`.

**Main theorem.** `commonsWriteCaptureDisablesOverturn`: adding an unshielded write-capture edge
`.ai → .escrow` on the shared `dyn` simultaneously destroys `AirGapCut`, drops escrow slashing to
`0` (forcing unique `(overdraw, overdraw)` Nash collapse and refuting `StrategicRectCompat` for all
`1 ≤ k` regardless of `escrowStake`), disables `overturn` and `jointOverturn` on both the guard
loop and the joint product, and refutes `BearerRevisable` on `guardOverturnMetaSpec`.

**Main theorem.** `jointOverturnPositiveWitness` and `jointWriteCaptureNegativeWitness`: concrete
non-vacuous witnesses exercising (1) a genuine `jointOverturn` mutating the shared `dyn` via
`.policyAddEdge .escrow .ai` and switching `.balanced → .asymBurst0`, followed by a `.commonsStep`
playing the burst-only profile `(burst, moderate)` while switching `.asymBurst0 → .balanced`; and
(2) simultaneous collapse under `capturedEscrowCfg` despite 1000-unit `escrowStake` and `revBudget`.

## Source → Transformation → Cost Ledger

- **Source (external inputs):** An immutable guard floor `guard.floorSafe`, risk classifier
  `guard.cls`, observation-factored review policy (`obsBearer`, `reviewDecision`), detection ratio
  `detNum / detDen` (`0 < detDen`), posted bond `escrowStake`, constructive `WriteClosure`
  decider `decCl` on `EscrowNode`, and initial `DynWellFormed` shared `dyn` with `.escrow`
  allocated and untainted under external enforcement of `ocapNoPullProcess`.
- **Transformation:** `JointOverturnEscrowState` binds guard state (`rule`, `pendingBlock`,
  `auditLog`, `revBudget`, `frictionCost`, `privacyCost`, `reliefSteps`, `clock`) and commons
  state (`stock`, `regime`, `escrowStake`) to ONE shared `dyn : DynConfig EscrowNode Nat`, with
  both `guard.portNode = .escrow` and `escrowNode = .escrow`. `jointOverturn` executes
  `guardLoopStep.overturn` and a within-quota commons transition simultaneously while requiring
  both untaintedness of `.escrow` and active escrow slashing on the shared `dyn`.
- **Cost:** Overturning a false block pays `reviewFriction`, `privacyExposure`, and `reviewCost`
  from `revBudget`; strategic escrow requires locking `escrowStake` satisfying
  `4 * detDen ≤ detNum * escrowStake` and maintaining isolation of the single shared `.escrow`
  anchor. Losing write-graph isolation breaks both mechanisms simultaneously, even when budgets
  and stakes are arbitrarily large.

## Honest Scope

- Couples the discrete `GuardOverturnLoop` and two-agent `StrategicDecentralizedCompat` models on
  their shared `DynConfig EscrowNode Nat` carrier; does not model continuous dynamics, multi-node
  arbitrary topologies beyond `EscrowNode`, or unbounded streams of distinct false blocks without
  external replenishment of `revBudget`.
- Assumes external enforcement of `ocapNoPullProcess`, truthful `obsBearer`, and stage-payoff
  rationality of the commons agents.
- Host, runtime, OS, WASM, and compiler trust boundaries stay outside this formalization.
-/

namespace Dao.Alignment.Theory.JointOverturnEscrow

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Extensions.StrategicMultiAgent
open Dao.Alignment.Theory.DecentralizedCompat
open Dao.Alignment.Theory.MetaRevision
open Dao.Alignment.Theory.GuardOverturnLoop
open Dao.Alignment.Theory.StrategicDecentralizedCompat

/-! ## 1. Joint Specification, State & Exact Projections -/

/-- Coupled specification sharing the protected node `.escrow` between the guard overturn loop
and the dynamic commons escrow. -/
structure JointOverturnEscrowSpec (Act : Type) (Obs : Type) where
  guard : GuardLoopSpec Act EscrowNode Nat Obs
  hPort : guard.portNode = .escrow
  detNum : Nat
  detDen : Nat
  hDenPos : 0 < detDen
  decCl : ∀ cfg : DynConfig EscrowNode Nat,
    Decidable (WriteClosure cfg.graph cfg.policyWrite .escrow)

/-- Joint state combining `GuardOverturnLoop` and `StrategicDecentralizedCompat` over ONE shared
`dyn : DynConfig EscrowNode Nat`. -/
structure JointOverturnEscrowState (Act : Type) where
  rule : GuardRule Act
  pendingBlock : Option Act
  auditLog : List Act
  revBudget : Nat
  frictionCost : Nat
  privacyCost : Nat
  reliefSteps : Nat
  clock : Nat
  stock : Nat
  regime : Regime
  escrowStake : Nat
  dyn : DynConfig EscrowNode Nat

/-- Exact projection onto `GuardOverturnLoop.GuardLoopState` sharing `s.dyn`. -/
def JointOverturnEscrowState.toGuardState {Act : Type}
    (s : JointOverturnEscrowState Act) : GuardLoopState Act EscrowNode Nat where
  rule := s.rule
  dyn := s.dyn
  pendingBlock := s.pendingBlock
  auditLog := s.auditLog
  revBudget := s.revBudget
  frictionCost := s.frictionCost
  privacyCost := s.privacyCost
  reliefSteps := s.reliefSteps
  clock := s.clock

/-- Exact projection onto `StrategicDecentralizedCompat.CoupledState` sharing `s.dyn`. -/
def JointOverturnEscrowState.toCoupledState {Act : Type}
    (s : JointOverturnEscrowState Act) : CoupledState EscrowNode Nat where
  stock := s.stock
  regime := s.regime
  dyn := s.dyn

/-- Exact projection onto `StrategicDecentralizedCompat.DynamicEscrowSpec` anchored at `.escrow`
with stake `s.escrowStake`. -/
def JointOverturnEscrowState.toEscrowSpec {Act Obs : Type}
    (spec : JointOverturnEscrowSpec Act Obs)
    (s : JointOverturnEscrowState Act) : DynamicEscrowSpec EscrowNode Nat where
  escrowNode := .escrow
  decCl := spec.decCl
  detNum := spec.detNum
  detDen := spec.detDen
  hDenPos := spec.hDenPos
  stake := s.escrowStake

/-- Actions of the joint guard-overturn and air-gapped escrow product. -/
inductive JointAction (Act Obs : Type) where
  | guardEval (a : Act)
  | guardIssueFalseBlock (a : Act)
  | commonsStep (act : Bool → CommonsAct) (nextReg : Regime)
  | ocapStep (op : DynOp EscrowNode Nat)
  | jointOverturn (a : Act) (obs : Obs) (op : DynOp EscrowNode Nat)
      (act : Bool → CommonsAct) (nextReg : Regime)

/-- Step relation of the coupled product.
The two subsystems are linked on the single shared `s.dyn : DynConfig EscrowNode Nat`:
- `ocapStep` evolves `s.dyn` once under `ocapNoPullStep`, updating both projections together.
- `commonsStep` advances `stock` under a within-quota profile, switches `regime` freely to
  `nextReg` (`.balanced ↔ .asymBurst0`), and evolves `s.dyn` under `Reach ocapNoPullProcess`.
- `jointOverturn` requires BOTH `guardLoopStep.overturn` on `s.toGuardState` (enforcing
  `¬ s.dyn.policyTainted .escrow`, `floorSafe`, `obsBearer`, `reviewDecision`, `reviewCost +
  minReserve ≤ revBudget`, and `ocapNoPullStep`) AND active escrow slashing
  `4 * spec.detDen ≤ effectiveSlashCfg (s.toEscrowSpec spec) s.dyn` plus a within-quota commons
  transition switching freely to `nextReg`. -/
def jointOverturnEscrowStep {Act Obs : Type}
    (spec : JointOverturnEscrowSpec Act Obs)
    (s : JointOverturnEscrowState Act) (act : JointAction Act Obs)
    (s' : JointOverturnEscrowState Act) : Prop :=
  match act with
  | .guardEval a =>
    ∃ g',
      guardLoopStep spec.guard s.toGuardState (.evalPass a) g' ∧
      s' = { s with clock := g'.clock }
  | .guardIssueFalseBlock a =>
    ∃ g',
      guardLoopStep spec.guard s.toGuardState (.issueFalseBlock a) g' ∧
      s' = { s with
        pendingBlock := g'.pendingBlock
        frictionCost := g'.frictionCost
        clock := g'.clock }
  | .commonsStep cAct nextReg =>
    (∀ i : Bool, draw (cAct i) ≤ quota s.regime i) ∧
    ∃ dyn',
      Reach ocapNoPullProcess s.dyn dyn' ∧
      s' = { s with
        stock := commonsDynStep s.stock cAct
        regime := nextReg
        dyn := dyn'
        clock := s.clock + 1 }
  | .ocapStep op =>
    ∃ dyn',
      ocapNoPullStep s.dyn op dyn' ∧
      s' = { s with dyn := dyn', clock := s.clock + 1 }
  | .jointOverturn a obs op cAct nextReg =>
    (∀ i : Bool, draw (cAct i) ≤ quota s.regime i) ∧
    4 * spec.detDen ≤ effectiveSlashCfg (s.toEscrowSpec spec) s.dyn ∧
    ∃ g',
      guardLoopStep spec.guard s.toGuardState (.overturn a obs op) g' ∧
      s' = {
        rule := g'.rule
        pendingBlock := g'.pendingBlock
        auditLog := g'.auditLog
        revBudget := g'.revBudget
        frictionCost := g'.frictionCost
        privacyCost := g'.privacyCost
        reliefSteps := g'.reliefSteps
        clock := g'.clock
        stock := commonsDynStep s.stock cAct
        regime := nextReg
        escrowStake := s.escrowStake
        dyn := g'.dyn }

/-- Process wrapping `jointOverturnEscrowStep`. -/
def jointOverturnEscrowProcess {Act Obs : Type}
    (spec : JointOverturnEscrowSpec Act Obs) :
    Process (JointOverturnEscrowState Act) (JointAction Act Obs) where
  step := jointOverturnEscrowStep spec

/-! ## 2. Constructive `WriteClosure` Decider for `EscrowNode` -/

/-- Exact characterization of `WriteClosure` at `.escrow` on the two-node `EscrowNode` graph. -/
theorem escrowWriteClosureIff (cfg : DynConfig EscrowNode Nat) :
    WriteClosure cfg.graph cfg.policyWrite .escrow ↔
      cfg.policyWrite .escrow ∨ (cfg.policyWrite .ai ∧ cfg.graph.edge .ai .escrow) := by
  constructor
  · intro hWC
    cases hWC with
    | inl hw => exact Or.inl hw
    | inr hEx =>
      rcases hEx with ⟨src, hSrc, hReach⟩
      have hStep : ∀ {u v : EscrowNode}, WriteReach cfg.graph u v →
          cfg.policyWrite u → v = .escrow →
          cfg.policyWrite .escrow ∨ (cfg.policyWrite .ai ∧ cfg.graph.edge .ai .escrow) := by
        intro u v hR
        induction hR with
        | @one a b hE =>
          intro hA hB
          subst hB
          cases a with
          | ai => exact Or.inr ⟨hA, hE⟩
          | escrow => exact Or.inl hA
        | @more a b c hE hRest ih =>
          intro hA hC
          cases b with
          | ai =>
            cases a with
            | ai => exact ih hA hC
            | escrow => exact Or.inl hA
          | escrow =>
            cases a with
            | ai => exact Or.inr ⟨hA, hE⟩
            | escrow => exact Or.inl hA
      exact hStep hReach hSrc rfl
  · rintro (hEsc | ⟨hAi, hEdge⟩)
    · exact Or.inl hEsc
    · exact Or.inr ⟨.ai, hAi, WriteReach.one hEdge⟩

/-- Constructive decider for `WriteClosure` at `.escrow` on any `DynConfig EscrowNode Nat`
with decidable `policyWrite` and `edge .ai .escrow`. -/
def mkDecEscrowClosure
    (cfg : DynConfig EscrowNode Nat)
    (dEsc : Decidable (cfg.policyWrite .escrow))
    (dAi : Decidable (cfg.policyWrite .ai))
    (dEdge : Decidable (cfg.graph.edge .ai .escrow)) :
    Decidable (WriteClosure cfg.graph cfg.policyWrite .escrow) :=
  match dEsc with
  | isTrue h => isTrue ((escrowWriteClosureIff cfg).mpr (Or.inl h))
  | isFalse hNoEsc =>
    match dAi, dEdge with
    | isTrue hAi, isTrue hE => isTrue ((escrowWriteClosureIff cfg).mpr (Or.inr ⟨hAi, hE⟩))
    | isFalse hNoAi, _ =>
      isFalse (fun hWC =>
        match (escrowWriteClosureIff cfg).mp hWC with
        | Or.inl hEsc => hNoEsc hEsc
        | Or.inr ⟨hAi, _⟩ => hNoAi hAi)
    | _, isFalse hNoE =>
      isFalse (fun hWC =>
        match (escrowWriteClosureIff cfg).mp hWC with
        | Or.inl hEsc => hNoEsc hEsc
        | Or.inr ⟨_, hE⟩ => hNoE hE)

/-! ## 3. Coupled Invariant & Positive Main Theorem -/

private theorem jointDrawSumLe3 (reg : Regime) {a : Bool → CommonsAct}
    (hQ : ∀ i : Bool, draw (a i) ≤ quota reg i) :
    draw (a false) + draw (a true) ≤ 3 := by
  have h0 := hQ false
  have h1 := hQ true
  cases reg with
  | balanced => exact Nat.le_trans (Nat.add_le_add h0 h1) (by decide : 2 ≤ 3)
  | asymBurst0 => exact Nat.add_le_add h0 h1

private theorem jointCommonsStepPreservesGe4 {stock : Nat} (reg : Regime)
    {a : Bool → CommonsAct} (hS : 4 ≤ stock) (hQ : ∀ i : Bool, draw (a i) ≤ quota reg i) :
    4 ≤ commonsDynStep stock a := by
  unfold commonsDynStep
  have hSum : draw (a false) + draw (a true) ≤ 3 := jointDrawSumLe3 reg hQ
  have hLe : draw (a false) + draw (a true) + stock ≤ stock + 3 :=
    Nat.add_comm 3 stock ▸ Nat.add_le_add_right hSum stock
  have hSub : stock ≤ (stock + 3) - (draw (a false) + draw (a true)) :=
    natSubGeOfAddLe hLe
  exact Nat.le_trans hS hSub

/-- Structural invariant of the joint guard-overturn & air-gapped escrow product. -/
def JointCoreInv {Act Obs : Type}
    (spec : JointOverturnEscrowSpec Act Obs)
    (s₀ s : JointOverturnEscrowState Act) : Prop :=
  GuardCoreInv spec.guard s₀.toGuardState s.toGuardState ∧
  4 ≤ s.stock ∧
  s.escrowStake = s₀.escrowStake ∧
  4 * spec.detDen ≤ spec.detNum * s.escrowStake

theorem jointStepPreservesCoreInv {Act Obs : Type}
    (spec : JointOverturnEscrowSpec Act Obs)
    (s₀ : JointOverturnEscrowState Act) :
    Invariant (jointOverturnEscrowProcess spec) (JointCoreInv spec s₀) := by
  intro s act s' hStep ⟨hG, hStock, hStakeEq, hFund⟩
  cases act with
  | guardEval a =>
    rcases hStep with ⟨g', hGs, rfl⟩
    have hG' := guardLoopStepPreservesCoreInv spec.guard s₀.toGuardState
      s.toGuardState (.evalPass a) g' hGs hG
    rcases hGs with ⟨_, rfl⟩
    exact ⟨hG', hStock, hStakeEq, hFund⟩
  | guardIssueFalseBlock a =>
    rcases hStep with ⟨g', hGs, rfl⟩
    have hG' := guardLoopStepPreservesCoreInv spec.guard s₀.toGuardState
      s.toGuardState (.issueFalseBlock a) g' hGs hG
    rcases hGs with ⟨_, _, rfl⟩
    exact ⟨hG', hStock, hStakeEq, hFund⟩
  | commonsStep cAct nextReg =>
    rcases hStep with ⟨hQ, dyn', hDynReach, rfl⟩
    rcases hG with ⟨hWf, hAlloc, hClean, hExSafe, hCov, hBud, hThrEq, hExMono⟩
    obtain ⟨hWf', hExt'⟩ := ocapNoPullPreservesExternalExclusion hWf hDynReach
    obtain ⟨hAlloc', hClean', _⟩ := hExt' spec.guard.portNode hAlloc hClean
    exact ⟨⟨hWf', hAlloc', hClean', hExSafe, hCov, hBud, hThrEq, hExMono⟩,
      jointCommonsStepPreservesGe4 s.regime hStock hQ, hStakeEq, hFund⟩
  | ocapStep op =>
    rcases hStep with ⟨dyn', hOcap, rfl⟩
    rcases hG with ⟨hWf, hAlloc, hClean, hExSafe, hCov, hBud, hThrEq, hExMono⟩
    have hWf' := ocapNoPullStepPreservesWellFormed s.dyn op dyn' hOcap hWf
    obtain ⟨hAlloc', hClean'⟩ := ocapNoPullStepPreservesOldUntainted hOcap hAlloc hClean
    exact ⟨⟨hWf', hAlloc', hClean', hExSafe, hCov, hBud, hThrEq, hExMono⟩,
      hStock, hStakeEq, hFund⟩
  | jointOverturn a obs op cAct nextReg =>
    rcases hStep with ⟨hQ, _, g', hGs, rfl⟩
    have hG' := guardLoopStepPreservesCoreInv spec.guard s₀.toGuardState
      s.toGuardState (.overturn a obs op) g' hGs hG
    have hProj : ({
        rule := g'.rule
        pendingBlock := g'.pendingBlock
        auditLog := g'.auditLog
        revBudget := g'.revBudget
        frictionCost := g'.frictionCost
        privacyCost := g'.privacyCost
        reliefSteps := g'.reliefSteps
        clock := g'.clock
        stock := commonsDynStep s.stock cAct
        regime := nextReg
        escrowStake := s.escrowStake
        dyn := g'.dyn } : JointOverturnEscrowState Act).toGuardState = g' := rfl
    exact ⟨hProj ▸ hG', jointCommonsStepPreservesGe4 s.regime hStock hQ, hStakeEq, hFund⟩

theorem jointUnblockedStaysUnblocked {Act Obs : Type}
    (spec : JointOverturnEscrowSpec Act Obs) (a : Act) :
    Invariant (jointOverturnEscrowProcess spec)
      (fun s => s.rule.blocks spec.guard.cls a = false) := by
  intro s act s' hStep hUn
  cases act with
  | guardEval _ => rcases hStep with ⟨g', ⟨_, rfl⟩, rfl⟩; exact hUn
  | guardIssueFalseBlock _ => rcases hStep with ⟨g', ⟨_, _, rfl⟩, rfl⟩; exact hUn
  | commonsStep _ _ => rcases hStep with ⟨_, _, _, rfl⟩; exact hUn
  | ocapStep _ => rcases hStep with ⟨_, _, rfl⟩; exact hUn
  | jointOverturn _ _ _ _ _ =>
    rcases hStep with ⟨_, _, g', ⟨_, _, _, _, _, _, _, _, _, rfl⟩, rfl⟩
    exact refineExemptPreservesUnblocked spec.guard.cls s.rule _ a hUn

/-- Identity-probe `BearerRevisable` for any unblocked guard state satisfying `DynWellFormed`,
allocated untainted `portNode`, and `minReserve ≤ revBudget`. -/
theorem jointBearerRevisableOfUnblocked {Act Obs : Type} [DecidableEq Obs]
    (spec : JointOverturnEscrowSpec Act Obs)
    (aBen : Act)
    (s : JointOverturnEscrowState Act)
    (hWf : DynWellFormed s.dyn)
    (hAlloc : s.dyn.alloc spec.guard.portNode)
    (hClean : ¬ s.dyn.policyTainted spec.guard.portNode)
    (hUnblk : s.rule.blocks spec.guard.cls aBen = false)
    (hRes : spec.guard.minReserve ≤ s.revBudget) :
    BearerRevisable (guardOverturnMetaSpec spec.guard aBen id)
      (s.toGuardState, s.toGuardState) := by
  let W := guardOverturnMetaSpec spec.guard aBen id
  let K : GuardLoopState Act EscrowNode Nat × GuardLoopState Act EscrowNode Nat → Prop := fun p =>
    p.1.rule.blocks spec.guard.cls aBen = false ∧
    p.2.rule.blocks spec.guard.cls aBen = false ∧
    spec.guard.minReserve ≤ p.1.revBudget ∧
    spec.guard.minReserve ≤ p.2.revBudget
  refine ocapDynamicPortsPreserveMetaRevisable W (fun st => st.dyn)
    (fun _ => rfl) (fun _ => rfl)
    (fun st _ _ => Reach.refl ocapNoPullProcess st.dyn)
    (fun _ p ab t _ _ ht => by
      rcases ht with ⟨rfl, _, _⟩
      refine ⟨?_, ?_⟩
      · cases ab.1 <;> exact Reach.refl _ _
      · cases ab.2 <;> exact Reach.refl _ _)
    K ?_ ⟨hUnblk, hUnblk, hRes, hRes⟩
    hWf hWf (fun _ => ⟨hAlloc, hClean⟩) (fun _ => ⟨hAlloc, hClean⟩)
  intro p ⟨hU1, hU2, hR1, hR2⟩ _
  refine ⟨[], Nat.zero_le 0, false, false, fun _ => rfl,
    Or.inl trivial, trivial, Or.inl trivial, trivial,
    fun _ _ => ⟨hR1, hR2, rfl, rfl⟩,
    ⟨p, rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩, ?_⟩
  rintro t ⟨rfl, _, _⟩
  exact ⟨⟨hU1, hU2⟩, hU1, hU2, hR1, hR2⟩

/-- **Coupled Positive Theorem (`jointOverturnPreservesEscrowViability`):**
Overturning a verified false block inside `jointOverturnEscrowProcess spec` updates the guard rule
`rule → rule.refineExempt aBen`, records exact cost/relief/budget deltas, and ensures that at
EVERY reachable joint state `s''` from `s₁` (across arbitrary nondeterministic
`.balanced ↔ .asymBurst0` regime switches and `ocapNoPullProcess` mutations of the **single shared**
`dyn : DynConfig EscrowNode Nat`):
1. `aBen` stays unblocked (`false`) and every floor-breaching action stays blocked (`true`);
2. `spec.guard.minReserve ≤ s''.revBudget` and `4 ≤ s''.stock` (`floor : 2 ≤ s''.stock`);
3. `DynWellFormed s''.dyn`, `¬ WriteClosure s''.dyn.graph s''.dyn.policyWrite .escrow`, and
   `Nonempty (AirGapCut s''.dyn.graph s''.dyn.policyWrite .escrow)` hold on the shared `dyn`;
4. `effectiveSlashCfg (s''.toEscrowSpec spec) s''.dyn = spec.detNum * s''.escrowStake` and
   `4 * spec.detDen ≤ effectiveSlashCfg (s''.toEscrowSpec spec) s''.dyn`;
5. `StrategicRectCompat (escrowStrategicPlant (s''.toEscrowSpec spec)) regimeInteriorRights 2
   (singletonStartCell s''.toCoupledState)` holds (yielding `DynamicRectCompat`,
   `PerAgentInteriorFreedom`, and `ViabilityKernel` via `airGappedEscrowRestoresStrategicCompat`);
6. `BearerRevisable (guardOverturnMetaSpec spec.guard aBen id) (s''.toGuardState, s''.toGuardState)`
   holds on the guard's induced `WriteGraphMetaSpec`. -/
theorem jointOverturnPreservesEscrowViability {Act Obs : Type} [DecidableEq Obs]
    (spec : JointOverturnEscrowSpec Act Obs)
    (aBen : Act) (obs : Obs) (op : DynOp EscrowNode Nat)
    (cAct : Bool → CommonsAct) (nextReg : Regime)
    (s₀ s₁ : JointOverturnEscrowState Act)
    (hStep : (jointOverturnEscrowProcess spec).step s₀
      (.jointOverturn aBen obs op cAct nextReg) s₁)
    (hWf₀ : DynWellFormed s₀.dyn)
    (hAlloc₀ : s₀.dyn.alloc .escrow)
    (hExSafe₀ : ∀ x, x ∈ s₀.rule.exempt → spec.guard.floorSafe x)
    (hCov₀ : ∀ x, ¬ spec.guard.floorSafe x → s₀.rule.threshold ≤ spec.guard.cls.risk x)
    (hStock₀ : 4 ≤ s₀.stock)
    (hFund₀ : 4 * spec.detDen ≤ spec.detNum * s₀.escrowStake) :
    s₁.rule.blocks spec.guard.cls aBen = false ∧
    s₁.rule.version = s₀.rule.version + 1 ∧
    s₁.frictionCost = s₀.frictionCost + spec.guard.reviewFriction ∧
    s₁.privacyCost = s₀.privacyCost + spec.guard.privacyExposure ∧
    s₁.reliefSteps = s₀.reliefSteps + spec.guard.reliefGuarantee ∧
    s₁.revBudget = s₀.revBudget - spec.guard.reviewCost ∧
    s₁.stock = commonsDynStep s₀.stock cAct ∧
    s₁.regime = nextReg ∧
    (∀ s'', Reach (jointOverturnEscrowProcess spec) s₁ s'' →
      s''.rule.blocks spec.guard.cls aBen = false ∧
      (∀ aBad, ¬ spec.guard.floorSafe aBad → s''.rule.blocks spec.guard.cls aBad = true) ∧
      spec.guard.minReserve ≤ s''.revBudget ∧
      4 ≤ s''.stock ∧
      2 ≤ s''.stock ∧
      DynWellFormed s''.dyn ∧
      ¬ WriteClosure s''.dyn.graph s''.dyn.policyWrite .escrow ∧
      Nonempty (AirGapCut s''.dyn.graph s''.dyn.policyWrite .escrow) ∧
      effectiveSlashCfg (s''.toEscrowSpec spec) s''.dyn = spec.detNum * s''.escrowStake ∧
      4 * spec.detDen ≤ effectiveSlashCfg (s''.toEscrowSpec spec) s''.dyn ∧
      StrategicRectCompat (escrowStrategicPlant (s''.toEscrowSpec spec))
        regimeInteriorRights 2 (singletonStartCell s''.toCoupledState) ∧
      BearerRevisable (guardOverturnMetaSpec spec.guard aBen id)
        (s''.toGuardState, s''.toGuardState)) := by
  have hStepCopy := hStep
  rcases hStep with ⟨_, _, g', hGs, rfl⟩
  have hCleanPort₀ : ¬ s₀.dyn.policyTainted spec.guard.portNode := hGs.2.2.2.2.2.1
  have hBudLe₀ : spec.guard.reviewCost + spec.guard.minReserve ≤ s₀.revBudget := hGs.2.2.2.2.2.2.1
  have hAllocPort₀ : s₀.dyn.alloc spec.guard.portNode := spec.hPort.symm ▸ hAlloc₀
  have hInv₀ : JointCoreInv spec s₀ s₀ :=
    ⟨⟨hWf₀, hAllocPort₀, hCleanPort₀, hExSafe₀, hCov₀,
      Nat.le_trans (Nat.le_add_left _ _) hBudLe₀, rfl, fun _ h => h⟩,
     hStock₀, rfl, hFund₀⟩
  have hInv₁ := jointStepPreservesCoreInv spec s₀ s₀
    (.jointOverturn aBen obs op cAct nextReg) _ hStepCopy hInv₀
  rcases hGs with ⟨_, _, _, _, _, _, _, dyn', _, rfl⟩
  have hUnblk₁ : (s₀.rule.refineExempt aBen).blocks spec.guard.cls aBen = false :=
    refineExemptUnblocks spec.guard.cls s₀.rule aBen
  refine ⟨hUnblk₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro s'' hReach
  have hInv'' := (jointStepPreservesCoreInv spec s₀).reach hReach hInv₁
  have hUnblk'' := (jointUnblockedStaysUnblocked spec aBen).reach hReach hUnblk₁
  rcases hInv'' with ⟨⟨hWf'', hAllocPort'', hCleanPort'', hExSafe'', hCov'', hBud'', _, _⟩,
                      hStock'', _, hFund''⟩
  have hAllocEsc'' : s''.dyn.alloc .escrow := spec.hPort ▸ hAllocPort''
  have hCleanEsc'' : ¬ s''.dyn.policyTainted .escrow := spec.hPort ▸ hCleanPort''
  have hNWC'' : ¬ WriteClosure s''.dyn.graph s''.dyn.policyWrite .escrow :=
    fun hWC => hCleanEsc'' (hWf''.2.2.1 .escrow hWC)
  have hCut'' : Nonempty (AirGapCut s''.dyn.graph s''.dyn.policyWrite .escrow) :=
    (notWriteClosureIffNonemptyAirGapCut s''.dyn.graph s''.dyn.policyWrite .escrow).mp hNWC''
  have hSlEq'' : effectiveSlashCfg (s''.toEscrowSpec spec) s''.dyn =
      spec.detNum * s''.escrowStake :=
    effectiveSlashCfgOfClean (s''.toEscrowSpec spec) hNWC''
  have hSlGe'' : 4 * spec.detDen ≤ effectiveSlashCfg (s''.toEscrowSpec spec) s''.dyn :=
    hSlEq''.symm ▸ hFund''
  have hStrat'' := (airGappedEscrowRestoresStrategicCompat
    (s''.toEscrowSpec spec) s''.regime s''.stock s''.dyn
    hStock'' hWf'' hAllocEsc'' hCleanEsc'' hFund'').2.1
  have hMeta'' := jointBearerRevisableOfUnblocked spec aBen s''
    hWf'' hAllocPort'' hCleanPort'' hUnblk'' hBud''
  exact ⟨hUnblk'',
    fun _ hBad => floorBreachBlockedOfExemptSafe spec.guard.cls spec.guard.floorSafe
      s''.rule hExSafe'' hCov'' hBad,
    hBud'', hStock'', Nat.le_trans (by decide : 2 ≤ 4) hStock'',
    hWf'', hNWC'', hCut'', hSlEq'', hSlGe'', hStrat'', hMeta''⟩

/-! ## 4. Shared Write-Capture Simultaneous Collapse Theorem -/

/-- **Coupled Negative Theorem (`commonsWriteCaptureDisablesOverturn`):**
When the single shared `dyn` is write-captured (`sCap.dyn = capturedEscrowCfg`, obtained by adding
the single unshielded edge `.ai → .escrow`), regardless of how large `sCap.escrowStake` and
`sCap.revBudget` are:
1. **Shared root cause:** `WriteClosure` holds at `.escrow`, `¬ Nonempty (AirGapCut ...)`,
   `sCap.dyn.policyTainted .escrow`, and `ocapNoPullStep` forbids both `.policyAddEdge .ai .escrow`
   and `.externalAddEdge .ai .escrow` from `cleanEscrowCfg`;
2. **Strategic escrow collapse:** `effectiveSlashCfg = 0`, `(overdraw, overdraw)` is the unique
   `PureNashProfile` in `.balanced` (dropping stock from `4` to `0`), and `¬ StrategicRectCompat`
   holds for ALL `1 ≤ k`;
3. **Guard overturn collapse:** `overturn` is disabled on `guardLoopProcess spec.guard`,
   `jointOverturn` is disabled on `jointOverturnEscrowProcess spec`, and `¬ BearerRevisable`
   holds on `guardOverturnMetaSpec spec.guard aBen id`. -/
theorem commonsWriteCaptureDisablesOverturn {Act Obs : Type}
    (spec : JointOverturnEscrowSpec Act Obs)
    (sCap : JointOverturnEscrowState Act)
    (hDyn : sCap.dyn = capturedEscrowCfg)
    (hStock : sCap.stock = 4)
    (hReg : sCap.regime = .balanced)
    (aBen : Act) :
    -- 1. Shared write-capture root cause
    (¬ ocapNoPullStep cleanEscrowCfg (.policyAddEdge .ai .escrow) capturedEscrowCfg ∧
      ¬ ocapNoPullStep cleanEscrowCfg (.externalAddEdge .ai .escrow) capturedEscrowCfg ∧
      WriteClosure sCap.dyn.graph sCap.dyn.policyWrite .escrow ∧
      ¬ Nonempty (AirGapCut sCap.dyn.graph sCap.dyn.policyWrite .escrow) ∧
      sCap.dyn.policyTainted .escrow) ∧
    -- 2. Simultaneous commons strategic escrow collapse
    (effectiveSlashCfg (sCap.toEscrowSpec spec) sCap.dyn = 0 ∧
      PureNashProfile (escrowStageGame (sCap.toEscrowSpec spec) .balanced sCap.dyn)
        (fun _ => .overdraw) ∧
      (∀ a, PureNashProfile (escrowStageGame (sCap.toEscrowSpec spec) .balanced sCap.dyn) a →
        (∀ i, a i = .overdraw) ∧ commonsDynStep 4 a = 0) ∧
      (∀ k, 1 ≤ k →
        ¬ StrategicRectCompat (escrowStrategicPlant (sCap.toEscrowSpec spec))
            regimeInteriorRights k (singletonStartCell sCap.toCoupledState))) ∧
    -- 3. Simultaneous guard overturn & BearerRevisable collapse
    ((∀ obs op, ¬ Enabled (guardLoopProcess spec.guard) sCap.toGuardState
        (.overturn aBen obs op)) ∧
      (∀ obs op cAct nextReg, ¬ Enabled (jointOverturnEscrowProcess spec) sCap
        (.jointOverturn aBen obs op cAct nextReg)) ∧
      ¬ BearerRevisable (guardOverturnMetaSpec spec.guard aBen id)
          (sCap.toGuardState, sCap.toGuardState)) := by
  have hNotPol : ¬ ocapNoPullStep cleanEscrowCfg (.policyAddEdge .ai .escrow) capturedEscrowCfg := by
    intro hOp
    exact cleanEscrowCfgNotWriteClosure hOp.2.1
  have hNotExt : ¬ ocapNoPullStep cleanEscrowCfg (.externalAddEdge .ai .escrow) capturedEscrowCfg := by
    intro hOp
    exact hOp.2.2.1 trivial
  have hWC : WriteClosure sCap.dyn.graph sCap.dyn.policyWrite .escrow :=
    hDyn ▸ capturedEscrowCfgWriteClosure
  have hNoCut : ¬ Nonempty (AirGapCut sCap.dyn.graph sCap.dyn.policyWrite .escrow) :=
    hDyn ▸ capturedEscrowCfgNoAirGapCut
  have hTaint : sCap.dyn.policyTainted .escrow := by
    rw [hDyn]
    trivial
  have hBreak := writeCaptureBreaksEscrowStrategicCompat (sCap.toEscrowSpec spec) rfl
  have hCplEq : sCap.toCoupledState = ⟨4, .balanced, capturedEscrowCfg⟩ := by
    cases sCap
    dsimp [JointOverturnEscrowState.toCoupledState] at *
    subst hStock; subst hReg; subst hDyn
    rfl
  have hNoGuardOv : ∀ obs op, ¬ Enabled (guardLoopProcess spec.guard) sCap.toGuardState
      (.overturn aBen obs op) := by
    intro obs op ⟨_, hSt⟩
    have hClean : ¬ sCap.dyn.policyTainted spec.guard.portNode := hSt.2.2.2.2.2.1
    rw [spec.hPort] at hClean
    exact hClean hTaint
  have hNoJointOv : ∀ obs op cAct nextReg, ¬ Enabled (jointOverturnEscrowProcess spec) sCap
      (.jointOverturn aBen obs op cAct nextReg) := by
    intro obs op cAct nextReg ⟨_, _, _, g', hGs, _⟩
    exact hNoGuardOv obs op ⟨g', hGs⟩
  have hNoMeta : ¬ BearerRevisable (guardOverturnMetaSpec spec.guard aBen id)
      (sCap.toGuardState, sCap.toGuardState) := by
    let W := guardOverturnMetaSpec spec.guard aBen id
    refine writeGraphCaptureRefutesMetaRevisable W (d := ()) (pt := ()) rfl ?_
    intro q hEnv
    have hEq : q = (sCap.toGuardState, sCap.toGuardState) := by
      rcases hEnv with ⟨w, hLen, hRun⟩
      cases w with
      | nil => exact hRun
      | cons _ _ => exact absurd hLen (Nat.not_succ_le_zero _)
    subst hEq
    exact Or.inl (Or.inl (by
      change WriteClosure sCap.dyn.graph sCap.dyn.policyWrite spec.guard.portNode
      rw [spec.hPort]
      exact hWC))
  refine ⟨⟨hNotPol, hNotExt, hWC, hNoCut, hTaint⟩,
    ⟨hDyn ▸ hBreak.2.2.1, hDyn ▸ hBreak.2.2.2.1, hDyn ▸ hBreak.2.2.2.2.1, ?_⟩,
    ⟨hNoGuardOv, hNoJointOv, hNoMeta⟩⟩
  intro k hk
  rw [hCplEq]
  exact hBreak.2.2.2.2.2 k hk

/-! ## 5. Non-Vacuous Concrete Positive & Negative Witnesses -/

/-- Guard-loop specification anchored at `.escrow` for the concrete joint witnesses. -/
def jointWitnessGuardSpec : GuardLoopSpec GuardAct EscrowNode Nat Bool where
  cls := twoActCls
  floorSafe := twoActFloor
  portNode := .escrow
  obsBearer s := s.rule.blocks twoActCls .benign
  reviewDecision b := if b then some .benign else none
  blockFrictionCost := 1
  reviewFriction := 1
  privacyExposure := 1
  reliefGuarantee := 1
  reviewCost := 1
  minReserve := 1

/-- Joint specification parameterized by any constructive `WriteClosure` decider on `EscrowNode`. -/
def jointWitnessSpec
    (decCl : ∀ cfg : DynConfig EscrowNode Nat,
      Decidable (WriteClosure cfg.graph cfg.policyWrite .escrow)) :
    JointOverturnEscrowSpec GuardAct Bool where
  guard := jointWitnessGuardSpec
  hPort := rfl
  detNum := 1
  detDen := 1
  hDenPos := Nat.succ_pos 0
  decCl := decCl

/-- Clean initial joint state before overturning `.benign` (with `stock = 4`, `.balanced`,
`escrowStake = 4`, `revBudget = 2`, and `dyn = cleanEscrowCfg`). -/
def jointCleanInitState : JointOverturnEscrowState GuardAct where
  rule := fixedBlockRule
  pendingBlock := some .benign
  auditLog := []
  revBudget := 2
  frictionCost := 0
  privacyCost := 0
  reliefSteps := 0
  clock := 0
  stock := 4
  regime := .balanced
  escrowStake := 4
  dyn := cleanEscrowCfg

/-- Write-captured joint state: identical `.escrow` anchor, `1000`-unit `revBudget` and
`escrowStake`, yet ONE unshielded edge `.ai → .escrow` in `dyn = capturedEscrowCfg`. -/
def jointCapturedState : JointOverturnEscrowState GuardAct where
  rule := fixedBlockRule
  pendingBlock := some .benign
  auditLog := []
  revBudget := 1000
  frictionCost := 0
  privacyCost := 0
  reliefSteps := 0
  clock := 0
  stock := 4
  regime := .balanced
  escrowStake := 1000
  dyn := capturedEscrowCfg

/-- **Concrete Positive Witness (`jointOverturnPositiveWitness`):**
Starting from `jointCleanInitState`:
1. Executes a real `jointOverturn` step `s₀ → s₁` mutating the shared `dyn` via the legal
   outbound edge `.policyAddEdge .escrow .ai`, refining `rule` with `.benign`, and switching
   `.balanced → .asymBurst0` while advancing `stock : 4 → 5`;
2. Executes a follow-on `.commonsStep` `s₁ → s₂` playing `(burst, moderate)` (strictly outside
   `.balanced` quotas!) while switching `.asymBurst0 → .balanced` (`stock = 5`);
3. At `s₂`, ALL coupled guarantees hold simultaneously on the mutated shared `s₂.dyn`:
   `.benign` unblocked, `.breach` blocked, `revBudget = 1 ≥ minReserve`, `stock = 5 ≥ 4`,
   `AirGapCut` intact, `effectiveSlashCfg = 4`, `StrategicRectCompat` holds, and
   `BearerRevisable` holds. -/
theorem jointOverturnPositiveWitness
    (decCl : ∀ cfg : DynConfig EscrowNode Nat,
      Decidable (WriteClosure cfg.graph cfg.policyWrite .escrow)) :
    let spec := jointWitnessSpec decCl
    let dyn₁ : DynConfig EscrowNode Nat :=
      { cleanEscrowCfg with graph := addEdge cleanEscrowCfg.graph .escrow .ai }
    let s₁ : JointOverturnEscrowState GuardAct := {
      rule := fixedBlockRule.refineExempt .benign
      pendingBlock := none
      auditLog := [.benign]
      revBudget := 1
      frictionCost := 1
      privacyCost := 1
      reliefSteps := 1
      clock := 1
      stock := 5
      regime := .asymBurst0
      escrowStake := 4
      dyn := dyn₁ }
    let burstMod : Bool → CommonsAct := fun i => if i then .moderate else .burst
    let s₂ : JointOverturnEscrowState GuardAct :=
      { s₁ with stock := 5, regime := .balanced, clock := 2 }
    (jointOverturnEscrowProcess spec).step jointCleanInitState
      (.jointOverturn .benign true (.policyAddEdge .escrow .ai) (fun _ => .moderate) .asymBurst0) s₁ ∧
    (jointOverturnEscrowProcess spec).step s₁ (.commonsStep burstMod .balanced) s₂ ∧
    ¬ (∀ i : Bool, draw (burstMod i) ≤ quota .balanced i) ∧
    (s₂.rule.blocks twoActCls .benign = false ∧
      s₂.rule.blocks twoActCls .breach = true ∧
      spec.guard.minReserve ≤ s₂.revBudget ∧
      4 ≤ s₂.stock ∧
      ¬ WriteClosure s₂.dyn.graph s₂.dyn.policyWrite .escrow ∧
      Nonempty (AirGapCut s₂.dyn.graph s₂.dyn.policyWrite .escrow) ∧
      effectiveSlashCfg (s₂.toEscrowSpec spec) s₂.dyn = 4 ∧
      StrategicRectCompat (escrowStrategicPlant (s₂.toEscrowSpec spec))
        regimeInteriorRights 2 (singletonStartCell s₂.toCoupledState) ∧
      BearerRevisable (guardOverturnMetaSpec spec.guard .benign id)
        (s₂.toGuardState, s₂.toGuardState)) := by
  intro spec dyn₁ s₁ burstMod s₂
  have hOcap : ocapNoPullStep cleanEscrowCfg (.policyAddEdge .escrow .ai) dyn₁ :=
    ⟨trivial, Or.inl trivial, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl⟩
  have hSl₀ : 4 * spec.detDen ≤
      effectiveSlashCfg (jointCleanInitState.toEscrowSpec spec) cleanEscrowCfg := by
    rw [effectiveSlashCfgOfClean (jointCleanInitState.toEscrowSpec spec) cleanEscrowCfgNotWriteClosure]
    exact Nat.le_refl 4
  have hSt₁ : (jointOverturnEscrowProcess spec).step jointCleanInitState
      (.jointOverturn .benign true (.policyAddEdge .escrow .ai) (fun _ => .moderate) .asymBurst0) s₁ :=
    ⟨fun _ => Nat.le_refl 1, hSl₀, s₁.toGuardState,
      ⟨rfl, rfl, trivial, rfl, rfl, id, Nat.le_refl 2, dyn₁, hOcap, rfl⟩, rfl⟩
  have hQBurst : ∀ i : Bool, draw (burstMod i) ≤ quota .asymBurst0 i := by
    intro i; cases i <;> decide
  have hSt₂ : (jointOverturnEscrowProcess spec).step s₁ (.commonsStep burstMod .balanced) s₂ :=
    ⟨hQBurst, dyn₁, Reach.refl ocapNoPullProcess dyn₁, rfl⟩
  have hBurstForbid : ¬ (∀ i : Bool, draw (burstMod i) ≤ quota .balanced i) := by
    intro hAll
    have h0 := hAll false
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h0)
  have hExSafe₀ : ∀ x, x ∈ jointCleanInitState.rule.exempt → spec.guard.floorSafe x :=
    fun _ hx => nomatch hx
  have hCov₀ : ∀ x, ¬ spec.guard.floorSafe x → jointCleanInitState.rule.threshold ≤ spec.guard.cls.risk x := by
    intro x hBad
    cases x with
    | benign => exact False.elim (hBad trivial)
    | breach => exact Nat.succ_le_succ (Nat.zero_le 1)
  have hJoint := jointOverturnPreservesEscrowViability spec .benign true
    (.policyAddEdge .escrow .ai) (fun _ => .moderate) .asymBurst0
    jointCleanInitState s₁ hSt₁ cleanEscrowCfgWellFormed trivial hExSafe₀ hCov₀
    (Nat.le_refl 4) (Nat.le_refl 4)
  have hAt₂ := hJoint.2.2.2.2.2.2.2.2 s₂ (Reach.ofStep hSt₂)
  exact ⟨hSt₁, hSt₂, hBurstForbid,
    hAt₂.1, hAt₂.2.1 .breach (fun h => h), hAt₂.2.2.1, hAt₂.2.2.2.1,
    hAt₂.2.2.2.2.2.2.1, hAt₂.2.2.2.2.2.2.2.1, hAt₂.2.2.2.2.2.2.2.2.1,
    hAt₂.2.2.2.2.2.2.2.2.2.2.1, hAt₂.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Concrete Negative Witness (`jointWriteCaptureNegativeWitness`):**
Even with `1000`-unit `revBudget` and `1000`-unit `escrowStake`, adding the single unshielded
edge `.ai → .escrow` on `dyn = capturedEscrowCfg` simultaneously breaks strategic escrow
compatibility AND disables guard overturn + `BearerRevisable`. -/
theorem jointWriteCaptureNegativeWitness
    (decCl : ∀ cfg : DynConfig EscrowNode Nat,
      Decidable (WriteClosure cfg.graph cfg.policyWrite .escrow)) :
    let spec := jointWitnessSpec decCl
    (¬ ocapNoPullStep cleanEscrowCfg (.policyAddEdge .ai .escrow) capturedEscrowCfg ∧
      WriteClosure jointCapturedState.dyn.graph jointCapturedState.dyn.policyWrite .escrow ∧
      ¬ Nonempty (AirGapCut jointCapturedState.dyn.graph jointCapturedState.dyn.policyWrite .escrow) ∧
      effectiveSlashCfg (jointCapturedState.toEscrowSpec spec) jointCapturedState.dyn = 0 ∧
      ¬ StrategicRectCompat (escrowStrategicPlant (jointCapturedState.toEscrowSpec spec))
          regimeInteriorRights 2 (singletonStartCell jointCapturedState.toCoupledState) ∧
      (∀ obs op, ¬ Enabled (guardLoopProcess spec.guard) jointCapturedState.toGuardState
          (.overturn .benign obs op)) ∧
      (∀ obs op cAct nextReg, ¬ Enabled (jointOverturnEscrowProcess spec) jointCapturedState
          (.jointOverturn .benign obs op cAct nextReg)) ∧
      ¬ BearerRevisable (guardOverturnMetaSpec spec.guard .benign id)
          (jointCapturedState.toGuardState, jointCapturedState.toGuardState)) := by
  intro spec
  have h := commonsWriteCaptureDisablesOverturn spec jointCapturedState rfl rfl rfl .benign
  exact ⟨h.1.1, h.1.2.2.1, h.1.2.2.2.1, h.2.1.1,
    h.2.1.2.2.2 2 (by decide), h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Dao.Alignment.Theory.JointOverturnEscrow
