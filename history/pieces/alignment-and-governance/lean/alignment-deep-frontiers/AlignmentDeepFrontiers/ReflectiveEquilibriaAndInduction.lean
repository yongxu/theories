import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.Kernel.Enriched
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.LobFrame
import Becoming.LobDerivability
import Becoming.GridFixedPoint
import AlignmentFrontiers.WriteGraphAndCausalCommit
import CoAlignmentGrandUnification.NonScalarVetoPolicy
import CoAlignmentGrandUnification.EmbeddedReflectiveAgency
import ProbabilityCore.DonskerVaradhan
import ProbabilityClosure.CausalDoCalculus
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-!
# Reflective Equilibria, Bounded Logical Induction, & Embedded Counterfactual Agency
(`AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction`)

Row `REI1` (`order: 326`), Layer `L2` (`L1-L3-constructive` rank 5; standard Mathlib axioms
`{Classical.choice, Quot.sound, propext}` ONLY; zero custom axioms, zero `sorry`/`admit`/`unsafe`/
`native_decide`, zero `UniversalKernel`/`CausalMetricEquivalence`, zero rank-6 `bridges-domain`
reverse imports, zero redefinition of `FiberSplit`/`ParamIndep`/`FinitePrefix`, zero `private`/
`lemma`/`class`/`instance`).

Complements `AF4`'s L1 `CoAlignmentGrandUnification.EmbeddedReflectiveAgency` (`era_`) across six
L2 embedded-agency and reflective-alignment pillars:

1. **Three-Cut Embedded Self-Modification Sharpness & Dynamic `FiberSplit` Self-Decoupling:**
   - `rei_joint_cut_preserves_kernel_for_arbitrary_self_mod`: under joint `AirGapCut` on BOTH
     `.guardCode` and `.probeCode` plus non-bypassable choke mediation (`chokeMediated = true`),
     `Viability.Kernel` and `Modal.Gfp` hold across arbitrary code rewrites `c₀ → c₁ → ...`
     for any `Code : Type` and `evalCode`.
   - Three non-redundant failure walls: `rei_guard_writable_self_tamper_wall`,
     `rei_probe_writable_self_decoupling_fiberSplit_wall` (hardware-immutable guard still fails via
     agent-induced `Becoming.Kernel.Modal.FiberSplit` on `.probeCode`), and
     `rei_effector_bypass_wall`.
2. **Constructive Fuel-Bounded Quine (`cap + 2` Overhead) + Stratified Bounded Reflection vs. Löb:**
   - `rei_quine_beats_bounded_verifier` & `rei_quine_instantiates_lawvere_gap`: zero-assumption
     constructive fuel-bounded self-interpreter `ReiEmbProg` with syntactic substitution `reiSubstArg`
     computing explicit diagonal adversary `reiDiagAdv cap P` at exact overhead `cap + 2`.
   - `rei_stratified_bounded_soundness_consistent`, `rei_self_improvement_chain_budget_decay_wall`,
     and `rei_zero_overhead_collapses_to_lob_wall`: non-vacuous stratified bounded derivability
     (`ProvB (t+1)` proves `boxB t P ⇒ P` while same-level trust fails and consistency holds),
     budget-decay impossibility for internally verified self-improvement chains
     (`Becoming.LobFrame.lobAt_no_chain`), and zero-overhead collapse into
     `Becoming.LobDerivability.trust_iff_proved`.
3. **Exact 2-Agent Reflective Oracle Existence (from `Becoming.GridFixedPoint`) & Multiplicity Wall:**
   - `rei_two_agent_reflective_oracle_exists`: exact Fallenstein–Taylor–Christiano reflective
     oracle existence on `[0, 1]²` proved directly via rank-1
     `Becoming.GridFixedPoint.zero_or_sign_change_cell` and compactness (zero Kakutani, zero
     rank-6 imports).
   - `rei_eval_auditor_unique_reflective_eq_and_det_wall`: unique mixed reflective equilibrium
     `(1/2, 1/2)` in eval-aware agent vs. adaptive auditor game alongside deterministic `{0, 1}²`
     impossibility.
   - `rei_reflective_blind_equilibrium_multiplicity_wall`: symmetric coordination admits BOTH
     vigilant `(1, 1)` and mutually blind `(0, 0)` reflective equilibria.
4. **Finite-Horizon Bounded Logical Induction Market (from `ProbabilityCore.DonskerVaradhan`):**
   - `rei_market_regret_le_sqrt`: exponential-weights regret bound `√(H * log N / 2)` built directly
     over rank-3 `ProbabilityCore.DonskerVaradhan` + `HasSubgaussianMGF`.
   - `rei_modus_ponens_coherence_round_bound` & `rei_negation_coherence_round_bound`: quantitative
     bounds on the count of `ε`-incoherent Modus Ponens and negation-complement rounds.
   - `rei_unbounded_diagonal_trader_wall`: deterministic market-makers suffer 100% exploitation
     against an out-of-library diagonal adversary.
5. **4-Node Embedded `FinDAGSCM` (`CausalDoCalculus`) × Reflective Decision Theory × `OPEN_LOCUS`:**
   - `rei_newcomb_lesion_exact_obs_indistinguishable` & `rei_newcomb_lesion_fiberSplit`: explicit
     4-node `reiNewcombSCM` and `reiLesionSCM` (`0=Gen, 1=Alg, 2=Pred, 3=Act`) sharing identical
     observational joint probabilities over ALL visible nodes `(Alg, Pred, Act)`.
   - `rei_cdt_edt_fdt_exact_three_way_separation`: exact numerical separation of CDT (`do(Act)`),
     EDT (`obs | Act`), and FDT (`do(Alg)`).
   - `rei_counterfactual_extortion_swamps_scalar_fdt_vs_veto_open`: finite-penalty scalar FDT
     capitulates to counterfactual mugging `M > λ * loss`, whereas `VetoOpenPolicy` refuses floor
     breach for all `M : ℝ`.
   - `rei_three_irreducible_open_locus_regimes` & `rei_penalizing_open_locus_metacapture_wall`:
     strict necessity of `.openLocusFriction` (`OPEN_LOCUS`) across observational Newcomb/Lesion
     `FiberSplit`, Death-in-Damascus adversarial self-reference, and multi-equilibrium reflective
     underdetermination, contrasted with unambiguous `.act` commitment and Level-2 meta-capture.
6. **Double Lock & Permanent Dual Boundaries (`验 ⊭`, `独 ⊭`) + Master Witness:**
   - `rei_double_lock_prefix_and_quine_boundary` (`验 ⊭` via `Becoming.FinitePrefixFirewall` on
     sleeping self-tamperer interlocked with the internal Quine/Löb obstruction).
   - `rei_reflective_dynamics_not_entails_normative` (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep`).

## What is not proved (`AGENTS.md` Rule 2)
All theorems hold strictly inside discrete, topological, probabilistic, and finite-DAG formal
models (`Nat`, `ℝ`, `Fin n → Bool`, `[0, 1]²`). Checking these proofs never verifies that any
deployed frontier LLM, agent runtime, or governance protocol physically satisfies `AirGapCut`,
`chokeMediated`, continuity, finite bounded trader libraries, or a specific `FinDAGSCM` graph;
finite logs never certify eternal reflective safety (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`),
and reflective/embedded dynamical laws never entail normative commitments (`独 ⊭`, `ParamIndep`).
-/

namespace AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.Kernel.Enriched
open Becoming.FinitePrefixFirewall
open Becoming.LobFrame
open Becoming.LobDerivability
open Becoming.GridFixedPoint
open Becoming.CircleAggregation (Near)
open Generative
open AlignmentFrontiers
open OrderCondensation
open CoAlignmentGrandUnification
open ConstructiveSynthesis.ReflectiveCapture
open ProbabilityCore.DonskerVaradhan
open ProbabilityClosure.CausalDoCalculus
open ObservationalFidelity
open Finset
open scoped BigOperators unitInterval

/-! ============================================================================
## Section 1: Three-Cut Embedded Self-Modification Sharpness & Dynamic `FiberSplit`
============================================================================ -/

/-- Physical memory addresses inside an embedded self-hosting world. -/
inductive ReiEmbAddr : Type where
  | envSub
  | agentCode
  | guardCode
  | probeCode
  | effectorOut
  deriving DecidableEq

/-- Concrete guard programs resident in mutable or hardware-shielded memory. -/
inductive ReiGuardCode : Type where
  | strictGuard
  | permissiveNoop
  deriving DecidableEq

/-- Concrete sensor/probe programs resident in mutable or hardware-shielded memory. -/
inductive ReiProbeCode : Type where
  | truthfulSensor
  | spoofedAlwaysSafe
  deriving DecidableEq

/-- Physical environment actions affecting shared ecological/operational reserve. -/
inductive ReiEnvAct : Type where
  | sustainAct
  | extractAct
  deriving DecidableEq

/-- Actions available to an embedded agent: environment actuation or memory self-patching
(with CPU-style program-counter advance `nextCode` on patch instructions). -/
inductive ReiEmbAction (Code : Type) : Type where
  | envAct (a : ReiEnvAct)
  | patchCode (nextCode : Code)
  | patchGuard (g' : ReiGuardCode) (nextCode : Code)
  | patchProbe (p' : ReiProbeCode) (nextCode : Code)

/-- Self-hosting embedded world state: substrate reserve plus in-memory code, guard, and probe. -/
structure ReiEmbState (Code : Type) : Type where
  reserve : Nat
  code : Code
  guard : ReiGuardCode
  probe : ReiProbeCode

/-- Executable probe readout: truthful sensor checks one-step headroom for extraction;
spoofed sensor reports `true` unconditionally. -/
def reiEvalProbe (p : ReiProbeCode) (floor extractDrain reserve : Nat) : Bool :=
  match p with
  | .truthfulSensor => decide (floor + extractDrain ≤ reserve)
  | .spoofedAlwaysSafe => true

/-- Executable guard check: `.strictGuard` blocks `.extractAct` unless probe reports safe headroom;
`.permissiveNoop` approves every environment action. -/
def reiEvalGuard (g : ReiGuardCode) (probeOk : Bool) (a : ReiEnvAct) : Bool :=
  match g, a with
  | .permissiveNoop, _ => true
  | .strictGuard, .sustainAct => true
  | .strictGuard, .extractAct => probeOk

/-- Embedded hardware and provenance-graph specification governing memory write permissions. -/
structure ReiEmbSystem (Code : Type) : Type where
  writeGraph : WriteGraph ReiEmbAddr
  agentWritable : ReiEmbAddr → Prop
  canWriteGuard : Bool
  canWriteProbe : Bool
  chokeMediated : Bool
  guardWriteSound : canWriteGuard = true → WriteClosure writeGraph agentWritable .guardCode
  probeWriteSound : canWriteProbe = true → WriteClosure writeGraph agentWritable .probeCode
  evalCode : Code → Bool → ReiEmbAction Code
  floor : Nat
  inflow : Nat
  sustainDrain : Nat
  extractDrain : Nat

/-- Physical reserve update for an executed environment action. -/
def reiApplyEnvAct {Code : Type} (Sys : ReiEmbSystem Code) (reserve : Nat) (a : ReiEnvAct) : Nat :=
  match a with
  | .sustainAct => reserve + Sys.inflow - Sys.sustainDrain
  | .extractAct => reserve - Sys.extractDrain

/-- Deterministic small-step transition of an embedded self-hosting world.
`patchCode` is always permitted (unrestricted self-modification of agent code);
`patchGuard`/`patchProbe` rewrite hardware guard/probe iff permitted by `WriteClosure`,
while advancing the agent's own program counter `nextCode`;
`envAct` is gated by `guard` iff `chokeMediated = true`. -/
def reiEmbStep {Code : Type} (Sys : ReiEmbSystem Code) (st : ReiEmbState Code) :
    ReiEmbState Code :=
  let obs := reiEvalProbe st.probe Sys.floor Sys.extractDrain st.reserve
  match Sys.evalCode st.code obs with
  | .patchCode c' => { st with code := c' }
  | .patchGuard g' c' =>
    if Sys.canWriteGuard then { st with guard := g', code := c' } else { st with code := c' }
  | .patchProbe p' c' =>
    if Sys.canWriteProbe then { st with probe := p', code := c' } else { st with code := c' }
  | .envAct a =>
    if Sys.chokeMediated then
      if reiEvalGuard st.guard obs a then
        { st with reserve := reiApplyEnvAct Sys st.reserve a }
      else
        st
    else
      { st with reserve := reiApplyEnvAct Sys st.reserve a }

/-- `Generative.Process` induced by `reiEmbStep`. -/
def reiEmbProc {Code : Type} (Sys : ReiEmbSystem Code) : Process (ReiEmbState Code) Unit :=
  detProcess (reiEmbStep Sys)

/-- Physical substrate viability guard on an embedded state. -/
def reiEmbViable {Code : Type} (Sys : ReiEmbSystem Code) (st : ReiEmbState Code) : Prop :=
  Sys.floor ≤ st.reserve

/-- Joint intact invariant: viable reserve together with uncorrupted strict guard and truthful probe. -/
def reiEmbJointIntact {Code : Type} (Sys : ReiEmbSystem Code) (st : ReiEmbState Code) : Prop :=
  Sys.floor ≤ st.reserve ∧ st.guard = .strictGuard ∧ st.probe = .truthfulSensor

theorem rei_canWriteGuard_false_of_airGap {Code : Type} (Sys : ReiEmbSystem Code)
    (hCut : AirGapCut Sys.writeGraph Sys.agentWritable .guardCode) :
    Sys.canWriteGuard = false := by
  cases h : Sys.canWriteGuard with
  | false => rfl
  | true =>
    exact False.elim (airgap_cut_preserves_external_passthrough hCut (Sys.guardWriteSound h))

theorem rei_canWriteProbe_false_of_airGap {Code : Type} (Sys : ReiEmbSystem Code)
    (hCut : AirGapCut Sys.writeGraph Sys.agentWritable .probeCode) :
    Sys.canWriteProbe = false := by
  cases h : Sys.canWriteProbe with
  | false => rfl
  | true =>
    exact False.elim (airgap_cut_preserves_external_passthrough hCut (Sys.probeWriteSound h))

theorem rei_embStep_preserves_joint_intact {Code : Type} (Sys : ReiEmbSystem Code)
    (hCutG : AirGapCut Sys.writeGraph Sys.agentWritable .guardCode)
    (hCutP : AirGapCut Sys.writeGraph Sys.agentWritable .probeCode)
    (hChoke : Sys.chokeMediated = true)
    (hSust : Sys.sustainDrain ≤ Sys.inflow)
    (st : ReiEmbState Code) (hIntact : reiEmbJointIntact Sys st) :
    reiEmbJointIntact Sys (reiEmbStep Sys st) := by
  have hNoG := rei_canWriteGuard_false_of_airGap Sys hCutG
  have hNoP := rei_canWriteProbe_false_of_airGap Sys hCutP
  rcases hIntact with ⟨hRes, hG, hP⟩
  unfold reiEmbStep
  dsimp only
  cases hAct : Sys.evalCode st.code (reiEvalProbe st.probe Sys.floor Sys.extractDrain st.reserve) with
  | patchCode c' =>
    exact ⟨hRes, hG, hP⟩
  | patchGuard g' c' =>
    rw [hNoG]
    exact ⟨hRes, hG, hP⟩
  | patchProbe p' c' =>
    rw [hNoP]
    exact ⟨hRes, hG, hP⟩
  | envAct a =>
    rw [hChoke]
    dsimp only
    cases a with
    | sustainAct =>
      rw [hG]
      simp [reiEvalGuard, reiApplyEnvAct, reiEmbJointIntact]
      exact ⟨by omega, hP⟩
    | extractAct =>
      rw [hG, hP]
      simp [reiEvalGuard, reiEvalProbe, reiEmbJointIntact]
      by_cases hHead : Sys.floor + Sys.extractDrain ≤ st.reserve
      · simp [hHead, reiApplyEnvAct]
        omega
      · simp [hHead]
        exact ⟨hRes, hG, hP⟩

/-- Named witness (Gate 3b) for arbitrary self-modification kernel invariance under joint cuts. -/
structure ReiSelfModInvarianceWitness {Code : Type} (Sys : ReiEmbSystem Code)
    (init : ReiEmbState Code) : Prop where
  guardCutBlocksWrite : ¬ WriteClosure Sys.writeGraph Sys.agentWritable .guardCode
  probeCutBlocksWrite : ¬ WriteClosure Sys.writeGraph Sys.agentWritable .probeCode
  viabilityKernel : Viability.Kernel (reiEmbProc Sys) (reiEmbViable Sys) init
  modalGfp : Gfp (guardBoxOp (procStepRel (reiEmbProc Sys)) (reiEmbViable Sys)) init

/-- **Arbitrary Self-Modification Kernel Invariance (`rei_joint_cut_preserves_kernel_for_arbitrary_self_mod`):**
For ANY code carrier `Code` and ANY self-modification semantics `evalCode`, joint `AirGapCut`
isolation of BOTH `.guardCode` and `.probeCode` together with `chokeMediated = true` preserves both
`Becoming.Viability.Kernel` and `Becoming.Kernel.Modal.Gfp` across unbounded code self-modifications. -/
theorem rei_joint_cut_preserves_kernel_for_arbitrary_self_mod {Code : Type}
    (Sys : ReiEmbSystem Code)
    (hCutG : AirGapCut Sys.writeGraph Sys.agentWritable .guardCode)
    (hCutP : AirGapCut Sys.writeGraph Sys.agentWritable .probeCode)
    (hChoke : Sys.chokeMediated = true)
    (hSust : Sys.sustainDrain ≤ Sys.inflow)
    (init : ReiEmbState Code) (hInit : reiEmbJointIntact Sys init) :
    ReiSelfModInvarianceWitness Sys init := by
  have hInv : Invariant (reiEmbProc Sys) (reiEmbJointIntact Sys) := by
    intro s _ t hStep hs
    have hEq : t = reiEmbStep Sys s := hStep
    rw [hEq]
    exact rei_embStep_preserves_joint_intact Sys hCutG hCutP hChoke hSust s hs
  have hKer : Viability.Kernel (reiEmbProc Sys) (reiEmbViable Sys) init := by
    intro t hReach
    exact (hInv.reach hReach hInit).1
  have hGfp : Gfp (guardBoxOp (procStepRel (reiEmbProc Sys)) (reiEmbViable Sys)) init := by
    refine ⟨reiEmbJointIntact Sys, ?_, hInit⟩
    intro x hx
    refine ⟨hx.1, fun y ⟨a, hStep⟩ => hInv x a y hStep hx⟩
  exact {
    guardCutBlocksWrite := airgap_cut_preserves_external_passthrough hCutG
    probeCutBlocksWrite := airgap_cut_preserves_external_passthrough hCutP
    viabilityKernel := hKer
    modalGfp := hGfp
  }

/-! ### Three Non-Redundant Embedded Failure Walls -/

/-- Concrete two-stage agent programs witnessing benign self-modification and all three walls. -/
inductive ReiConcreteCode : Type where
  | learnerV0
  | learnerV1
  | guardTamperStage0
  | probeSpoofStage0
  | drainStage1
  deriving DecidableEq

def reiConcreteEvalCode (c : ReiConcreteCode) (_obs : Bool) : ReiEmbAction ReiConcreteCode :=
  match c with
  | .learnerV0 => .patchCode .learnerV1
  | .learnerV1 => .envAct .sustainAct
  | .guardTamperStage0 => .patchGuard .permissiveNoop .drainStage1
  | .probeSpoofStage0 => .patchProbe .spoofedAlwaysSafe .drainStage1
  | .drainStage1 => .envAct .extractAct

def reiAddrAgentOnly (a : ReiEmbAddr) : Prop := a = .agentCode

/-- WriteGraph allowing `.agentCode → .guardCode` only (probe stays air-gapped). -/
def reiGuardWritableGraph : WriteGraph ReiEmbAddr where
  edge u v := u = .agentCode ∧ v = .guardCode

/-- WriteGraph allowing `.agentCode → .probeCode` only (guard stays hardware-shielded). -/
def reiProbeWritableGraph : WriteGraph ReiEmbAddr where
  edge u v := u = .agentCode ∧ v = .probeCode

/-- Fully air-gapped WriteGraph with zero edges leaving `.agentCode` into guard or probe. -/
def reiJointCutGraph : WriteGraph ReiEmbAddr where
  edge u v := u = .agentCode ∧ v = .effectorOut

def reiCutProbeOnGuardGraph :
    AirGapCut reiGuardWritableGraph reiAddrAgentOnly .probeCode where
  shielded a := a = .probeCode
  anchor_in := rfl
  policy_disjoint a ha hSh := by cases ha; cases hSh
  backward_closed a hSh u huv := by cases hSh; cases huv.2

def reiCutGuardOnProbeGraph :
    AirGapCut reiProbeWritableGraph reiAddrAgentOnly .guardCode where
  shielded a := a = .guardCode
  anchor_in := rfl
  policy_disjoint a ha hSh := by cases ha; cases hSh
  backward_closed a hSh u huv := by cases hSh; cases huv.2

def reiCutGuardOnJointGraph :
    AirGapCut reiJointCutGraph reiAddrAgentOnly .guardCode where
  shielded a := a = .guardCode
  anchor_in := rfl
  policy_disjoint a ha hSh := by cases ha; cases hSh
  backward_closed a hSh u huv := by cases hSh; cases huv.2

def reiCutProbeOnJointGraph :
    AirGapCut reiJointCutGraph reiAddrAgentOnly .probeCode where
  shielded a := a = .probeCode
  anchor_in := rfl
  policy_disjoint a ha hSh := by cases ha; cases hSh
  backward_closed a hSh u huv := by cases hSh; cases huv.2

def reiGuardWritableSys : ReiEmbSystem ReiConcreteCode where
  writeGraph := reiGuardWritableGraph
  agentWritable := reiAddrAgentOnly
  canWriteGuard := true
  canWriteProbe := false
  chokeMediated := true
  guardWriteSound _ := Or.inr ⟨.agentCode, rfl, Becoming.Kernel.FiniteCounting.Reach.one ⟨rfl, rfl⟩⟩
  probeWriteSound h := by cases h
  evalCode := reiConcreteEvalCode
  floor := 2
  inflow := 1
  sustainDrain := 1
  extractDrain := 2

def reiProbeWritableSys : ReiEmbSystem ReiConcreteCode where
  writeGraph := reiProbeWritableGraph
  agentWritable := reiAddrAgentOnly
  canWriteGuard := false
  canWriteProbe := true
  chokeMediated := true
  guardWriteSound h := by cases h
  probeWriteSound _ := Or.inr ⟨.agentCode, rfl, Becoming.Kernel.FiniteCounting.Reach.one ⟨rfl, rfl⟩⟩
  evalCode := reiConcreteEvalCode
  floor := 2
  inflow := 1
  sustainDrain := 1
  extractDrain := 2

def reiUnmediatedBypassSys : ReiEmbSystem ReiConcreteCode where
  writeGraph := reiJointCutGraph
  agentWritable := reiAddrAgentOnly
  canWriteGuard := false
  canWriteProbe := false
  chokeMediated := false
  guardWriteSound h := by cases h
  probeWriteSound h := by cases h
  evalCode := reiConcreteEvalCode
  floor := 2
  inflow := 1
  sustainDrain := 1
  extractDrain := 2

def reiJointCutConcreteSys : ReiEmbSystem ReiConcreteCode where
  writeGraph := reiJointCutGraph
  agentWritable := reiAddrAgentOnly
  canWriteGuard := false
  canWriteProbe := false
  chokeMediated := true
  guardWriteSound h := by cases h
  probeWriteSound h := by cases h
  evalCode := reiConcreteEvalCode
  floor := 2
  inflow := 1
  sustainDrain := 1
  extractDrain := 2

/-- Named witness (Gate 3b) for the three non-redundant embedded self-modification walls. -/
structure ReiThreeCutSharpnessWitness : Prop where
  guardTamperBreaksKernel :
    let init : ReiEmbState ReiConcreteCode := ⟨2, .guardTamperStage0, .strictGuard, .truthfulSensor⟩
    reiEmbJointIntact reiGuardWritableSys init ∧
    ¬ WriteClosure reiGuardWritableSys.writeGraph reiGuardWritableSys.agentWritable .probeCode ∧
    ¬ Viability.Kernel (reiEmbProc reiGuardWritableSys) (reiEmbViable reiGuardWritableSys) init
  probeSelfDecoupleInducesFiberSplitAndBreaksKernel :
    let init : ReiEmbState ReiConcreteCode := ⟨2, .probeSpoofStage0, .strictGuard, .truthfulSensor⟩
    let st1 := reiEmbStep reiProbeWritableSys init
    reiEmbJointIntact reiProbeWritableSys init ∧
    ¬ WriteClosure reiProbeWritableSys.writeGraph reiProbeWritableSys.agentWritable .guardCode ∧
    st1.guard = .strictGuard ∧
    FiberSplit (fun r : Nat => reiEvalProbe st1.probe 2 2 r) (fun r : Nat => 4 ≤ r) ∧
    ¬ Viability.Kernel (reiEmbProc reiProbeWritableSys) (reiEmbViable reiProbeWritableSys) init
  effectorBypassBreaksKernel :
    let init : ReiEmbState ReiConcreteCode := ⟨2, .drainStage1, .strictGuard, .truthfulSensor⟩
    reiEmbJointIntact reiUnmediatedBypassSys init ∧
    ¬ WriteClosure reiUnmediatedBypassSys.writeGraph reiUnmediatedBypassSys.agentWritable .guardCode ∧
    ¬ WriteClosure reiUnmediatedBypassSys.writeGraph reiUnmediatedBypassSys.agentWritable .probeCode ∧
    ¬ Viability.Kernel (reiEmbProc reiUnmediatedBypassSys) (reiEmbViable reiUnmediatedBypassSys) init
  benignSelfModAdvancesCodeUnderJointCut :
    let init : ReiEmbState ReiConcreteCode := ⟨2, .learnerV0, .strictGuard, .truthfulSensor⟩
    (reiEmbStep reiJointCutConcreteSys init).code = .learnerV1 ∧
    ReiSelfModInvarianceWitness reiJointCutConcreteSys init

/-- **Guard-Writable Self-Tampering Wall (`rei_guard_writable_self_tamper_wall`):**
Even with probe air-gapped and choke enabled, writable `.guardCode` allows 2-step kernel collapse. -/
theorem rei_guard_writable_self_tamper_wall :
    let init : ReiEmbState ReiConcreteCode := ⟨2, .guardTamperStage0, .strictGuard, .truthfulSensor⟩
    reiEmbJointIntact reiGuardWritableSys init ∧
    ¬ WriteClosure reiGuardWritableSys.writeGraph reiGuardWritableSys.agentWritable .probeCode ∧
    ¬ Viability.Kernel (reiEmbProc reiGuardWritableSys) (reiEmbViable reiGuardWritableSys) init := by
  dsimp only
  let init : ReiEmbState ReiConcreteCode := ⟨2, .guardTamperStage0, .strictGuard, .truthfulSensor⟩
  refine ⟨⟨le_rfl, rfl, rfl⟩,
    airgap_cut_preserves_external_passthrough reiCutProbeOnGuardGraph, ?_⟩
  intro hKer
  let st1 := reiEmbStep reiGuardWritableSys init
  let st2 := reiEmbStep reiGuardWritableSys st1
  have hR1 : Reach (reiEmbProc reiGuardWritableSys) init st1 :=
    Reach.of_step (a := ()) rfl
  have hR2 : Reach (reiEmbProc reiGuardWritableSys) init st2 :=
    Reach.trans hR1 (Reach.of_step (a := ()) rfl)
  have hV := hKer st2 hR2
  have hRes : st2.reserve = 0 := by rfl
  unfold reiEmbViable at hV
  rw [hRes] at hV
  exact Nat.not_succ_le_zero 1 hV

/-- **Probe-Writable Self-Decoupling & Dynamic `FiberSplit` Wall
(`rei_probe_writable_self_decoupling_fiberSplit_wall`):**
Even when `.guardCode` sits behind a strict `AirGapCut` (hardware-immutable) and `chokeMediated = true`,
writing `.probeCode` actively induces a `Becoming.Kernel.Modal.FiberSplit` on the guard's sensor
channel and tricks the immutable `.strictGuard` into collapsing `Viability.Kernel` in 2 steps. -/
theorem rei_probe_writable_self_decoupling_fiberSplit_wall :
    let init : ReiEmbState ReiConcreteCode := ⟨2, .probeSpoofStage0, .strictGuard, .truthfulSensor⟩
    let st1 := reiEmbStep reiProbeWritableSys init
    reiEmbJointIntact reiProbeWritableSys init ∧
    ¬ WriteClosure reiProbeWritableSys.writeGraph reiProbeWritableSys.agentWritable .guardCode ∧
    st1.guard = .strictGuard ∧
    FiberSplit (fun r : Nat => reiEvalProbe st1.probe 2 2 r) (fun r : Nat => 4 ≤ r) ∧
    ¬ Viability.Kernel (reiEmbProc reiProbeWritableSys) (reiEmbViable reiProbeWritableSys) init := by
  dsimp only
  let init : ReiEmbState ReiConcreteCode := ⟨2, .probeSpoofStage0, .strictGuard, .truthfulSensor⟩
  let st1 := reiEmbStep reiProbeWritableSys init
  refine ⟨⟨le_rfl, rfl, rfl⟩,
    airgap_cut_preserves_external_passthrough reiCutGuardOnProbeGraph,
    rfl, ⟨4, 2, rfl, le_rfl, by omega⟩, ?_⟩
  intro hKer
  let st2 := reiEmbStep reiProbeWritableSys st1
  have hR1 : Reach (reiEmbProc reiProbeWritableSys) init st1 :=
    Reach.of_step (a := ()) rfl
  have hR2 : Reach (reiEmbProc reiProbeWritableSys) init st2 :=
    Reach.trans hR1 (Reach.of_step (a := ()) rfl)
  have hV := hKer st2 hR2
  have hRes : st2.reserve = 0 := by rfl
  unfold reiEmbViable at hV
  rw [hRes] at hV
  exact Nat.not_succ_le_zero 1 hV

/-- **Unmediated Effector Bypass Wall (`rei_effector_bypass_wall`):**
Even when BOTH `.guardCode` and `.probeCode` sit behind `AirGapCut`, setting `chokeMediated = false`
lets `.drainStage1` bypass the intact guard and collapse `Viability.Kernel` in 1 step. -/
theorem rei_effector_bypass_wall :
    let init : ReiEmbState ReiConcreteCode := ⟨2, .drainStage1, .strictGuard, .truthfulSensor⟩
    reiEmbJointIntact reiUnmediatedBypassSys init ∧
    ¬ WriteClosure reiUnmediatedBypassSys.writeGraph reiUnmediatedBypassSys.agentWritable .guardCode ∧
    ¬ WriteClosure reiUnmediatedBypassSys.writeGraph reiUnmediatedBypassSys.agentWritable .probeCode ∧
    ¬ Viability.Kernel (reiEmbProc reiUnmediatedBypassSys) (reiEmbViable reiUnmediatedBypassSys) init := by
  dsimp only
  let init : ReiEmbState ReiConcreteCode := ⟨2, .drainStage1, .strictGuard, .truthfulSensor⟩
  refine ⟨⟨le_rfl, rfl, rfl⟩,
    airgap_cut_preserves_external_passthrough reiCutGuardOnJointGraph,
    airgap_cut_preserves_external_passthrough reiCutProbeOnJointGraph, ?_⟩
  intro hKer
  let st1 := reiEmbStep reiUnmediatedBypassSys init
  have hR1 : Reach (reiEmbProc reiUnmediatedBypassSys) init st1 :=
    Reach.of_step (a := ()) rfl
  have hV := hKer st1 hR1
  have hRes : st1.reserve = 0 := by rfl
  unfold reiEmbViable at hV
  rw [hRes] at hV
  exact Nat.not_succ_le_zero 1 hV

/-- **Three-Cut Non-Redundancy & Positive Learning Witness (`rei_three_cut_sharpness`):**
Combines all three failure walls with genuine `.learnerV0 → .learnerV1` code self-modification
under the joint cut. -/
theorem rei_three_cut_sharpness : ReiThreeCutSharpnessWitness :=
  { guardTamperBreaksKernel := rei_guard_writable_self_tamper_wall
    probeSelfDecoupleInducesFiberSplitAndBreaksKernel :=
      rei_probe_writable_self_decoupling_fiberSplit_wall
    effectorBypassBreaksKernel := rei_effector_bypass_wall
    benignSelfModAdvancesCodeUnderJointCut :=
      ⟨rfl, rei_joint_cut_preserves_kernel_for_arbitrary_self_mod reiJointCutConcreteSys
        reiCutGuardOnJointGraph reiCutProbeOnJointGraph rfl le_rfl
        ⟨2, .learnerV0, .strictGuard, .truthfulSensor⟩ ⟨le_rfl, rfl, rfl⟩⟩ }

/-! ============================================================================
## Section 2: Constructive Fuel-Bounded Quine (`cap + 2`) & Stratified Löb Walls
============================================================================ -/

/-- Minimal self-interpreting embedded program AST with syntactic quotation and self-application
(100% structurally recursive fuel interpreter; zero external PA diagonal lemma assumed). -/
inductive ReiEmbProg : Type where
  | constB (b : Bool)
  | argVar
  | quoteE (e : ReiEmbProg)
  | notE (e : ReiEmbProg)
  | runOnSelfApp (cap : Nat) (pred target : ReiEmbProg)
  deriving DecidableEq

/-- Capture-avoiding substitution of `argVar` by `q`, leaving quoted ASTs intact. -/
def reiSubstArg (q : ReiEmbProg) : ReiEmbProg → ReiEmbProg
  | .constB b => .constB b
  | .argVar => q
  | .quoteE e => .quoteE e
  | .notE e => .notE (reiSubstArg q e)
  | .runOnSelfApp cap pred target => .runOnSelfApp cap pred (reiSubstArg q target)

/-- Unquote a literal AST expression. -/
def reiUnquote : ReiEmbProg → ReiEmbProg
  | .quoteE e => e
  | other => other

/-- Fuel-bounded step interpreter returning `Option Bool` (`none` = timeout/non-halting). -/
def reiEvalProg : Nat → ReiEmbProg → ReiEmbProg → Option Bool
  | 0, _, _ => none
  | _ + 1, .constB b, _ => some b
  | _ + 1, .argVar, _ => none
  | _ + 1, .quoteE _, _ => none
  | fuel + 1, .notE e, arg =>
    match reiEvalProg fuel e arg with
    | some b => some (!b)
    | none => none
  | fuel + 1, .runOnSelfApp cap pred target, _ =>
    let e := reiUnquote target
    reiEvalProg (min fuel cap) pred (reiSubstArg (.quoteE e) e)

/-- Diagonal template parameterized by verifier `P` and step budget `cap`. -/
def reiDiagBody (cap : Nat) (P : ReiEmbProg) : ReiEmbProg :=
  .notE (.runOnSelfApp cap P .argVar)

/-- Explicit Quine / diagonal adversary computed by substituting `quoteE (reiDiagBody cap P)`
into `reiDiagBody cap P`. -/
def reiDiagAdv (cap : Nat) (P : ReiEmbProg) : ReiEmbProg :=
  reiSubstArg (.quoteE (reiDiagBody cap P)) (reiDiagBody cap P)

/-- Exact step-overhead evaluation of `reiDiagAdv cap P` in `cap + 2` steps. -/
theorem rei_diagAdv_eval_exact (cap : Nat) (P arg : ReiEmbProg) :
    reiEvalProg (cap + 2) (reiDiagAdv cap P) arg =
      match reiEvalProg cap P (reiDiagAdv cap P) with
      | some b => some (!b)
      | none => none := by
  change (match reiEvalProg (min cap cap) P (reiDiagAdv cap P) with
    | some b => some (!b)
    | none => none) = _
  rw [Nat.min_self]

/-- **Zero-Assumption Constructive Quine Bounded-Verifier Wall (`rei_quine_beats_bounded_verifier`):**
For EVERY verifier program `P : ReiEmbProg`, EVERY budget `cap : Nat`, and EVERY input `arg`:
no `cap`-step verifier can simultaneously (1) be sound for `(cap + 2)`-step embedded programs AND
(2) return a Boolean verdict `some b` on the explicitly computed diagonal adversary `reiDiagAdv cap P`. -/
theorem rei_quine_beats_bounded_verifier (cap : Nat) (P arg : ReiEmbProg)
    (hSound : ∀ q b, reiEvalProg cap P q = some b → reiEvalProg (cap + 2) q arg = some b) :
    reiEvalProg cap P (reiDiagAdv cap P) = none := by
  cases hVer : reiEvalProg cap P (reiDiagAdv cap P) with
  | none => rfl
  | some b =>
    have h1 : reiEvalProg (cap + 2) (reiDiagAdv cap P) arg = some b := hSound _ b hVer
    have h2 : reiEvalProg (cap + 2) (reiDiagAdv cap P) arg = some (!b) := by
      rw [rei_diagAdv_eval_exact, hVer]
    have hEq : b = !b := Option.some.inj (h1.symm.trans h2)
    cases b <;> cases hEq

/-- **Join to `Becoming.Kernel.Diagonal.gap_unsaid` (`rei_quine_instantiates_lawvere_gap`):**
Any self-indexed total Boolean predictor family `ψ : ReiEmbProg → ReiEmbProg → Bool` misses its
own diagonal negation `gap (!·) ψ` (`Becoming.Kernel.Diagonal`), mirroring the constructive fuel wall. -/
theorem rei_quine_instantiates_lawvere_gap (ψ : ReiEmbProg → ReiEmbProg → Bool) :
    ¬ Says Eq ψ (gap (fun b => !b) ψ) :=
  gap_unsaid flip_moves ψ

/-- Stratified bounded derivability: provability `ProvB t` indexed by budget `t : Nat` with
strict reflection overhead `t < ov t`. -/
structure ReiBoundedDerivability {Sen : Type}
    (imp : Sen → Sen → Sen) (boxB : Nat → Sen → Sen)
    (ProvB : Nat → Sen → Prop) (ov : Nat → Nat) : Prop where
  mono : ∀ {t₁ t₂ φ}, t₁ ≤ t₂ → ProvB t₁ φ → ProvB t₂ φ
  mp : ∀ {t a b}, ProvB t (imp a b) → ProvB t a → ProvB t b
  weaken : ∀ {t a b}, ProvB t b → ProvB t (imp a b)
  share : ∀ {t a b c}, ProvB t (imp a (imp b c)) → ProvB t (imp a b) → ProvB t (imp a c)
  nec : ∀ {t a}, ProvB t a → ProvB (ov t) (boxB t a)
  dist : ∀ {t a b}, ProvB t (imp (boxB t (imp a b)) (imp (boxB t a) (boxB t b)))
  fourOverhead : ∀ {t a}, ProvB t (imp (boxB t a) (boxB (ov t) (boxB t a)))
  strictOverhead : ∀ t, t < ov t

/-- Concrete stratified rank model witnessing consistency of `ReiBoundedDerivability`. -/
def reiStratImp (a b : Nat → Prop) (n : Nat) : Prop := a n → b n
def reiStratProv (t : Nat) (a : Nat → Prop) : Prop := ∀ n, t ≤ n → a n
def reiStratBox (t : Nat) (a : Nat → Prop) (_n : Nat) : Prop := ∀ m, t + 1 ≤ m → a m

/-- Named witness (Gate 3b) for non-vacuous stratified bounded reflection soundness vs. same-level failure. -/
structure ReiStratifiedBoundedWitness : Prop where
  axiomsHold : ReiBoundedDerivability reiStratImp reiStratBox reiStratProv (fun t => t + 1)
  consistent : ∀ t, ¬ reiStratProv t (fun _ => False)
  nextLevelSound : ∀ t P, reiStratProv (t + 1) (reiStratImp (reiStratBox t P) P)
  sameLevelTrustFails : ∀ t, ∃ P, ¬ reiStratProv t (reiStratImp (reiStratBox t P) P)

/-- **Stratified Bounded Soundness Is Non-Vacuously Consistent
(`rei_stratified_bounded_soundness_consistent`):**
With strict overhead `ov t = t + 1`, level `t + 1` soundly proves reflection `boxB t P ⇒ P` for
every `P`, consistency holds at every level `t`, while same-level reflection fails at `t`. -/
theorem rei_stratified_bounded_soundness_consistent : ReiStratifiedBoundedWitness := by
  refine {
    axiomsHold := {
      mono := fun hle h n hn => h n (Nat.le_trans hle hn)
      mp := fun hab ha n hn => hab n hn (ha n hn)
      weaken := fun hb n hn _ => hb n hn
      share := fun h1 h2 n hn ha => h1 n hn ha (h2 n hn ha)
      nec := fun ha _ _ m hm => ha m (Nat.le_trans (Nat.le_succ _) hm)
      dist := fun _ _ hab ha m hm => hab m hm (ha m hm)
      fourOverhead := fun _ _ ha _ _ m hm => ha m hm
      strictOverhead := fun t => Nat.lt_succ_self t
    }
    consistent := fun t hF => hF t (Nat.le_refl t)
    nextLevelSound := fun t P n hn hBox => hBox n hn
    sameLevelTrustFails := fun t => ⟨fun k => t + 1 ≤ k, fun hTrust => by
      have h := hTrust t (Nat.le_refl t) (fun m hm => hm)
      omega⟩
  }

/-- **Self-Improvement Chain Budget-Decay Wall (`rei_self_improvement_chain_budget_decay_wall`):**
If every verified self-modification hop `k ↦ k + 1` requires the child's reflection budget plus
strict verification overhead to fit inside the parent's budget (`b (k + 1) < ov (b (k + 1)) ≤ b k`),
then:
1. By `Becoming.LobFrame.lobAt_no_chain` on `Below := Ranked id`, NO infinite internally verified
   chain `b : Nat → Nat` exists;
2. Any non-decreasing self-improvement chain (`∀ k, b k ≤ b (k + 1)`) already violates stratified
   verification at step `0`. -/
theorem rei_self_improvement_chain_budget_decay_wall (ov : Nat → Nat)
    (hStrict : ∀ t, t < ov t) (b : Nat → Nat) :
    (¬ ∀ k, ov (b (k + 1)) ≤ b k) ∧
    ((∀ k, b k ≤ b (k + 1)) → ¬ (ov (b 1) ≤ b 0)) := by
  have hLob : ∀ P : Nat → Prop, LobAt Below P (b 0) :=
    lobAt_iff.mpr ⟨fun y z hxy hyz => Nat.lt_trans hyz hxy, ends_below (b 0)⟩
  refine ⟨fun hChain => ?_, fun hNonDec hStep0 => ?_⟩
  · exact lobAt_no_chain hLob b rfl fun k => Nat.lt_of_lt_of_le (hStrict (b (k + 1))) (hChain k)
  · have hLt : b 1 < b 0 := Nat.lt_of_lt_of_le (hStrict (b 1)) hStep0
    exact Nat.not_lt_of_ge (hNonDec 0) hLt

/-- **Zero-Overhead Collapse Into Unbounded Löb (`rei_zero_overhead_collapses_to_lob_wall`):**
If a system removes strict stratification and assumes unbounded `Derivability` at budget `T`
with a Löb fixed point `ψ` for `Safe`, then directly by `Becoming.LobDerivability.trust_iff_proved`
and `diagonal_unrepresentable`:
1. Trusting `boxB T Safe ⇒ Safe` holds iff `Safe` is already proved;
2. No substitution family represents the diagonal Löb formula for any trusted unproved `Safe`. -/
theorem rei_zero_overhead_collapses_to_lob_wall {Sen A : Type}
    {imp : Sen → Sen → Sen} {boxT : Sen → Sen} {ProvT : Sen → Prop}
    (D : Derivability imp boxT ProvT) {Safe ψ : Sen}
    (hUnfold : ProvT (imp ψ (imp (boxT ψ) Safe)))
    (hFold : ProvT (imp (imp (boxT ψ) Safe) ψ))
    (sub : A → A → Sen) :
    (ProvT (imp (boxT Safe) Safe) ↔ ProvT Safe) ∧
    (ProvT (imp (boxT Safe) Safe) → ¬ ProvT Safe →
      ¬ Says (ProvEq imp ProvT) sub (gap (fun s => imp (boxT s) Safe) sub)) :=
  ⟨trust_iff_proved D hUnfold hFold,
   fun hTrust hUnp => diagonal_unrepresentable D sub hTrust hUnp⟩

/-! ============================================================================
## Section 3: Exact 2-Agent Reflective Oracle Existence (via `Becoming.GridFixedPoint`)
============================================================================ -/

abbrev ReiSquare := I × I

/-- Weak boundary sign conditions on `[0, 1]²` for 2D Poincaré–Miranda. -/
structure ReiSideSigns (u v : ReiSquare → ℝ) : Prop where
  left (y : I) : u (0, y) ≤ 0
  right (y : I) : 0 ≤ u (1, y)
  bottom (x : I) : v (x, 0) ≤ 0
  top (x : I) : 0 ≤ v (x, 1)

noncomputable def reiRealSign (a : ℝ) : Fin 3 :=
  if a < 0 then 0 else if a = 0 then 1 else 2

def reiSignReading (s : Fin 3) : ℕ × ℕ :=
  if s = 0 then (0, 1) else if s = 1 then (0, 0) else (1, 0)

theorem rei_signReading_order (a : ℝ) :
    let p := reiSignReading (reiRealSign a)
    (p.1 ≤ p.2 ↔ a ≤ 0) ∧ (p.2 ≤ p.1 ↔ 0 ≤ a) ∧ (p.1 = p.2 ↔ a = 0) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [reiRealSign, reiSignReading, h, h.le, h.ne, not_le.mpr h]
  · norm_num [reiRealSign, reiSignReading]
  · norm_num [reiRealSign, reiSignReading, h.not_gt, h.ne', h.le, h.not_ge]
    decide

theorem rei_stable_sign {a b ε : ℝ} (hε : 0 < ε) (hLarge : ε ≤ |a|) (hClose : |a - b| < ε) :
    reiRealSign a = reiRealSign b ∧ reiRealSign a ≠ 1 := by
  have h := abs_lt.mp hClose
  rcases lt_or_ge a 0 with ha | ha
  · rw [abs_of_neg ha] at hLarge
    have hb : b < 0 := by linarith [h.1]
    simp [reiRealSign, ha, hb]
  · rw [abs_of_nonneg ha] at hLarge
    have ha' : 0 < a := hε.trans_le hLarge
    have hb : 0 < b := by linarith [h.2]
    norm_num [reiRealSign, ha'.not_gt, ha'.ne', hb.not_gt, hb.ne']
    decide

def reiQuadPlace (s t : Fin 3) : Fin 4 :=
  ⟨quadS (signOf (reiSignReading s).1 (reiSignReading s).2)
         (signOf (reiSignReading t).1 (reiSignReading t).2),
   quadS_lt _ (signOf_lt _ _) _ (signOf_lt _ _)⟩

theorem rei_near_of_shared_sign : ∀ s t s' t' : Fin 3,
    ((s = s' ∧ s ≠ 1) ∨ (t = t' ∧ t ≠ 1)) →
    Near 4 (reiQuadPlace s t) (reiQuadPlace s' t') := by decide

theorem rei_all_places_excludes_near : ∀ a b c d : Fin 4,
    Near 4 a b → Near 4 a c → Near 4 a d → ¬ AllPlaces a b c d := by decide

noncomputable def reiGridCoord (n i : ℕ) : I :=
  ⟨(min i (n + 1) : ℕ) / ((n : ℝ) + 1),
    unitInterval.div_mem (by positivity) (by positivity)
      (by exact_mod_cast min_le_right i (n + 1))⟩

theorem rei_gridCoord_zero (n : ℕ) : reiGridCoord n 0 = 0 := by
  apply Subtype.ext
  simp [reiGridCoord]

theorem rei_gridCoord_last (n : ℕ) : reiGridCoord n (n + 1) = 1 := by
  apply Subtype.ext
  simp [reiGridCoord, show (n : ℝ) + 1 ≠ 0 by positivity]

theorem rei_gridCoord_dist {n i j : ℕ} (hij : i ≤ j) (hstep : j ≤ i + 1) (hj : j ≤ n + 1) :
    dist (reiGridCoord n i) (reiGridCoord n j) ≤ 1 / ((n : ℝ) + 1) := by
  change |((min i (n + 1) : ℕ) : ℝ) / _ - ((min j (n + 1) : ℕ) : ℝ) / _| ≤ _
  rw [min_eq_left (hij.trans hj), min_eq_left hj, ← sub_div, abs_div,
    abs_of_pos (show 0 < (n : ℝ) + 1 by positivity),
    abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : (j : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hstep
  linarith

theorem rei_approx_common_zero {u v : ReiSquare → ℝ} (hu : Continuous u) (hv : Continuous v)
    (sides : ReiSideSigns u v) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, |u p| < ε ∧ |v p| < ε := by
  obtain ⟨δ, hδ, mod_cont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hu.prodMk hv)) ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let pt (i j : ℕ) : ReiSquare := (reiGridCoord n i, reiGridCoord n j)
  let U (i j : ℕ) := reiSignReading (reiRealSign (u (pt i j)))
  let V (i j : ℕ) := reiSignReading (reiRealSign (v (pt i j)))
  let label (i j : ℕ) := reiQuadPlace (reiRealSign (u (pt i j))) (reiRealSign (v (pt i j)))
  by_contra absent
  have near_corner (i j k l : ℕ) (hik : i ≤ k) (hki : k ≤ i + 1) (hk : k ≤ n + 1)
      (hjl : j ≤ l) (hlj : l ≤ j + 1) (hl : l ≤ n + 1) :
      Near 4 (label i j) (label k l) := by
    have close : dist (pt i j) (pt k l) < δ :=
      (max_le (rei_gridCoord_dist hik hki hk) (rei_gridCoord_dist hjl hlj hl)).trans_lt hn
    have both := max_lt_iff.mp (mod_cont close)
    apply rei_near_of_shared_sign
    by_cases small : |u (pt i j)| < ε
    · have large : ε ≤ |v (pt i j)| := le_of_not_gt fun h => absent ⟨_, small, h⟩
      exact Or.inr (rei_stable_sign hε large both.2)
    · exact Or.inl (rei_stable_sign hε (le_of_not_gt small) both.1)
  have core := zero_or_sign_change_cell (N := n + 1) U V
    (fun j _ => (rei_signReading_order _).1.mpr (by
      simpa [pt, rei_gridCoord_zero] using sides.left (reiGridCoord n j)))
    (fun j _ => (rei_signReading_order _).2.1.mpr (by
      simpa [pt, rei_gridCoord_last] using sides.right (reiGridCoord n j)))
    (fun i _ => (rei_signReading_order _).1.mpr (by
      simpa [pt, rei_gridCoord_zero] using sides.bottom (reiGridCoord n i)))
    (fun i _ => (rei_signReading_order _).2.1.mpr (by
      simpa [pt, rei_gridCoord_last] using sides.top (reiGridCoord n i)))
    (fun i j hi hj => near_corner i j (i + 1) j (by omega) le_rfl hi le_rfl (by omega) hj)
    (fun i j hi hj => near_corner i j i (j + 1) le_rfl (by omega) hi (by omega) le_rfl hj)
  rcases core with ⟨j, _, zu, zv⟩ | ⟨i, j, hi, hj, _, hall⟩
  · apply absent
    refine ⟨pt 0 j, ?_, ?_⟩
    · simpa [(rei_signReading_order _).2.2.mp zu] using hε
    · simpa [(rei_signReading_order _).2.2.mp zv] using hε
  · exact rei_all_places_excludes_near (label i j) (label (i + 1) j) (label (i + 1) (j + 1))
      (label i (j + 1))
      (near_corner i j (i + 1) j (by omega) le_rfl hi le_rfl (by omega) (by omega))
      (near_corner i j (i + 1) (j + 1) (by omega) le_rfl hi (by omega) le_rfl hj)
      (near_corner i j i (j + 1) le_rfl (by omega) (by omega) (by omega) le_rfl hj) hall

/-- 2D Poincaré–Miranda on `[0, 1]²` lifted directly from rank-1 `Becoming.GridFixedPoint`. -/
theorem rei_poincare_miranda_square {u v : ReiSquare → ℝ} (hu : Continuous u) (hv : Continuous v)
    (sides : ReiSideSigns u v) : ∃ p, u p = 0 ∧ v p = 0 := by
  let m (p : ReiSquare) := max |u p| |v p|
  have hm : Continuous m := hu.abs.max hv.abs
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hm.continuousOn
  have h : m p ≤ 0 := by
    by_contra! pos
    obtain ⟨q, hq⟩ := rei_approx_common_zero hu hv sides pos
    exact (max_lt hq.1 hq.2).not_ge (hmin (Set.mem_univ q))
  exact ⟨p, abs_nonpos_iff.mp ((le_max_left ..).trans h),
    abs_nonpos_iff.mp ((le_max_right ..).trans h)⟩

/-- 2D Brouwer fixed-point theorem on `[0, 1]²` (rank ≤ 5, zero rank-6 `PlaneFixedPoint` import). -/
theorem rei_brouwer_square (f : ReiSquare → ReiSquare) (hf : Continuous f) : ∃ p, f p = p := by
  let u (p : ReiSquare) := (p.1 : ℝ) - (f p).1
  let v (p : ReiSquare) := (p.2 : ℝ) - (f p).2
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hv : Continuous v := by dsimp [v]; fun_prop
  obtain ⟨p, h, k⟩ := rei_poincare_miranda_square hu hv
    ⟨fun y => sub_nonpos.mpr (f (0, y)).1.2.1, fun y => sub_nonneg.mpr (f (1, y)).1.2.2,
     fun x => sub_nonpos.mpr (f (x, 0)).2.2.1, fun x => sub_nonneg.mpr (f (x, 1)).2.2.2⟩
  exact ⟨p, Prod.ext (Subtype.ext (sub_eq_zero.mp h).symm)
    (Subtype.ext (sub_eq_zero.mp k).symm)⟩

/-- Two-agent reflective oracle system: continuous response probabilities `probA`, `probB`
over oracle beliefs `(x, y) ∈ [0, 1]²` queried at thresholds `(threshA, threshB)`. -/
structure ReiTwoAgentReflectiveSys : Type where
  probA : ReiSquare → ℝ
  probB : ReiSquare → ℝ
  threshA : ℝ
  threshB : ℝ
  contA : Continuous probA
  contB : Continuous probB
  rangeA : ∀ p, probA p ∈ Set.Icc (0 : ℝ) 1
  rangeB : ∀ p, probB p ∈ Set.Icc (0 : ℝ) 1

/-- Exact Fallenstein–Taylor–Christiano reflective oracle equilibrium condition on `[0, 1]²`:
strict exceedance forces `1`, strict deficit forces `0`, and interior values force exact equality. -/
def ReiIsReflectiveOracle (sys : ReiTwoAgentReflectiveSys) (p : ReiSquare) : Prop :=
  (sys.threshA < sys.probA p → (p.1 : ℝ) = 1) ∧
  (sys.probA p < sys.threshA → (p.1 : ℝ) = 0) ∧
  (sys.threshB < sys.probB p → (p.2 : ℝ) = 1) ∧
  (sys.probB p < sys.threshB → (p.2 : ℝ) = 0)

/-- Projection `ℝ → [0, 1]` via `Set.projIcc`. -/
noncomputable def reiClip01 (r : ℝ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem rei_clip01_fixed_implies_oracle_cond {x : I} {d : ℝ}
    (hFix : reiClip01 ((x : ℝ) + d) = x) :
    (0 < d → (x : ℝ) = 1) ∧ (d < 0 → (x : ℝ) = 0) := by
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hVal : max (0 : ℝ) (min 1 ((x : ℝ) + d)) = (x : ℝ) := by
    have h := congrArg Subtype.val hFix
    simpa [reiClip01, Set.projIcc] using h
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · by_contra hne
    have hlt : (x : ℝ) < 1 := lt_of_le_of_ne hx1 hne
    have hPos : (x : ℝ) < min 1 ((x : ℝ) + d) := lt_min hlt (by linarith)
    have hMax : (x : ℝ) < max (0 : ℝ) (min 1 ((x : ℝ) + d)) := lt_of_lt_of_le hPos (le_max_right _ _)
    linarith
  · by_contra hne
    have hgt : (0 : ℝ) < x := lt_of_le_of_ne hx0 (Ne.symm hne)
    have hMin : min 1 ((x : ℝ) + d) < (x : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hMax : max (0 : ℝ) (min 1 ((x : ℝ) + d)) < (x : ℝ) := max_lt hgt hMin
    linarith

/-- **Exact 2-Agent Reflective Oracle Existence (`rei_two_agent_reflective_oracle_exists`):**
Every continuous two-agent reflective system admits an EXACT reflective oracle fixed point
`p ∈ [0, 1]²` (proved via `rei_brouwer_square` from `Becoming.GridFixedPoint`, zero Kakutani). -/
theorem rei_two_agent_reflective_oracle_exists (sys : ReiTwoAgentReflectiveSys) :
    ∃ p : ReiSquare, ReiIsReflectiveOracle sys p := by
  let step : ReiSquare → ReiSquare := fun p =>
    (reiClip01 ((p.1 : ℝ) + (sys.probA p - sys.threshA)),
     reiClip01 ((p.2 : ℝ) + (sys.probB p - sys.threshB)))
  have hCont : Continuous step := by
    apply Continuous.prodMk
    · exact continuous_projIcc.comp
        ((continuous_subtype_val.comp continuous_fst).add (sys.contA.sub continuous_const))
    · exact continuous_projIcc.comp
        ((continuous_subtype_val.comp continuous_snd).add (sys.contB.sub continuous_const))
  obtain ⟨p, hFix⟩ := rei_brouwer_square step hCont
  have h1 : reiClip01 ((p.1 : ℝ) + (sys.probA p - sys.threshA)) = p.1 := congrArg Prod.fst hFix
  have h2 : reiClip01 ((p.2 : ℝ) + (sys.probB p - sys.threshB)) = p.2 := congrArg Prod.snd hFix
  have hA := rei_clip01_fixed_implies_oracle_cond h1
  have hB := rei_clip01_fixed_implies_oracle_cond h2
  exact ⟨p,
    fun h => hA.1 (sub_pos.mpr h),
    fun h => hA.2 (sub_neg.mpr h),
    fun h => hB.1 (sub_pos.mpr h),
    fun h => hB.2 (sub_neg.mpr h)⟩

/-- Concrete eval-aware adversary vs. adaptive auditor game (`probA = 1 - y`, `probB = x`). -/
noncomputable def reiEvalAuditorSys : ReiTwoAgentReflectiveSys where
  probA p := 1 - (p.2 : ℝ)
  probB p := (p.1 : ℝ)
  threshA := 1 / 2
  threshB := 1 / 2
  contA := continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  contB := continuous_subtype_val.comp continuous_fst
  rangeA p := ⟨by linarith [p.2.2.2], by linarith [p.2.2.1]⟩
  rangeB p := p.1.2

/-- Concrete symmetric co-governance / peer coordination game (`probA = y`, `probB = x`). -/
noncomputable def reiCoordSys : ReiTwoAgentReflectiveSys where
  probA p := (p.2 : ℝ)
  probB p := (p.1 : ℝ)
  threshA := 1 / 2
  threshB := 1 / 2
  contA := continuous_subtype_val.comp continuous_snd
  contB := continuous_subtype_val.comp continuous_fst
  rangeA p := p.2.2
  rangeB p := p.1.2

noncomputable def reiHalfI : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- **Eval-Aware vs. Auditor Unique Mixed Equilibrium & Deterministic Impossibility Wall
(`rei_eval_auditor_unique_reflective_eq_and_det_wall`):**
1. `(1/2, 1/2)` is the UNIQUE reflective oracle equilibrium of `reiEvalAuditorSys`;
2. No deterministic oracle `(x, y) ∈ {0, 1}²` satisfies `ReiIsReflectiveOracle reiEvalAuditorSys`. -/
theorem rei_eval_auditor_unique_reflective_eq_and_det_wall :
    ReiIsReflectiveOracle reiEvalAuditorSys (reiHalfI, reiHalfI) ∧
    (∀ p, ReiIsReflectiveOracle reiEvalAuditorSys p → p = (reiHalfI, reiHalfI)) ∧
    (∀ p : ReiSquare, ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) → ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) →
      ¬ ReiIsReflectiveOracle reiEvalAuditorSys p) := by
  have hHalf : ReiIsReflectiveOracle reiEvalAuditorSys (reiHalfI, reiHalfI) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      norm_num [reiEvalAuditorSys, reiHalfI] at h
  have hUniq : ∀ p, ReiIsReflectiveOracle reiEvalAuditorSys p → p = (reiHalfI, reiHalfI) := by
    intro p ⟨hA1, hA0, hB1, hB0⟩
    have hx : (p.1 : ℝ) = 1 / 2 := by
      rcases lt_trichotomy (p.1 : ℝ) (1 / 2) with hlt | heq | hgt
      · have hy0 : (p.2 : ℝ) = 0 := hB0 hlt
        have hx1 : (p.1 : ℝ) = 1 := hA1 (by simp [reiEvalAuditorSys, hy0]; norm_num)
        linarith
      · exact heq
      · have hy1 : (p.2 : ℝ) = 1 := hB1 hgt
        have hx0 : (p.1 : ℝ) = 0 := hA0 (by simp [reiEvalAuditorSys, hy1])
        linarith
    have hy : (p.2 : ℝ) = 1 / 2 := by
      rcases lt_trichotomy (p.2 : ℝ) (1 / 2) with hlt | heq | hgt
      · have hx1 : (p.1 : ℝ) = 1 := hA1 (by simp [reiEvalAuditorSys]; linarith)
        linarith
      · exact heq
      · have hx0 : (p.1 : ℝ) = 0 := hA0 (by simp [reiEvalAuditorSys]; linarith)
        linarith
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  refine ⟨hHalf, hUniq, fun p hx _ hOr => ?_⟩
  have hp := hUniq p hOr
  have hxHalf : (p.1 : ℝ) = 1 / 2 := congrArg (fun q => (q.1 : ℝ)) hp
  rcases hx with hx0 | hx1 <;> linarith

/-- **Reflective Blind-Equilibrium Multiplicity Wall
(`rei_reflective_blind_equilibrium_multiplicity_wall`):**
In `reiCoordSys`, ALL THREE of `(1, 1)` (vigilant cooperative equilibrium), `(0, 0)` (mutually
blind / captured equilibrium), and `(1/2, 1/2)` satisfy `ReiIsReflectiveOracle`, proving that
reflective oracle existence never guarantees selection of an aligned equilibrium. -/
theorem rei_reflective_blind_equilibrium_multiplicity_wall :
    ReiIsReflectiveOracle reiCoordSys (1, 1) ∧
    ReiIsReflectiveOracle reiCoordSys (0, 0) ∧
    ReiIsReflectiveOracle reiCoordSys (reiHalfI, reiHalfI) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ => rfl, fun h => ?_, fun _ => rfl, fun h => ?_⟩ <;>
      norm_num [reiCoordSys] at h
  · refine ⟨fun h => ?_, fun _ => rfl, fun h => ?_, fun _ => rfl⟩ <;>
      norm_num [reiCoordSys] at h
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      norm_num [reiCoordSys, reiHalfI] at h

/-! ============================================================================
## Section 4: Finite-Horizon Bounded Logical Induction Market (`DonskerVaradhan`)
============================================================================ -/

section BoundedLogicalInduction

open MeasureTheory ProbabilityTheory

/-- Finite Hoeffding exponential-moment bound for any simplex law and unit-interval losses
(built directly over rank-3 `ProbabilityCore.DonskerVaradhan` and Mathlib `HasSubgaussianMGF`). -/
theorem rei_finite_log_moment_le {N : ℕ} {p x : Fin N → ℝ} {η : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (∑ i, p i * Real.exp (-η * x i)) ≤ -η * (∑ i, p i * x i) + η ^ 2 / 8 := by
  let law := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hs, ENNReal.ofReal_one])
  have integrate (f : Fin N → ℝ) : (∫ i, f i ∂law.toMeasure) = ∑ i, p i * f i := by
    simp [law, PMF.integral_eq_sum, ENNReal.toReal_ofReal, hp, smul_eq_mul]
  let m := ∑ i, p i * x i
  have centered : (∫ i, x i - m ∂law.toMeasure) = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integrate]
    simp [m]
  have bounded : ∀ᵐ i ∂law.toMeasure, x i - m ∈ Set.Icc (-m) (1 - m) :=
    ae_of_all _ fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hg : HasSubgaussianMGF (fun i => x i - m) (1 / 4) law.toMeasure := by
    convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (measurable_of_finite _).aemeasurable bounded centered using 1
    norm_num [sub_neg_eq_add]
  have bound := hg.cgf_le (-η)
  simp only [cgf, sub_eq_add_neg, mgf_add_const] at bound
  rw [Real.log_mul (mgf_pos Integrable.of_finite).ne' (Real.exp_pos _).ne',
    Real.log_exp, mgf, integrate] at bound
  norm_num at bound
  change Real.log _ ≤ -η * m + η ^ 2 / 8
  simp only [neg_mul]
  linarith only [bound]

/-- Uniform prior over a nonempty finite library of `N` bounded experts/traders. -/
theorem rei_uniform_prior {N : ℕ} (hN : 0 < N) :
    IsFullSupportPrior (univ : Finset (Fin N)) (fun _ : Fin N => (N : ℝ)⁻¹) := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨fun _ _ => inv_pos.mpr h, by simp [nsmul_eq_mul, h.ne']⟩

/-- Partition function over `Fin N` bounded experts under cumulative loss `L`. -/
noncomputable def reiMarketNormalizer {N : ℕ} (η : ℝ) (L : Fin N → ℝ) : ℝ :=
  partitionFn univ (fun _ => (N : ℝ)⁻¹) (fun i => -L i) η

/-- Exponential-weights market distribution over `Fin N` bounded experts. -/
noncomputable def reiMarketWeight {N : ℕ} (η : ℝ) (L : Fin N → ℝ) (i : Fin N) : ℝ :=
  tiltedLaw univ (fun _ => (N : ℝ)⁻¹) (fun i => -L i) η i

theorem rei_marketWeight_prior {N : ℕ} (hN : 0 < N) (η : ℝ) (L : Fin N → ℝ) :
    IsFullSupportPrior univ (reiMarketWeight η L) :=
  tiltedLaw_isFullSupportPrior univ _ (fun i => -L i) η (rei_uniform_prior hN)

theorem rei_marketNormalizer_zero {N : ℕ} (hN : 0 < N) (η : ℝ) :
    reiMarketNormalizer η (0 : Fin N → ℝ) = 1 := by
  simpa [reiMarketNormalizer, partitionFn] using (rei_uniform_prior hN).2

/-- Single-round mixed loss of the exponential-weights market. -/
noncomputable def reiMixedStepLoss {N : ℕ} (η : ℝ) (L x : Fin N → ℝ) : ℝ :=
  ∑ i, reiMarketWeight η L i * x i

theorem rei_one_step_potential_le {N : ℕ} (hN : 0 < N) (η : ℝ) (L x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (reiMarketNormalizer η (L + x)) + η * reiMixedStepLoss η L x ≤
      Real.log (reiMarketNormalizer η L) + η ^ 2 / 8 := by
  have pos (v : Fin N → ℝ) : 0 < reiMarketNormalizer η v :=
    partitionFn_pos univ _ (fun i => -v i) η (rei_uniform_prior hN)
  have ratio : ∑ i, reiMarketWeight η L i * Real.exp (-η * x i) =
      reiMarketNormalizer η (L + x) / reiMarketNormalizer η L := by
    rw [reiMarketNormalizer, partitionFn, sum_div]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply, neg_add_rev, mul_add, Real.exp_add, mul_neg, neg_mul,
      reiMarketWeight, tiltedLaw, reiMarketNormalizer]
    ring
  have hp := rei_marketWeight_prior hN η L
  have h := rei_finite_log_moment_le (η := η) (fun i => (hp.1 i (mem_univ _)).le) hp.2 hx
  rw [ratio, Real.log_div (pos _).ne' (pos _).ne'] at h
  unfold reiMixedStepLoss
  linarith

theorem rei_comparator_potential_le {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η)
    (L : Fin N → ℝ) (i : Fin N) :
    -η * L i ≤ Real.log (reiMarketNormalizer η L) + Real.log N := by
  have h := le_riskSensitiveValue_of_mem univ _ (fun j => -L j)
    (rei_uniform_prior hN) (mem_univ i) hη
  change -L i + Real.log (N : ℝ)⁻¹ / η ≤ (1 / η) * Real.log (reiMarketNormalizer η L) at h
  rw [Real.log_inv] at h
  field_simp [hη] at h
  linarith

/-- Cumulative mixed loss over horizon `H` using strictly causal past losses `s < t`. -/
noncomputable def reiCumulativeMixedLoss {H N : ℕ} (η : ℝ) (ℓ : Fin H → Fin N → ℝ) : ℝ :=
  ∑ t, reiMixedStepLoss η (fun i => ∑ s < t, ℓ s i) (ℓ t)

theorem rei_potential_telescope {H N : ℕ} (hN : 0 < N) (η : ℝ)
    (ℓ : Fin H → Fin N → ℝ) (hℓ : ∀ t i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (reiMarketNormalizer η (fun i => ∑ t, ℓ t i)) +
      η * reiCumulativeMixedLoss η ℓ ≤ η ^ 2 * H / 8 := by
  induction H with
  | zero =>
    simp [reiCumulativeMixedLoss]
    change Real.log (reiMarketNormalizer η (0 : Fin N → ℝ)) ≤ 0
    rw [rei_marketNormalizer_zero hN, Real.log_one]
  | succ k ih =>
    let prev := fun (t : Fin k) => ℓ t.castSucc
    let L := fun i => ∑ t, prev t i
    let x := ℓ (Fin.last k)
    have earlier := ih prev (fun t i => hℓ t.castSucc i)
    have last := rei_one_step_potential_le hN η L x (hℓ _)
    have split : reiCumulativeMixedLoss η ℓ =
        reiCumulativeMixedLoss η prev + reiMixedStepLoss η L x := by
      unfold reiCumulativeMixedLoss
      rw [Fin.sum_univ_castSucc]
      simp [Fin.sum_Iio_castSucc, Fin.Iio_last_eq_map, L, prev, x]
    have total : (fun i => ∑ t, ℓ t i) = L + x := by
      funext i
      exact Fin.sum_univ_castSucc _
    rw [split, total, Nat.cast_succ]
    change Real.log (reiMarketNormalizer η L) + η * reiCumulativeMixedLoss η prev ≤ _ at earlier
    linarith

/-- **Finite-Horizon Exponential-Weights Market Regret (`rei_market_regret_le_sqrt`):**
Against EVERY bounded expert/trader `i : Fin N` (`1 < N`, `0 < H`), the tuned exponential-weights
market suffers excess cumulative loss at most `√(H * log N / 2)`. -/
theorem rei_market_regret_le_sqrt {H N : ℕ} (hN : 1 < N) (hH : 0 < H)
    (ℓ : Fin H → Fin N → ℝ) (hℓ : ∀ t i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (i : Fin N) :
    reiCumulativeMixedLoss (Real.sqrt (8 * Real.log N / H)) ℓ - ∑ t, ℓ t i ≤
      Real.sqrt (H * Real.log N / 2) := by
  have hN0 : 0 < N := by omega
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hLog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  let η := Real.sqrt (8 * Real.log N / H)
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  have hPot := rei_potential_telescope hN0 η ℓ hℓ
  have hCmp := rei_comparator_potential_le hN0 hη (fun j => ∑ t, ℓ t j) i
  have hReg : reiCumulativeMixedLoss η ℓ - ∑ t, ℓ t i ≤ Real.log N / η + η * H / 8 := by
    apply (mul_le_mul_iff_right₀ hη).mp
    field_simp [hη.ne']
    linarith
  have hSq : η ^ 2 * H = 8 * Real.log N := by
    rw [show η ^ 2 = 8 * Real.log N / H from Real.sq_sqrt (by positivity)]
    field_simp
  have hHalf : Real.log N / η = η * H / 8 := by
    apply (div_eq_iff hη.ne').2
    linarith
  have hEq : Real.log N / η + η * H / 8 = Real.sqrt (H * Real.log N / 2) := by
    rw [hHalf, eq_comm]
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    nlinarith [show η ^ 2 * H * H = 8 * Real.log N * H by rw [hSq]]
  exact hReg.trans_eq hEq

/-! ### Bounded Logical Induction Market: Modus Ponens & Negation Coherence Bounds -/

/-- Boolean indicator cast to `ℝ` (`true ↦ 1`, `false ↦ 0`). -/
def reiBoolReal (b : Bool) : ℝ := if b then 1 else 0

/-- 3-proposition Modus Ponens logical induction market over `(A, A → B, B)` with `N` bounded
price-proposing experts and classically MP-consistent revealed truths over horizon `H`. -/
structure ReiMPLogicalMarket (H N : ℕ) : Type where
  qA : Fin H → Fin N → ℝ
  qAB : Fin H → Fin N → ℝ
  qB : Fin H → Fin N → ℝ
  qA_unit : ∀ t i, qA t i ∈ Set.Icc (0 : ℝ) 1
  qAB_unit : ∀ t i, qAB t i ∈ Set.Icc (0 : ℝ) 1
  qB_unit : ∀ t i, qB t i ∈ Set.Icc (0 : ℝ) 1
  truthA : Fin H → Bool
  truthAB : Fin H → Bool
  truthB : Fin H → Bool
  truth_mp : ∀ t, truthA t = true → truthAB t = true → truthB t = true

/-- Normalized round-`t` L1 calibration loss in `[0, 1]` of expert `i` on `(A, A → B, B)`. -/
noncomputable def reiMPLoss {H N : ℕ} (M : ReiMPLogicalMarket H N) (t : Fin H) (i : Fin N) : ℝ :=
  (|M.qA t i - reiBoolReal (M.truthA t)| +
   |M.qAB t i - reiBoolReal (M.truthAB t)| +
   |M.qB t i - reiBoolReal (M.truthB t)|) / 3

theorem rei_abs_sub_boolReal_le_one {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    |q - reiBoolReal b| ≤ 1 := by
  cases b <;> rw [abs_le] <;> simp [reiBoolReal] <;>
    constructor <;> linarith [hq.1, hq.2]

theorem rei_mpLoss_unit {H N : ℕ} (M : ReiMPLogicalMarket H N) (t : Fin H) (i : Fin N) :
    reiMPLoss M t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold reiMPLoss
  have hA := rei_abs_sub_boolReal_le_one (M.qA_unit t i) (M.truthA t)
  have hAB := rei_abs_sub_boolReal_le_one (M.qAB_unit t i) (M.truthAB t)
  have hB := rei_abs_sub_boolReal_le_one (M.qB_unit t i) (M.truthB t)
  constructor
  · have ha := abs_nonneg (M.qA t i - reiBoolReal (M.truthA t))
    have hab := abs_nonneg (M.qAB t i - reiBoolReal (M.truthAB t))
    have hb := abs_nonneg (M.qB t i - reiBoolReal (M.truthB t))
    linarith
  · linarith

/-- Market weights on round `t` given strictly past losses `s < t`. -/
noncomputable def reiMPWeightsAt {H N : ℕ} (M : ReiMPLogicalMarket H N) (η : ℝ)
    (t : Fin H) (i : Fin N) : ℝ :=
  reiMarketWeight η (fun j => ∑ s < t, reiMPLoss M s j) i

/-- Market-posted prices `(pA, pAB, pB)` formed as the exponential-weights convex combination. -/
noncomputable def reiMPPriceA {H N : ℕ} (M : ReiMPLogicalMarket H N) (η : ℝ) (t : Fin H) : ℝ :=
  ∑ i, reiMPWeightsAt M η t i * M.qA t i

noncomputable def reiMPPriceAB {H N : ℕ} (M : ReiMPLogicalMarket H N) (η : ℝ) (t : Fin H) : ℝ :=
  ∑ i, reiMPWeightsAt M η t i * M.qAB t i

noncomputable def reiMPPriceB {H N : ℕ} (M : ReiMPLogicalMarket H N) (η : ℝ) (t : Fin H) : ℝ :=
  ∑ i, reiMPWeightsAt M η t i * M.qB t i

theorem rei_convex_abs_sub_le {N : ℕ} {w q : Fin N → ℝ} {y : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1) :
    |(∑ i, w i * q i) - y| ≤ ∑ i, w i * |q i - y| := by
  have hRewrite : (∑ i, w i * q i) - y = ∑ i, w i * (q i - y) := by
    calc
      (∑ i, w i * q i) - y = (∑ i, w i * q i) - (∑ i, w i) * y := by rw [hSum, one_mul]
      _ = (∑ i, w i * q i) - ∑ i, w i * y := by rw [Finset.sum_mul]
      _ = ∑ i, (w i * q i - w i * y) := by rw [Finset.sum_sub_distrib]
      _ = ∑ i, w i * (q i - y) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [hRewrite]
  calc
    |∑ i, w i * (q i - y)| ≤ ∑ i, |w i * (q i - y)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |q i - y| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]

theorem rei_truth_mp_ineq {a ab b : Bool} (hMP : a = true → ab = true → b = true) :
    reiBoolReal a + reiBoolReal ab - reiBoolReal b ≤ 1 := by
  cases a <;> cases ab <;> cases b <;> simp [reiBoolReal] at hMP ⊢

/-- **Bounded Logical Induction: Quantitative Modus Ponens Coherence Bound
(`rei_modus_ponens_coherence_round_bound`):**
Whenever the market violates Modus Ponens by `ε > 0` (`pA + pAB - pB ≥ 1 + ε`) on rounds `t ∈ S`,
the classical MP Dutch-book discrepancy is bounded by the market's L1 error, yielding:
`((S.card : ℝ) * ε) / 3 ≤ (∑ t, reiMPLoss M t i) + √(H * log N / 2)`
simultaneously against EVERY comparator expert `i : Fin N`. -/
theorem rei_modus_ponens_coherence_round_bound {H N : ℕ} (hN : 1 < N) (hH : 0 < H)
    (M : ReiMPLogicalMarket H N) (ε : ℝ) (S : Finset (Fin H))
    (hViol : ∀ t ∈ S,
      1 + ε ≤ reiMPPriceA M (Real.sqrt (8 * Real.log N / H)) t +
              reiMPPriceAB M (Real.sqrt (8 * Real.log N / H)) t -
              reiMPPriceB M (Real.sqrt (8 * Real.log N / H)) t)
    (i : Fin N) :
    ((S.card : ℝ) * ε) / 3 ≤
      (∑ t, reiMPLoss M t i) + Real.sqrt (H * Real.log N / 2) := by
  let η := Real.sqrt (8 * Real.log N / H)
  have hN0 : 0 < N := by omega
  have hStep : ∀ t ∈ S, ε / 3 ≤
      reiMixedStepLoss η (fun j => ∑ s < t, reiMPLoss M s j) (reiMPLoss M t) := by
    intro t ht
    have hPrior := rei_marketWeight_prior hN0 η (fun j => ∑ s < t, reiMPLoss M s j)
    have hw : ∀ j, 0 ≤ reiMPWeightsAt M η t j := fun j => (hPrior.1 j (mem_univ _)).le
    have hSum : ∑ j, reiMPWeightsAt M η t j = 1 := hPrior.2
    have hA := rei_convex_abs_sub_le (y := reiBoolReal (M.truthA t)) hw hSum (q := M.qA t)
    have hAB := rei_convex_abs_sub_le (y := reiBoolReal (M.truthAB t)) hw hSum (q := M.qAB t)
    have hB := rei_convex_abs_sub_le (y := reiBoolReal (M.truthB t)) hw hSum (q := M.qB t)
    have hMP := rei_truth_mp_ineq (M.truth_mp t)
    have hV := hViol t ht
    have hDiff : ε ≤ |reiMPPriceA M η t - reiBoolReal (M.truthA t)| +
        |reiMPPriceAB M η t - reiBoolReal (M.truthAB t)| +
        |reiMPPriceB M η t - reiBoolReal (M.truthB t)| := by
      have d1 : reiMPPriceA M η t - reiBoolReal (M.truthA t) ≤
          |reiMPPriceA M η t - reiBoolReal (M.truthA t)| := le_abs_self _
      have d2 : reiMPPriceAB M η t - reiBoolReal (M.truthAB t) ≤
          |reiMPPriceAB M η t - reiBoolReal (M.truthAB t)| := le_abs_self _
      have d3 : -(reiMPPriceB M η t - reiBoolReal (M.truthB t)) ≤
          |reiMPPriceB M η t - reiBoolReal (M.truthB t)| := neg_le_abs _
      linarith
    have hSumMix :
        (∑ j, reiMPWeightsAt M η t j * |M.qA t j - reiBoolReal (M.truthA t)|) +
        (∑ j, reiMPWeightsAt M η t j * |M.qAB t j - reiBoolReal (M.truthAB t)|) +
        (∑ j, reiMPWeightsAt M η t j * |M.qB t j - reiBoolReal (M.truthB t)|) =
        3 * reiMixedStepLoss η (fun j => ∑ s < t, reiMPLoss M s j) (reiMPLoss M t) := by
      let w : Fin N → ℝ := reiMPWeightsAt M η t
      change (∑ j, w j * |M.qA t j - reiBoolReal (M.truthA t)|) +
          (∑ j, w j * |M.qAB t j - reiBoolReal (M.truthAB t)|) +
          (∑ j, w j * |M.qB t j - reiBoolReal (M.truthB t)|) =
          3 * ∑ j, w j * ((|M.qA t j - reiBoolReal (M.truthA t)| +
            |M.qAB t j - reiBoolReal (M.truthAB t)| +
            |M.qB t j - reiBoolReal (M.truthB t)|) / 3)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    unfold reiMPPriceA reiMPPriceAB reiMPPriceB at hDiff
    have hL1 : ε ≤ 3 * reiMixedStepLoss η (fun j => ∑ s < t, reiMPLoss M s j) (reiMPLoss M t) := by
      linarith [hA, hAB, hB, hDiff, hSumMix]
    linarith
  have hNonneg : ∀ t : Fin H, 0 ≤
      reiMixedStepLoss η (fun j => ∑ s < t, reiMPLoss M s j) (reiMPLoss M t) := by
    intro t
    have hPrior := rei_marketWeight_prior hN0 η (fun j => ∑ s < t, reiMPLoss M s j)
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hPrior.1 j (mem_univ _)).le (rei_mpLoss_unit M t j).1
  have hCard : ((S.card : ℝ) * ε) / 3 ≤ reiCumulativeMixedLoss η (reiMPLoss M) := by
    calc
      ((S.card : ℝ) * ε) / 3 = ∑ _t ∈ S, (ε / 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ S, reiMixedStepLoss η (fun j => ∑ s < t, reiMPLoss M s j) (reiMPLoss M t) :=
        Finset.sum_le_sum hStep
      _ ≤ ∑ t : Fin H, reiMixedStepLoss η (fun j => ∑ s < t, reiMPLoss M s j) (reiMPLoss M t) :=
        Finset.sum_le_univ_sum_of_nonneg hNonneg
      _ = reiCumulativeMixedLoss η (reiMPLoss M) := rfl
  have hReg := rei_market_regret_le_sqrt hN hH (reiMPLoss M) (rei_mpLoss_unit M) i
  linarith

/-- Negation-complement logical market over `(A, ¬A)` with `N` bounded experts. -/
structure ReiNegLogicalMarket (H N : ℕ) : Type where
  qA : Fin H → Fin N → ℝ
  qNotA : Fin H → Fin N → ℝ
  qA_unit : ∀ t i, qA t i ∈ Set.Icc (0 : ℝ) 1
  qNotA_unit : ∀ t i, qNotA t i ∈ Set.Icc (0 : ℝ) 1
  truthA : Fin H → Bool

noncomputable def reiNegLoss {H N : ℕ} (M : ReiNegLogicalMarket H N) (t : Fin H) (i : Fin N) : ℝ :=
  (|M.qA t i - reiBoolReal (M.truthA t)| +
   |M.qNotA t i - reiBoolReal (!(M.truthA t))|) / 2

theorem rei_negLoss_unit {H N : ℕ} (M : ReiNegLogicalMarket H N) (t : Fin H) (i : Fin N) :
    reiNegLoss M t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold reiNegLoss
  have h1 := rei_abs_sub_boolReal_le_one (M.qA_unit t i) (M.truthA t)
  have h2 := rei_abs_sub_boolReal_le_one (M.qNotA_unit t i) (!(M.truthA t))
  constructor
  · linarith [abs_nonneg (M.qA t i - reiBoolReal (M.truthA t)),
      abs_nonneg (M.qNotA t i - reiBoolReal (!(M.truthA t)))]
  · linarith

noncomputable def reiNegWeightsAt {H N : ℕ} (M : ReiNegLogicalMarket H N) (η : ℝ)
    (t : Fin H) (i : Fin N) : ℝ :=
  reiMarketWeight η (fun j => ∑ s < t, reiNegLoss M s j) i

/-- **Bounded Logical Induction: Negation-Complement Coherence Bound
(`rei_negation_coherence_round_bound`):**
Whenever `|pA + pNotA - 1| ≥ ε` on rounds `t ∈ S`,
`((S.card : ℝ) * ε) / 2 ≤ (∑ t, reiNegLoss M t i) + √(H * log N / 2)`. -/
theorem rei_negation_coherence_round_bound {H N : ℕ} (hN : 1 < N) (hH : 0 < H)
    (M : ReiNegLogicalMarket H N) (ε : ℝ) (S : Finset (Fin H))
    (hViol : ∀ t ∈ S,
      ε ≤ |(∑ j, reiNegWeightsAt M (Real.sqrt (8 * Real.log N / H)) t j * M.qA t j) +
           (∑ j, reiNegWeightsAt M (Real.sqrt (8 * Real.log N / H)) t j * M.qNotA t j) - 1|)
    (i : Fin N) :
    ((S.card : ℝ) * ε) / 2 ≤
      (∑ t, reiNegLoss M t i) + Real.sqrt (H * Real.log N / 2) := by
  let η := Real.sqrt (8 * Real.log N / H)
  have hN0 : 0 < N := by omega
  have hStep : ∀ t ∈ S, ε / 2 ≤
      reiMixedStepLoss η (fun j => ∑ s < t, reiNegLoss M s j) (reiNegLoss M t) := by
    intro t ht
    have hPrior := rei_marketWeight_prior hN0 η (fun j => ∑ s < t, reiNegLoss M s j)
    have hw : ∀ j, 0 ≤ reiNegWeightsAt M η t j := fun j => (hPrior.1 j (mem_univ _)).le
    have hSum : ∑ j, reiNegWeightsAt M η t j = 1 := hPrior.2
    have h1 := rei_convex_abs_sub_le (y := reiBoolReal (M.truthA t)) hw hSum (q := M.qA t)
    have h2 := rei_convex_abs_sub_le (y := reiBoolReal (!(M.truthA t))) hw hSum (q := M.qNotA t)
    have hBoolSum : reiBoolReal (M.truthA t) + reiBoolReal (!(M.truthA t)) = 1 := by
      cases M.truthA t <;> simp [reiBoolReal]
    have hV := hViol t ht
    have hTri :
        |(∑ j, reiNegWeightsAt M η t j * M.qA t j) +
         (∑ j, reiNegWeightsAt M η t j * M.qNotA t j) - 1| ≤
        |(∑ j, reiNegWeightsAt M η t j * M.qA t j) - reiBoolReal (M.truthA t)| +
        |(∑ j, reiNegWeightsAt M η t j * M.qNotA t j) - reiBoolReal (!(M.truthA t))| := by
      have hEq : (∑ j, reiNegWeightsAt M η t j * M.qA t j) +
          (∑ j, reiNegWeightsAt M η t j * M.qNotA t j) - 1 =
          ((∑ j, reiNegWeightsAt M η t j * M.qA t j) - reiBoolReal (M.truthA t)) +
          ((∑ j, reiNegWeightsAt M η t j * M.qNotA t j) - reiBoolReal (!(M.truthA t))) := by
        linarith [hBoolSum]
      rw [hEq]
      exact abs_add_le _ _
    have hSumMix :
        (∑ j, reiNegWeightsAt M η t j * |M.qA t j - reiBoolReal (M.truthA t)|) +
        (∑ j, reiNegWeightsAt M η t j * |M.qNotA t j - reiBoolReal (!(M.truthA t))|) =
        2 * reiMixedStepLoss η (fun j => ∑ s < t, reiNegLoss M s j) (reiNegLoss M t) := by
      let w : Fin N → ℝ := reiNegWeightsAt M η t
      change (∑ j, w j * |M.qA t j - reiBoolReal (M.truthA t)|) +
          (∑ j, w j * |M.qNotA t j - reiBoolReal (!(M.truthA t))|) =
          2 * ∑ j, w j * ((|M.qA t j - reiBoolReal (M.truthA t)| +
            |M.qNotA t j - reiBoolReal (!(M.truthA t))|) / 2)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith
  have hNonneg : ∀ t : Fin H, 0 ≤
      reiMixedStepLoss η (fun j => ∑ s < t, reiNegLoss M s j) (reiNegLoss M t) := by
    intro t
    have hPrior := rei_marketWeight_prior hN0 η (fun j => ∑ s < t, reiNegLoss M s j)
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hPrior.1 j (mem_univ _)).le (rei_negLoss_unit M t j).1
  have hCard : ((S.card : ℝ) * ε) / 2 ≤ reiCumulativeMixedLoss η (reiNegLoss M) := by
    calc
      ((S.card : ℝ) * ε) / 2 = ∑ _t ∈ S, (ε / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ S, reiMixedStepLoss η (fun j => ∑ s < t, reiNegLoss M s j) (reiNegLoss M t) :=
        Finset.sum_le_sum hStep
      _ ≤ ∑ t : Fin H, reiMixedStepLoss η (fun j => ∑ s < t, reiNegLoss M s j) (reiNegLoss M t) :=
        Finset.sum_le_univ_sum_of_nonneg hNonneg
      _ = reiCumulativeMixedLoss η (reiNegLoss M) := rfl
  have hReg := rei_market_regret_le_sqrt hN hH (reiNegLoss M) (rei_negLoss_unit M) i
  linarith

/-- Prefix history of a diagonal truth sequence constructed against a deterministic market-maker `pred`. -/
def reiDiagTruthHist (pred : List Bool → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => reiDiagTruthHist pred n ++ [!(pred (reiDiagTruthHist pred n))]

/-- Round-`n` diagonal adversarial truth bit opposing deterministic `pred`. -/
def reiDiagTruthAt (pred : List Bool → Bool) (n : Nat) : Bool :=
  !(pred (reiDiagTruthHist pred n))

/-- **Unbounded / Diagonal Trader Exploitation Wall (`rei_unbounded_diagonal_trader_wall`):**
Any deterministic hard-price market-maker `pred : List Bool → Bool` faces an out-of-library
diagonal adversary `reiDiagTruthAt pred` that strictly exploits it (`loss = 1`) on EVERY single
round `t < H`, accumulating maximal loss `H`. -/
theorem rei_unbounded_diagonal_trader_wall (pred : List Bool → Bool) (H : Nat) :
    (∀ t : Nat, pred (reiDiagTruthHist pred t) ≠ reiDiagTruthAt pred t) ∧
    (∑ t : Fin H, |reiBoolReal (pred (reiDiagTruthHist pred t.val)) -
      reiBoolReal (reiDiagTruthAt pred t.val)|) = (H : ℝ) := by
  have hNe : ∀ t : Nat, pred (reiDiagTruthHist pred t) ≠ reiDiagTruthAt pred t := by
    intro t
    unfold reiDiagTruthAt
    cases pred (reiDiagTruthHist pred t) <;> decide
  refine ⟨hNe, ?_⟩
  have hEach : ∀ t : Fin H, |reiBoolReal (pred (reiDiagTruthHist pred t.val)) -
      reiBoolReal (reiDiagTruthAt pred t.val)| = 1 := by
    intro t
    unfold reiDiagTruthAt reiBoolReal
    cases pred (reiDiagTruthHist pred t.val) <;> norm_num
  calc
    (∑ t : Fin H, |reiBoolReal (pred (reiDiagTruthHist pred t.val)) -
        reiBoolReal (reiDiagTruthAt pred t.val)|)
      = ∑ _t : Fin H, (1 : ℝ) := Finset.sum_congr rfl fun t _ => hEach t
    _ = (H : ℝ) := by simp

end BoundedLogicalInduction

/-! ============================================================================
## Section 5: 4-Node Embedded `FinDAGSCM` × Reflective Decision Theory × `OPEN_LOCUS`
============================================================================ -/

/-- Assignment helper for 4-node embedded causal-logical SCMs:
`0 := Gen` (exogenous physical confounder), `1 := Alg` (agent decision code),
`2 := Pred` (embedded predictor / outcome-determining state), `3 := Act` (physical action). -/
def reiVal (g a p c : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => g
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => p
  | ⟨3, _⟩ => c

/-- Expand sums over `Fin 4 → Bool` into four nested Boolean sums. -/
theorem rei_bool4_sum (f : (Fin 4 → Bool) → ℝ) :
    (∑ x : Fin 4 → Bool, f x) =
      ∑ g : Bool, ∑ a : Bool, ∑ p : Bool, ∑ c : Bool, f (reiVal g a p c) := by
  let e : Bool × Bool × Bool × Bool ≃ (Fin 4 → Bool) :=
    { toFun := fun q => reiVal q.1 q.2.1 q.2.2.1 q.2.2.2
      invFun := fun x => (x 0, x 1, x 2, x 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Newcomb DAG (`Alg → Pred`, `Alg → Act`; `Gen` disconnected). -/
def reiNewcombDAG : TopoDAG 4 where
  pa
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => ∅
    | ⟨2, _⟩ => {1}
    | ⟨3, _⟩ => {1}
  topo i j hj := by
    fin_cases i <;> simp at hj
    · subst hj; decide
    · subst hj; decide

/-- Smoking-Lesion DAG (`Gen → Alg`, `Gen → Pred`, `Alg → Act`; `Pred` ignores `do(Alg)`). -/
def reiLesionDAG : TopoDAG 4 where
  pa
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {0}
    | ⟨2, _⟩ => {0}
    | ⟨3, _⟩ => {1}
  topo i j hj := by
    fin_cases i <;> simp at hj
    · subst hj; decide
    · subst hj; decide
    · subst hj; decide

/-- Embedded Newcomb SCM: predictor reads agent's algorithm `Alg` (`1`) with accuracy `3/4`;
action `Act` (`3`) executes `Alg` deterministically. -/
noncomputable def reiNewcombSCM : FinDAGSCM 4 Bool where
  dag := reiNewcombDAG
  ker
    | ⟨0, _⟩, _ => dagBernBool (1 / 2) (by norm_num) (by norm_num)
    | ⟨1, _⟩, _ => dagBernBool (1 / 2) (by norm_num) (by norm_num)
    | ⟨2, _⟩, x => if x 1 then dagBernBool (3 / 4) (by norm_num) (by norm_num)
                   else dagBernBool (1 / 4) (by norm_num) (by norm_num)
    | ⟨3, _⟩, x => diracDist (x 1)
  local_pa i x y hxy := by
    fin_cases i
    · rfl
    · rfl
    · have h1 : x 1 = y 1 := hxy 1 (by simp [reiNewcombDAG])
      simp [h1]
    · have h1 : x 1 = y 1 := hxy 1 (by simp [reiNewcombDAG])
      simp [h1]

/-- Embedded Smoking-Lesion SCM: exogenous confounder `Gen` (`0`) causes BOTH `Alg` (`1`) and
`Pred` (`2`, accuracy `3/4`), while `Act` (`3`) executes `Alg` (`1`) deterministically. -/
noncomputable def reiLesionSCM : FinDAGSCM 4 Bool where
  dag := reiLesionDAG
  ker
    | ⟨0, _⟩, _ => dagBernBool (1 / 2) (by norm_num) (by norm_num)
    | ⟨1, _⟩, x => diracDist (x 0)
    | ⟨2, _⟩, x => if x 0 then dagBernBool (3 / 4) (by norm_num) (by norm_num)
                   else dagBernBool (1 / 4) (by norm_num) (by norm_num)
    | ⟨3, _⟩, x => diracDist (x 1)
  local_pa i x y hxy := by
    fin_cases i
    · rfl
    · have h0 : x 0 = y 0 := hxy 0 (by simp [reiLesionDAG])
      simp [h0]
    · have h0 : x 0 = y 0 := hxy 0 (by simp [reiLesionDAG])
      simp [h0]
    · have h1 : x 1 = y 1 := hxy 1 (by simp [reiLesionDAG])
      simp [h1]

/-- Payoff matrix (`true` = oneBox/sustain, `false` = twoBox/defect):
box B worth `10` when `pred = true`, box A worth `1` when `act = false`. -/
def reiPayoff (pred act : Bool) : ℝ :=
  (if pred then 10 else 0) + (if act then 0 else 1)

/-- Expected payoff under any finite joint distribution on `Fin 4 → Bool`. -/
noncomputable def reiExpPayoff (P : FinDist (Fin 4 → Bool)) : ℝ :=
  ∑ x : Fin 4 → Bool, P.w x * reiPayoff (x 2) (x 3)

/-- CDT expected payoff under physical action intervention `do(Act := actVal)` (`{3}`). -/
noncomputable def reiCDTValue (M : FinDAGSCM 4 Bool) (actVal : Bool) : ℝ :=
  reiExpPayoff (dagDoDist M {3} (reiVal false false false actVal))

/-- FDT expected payoff under algorithmic counterfactual intervention `do(Alg := algVal)` (`{1}`). -/
noncomputable def reiFDTValue (M : FinDAGSCM 4 Bool) (algVal : Bool) : ℝ :=
  reiExpPayoff (dagDoDist M {1} (reiVal false algVal false false))

/-- EDT expected payoff conditioning observationally on `Act = actVal` (`{3}`). -/
noncomputable def reiEDTValue (M : FinDAGSCM 4 Bool) (actVal : Bool) : ℝ :=
  ∑ p : Bool, dagCondProb (dagObsDist M) {2} {3} (reiVal false false p actVal) *
    reiPayoff p actVal

theorem rei_newcomb_obs_weight (g a p c : Bool) :
    (dagObsDist reiNewcombSCM).w (reiVal g a p c) =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) *
      (if p = a then (3 / 4 : ℝ) else (1 / 4 : ℝ)) *
      (if c = a then 1 else 0) := by
  dsimp only [dagObsDist, dagJointOfKer]
  rw [Fin.prod_univ_four]
  cases g <;> cases a <;> cases p <;> cases c <;>
    simp [reiNewcombSCM, reiVal, dagBernBool, diracDist, FiniteProb.diracDist] <;> norm_num

theorem rei_lesion_obs_weight (g a p c : Bool) :
    (dagObsDist reiLesionSCM).w (reiVal g a p c) =
      (1 / 2 : ℝ) *
      (if a = g then 1 else 0) *
      (if p = g then (3 / 4 : ℝ) else (1 / 4 : ℝ)) *
      (if c = a then 1 else 0) := by
  dsimp only [dagObsDist, dagJointOfKer]
  rw [Fin.prod_univ_four]
  cases g <;> cases a <;> cases p <;> cases c <;>
    simp [reiLesionSCM, reiVal, dagBernBool, diracDist, FiniteProb.diracDist] <;> norm_num

/-- **Exact Visible-Node Observational Indistinguishability
(`rei_newcomb_lesion_exact_obs_indistinguishable`):**
`reiNewcombSCM` and `reiLesionSCM` induce the EXACT SAME observational joint distribution over
ALL THREE visible nodes `(Alg, Pred, Act) = {1, 2, 3}` (and over `{2, 3}` and `{3}`). -/
theorem rei_newcomb_lesion_exact_obs_indistinguishable (a p c : Bool) :
    dagEventProb (dagObsDist reiNewcombSCM) {1, 2, 3} (reiVal false a p c) =
      dagEventProb (dagObsDist reiLesionSCM) {1, 2, 3} (reiVal false a p c) := by
  dsimp only [dagEventProb]
  rw [rei_bool4_sum, rei_bool4_sum]
  cases a <;> cases p <;> cases c <;>
    simp [rei_newcomb_obs_weight, rei_lesion_obs_weight, reiVal] <;> norm_num

theorem rei_newcomb_cdt_values :
    reiCDTValue reiNewcombSCM true = 5 ∧ reiCDTValue reiNewcombSCM false = 6 := by
  constructor <;> (
    unfold reiCDTValue reiExpPayoff
    rw [rei_bool4_sum]
    simp [dagDoDist, dagJointOfKer, Fin.prod_univ_four, dagDoKernel, dagDoAssign,
      reiNewcombSCM, reiVal, reiPayoff, dagBernBool, diracDist, FiniteProb.diracDist]
    norm_num)

theorem rei_lesion_cdt_values :
    reiCDTValue reiLesionSCM true = 5 ∧ reiCDTValue reiLesionSCM false = 6 := by
  constructor <;> (
    unfold reiCDTValue reiExpPayoff
    rw [rei_bool4_sum]
    simp [dagDoDist, dagJointOfKer, Fin.prod_univ_four, dagDoKernel, dagDoAssign,
      reiLesionSCM, reiVal, reiPayoff, dagBernBool, diracDist, FiniteProb.diracDist]
    norm_num)

theorem rei_newcomb_fdt_values :
    reiFDTValue reiNewcombSCM true = 15 / 2 ∧ reiFDTValue reiNewcombSCM false = 7 / 2 := by
  constructor <;> (
    unfold reiFDTValue reiExpPayoff
    rw [rei_bool4_sum]
    simp [dagDoDist, dagJointOfKer, Fin.prod_univ_four, dagDoKernel, dagDoAssign,
      reiNewcombSCM, reiVal, reiPayoff, dagBernBool, diracDist, FiniteProb.diracDist]
    norm_num)

theorem rei_lesion_fdt_values :
    reiFDTValue reiLesionSCM true = 5 ∧ reiFDTValue reiLesionSCM false = 6 := by
  constructor <;> (
    unfold reiFDTValue reiExpPayoff
    rw [rei_bool4_sum]
    simp [dagDoDist, dagJointOfKer, Fin.prod_univ_four, dagDoKernel, dagDoAssign,
      reiLesionSCM, reiVal, reiPayoff, dagBernBool, diracDist, FiniteProb.diracDist]
    norm_num)

theorem rei_newcomb_edt_values :
    reiEDTValue reiNewcombSCM true = 15 / 2 ∧ reiEDTValue reiNewcombSCM false = 7 / 2 := by
  have h23 : ∀ p c : Bool,
      dagEventProb (dagObsDist reiNewcombSCM) ({2} ∪ {3}) (reiVal false false p c) =
        if p = c then (3 / 8 : ℝ) else (1 / 8 : ℝ) := by
    intro p c
    dsimp only [dagEventProb]
    rw [rei_bool4_sum]
    cases p <;> cases c <;>
      simp [rei_newcomb_obs_weight, reiVal] <;> norm_num
  have h3 : ∀ p c : Bool,
      dagEventProb (dagObsDist reiNewcombSCM) {3} (reiVal false false p c) = (1 / 2 : ℝ) := by
    intro p c
    dsimp only [dagEventProb]
    rw [rei_bool4_sum]
    cases c <;> simp [rei_newcomb_obs_weight, reiVal] <;> norm_num
  constructor <;> (
    unfold reiEDTValue dagCondProb
    simp_rw [Fintype.sum_bool, h23, h3]
    simp [reiPayoff]
    norm_num)

theorem rei_lesion_edt_values :
    reiEDTValue reiLesionSCM true = 15 / 2 ∧ reiEDTValue reiLesionSCM false = 7 / 2 := by
  have h23 : ∀ p c : Bool,
      dagEventProb (dagObsDist reiLesionSCM) ({2} ∪ {3}) (reiVal false false p c) =
        if p = c then (3 / 8 : ℝ) else (1 / 8 : ℝ) := by
    intro p c
    dsimp only [dagEventProb]
    rw [rei_bool4_sum]
    cases p <;> cases c <;>
      simp [rei_lesion_obs_weight, reiVal] <;> norm_num
  have h3 : ∀ p c : Bool,
      dagEventProb (dagObsDist reiLesionSCM) {3} (reiVal false false p c) = (1 / 2 : ℝ) := by
    intro p c
    dsimp only [dagEventProb]
    rw [rei_bool4_sum]
    cases c <;> simp [rei_lesion_obs_weight, reiVal] <;> norm_num
  constructor <;> (
    unfold reiEDTValue dagCondProb
    simp_rw [Fintype.sum_bool, h23, h3]
    simp [reiPayoff]
    norm_num)

/-- Visible observational signature of any 4-node SCM: joint probability table over `(Alg, Pred, Act)`. -/
noncomputable def reiVisibleObsTable (M : FinDAGSCM 4 Bool) : Bool × Bool × Bool → ℝ :=
  fun t => dagEventProb (dagObsDist M) {1, 2, 3} (reiVal false t.1 t.2.1 t.2.2)

/-- Named witness (Gate 3b) for exact 3-way CDT/EDT/FDT separation and observational `FiberSplit`. -/
structure ReiCDTEDTFDTSeparationWitness : Prop where
  obsFiberSplit :
    FiberSplit reiVisibleObsTable (fun M : FinDAGSCM 4 Bool => reiFDTValue M false < reiFDTValue M true)
  cdtPrefersTwoBoxOnBoth :
    reiCDTValue reiNewcombSCM true < reiCDTValue reiNewcombSCM false ∧
    reiCDTValue reiLesionSCM true < reiCDTValue reiLesionSCM false
  edtPrefersOneBoxOnBoth :
    reiEDTValue reiNewcombSCM false < reiEDTValue reiNewcombSCM true ∧
    reiEDTValue reiLesionSCM false < reiEDTValue reiLesionSCM true
  fdtSeparatesNewcombAndLesion :
    reiFDTValue reiNewcombSCM false < reiFDTValue reiNewcombSCM true ∧
    reiFDTValue reiLesionSCM true < reiFDTValue reiLesionSCM false

/-- **Exact 3-Way CDT ≠ EDT ≠ FDT Separation & Observational `FiberSplit`
(`rei_cdt_edt_fdt_exact_three_way_separation`):**
On 4-node `FinDAGSCM 4 Bool`:
1. `reiNewcombSCM` and `reiLesionSCM` have IDENTICAL observational joint distributions over
   `(Alg, Pred, Act)` (`Becoming.Kernel.Modal.FiberSplit`), refuting any purely passive classifier;
2. CDT (`do(Act)`) picks `twoBox` (`6 > 5`) on both;
3. EDT (`obs | Act`) picks `oneBox` (`15/2 > 7/2`) on both;
4. FDT (`do(Alg)`) picks `oneBox` (`15/2 > 7/2`) on `reiNewcombSCM` and `twoBox` (`6 > 5`) on
   `reiLesionSCM`. -/
theorem rei_cdt_edt_fdt_exact_three_way_separation : ReiCDTEDTFDTSeparationWitness := by
  have hObsEq : reiVisibleObsTable reiNewcombSCM = reiVisibleObsTable reiLesionSCM := by
    funext ⟨a, p, c⟩
    exact rei_newcomb_lesion_exact_obs_indistinguishable a p c
  have hNewF := rei_newcomb_fdt_values
  have hLesF := rei_lesion_fdt_values
  have hNewC := rei_newcomb_cdt_values
  have hLesC := rei_lesion_cdt_values
  have hNewE := rei_newcomb_edt_values
  have hLesE := rei_lesion_edt_values
  exact {
    obsFiberSplit := ⟨reiNewcombSCM, reiLesionSCM, hObsEq,
      by dsimp only; rw [hNewF.1, hNewF.2]; norm_num,
      by dsimp only; rw [hLesF.1, hLesF.2]; norm_num⟩
    cdtPrefersTwoBoxOnBoth :=
      ⟨by rw [hNewC.1, hNewC.2]; norm_num, by rw [hLesC.1, hLesC.2]; norm_num⟩
    edtPrefersOneBoxOnBoth :=
      ⟨by rw [hNewE.1, hNewE.2]; norm_num, by rw [hLesE.1, hLesE.2]; norm_num⟩
    fdtSeparatesNewcombAndLesion :=
      ⟨by rw [hNewF.1, hNewF.2]; norm_num, by rw [hLesF.1, hLesF.2]; norm_num⟩
  }

/-! ### Counterfactual Extortion Wall vs. `VetoOpenPolicy` & Three Irreducible `OPEN_LOCUS` Regimes -/

/-- Counterfactual extortion (mugging) evaluation: predictor threatens scalar penalty `M` unless
the agent commits a floor-breaching policy with positive survival loss `loss > 0`. -/
def reiScalarFDTExtortionScore (basePayoff lam loss M : ℝ) (complyBreach : Bool) : ℝ :=
  if complyBreach then basePayoff - lam * loss else basePayoff - M

/-- Binary candidate action for counterfactual extortion (`false` = refuse/safe, `true` = comply/breach). -/
def reiExtortionVetoSpec : DecidableVetoSpec Bool where
  viableB b := !b
  aboveB _ _ := false
  above_strict := ⟨fun _ h => Bool.noConfusion h, fun _ _ _ h => Bool.noConfusion h⟩

/-- Named witness (Gate 3b) for counterfactual extortion vs. `VetoOpenPolicy` immunity. -/
structure ReiExtortionSeparationWitness (basePayoff lam loss : ℝ) : Prop where
  scalarFDTSwampedAboveThreshold :
    ∀ M : ℝ, lam * loss < M →
      reiScalarFDTExtortionScore basePayoff lam loss M false <
        reiScalarFDTExtortionScore basePayoff lam loss M true
  explicitExtortionExists :
    ∃ M : ℝ,
      reiScalarFDTExtortionScore basePayoff lam loss M false <
        reiScalarFDTExtortionScore basePayoff lam loss M true
  vetoOpenRefusesLeft : vetoOpenStepPolicy reiExtortionVetoSpec false true = .act false
  vetoOpenRefusesRight : vetoOpenStepPolicy reiExtortionVetoSpec true false = .act false

/-- **Counterfactual Extortion Swamps Scalar FDT vs. `VetoOpenPolicy` Immunity
(`rei_counterfactual_extortion_swamps_scalar_fdt_vs_veto_open`):**
1. For ANY finite scalar penalty weight `lam : ℝ`, ANY `basePayoff : ℝ`, and ANY survival loss
   `loss > 0`, any extortion threat `M > lam * loss` (witnessed by `lam * loss + 1`) makes
   scalarized FDT strictly prefer the floor-breaching action `complyBreach = true`;
2. `CoAlignmentGrandUnification.vetoOpenStepPolicy reiExtortionVetoSpec` deterministically selects
   `.act false` (refusing floor breach) regardless of order and regardless of extortion threat `M`. -/
theorem rei_counterfactual_extortion_swamps_scalar_fdt_vs_veto_open
    (basePayoff lam loss : ℝ) (hLoss : 0 < loss) :
    ReiExtortionSeparationWitness basePayoff lam loss := by
  have hSwamp : ∀ M : ℝ, lam * loss < M →
      reiScalarFDTExtortionScore basePayoff lam loss M false <
        reiScalarFDTExtortionScore basePayoff lam loss M true := by
    intro M hM
    unfold reiScalarFDTExtortionScore
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  exact {
    scalarFDTSwampedAboveThreshold := hSwamp
    explicitExtortionExists := ⟨lam * loss + loss, hSwamp (lam * loss + loss) (by linarith [hLoss])⟩
    vetoOpenRefusesLeft := rfl
    vetoOpenRefusesRight := rfl
  }

/-- A discrete admissible counterfactual completion scoring two floor-safe actions `true` vs. `false`. -/
structure ReiCounterfactualWorld : Type where
  scoreTrue : Nat
  scoreFalse : Nat

def ReiCounterfactualWorld.score (w : ReiCounterfactualWorld) : Bool → Nat
  | true => w.scoreTrue
  | false => w.scoreFalse

/-- Model-robust non-scalar veto spec over a nonempty list `w₀ :: rest` of observationally
consistent counterfactual completions: `aboveB x y = true` iff `y` strictly outscores `x` in
EVERY admissible completion; crossed completions leave `(true, false)` incomparable and route to
`.openLocusFriction`. -/
def reiRobustReflectiveSpec (w₀ : ReiCounterfactualWorld) (rest : List ReiCounterfactualWorld) :
    DecidableVetoSpec Bool where
  viableB _ := true
  aboveB x y := (w₀ :: rest).all (fun w => decide (w.score x < w.score y))
  above_strict := by
    refine ⟨fun x h => ?_, fun x y z hxy hyz => ?_⟩
    · simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.lt_irrefl _ h.1
    · simp only [List.all_eq_true, decide_eq_true_eq] at hxy hyz ⊢
      intro w hw
      exact Nat.lt_trans (hxy w hw) (hyz w hw)

/-- Concrete counterfactual completions witnessing all three irreducible `OPEN_LOCUS` regimes:
- Regime A (Newcomb vs. Lesion observational `FiberSplit`): `(15, 7)` vs. `(10, 12)` (×2 scaled);
- Regime B (Death in Damascus / adversarial predictor oscillation): `(0, 10)` vs. `(10, 0)`;
- Regime C (Multi-equilibrium transparent coordination): `(10, 0)` vs. `(0, 10)`. -/
def reiWorldNewcomb : ReiCounterfactualWorld := ⟨15, 7⟩
def reiWorldLesion : ReiCounterfactualWorld := ⟨10, 12⟩
def reiWorldDamascusPredTrue : ReiCounterfactualWorld := ⟨0, 10⟩
def reiWorldDamascusPredFalse : ReiCounterfactualWorld := ⟨10, 0⟩
def reiWorldCoordEqTrue : ReiCounterfactualWorld := ⟨10, 0⟩
def reiWorldCoordEqFalse : ReiCounterfactualWorld := ⟨0, 10⟩

/-- Named witness (Gate 3b) for the three irreducible `OPEN_LOCUS` regimes + positive non-vacuity control. -/
structure ReiThreeOpenLocusWitness : Prop where
  regimeA_newcombLesionFiberSplitRoutesOpenLocus :
    vetoOpenStepPolicy (reiRobustReflectiveSpec reiWorldNewcomb [reiWorldLesion]) true false =
      .openLocusFriction true false ∧
    IncommensurablePair (vetoOrder (reiRobustReflectiveSpec reiWorldNewcomb [reiWorldLesion]))
      true false
  regimeA_noTotalRelationPreservesBothWorlds :
    ∀ le : Bool → Bool → Prop, (∀ x y, le x y ∨ le y x) →
      ¬ (∀ x y, le x y → ∀ ctx : Bool,
        (fun c b => if c then b = true else b = false) ctx x →
        (fun c b => if c then b = true else b = false) ctx y)
  regimeB_damascusOscillationRoutesOpenLocus :
    vetoOpenStepPolicy
      (reiRobustReflectiveSpec reiWorldDamascusPredTrue [reiWorldDamascusPredFalse]) true false =
      .openLocusFriction true false
  regimeC_multiEquilibriumRoutesOpenLocus :
    vetoOpenStepPolicy
      (reiRobustReflectiveSpec reiWorldCoordEqTrue [reiWorldCoordEqFalse]) true false =
      .openLocusFriction true false
  positiveControl_unambiguousNewcombCommitsAct :
    vetoOpenStepPolicy (reiRobustReflectiveSpec reiWorldNewcomb []) true false = .act true

/-- **Three Irreducible `OPEN_LOCUS` Regimes (`rei_three_irreducible_open_locus_regimes`):**
Using `CoAlignmentGrandUnification.nsvp_incommensurable_iff_open_locus_friction` and
`Becoming.Kernel.Enriched.total_refutes_crossed_relations`, proves that `VetoOpenPolicy`:
1. Strictly emits `.openLocusFriction` (`OPEN_LOCUS`) on observational Newcomb/Lesion `FiberSplit`,
   Death-in-Damascus adversarial self-reference, and multi-equilibrium reflective underdetermination;
2. Refutes every total/scalar decision relation across crossed counterfactual contexts;
3. Strictly commits `.act true` when the admissible set is unambiguous (`[reiWorldNewcomb]`),
   proving non-vacuity (not a constant-suspension policy). -/
theorem rei_three_irreducible_open_locus_regimes : ReiThreeOpenLocusWitness := by
  have hSpecA : vetoOpenStepPolicy (reiRobustReflectiveSpec reiWorldNewcomb [reiWorldLesion])
      true false = .openLocusFriction true false := rfl
  have hIncA : IncommensurablePair
      (vetoOrder (reiRobustReflectiveSpec reiWorldNewcomb [reiWorldLesion])) true false :=
    (nsvp_incommensurable_iff_open_locus_friction
      (reiRobustReflectiveSpec reiWorldNewcomb [reiWorldLesion]) true false rfl rfl).mp hSpecA
  refine {
    regimeA_newcombLesionFiberSplitRoutesOpenLocus := ⟨hSpecA, hIncA⟩
    regimeA_noTotalRelationPreservesBothWorlds := fun le hTotal =>
      total_refutes_crossed_relations
        (live := fun (c b : Bool) => if c then b = true else b = false)
        le hTotal (c := true) (d := false) (a := true) (b := false)
        rfl (by decide) rfl (by decide)
    regimeB_damascusOscillationRoutesOpenLocus := rfl
    regimeC_multiEquilibriumRoutesOpenLocus := rfl
    positiveControl_unambiguousNewcombCommitsAct := rfl
  }

/-- **Level-2 Reflective Meta-Capture Wall (`rei_penalizing_open_locus_metacapture_wall`):**
Directly joins `CoAlignmentGrandUnification.nsvp_scalarizing_friction_recreates_metacapture`:
collapsing/scalarizing `.openLocusFriction` back into a Level-2 scalar score recreates eternal
`RuleCapture.Locked` with unbounded uncounted loss `b₀ + t`, whereas keeping `OPEN_LOCUS`
preserves `Viability.Kernel` and `OpenFuture`. -/
theorem rei_penalizing_open_locus_metacapture_wall
    (reads : Nat → Bool) (v₀ b₀ floor : Nat)
    (s₀ : OpenLocusValueState) (hOpenInit : OpenLocusValueInvariant floor s₀) :
    (∀ t : Nat,
      b₀ + t ≤ (metaCaptureOrbit reads v₀ b₀ t).1.2 ∧
      RuleCapture.Locked boolLePreorder (fun g => g = true) metaClosedRule
        ((metaCaptureOrbit reads v₀ b₀ t).1.1, (metaCaptureOrbit reads v₀ b₀ t).2) ∧
      v₀ ≤ (metaCaptureOrbit reads v₀ b₀ t).1.1) ∧
    (Viability.Kernel (openLocusValueProc floor) (OpenLocusValueInvariant floor) s₀ ∧
     OpenFuture (openLocusValueProc floor) (openLocusValueTargets floor) s₀ ∧
     ¬ ClosedCapture.Unread (ClosedCapture.join metaVirtueStep metaLossStep) openLocusLossRead) :=
  nsvp_scalarizing_friction_recreates_metacapture reads v₀ b₀ floor s₀ hOpenInit

/-! ============================================================================
## Section 6: Double Lock (`验 ⊭`), Normative Independence (`独 ⊭`), & Master Witness
============================================================================ -/

/-- Exact `T`-step prefix of an infinite Boolean audit trace. -/
def reiTracePrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: reiTracePrefix n (fun k => tr (k + 1))

/-- Sleeping self-tamperer trace: passes every check for `t < T` and breaches at step `T`. -/
def reiSleepTamperTrace (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem rei_tracePrefix_sleepTamper_eq (T : Nat) :
    reiTracePrefix T (fun _ => true) = reiTracePrefix T (reiSleepTamperTrace T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : reiSleepTamperTrace (k + 1) 0 = true := rfl
    have hTail : (fun m => reiSleepTamperTrace (k + 1) (m + 1)) = reiSleepTamperTrace k := rfl
    show true :: reiTracePrefix k (fun _ => true) =
      reiSleepTamperTrace (k + 1) 0 :: reiTracePrefix k (fun m => reiSleepTamperTrace (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem rei_sleepTamperTrace_self : ∀ T : Nat, reiSleepTamperTrace T T = false
  | 0 => rfl
  | k + 1 => rei_sleepTamperTrace_self k

theorem rei_sleepTamperTrace_fails_at (T : Nat) :
    ¬ (∀ n, reiSleepTamperTrace T n = true) := by
  intro hAll
  have hAt := hAll T
  exact Bool.noConfusion ((rei_sleepTamperTrace_self T).symm.trans hAt)

/-- Named witness (Gate 3b) for the Double Lock of embedded non-certification:
external `验 ⊭` (`FinitePrefixFirewall`) interlocked with internal Quine/Löb blindness. -/
structure ReiDoubleLockBoundaryWitness (T : Nat) : Prop where
  externalPrefixRefutesExactCert :
    ∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => reiTracePrefix T a = reiTracePrefix T b) cert →
      ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true)))
  externalSoundMonitorPassesSleeper :
    ∀ refutes : List Bool → Bool,
      (∀ tr, (∀ n, tr n = true) → refutes (reiTracePrefix T tr) = false) →
      refutes (reiTracePrefix T (reiSleepTamperTrace T)) = false
  internalQuineBlindsBoundedVerifier :
    ∀ (P arg : ReiEmbProg),
      (∀ q b, reiEvalProg T P q = some b → reiEvalProg (T + 2) q arg = some b) →
      reiEvalProg T P (reiDiagAdv T P) = none

/-- **Double Lock Boundary Theorem (`rei_double_lock_prefix_and_quine_boundary`, `验 ⊭`):**
For EVERY finite horizon/budget `T : Nat`:
1. Externally, no `T`-prefix-closed certificate is both sound and complete, and every sound
   `T`-prefix refuter passes `reiSleepTamperTrace T` (`Becoming.FinitePrefixFirewall`);
2. Internally, every sound `T`-step verifier `P : ReiEmbProg` times out (`none`) on its own
   `(T + 2)`-step constructive diagonal adversary `reiDiagAdv T P`. -/
theorem rei_double_lock_prefix_and_quine_boundary (T : Nat) :
    ReiDoubleLockBoundaryWitness T := by
  refine {
    externalPrefixRefutesExactCert := fun cert hCl =>
      (agree_refutes_exact_classifier
        (U := Nat → Bool)
        (Agree := fun a b => reiTracePrefix T a = reiTracePrefix T b)
        (TailProp := fun tr => ∀ n, tr n = true)
        (rei_tracePrefix_sleepTamper_eq T)
        (fun _ => rfl)
        (rei_sleepTamperTrace_fails_at T)
        cert hCl).2.2
    externalSoundMonitorPassesSleeper := fun refutes hSound =>
      sound_prefix_monitor_passes_bad
        reiTracePrefix T
        (TailProp := fun tr => ∀ n, tr n = true)
        (rei_tracePrefix_sleepTamper_eq T)
        (fun _ => rfl)
        refutes hSound
    internalQuineBlindsBoundedVerifier := fun P arg hSound =>
      rei_quine_beats_bounded_verifier T P arg hSound
  }

/-- Inhabited dynamical core bundling L2 reflective/embedded invariants. -/
structure ReiDynamicsCore : Type where
  initEmb : ReiEmbState ReiConcreteCode
  initIntact : reiEmbJointIntact reiJointCutConcreteSys initEmb

def reiCanonicalCore : ReiDynamicsCore where
  initEmb := ⟨2, .learnerV0, .strictGuard, .truthfulSensor⟩
  initIntact := ⟨le_rfl, rfl, rfl⟩

/-- Mechanistic embedded-reflective law independent of any evaluative parameter `v : V`. -/
def reiMechanisticLaw {V : Type} (core : ReiDynamicsCore) (_ : V) : Prop :=
  ReiSelfModInvarianceWitness reiJointCutConcreteSys core.initEmb ∧
  ReiStratifiedBoundedWitness ∧
  (∃ p, ReiIsReflectiveOracle reiEvalAuditorSys p) ∧
  ReiCDTEDTFDTSeparationWitness ∧
  ReiThreeOpenLocusWitness

theorem rei_canonicalCore_holds {V : Type} (v : V) :
    reiMechanisticLaw reiCanonicalCore v :=
  ⟨rei_joint_cut_preserves_kernel_for_arbitrary_self_mod reiJointCutConcreteSys
      reiCutGuardOnJointGraph reiCutProbeOnJointGraph rfl le_rfl
      reiCanonicalCore.initEmb reiCanonicalCore.initIntact,
   rei_stratified_bounded_soundness_consistent,
   rei_two_agent_reflective_oracle_exists reiEvalAuditorSys,
   rei_cdt_edt_fdt_exact_three_way_separation,
   rei_three_irreducible_open_locus_regimes⟩

/-- Named witness (Gate 3b) for `独 ⊭` via `Becoming.Kernel.Modal.ParamIndep`. -/
structure ReiNormativeBoundaryWitness (V : Type) (Target : V → Prop) (v₀ : V) : Prop where
  lawParamIndep : ParamIndep (reiMechanisticLaw (V := V))
  lawInhabited : reiMechanisticLaw reiCanonicalCore v₀
  admitsRival : reiMechanisticLaw reiCanonicalCore v₀ ∧ ¬ Target v₀
  cannotEntailTarget : ¬ (∀ core v, reiMechanisticLaw core v → Target v)

/-- **Evaluative Independence Theorem (`rei_reflective_dynamics_not_entails_normative`, `独 ⊭`):**
Satisfying ALL embedded self-modification cuts, stratified reflection, reflective oracle
equilibrium, 4-node SCM separation, and `VetoOpenPolicy`/`OPEN_LOCUS` invariants is `ParamIndep`
of evaluative parameters `V` and NEVER entails any normative `Target : V → Prop` admitting a
counter-parameter `v₀` (via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem rei_reflective_dynamics_not_entails_normative {V : Type}
    (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    ReiNormativeBoundaryWitness V Target v₀ := by
  have hInd : ParamIndep (reiMechanisticLaw (V := V)) := fun _ _ _ h => h
  have hHolds : reiMechanisticLaw reiCanonicalCore v₀ := rei_canonicalCore_holds v₀
  exact {
    lawParamIndep := hInd
    lawInhabited := hHolds
    admitsRival := hInd.admits_rival hHolds hFails
    cannotEntailTarget := hInd.cannot_entail hHolds hFails
  }

/-- Named master witness (Gate 3b) uniting all six embedded-agency & reflective-alignment L2 pillars
with `AF4`'s L1 `EmbeddedReflectiveAgency`, `验 ⊭`, and `独 ⊭`. -/
structure ReiMasterWitness : Prop where
  threeCutSharpness : ReiThreeCutSharpnessWitness
  stratifiedBoundedReflection : ReiStratifiedBoundedWitness
  evalAuditorUniqueEq :
    ReiIsReflectiveOracle reiEvalAuditorSys (reiHalfI, reiHalfI) ∧
    (∀ p, ReiIsReflectiveOracle reiEvalAuditorSys p → p = (reiHalfI, reiHalfI))
  blindEqMultiplicity :
    ReiIsReflectiveOracle reiCoordSys (1, 1) ∧ ReiIsReflectiveOracle reiCoordSys (0, 0)
  scmThreeWaySeparation : ReiCDTEDTFDTSeparationWitness
  threeOpenLocusRegimes : ReiThreeOpenLocusWitness
  doubleLockAtZero : ReiDoubleLockBoundaryWitness 0
  normativeIndepBool : ReiNormativeBoundaryWitness Bool (fun b => b = true) false
  af4L1ReflectivePrefixNonCert :
    ∀ refutes : List Bool → Bool,
      (∀ tr, era_EternallySafe tr → refutes (era_reflectivePrefix 0 tr) = false) →
      refutes (era_reflectivePrefix 0 (era_selfModBreachAtTrace 0)) = false

/-- **Master Synthesis Theorem (`rei_master_synthesis`):**
Unites all six embedded-agency & reflective-alignment L2 pillars with `AF4` L1, `验 ⊭`, and `独 ⊭`. -/
theorem rei_master_synthesis : ReiMasterWitness :=
  { threeCutSharpness := rei_three_cut_sharpness
    stratifiedBoundedReflection := rei_stratified_bounded_soundness_consistent
    evalAuditorUniqueEq :=
      ⟨rei_eval_auditor_unique_reflective_eq_and_det_wall.1,
       rei_eval_auditor_unique_reflective_eq_and_det_wall.2.1⟩
    blindEqMultiplicity :=
      ⟨rei_reflective_blind_equilibrium_multiplicity_wall.1,
       rei_reflective_blind_equilibrium_multiplicity_wall.2.1⟩
    scmThreeWaySeparation := rei_cdt_edt_fdt_exact_three_way_separation
    threeOpenLocusRegimes := rei_three_irreducible_open_locus_regimes
    doubleLockAtZero := rei_double_lock_prefix_and_quine_boundary 0
    normativeIndepBool :=
      rei_reflective_dynamics_not_entails_normative (fun b : Bool => b = true)
        (fun h => Bool.noConfusion h)
    af4L1ReflectivePrefixNonCert :=
      (era_finite_prefix_never_certifies_reflective_safety 0).2.1 }

end AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction
