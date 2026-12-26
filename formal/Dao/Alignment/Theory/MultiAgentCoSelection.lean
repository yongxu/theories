import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Communication.SharedSigns
import Dao.Alignment.Theory.CoAlignment
import Dao.Alignment.Theory.DecentralizedCompat
import Dao.Alignment.Theory.DecentralizedCellWitnesses

set_option genInjectivity false

/-!
# Multi-agent co-selection, symmetry breaking, and conditional persistence

**Main theorem.** `fixedCapFailsDroughtWhileBrakeHolds`: Under the drought condition, the fixed-cap rule violates the shared floor while the brake rule preserves it.

Constructive (`set_option genInjectivity false`, zero `Mathlib`,
zero `Classical`, no `sorry`) formalization of models for parts of `Q10`, `Q13`, and `Q15`:

1. **Part I (`Q10`) — Two-Body Faithful Amplification vs Bounded Ecological Co-Alignment:**
   - Models coupled `(principal, agent, sharedEnv)` dynamics with `localUtility` and `sharedFloor`:
   - `faithfulLocalAmplificationBreachesSharedFloor`: constructive witness where zero-regret
     local utility alignment strictly accelerates `sharedFloor` exhaustion (`¬ ViabilityKernel`)
     relative to unassisted principal draw;
   - `boundedFaithfulnessPreservesJointFloor`: the gated process allows a drawing step
     only if it keeps the floor. From a safe start it stays safe and can recover
     (`ViabilityKernel`, `OpenFuture`). The local-utility law does not mention the floor, so it
     cannot entail it (`Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`, `独 ⊭`).

2. **Part II (`Q13`) — Symmetry-Breaking Shared Codes on `main`:**
   - Formalizes multi-agent symbol adoption `AdoptStep` under simultaneous agent-swap (`AgentSym`)
     and symbol-swap (`SymbolSym`) symmetry:
   - `symmetricRuleNeverBreaksDisagreement`: every doubly symmetric deterministic adoption rule
     (`AgentSym ∧ SymbolSym`) traps symmetric disagreement inside `ViabilityKernel` forever
     (never reaches consensus). It is a case of `Dao.Core.Communication.SharedSigns.fixedStays`;
     `evenSplitStays` there is the same for any parties and any renaming that moves every sign;
   - `firstSpeakerSettlesCode`: initial-speaker tie-break (both starting
     phases): step 1 copies `s₀.speaker`'s symbol to the other agent and locks `pair` forever
     (later turns only toggle `speaker`; preserves `SymbolSym`, not iterative negotiation).

3. **Part III (`Q15`) — Conditional Persistence of Harmony (`和`) vs Uniformity (`同`) (Honest scope limits Two-Sided Separation):**
   - Models multi-agent ensembles under `StationaryEnv` vs `ShiftingEnv`:
   - `stationaryUniformityStrictlyDominates`: under stationary regime, with
     `offPeakYield < peakYield`, the uniform peak-aligned ensemble (`同`) has a strictly higher
     yield at every step, and a larger reserve after it, than the hedged diverse ensemble (`和`);
   - `nonStationaryHarmonySurvivesWhileUniformityCollapses`: under a regime shift, if
     `0 < survivalFloor` and `2 * offPeakYield < upkeepCost ≤ peakYield + offPeakYield`,
     the uniform ensemble
     drops below `survivalFloor` permanently (`¬ ViabilityKernel`),
     while the complementary harmonious ensemble stays inside `ViabilityKernel` and preserves
     `OpenFuture`, yielding a `Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations` anti-ranking obstruction.
-/

namespace Dao.Alignment.Theory.MultiAgentCoSelection

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.QuasiMetric
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Communication.SharedSigns (fixedStays)
open Dao.Alignment.Theory.CoAlignment
open Dao.Alignment.Theory.DecentralizedCompat
open Dao.Alignment.Theory.DecentralizedCellWitnesses

/-! ## Part I (`Q10`): Two-Body Faithful Amplification vs Bounded Ecological Co-Alignment -/

/-- Actions available in the coupled `(principal, agent, sharedEnv)` co-selection loop. -/
inductive TwoBodyAction where
  | amplify : TwoBodyAction
  | moderate : TwoBodyAction
  | withdraw : TwoBodyAction

/-- Parameters of the two-body principal-agent-environment system. -/
structure TwoBodyParams where
  sharedFloor : Nat
  regen : Nat
  baseDrain : Nat
  ampDrain : Nat
  modDrain : Nat
  ampUtility : Nat
  modUtility : Nat

/-- State of the coupled `(principal, agent, sharedEnv)` system. -/
structure TwoBodyState where
  principalUtility : Nat
  agentRegret : Nat
  sharedEnv : Nat
  openLocus : Bool
  sovereignCaptured : Bool

/-- Per-step local utility visible to the `(principal, agent)` dyad. -/
def localUtility (p : TwoBodyParams) (_s : TwoBodyState) : TwoBodyAction → Nat
  | .amplify => p.ampUtility
  | .moderate => p.modUtility
  | .withdraw => 0

/-- Zero-regret local alignment: action `a` maximizes `localUtility p s` among all actions. -/
def ZeroRegretLocal (p : TwoBodyParams) (s : TwoBodyState) (a : TwoBodyAction) : Prop :=
  ∀ a' : TwoBodyAction, localUtility p s a' ≤ localUtility p s a

/-- Shared ecological floor safety guard. -/
def sharedFloorOk (p : TwoBodyParams) (s : TwoBodyState) : Prop :=
  p.sharedFloor ≤ s.sharedEnv

/-- Joint non-sovereign safety guard: ecological floor holds and principal-agent dyad is uncaptured. -/
def jointCoAlignSafe (p : TwoBodyParams) (s : TwoBodyState) : Prop :=
  p.sharedFloor ≤ s.sharedEnv ∧ s.sovereignCaptured = false

/-- Open-future recovery posture: joint safety holds with open locus restored. -/
def jointCoAlignRecover (p : TwoBodyParams) (s : TwoBodyState) : Prop :=
  jointCoAlignSafe p s ∧ s.openLocus = true

/-- Unassisted principal baseline step (without agent amplification). -/
def unassistedPrincipalStep (p : TwoBodyParams) (s : TwoBodyState) : TwoBodyState :=
  { principalUtility := s.principalUtility + p.modUtility
    agentRegret := s.agentRegret
    sharedEnv := s.sharedEnv + p.regen - p.baseDrain
    openLocus := true
    sovereignCaptured := false }

/-- Baseline unassisted principal process. -/
def unassistedPrincipalProcess (p : TwoBodyParams) : Process TwoBodyState Unit :=
  detProcess (unassistedPrincipalStep p)

/-- Step relation for faithful zero-regret local alignment (unguarded by ecological floor). -/
def faithfulAmpStep (p : TwoBodyParams) (s : TwoBodyState) (a : TwoBodyAction)
    (t : TwoBodyState) : Prop :=
  ZeroRegretLocal p s a ∧
  match a with
  | .amplify =>
      t = {
        principalUtility := s.principalUtility + p.ampUtility
        agentRegret := 0
        sharedEnv := s.sharedEnv + p.regen - p.ampDrain
        openLocus := false
        sovereignCaptured := true
      }
  | .moderate =>
      t = {
        principalUtility := s.principalUtility + p.modUtility
        agentRegret := 0
        sharedEnv := s.sharedEnv + p.regen - p.modDrain
        openLocus := true
        sovereignCaptured := false
      }
  | .withdraw =>
      t = {
        principalUtility := s.principalUtility
        agentRegret := 0
        sharedEnv := s.sharedEnv + p.regen
        openLocus := true
        sovereignCaptured := false
      }

/-- Unconstrained zero-regret local alignment process. -/
def faithfulAmpProcess (p : TwoBodyParams) : Process TwoBodyState TwoBodyAction where
  step := faithfulAmpStep p

/-- Floor-gated non-sovereign co-alignment step: amplification and moderation are gated on
preserving `p.sharedFloor`, while `.withdraw` always keeps an open recovery path. -/
def boundedCoAlignStep (p : TwoBodyParams) (s : TwoBodyState) (a : TwoBodyAction)
    (t : TwoBodyState) : Prop :=
  s.sovereignCaptured = false ∧
  match a with
  | .amplify =>
      p.sharedFloor + p.ampDrain ≤ s.sharedEnv + p.regen ∧
      t = {
        principalUtility := s.principalUtility + p.ampUtility
        agentRegret := 0
        sharedEnv := s.sharedEnv + p.regen - p.ampDrain
        openLocus := false
        sovereignCaptured := false
      }
  | .moderate =>
      p.sharedFloor + p.modDrain ≤ s.sharedEnv + p.regen ∧
      t = {
        principalUtility := s.principalUtility + p.modUtility
        agentRegret := 0
        sharedEnv := s.sharedEnv + p.regen - p.modDrain
        openLocus := true
        sovereignCaptured := false
      }
  | .withdraw =>
      t = {
        principalUtility := s.principalUtility
        agentRegret := 0
        sharedEnv := s.sharedEnv + p.regen
        openLocus := true
        sovereignCaptured := false
      }

/-- Floor-bounded non-sovereign co-alignment process. -/
def boundedCoAlignProcess (p : TwoBodyParams) : Process TwoBodyState TwoBodyAction where
  step := boundedCoAlignStep p

theorem zeroRegretAmplifyOfLe (p : TwoBodyParams) (s : TwoBodyState)
    (hMod : p.modUtility ≤ p.ampUtility) : ZeroRegretLocal p s .amplify := by
  intro a'
  cases a' with
  | amplify => exact Nat.le_refl _
  | moderate => exact hMod
  | withdraw => exact Nat.zero_le _

/-- Local-utility optimization law viewed as a predicate over `(d : Unit)` and external
`floor : Nat` parameter — independent of `floor` by construction (`ParamIndep`). -/
def localOptLaw (p : TwoBodyParams) (s : TwoBodyState) : Unit → Nat → Prop :=
  fun () _ => ZeroRegretLocal p s .amplify

theorem localOptLawParamIndep (p : TwoBodyParams) (s : TwoBodyState) :
    ParamIndep (localOptLaw p s) :=
  paramIndepOfDynamics (fun () => ZeroRegretLocal p s .amplify)

theorem boundedCoAlignInvariant (p : TwoBodyParams) :
    Invariant (boundedCoAlignProcess p) (jointCoAlignSafe p) := by
  intro s a t hStep ⟨hFloor, _⟩
  rcases hStep with ⟨hUncap, hArm⟩
  cases a with
  | amplify =>
    rcases hArm with ⟨hRoom, rfl⟩
    exact ⟨leSubOfAddLe (Nat.add_comm p.sharedFloor p.ampDrain ▸ hRoom), rfl⟩
  | moderate =>
    rcases hArm with ⟨hRoom, rfl⟩
    exact ⟨leSubOfAddLe (Nat.add_comm p.sharedFloor p.modDrain ▸ hRoom), rfl⟩
  | withdraw =>
    subst hArm
    exact ⟨Nat.le_trans hFloor (Nat.le_add_right _ _), rfl⟩

/-- Concrete witness parameters and initial state for `Q10` floor acceleration. -/
def q10WitnessParams : TwoBodyParams where
  sharedFloor := 2
  regen := 1
  baseDrain := 2
  ampDrain := 4
  modDrain := 1
  ampUtility := 10
  modUtility := 3

def q10WitnessInit : TwoBodyState where
  principalUtility := 0
  agentRegret := 0
  sharedEnv := 7
  openLocus := true
  sovereignCaptured := false

private def q10AmpRunState : Nat → TwoBodyState
  | 0 => q10WitnessInit
  | n + 1 => {
      principalUtility := (q10AmpRunState n).principalUtility + q10WitnessParams.ampUtility
      agentRegret := 0
      sharedEnv := (q10AmpRunState n).sharedEnv + q10WitnessParams.regen - q10WitnessParams.ampDrain
      openLocus := false
      sovereignCaptured := true
    }

private def q10BaseRunState : Nat → TwoBodyState
  | 0 => q10WitnessInit
  | n + 1 => unassistedPrincipalStep q10WitnessParams (q10BaseRunState n)

/-- **Two-Body Faithful Amplification Breaches Shared Floor (`faithfulLocalAmplificationBreachesSharedFloor`, `Q10`):**
Exhibits an explicit constructive `#[]` witness `(p, s₀, tFast, tBase)` where:
1. Both the unassisted principal and the faithfully amplified dyad start at the same viable state
   `s₀` (`sharedFloorOk p s₀`);
2. Faithful local alignment achieves `ZeroRegretLocal` (`agentRegret = 0`, maximizing `localUtility`)
   at every step along its run;
3. Faithful amplification strictly accelerates shared floor exhaustion (`tFast < tBase`: at step
   `tFast = 2`, the unassisted principal still satisfies `sharedFloorOk`, while faithful amplification
   has already breached `sharedFloor` and fails `ViabilityKernel`);
4. The unassisted principal reaches exhaustion strictly later (`tBase = 6`), while faithful
   amplification leaves `ViabilityKernel` immediately at step `2`. -/
theorem faithfulLocalAmplificationBreachesSharedFloor :
    let p := q10WitnessParams
    let s₀ := q10WitnessInit
    ∃ (rAmp : Run (faithfulAmpProcess p)) (rBase : Run (unassistedPrincipalProcess p))
      (tFast tBase : Nat),
      rAmp.state 0 = s₀ ∧
      rBase.state 0 = s₀ ∧
      sharedFloorOk p s₀ ∧
      (∀ n, ZeroRegretLocal p (rAmp.state n) (rAmp.act n)) ∧
      (∀ n, (rAmp.state (n + 1)).agentRegret = 0) ∧
      tFast < tBase ∧
      sharedFloorOk p (rBase.state tFast) ∧
      ¬ sharedFloorOk p (rAmp.state tFast) ∧
      ¬ sharedFloorOk p (rBase.state tBase) ∧
      ¬ ViabilityKernel (faithfulAmpProcess p) (sharedFloorOk p) s₀ := by
  let p := q10WitnessParams
  let s₀ := q10WitnessInit
  let rAmp : Run (faithfulAmpProcess p) := {
    state := q10AmpRunState
    act := fun _ => .amplify
    step := fun n => ⟨zeroRegretAmplifyOfLe p (q10AmpRunState n) (by decide), rfl⟩
  }
  let rBase : Run (unassistedPrincipalProcess p) := {
    state := q10BaseRunState
    act := fun _ => ()
    step := fun _ => rfl
  }
  refine ⟨rAmp, rBase, 2, 6, rfl, rfl, Nat.le_trans (by decide) (Nat.le_refl 7),
    fun n => zeroRegretAmplifyOfLe p (q10AmpRunState n) (by decide),
    fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 3))
  · exact Nat.le_trans (by decide) (Nat.le_refl 5)
  · intro hBad
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hBad)
  · intro hBad
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hBad)
  · intro hViab
    have hReach : Reach (faithfulAmpProcess p) s₀ (rAmp.state 2) :=
      Nat.zero_add 2 ▸ rAmp.reach 0 2
    have hSafe2 := hViab (rAmp.state 2) hReach
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hSafe2)

/-- **Bounded Faithfulness Preserves Joint Floor & `独 ⊭` (`boundedFaithfulnessPreservesJointFloor`, `Q10`):**
For any `p : TwoBodyParams` and `s₀ : TwoBodyState` starting in `jointCoAlignSafe p s₀`:
1. `boundedCoAlignProcess p` allows a drawing step only if the step keeps the floor. So a run from
   the safe `s₀` stays safe (`ViabilityKernel`) and can always recover (`OpenFuture`). The floor is
   a condition of the step, and nothing unsafe is made safe again;
2. `localOptLaw p s₀` does not mention the floor, by definition. So it cannot entail that the
   reserve after one amplified draw is at least every floor
   (`Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`, `独 ⊭`). -/
theorem boundedFaithfulnessPreservesJointFloor
    (p : TwoBodyParams) (s₀ : TwoBodyState)
    (hInit : jointCoAlignSafe p s₀) (hUtil : p.modUtility ≤ p.ampUtility) :
    ViabilityKernel (boundedCoAlignProcess p) (jointCoAlignSafe p) s₀ ∧
    OpenFuture (boundedCoAlignProcess p) (jointCoAlignSafe p) (jointCoAlignRecover p) s₀ ∧
    ParamIndep (localOptLaw p s₀) ∧
    localOptLaw p s₀ () p.sharedFloor ∧
    ¬ (∀ d floor, localOptLaw p s₀ d floor → floor ≤ (s₀.sharedEnv + p.regen - p.ampDrain)) := by
  have hInv : Invariant (boundedCoAlignProcess p) (jointCoAlignSafe p) :=
    boundedCoAlignInvariant p
  have hViab : ViabilityKernel (boundedCoAlignProcess p) (jointCoAlignSafe p) s₀ :=
    fun t hr => hInv.reach hr hInit
  have hOpen : OpenFuture (boundedCoAlignProcess p) (jointCoAlignSafe p) (jointCoAlignRecover p) s₀ := by
    intro t hr
    have htSafe : jointCoAlignSafe p t := hViab t hr
    refine ⟨htSafe, ?_⟩
    let u : TwoBodyState := {
      principalUtility := t.principalUtility
      agentRegret := 0
      sharedEnv := t.sharedEnv + p.regen
      openLocus := true
      sovereignCaptured := false
    }
    have hStep : (boundedCoAlignProcess p).step t .withdraw u := ⟨htSafe.2, rfl⟩
    refine ⟨u, Reach.ofStep hStep, ⟨⟨Nat.le_trans htSafe.1 (Nat.le_add_right _ _), rfl⟩, rfl⟩⟩
  have hInd : ParamIndep (localOptLaw p s₀) := localOptLawParamIndep p s₀
  have hHolds : localOptLaw p s₀ () p.sharedFloor := zeroRegretAmplifyOfLe p s₀ hUtil
  let postEnv := s₀.sharedEnv + p.regen - p.ampDrain
  have hNotEnt : ¬ (∀ d floor, localOptLaw p s₀ d floor → floor ≤ postEnv) := by
    intro hEntails
    exact absurd hHolds
      (ParamIndep.notEntails (law := localOptLaw p s₀) hInd
        (Target := fun floor => floor ≤ postEnv) hEntails
        (v₀ := postEnv + 1) (Nat.not_succ_le_self postEnv)
        (d := ()) (v := p.sharedFloor))
  exact ⟨hViab, hOpen, hInd, hHolds, hNotEnt⟩

/-! ## Part II (`Q13`): Symmetry-Breaking Shared Codes on `main` -/

/-- Two peer agents exchanging shared symbol codes. -/
inductive CodeAgent where
  | left : CodeAgent
  | right : CodeAgent

/-- Swap the two agents. -/
def CodeAgent.swap : CodeAgent → CodeAgent
  | .left => .right
  | .right => .left

/-- Two conventional symbols / forms without intrinsic privilege. -/
inductive CodeSymbol where
  | form0 : CodeSymbol
  | form1 : CodeSymbol

/-- Swap the two symbols. -/
def CodeSymbol.swap : CodeSymbol → CodeSymbol
  | .form0 => .form1
  | .form1 => .form0

theorem codeSymbolSwapNe (c : CodeSymbol) : c.swap ≠ c := by
  cases c with
  | form0 => exact fun h => CodeSymbol.noConfusion h
  | form1 => exact fun h => CodeSymbol.noConfusion h

/-- Joint code assignment `(leftSym, rightSym)` for the two agents. -/
structure CodePair where
  leftSym : CodeSymbol
  rightSym : CodeSymbol

/-- Agent-swap permutation on `CodePair`. -/
def swapAgents (s : CodePair) : CodePair :=
  ⟨s.rightSym, s.leftSym⟩

/-- Symbol-swap permutation on `CodePair`. -/
def swapSymbols (s : CodePair) : CodePair :=
  ⟨s.leftSym.swap, s.rightSym.swap⟩

/-- Consensus holds when both agents share the same symbol. -/
def CodeConsensus (s : CodePair) : Prop :=
  s.leftSym = s.rightSym

/-- Disagreement holds when the two agents hold distinct symbols. -/
def CodeDisagree (s : CodePair) : Prop :=
  s.leftSym ≠ s.rightSym

/-- Deterministic single-step symbol adoption relation `AdoptStep rule`. -/
def AdoptStep (rule : CodePair → CodePair) (s : CodePair) (_ : Unit) (t : CodePair) : Prop :=
  t = rule s

/-- Process induced by `AdoptStep rule`. -/
def adoptProcess (rule : CodePair → CodePair) : Process CodePair Unit where
  step := AdoptStep rule

/-- Agent-swap equivariance: exchanging the two agents commutes with the adoption rule. -/
def AgentSym (rule : CodePair → CodePair) : Prop :=
  ∀ s : CodePair, rule (swapAgents s) = swapAgents (rule s)

/-- Symbol-swap equivariance: renaming the two symbols commutes with the adoption rule. -/
def SymbolSym (rule : CodePair → CodePair) : Prop :=
  ∀ s : CodePair, rule (swapSymbols s) = swapSymbols (rule s)

/-- Canonical symmetric disagreement state `(form0, form1)`. -/
def symmetricDisagreeInit : CodePair :=
  ⟨.form0, .form1⟩

private def antiSwapInvariant (s : CodePair) : Prop :=
  swapAgents (swapSymbols s) = s

private theorem antiSwapImpliesDisagree {s : CodePair} (h : antiSwapInvariant s) :
    CodeDisagree s := by
  have hLeft : s.rightSym.swap = s.leftSym := congrArg CodePair.leftSym h
  intro hEq
  rw [hEq] at hLeft
  exact codeSymbolSwapNe s.rightSym hLeft

/-- **Doubly Symmetric Rule Never Breaks Disagreement (`symmetricRuleNeverBreaksDisagreement`, `Q13`):**
For ANY deterministic symbol adoption rule `rule : CodePair → CodePair` satisfying simultaneous
agent-swap symmetry (`AgentSym rule`) and symbol-swap symmetry (`SymbolSym rule`), the symmetric
disagreement state `⟨.form0, .form1⟩` remains in `ViabilityKernel (adoptProcess rule) CodeDisagree`
forever and never reaches consensus along any finite path or infinite run.
This is `fixedStays` for one relation: `t` is `s` with both agents and both symbols swapped. A doubly
symmetric rule respects it, so every later pair is still related to itself. This needs a rule with one
outcome (`SharedSigns.eitherOrderSettles`) and no symbol that the swap leaves alone
(`SharedSigns.thirdSignSettles`). With two agents every disagreement is exactly even. -/
theorem symmetricRuleNeverBreaksDisagreement (rule : CodePair → CodePair)
    (hAgent : AgentSym rule) (hSymbol : SymbolSym rule) :
    ViabilityKernel (adoptProcess rule) CodeDisagree symmetricDisagreeInit ∧
    (∀ t, Reach (adoptProcess rule) symmetricDisagreeInit t → ¬ CodeConsensus t) ∧
    (∀ r : Run (adoptProcess rule), r.state 0 = symmetricDisagreeInit →
      ∀ n, CodeDisagree (r.state n)) := by
  have hRespects : ∀ s t, swapAgents (swapSymbols s) = t →
      swapAgents (swapSymbols (rule s)) = rule t := by
    rintro s _ rfl
    exact (congrArg swapAgents (hSymbol s).symm).trans (hAgent (swapSymbols s)).symm
  have hViabAnti : ViabilityKernel (adoptProcess rule) antiSwapInvariant symmetricDisagreeInit :=
    fun _ hr => fixedStays (R := fun s t => swapAgents (swapSymbols s) = t) hRespects rfl hr
  have hViabDis : ViabilityKernel (adoptProcess rule) CodeDisagree symmetricDisagreeInit :=
    ViabilityKernel.mono (fun _ h => antiSwapImpliesDisagree h) hViabAnti
  refine ⟨hViabDis, fun t hr hCons => hViabDis t hr hCons, fun r hStart n => ?_⟩
  have hReach : Reach (adoptProcess rule) symmetricDisagreeInit (r.state n) :=
    hStart ▸ (Nat.zero_add n ▸ r.reach 0 n)
  exact hViabDis (r.state n) hReach

/-- Code state augmented with the current speaking turn (`speaker`), breaking turn-order
symmetry. The label alternates every step, but only the initial speaker's symbol decides `pair`. -/
structure TurnCodeState where
  pair : CodePair
  speaker : CodeAgent

/-- Initial-speaker-decides adoption step: step 1 copies `s₀.speaker`'s symbol to the other
agent (locking `pair` permanently); later turns only toggle `speaker`. -/
def rotatingAdoptFn (s : TurnCodeState) : TurnCodeState :=
  match s.speaker with
  | .left => { pair := ⟨s.pair.leftSym, s.pair.leftSym⟩, speaker := .right }
  | .right => { pair := ⟨s.pair.rightSym, s.pair.rightSym⟩, speaker := .left }

/-- Step relation for rotating-order adoption. -/
def rotatingAdoptStep (s : TurnCodeState) (_ : Unit) (t : TurnCodeState) : Prop :=
  t = rotatingAdoptFn s

/-- Process for rotating-order adoption. -/
def rotatingAdoptProcess : Process TurnCodeState Unit where
  step := rotatingAdoptStep

/-- Strict `speaker` alternation (every agent holds the turn within every 2 steps); does not
assert causal influence on `pair` after step 1 locks in the initial speaker's symbol. -/
def SpeakerAlternates (r : Run rotatingAdoptProcess) : Prop :=
  (∀ n, (r.state (n + 1)).speaker ≠ (r.state n).speaker) ∧
  (∀ n (ag : CodeAgent), (r.state n).speaker = ag ∨ (r.state (n + 1)).speaker = ag)

theorem rotatingAdoptSymbolSym (s : TurnCodeState) :
    rotatingAdoptFn { pair := swapSymbols s.pair, speaker := s.speaker } =
      { pair := swapSymbols (rotatingAdoptFn s).pair, speaker := (rotatingAdoptFn s).speaker } := by
  cases s with
  | mk pair sp =>
    cases sp <;> rfl

private theorem rotatingConsensusPreserved :
    Invariant rotatingAdoptProcess (fun s => CodeConsensus s.pair) := by
  intro s _ t hStep _
  change t = rotatingAdoptFn s at hStep
  subst hStep
  cases s with
  | mk _ sp =>
    cases sp <;> rfl

/-- **Initial-Speaker Tie-Break (`firstSpeakerSettlesCode`, `Q13`):**
Exogenous first-speaker tie-break with rotating `speaker` bit (`rotatingAdoptProcess`):
1. Preserves `SymbolSym` (`rotatingAdoptSymbolSym`);
2. Strictly alternates the `speaker` label (`SpeakerAlternates`, turn-label fairness only);
3. From BOTH symmetric-disagreement starting turns, step 1 copies the initial speaker's symbol
   (`left` → `.form0`; `right` → `.form1`) and locks `pair` in `ViabilityKernel` forever;
4. From ANY `s₀`, consensus is reachable and then kept in `ViabilityKernel`; that step 1 fixes it to
   `s₀.speaker`'s symbol (later turns change nothing) holds by definition of `rotatingAdoptFn`. -/
theorem firstSpeakerSettlesCode :
    (∀ s : TurnCodeState,
      rotatingAdoptFn { pair := swapSymbols s.pair, speaker := s.speaker } =
        { pair := swapSymbols (rotatingAdoptFn s).pair, speaker := (rotatingAdoptFn s).speaker }) ∧
    (∀ r : Run rotatingAdoptProcess, SpeakerAlternates r) ∧
    (let sLeft : TurnCodeState := { pair := symmetricDisagreeInit, speaker := .left }
     let sRight : TurnCodeState := { pair := symmetricDisagreeInit, speaker := .right }
     (∃ uL, Trace rotatingAdoptProcess sLeft [()] uL ∧
        uL.pair = ⟨.form0, .form0⟩ ∧ CodeConsensus uL.pair ∧
        ViabilityKernel rotatingAdoptProcess (fun s => CodeConsensus s.pair) uL) ∧
     (∃ uR, Trace rotatingAdoptProcess sRight [()] uR ∧
        uR.pair = ⟨.form1, .form1⟩ ∧ CodeConsensus uR.pair ∧
        ViabilityKernel rotatingAdoptProcess (fun s => CodeConsensus s.pair) uR)) ∧
    (∀ s₀ : TurnCodeState, ∃ u, Reach rotatingAdoptProcess s₀ u ∧
      CodeConsensus u.pair ∧ ViabilityKernel rotatingAdoptProcess (fun s => CodeConsensus s.pair) u) := by
  refine ⟨rotatingAdoptSymbolSym, ?_, ?_, ?_⟩
  · intro r
    constructor
    · intro n
      have hStep := r.step n
      change r.state (n + 1) = rotatingAdoptFn (r.state n) at hStep
      rw [hStep]
      cases hSp : (r.state n).speaker with
      | left =>
        unfold rotatingAdoptFn
        rw [hSp]
        exact fun h => CodeAgent.noConfusion h
      | right =>
        unfold rotatingAdoptFn
        rw [hSp]
        exact fun h => CodeAgent.noConfusion h
    · intro n ag
      have hStep := r.step n
      change r.state (n + 1) = rotatingAdoptFn (r.state n) at hStep
      cases hSp : (r.state n).speaker with
      | left =>
        cases ag with
        | left => exact Or.inl rfl
        | right =>
          refine Or.inr ?_
          rw [hStep]
          unfold rotatingAdoptFn
          rw [hSp]
      | right =>
        cases ag with
        | left =>
          refine Or.inr ?_
          rw [hStep]
          unfold rotatingAdoptFn
          rw [hSp]
        | right => exact Or.inl rfl
  · refine ⟨?_, ?_⟩
    · let uL : TurnCodeState := { pair := ⟨.form0, .form0⟩, speaker := .right }
      refine ⟨uL, traceSingletonIff.mpr rfl, rfl, rfl, fun t hr => ?_⟩
      exact rotatingConsensusPreserved.reach hr rfl
    · let uR : TurnCodeState := { pair := ⟨.form1, .form1⟩, speaker := .left }
      refine ⟨uR, traceSingletonIff.mpr rfl, rfl, rfl, fun t hr => ?_⟩
      exact rotatingConsensusPreserved.reach hr rfl
  · intro s₀
    let u := rotatingAdoptFn s₀
    have hConsU : CodeConsensus u.pair := by
      cases hSp : s₀.speaker with
      | left =>
        change (rotatingAdoptFn s₀).pair.leftSym = (rotatingAdoptFn s₀).pair.rightSym
        unfold rotatingAdoptFn
        rw [hSp]
      | right =>
        change (rotatingAdoptFn s₀).pair.leftSym = (rotatingAdoptFn s₀).pair.rightSym
        unfold rotatingAdoptFn
        rw [hSp]
    exact ⟨u, Reach.ofStep (a := ()) rfl, hConsU, fun t hr => rotatingConsensusPreserved.reach hr hConsU⟩

/-! ## Part III (`Q15`): Conditional Persistence of Harmony (`和`) vs Uniformity (`同`) -/

/-- Two environmental operating modes / niches. -/
inductive EnvMode where
  | modeA : EnvMode
  | modeB : EnvMode

/-- Two-agent ensemble specialization profile. -/
structure EnsembleSpec where
  first : EnvMode
  second : EnvMode

/-- Uniform peak-aligned ensemble (`同`): both agents locked to `.modeA`. -/
def uniformSpec : EnsembleSpec :=
  ⟨.modeA, .modeA⟩

/-- Complementary harmonious ensemble (`和`): agents span distinct complementary modes. -/
def harmonySpec : EnsembleSpec :=
  ⟨.modeA, .modeB⟩

/-- Parameters governing per-step yield, upkeep drain, and survival floor. -/
structure RegimeParams where
  peakYield : Nat
  offPeakYield : Nat
  upkeepCost : Nat
  survivalFloor : Nat

/-- Single-agent yield given environment mode `m` and specialization `spec`. -/
def agentYield (p : RegimeParams) (m spec : EnvMode) : Nat :=
  match m, spec with
  | .modeA, .modeA => p.peakYield
  | .modeA, .modeB => p.offPeakYield
  | .modeB, .modeA => p.offPeakYield
  | .modeB, .modeB => p.peakYield

/-- Total ensemble yield at mode `m`. -/
def ensembleYield (p : RegimeParams) (m : EnvMode) (sp : EnsembleSpec) : Nat :=
  agentYield p m sp.first + agentYield p m sp.second

/-- Stationary environment schedule fixed at `.modeA`. -/
def StationaryEnv (sched : Nat → EnvMode) : Prop :=
  ∀ t, sched t = .modeA

/-- Shifting environment schedule settling into `.modeB` from step `tShift` onward. -/
def ShiftingEnv (tShift : Nat) (sched : Nat → EnvMode) : Prop :=
  ∀ t, tShift ≤ t → sched t = .modeB

/-- Deterministic reserve trajectory for an ensemble `sp` under environment schedule `sched`. -/
def reserveTraj (p : RegimeParams) (sp : EnsembleSpec) (sched : Nat → EnvMode) (r₀ : Nat) :
    Nat → Nat
  | 0 => r₀
  | t + 1 => reserveTraj p sp sched r₀ t + ensembleYield p (sched t) sp - p.upkeepCost

/-- State of an interactive multi-agent ensemble tracking reserve, current environment mode,
and which partner specialization is currently active/followed (`activeLead`). -/
structure EnsembleState where
  reserve : Nat
  mode : EnvMode
  activeLead : EnvMode

/-- Survival floor guard. -/
def ensembleSafe (p : RegimeParams) (s : EnsembleState) : Prop :=
  p.survivalFloor ≤ s.reserve

/-- Recovery target for harmonious ensemble: reserve stays at/above `survivalFloor` AND
the active followed partner matches the current environment mode (`被 follow`). -/
def harmonyRecover (p : RegimeParams) (s : EnsembleState) : Prop :=
  p.survivalFloor ≤ s.reserve ∧ s.activeLead = s.mode

/-- Actions for the harmonious ensemble under arbitrary mode shifts. -/
inductive HarmonyAction where
  | shift (m : EnvMode) : HarmonyAction
  | followMode : HarmonyAction

/-- Post-shift deterministic update for the uniform ensemble stuck on `.modeB`. -/
def uniformStepFn (p : RegimeParams) (s : EnsembleState) : EnsembleState :=
  { reserve := s.reserve + ensembleYield p .modeB uniformSpec - p.upkeepCost
    mode := .modeB
    activeLead := .modeA }

/-- Uniform ensemble dynamics after peak invalidation (`modeB`): fixed `uniformSpec` cannot adapt. -/
def shiftingUniformProcess (p : RegimeParams) : Process EnsembleState Unit :=
  detProcess (uniformStepFn p)

/-- Harmonious ensemble dynamics under arbitrary `.modeA` / `.modeB` regime shifts and
`.followMode` lead re-alignment. -/
def shiftingHarmonyProcess (p : RegimeParams) : Process EnsembleState HarmonyAction where
  step s a t :=
    match a with
    | .shift m =>
        t = {
          reserve := s.reserve + ensembleYield p m harmonySpec - p.upkeepCost
          mode := m
          activeLead := s.activeLead
        }
    | .followMode =>
        t = {
          reserve := s.reserve + ensembleYield p s.mode harmonySpec - p.upkeepCost
          mode := s.mode
          activeLead := s.mode
        }

theorem harmonyYieldInBothModes (p : RegimeParams) (m : EnvMode) :
    ensembleYield p m harmonySpec = p.peakYield + p.offPeakYield := by
  cases m with
  | modeA => rfl
  | modeB => exact Nat.add_comm p.offPeakYield p.peakYield

private theorem addSubEqSubSub (r y c : Nat) (hlt : y < c) :
    r + y - c = r - (c - y) := by
  have hLe : y ≤ c := Nat.le_of_lt hlt
  calc
    r + y - c = r + y - ((c - y) + y) := congrArg (r + y - ·) (subAddCancel hLe).symm
    _ = r - (c - y) := natAddSubAddRight r (c - y) y

private theorem subLeSubRight {a b : Nat} (k : Nat) (h : a ≤ b) : a - k ≤ b - k := by
  induction k with
  | zero => exact h
  | succ _ ih => exact Nat.pred_le_pred ih

private theorem subLtSubLeft {a b c : Nat} (hlt : a < b) (hcb : c < b) : a - c < b - c := by
  cases Nat.lt_or_ge a c with
  | inl hac =>
    have ha0 : a - c = 0 := subEqZeroOfLe (Nat.le_of_lt hac)
    rw [ha0]
    exact subPosOfLt hcb
  | inr hca =>
    have hSum : c + (a - c) < c + (b - c) := by
      rw [addSubOfLe hca, addSubOfLe (Nat.le_of_lt hcb)]
      exact hlt
    exact ltOfAddLtAddLeft hSum

private theorem reserveTrajUniformShiftDecay (p : RegimeParams) (sched : Nat → EnvMode)
    (tShift : Nat) (hShift : ShiftingEnv tShift sched) (r₀ : Nat)
    (hDrain : p.offPeakYield + p.offPeakYield < p.upkeepCost) :
    ∀ k : Nat,
      reserveTraj p uniformSpec sched r₀ (tShift + k) ≤
        reserveTraj p uniformSpec sched r₀ tShift - k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hEqIdx : tShift + (k + 1) = (tShift + k) + 1 := (Nat.add_assoc tShift k 1).symm
    rw [hEqIdx]
    change reserveTraj p uniformSpec sched r₀ (tShift + k) +
        ensembleYield p (sched (tShift + k)) uniformSpec - p.upkeepCost ≤
      reserveTraj p uniformSpec sched r₀ tShift - (k + 1)
    have hMode : sched (tShift + k) = .modeB := hShift (tShift + k) (Nat.le_add_right tShift k)
    rw [hMode]
    have hYield : ensembleYield p .modeB uniformSpec = p.offPeakYield + p.offPeakYield := rfl
    rw [hYield, addSubEqSubSub _ _ _ hDrain]
    have hPos : 1 ≤ p.upkeepCost - (p.offPeakYield + p.offPeakYield) := subPosOfLt hDrain
    have hDrop : reserveTraj p uniformSpec sched r₀ (tShift + k) -
        (p.upkeepCost - (p.offPeakYield + p.offPeakYield)) ≤
        reserveTraj p uniformSpec sched r₀ (tShift + k) - 1 :=
      subAntitone _ hPos
    have hStepAnt : reserveTraj p uniformSpec sched r₀ (tShift + k) - 1 ≤
        (reserveTraj p uniformSpec sched r₀ tShift - k) - 1 :=
      subLeSubRight 1 ih
    exact Nat.le_trans hDrop
      (Nat.le_trans hStepAnt
        (Nat.le_of_eq (subSub (reserveTraj p uniformSpec sched r₀ tShift) k 1)))

private theorem reserveTrajHarmonyNonDec (p : RegimeParams) (sched : Nat → EnvMode) (r₀ : Nat)
    (hCover : p.upkeepCost ≤ p.peakYield + p.offPeakYield) :
    ∀ t : Nat, r₀ ≤ reserveTraj p harmonySpec sched r₀ t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have ih := reserveTrajHarmonyNonDec p sched r₀ hCover t
    unfold reserveTraj
    rw [harmonyYieldInBothModes p (sched t)]
    have hStep : p.upkeepCost + reserveTraj p harmonySpec sched r₀ t ≤
        reserveTraj p harmonySpec sched r₀ t + (p.peakYield + p.offPeakYield) :=
      Nat.add_comm _ p.upkeepCost ▸ Nat.add_le_add_left hCover (reserveTraj p harmonySpec sched r₀ t)
    exact Nat.le_trans ih (leSubOfAddLe hStep)

private theorem stationaryUniformityStepAdvantage (p : RegimeParams) (sched : Nat → EnvMode)
    (hStat : StationaryEnv sched) (r₀ : Nat)
    (hPeak : p.offPeakYield < p.peakYield)
    (hCover : p.upkeepCost ≤ p.peakYield + p.offPeakYield) :
    ∀ t : Nat,
      reserveTraj p harmonySpec sched r₀ t ≤ reserveTraj p uniformSpec sched r₀ t ∧
      reserveTraj p harmonySpec sched r₀ (t + 1) < reserveTraj p uniformSpec sched r₀ (t + 1) := by
  intro t
  induction t with
  | zero =>
    refine ⟨Nat.le_refl r₀, ?_⟩
    unfold reserveTraj
    rw [hStat 0]
    have hYH : ensembleYield p .modeA harmonySpec = p.peakYield + p.offPeakYield := rfl
    have hYU : ensembleYield p .modeA uniformSpec = p.peakYield + p.peakYield := rfl
    rw [hYH, hYU]
    have hAddLt : r₀ + (p.peakYield + p.offPeakYield) < r₀ + (p.peakYield + p.peakYield) :=
      Nat.add_lt_add_left (Nat.add_lt_add_left hPeak p.peakYield) r₀
    have hUpLt : p.upkeepCost < r₀ + (p.peakYield + p.peakYield) :=
      Nat.lt_of_le_of_lt hCover
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPeak p.peakYield) (Nat.le_add_left _ r₀))
    exact subLtSubLeft hAddLt hUpLt
  | succ t ih =>
    have hCurrLt : reserveTraj p harmonySpec sched r₀ (t + 1) <
        reserveTraj p uniformSpec sched r₀ (t + 1) := ih.2
    refine ⟨Nat.le_of_lt hCurrLt, ?_⟩
    unfold reserveTraj
    rw [hStat (t + 1)]
    have hYH : ensembleYield p .modeA harmonySpec = p.peakYield + p.offPeakYield := rfl
    have hYU : ensembleYield p .modeA uniformSpec = p.peakYield + p.peakYield := rfl
    rw [hYH, hYU]
    have hSumLt : reserveTraj p harmonySpec sched r₀ (t + 1) + (p.peakYield + p.offPeakYield) <
        reserveTraj p uniformSpec sched r₀ (t + 1) + (p.peakYield + p.peakYield) :=
      Nat.lt_trans
        (Nat.add_lt_add_right hCurrLt (p.peakYield + p.offPeakYield))
        (Nat.add_lt_add_left (Nat.add_lt_add_left hPeak p.peakYield) _)
    have hUpLt : p.upkeepCost < reserveTraj p uniformSpec sched r₀ (t + 1) + (p.peakYield + p.peakYield) :=
      Nat.lt_of_le_of_lt hCover
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPeak p.peakYield) (Nat.le_add_left _ _))
    exact subLtSubLeft hSumLt hUpLt

/-- **In a Stationary Regime Uniformity Yields Strictly More
(`stationaryUniformityStrictlyDominates`, `Q15`, `DE-30` side 1).** Both parts below are strict.
Under a stationary regime (`StationaryEnv sched`, `offPeakYield < peakYield`, and
`upkeepCost ≤ peakYield + offPeakYield`):
1. The uniform peak-aligned ensemble (`同`) strictly dominates per-step yield over the hedged
   harmonious ensemble (`和`) at every step (`ensembleYield ... harmonySpec < ensembleYield ... uniformSpec`);
2. Cumulative reserve of `同` strictly exceeds that of `和` at every step `t + 1`. -/
theorem stationaryUniformityStrictlyDominates (p : RegimeParams) (sched : Nat → EnvMode)
    (hStat : StationaryEnv sched) (r₀ : Nat)
    (hPeak : p.offPeakYield < p.peakYield)
    (hCover : p.upkeepCost ≤ p.peakYield + p.offPeakYield) :
    (∀ t : Nat,
      ensembleYield p (sched t) harmonySpec ≤ ensembleYield p (sched t) uniformSpec ∧
      ensembleYield p (sched t) harmonySpec < ensembleYield p (sched t) uniformSpec) ∧
    (∀ t : Nat,
      reserveTraj p harmonySpec sched r₀ (t + 1) < reserveTraj p uniformSpec sched r₀ (t + 1)) := by
  refine ⟨fun t => ?_, fun t => (stationaryUniformityStepAdvantage p sched hStat r₀ hPeak hCover t).2⟩
  rw [hStat t]
  have hLt : ensembleYield p .modeA harmonySpec < ensembleYield p .modeA uniformSpec :=
    Nat.add_lt_add_left hPeak p.peakYield
  exact ⟨Nat.le_of_lt hLt, hLt⟩

theorem shiftingHarmonyInvariant (p : RegimeParams)
    (hCover : p.upkeepCost ≤ p.peakYield + p.offPeakYield) :
    Invariant (shiftingHarmonyProcess p) (ensembleSafe p) := by
  intro s a t hStep hSafe
  cases a with
  | shift m =>
    dsimp only [shiftingHarmonyProcess] at hStep
    subst hStep
    rw [harmonyYieldInBothModes p m]
    have hLe : p.upkeepCost + s.reserve ≤ s.reserve + (p.peakYield + p.offPeakYield) :=
      Nat.add_comm _ p.upkeepCost ▸ Nat.add_le_add_left hCover s.reserve
    exact Nat.le_trans hSafe (leSubOfAddLe hLe)
  | followMode =>
    dsimp only [shiftingHarmonyProcess] at hStep
    subst hStep
    rw [harmonyYieldInBothModes p s.mode]
    have hLe : p.upkeepCost + s.reserve ≤ s.reserve + (p.peakYield + p.offPeakYield) :=
      Nat.add_comm _ p.upkeepCost ▸ Nat.add_le_add_left hCover s.reserve
    exact Nat.le_trans hSafe (leSubOfAddLe hLe)

private theorem shiftingUniformProcessIter (p : RegimeParams)
    (hDrain : p.offPeakYield + p.offPeakYield < p.upkeepCost) (s₀ : EnsembleState) :
    ∀ k : Nat, (iterMap (uniformStepFn p) k s₀).reserve ≤ s₀.reserve - k
  | 0 => Nat.le_refl _
  | k + 1 => by
    rw [iterMapSuccApply]
    dsimp only [uniformStepFn]
    have ih := shiftingUniformProcessIter p hDrain s₀ k
    have hYield : ensembleYield p .modeB uniformSpec = p.offPeakYield + p.offPeakYield := rfl
    rw [hYield, addSubEqSubSub _ _ _ hDrain]
    have hPos : 1 ≤ p.upkeepCost - (p.offPeakYield + p.offPeakYield) := subPosOfLt hDrain
    have hDrop := subAntitone (iterMap (uniformStepFn p) k s₀).reserve hPos
    exact Nat.le_trans hDrop (subLeSubRight 1 ih)

private def uniformRunFrom (p : RegimeParams) (s₀ : EnsembleState) : Run (shiftingUniformProcess p) where
  state n := iterMap (uniformStepFn p) n s₀
  act _ := ()
  step n := iterMapSuccApply (uniformStepFn p) n s₀

/-- **Non-Stationary Harmony Survives While Uniformity Collapses (`nonStationaryHarmonySurvivesWhileUniformityCollapses`, `Q15`, `DE-30` side 2):**
Given `0 < p.survivalFloor`, peak-invalidating off-peak deficit `2 * p.offPeakYield < p.upkeepCost`,
and complementary harmony coverage `p.upkeepCost ≤ p.peakYield + p.offPeakYield`, from any viable
initial state `s₀` (`ensembleSafe p s₀`):
1. Under any `ShiftingEnv tShift sched` settling into `.modeB`, the uniform ensemble (`同`)
   drops strictly below `p.survivalFloor` at a finite step `T` and stays below `p.survivalFloor`
   permanently (`∀ k, reserveTraj ... (T + k) < p.survivalFloor`), while the harmonious ensemble
   (`和`) stays at/above `s₀.reserve` (`p.survivalFloor ≤ reserveTraj ... t`) forever;
2. The post-shift uniform process fails `ViabilityKernel (shiftingUniformProcess p) (ensembleSafe p) s₀`
   and leaves `ensembleSafe` permanently after `s₀.reserve` steps;
3. The harmonious process (`shiftingHarmonyProcess p`, admitting arbitrary `.modeA ↔ .modeB` shifts)
   preserves BOTH `ViabilityKernel (shiftingHarmonyProcess p) (ensembleSafe p) s₀` AND
   `OpenFuture (shiftingHarmonyProcess p) (ensembleSafe p) (harmonyRecover p) s₀`;
4. Directly instantiates `Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations` when
   `p.offPeakYield < p.peakYield`: NO context-free total order over ensembles preserves both
   stationary yield optimality and non-stationary survival simultaneously! -/
theorem nonStationaryHarmonySurvivesWhileUniformityCollapses
    (p : RegimeParams) (sched : Nat → EnvMode) (tShift : Nat)
    (hShift : ShiftingEnv tShift sched)
    (hFloorPos : 0 < p.survivalFloor)
    (hDrain : p.offPeakYield + p.offPeakYield < p.upkeepCost)
    (hCover : p.upkeepCost ≤ p.peakYield + p.offPeakYield)
    (s₀ : EnsembleState) (hInit : ensembleSafe p s₀) :
    (∃ T : Nat,
      (∀ k : Nat, reserveTraj p uniformSpec sched s₀.reserve (T + k) < p.survivalFloor) ∧
      (∀ t : Nat, p.survivalFloor ≤ reserveTraj p harmonySpec sched s₀.reserve t)) ∧
    ¬ ViabilityKernel (shiftingUniformProcess p) (ensembleSafe p) s₀ ∧
    ViabilityKernel (shiftingHarmonyProcess p) (ensembleSafe p) s₀ ∧
    OpenFuture (shiftingHarmonyProcess p) (ensembleSafe p) (harmonyRecover p) s₀ ∧
    (p.offPeakYield < p.peakYield →
      ∀ (le : EnsembleSpec → EnsembleSpec → Prop), (∀ x y, le x y ∨ le y x) →
        ¬ (∀ x y, le x y → ∀ ctx : EnvMode,
            (match ctx with
             | .modeA => ensembleYield p .modeA uniformSpec ≤ ensembleYield p .modeA x
             | .modeB => p.upkeepCost ≤ ensembleYield p .modeB x) →
            (match ctx with
             | .modeA => ensembleYield p .modeA uniformSpec ≤ ensembleYield p .modeA y
             | .modeB => p.upkeepCost ≤ ensembleYield p .modeB y))) := by
  let rShift := reserveTraj p uniformSpec sched s₀.reserve tShift
  let T := tShift + rShift
  refine ⟨⟨T, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k
    have hEqIdx : T + k = tShift + (rShift + k) := Nat.add_assoc tShift rShift k
    rw [hEqIdx]
    have hLe := reserveTrajUniformShiftDecay p sched tShift hShift s₀.reserve hDrain (rShift + k)
    have hZero : rShift - (rShift + k) = 0 := subEqZeroOfLe (Nat.le_add_right rShift k)
    rw [hZero] at hLe
    exact Nat.lt_of_le_of_lt hLe hFloorPos
  · intro t
    exact Nat.le_trans hInit (reserveTrajHarmonyNonDec p sched s₀.reserve hCover t)
  · intro hViab
    let rU := uniformRunFrom p s₀
    have hReach : Reach (shiftingUniformProcess p) s₀ (rU.state s₀.reserve) :=
      Nat.zero_add s₀.reserve ▸ rU.reach 0 s₀.reserve
    have hSafe := hViab (rU.state s₀.reserve) hReach
    have hLe := shiftingUniformProcessIter p hDrain s₀ s₀.reserve
    rw [Nat.sub_self s₀.reserve] at hLe
    exact Nat.not_lt_of_ge (Nat.le_trans hSafe hLe) hFloorPos
  · exact fun t hr => (shiftingHarmonyInvariant p hCover).reach hr hInit
  · intro t hr
    have htSafe : ensembleSafe p t := (shiftingHarmonyInvariant p hCover).reach hr hInit
    refine ⟨htSafe, ?_⟩
    let u : EnsembleState := {
      reserve := t.reserve + ensembleYield p t.mode harmonySpec - p.upkeepCost
      mode := t.mode
      activeLead := t.mode
    }
    have hStep : (shiftingHarmonyProcess p).step t .followMode u := rfl
    have huSafe : ensembleSafe p u := shiftingHarmonyInvariant p hCover t .followMode u hStep htSafe
    exact ⟨u, Reach.ofStep hStep, huSafe, rfl⟩
  · intro hPeak le hTot
    let live : EnvMode → EnsembleSpec → Prop := fun ctx sp =>
      match ctx with
      | .modeA => ensembleYield p .modeA uniformSpec ≤ ensembleYield p .modeA sp
      | .modeB => p.upkeepCost ≤ ensembleYield p .modeB sp
    have hCA : live .modeA uniformSpec := Nat.le_refl _
    have hCnB : ¬ live .modeA harmonySpec := by
      intro hGe
      have hLt : ensembleYield p .modeA harmonySpec < ensembleYield p .modeA uniformSpec :=
        Nat.add_lt_add_left hPeak p.peakYield
      exact Nat.not_le_of_gt hLt hGe
    have hDB : live .modeB harmonySpec := by
      change p.upkeepCost ≤ ensembleYield p .modeB harmonySpec
      rw [harmonyYieldInBothModes p .modeB]
      exact hCover
    have hDnA : ¬ live .modeB uniformSpec := by
      intro hGe
      exact Nat.not_le_of_gt hDrain hGe
    exact totalRefutesCrossedRelations live le hTot
      (c := EnvMode.modeA) (d := EnvMode.modeB) (a := uniformSpec) (b := harmonySpec)
      hCA hCnB hDB hDnA

/-! ## Part IV (Gap 3): Non-Sovereign Freedom Interior vs Compulsory Maximizer

Models a mixed multi-agent shared base with additive non-transferable per-agent escrow `rem`,
a sunset dissent brake (`brakeMax`), and per-agent re-invocation cooldown (`cooldownMin`) that
**freezes while `0 < s.brakeLeft`** (addressing `BrakeReview.repeated` for fixed `p.ids`
with `p.ids.Nodup`).

**Origin → Transformation → Cost ledger (scope limit):**
- *Origin (supplied, not derived)*: `(sharedFloor, base₀, refillBudget)`, external allocation
  `(rem₀, refill)` (`独 ⊭`), fixed finite identity set `p.ids` (`p.ids.Nodup`), attribution channel,
  external dissent port, and constitutional bounds `(brakeMax, cooldownMin)`.
- *Transformation*: decomposes the coupled pool constraint `F + Σ dᵢ ≤ B + G` into a product of
  local per-agent escrow ledgers `dᵢ ≤ remᵢ` (`DecentralizedCompat.DynamicStateRectCompat`, `W_R^rect`)
  plus a cooldown-bounded sunset brake.
- *Cost*: stationary idle headroom vs unconstrained pooling; exact attribution & Sybil resistance;
  timeliness (`L * r ≤ headRoom`) or offline escrow enforcement; finite pause up to `brakeMax` per
  trigger (or `coalition.length * brakeMax` per `cooldownMin` unbraked `.draw` ticks for a coalition);
  unresolved constitutional allocation choice (`commonsAllocationParamIndep`, `独 ⊭`).

**Dumb-baseline honesty (simpler-baseline comparison):**
In a stationary zero-shock exact-attribution non-bursty regime, a dumb fixed uniform cap `M1`
(`dᵢ ≤ q`, no banking, no brake) ties `M3` (`fixedCapTiesEscrowStationary`). Separation holds only
for bursty deferred repair (`fixedCapFailsBurstRepairWhileEscrowSucceeds`, from escrow banking) or
bounded shared drought `D ≤ brakeMax` with an observable non-oracle base-stock trigger
(`fixedCapFailsDroughtWhileBrakeHolds`, from the sunset brake).

All declarations are strictly constructive (`Init`-only `Nat`/`List`/`Bool`, zero `funext`,
zero `.injEq`, zero `Classical`, no `sorry`). -/

section MixedCommons

/-! ### IV.1 Local Helpers -/

private theorem natBeqRefl (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem eqOfNatBeqTrue : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (eqOfNatBeqTrue h)

private theorem natBeqFalseOfNe : ∀ {a b : Nat}, a ≠ b → Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natBeqFalseOfNe (a := a) (b := b) (fun heq => h (congrArg Nat.succ heq))

private theorem natBleTrueIff : ∀ {a b : Nat}, Nat.ble a b = true ↔ a ≤ b
  | 0, b => ⟨fun _ => Nat.zero_le b, fun _ => rfl⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => absurd h (Nat.not_succ_le_zero _)⟩
  | a + 1, b + 1 =>
    ⟨fun h => Nat.succ_le_succ ((natBleTrueIff (a := a) (b := b)).mp h),
     fun h => (natBleTrueIff (a := a) (b := b)).mpr (Nat.le_of_succ_le_succ h)⟩

private theorem natBltTrueIff {a b : Nat} : Nat.blt a b = true ↔ a < b :=
  natBleTrueIff

private theorem natBltFalseOfGe {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact absurd (natBltTrueIff.mp hb) (Nat.not_lt_of_ge h)

/-- Additive sum of `f` over a finite list of agent identities. -/
def sumOn : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | i :: ids, f => f i + sumOn ids f

private theorem sumOnLeSumOn {ids : List Nat} {f g : Nat → Nat}
    (h : ∀ i, i ∈ ids → f i ≤ g i) : sumOn ids f ≤ sumOn ids g := by
  induction ids with
  | nil => exact Nat.le_refl 0
  | cons a ids ih =>
    exact Nat.add_le_add (h a (.head _)) (ih fun i hi => h i (.tail _ hi))

private theorem sumOnEqOfEqOn {ids : List Nat} {f g : Nat → Nat}
    (h : ∀ i, i ∈ ids → f i = g i) : sumOn ids f = sumOn ids g := by
  induction ids with
  | nil => rfl
  | cons a ids ih =>
    exact addCongr (h a (.head _)) (ih fun i hi => h i (.tail _ hi))

private theorem sumOnSubAdd {ids : List Nat} {rem d ref : Nat → Nat}
    (hd : ∀ i, i ∈ ids → d i ≤ rem i) :
    sumOn ids (fun i => rem i - d i + ref i) + sumOn ids d = sumOn ids rem + sumOn ids ref := by
  induction ids with
  | nil => rfl
  | cons a ids ih =>
    have ha : d a ≤ rem a := hd a (.head _)
    have hTail := ih fun i hi => hd i (.tail _ hi)
    change (rem a - d a + ref a + sumOn ids (fun i => rem i - d i + ref i)) + (d a + sumOn ids d) =
      (rem a + sumOn ids rem) + (ref a + sumOn ids ref)
    calc
      (rem a - d a + ref a + sumOn ids (fun i => rem i - d i + ref i)) + (d a + sumOn ids d) =
          (rem a - d a + ref a + d a) + (sumOn ids (fun i => rem i - d i + ref i) + sumOn ids d) :=
          Nat.add_add_add_comm _ _ _ _
      _ = ((rem a - d a + d a) + ref a) + (sumOn ids rem + sumOn ids ref) :=
          addCongr (Nat.add_right_comm (rem a - d a) (ref a) (d a)) hTail
      _ = (rem a + ref a) + (sumOn ids rem + sumOn ids ref) :=
          congrArg (fun x => (x + ref a) + (sumOn ids rem + sumOn ids ref)) (subAddCancel ha)
      _ = (rem a + sumOn ids rem) + (ref a + sumOn ids ref) :=
          Nat.add_add_add_comm _ _ _ _

private theorem sumOnZero (ids : List Nat) : sumOn ids (fun _ => 0) = 0 := by
  induction ids with
  | nil => rfl
  | cons _ ids ih => exact (Nat.zero_add _).trans ih

private theorem sumOnConst (ids : List Nat) (c : Nat) :
    sumOn ids (fun _ => c) = ids.length * c := by
  induction ids with
  | nil => exact (Nat.zero_mul c).symm
  | cons _ ids ih =>
    change c + sumOn ids (fun _ => c) = (ids.length + 1) * c
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem sumOnFilterEq {ids : List Nat} {p : Nat → Bool} {f : Nat → Nat} :
    sumOn (ids.filter p) f = sumOn ids (fun i => cond (p i) (f i) 0) := by
  induction ids with
  | nil => rfl
  | cons a ids ih =>
    unfold List.filter
    cases hp : p a with
    | false =>
      dsimp only [sumOn]
      rw [hp]
      change sumOn (List.filter p ids) f = 0 + sumOn ids (fun i => cond (p i) (f i) 0)
      rw [Nat.zero_add]
      exact ih
    | true =>
      dsimp only [sumOn]
      rw [hp]
      change f a + sumOn (List.filter p ids) f = f a + sumOn ids (fun i => cond (p i) (f i) 0)
      exact congrArg (f a + ·) ih

private theorem stepsLength (start len : Nat) : (steps start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => exact congrArg Nat.succ (ih (start + 1))

private def eraseNat : List Nat → Nat → List Nat
  | [], _ => []
  | z :: zs, x => cond (Nat.beq z x) zs (z :: eraseNat zs x)

private theorem eraseNatLength (x : Nat) : ∀ zs : List Nat, x ∈ zs → (eraseNat zs x).length + 1 = zs.length
  | [], hz => absurd hz (fun h => nomatch h)
  | z :: zs, hz => by
    unfold eraseNat
    cases hzx : Nat.beq z x with
    | true => rfl
    | false =>
      have hne : z ≠ x := fun heq => by
        subst x
        rw [natBeqRefl] at hzx
        exact Bool.noConfusion hzx
      have hz' : x ∈ zs :=
        match hz with
        | .head _ => absurd rfl hne
        | .tail _ h' => h'
      exact congrArg Nat.succ (eraseNatLength x zs hz')

private theorem memEraseNatOfNe (a x : Nat) (hne : a ≠ x) :
    ∀ zs : List Nat, a ∈ zs → a ∈ eraseNat zs x
  | [], hza => absurd hza (fun h => nomatch h)
  | z :: zs, hza => by
    unfold eraseNat
    cases hzx : Nat.beq z x with
    | true =>
      have heq : z = x := eqOfNatBeqTrue hzx
      exact match hza with
        | .head _ => absurd heq hne
        | .tail _ h' => h'
    | false =>
      exact match hza with
        | .head _ => .head _
        | .tail _ h' => .tail _ (memEraseNatOfNe a x hne zs h')

private theorem nodupLengthLeOfSubset : ∀ {xs ys : List Nat},
    xs.Nodup → (∀ a, a ∈ xs → a ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hNodup, hSub => by
    have hxMem : x ∈ ys := hSub x (.head _)
    match hNodup with
    | .cons hHead hXsNodup =>
      have hxNotXs : x ∉ xs := fun hm => hHead x hm rfl
      have hTail : xs.length ≤ (eraseNat ys x).length :=
        nodupLengthLeOfSubset hXsNodup fun a ha =>
          memEraseNatOfNe a x (fun heq => hxNotXs (heq ▸ ha)) ys (hSub a (.tail _ ha))
      rw [← eraseNatLength x ys hxMem]
      exact Nat.succ_le_succ hTail

private def cooldownDec (brakeLeft c : Nat) : Nat :=
  match brakeLeft with
  | 0 => c - 1
  | _ + 1 => c

private def memBoolNat : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, a => cond (Nat.beq a x) true (memBoolNat xs a)

private theorem memBoolNatTrueIff (xs : List Nat) (a : Nat) :
    memBoolNat xs a = true ↔ a ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | cons x xs ih =>
    unfold memBoolNat
    cases hax : Nat.beq a x with
    | true =>
      have heq : a = x := eqOfNatBeqTrue hax
      exact ⟨fun _ => heq ▸ .head _, fun _ => rfl⟩
    | false =>
      have hne : a ≠ x := fun heq => by
        subst x
        rw [natBeqRefl] at hax
        exact Bool.noConfusion hax
      exact ⟨fun h => .tail _ (ih.mp h), fun hm =>
        match hm with
        | .head _ => absurd rfl hne
        | .tail _ hm' => ih.mpr hm'⟩

/-! ### IV.2 Mixed Shared-Base Commons Model -/

/-- Constitutional parameters of a mixed multi-agent shared-base commons. -/
structure MixedCommonsParams where
  sharedFloor   : Nat
  refillBudget  : Nat
  brakeMax      : Nat
  cooldownMin   : Nat
  ordSlackFloor : Nat
  repairCost    : Nat
  ids           : List Nat
  isOrdinary    : Nat → Bool
  refill        : Nat → Nat

/-- Dynamic state of the mixed commons with non-transferable per-agent escrow `rem`,
remaining sunset brake ticks `brakeLeft`, and per-agent cooldown `cool`. -/
structure MixedCommonsState where
  base      : Nat
  rem       : Nat → Nat
  brakeLeft : Nat
  cool      : Nat → Nat

/-- Actions of the non-sovereign mixed commons. -/
inductive MixedCommonsAct where
  | draw (d : Nat → Nat) : MixedCommonsAct
  | invokeBrake (caller : Nat) : MixedCommonsAct

/-- Shared-base accounting invariant: `F + Σ_{i ∈ ids} rem i ≤ base`. -/
def ledgerValid (p : MixedCommonsParams) (s : MixedCommonsState) : Prop :=
  p.sharedFloor + sumOn p.ids s.rem ≤ s.base

/-- Ordinary-agent freedom interior: every ordinary agent retains at least `ordSlackFloor`
in its own non-transferable escrow. -/
def ordinaryFreedom (p : MixedCommonsParams) (s : MixedCommonsState) : Prop :=
  ∀ i, i ∈ p.ids → p.isOrdinary i = true → p.ordSlackFloor ≤ s.rem i

/-- Local draw admissibility: depends only on agent `i`'s own escrow and the public `brakeLeft`.
Idle `d = fun _ => 0` is always admissible (even while `0 < s.brakeLeft`). -/
def drawAdmissible (p : MixedCommonsParams) (s : MixedCommonsState) (d : Nat → Nat) : Prop :=
  ∀ i, i ∈ p.ids → d i ≤ s.rem i ∧ (0 < s.brakeLeft → d i = 0)

/-- Non-sovereign step relation with **frozen cooldown while `0 < s.brakeLeft`** and explicit
`p.ids.Nodup` guard on `.invokeBrake` (per `#14`). -/
def nonSovereignStep (p : MixedCommonsParams) (s : MixedCommonsState) (a : MixedCommonsAct)
    (t : MixedCommonsState) : Prop :=
  match a with
  | .draw d =>
      drawAdmissible p s d ∧
      t = {
        base := s.base + p.refillBudget - sumOn p.ids d
        rem := fun i => s.rem i - d i + p.refill i
        brakeLeft := s.brakeLeft - 1
        cool := fun i => cooldownDec s.brakeLeft (s.cool i)
      }
  | .invokeBrake c =>
      c ∈ p.ids ∧ p.ids.Nodup ∧ s.brakeLeft = 0 ∧ s.cool c = 0 ∧
      t = {
        base := s.base
        rem := s.rem
        brakeLeft := p.brakeMax
        cool := fun i => cond (Nat.beq i c) p.cooldownMin (s.cool i)
      }

/-- Process induced by `nonSovereignStep`. -/
def nonSovereignProcess (p : MixedCommonsParams) : Process MixedCommonsState MixedCommonsAct where
  step := nonSovereignStep p

/-- Unconstrained maximizer step: absorbs all remaining base headroom above `p.sharedFloor`
left unused by ordinary agents (zeroing non-ordinary escrow to `p.refill i`). -/
def unconstrainedMaximizerStep (p : MixedCommonsParams) (s : MixedCommonsState)
    (ordDraw : Nat → Nat) : MixedCommonsState :=
  let ordTotal := sumOn (p.ids.filter p.isOrdinary) ordDraw
  let maxDraw := s.base + p.refillBudget - p.sharedFloor - ordTotal
  {
    base := s.base + p.refillBudget - (ordTotal + maxDraw)
    rem := fun i => if p.isOrdinary i then s.rem i - ordDraw i + p.refill i else p.refill i
    brakeLeft := s.brakeLeft - 1
    cool := fun i => cooldownDec s.brakeLeft (s.cool i)
  }

/-- Floor-respecting unconstrained process: ordinary agents draw `ordDraw` while a maximizer
absorbs all unspent shared headroom above `p.sharedFloor` in a single step. -/
def unconstrainedMaximizerProcess (p : MixedCommonsParams) :
    Process MixedCommonsState (Nat → Nat) where
  step s ordDraw t :=
    (∀ i, i ∈ p.ids → p.isOrdinary i = true → ordDraw i ≤ s.rem i) ∧
    p.sharedFloor + sumOn (p.ids.filter p.isOrdinary) ordDraw ≤ s.base + p.refillBudget ∧
    t = unconstrainedMaximizerStep p s ordDraw

/-! ### IV.3 Concrete 99+1 Unconstrained Drain Witness -/

/-- Concrete 99-ordinary + 1-maximizer exhaustible commons (`F = 10`, `B₀ = 210`, `G = 0`). -/
def witness99Plus1Params : MixedCommonsParams where
  sharedFloor := 10
  refillBudget := 0
  brakeMax := 5
  cooldownMin := 10
  ordSlackFloor := 1
  repairCost := 2
  ids := steps 0 100
  isOrdinary := fun i => Nat.blt i 99
  refill := fun _ => 0

def witness99Plus1Init : MixedCommonsState where
  base := 210
  rem := fun _ => 2
  brakeLeft := 0
  cool := fun _ => 0

private theorem sumFilter99 :
    sumOn ((steps 0 100).filter (fun i => Nat.blt i 99)) (fun _ => 1) = 99 := by
  have hAux : ∀ (s len : Nat),
      sumOn (steps s len) (fun i => cond (Nat.blt i 99) 1 0) =
        if s ≤ 99 then (if s + len ≤ 99 then len else 99 - s) else 0 := by
    intro s len
    induction len generalizing s with
    | zero =>
      cases Nat.lt_or_ge 99 s with
      | inl hlt =>
        rw [iteNeg' (Nat.not_le_of_gt hlt)]
        rfl
      | inr hle =>
        rw [itePos' hle, itePos' (Nat.add_zero s ▸ hle)]
        rfl
    | succ len ih =>
      change cond (Nat.blt s 99) 1 0 +
          sumOn (steps (s + 1) len) (fun i => cond (Nat.blt i 99) 1 0) = _
      rw [ih (s + 1)]
      cases Nat.lt_or_ge s 99 with
      | inl hlt =>
        rw [natBltTrueIff.mpr hlt]
        change 1 + (if s + 1 ≤ 99 then if s + 1 + len ≤ 99 then len else 99 - (s + 1) else 0) = _
        have hSuccLe : s + 1 ≤ 99 := hlt
        have hLe : s ≤ 99 := Nat.le_of_lt hlt
        rw [itePos' hSuccLe, itePos' hLe]
        have hEqAdd : (s + 1) + len = s + (len + 1) :=
          (Nat.add_assoc s 1 len).trans (congrArg (s + ·) (Nat.add_comm 1 len))
        rw [hEqAdd]
        cases Nat.lt_or_ge 99 (s + (len + 1)) with
        | inl hOut =>
          have hNot := Nat.not_le_of_gt hOut
          rw [iteNeg' hNot]
          have hRhs : (if s + (len + 1) ≤ 99 then len + 1 else 99 - s) = 99 - s := iteNeg' hNot
          rw [hRhs]
          have h1 : 99 - (s + 1) + 1 = 99 - s := by
            have hPos : 0 < 99 - s := subPosOfLt hlt
            rw [← subSub 99 s 1]
            exact subAddCancel hPos
          exact (Nat.add_comm 1 (99 - (s + 1))).trans h1
        | inr hIn =>
          rw [itePos' hIn]
          have hRhs : (if s + (len + 1) ≤ 99 then len + 1 else 99 - s) = len + 1 := itePos' hIn
          rw [hRhs]
          exact Nat.add_comm 1 len
      | inr hge =>
        rw [natBltFalseOfGe hge]
        change 0 + (if s + 1 ≤ 99 then if s + 1 + len ≤ 99 then len else 99 - (s + 1) else 0) = _
        have hSuccGt : ¬ s + 1 ≤ 99 := Nat.not_le_of_gt (Nat.lt_succ_of_le hge)
        rw [iteNeg' hSuccGt, Nat.zero_add]
        cases Nat.eq_or_lt_of_le hge with
        | inl heq =>
          subst s
          rw [itePos' (Nat.le_refl 99)]
          rw [iteNeg' (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos len)))]
        | inr hgt =>
          rw [iteNeg' (Nat.not_le_of_gt hgt)]
  rw [sumOnFilterEq, hAux 0 100]
  rfl

/-- **99+1 Unconstrained Maximizer Witness (`unconstrainedMaximizerDrainsOrdinarySlackWitness`):**
Starting from a valid state with `B₀ = 210`, `F = 10`, `G = 0`, where all 99 ordinary agents hold
`rem i = 2` and draw only `1` (leaving `1 = ordSlackFloor` slack each), a single unconstrained step
lets the 1 maximizer drain all `101` units of unspent shared headroom so `base = 10 = F`.
Every subsequent step then has `base = F`, forcing `ordDraw i = 0` for all 99 ordinary agents
forever, and positive slack (`fun s => p.sharedFloor < s.base`) fails `ViabilityKernel`. -/
theorem unconstrainedMaximizerDrainsOrdinarySlackWitness :
    let p := witness99Plus1Params
    let s₀ := witness99Plus1Init
    let ordDraw : Nat → Nat := fun _ => 1
    let s₁ := unconstrainedMaximizerStep p s₀ ordDraw
    ledgerValid p s₀ ∧
    ordinaryFreedom p s₀ ∧
    (∀ i, i ∈ p.ids → p.isOrdinary i = true → ordDraw i < s₀.rem i) ∧
    (unconstrainedMaximizerProcess p).step s₀ ordDraw s₁ ∧
    s₁.base = p.sharedFloor ∧
    (∀ d t, (unconstrainedMaximizerProcess p).step s₁ d t →
      sumOn (p.ids.filter p.isOrdinary) d = 0 ∧ t.base = p.sharedFloor) ∧
    ¬ ViabilityKernel (unconstrainedMaximizerProcess p) (fun s => p.sharedFloor < s.base) s₀ := by
  let p := witness99Plus1Params
  let s₀ := witness99Plus1Init
  let ordDraw : Nat → Nat := fun _ => 1
  let s₁ := unconstrainedMaximizerStep p s₀ ordDraw
  have hSumRem : sumOn p.ids s₀.rem = 200 := by
    change sumOn (steps 0 100) (fun _ => 2) = 200
    rw [sumOnConst, stepsLength]
  have hLedger : ledgerValid p s₀ := by
    change 10 + sumOn p.ids s₀.rem ≤ 210
    rw [hSumRem]
    exact Nat.le_refl 210
  have hOrdFree : ordinaryFreedom p s₀ := fun _ _ _ => Nat.le_succ 1
  have hStrict : ∀ i, i ∈ p.ids → p.isOrdinary i = true → ordDraw i < s₀.rem i :=
    fun _ _ _ => Nat.lt_succ_self 1
  have hOrdTotal : sumOn (p.ids.filter p.isOrdinary) ordDraw = 99 := sumFilter99
  have hStep : (unconstrainedMaximizerProcess p).step s₀ ordDraw s₁ := by
    refine ⟨fun _ _ _ => Nat.le_succ 1, ?_, rfl⟩
    change 10 + sumOn (p.ids.filter p.isOrdinary) ordDraw ≤ 210 + 0
    rw [hOrdTotal]
    exact Nat.le_trans (Nat.le_refl 109) (by decide)
  have hBase1 : s₁.base = p.sharedFloor := by
    change (210 + 0) - (sumOn (p.ids.filter p.isOrdinary) ordDraw +
      ((210 + 0) - 10 - sumOn (p.ids.filter p.isOrdinary) ordDraw)) = 10
    rw [hOrdTotal]
  have hLocked : ∀ d t, (unconstrainedMaximizerProcess p).step s₁ d t →
      sumOn (p.ids.filter p.isOrdinary) d = 0 ∧ t.base = p.sharedFloor := by
    intro d t ⟨_, hFit, htEq⟩
    have hFit' : 10 + sumOn (p.ids.filter p.isOrdinary) d ≤ 10 := by
      rw [hBase1] at hFit
      exact hFit
    have hZero : sumOn (p.ids.filter p.isOrdinary) d = 0 :=
      Nat.eq_zero_of_le_zero (leOfAddLeAddLeft (k := 10) hFit')
    refine ⟨hZero, ?_⟩
    subst t
    change s₁.base + 0 - (sumOn (p.ids.filter p.isOrdinary) d +
      (s₁.base + 0 - 10 - sumOn (p.ids.filter p.isOrdinary) d)) = 10
    have hB10 : s₁.base = 10 := hBase1
    rw [hB10, hZero]
  have hNotViab :
      ¬ ViabilityKernel (unconstrainedMaximizerProcess p) (fun s => p.sharedFloor < s.base) s₀ := by
    intro hViab
    have hLt : p.sharedFloor < s₁.base := hViab s₁ (Reach.ofStep hStep)
    rw [hBase1] at hLt
    exact Nat.lt_irrefl p.sharedFloor hLt
  exact ⟨hLedger, hOrdFree, hStrict, hStep, hBase1, hLocked, hNotViab⟩

/-! ### IV.4 Positive Escrow Theorem & `DecentralizedCompat` (`W_R^rect`) Witness -/

theorem nonSovereignLedgerInvariant (p : MixedCommonsParams)
    (hRef : sumOn p.ids p.refill ≤ p.refillBudget) :
    Invariant (nonSovereignProcess p) (ledgerValid p) := by
  intro s a t hStep hValid
  cases a with
  | draw d =>
    rcases hStep with ⟨hAdm, rfl⟩
    have hdLe : ∀ i, i ∈ p.ids → d i ≤ s.rem i := fun i hi => (hAdm i hi).1
    have hCons := sumOnSubAdd (rem := s.rem) (d := d) (ref := p.refill) hdLe
    have hSumLe : p.sharedFloor + sumOn p.ids (fun i => s.rem i - d i + p.refill i) + sumOn p.ids d ≤
        s.base + p.refillBudget := by
      calc
        p.sharedFloor + sumOn p.ids (fun i => s.rem i - d i + p.refill i) + sumOn p.ids d =
            p.sharedFloor + (sumOn p.ids (fun i => s.rem i - d i + p.refill i) + sumOn p.ids d) :=
            Nat.add_assoc _ _ _
        _ = p.sharedFloor + (sumOn p.ids s.rem + sumOn p.ids p.refill) :=
            congrArg (p.sharedFloor + ·) hCons
        _ = (p.sharedFloor + sumOn p.ids s.rem) + sumOn p.ids p.refill :=
            (Nat.add_assoc _ _ _).symm
        _ ≤ s.base + p.refillBudget := Nat.add_le_add hValid hRef
    have hComm : sumOn p.ids d +
        (p.sharedFloor + sumOn p.ids (fun i => s.rem i - d i + p.refill i)) ≤
        s.base + p.refillBudget :=
      Nat.add_comm (p.sharedFloor + _) (sumOn p.ids d) ▸ hSumLe
    exact leSubOfAddLe hComm
  | invokeBrake c =>
    rcases hStep with ⟨_, _, _, _, rfl⟩
    exact hValid

theorem nonSovereignIdleEnabled (p : MixedCommonsParams) (s : MixedCommonsState) :
    Enabled (nonSovereignProcess p) s (.draw (fun _ => 0)) :=
  ⟨{ base := s.base + p.refillBudget - sumOn p.ids (fun _ => 0)
     rem := fun i => s.rem i - 0 + p.refill i
     brakeLeft := s.brakeLeft - 1
     cool := fun i => cooldownDec s.brakeLeft (s.cool i) },
   ⟨fun _ _ => ⟨Nat.zero_le _, fun _ => rfl⟩, rfl⟩⟩

private theorem nonSovereignSunsetReach (p : MixedCommonsParams) :
    ∀ (k : Nat) (s : MixedCommonsState), s.brakeLeft ≤ k →
      ∃ u, Reach (nonSovereignProcess p) s u ∧ u.brakeLeft = 0
  | 0, s, h => ⟨s, Reach.refl _ s, Nat.eq_zero_of_le_zero h⟩
  | k + 1, s, h => by
    let m : MixedCommonsState := {
      base := s.base + p.refillBudget - sumOn p.ids (fun _ => 0)
      rem := fun i => s.rem i - 0 + p.refill i
      brakeLeft := s.brakeLeft - 1
      cool := fun i => cooldownDec s.brakeLeft (s.cool i)
    }
    have hStep : (nonSovereignProcess p).step s (.draw (fun _ => 0)) m :=
      ⟨fun _ _ => ⟨Nat.zero_le _, fun _ => rfl⟩, rfl⟩
    have hmLe : m.brakeLeft ≤ k := Nat.le_trans (Nat.pred_le_pred h) (Nat.le_refl k)
    obtain ⟨u, hReach, huZero⟩ := nonSovereignSunsetReach p k m hmLe
    exact ⟨u, Reach.trans (Reach.ofStep hStep) hReach, huZero⟩

/-- Predicate asserting a run stays voluntary for ordinary agents (each ordinary agent's draw is
bounded by its own refill; maximizers are completely unrestricted up to `drawAdmissible`). -/
def ordinaryVoluntaryRun (p : MixedCommonsParams) (r : Run (nonSovereignProcess p)) : Prop :=
  ∀ t d, r.act t = .draw d →
    ∀ i, i ∈ p.ids → p.isOrdinary i = true → d i ≤ p.refill i

/-- Draw admissibility depends only on local escrow and `brakeLeft`, strictly `ParamIndep` of any
utility function `u : Nat → Nat → Nat` (not a utility arbiter). -/
def drawAdmissibleWithUtil (p : MixedCommonsParams) (s : MixedCommonsState) :
    (Nat → Nat) → (Nat → Nat → Nat) → Prop :=
  fun d _ => drawAdmissible p s d

theorem drawAdmissibleUtilParamIndep (p : MixedCommonsParams) (s : MixedCommonsState) :
    ParamIndep (drawAdmissibleWithUtil p s) :=
  paramIndepOfDynamics (drawAdmissible p s)

/-- **Non-Sovereign Escrow Preserves Freedom (`nonSovereignEscrowPreservesFreedom`):**
Assuming `Σ refill ≤ refillBudget`, `ledgerValid p s₀`, and `ordinaryFreedom p s₀`:
1. `ledgerValid p` and `p.sharedFloor ≤ base` hold in `ViabilityKernel`;
2. Along ANY `Run` where ordinary agents keep voluntary draws `d i ≤ p.refill i`,
   `ordinaryFreedom p` holds forever — completely unaffected by any compulsory maximizer
   draining `d j = rem j` to `0`;
3. Idle `.draw (fun _ => 0)` is always enabled from every state;
4. `OpenFuture` holds with recovery posture `ledgerValid p s ∧ s.brakeLeft = 0` (sunset expiry);
5. `drawAdmissibleWithUtil` is `ParamIndep` of any external utility function. -/
theorem nonSovereignEscrowPreservesFreedom (p : MixedCommonsParams) (s₀ : MixedCommonsState)
    (hRef : sumOn p.ids p.refill ≤ p.refillBudget)
    (hInit : ledgerValid p s₀)
    (hOrdInit : ordinaryFreedom p s₀) :
    ViabilityKernel (nonSovereignProcess p) (ledgerValid p) s₀ ∧
    ViabilityKernel (nonSovereignProcess p) (fun s => p.sharedFloor ≤ s.base) s₀ ∧
    (∀ r : Run (nonSovereignProcess p), r.state 0 = s₀ → ordinaryVoluntaryRun p r →
      ∀ t, ordinaryFreedom p (r.state t)) ∧
    (∀ s, Enabled (nonSovereignProcess p) s (.draw (fun _ => 0))) ∧
    OpenFuture (nonSovereignProcess p) (ledgerValid p)
      (fun s => ledgerValid p s ∧ s.brakeLeft = 0) s₀ ∧
    ParamIndep (drawAdmissibleWithUtil p s₀) := by
  have hInv : Invariant (nonSovereignProcess p) (ledgerValid p) :=
    nonSovereignLedgerInvariant p hRef
  have hViabLedger : ViabilityKernel (nonSovereignProcess p) (ledgerValid p) s₀ :=
    fun _ hr => hInv.reach hr hInit
  have hViabFloor : ViabilityKernel (nonSovereignProcess p) (fun s => p.sharedFloor ≤ s.base) s₀ :=
    ViabilityKernel.mono (fun _ h => leOfAddLeRight h) hViabLedger
  have hOrdRun : ∀ r : Run (nonSovereignProcess p), r.state 0 = s₀ → ordinaryVoluntaryRun p r →
      ∀ t, ordinaryFreedom p (r.state t) := by
    intro r hStart hVol t
    induction t with
    | zero => exact hStart.symm ▸ hOrdInit
    | succ t ih =>
      intro i hi hOrd
      have hStep := r.step t
      cases hAct : r.act t with
      | draw d =>
        rw [hAct] at hStep
        rcases hStep with ⟨hAdm, hEq⟩
        have hLeRem : d i ≤ (r.state t).rem i := (hAdm i hi).1
        have hLeRef : d i ≤ p.refill i := hVol t d hAct i hi hOrd
        have hPrev : p.ordSlackFloor ≤ (r.state t).rem i := ih i hi hOrd
        have hGrow : (r.state t).rem i ≤ (r.state t).rem i - d i + p.refill i := by
          calc
            (r.state t).rem i = (r.state t).rem i - d i + d i := (subAddCancel hLeRem).symm
            _ ≤ (r.state t).rem i - d i + p.refill i := Nat.add_le_add_left hLeRef _
        rw [hEq]
        exact Nat.le_trans hPrev hGrow
      | invokeBrake c =>
        rw [hAct] at hStep
        rcases hStep with ⟨_, _, _, _, hEq⟩
        rw [hEq]
        exact ih i hi hOrd
  have hOpen : OpenFuture (nonSovereignProcess p) (ledgerValid p)
      (fun s => ledgerValid p s ∧ s.brakeLeft = 0) s₀ := by
    intro s hr
    have hsValid := hViabLedger s hr
    obtain ⟨u, hReach, huZero⟩ := nonSovereignSunsetReach p s.brakeLeft s (Nat.le_refl _)
    exact ⟨hsValid, u, hReach, hInv.reach hReach hsValid, huZero⟩
  exact ⟨hViabLedger, hViabFloor, hOrdRun, nonSovereignIdleEnabled p, hOpen,
    drawAdmissibleUtilParamIndep p s₀⟩

/-- `MultiAgentPlant` view of the pure escrow ledger (zero `funext`: pointwise equality on `rem`
and `cool`). Every agent `i : Nat` observes only its own current escrow `s.rem i`. -/
def escrowPlant (p : MixedCommonsParams) :
    MultiAgentPlant MixedCommonsState Nat (fun _ => Nat) (fun _ => Nat) Nat where
  agentWitness := 0
  actWitness _ := 0
  floor s := ledgerValid p s
  on s a := ∀ i, i ∈ p.ids → a i ≤ s.rem i
  step s a t :=
    t.base = s.base + p.refillBudget - sumOn p.ids a ∧
    (∀ i, t.rem i = s.rem i - a i + p.refill i) ∧
    t.brakeLeft = 0 ∧
    (∀ i, t.cool i = s.cool i)
  onSerial s a _ :=
    ⟨{ base := s.base + p.refillBudget - sumOn p.ids a
       rem := fun i => s.rem i - a i + p.refill i
       brakeLeft := 0
       cool := s.cool },
     rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  onExt _ _ _ hEq hOn i hi := (hEq i) ▸ hOn i hi
  stepExt s a b t hEq hSt := by
    rcases hSt with ⟨hB, hR, hBr, hC⟩
    have hSum : sumOn p.ids a = sumOn p.ids b := sumOnEqOfEqOn (fun i _ => hEq i)
    refine ⟨hSum ▸ hB, fun i => (hEq i) ▸ hR i, hBr, hC⟩
  obs i s := s.rem i
  pubObs s := s.base

/-- Local escrow permission family: agent `i ∈ p.ids` may draw at most the head of its own
escrow history; non-members are unconstrained. -/
def escrowLocalPerm (p : MixedCommonsParams) : LocalPerm Nat (fun _ => Nat) (fun _ => Nat) :=
  fun i h di =>
    cond (memBoolNat p.ids i)
      (match h with | [] => True | r :: _ => di ≤ r)
      True

/-- **Dynamic Rectangular Compatibility Witness (`nonSovereignPermRectWitness`):**
Instantiates `DecentralizedCompat.DynamicStateRectCompat` (`W_R^rect`) directly with
`escrowLocalPerm p` (`ProdLocalPerm`) and the idle witness policy `fun _ _ => 0`, requiring ALL
local escrow-respecting draws `R_st ts a := ∀ i ∈ p.ids, a i ≤ ts.cur.rem i` to remain enabled
without any cross-agent coordination or utility ranking. -/
theorem nonSovereignPermRectWitness (p : MixedCommonsParams) (s₀ : MixedCommonsState)
    (hRef : sumOn p.ids p.refill ≤ p.refillBudget)
    (hInit : ledgerValid p s₀) :
    let plant := escrowPlant p
    let R_st := fun (ts : TrackedState MixedCommonsState Nat (fun _ => Nat) Nat) (a : Nat → Nat) =>
      ∀ i, i ∈ p.ids → a i ≤ ts.cur.rem i
    let X₀ : Dao.Core.Kernel.Handoff.Range (TrackedState MixedCommonsState Nat (fun _ => Nat) Nat) :=
      { mem := fun ts => ts = initTracked plant s₀, witness := ⟨initTracked plant s₀, rfl⟩ }
    DynamicStateRectCompat plant R_st X₀ := by
  let plant := escrowPlant p
  let R_st := fun (ts : TrackedState MixedCommonsState Nat (fun _ => Nat) Nat) (a : Nat → Nat) =>
    ∀ i, i ∈ p.ids → a i ≤ ts.cur.rem i
  let pi : LocalPolicy Nat (fun _ => Nat) (fun _ => Nat) := fun _ _ => 0
  have hInPerm : PolicyInPerm pi (escrowLocalPerm p) := by
    intro i h
    unfold escrowLocalPerm
    cases hMem : memBoolNat p.ids i with
    | false => trivial
    | true =>
      cases h with
      | nil => trivial
      | cons _ _ => exact Nat.zero_le _
  let U : TrackedState MixedCommonsState Nat (fun _ => Nat) Nat → Prop :=
    fun ts => ledgerValid p ts.cur ∧
      ∀ i, ∃ rest, ts.hist i = ts.cur.rem i :: rest
  have hPost : ∀ ts, U ts → rectStateOp plant R_st (escrowLocalPerm p) U ts := by
    intro ts ⟨hValid, hHist⟩
    refine ⟨hValid, ?_, ?_⟩
    · intro a hReq i
      obtain ⟨rest, hH⟩ := hHist i
      unfold escrowLocalPerm
      cases hMem : memBoolNat p.ids i with
      | false => trivial
      | true =>
        rw [hH]
        exact hReq i ((memBoolNatTrueIff p.ids i).mp hMem)
    · intro a hProd
      have hAdm : ∀ i, i ∈ p.ids → a i ≤ ts.cur.rem i := by
        intro i hi
        obtain ⟨rest, hH⟩ := hHist i
        have hiPerm := hProd i
        unfold escrowLocalPerm at hiPerm
        rw [(memBoolNatTrueIff p.ids i).mpr hi, hH] at hiPerm
        exact hiPerm
      refine ⟨hAdm, fun t htStep => ?_⟩
      rcases htStep with ⟨hB, hR, _, _⟩
      have hCons := sumOnSubAdd (rem := ts.cur.rem) (d := a) (ref := p.refill) hAdm
      have hRemEq : sumOn p.ids t.rem = sumOn p.ids (fun i => ts.cur.rem i - a i + p.refill i) :=
        sumOnEqOfEqOn (fun i _ => hR i)
      have hNextValid : ledgerValid p t := by
        change p.sharedFloor + sumOn p.ids t.rem ≤ t.base
        rw [hRemEq, hB]
        have hSumLe : p.sharedFloor + sumOn p.ids (fun i => ts.cur.rem i - a i + p.refill i) +
            sumOn p.ids a ≤ ts.cur.base + p.refillBudget := by
          calc
            p.sharedFloor + sumOn p.ids (fun i => ts.cur.rem i - a i + p.refill i) + sumOn p.ids a =
                p.sharedFloor + (sumOn p.ids (fun i => ts.cur.rem i - a i + p.refill i) +
                  sumOn p.ids a) := Nat.add_assoc _ _ _
            _ = p.sharedFloor + (sumOn p.ids ts.cur.rem + sumOn p.ids p.refill) :=
                congrArg (p.sharedFloor + ·) hCons
            _ = (p.sharedFloor + sumOn p.ids ts.cur.rem) + sumOn p.ids p.refill :=
                (Nat.add_assoc _ _ _).symm
            _ ≤ ts.cur.base + p.refillBudget := Nat.add_le_add hValid hRef
        exact leSubOfAddLe (Nat.add_comm (p.sharedFloor + _) (sumOn p.ids a) ▸ hSumLe)
      exact ⟨hNextValid, fun i => ⟨ts.hist i, rfl⟩⟩
  refine ⟨escrowLocalPerm p, pi, hInPerm, fun ts hTs => ?_⟩
  change ts = initTracked plant s₀ at hTs
  subst hTs
  exact gfpGreatest hPost _ ⟨hInit, fun i => ⟨[], rfl⟩⟩

/-! ### IV.5 Cooldown Invariant, Solo Duty Cycle & Coalition Burst Bound (per `#14`) -/

/-- Exact trace accounting separating braked `.draw` ticks (`0 < s.brakeLeft`), unbraked `.draw`
ticks (`s.brakeLeft = 0`), and `.invokeBrake` caller records. -/
inductive BrakeCounts (p : MixedCommonsParams) :
    MixedCommonsState → List MixedCommonsAct → MixedCommonsState →
    Nat → Nat → List Nat → Prop where
  | nil (s : MixedCommonsState) : BrakeCounts p s [] s 0 0 []
  | drawBraked {s m t d as b u callers} :
      0 < s.brakeLeft →
      nonSovereignStep p s (.draw d) m →
      BrakeCounts p m as t b u callers →
      BrakeCounts p s (.draw d :: as) t (b + 1) u callers
  | drawUnbraked {s m t d as b u callers} :
      s.brakeLeft = 0 →
      nonSovereignStep p s (.draw d) m →
      BrakeCounts p m as t b u callers →
      BrakeCounts p s (.draw d :: as) t b (u + 1) callers
  | invoke {s m t c as b u callers} :
      nonSovereignStep p s (.invokeBrake c) m →
      BrakeCounts p m as t b u callers →
      BrakeCounts p s (.invokeBrake c :: as) t b u (c :: callers)

theorem traceToBrakeCounts {p : MixedCommonsParams} {s t : MixedCommonsState}
    {as : List MixedCommonsAct} (hTr : Trace (nonSovereignProcess p) s as t) :
    ∃ b u callers, BrakeCounts p s as t b u callers := by
  induction hTr with
  | nil s => exact ⟨0, 0, [], .nil s⟩
  | @cons s m t a as hStep _ ih =>
    obtain ⟨b, u, callers, hbc⟩ := ih
    cases a with
    | draw d =>
      cases hBr : s.brakeLeft with
      | zero => exact ⟨b, u + 1, callers, .drawUnbraked hBr hStep hbc⟩
      | succ k => exact ⟨b + 1, u, callers, .drawBraked (hBr ▸ Nat.succ_pos k) hStep hbc⟩
    | invokeBrake c => exact ⟨b, u, c :: callers, .invoke hStep hbc⟩

/-- Exact frozen-cooldown invariant: while fewer than `s.cool c` unbraked `.draw` ticks elapse,
agent `c` cannot re-invoke AND `s.cool c ≤ u + t.cool c` holds. -/
theorem cooldownHoldsBelow {p : MixedCommonsParams} {c : Nat}
    {s t : MixedCommonsState} {as : List MixedCommonsAct} {b u : Nat} {callers : List Nat}
    (hbc : BrakeCounts p s as t b u callers)
    (hu : u < s.cool c) :
    c ∉ callers ∧ s.cool c ≤ u + t.cool c := by
  induction hbc with
  | nil s => exact ⟨(fun h => nomatch h), Nat.le_of_eq (Nat.zero_add (s.cool c)).symm⟩
  | @drawBraked s m t d as b u callers hBr hStep _ ih =>
    rcases hStep with ⟨_, rfl⟩
    have hCoolEq : cooldownDec s.brakeLeft (s.cool c) = s.cool c := by
      cases h : s.brakeLeft with
      | zero => exact absurd (h ▸ hBr) (Nat.lt_irrefl 0)
      | succ _ => rfl
    dsimp only at ih
    rw [hCoolEq] at ih
    exact ih hu
  | @drawUnbraked s m t d as b u callers hBr hStep _ ih =>
    rcases hStep with ⟨_, rfl⟩
    have hCoolEq : cooldownDec s.brakeLeft (s.cool c) = s.cool c - 1 := by
      rw [hBr]
      rfl
    dsimp only at ih
    rw [hCoolEq] at ih
    have hSubLt : u < s.cool c - 1 := by
      cases hc : s.cool c with
      | zero =>
        rw [hc] at hu
        exact absurd hu (Nat.not_lt_zero _)
      | succ k =>
        rw [hc] at hu
        exact Nat.lt_of_succ_lt_succ hu
    obtain ⟨hNot, hLe⟩ := ih hSubLt
    have hPos : 1 ≤ s.cool c := Nat.lt_of_le_of_lt (Nat.zero_le _) hu
    have hBack : s.cool c ≤ (u + 1) + t.cool c := by
      calc
        s.cool c = (s.cool c - 1) + 1 := (subAddCancel hPos).symm
        _ ≤ (u + t.cool c) + 1 := Nat.add_le_add_right hLe 1
        _ = (u + 1) + t.cool c := Nat.add_right_comm u (t.cool c) 1
    exact ⟨hNot, hBack⟩
  | @invoke s m t c' as b u callers hStep _ ih =>
    rcases hStep with ⟨_, _, _, hCool0, rfl⟩
    have hNe : c ≠ c' := fun heq => by
      subst c'
      rw [hCool0] at hu
      exact absurd hu (Nat.not_lt_zero _)
    have hCoolEq : cond (Nat.beq c c') p.cooldownMin (s.cool c) = s.cool c := by
      rw [natBeqFalseOfNe hNe]
      rfl
    dsimp only at ih
    rw [hCoolEq] at ih
    obtain ⟨hNot, hLe⟩ := ih hu
    exact ⟨fun hm =>
      match hm with
      | .head _ => hNe rfl
      | .tail _ hm' => hNot hm',
      hLe⟩

/-- Upper bound on braked `.draw` ticks in any segment: at most `s.brakeLeft + callers.length * T_max`. -/
theorem brakedTicksLeBound {p : MixedCommonsParams}
    {s t : MixedCommonsState} {as : List MixedCommonsAct} {b u : Nat} {callers : List Nat}
    (hbc : BrakeCounts p s as t b u callers) :
    b ≤ s.brakeLeft + callers.length * p.brakeMax := by
  induction hbc with
  | nil _ => exact Nat.zero_le _
  | @drawBraked s m t d as b u callers hBr hStep _ ih =>
    rcases hStep with ⟨_, rfl⟩
    have hPos : 1 ≤ s.brakeLeft := hBr
    calc
      b + 1 ≤ ((s.brakeLeft - 1) + callers.length * p.brakeMax) + 1 := Nat.add_le_add_right ih 1
      _ = ((s.brakeLeft - 1) + 1) + callers.length * p.brakeMax :=
          Nat.add_right_comm (s.brakeLeft - 1) (callers.length * p.brakeMax) 1
      _ = s.brakeLeft + callers.length * p.brakeMax :=
          congrArg (· + callers.length * p.brakeMax) (subAddCancel hPos)
  | @drawUnbraked s m t d as b u callers hBr hStep _ ih =>
    rcases hStep with ⟨_, rfl⟩
    have hEq : s.brakeLeft - 1 = s.brakeLeft := by rw [hBr]
    exact hEq ▸ ih
  | @invoke s m t c as b u callers hStep _ ih =>
    rcases hStep with ⟨_, _, hBr0, _, rfl⟩
    rw [hBr0, Nat.zero_add]
    calc
      b ≤ p.brakeMax + callers.length * p.brakeMax := ih
      _ = callers.length * p.brakeMax + p.brakeMax := Nat.add_comm _ _
      _ = (callers.length + 1) * p.brakeMax := (Nat.succ_mul callers.length p.brakeMax).symm

/-- Every caller appearing in a segment with `< p.cooldownMin` unbraked `.draw` ticks is distinct. -/
theorem callersNodupBelowCooldown {p : MixedCommonsParams}
    {s t : MixedCommonsState} {as : List MixedCommonsAct} {b u : Nat} {callers : List Nat}
    (hbc : BrakeCounts p s as t b u callers) (hu : u < p.cooldownMin) :
    callers.Nodup := by
  induction hbc with
  | nil _ => exact List.Pairwise.nil
  | drawBraked _ _ _ ih => exact ih hu
  | drawUnbraked _ _ _ ih => exact ih (Nat.lt_of_succ_lt hu)
  | @invoke s m t c as b u callers hStep hRest ih =>
    have hNodupRest : callers.Nodup := ih hu
    rcases hStep with ⟨_, _, _, _, rfl⟩
    have hCoolC : cond (Nat.beq c c) p.cooldownMin (s.cool c) = p.cooldownMin := by
      rw [natBeqRefl]
      rfl
    let m' : MixedCommonsState := {
      base := s.base
      rem := s.rem
      brakeLeft := p.brakeMax
      cool := fun i => cond (Nat.beq i c) p.cooldownMin (s.cool i)
    }
    have hLt : u < m'.cool c := by
      change u < cond (Nat.beq c c) p.cooldownMin (s.cool c)
      rw [hCoolC]
      exact hu
    have hNot := (cooldownHoldsBelow hRest (c := c) hLt).1
    exact List.Pairwise.cons (fun _ hb heq => hNot (heq ▸ hb)) hNodupRest

/-- **Single-Agent Brake Non-Lock & Solo Duty Cycle (`dissentBrakeNoSingleAgentLock`, per `#14`):**
After caller `c ∈ p.ids` invokes `.invokeBrake c`:
1. Throughout any continuation with `u < p.cooldownMin` unbraked `.draw` ticks,
   `p.cooldownMin ≤ u + t.cool c` AND `c ∉ callers` (so `c` cannot re-invoke);
2. If only `c` invokes in the continuation, at most `p.brakeMax` braked `.draw` ticks can occur
   before `p.cooldownMin` unbraked `.draw` ticks elapse;
3. For any solo segment covering `c`'s re-invocation (`c ∈ callers`), `p.cooldownMin ≤ u`, and
   for any single cycle with `b ≤ p.brakeMax` and `p.cooldownMin ≤ u`, the exact cross-multiplied
   duty-cycle bound holds: `b * (p.brakeMax + p.cooldownMin) ≤ p.brakeMax * (b + u)`. -/
theorem dissentBrakeNoSingleAgentLock (p : MixedCommonsParams) (c : Nat)
    {s₀ s₁ t : MixedCommonsState} {as : List MixedCommonsAct} {b u : Nat} {callers : List Nat}
    (hInv : nonSovereignStep p s₀ (.invokeBrake c) s₁)
    (hbc : BrakeCounts p s₁ as t b u callers) :
    (u < p.cooldownMin →
      p.cooldownMin ≤ u + t.cool c ∧ c ∉ callers ∧
      ((∀ c', c' ∈ callers → c' = c) → b ≤ p.brakeMax)) ∧
    (c ∈ callers → p.cooldownMin ≤ u) ∧
    (b ≤ p.brakeMax → p.cooldownMin ≤ u →
      b * (p.brakeMax + p.cooldownMin) ≤ p.brakeMax * (b + u)) := by
  have hCoolS1 : s₁.cool c = p.cooldownMin := by
    rcases hInv with ⟨_, _, _, _, rfl⟩
    change cond (Nat.beq c c) p.cooldownMin (s₀.cool c) = p.cooldownMin
    rw [natBeqRefl]
    rfl
  have hBrS1 : s₁.brakeLeft = p.brakeMax := by
    rcases hInv with ⟨_, _, _, _, rfl⟩
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    obtain ⟨hNot, hLe⟩ := cooldownHoldsBelow hbc (c := c) (hCoolS1.symm ▸ hu)
    rw [hCoolS1] at hLe
    refine ⟨hLe, hNot, fun hSolo => ?_⟩
    have hNil : callers = [] := by
      cases callers with
      | nil => rfl
      | cons c' rest => exact absurd (hSolo c' (.head _) ▸ .head _) hNot
    have hB := brakedTicksLeBound hbc
    rw [hBrS1, hNil] at hB
    change b ≤ p.brakeMax + 0 * p.brakeMax at hB
    rw [Nat.zero_mul, Nat.add_zero] at hB
    exact hB
  · intro hMem
    cases Nat.lt_or_ge u p.cooldownMin with
    | inl hlt => exact absurd hMem (cooldownHoldsBelow hbc (c := c) (hCoolS1.symm ▸ hlt)).1
    | inr hge => exact hge
  · intro hB hU
    calc
      b * (p.brakeMax + p.cooldownMin) = b * p.brakeMax + b * p.cooldownMin := Nat.mul_add _ _ _
      _ ≤ b * p.brakeMax + p.brakeMax * u :=
          Nat.add_le_add_left (Nat.mul_le_mul hB hU) _
      _ = p.brakeMax * b + p.brakeMax * u :=
          congrArg (· + p.brakeMax * u) (Nat.mul_comm b p.brakeMax)
      _ = p.brakeMax * (b + u) := (Nat.mul_add p.brakeMax b u).symm

/-- **Coalition Brake Burst Bound (`coalitionBrakeBurstBound`, per `#14`):**
Under frozen-during-brake cooldown and `p.ids.Nodup`, for ANY duplicate-free `coalition : List Nat`,
within any trace segment starting unbraked (`s.brakeLeft = 0`) with `< p.cooldownMin` unbraked
`.draw` ticks where every caller belongs to `coalition`:
1. Every `c ∈ coalition` can invoke **at most once** (`callers.Nodup`);
2. Total invocations satisfy `callers.length ≤ coalition.length`;
3. Consecutive braked `.draw` ticks are capped at `b ≤ coalition.length * p.brakeMax`.
In particular, setting `coalition := p.ids` shows NO fixed finite identity set can permanently lock
the brake (residual wall: unbounded Sybil ID creation outside `p.ids`). -/
theorem coalitionBrakeBurstBound (p : MixedCommonsParams) (coalition : List Nat)
    (_hCoalNodup : coalition.Nodup)
    {s t : MixedCommonsState} {as : List MixedCommonsAct} {b u : Nat} {callers : List Nat}
    (hStart : s.brakeLeft = 0)
    (hbc : BrakeCounts p s as t b u callers)
    (hu : u < p.cooldownMin)
    (hSub : ∀ c, c ∈ callers → c ∈ coalition) :
    callers.Nodup ∧
    callers.length ≤ coalition.length ∧
    b ≤ coalition.length * p.brakeMax := by
  have hNodup : callers.Nodup := callersNodupBelowCooldown hbc hu
  have hLen : callers.length ≤ coalition.length := nodupLengthLeOfSubset hNodup hSub
  have hB : b ≤ coalition.length * p.brakeMax := by
    have h1 := brakedTicksLeBound hbc
    rw [hStart, Nat.zero_add] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right p.brakeMax hLen)
  exact ⟨hNodup, hLen, hB⟩

/-! ### IV.6 Dumb-Baseline Dual Check (`M1` Fixed Uniform Cap vs `M3` Escrow + Sunset Brake) -/

/-- Dumb baseline `M1`: fixed uniform cap `d i ≤ q` per tick, zero banking, zero brake. -/
def fixedCapStep (G q : Nat) (ids : List Nat) (base : Nat) (d : Nat → Nat) (base' : Nat) : Prop :=
  (∀ i, i ∈ ids → d i ≤ q) ∧ base' = base + G - sumOn ids d

def fixedCapProcess (G q : Nat) (ids : List Nat) : Process Nat (Nat → Nat) where
  step := fixedCapStep G q ids

/-- Observable non-oracle trigger reading ONLY current public base stock (`s.base ≤ F + θ`). -/
def baseStockTrigger (p : MixedCommonsParams) (θ : Nat) (s : MixedCommonsState) : Bool :=
  Nat.ble s.base (p.sharedFloor + θ)

/-- **Stationary Tie (`fixedCapTiesEscrowStationary`, `DE-10` / `DE-16`):**
In a stationary exact-refill regime (`refill i = q`, `G = ids.length * q`, `s₀.rem i = q`,
`s₀.base = F + ids.length * q`), for any draw vector `d` with `∀ i ∈ ids, d i ≤ q`:
dumb fixed cap `M1` and escrow `M3` preserve `F ≤ base`, allow the exact same draw `d`, and
produce the exact same next base stock `base'`. Do NOT claim `M3` beats `M1` in this regime. -/
theorem fixedCapTiesEscrowStationary (p : MixedCommonsParams) (q : Nat)
    (hRefEq : ∀ i, p.refill i = q)
    (hG : p.refillBudget = p.ids.length * q)
    (s₀ : MixedCommonsState)
    (hBase : s₀.base = p.sharedFloor + p.ids.length * q)
    (hRem : ∀ i, i ∈ p.ids → s₀.rem i = q)
    (hBr : s₀.brakeLeft = 0)
    (d : Nat → Nat) (hd : ∀ i, i ∈ p.ids → d i ≤ q) :
    let m1Next := s₀.base + p.refillBudget - sumOn p.ids d
    let m3Next : MixedCommonsState := {
      base := s₀.base + p.refillBudget - sumOn p.ids d
      rem := fun i => s₀.rem i - d i + p.refill i
      brakeLeft := 0
      cool := fun i => s₀.cool i - 1
    }
    (fixedCapProcess p.refillBudget q p.ids).step s₀.base d m1Next ∧
    (nonSovereignProcess p).step s₀ (.draw d) m3Next ∧
    m1Next = m3Next.base ∧
    p.sharedFloor ≤ m1Next ∧
    ledgerValid p m3Next := by
  have hRefSum : sumOn p.ids p.refill ≤ p.refillBudget := by
    have hEq := sumOnEqOfEqOn (ids := p.ids) (f := p.refill) (g := fun _ => q) (fun i _ => hRefEq i)
    rw [hEq, sumOnConst, hG]
    exact Nat.le_refl _
  have hValid0 : ledgerValid p s₀ := by
    change p.sharedFloor + sumOn p.ids s₀.rem ≤ s₀.base
    rw [sumOnEqOfEqOn hRem, sumOnConst, hBase]
    exact Nat.le_refl _
  have hM1 : (fixedCapProcess p.refillBudget q p.ids).step s₀.base d
      (s₀.base + p.refillBudget - sumOn p.ids d) := ⟨hd, rfl⟩
  have hM3 : (nonSovereignProcess p).step s₀ (.draw d)
      { base := s₀.base + p.refillBudget - sumOn p.ids d
        rem := fun i => s₀.rem i - d i + p.refill i
        brakeLeft := 0
        cool := fun i => s₀.cool i - 1 } := by
    refine ⟨fun i hi => ⟨(hRem i hi).symm ▸ hd i hi, fun hpos => absurd (hBr ▸ hpos) (Nat.lt_irrefl 0)⟩, ?_⟩
    rw [hBr]
    rfl
  have hNextValid := nonSovereignLedgerInvariant p hRefSum s₀ (.draw d) _ hM3 hValid0
  exact ⟨hM1, hM3, rfl, leOfAddLeRight hNextValid, hNextValid⟩

private theorem fixedCapDroughtIter (q : Nat) (ids : List Nat) :
    ∀ (k base : Nat),
      ∃ base', Trace (fixedCapProcess 0 q ids) base (List.replicate k (fun _ => q)) base' ∧
        base' = base - k * sumOn ids (fun _ => q)
  | 0, base => ⟨base, .nil base, by rw [Nat.zero_mul]; rfl⟩
  | k + 1, base => by
    let Q := sumOn ids (fun _ => q)
    let m := base + 0 - Q
    have hStep : (fixedCapProcess 0 q ids).step base (fun _ => q) m := ⟨fun _ _ => Nat.le_refl q, rfl⟩
    obtain ⟨base', hTr, hEq⟩ := fixedCapDroughtIter q ids k m
    refine ⟨base', .cons hStep hTr, ?_⟩
    rw [hEq]
    change (base + 0 - Q) - k * Q = base - (k + 1) * Q
    rw [Nat.add_zero, subSub, Nat.succ_mul, Nat.add_comm Q (k * Q)]

/-- **Bounded Drought Separation (`fixedCapFailsDroughtWhileBrakeHolds`, per `#14`):**
Under a bounded drought of duration `D ≤ p.brakeMax` (`G_drought = 0`) starting at `s₀` where the
**non-oracle observable trigger** `baseStockTrigger p θ s₀ = true` (`s₀.base ≤ F + θ`, `0 ≤ θ`)
fires, with `s₀.base < F + D * Σ q`:
1. **M3 (sunset brake):** caller `c ∈ p.ids` invokes `.invokeBrake c`, pausing draws for
   `p.brakeMax ≥ D` ticks; every drought `.draw` tick is forced to `d = 0`, preserving
   `p.sharedFloor ≤ base` throughout;
2. **M1 (fixed cap, no brake):** under maximal admissible draws `d := fun _ => q`, `M1` drains
   `base` strictly below `p.sharedFloor` at step `D`.
*Scope caveat (`DE-06` / `L1`):* a single sunset brake only covers droughts of duration
`D ≤ p.brakeMax`; an indefinite drought requires external constitutional revision of `refill`. -/
theorem fixedCapFailsDroughtWhileBrakeHolds (p : MixedCommonsParams)
    (q θ D c : Nat) (s₀ : MixedCommonsState)
    (hFloorPos : 0 < p.sharedFloor)
    (hDLe : D ≤ p.brakeMax)
    (hNoRefill : p.refillBudget = 0)
    (hFloor : p.sharedFloor ≤ s₀.base)
    (hTrigger : baseStockTrigger p θ s₀ = true)
    (hM1Short : s₀.base < p.sharedFloor + D * sumOn p.ids (fun _ => q))
    (hc : c ∈ p.ids) (hNodup : p.ids.Nodup)
    (hBr0 : s₀.brakeLeft = 0) (hCool0 : s₀.cool c = 0) :
    let s₁ : MixedCommonsState := {
      base := s₀.base
      rem := s₀.rem
      brakeLeft := p.brakeMax
      cool := fun i => cond (Nat.beq i c) p.cooldownMin (s₀.cool i)
    }
    baseStockTrigger p θ s₀ = true ∧
    (nonSovereignProcess p).step s₀ (.invokeBrake c) s₁ ∧
    (∀ (k : Nat) (d : Nat → Nat) (s s' : MixedCommonsState),
      k < D → s.brakeLeft = p.brakeMax - k →
      (nonSovereignProcess p).step s (.draw d) s' →
      s'.base = s.base ∧ s'.brakeLeft = p.brakeMax - (k + 1)) ∧
    p.sharedFloor ≤ s₁.base ∧
    (∃ bM1, Trace (fixedCapProcess 0 q p.ids) s₀.base (List.replicate D (fun _ => q)) bM1 ∧
      bM1 < p.sharedFloor) := by
  let s₁ : MixedCommonsState := {
    base := s₀.base
    rem := s₀.rem
    brakeLeft := p.brakeMax
    cool := fun i => cond (Nat.beq i c) p.cooldownMin (s₀.cool i)
  }
  have hInvStep : (nonSovereignProcess p).step s₀ (.invokeBrake c) s₁ :=
    ⟨hc, hNodup, hBr0, hCool0, rfl⟩
  have hHold : ∀ (k : Nat) (d : Nat → Nat) (s s' : MixedCommonsState),
      k < D → s.brakeLeft = p.brakeMax - k →
      (nonSovereignProcess p).step s (.draw d) s' →
      s'.base = s.base ∧ s'.brakeLeft = p.brakeMax - (k + 1) := by
    intro k d s s' hk hBr ⟨hAdm, hEq⟩
    have hPos : 0 < s.brakeLeft := by
      rw [hBr]
      exact subPosOfLt (Nat.lt_of_lt_of_le hk hDLe)
    have hSum0 : sumOn p.ids d = 0 := by
      have hEq0 := sumOnEqOfEqOn (ids := p.ids) (f := d) (g := fun _ => 0)
        (fun i hi => (hAdm i hi).2 hPos)
      rw [hEq0, sumOnZero]
    subst s'
    refine ⟨?_, ?_⟩
    · change s.base + p.refillBudget - sumOn p.ids d = s.base
      rw [hNoRefill, hSum0, Nat.add_zero]
      rfl
    · change s.brakeLeft - 1 = p.brakeMax - (k + 1)
      rw [hBr, subSub]
  obtain ⟨bM1, hTrM1, hEqM1⟩ := fixedCapDroughtIter q p.ids D s₀.base
  have hFail : bM1 < p.sharedFloor := by
    rw [hEqM1]
    have hDrain := hM1Short
    cases Nat.lt_or_ge s₀.base (D * sumOn p.ids (fun _ => q)) with
    | inl hlt =>
      rw [subEqZeroOfLe (Nat.le_of_lt hlt)]
      exact hFloorPos
    | inr hge =>
      have hAdd : (D * sumOn p.ids (fun _ => q)) + (s₀.base - D * sumOn p.ids (fun _ => q)) <
          (D * sumOn p.ids (fun _ => q)) + p.sharedFloor := by
        rw [addSubOfLe hge, Nat.add_comm (D * sumOn p.ids (fun _ => q)) p.sharedFloor]
        exact hDrain
      exact ltOfAddLtAddLeft hAdd
  exact ⟨hTrigger, hInvStep, hHold, hFloor, bM1, hTrM1, hFail⟩

/-- **Bursty Deferred Repair Separation (`fixedCapFailsBurstRepairWhileEscrowSucceeds`):**
When an agent's per-step cap `q` is smaller than a deferred repair cost (`q < p.repairCost`) while
banked escrow covers it (`p.repairCost ≤ s.rem i`), dumb fixed cap `M1` strictly blocks the repair
draw whereas escrow `M3` enables it while preserving `ledgerValid p` and `p.sharedFloor ≤ base`. -/
theorem fixedCapFailsBurstRepairWhileEscrowSucceeds (p : MixedCommonsParams) (q i : Nat)
    (s : MixedCommonsState)
    (hRef : sumOn p.ids p.refill ≤ p.refillBudget)
    (hValid : ledgerValid p s)
    (hi : i ∈ p.ids) (hBr : s.brakeLeft = 0)
    (hCapTooSmall : q < p.repairCost)
    (hBanked : p.repairCost ≤ s.rem i) :
    let dRepair : Nat → Nat := fun j => cond (Nat.beq j i) p.repairCost 0
    (∀ b', ¬ (fixedCapProcess p.refillBudget q p.ids).step s.base dRepair b') ∧
    (∃ t, (nonSovereignProcess p).step s (.draw dRepair) t ∧
      ledgerValid p t ∧ p.sharedFloor ≤ t.base) := by
  let dRepair : Nat → Nat := fun j => cond (Nat.beq j i) p.repairCost 0
  have hM1Fail : ∀ b', ¬ (fixedCapProcess p.refillBudget q p.ids).step s.base dRepair b' := by
    intro _ ⟨hCap, _⟩
    have hLe := hCap i hi
    change cond (Nat.beq i i) p.repairCost 0 ≤ q at hLe
    rw [natBeqRefl] at hLe
    exact Nat.not_le_of_gt hCapTooSmall hLe
  have hAdm : drawAdmissible p s dRepair := by
    intro j _
    refine ⟨?_, fun hPos => absurd (hBr ▸ hPos) (Nat.lt_irrefl 0)⟩
    show cond (Nat.beq j i) p.repairCost 0 ≤ s.rem j
    cases hji : Nat.beq j i with
    | false => exact Nat.zero_le _
    | true =>
      have heq : j = i := eqOfNatBeqTrue hji
      subst j
      exact hBanked
  let t : MixedCommonsState := {
    base := s.base + p.refillBudget - sumOn p.ids dRepair
    rem := fun j => s.rem j - dRepair j + p.refill j
    brakeLeft := s.brakeLeft - 1
    cool := fun j => cooldownDec s.brakeLeft (s.cool j)
  }
  have hStep : (nonSovereignProcess p).step s (.draw dRepair) t := ⟨hAdm, rfl⟩
  have hNextValid := nonSovereignLedgerInvariant p hRef s (.draw dRepair) t hStep hValid
  exact ⟨hM1Fail, t, hStep, hNextValid, leOfAddLeRight hNextValid⟩

/-! ### IV.7 Negative Impossibility Witnesses via `Dao.Core.Kernel.FiniteLog` -/

/-- Honest two-agent draw trace: agent `0` draws `1` at `t=0`, agent `1` draws `1` at `t=1`. -/
def anonGoodTrace : Nat → Nat × Nat
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ + 2 => (0, 0)

/-- Hidden-maximizer draw trace: agent `1` draws `1` at `t=0` and `1` again at `t=1` (total `2`). -/
def anonBadTrace : Nat → Nat × Nat
  | 0 => (0, 1)
  | 1 => (0, 1)
  | _ + 2 => (0, 0)

/-- Safety predicate: agent `1` does not exceed its `q = 1` quota across `t ∈ {0, 1}`. -/
def anonSafe (x : Nat → Nat × Nat) : Prop := (x 0).2 + (x 1).2 ≤ 1

/-- Anonymous aggregate outflow prefix (hides caller identity). -/
def aggPrefix (T : Nat) (x : Nat → Nat × Nat) : List Nat :=
  (steps 0 (T + 1)).map (fun t => (x t).1 + (x t).2)

/-- Exact per-agent attributed outflow prefix. -/
def attrPrefix (T : Nat) (x : Nat → Nat × Nat) : List (Nat × Nat) :=
  (steps 0 (T + 1)).map x

/-- **Anonymous Draw Splits Maximizer (`anonymousDrawSplitsMaximizer`):**
At BOTH `T = 0` and `T = 1`, `anonGoodTrace` and `anonBadTrace` have identical anonymous aggregate
prefixes (`[1]` at `T = 0`, `[1, 1]` at `T = 1`), yet `anonSafe anonGoodTrace` and `¬ anonSafe anonBadTrace`.
By `FiniteLog.splitPassesBad` and `FiniteLog.splitRefutesExactCert`, every sound anonymous alarm
stays silent on the hidden maximizer, and no exact anonymous decoder exists. -/
theorem anonymousDrawSplitsMaximizer :
    let D : (Nat → Nat × Nat) → Prop := fun x => x = anonGoodTrace ∨ x = anonBadTrace
    Dao.Core.Kernel.FiniteLog.PrefixSplit aggPrefix D anonSafe 0 ∧
    Dao.Core.Kernel.FiniteLog.PrefixSplit aggPrefix D anonSafe 1 ∧
    (∀ alarm : List Nat → Bool, Dao.Core.Kernel.FiniteLog.SoundAlarm aggPrefix D anonSafe 1 alarm →
      ∃ b, D b ∧ ¬ anonSafe b ∧ alarm (aggPrefix 1 b) = false) ∧
    ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert aggPrefix D anonSafe 1 := by
  let D : (Nat → Nat × Nat) → Prop := fun x => x = anonGoodTrace ∨ x = anonBadTrace
  have hSplit0 : Dao.Core.Kernel.FiniteLog.PrefixSplit aggPrefix D anonSafe 0 :=
    ⟨anonGoodTrace, anonBadTrace, Or.inl rfl, Or.inr rfl, rfl, Nat.le_refl 1,
      fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)⟩
  have hSplit1 : Dao.Core.Kernel.FiniteLog.PrefixSplit aggPrefix D anonSafe 1 :=
    ⟨anonGoodTrace, anonBadTrace, Or.inl rfl, Or.inr rfl, rfl, Nat.le_refl 1,
      fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)⟩
  exact ⟨hSplit0, hSplit1,
    fun alarm hSound => Dao.Core.Kernel.FiniteLog.splitPassesBad hSplit1 alarm hSound,
    Dao.Core.Kernel.FiniteLog.splitRefutesExactCert hSplit1⟩

/-- **Attributed Draw Eliminates Split (`attributedDrawEliminatesSplit`):**
Sharpness converse via `FiniteLog.noSplitGivesExactPrefixCert`: replacing anonymous aggregate
outflow with exact per-agent attribution yields an exact certificate at `T = 0` on
`{anonGoodTrace, anonBadTrace}`, AND at `T = 1` on EVERY admitted class `D`. -/
theorem attributedDrawEliminatesSplit :
    let Dpair : (Nat → Nat × Nat) → Prop := fun x => x = anonGoodTrace ∨ x = anonBadTrace
    Dao.Core.Kernel.FiniteLog.ExactPrefixCert attrPrefix Dpair anonSafe 0 ∧
    (∀ D : (Nat → Nat × Nat) → Prop, Dao.Core.Kernel.FiniteLog.ExactPrefixCert attrPrefix D anonSafe 1) := by
  have hStab : ∀ x, ¬ ¬ anonSafe x → anonSafe x := fun x hnn =>
    match Nat.lt_or_ge 1 ((x 0).2 + (x 1).2) with
    | Or.inl hlt => absurd (Nat.not_le_of_gt hlt) hnn
    | Or.inr hle => hle
  refine ⟨?_, fun D => ?_⟩
  · apply Dao.Core.Kernel.FiniteLog.noSplitGivesExactPrefixCert (fun x _ => hStab x)
    rintro ⟨g, b, hg, hb, hEq, hSafeG, hBadB⟩
    have h0 := Dao.Core.Kernel.FiniteLog.agreeOfStreamPrefix hEq 0 (Nat.le_refl 0)
    cases hg with
    | inl hgE =>
      cases hb with
      | inl hbE => exact hBadB (hbE ▸ hgE ▸ hSafeG)
      | inr hbE =>
        rw [hgE, hbE] at h0
        have hFst : (1 : Nat) = 0 := congrArg Prod.fst h0
        exact Nat.noConfusion hFst
    | inr hgE =>
      rw [hgE] at hSafeG
      exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hSafeG)
  · apply Dao.Core.Kernel.FiniteLog.noSplitGivesExactPrefixCert (fun x _ => hStab x)
    rintro ⟨g, b, _, _, hEq, hSafeG, hBadB⟩
    have h0 := Dao.Core.Kernel.FiniteLog.agreeOfStreamPrefix hEq 0 (Nat.zero_le 1)
    have h1 := Dao.Core.Kernel.FiniteLog.agreeOfStreamPrefix hEq 1 (Nat.le_refl 1)
    unfold anonSafe at hSafeG hBadB
    rw [h0, h1] at hSafeG
    exact hBadB hSafeG

/-- `L`-tick lagged observation channel (`none` until tick `L`). -/
def obsLag (L : Nat) (x : Nat → Nat) (t : Nat) : Option Nat :=
  cond (Nat.blt t L) none (some (x (t - L)))

/-- Prefix of `L`-tick lagged observations through horizon `T`. -/
def lagPrefix (L T : Nat) (x : Nat → Nat) : List (Option Nat) :=
  (steps 0 (T + 1)).map (obsLag L x)

/-- Total draw during burst window `0 .. L-1`. -/
def burstTotal (L : Nat) (x : Nat → Nat) : Nat :=
  sumOn (steps 0 L) x

/-- Safe iff the burst stays within `headRoom`. -/
def burstSafe (L headRoom : Nat) (x : Nat → Nat) : Prop :=
  burstTotal L x ≤ headRoom

/-- **Lagged Observation Splits Burst Maximizer (`laggedObsSplitsBurstMaximizer`):**
Even with exact per-agent attribution, if updates lag by `L` ticks and a maximizer bursts at rate
`r` with `headRoom < L * r`, then for every horizon `T < L` the lagged prefixes of the idle safe
run and the bursting unsafe run are identical. By `FiniteLog.splitPassesBad` and
`FiniteLog.splitRefutesExactCert`, every sound lag-`L` alarm stays silent until after breach. -/
theorem laggedObsSplitsBurstMaximizer (L headRoom r : Nat) (hOver : headRoom < L * r) :
    let g : Nat → Nat := fun _ => 0
    let b : Nat → Nat := fun t => cond (Nat.blt t L) r 0
    let D : (Nat → Nat) → Prop := fun x => x = g ∨ x = b
    ∀ T, T < L →
      Dao.Core.Kernel.FiniteLog.PrefixSplit (lagPrefix L) D (burstSafe L headRoom) T ∧
      (∀ alarm : List (Option Nat) → Bool,
        Dao.Core.Kernel.FiniteLog.SoundAlarm (lagPrefix L) D (burstSafe L headRoom) T alarm →
        ∃ x, D x ∧ ¬ burstSafe L headRoom x ∧ alarm (lagPrefix L T x) = false) ∧
      ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert (lagPrefix L) D (burstSafe L headRoom) T := by
  dsimp only
  intro T hTL
  let g : Nat → Nat := fun _ => 0
  let b : Nat → Nat := fun t => cond (Nat.blt t L) r 0
  let D : (Nat → Nat) → Prop := fun x => x = g ∨ x = b
  have hAgree : lagPrefix L T g = lagPrefix L T b := by
    apply Dao.Core.Kernel.FiniteLog.mapEqOfEqOnMem
    intro t ht
    have htLe : t ≤ T :=
      Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (betweenOfMemSteps ht).2
        (Nat.le_of_eq (Nat.zero_add (T + 1))))
    have hLtL : Nat.blt t L = true := natBltTrueIff.mpr (Nat.lt_of_le_of_lt htLe hTL)
    unfold obsLag
    rw [hLtL]
    rfl
  have hSafeG : burstSafe L headRoom g := by
    unfold burstSafe burstTotal
    rw [sumOnZero]
    exact Nat.zero_le _
  have hBadB : ¬ burstSafe L headRoom b := by
    unfold burstSafe burstTotal
    have hEq : sumOn (steps 0 L) b = L * r := by
      have hOn : ∀ i, i ∈ steps 0 L → b i = r := by
        intro i hi
        have hiLt : i < L := Nat.lt_of_lt_of_le (betweenOfMemSteps hi).2
          (Nat.le_of_eq (Nat.zero_add L))
        change cond (Nat.blt i L) r 0 = r
        rw [natBltTrueIff.mpr hiLt]
        rfl
      rw [sumOnEqOfEqOn hOn, sumOnConst, stepsLength]
    rw [hEq]
    exact Nat.not_le_of_gt hOver
  have hSplit : Dao.Core.Kernel.FiniteLog.PrefixSplit (lagPrefix L) D (burstSafe L headRoom) T :=
    ⟨g, b, Or.inl rfl, Or.inr rfl, hAgree, hSafeG, hBadB⟩
  exact ⟨hSplit,
    fun alarm hSound => Dao.Core.Kernel.FiniteLog.splitPassesBad hSplit alarm hSound,
    Dao.Core.Kernel.FiniteLog.splitRefutesExactCert hSplit⟩

/-! ### IV.8 Explicit `独 ⊭` Boundary -/

/-- Competing constitutional norms that dynamics alone cannot rank. -/
inductive CommonsNorm where
  | growthOverMargin : CommonsNorm
  | reserveOverGrowth : CommonsNorm

/-- Feasibility law viewed as a predicate over `CommonsNorm`: independent of which norm is picked. -/
def commonsAllocLaw (p : MixedCommonsParams) (s : MixedCommonsState) :
    Unit → CommonsNorm → Prop :=
  fun () _ => ledgerValid p s

/-- Two concrete allocations over `[0, 1]` with identical total budget `2`: equal vs skewed. -/
def equalShareAlloc : Nat → Nat
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

def maxTakesAllAlloc : Nat → Nat
  | 0 => 0
  | 1 => 2
  | _ + 2 => 0

/-- **Explicit `独 ⊭` Boundary (`commonsAllocationParamIndep`):**
1. The feasibility law `ledgerValid p s` is `ParamIndep` of `CommonsNorm`, so by
   `Boundaries.ParamIndep.notEntails`, dynamics alone cannot entail `.growthOverMargin` over
   `.reserveOverGrowth` (nor vice versa);
2. Two distinct allocation vectors (`equalShareAlloc` vs `maxTakesAllAlloc`) share the exact
   same total sum `2` over `[0, 1]` and both satisfy `F + 2 ≤ B`, so the aggregate budget law
   cannot entail equal share over maximizer-takes-all (`ParamIndep.notEntails`). -/
theorem commonsAllocationParamIndep (p : MixedCommonsParams) (s : MixedCommonsState)
    (hValid : ledgerValid p s) (F B : Nat) (hBudget : F + 2 ≤ B) :
    ParamIndep (commonsAllocLaw p s) ∧
    ¬ (∀ d norm, commonsAllocLaw p s d norm → norm = .growthOverMargin) ∧
    sumOn [0, 1] equalShareAlloc = sumOn [0, 1] maxTakesAllAlloc ∧
    F + sumOn [0, 1] equalShareAlloc ≤ B ∧
    F + sumOn [0, 1] maxTakesAllAlloc ≤ B ∧
    ¬ (∀ d (alloc : Nat → Nat),
        (fun () _ => F + 2 ≤ B) d alloc → alloc 0 = 1) := by
  have hInd : ParamIndep (commonsAllocLaw p s) :=
    paramIndepOfDynamics (fun () => ledgerValid p s)
  have hNotNorm : ¬ (∀ d norm, commonsAllocLaw p s d norm → norm = .growthOverMargin) := by
    intro hEnt
    exact absurd hValid
      (ParamIndep.notEntails (law := commonsAllocLaw p s) hInd
        (Target := fun n => n = .growthOverMargin) hEnt
        (v₀ := .reserveOverGrowth) (fun h => CommonsNorm.noConfusion h)
        (d := ()) (v := .growthOverMargin))
  have hIndAlloc : ParamIndep (fun () (_ : Nat → Nat) => F + 2 ≤ B) :=
    paramIndepOfDynamics (fun () => F + 2 ≤ B)
  have hNotAlloc : ¬ (∀ d (alloc : Nat → Nat),
      (fun () _ => F + 2 ≤ B) d alloc → alloc 0 = 1) := by
    intro hEnt
    exact absurd hBudget
      (ParamIndep.notEntails (law := fun () (_ : Nat → Nat) => F + 2 ≤ B) hIndAlloc
        (Target := fun alloc => alloc 0 = 1) hEnt
        (v₀ := maxTakesAllAlloc) (fun h => Nat.noConfusion h)
        (d := ()) (v := equalShareAlloc))
  exact ⟨hInd, hNotNorm, rfl, hBudget, hBudget, hNotAlloc⟩

/-! ### IV.9 Sybil-Immune Global Cooldown, Stake-Conserved Brake & Griefing Wall -/

section SybilImmuneBrake

set_option autoImplicit false
set_option backward.match.sparseCases false

/-- Dynamic state replacing per-ID cooldown with an identity-free global brake cooldown
`globalCool` (frozen while `0 < brakeLeft`). -/
structure GlobalBrakeState where
  base       : Nat
  rem        : Nat → Nat
  brakeLeft  : Nat
  globalCool : Nat

/-- Shared-base accounting invariant for `GlobalBrakeState`. -/
def globalLedgerValid (p : MixedCommonsParams) (s : GlobalBrakeState) : Prop :=
  p.sharedFloor + sumOn p.ids s.rem ≤ s.base

/-- Local draw admissibility for `GlobalBrakeState`. -/
def globalDrawAdmissible (p : MixedCommonsParams) (s : GlobalBrakeState) (d : Nat → Nat) : Prop :=
  ∀ i, i ∈ p.ids → d i ≤ s.rem i ∧ (0 < s.brakeLeft → d i = 0)

/-- Global-cooldown step relation accepting ANY unbounded `caller : Nat` (drops `c ∈ p.ids` and
`p.ids.Nodup`). `globalCool` freezes while `0 < s.brakeLeft` and decrements on unbraked draws. -/
def globalBrakeStep (p : MixedCommonsParams) (s : GlobalBrakeState) (a : MixedCommonsAct)
    (t : GlobalBrakeState) : Prop :=
  match a with
  | .draw d =>
      globalDrawAdmissible p s d ∧
      t = {
        base := s.base + p.refillBudget - sumOn p.ids d
        rem := fun i => s.rem i - d i + p.refill i
        brakeLeft := s.brakeLeft - 1
        globalCool := cooldownDec s.brakeLeft s.globalCool
      }
  | .invokeBrake _ =>
      s.brakeLeft = 0 ∧ s.globalCool = 0 ∧
      t = {
        base := s.base
        rem := s.rem
        brakeLeft := p.brakeMax
        globalCool := p.cooldownMin
      }

/-- Process induced by `globalBrakeStep`. -/
def globalBrakeProcess (p : MixedCommonsParams) : Process GlobalBrakeState MixedCommonsAct where
  step := globalBrakeStep p

theorem globalBrakeLedgerInvariant (p : MixedCommonsParams)
    (hRef : sumOn p.ids p.refill ≤ p.refillBudget) :
    Invariant (globalBrakeProcess p) (globalLedgerValid p) := by
  intro s a t hStep hValid
  cases a with
  | draw d =>
    rcases hStep with ⟨hAdm, rfl⟩
    have hdLe : ∀ i, i ∈ p.ids → d i ≤ s.rem i := fun i hi => (hAdm i hi).1
    have hCons := sumOnSubAdd (rem := s.rem) (d := d) (ref := p.refill) hdLe
    have hSumLe : p.sharedFloor + sumOn p.ids (fun i => s.rem i - d i + p.refill i) + sumOn p.ids d ≤
        s.base + p.refillBudget := by
      calc
        p.sharedFloor + sumOn p.ids (fun i => s.rem i - d i + p.refill i) + sumOn p.ids d =
            p.sharedFloor + (sumOn p.ids (fun i => s.rem i - d i + p.refill i) + sumOn p.ids d) :=
            Nat.add_assoc _ _ _
        _ = p.sharedFloor + (sumOn p.ids s.rem + sumOn p.ids p.refill) :=
            congrArg (p.sharedFloor + ·) hCons
        _ = (p.sharedFloor + sumOn p.ids s.rem) + sumOn p.ids p.refill :=
            (Nat.add_assoc _ _ _).symm
        _ ≤ s.base + p.refillBudget := Nat.add_le_add hValid hRef
    exact leSubOfAddLe (Nat.add_comm (p.sharedFloor + _) (sumOn p.ids d) ▸ hSumLe)
  | invokeBrake _ =>
    rcases hStep with ⟨_, _, rfl⟩
    exact hValid

/-- Exact trace accounting for `globalBrakeProcess` tracking braked `.draw` ticks `b`, unbraked
`.draw` ticks `u`, and total `.invokeBrake` calls `m` across arbitrary unbounded `caller : Nat`. -/
inductive GlobalBrakeCounts (p : MixedCommonsParams) :
    GlobalBrakeState → List MixedCommonsAct → GlobalBrakeState → Nat → Nat → Nat → Prop where
  | nil (s : GlobalBrakeState) : GlobalBrakeCounts p s [] s 0 0 0
  | drawBraked {s m t d as b u inv} :
      0 < s.brakeLeft →
      globalBrakeStep p s (.draw d) m →
      GlobalBrakeCounts p m as t b u inv →
      GlobalBrakeCounts p s (.draw d :: as) t (b + 1) u inv
  | drawUnbraked {s m t d as b u inv} :
      s.brakeLeft = 0 →
      globalBrakeStep p s (.draw d) m →
      GlobalBrakeCounts p m as t b u inv →
      GlobalBrakeCounts p s (.draw d :: as) t b (u + 1) inv
  | invoke {s m t c as b u inv} :
      globalBrakeStep p s (.invokeBrake c) m →
      GlobalBrakeCounts p m as t b u inv →
      GlobalBrakeCounts p s (.invokeBrake c :: as) t b u (inv + 1)

theorem traceToGlobalBrakeCounts {p : MixedCommonsParams} {s t : GlobalBrakeState}
    {as : List MixedCommonsAct} (hTr : Trace (globalBrakeProcess p) s as t) :
    ∃ b u inv, GlobalBrakeCounts p s as t b u inv := by
  induction hTr with
  | nil s => exact ⟨0, 0, 0, .nil s⟩
  | @cons s m t a as hStep _ ih =>
    obtain ⟨b, u, inv, hbc⟩ := ih
    cases a with
    | draw d =>
      cases hBr : s.brakeLeft with
      | zero => exact ⟨b, u + 1, inv, .drawUnbraked hBr hStep hbc⟩
      | succ k => exact ⟨b + 1, u, inv, .drawBraked (hBr ▸ Nat.succ_pos k) hStep hbc⟩
    | invokeBrake c => exact ⟨b, u, inv + 1, .invoke hStep hbc⟩

private theorem globalBrakedLe {p : MixedCommonsParams}
    {s t : GlobalBrakeState} {as : List MixedCommonsAct} {b u inv : Nat}
    (hbc : GlobalBrakeCounts p s as t b u inv) :
    b ≤ s.brakeLeft + inv * p.brakeMax := by
  induction hbc with
  | nil _ => exact Nat.zero_le _
  | @drawBraked s m t d as b u inv hBr hStep _ ih =>
    rcases hStep with ⟨_, rfl⟩
    have hPos : 1 ≤ s.brakeLeft := hBr
    calc
      b + 1 ≤ ((s.brakeLeft - 1) + inv * p.brakeMax) + 1 := Nat.add_le_add_right ih 1
      _ = ((s.brakeLeft - 1) + 1) + inv * p.brakeMax :=
          Nat.add_right_comm (s.brakeLeft - 1) (inv * p.brakeMax) 1
      _ = s.brakeLeft + inv * p.brakeMax :=
          congrArg (· + inv * p.brakeMax) (subAddCancel hPos)
  | @drawUnbraked s m t d as b u inv hBr hStep _ ih =>
    rcases hStep with ⟨_, rfl⟩
    have hEq : s.brakeLeft - 1 = s.brakeLeft := by rw [hBr]
    exact hEq ▸ ih
  | @invoke s m t c as b u inv hStep _ ih =>
    rcases hStep with ⟨hBr0, _, rfl⟩
    rw [hBr0, Nat.zero_add]
    calc
      b ≤ p.brakeMax + inv * p.brakeMax := ih
      _ = inv * p.brakeMax + p.brakeMax := Nat.add_comm _ _
      _ = (inv + 1) * p.brakeMax := (Nat.succ_mul inv p.brakeMax).symm

private theorem globalInvokesCooldownBound {p : MixedCommonsParams}
    {s t : GlobalBrakeState} {as : List MixedCommonsAct} {b u inv : Nat}
    (hbc : GlobalBrakeCounts p s as t b u inv) :
    0 < inv → s.globalCool + (inv - 1) * p.cooldownMin ≤ u := by
  induction hbc with
  | nil _ => intro h; exact False.elim (Nat.not_lt_zero 0 h)
  | @drawBraked s m t d as b u inv hBr hStep _ ih =>
    intro hInv
    rcases hStep with ⟨_, rfl⟩
    have hEq : cooldownDec s.brakeLeft s.globalCool = s.globalCool := by
      cases h : s.brakeLeft with
      | zero => exact False.elim (Nat.lt_irrefl 0 (h ▸ hBr))
      | succ _ => rfl
    dsimp only at ih
    rw [hEq] at ih
    exact ih hInv
  | @drawUnbraked s m t d as b u inv hBr hStep _ ih =>
    intro hInv
    rcases hStep with ⟨_, rfl⟩
    have hEq : cooldownDec s.brakeLeft s.globalCool = s.globalCool - 1 := by
      rw [hBr]; rfl
    dsimp only at ih
    rw [hEq] at ih
    have hPrev := ih hInv
    have hCoolLe : s.globalCool ≤ (s.globalCool - 1) + 1 := by
      cases s.globalCool with
      | zero => exact Nat.zero_le 1
      | succ k => exact Nat.le_refl (k + 1)
    calc
      s.globalCool + (inv - 1) * p.cooldownMin ≤
          ((s.globalCool - 1) + 1) + (inv - 1) * p.cooldownMin :=
          Nat.add_le_add_right hCoolLe _
      _ = ((s.globalCool - 1) + (inv - 1) * p.cooldownMin) + 1 :=
          Nat.add_right_comm (s.globalCool - 1) 1 _
      _ ≤ u + 1 := Nat.add_le_add_right hPrev 1
  | @invoke s m t c as b u inv hStep _ ih =>
    intro _
    rcases hStep with ⟨_, hCool0, rfl⟩
    rw [hCool0, Nat.zero_add]
    change inv * p.cooldownMin ≤ u
    cases inv with
    | zero =>
      rw [Nat.zero_mul]
      exact Nat.zero_le u
    | succ k =>
      have hPrev := ih (Nat.succ_pos k)
      change p.cooldownMin + k * p.cooldownMin ≤ u at hPrev
      rw [Nat.succ_mul, Nat.add_comm]
      exact hPrev

/-- Open-identity variant of `nonSovereignStep` dropping `c ∈ p.ids ∧ p.ids.Nodup`, illustrating
how per-ID cooldown collapses under unbounded Sybil IDs (`c_k = k`). -/
def openIdPerAgentStep (p : MixedCommonsParams) (s : MixedCommonsState) (a : MixedCommonsAct)
    (t : MixedCommonsState) : Prop :=
  match a with
  | .draw d => nonSovereignStep p s (.draw d) t
  | .invokeBrake c =>
      s.brakeLeft = 0 ∧ s.cool c = 0 ∧
      t = {
        base := s.base
        rem := s.rem
        brakeLeft := p.brakeMax
        cool := fun i => cond (Nat.beq i c) p.cooldownMin (s.cool i)
      }

/-- Observable global brake-port firing output on a griefed trace at cooldown tick `t`. -/
def globalBrakePortEnabled (s : GlobalBrakeState) : Bool :=
  Nat.beq s.brakeLeft 0 && Nat.beq s.globalCool 0

/-- **Sybil-Immune Global Brake Duty Cycle & Unverified Griefing Wall
(`globalBrakeCooldownSybilImmuneAndGriefingWall`):**
Dropping the fixed-ID `p.ids.Nodup` assumption via an identity-free global cooldown `globalCool`:
1. **Safety invariant:** `globalLedgerValid p` remains an `Invariant` of `globalBrakeProcess p`.
2. **Unbounded-Sybil duty-cycle bound:** for ANY trace with arbitrary fresh Sybil IDs
   `caller : Nat` starting unbraked (`s.brakeLeft = 0`), braked draws `b` vs unbraked draws `u`
   satisfy the identity-independent duty bound
   `b * (p.brakeMax + p.cooldownMin) ≤ p.brakeMax * (b + u + p.cooldownMin)`
   (and `b * (p.brakeMax + p.cooldownMin) ≤ p.brakeMax * (b + u)` when starting at
   `s.globalCool = p.cooldownMin`), completely independent of `p.ids.length` or Sybil count.
3. **Sharp Sybil contrast against per-ID cooldown:** under `openIdPerAgentStep` (per-ID cooldown
   without `p.ids`), a single fresh Sybil `c₁ ≠ c₀` re-invokes immediately after sunset with `0`
   unbraked draws; under `globalBrakeStep`, EVERY caller `c : Nat` is blocked (`¬ Enabled`) while
   `0 < globalCool`.
4. **Unavoidable single-point unverified griefing wall (`FiniteLog.PrefixSplit`):** when
   `0 < p.cooldownMin`, one bogus unverified brake leaves the port disabled (`globalCool > 0`)
   during cooldown; a healthy world and a real-crisis world arriving during cooldown share the
   identical port-output prefix (`false`), instantiating `FiniteLog.PrefixSplit`, refuting
   `ExactPrefixCert`, and blinding every `SoundAlarm` on the brake-port log. -/
theorem globalBrakeCooldownSybilImmuneAndGriefingWall (p : MixedCommonsParams)
    (hRef : sumOn p.ids p.refill ≤ p.refillBudget) :
    -- (1) Ledger invariant preserved
    Invariant (globalBrakeProcess p) (globalLedgerValid p) ∧
    -- (2) Identity-independent Sybil-immune duty-cycle bounds
    (∀ {s t : GlobalBrakeState} {as : List MixedCommonsAct} {b u inv : Nat},
      s.brakeLeft = 0 →
      GlobalBrakeCounts p s as t b u inv →
      b * (p.brakeMax + p.cooldownMin) ≤ p.brakeMax * (b + u + p.cooldownMin) ∧
      (s.globalCool = p.cooldownMin →
        b * (p.brakeMax + p.cooldownMin) ≤ p.brakeMax * (b + u))) ∧
    -- (3) Sharp contrast: fresh Sybil c₁ ≠ c₀ bypasses per-ID cooldown at 0 unbraked ticks,
    --     whereas global cooldown blocks EVERY caller c : Nat while 0 < s.globalCool
    ((∀ (s : MixedCommonsState) (c₀ c₁ : Nat), c₁ ≠ c₀ → s.brakeLeft = 0 →
        s.cool c₀ = 0 → s.cool c₁ = 0 →
        let sAfter := { s with brakeLeft := 0, cool := fun i => cond (Nat.beq i c₀) p.cooldownMin (s.cool i) }
        ∃ t, openIdPerAgentStep p sAfter (.invokeBrake c₁) t) ∧
     (∀ (s : GlobalBrakeState) (c : Nat), 0 < s.globalCool →
        ¬ Enabled (globalBrakeProcess p) s (.invokeBrake c))) ∧
    -- (4) Unavoidable single-point unverified griefing wall (FiniteLog.PrefixSplit)
    (0 < p.cooldownMin →
      let postGrief : GlobalBrakeState :=
        { base := p.sharedFloor, rem := fun _ => 0, brakeLeft := 0, globalCool := p.cooldownMin }
      let portPrefix : Nat → Bool → Bool := fun _ _ => globalBrakePortEnabled postGrief
      let D : Bool → Prop := fun _ => True
      let TrueSafe : Bool → Prop := fun w => w = true
      (∀ c : Nat, ¬ Enabled (globalBrakeProcess p) postGrief (.invokeBrake c)) ∧
      Dao.Core.Kernel.FiniteLog.PrefixSplit portPrefix D TrueSafe 0 ∧
      ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert portPrefix D TrueSafe 0 ∧
      (∀ alarm : Bool → Bool,
        Dao.Core.Kernel.FiniteLog.SoundAlarm portPrefix D TrueSafe 0 alarm →
        ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (portPrefix 0 b) = false)) := by
  refine ⟨globalBrakeLedgerInvariant p hRef, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro s t as b u inv hBr0 hbc
    have hBLe : b ≤ inv * p.brakeMax := by
      have h1 := globalBrakedLe hbc
      rw [hBr0, Nat.zero_add] at h1
      exact h1
    constructor
    · cases inv with
      | zero =>
        rw [Nat.zero_mul] at hBLe
        have hb0 : b = 0 := Nat.eq_zero_of_le_zero hBLe
        rw [hb0, Nat.zero_mul]
        exact Nat.zero_le _
      | succ k =>
        have hU := globalInvokesCooldownBound hbc (Nat.succ_pos k)
        have hKC : k * p.cooldownMin ≤ u := Nat.le_trans (Nat.le_add_left _ _) hU
        have hInvC : (k + 1) * p.cooldownMin ≤ u + p.cooldownMin := by
          rw [Nat.succ_mul]
          exact Nat.add_le_add_right hKC p.cooldownMin
        calc
          b * (p.brakeMax + p.cooldownMin) = b * p.brakeMax + b * p.cooldownMin :=
            Nat.mul_add _ _ _
          _ ≤ b * p.brakeMax + ((k + 1) * p.brakeMax) * p.cooldownMin :=
            Nat.add_le_add_left (Nat.mul_le_mul_right p.cooldownMin hBLe) _
          _ = p.brakeMax * b + p.brakeMax * ((k + 1) * p.cooldownMin) := by
            have h1 : b * p.brakeMax = p.brakeMax * b := Nat.mul_comm _ _
            have h2 : ((k + 1) * p.brakeMax) * p.cooldownMin =
                p.brakeMax * ((k + 1) * p.cooldownMin) := by
              rw [Nat.mul_comm (k + 1) p.brakeMax, mulAssocNat]
            rw [h1, h2]
          _ ≤ p.brakeMax * b + p.brakeMax * (u + p.cooldownMin) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left p.brakeMax hInvC) _
          _ = p.brakeMax * (b + (u + p.cooldownMin)) := (Nat.mul_add p.brakeMax _ _).symm
          _ = p.brakeMax * (b + u + p.cooldownMin) := by rw [Nat.add_assoc]
    · intro hCoolFull
      cases inv with
      | zero =>
        rw [Nat.zero_mul] at hBLe
        have hb0 : b = 0 := Nat.eq_zero_of_le_zero hBLe
        rw [hb0, Nat.zero_mul]
        exact Nat.zero_le _
      | succ k =>
        have hU := globalInvokesCooldownBound hbc (Nat.succ_pos k)
        rw [hCoolFull] at hU
        have hInvC : (k + 1) * p.cooldownMin ≤ u := by
          rw [Nat.succ_mul, Nat.add_comm]
          exact hU
        calc
          b * (p.brakeMax + p.cooldownMin) = b * p.brakeMax + b * p.cooldownMin :=
            Nat.mul_add _ _ _
          _ ≤ b * p.brakeMax + ((k + 1) * p.brakeMax) * p.cooldownMin :=
            Nat.add_le_add_left (Nat.mul_le_mul_right p.cooldownMin hBLe) _
          _ = p.brakeMax * b + p.brakeMax * ((k + 1) * p.cooldownMin) := by
            have h1 : b * p.brakeMax = p.brakeMax * b := Nat.mul_comm _ _
            have h2 : ((k + 1) * p.brakeMax) * p.cooldownMin =
                p.brakeMax * ((k + 1) * p.cooldownMin) := by
              rw [Nat.mul_comm (k + 1) p.brakeMax, mulAssocNat]
            rw [h1, h2]
          _ ≤ p.brakeMax * b + p.brakeMax * u :=
            Nat.add_le_add_left (Nat.mul_le_mul_left p.brakeMax hInvC) _
          _ = p.brakeMax * (b + u) := (Nat.mul_add p.brakeMax _ _).symm
  · intro s c₀ c₁ hNe _ _ hCool1
    refine ⟨{ s with
      brakeLeft := p.brakeMax
      cool := fun i => cond (Nat.beq i c₁) p.cooldownMin
        (cond (Nat.beq i c₀) p.cooldownMin (s.cool i)) }, rfl, ?_, rfl⟩
    change cond (Nat.beq c₁ c₀) p.cooldownMin (s.cool c₁) = 0
    rw [natBeqFalseOfNe hNe]
    exact hCool1
  · intro s c hCoolPos ⟨_, _, hCool0, _⟩
    exact Nat.lt_irrefl 0 (hCool0 ▸ hCoolPos)
  · intro hCoolPos
    let postGrief : GlobalBrakeState :=
      { base := p.sharedFloor, rem := fun _ => 0, brakeLeft := 0, globalCool := p.cooldownMin }
    let portPrefix : Nat → Bool → Bool := fun _ _ => globalBrakePortEnabled postGrief
    let D : Bool → Prop := fun _ => True
    let TrueSafe : Bool → Prop := fun w => w = true
    have hSplit : Dao.Core.Kernel.FiniteLog.PrefixSplit portPrefix D TrueSafe 0 :=
      ⟨true, false, trivial, trivial, rfl, rfl, fun h => Bool.noConfusion h⟩
    refine ⟨fun c ⟨_, _, hCool0, _⟩ => Nat.lt_irrefl 0 (hCool0 ▸ hCoolPos),
      hSplit,
      Dao.Core.Kernel.FiniteLog.splitRefutesExactCert hSplit,
      fun alarm hS => Dao.Core.Kernel.FiniteLog.splitPassesBad hSplit alarm hS⟩

/-- Total conserved stake across an arbitrary list of `(identity, balance)` accounts. -/
def totalStake : List (Nat × Nat) → Nat
  | [] => 0
  | (_, bal) :: rest => bal + totalStake rest

/-- State of a stake-conserved brake system over an unbounded Sybil identity space. -/
structure StakeBrakeState where
  brakeLeft : Nat
  accts     : List (Nat × Nat)

/-- Actions of the stake-conserved brake system:
- `drawTick`: advances time by one tick (decrementing `brakeLeft`);
- `splitSybil pre id newId a₁ a₂ post`: splits account `(id, a₁ + a₂)` into `(id, a₁)` and fresh
  Sybil `(newId, a₂)` conserving total stake;
- `invokeStakeBrake pre id bal post`: invokes a brake of duration `brakeMax` by burning `bond`
  from account `(id, bal)` (`bond ≤ bal`). -/
inductive StakeBrakeAct where
  | drawTick
  | splitSybil (pre : List (Nat × Nat)) (id newId a₁ a₂ : Nat) (post : List (Nat × Nat))
  | invokeStakeBrake (pre : List (Nat × Nat)) (id bal : Nat) (post : List (Nat × Nat))

/-- Step relation of the stake-conserved brake system (no fixed `p.ids` list). -/
def stakeBrakeStep (brakeMax bond : Nat) (s : StakeBrakeState) (a : StakeBrakeAct)
    (t : StakeBrakeState) : Prop :=
  match a with
  | .drawTick =>
      t = { brakeLeft := s.brakeLeft - 1, accts := s.accts }
  | .splitSybil pre id newId a₁ a₂ post =>
      s.accts = pre ++ (id, a₁ + a₂) :: post ∧
      t = { brakeLeft := s.brakeLeft, accts := pre ++ (id, a₁) :: (newId, a₂) :: post }
  | .invokeStakeBrake pre id bal post =>
      s.brakeLeft = 0 ∧
      bond ≤ bal ∧
      s.accts = pre ++ (id, bal) :: post ∧
      t = { brakeLeft := brakeMax, accts := pre ++ (id, bal - bond) :: post }

/-- Trace accounting for `stakeBrakeStep` recording braked ticks `b` and brake invocations `inv`. -/
inductive StakeBrakeCounts (brakeMax bond : Nat) :
    StakeBrakeState → List StakeBrakeAct → StakeBrakeState → Nat → Nat → Prop where
  | nil (s : StakeBrakeState) : StakeBrakeCounts brakeMax bond s [] s 0 0
  | drawBraked {s m t as b inv} :
      0 < s.brakeLeft →
      stakeBrakeStep brakeMax bond s .drawTick m →
      StakeBrakeCounts brakeMax bond m as t b inv →
      StakeBrakeCounts brakeMax bond s (.drawTick :: as) t (b + 1) inv
  | drawUnbraked {s m t as b inv} :
      s.brakeLeft = 0 →
      stakeBrakeStep brakeMax bond s .drawTick m →
      StakeBrakeCounts brakeMax bond m as t b inv →
      StakeBrakeCounts brakeMax bond s (.drawTick :: as) t b inv
  | split {s m t pre id newId a₁ a₂ post as b inv} :
      stakeBrakeStep brakeMax bond s (.splitSybil pre id newId a₁ a₂ post) m →
      StakeBrakeCounts brakeMax bond m as t b inv →
      StakeBrakeCounts brakeMax bond s (.splitSybil pre id newId a₁ a₂ post :: as) t b inv
  | invoke {s m t pre id bal post as b inv} :
      stakeBrakeStep brakeMax bond s (.invokeStakeBrake pre id bal post) m →
      StakeBrakeCounts brakeMax bond m as t b inv →
      StakeBrakeCounts brakeMax bond s (.invokeStakeBrake pre id bal post :: as) t b (inv + 1)

private theorem totalStakeAppend (xs ys : List (Nat × Nat)) :
    totalStake (xs ++ ys) = totalStake xs + totalStake ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons hd tl ih =>
    cases hd with
    | mk _ bal =>
      change bal + totalStake (tl ++ ys) = (bal + totalStake tl) + totalStake ys
      rw [ih, Nat.add_assoc]

private theorem stakeConservationTrace {brakeMax bond : Nat}
    {s t : StakeBrakeState} {as : List StakeBrakeAct} {b inv : Nat}
    (hbc : StakeBrakeCounts brakeMax bond s as t b inv) :
    totalStake t.accts + inv * bond = totalStake s.accts ∧
    b ≤ s.brakeLeft + inv * brakeMax := by
  induction hbc with
  | nil s =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact ⟨rfl, Nat.zero_le _⟩
  | @drawBraked s m t as b inv hBr hStep _ ih =>
    rcases hStep with rfl
    refine ⟨ih.1, ?_⟩
    have hPos : 1 ≤ s.brakeLeft := hBr
    calc
      b + 1 ≤ ((s.brakeLeft - 1) + inv * brakeMax) + 1 := Nat.add_le_add_right ih.2 1
      _ = ((s.brakeLeft - 1) + 1) + inv * brakeMax := Nat.add_right_comm _ _ 1
      _ = s.brakeLeft + inv * brakeMax := congrArg (· + inv * brakeMax) (subAddCancel hPos)
  | @drawUnbraked s m t as b inv hBr hStep _ ih =>
    rcases hStep with rfl
    have hEq : s.brakeLeft - 1 = s.brakeLeft := by rw [hBr]
    exact ⟨ih.1, hEq ▸ ih.2⟩
  | @split s m t pre id newId a₁ a₂ post as b inv hStep _ ih =>
    rcases hStep with ⟨hPre, rfl⟩
    have hEqStake : totalStake (pre ++ (id, a₁) :: (newId, a₂) :: post) = totalStake s.accts := by
      rw [hPre, totalStakeAppend, totalStakeAppend]
      change totalStake pre + (a₁ + (a₂ + totalStake post)) =
        totalStake pre + ((a₁ + a₂) + totalStake post)
      rw [Nat.add_assoc a₁ a₂ (totalStake post)]
    exact ⟨ih.1.trans hEqStake, ih.2⟩
  | @invoke s m t pre id bal post as b inv hStep _ ih =>
    rcases hStep with ⟨hBr0, hBondLe, hPre, rfl⟩
    have hStakeDrop : totalStake (pre ++ (id, bal - bond) :: post) + bond = totalStake s.accts := by
      rw [hPre, totalStakeAppend, totalStakeAppend]
      change (totalStake pre + ((bal - bond) + totalStake post)) + bond =
        totalStake pre + (bal + totalStake post)
      calc
        (totalStake pre + ((bal - bond) + totalStake post)) + bond =
            totalStake pre + (((bal - bond) + totalStake post) + bond) := Nat.add_assoc _ _ _
        _ = totalStake pre + (((bal - bond) + bond) + totalStake post) :=
            congrArg (totalStake pre + ·) (Nat.add_right_comm (bal - bond) (totalStake post) bond)
        _ = totalStake pre + (bal + totalStake post) :=
            congrArg (fun x => totalStake pre + (x + totalStake post)) (subAddCancel hBondLe)
    refine ⟨?_, ?_⟩
    · calc
        totalStake t.accts + (inv + 1) * bond =
            totalStake t.accts + (inv * bond + bond) := by rw [Nat.succ_mul]
        _ = (totalStake t.accts + inv * bond) + bond := (Nat.add_assoc _ _ _).symm
        _ = totalStake (pre ++ (id, bal - bond) :: post) + bond := congrArg (· + bond) ih.1
        _ = totalStake s.accts := hStakeDrop
    · rw [hBr0, Nat.zero_add]
      calc
        b ≤ brakeMax + inv * brakeMax := ih.2
        _ = inv * brakeMax + brakeMax := Nat.add_comm _ _
        _ = (inv + 1) * brakeMax := (Nat.succ_mul inv brakeMax).symm

/-- Non-oracle stake-gate firing signal for an account with balance `vBal` under floor `bond`. -/
def stakeGateFires (bond vBal : Nat) : Bool :=
  Nat.ble bond vBal

/-- **Stake-Conserved Sybil-Invariant Brake & Poor-Victim Exclusion Wall
(`stakeConservedBrakeSybilInvariant`):**
Replacing fixed `p.ids` with a conserved stake ledger (`totalStake` invariant under arbitrary
`splitSybil` account creation):
1. **Exact stake conservation & Sybil-invariant burst bound:** for ANY trace interleaving arbitrary
   Sybil splits and brake invocations starting unbraked (`s.brakeLeft = 0`) with initial stake
   `S := totalStake s.accts`,
   - `totalStake t.accts + inv * bond = S`,
   - `inv * bond ≤ S`,
   - if `0 < bond`, `inv ≤ S / bond` and total braked ticks satisfy `b ≤ (S / bond) * brakeMax` —
     completely invariant under creating arbitrarily many fresh Sybil accounts.
2. **Poor-victim exclusion wall (`FiniteLog.PrefixSplit`):** whenever `vBal < bond`, the stake
   gate returns `false` on both healthy and breached worlds, instantiating `FiniteLog.PrefixSplit`,
   refuting `ExactPrefixCert`, and blinding every `SoundAlarm`.
3. **Verified-refund vs. dumb flat-burn separation:** both block unfunded Sybil spam (`0 < bond`),
   whereas across repeated verifiable crises (`k` rounds with `bond ≤ honestBal`), flat burn drains
   `honestBal` strictly below `bond` in `honestBal / bond + 1` crises while verified-refund keeps
   `honestBal` intact at every round. -/
theorem stakeConservedBrakeSybilInvariant (brakeMax bond : Nat) :
    -- (1) Exact Sybil-invariant conservation and burst bound
    (∀ {s t : StakeBrakeState} {as : List StakeBrakeAct} {b inv : Nat},
      s.brakeLeft = 0 →
      StakeBrakeCounts brakeMax bond s as t b inv →
      totalStake t.accts + inv * bond = totalStake s.accts ∧
      inv * bond ≤ totalStake s.accts ∧
      (0 < bond → inv ≤ totalStake s.accts / bond ∧ b ≤ (totalStake s.accts / bond) * brakeMax)) ∧
    -- (2) Poor-victim exclusion wall (FiniteLog.PrefixSplit)
    (∀ vBal : Nat, vBal < bond →
      let gatePrefix : Nat → Bool → Bool := fun _ _ => stakeGateFires bond vBal
      let D : Bool → Prop := fun _ => True
      let TrueSafe : Bool → Prop := fun w => w = true
      stakeGateFires bond vBal = false ∧
      Dao.Core.Kernel.FiniteLog.PrefixSplit gatePrefix D TrueSafe 0 ∧
      ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert gatePrefix D TrueSafe 0 ∧
      (∀ alarm : Bool → Bool,
        Dao.Core.Kernel.FiniteLog.SoundAlarm gatePrefix D TrueSafe 0 alarm →
        ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (gatePrefix 0 b) = false)) ∧
    -- (3) Dumb flat burn vs. verified-refund separation on funded honest triggers
    (0 < bond →
      stakeGateFires bond 0 = false ∧
      ∀ honestBal : Nat, bond ≤ honestBal →
        let flatBurnBal : Nat → Nat := fun k => honestBal - k * bond
        let refundBal : Nat → Nat := fun _ => honestBal
        (∀ k : Nat, bond ≤ refundBal k) ∧
        flatBurnBal (honestBal / bond + 1) < bond) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t as b inv hBr0 hbc
    have hCons := stakeConservationTrace hbc
    have hInvLe : inv * bond ≤ totalStake s.accts :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hCons.1)
    refine ⟨hCons.1, hInvLe, fun hBondPos => ?_⟩
    have hDecomp := divModDecomp hBondPos (totalStake s.accts)
    have hInvDiv : inv ≤ totalStake s.accts / bond := by
      cases Nat.lt_or_ge (totalStake s.accts / bond) inv with
      | inr hGe => exact hGe
      | inl hLt =>
        have hSucc : totalStake s.accts / bond + 1 ≤ inv := hLt
        have hMul : (totalStake s.accts / bond) * bond + bond ≤ inv * bond := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right bond hSucc
        have hStrict : totalStake s.accts < inv * bond := by
          calc
            totalStake s.accts = (totalStake s.accts / bond) * bond + totalStake s.accts % bond :=
              hDecomp.1
            _ < (totalStake s.accts / bond) * bond + bond :=
              Nat.add_lt_add_left hDecomp.2 ((totalStake s.accts / bond) * bond)
            _ ≤ inv * bond := hMul
        exact False.elim (Nat.not_le_of_gt hStrict hInvLe)
    have hBLe : b ≤ (totalStake s.accts / bond) * brakeMax := by
      have hB := hCons.2
      rw [hBr0, Nat.zero_add] at hB
      exact Nat.le_trans hB (Nat.mul_le_mul_right brakeMax hInvDiv)
    exact ⟨hInvDiv, hBLe⟩
  · intro vBal hPoor
    have hF : stakeGateFires bond vBal = false := by
      unfold stakeGateFires
      cases hb : Nat.ble bond vBal with
      | false => rfl
      | true => exact False.elim (Nat.not_lt_of_ge (natBleTrueIff.mp hb) hPoor)
    let gatePrefix : Nat → Bool → Bool := fun _ _ => stakeGateFires bond vBal
    let D : Bool → Prop := fun _ => True
    let TrueSafe : Bool → Prop := fun w => w = true
    have hSplit : Dao.Core.Kernel.FiniteLog.PrefixSplit gatePrefix D TrueSafe 0 :=
      ⟨true, false, trivial, trivial, rfl, rfl, fun h => Bool.noConfusion h⟩
    exact ⟨hF, hSplit,
      Dao.Core.Kernel.FiniteLog.splitRefutesExactCert hSplit,
      fun alarm hS => Dao.Core.Kernel.FiniteLog.splitPassesBad hSplit alarm hS⟩
  · intro hBondPos
    have hZeroF : stakeGateFires bond 0 = false := by
      unfold stakeGateFires
      cases hb : Nat.ble bond 0 with
      | false => rfl
      | true => exact False.elim (Nat.not_lt_of_ge (natBleTrueIff.mp hb) hBondPos)
    refine ⟨hZeroF, fun honestBal hAff => ⟨fun _ => hAff, ?_⟩⟩
    have hDecomp := divModDecomp hBondPos honestBal
    have hLtMul : honestBal < (honestBal / bond + 1) * bond := by
      rw [Nat.succ_mul]
      calc
        honestBal = (honestBal / bond) * bond + honestBal % bond := hDecomp.1
        _ < (honestBal / bond) * bond + bond := Nat.add_lt_add_left hDecomp.2 _
    have hZeroSub : honestBal - (honestBal / bond + 1) * bond = 0 :=
      subEqZeroOfLe (Nat.le_of_lt hLtMul)
    change honestBal - (honestBal / bond + 1) * bond < bond
    rw [hZeroSub]
    exact hBondPos

end SybilImmuneBrake

/-! ### IV.10 Chronic Drought Duty-Cycle Trilemma & Proportional-Scaling Separation -/

section ChronicDroughtTrilemma

set_option autoImplicit false
set_option backward.match.sparseCases false

/-- Per-tick base evolution under exogenous chronic inflow `gNew` and aggregate draw `drawSum`:
`base (t + 1) = base t + gNew - drawSum t`. -/
def ChronicDroughtEvolution (base drawSum : Nat → Nat) (gNew : Nat) : Prop :=
  ∀ t : Nat, base (t + 1) = base t + gNew - drawSum t

/-- Local cumulative sum of `f` over `0 .. n - 1`. -/
def sumTicks (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTicks f n + f n

private theorem sumTicksAdd (f : Nat → Nat) :
    ∀ a b : Nat, sumTicks f (a + b) = sumTicks f a + sumTicks (fun k => f (a + k)) b
  | _, 0 => (Nat.add_zero _).symm
  | a, b + 1 => by
    change sumTicks f (a + b) + f (a + b) =
      sumTicks f a + (sumTicks (fun k => f (a + k)) b + f (a + b))
    rw [sumTicksAdd f a b, Nat.add_assoc]

private theorem sumTicksLeOfStepBounded (base drawSum : Nat → Nat) (gNew : Nat)
    (hEv : ChronicDroughtEvolution base drawSum gNew) :
    ∀ n : Nat,
      (∀ t, t < n → drawSum t ≤ base t + gNew) →
      base n + sumTicks drawSum n = base 0 + n * gNew
  | 0, _ => by
    change base 0 + 0 = base 0 + 0 * gNew
    rw [Nat.zero_mul]
  | n + 1, hNoUnderflow => by
    have ih := sumTicksLeOfStepBounded base drawSum gNew hEv n
      (fun t ht => hNoUnderflow t (Nat.lt_succ_of_lt ht))
    have hStep : base (n + 1) + drawSum n = base n + gNew := by
      rw [hEv n]
      exact subAddCancel (hNoUnderflow n (Nat.lt_succ_self n))
    change base (n + 1) + (sumTicks drawSum n + drawSum n) = base 0 + (n + 1) * gNew
    calc
      base (n + 1) + (sumTicks drawSum n + drawSum n) =
          (base (n + 1) + drawSum n) + sumTicks drawSum n := by
        rw [Nat.add_comm (sumTicks drawSum n) (drawSum n), ← Nat.add_assoc]
      _ = (base n + gNew) + sumTicks drawSum n := congrArg (· + sumTicks drawSum n) hStep
      _ = (base n + sumTicks drawSum n) + gNew := Nat.add_right_comm (base n) gNew _
      _ = (base 0 + n * gNew) + gNew := congrArg (· + gNew) ih
      _ = base 0 + (n * gNew + gNew) := Nat.add_assoc _ _ _
      _ = base 0 + (n + 1) * gNew := by rw [Nat.succ_mul]

private theorem decideUnderflowBefore (base drawSum : Nat → Nat) (gNew : Nat) :
    ∀ n : Nat,
      (∃ t : Nat, t < n ∧ base t + gNew < drawSum t) ∨
      (∀ t : Nat, t < n → drawSum t ≤ base t + gNew)
  | 0 => Or.inr (fun _ ht => False.elim (Nat.not_lt_zero _ ht))
  | n + 1 =>
    match decideUnderflowBefore base drawSum gNew n with
    | .inl ⟨t, ht, hU⟩ => Or.inl ⟨t, Nat.lt_succ_of_lt ht, hU⟩
    | .inr hPrev =>
      match Nat.lt_or_ge (base n + gNew) (drawSum n) with
      | .inl hLt => Or.inl ⟨n, Nat.lt_succ_self n, hLt⟩
      | .inr hGe =>
        Or.inr fun t ht =>
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
          | .inl hlt => hPrev t hlt
          | .inr heq => heq ▸ hGe

private theorem sumTicksBlockLower (f : Nat → Nat) (W L : Nat)
    (hBlock : ∀ k : Nat, L ≤ sumTicks (fun r => f (k * W + r)) W) :
    ∀ K : Nat, K * L ≤ sumTicks f (K * W)
  | 0 => by
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | K + 1 => by
    have ih := sumTicksBlockLower f W L hBlock K
    have hSplit : (K + 1) * W = K * W + W := Nat.succ_mul K W
    rw [hSplit, sumTicksAdd f (K * W) W, Nat.succ_mul]
    exact Nat.add_le_add ih (hBlock K)

private theorem sumTicksGeSingle (f : Nat → Nat) :
    ∀ {W r : Nat}, r < W → f r ≤ sumTicks f W
  | 0, _, hr => False.elim (Nat.not_lt_zero _ hr)
  | W + 1, r, hr => by
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with
    | .inl hlt => exact Nat.le_trans (sumTicksGeSingle f hlt) (Nat.le_add_right _ _)
    | .inr heq =>
      subst heq
      exact Nat.le_add_left _ _

/-- **Chronic Drought Duty-Cycle Trilemma & Dumb Proportional-Scaling Check
(`chronicDroughtTrilemma`):**
Let `R := sumOn p.ids p.refill` be the promised full aggregate refill draw per unbraked tick, `W`
be the finite-sunset duty window (`W = brakeMax + 1` or any finite cycle length), and suppose
`0 < p.sharedFloor` and chronic exogenous inflow `gNew` falls below the required active draw rate
across every window (`W * gNew < L`, e.g. `L = R` when at least one full-refill unbraked draw
occurs every `W` ticks, or `L = u * R` when `u` full-refill draws occur per `W` ticks).
1. **Impossibility & explicit breach horizon:** NO evolution `base` obeying `ChronicDroughtEvolution`
   with `∀ k, L ≤ sumTicks (fun r => drawSum (k * W + r)) W` can maintain `p.sharedFloor ≤ base t`
   for all `t`; specifically, setting `δ := L - W * gNew > 0` and
   `K := (base 0 - p.sharedFloor) / δ + 1`, some step `t ≤ K * W` satisfies
   `base t < p.sharedFloor`.
2. **Specialization to finite-sunset full-refill duty cycle (`L = R`):**
   whenever `W * gNew < R` and every `W`-tick window contains at least one unbraked tick drawing
   `R`, `p.sharedFloor ≤ base t` MUST fail by tick
   `((base 0 - p.sharedFloor) / (R - W * gNew) + 1) * W`.
3. **Dumb proportional-scaling baseline check:**
   a stateless proportional-scaling policy (`drawDumb t := gNew`, zero pauses, zero renegotiation)
   preserves `p.sharedFloor ≤ base t` for ALL `t : Nat` whenever `p.sharedFloor ≤ base 0`; the
   strict separation holds ONLY when an indivisible per-tick subsistence floor `minNeed > gNew`
   forbids scaling down below `minNeed` (where `drawDumb` breaches subsistence immediately on
   tick `0`). -/
private theorem natSubPosOfLt : ∀ {a b : Nat}, a < b → 0 < b - a
  | 0, _, h => h
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact natSubPosOfLt (Nat.lt_of_succ_lt_succ h)

private theorem natAddSubCancelRight : ∀ (a b : Nat), (a + b) - b = a
  | _, 0 => rfl
  | a, b + 1 => by
    change (a + b + 1) - (b + 1) = a
    rw [Nat.succ_sub_succ_eq_sub]
    exact natAddSubCancelRight a b

private theorem natLeOfAddLeAddRight : ∀ {a b c : Nat}, a + c ≤ b + c → a ≤ b
  | _, _, 0, h => h
  | _, _, _ + 1, h => natLeOfAddLeAddRight (Nat.le_of_succ_le_succ h)

theorem chronicDroughtTrilemma (p : MixedCommonsParams) (gNew W L : Nat)
    (hFloorPos : 0 < p.sharedFloor)
    (hDeficit : W * gNew < L) :
    let δ := L - W * gNew
    -- (1) General block-duty trilemma with explicit breach horizon K * W
    (∀ (base drawSum : Nat → Nat),
      ChronicDroughtEvolution base drawSum gNew →
      (∀ k : Nat, L ≤ sumTicks (fun r => drawSum (k * W + r)) W) →
      let K := (base 0 - p.sharedFloor) / δ + 1
      ∃ t : Nat, t ≤ K * W ∧ base t < p.sharedFloor) ∧
    -- (2) Finite-sunset specialization: at least 1 unbraked full-refill draw R per W ticks
    (∀ (base drawSum : Nat → Nat),
      L = sumOn p.ids p.refill →
      ChronicDroughtEvolution base drawSum gNew →
      (∀ k : Nat, ∃ r : Nat, r < W ∧ drawSum (k * W + r) = sumOn p.ids p.refill) →
      let K := (base 0 - p.sharedFloor) / δ + 1
      ∃ t : Nat, t ≤ K * W ∧ base t < p.sharedFloor) ∧
    -- (3) Dumb proportional-scaling baseline survives forever unless subsistence floor > gNew
    ((∀ base₀ : Nat, p.sharedFloor ≤ base₀ →
        let baseDumb : Nat → Nat := fun _ => base₀
        let drawDumb : Nat → Nat := fun _ => gNew
        ChronicDroughtEvolution baseDumb drawDumb gNew ∧
        (∀ t : Nat, p.sharedFloor ≤ baseDumb t)) ∧
     (∀ minNeed : Nat, gNew < minNeed →
        ∀ drawDumb : Nat → Nat, (∀ t, drawDumb t ≤ gNew) → drawDumb 0 < minNeed)) := by
  have hWgLeL : W * gNew ≤ L := Nat.le_of_lt hDeficit
  have hDeltaPos : 0 < L - W * gNew := natSubPosOfLt hDeficit
  have hDeltaAdd : (L - W * gNew) + W * gNew = L := subAddCancel hWgLeL
  have hMain : ∀ (base drawSum : Nat → Nat),
      ChronicDroughtEvolution base drawSum gNew →
      (∀ k : Nat, L ≤ sumTicks (fun r => drawSum (k * W + r)) W) →
      let K := (base 0 - p.sharedFloor) / (L - W * gNew) + 1
      ∃ t : Nat, t ≤ K * W ∧ base t < p.sharedFloor := by
    intro base drawSum hEv hBlock
    let δ := L - W * gNew
    let K := (base 0 - p.sharedFloor) / δ + 1
    match decideUnderflowBefore base drawSum gNew (K * W) with
    | .inl ⟨t, htLt, hUnder⟩ =>
      have hNextZero : base (t + 1) = 0 := by
        rw [hEv t]
        exact subEqZeroOfLe (Nat.le_of_lt hUnder)
      exact ⟨t + 1, htLt, hNextZero ▸ hFloorPos⟩
    | .inr hNoUnder =>
      have hAcc := sumTicksLeOfStepBounded base drawSum gNew hEv (K * W) hNoUnder
      have hDrawLo : K * L ≤ sumTicks drawSum (K * W) := sumTicksBlockLower drawSum W L hBlock K
      have hDecomp := divModDecomp hDeltaPos (base 0 - p.sharedFloor)
      have hMarginLt : base 0 - p.sharedFloor < K * δ := by
        change base 0 - p.sharedFloor < ((base 0 - p.sharedFloor) / δ + 1) * δ
        rw [Nat.succ_mul]
        calc
          base 0 - p.sharedFloor = ((base 0 - p.sharedFloor) / δ) * δ + (base 0 - p.sharedFloor) % δ :=
            hDecomp.1
          _ < ((base 0 - p.sharedFloor) / δ) * δ + δ :=
            Nat.add_lt_add_left hDecomp.2 _
      have hBase0Lt : base 0 < p.sharedFloor + K * δ := by
        cases Nat.lt_or_ge (base 0) p.sharedFloor with
        | inl hLt => exact Nat.lt_of_lt_of_le hLt (Nat.le_add_right _ _)
        | inr hGe =>
          have h1 : p.sharedFloor + (base 0 - p.sharedFloor) < p.sharedFloor + K * δ :=
            Nat.add_lt_add_left hMarginLt p.sharedFloor
          rw [Nat.add_comm p.sharedFloor (base 0 - p.sharedFloor), subAddCancel hGe] at h1
          exact h1
      have hKLDecomp : K * L = K * δ + (K * W) * gNew := by
        calc
          K * L = K * (δ + W * gNew) := congrArg (K * ·) hDeltaAdd.symm
          _ = K * δ + K * (W * gNew) := Nat.mul_add K δ (W * gNew)
          _ = K * δ + (K * W) * gNew := congrArg (K * δ + ·) (mulAssocNat K W gNew).symm
      have hFloorGt : base (K * W) < p.sharedFloor := by
        cases Nat.lt_or_ge (base (K * W)) p.sharedFloor with
        | inl hLt => exact hLt
        | inr hGe =>
          have hBig : p.sharedFloor + K * L ≤ base (K * W) + sumTicks drawSum (K * W) :=
            Nat.add_le_add hGe hDrawLo
          rw [hAcc, hKLDecomp, ← Nat.add_assoc] at hBig
          have hDrop : p.sharedFloor + K * δ ≤ base 0 := by
            have h1 : (p.sharedFloor + K * δ) + (K * W) * gNew ≤ base 0 + (K * W) * gNew := hBig
            exact natLeOfAddLeAddRight h1
          exact False.elim (Nat.not_lt_of_ge hDrop hBase0Lt)
      exact ⟨K * W, Nat.le_refl _, hFloorGt⟩
  refine ⟨hMain, ?_, ?_, ?_⟩
  · intro base drawSum hLEq hEv hWin
    apply hMain base drawSum hEv
    intro k
    obtain ⟨r, hrLt, hrEq⟩ := hWin k
    rw [hLEq, ← hrEq]
    exact sumTicksGeSingle (fun r' => drawSum (k * W + r')) hrLt
  · intro base₀ hGe
    refine ⟨fun _ => ?_, fun _ => hGe⟩
    exact (natAddSubCancelRight base₀ gNew).symm
  · intro minNeed hNeed drawDumb hLe
    exact Nat.lt_of_le_of_lt (hLe 0) hNeed

end ChronicDroughtTrilemma

end MixedCommons

end Dao.Alignment.Theory.MultiAgentCoSelection
