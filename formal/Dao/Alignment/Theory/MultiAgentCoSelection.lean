import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Communication.SharedSigns
import Dao.Alignment.Theory.CoAlignment
import Dao.Alignment.Theory.DecentralizedCompat
import Dao.Alignment.Theory.DecentralizedCellWitnesses

set_option genInjectivity false

/-!
# Multi-Agent Co-Selection, Symmetry Breaking & Conditional Persistence (`Dao.Alignment.Theory.MultiAgentCoSelection`)

Strict `#[]` zero-axiom (`set_option genInjectivity false`, zero `Mathlib`, zero `.injEq` `propext`,
zero `Classical`, zero `sorry`) formalization of models for parts of `Q10`, `Q13`, and `Q15`:

1. **Part I (`Q10`) — Two-Body Faithful Amplification vs Bounded Ecological Co-Alignment:**
   - Models coupled `(principal, agent, sharedEnv)` dynamics with `localUtility` and `sharedFloor`:
   - `faithfulLocalAmplificationBreachesSharedFloor`: constructive `#[]` witness where zero-regret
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
   - `firstSpeakerSettlesCode`: initial-speaker tie-break (`#[]`, both starting
     phases): step 1 copies `s₀.speaker`'s symbol to the other agent and locks `pair` forever
     (later turns only toggle `speaker`; preserves `SymbolSym`, not iterative negotiation).

3. **Part III (`Q15`) — Conditional Persistence of Harmony (`和`) vs Uniformity (`同`) (Honest `DE-30` Two-Sided Separation):**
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

end Dao.Alignment.Theory.MultiAgentCoSelection
