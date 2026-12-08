import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.DeadlineCore
import Becoming.OpenGames

/-!
# Deception, Commitment, and Tempo Dominance (`ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence`)

Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`, zero `QuantumOperatorLayer`).

Formalizes three core strategic-struggle mechanisms on top of canonical `Becoming` primitives:
1. **Incomplete-Information Feint & Concealment (`Becoming.Kernel.Modal.FiberSplit`):**
   - `feint_exploits_fiber_split`: whenever two strategic postures share an observable readout
     `obs` while splitting `realThreat` (`FiberSplit obs realThreat`), no `obs`-closed certificate
     or `obs`-factored decoder can identify `realThreat`, and every `obs`-factored boolean policy
     either fails to defend against a real strike or misallocates against a feint (`sunzi_guiguzi_feint_witness`).
   - `deception_blocked_by_burdened_separating_signal`: pairs an observation-refining readout
     `sig` (`Kernel.Modal.widening_refines_separates`) with single-crossing sender-burden
     inequalities (`burdenStrong < reward < burdenWeak`) showing capable actors gain from
     emitting and weak mimics lose by mimicking (without modeling priors or receiver equilibria).
2. **Schelling Self-Binding Commitment Witness (`Becoming.OpenGames`):**
   - `schelling_option_removal_strictly_improves_equilibrium`: concrete two-player `OpenGames.seqPerfect`
     witness (exogenous, publicly observed, burden-free option removal `[false, true] -> [true]`,
     破釜沉舟) illustrating `cx-econ-schelling-commitment` by shifting equilibrium from
     `(challenge, retreat)` (`1`) to `(accommodate, standFirm)` (`3`).
   - `overcommitment_brinkmanship_mutual_ruin_wall`: failure wall in `OpenGames.par` where
     bilateral forced commitment menus (`oneShot true [] true []`) land in mutual ruin `(0, 0)`
     below restraint `(2, 2)`, paired with an independent `FiberSplit` threshold witness.
3. **Turnaround vs. Deadline Dominance (`Becoming.DeadlineCore.CutAt`):**
   - `tempo_asymmetry_preempts_slow_responder`: via `DeadlineCore.CutAt.turn_in_time_iff` and
     `DeadlineCore.CutAt.late_turn_fails`, an independent fast actor (`t + δFast < N`) completes
     before the antitone deadline cut `N` while a slow responder (`N ≤ t + δSlow`) misses it
     (`ooda_tempo_preemption_witness`; models independent turnaround vs. deadline, not adversarial
     OODA loop disruption).

## Limitations & Failure Walls (Rule 2)
- Theorems hold inside explicit discrete `Init`-only observation, open-game, and deadline models;
  empirical correspondence to historical conflicts or deployed multi-agent systems lies outside this
  formalism (`验 ⊭`, `独 ⊭`).
- `overcommitment_brinkmanship_mutual_ruin_wall` proves that self-binding commitment backfires into
  mutual ruin whenever both sides burn bridges across an unresolved `FiberSplit` boundary.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence

open Becoming
open Becoming.Kernel.Modal
open Becoming.OpenGames

/-! ## §1. Incomplete-Information Feint, Concealment, and Separating Signals -/

/-- Named Prop-witness (`Gate 3b`) showing how a `FiberSplit` along `obs` enables strategic feints
that defeat every `obs`-factored classifier and boolean response policy. -/
structure FeintExploitWitness {St Obs : Type}
    (obs : St → Obs) (realThreat : St → Prop) (sReal sFeint : St) : Prop where
  sameVisibleCue : obs sReal = obs sFeint
  realIsThreat : realThreat sReal
  feintNotThreat : ¬ realThreat sFeint
  notClosedUnderObs : ¬ Closed (fun a b => obs a = obs b) realThreat
  noExactObsDecoder : ¬ ∃ dec : Obs → Prop, ∀ s, realThreat s ↔ dec (obs s)
  everyObsPolicyMismatches :
    ∀ resp : Obs → Bool,
      (resp (obs sReal) = false ∧ realThreat sReal) ∨
      (resp (obs sFeint) = true ∧ ¬ realThreat sFeint)

/-- **Feint Exploits Fiber Split (`feint_exploits_fiber_split`, `0` axioms):**
Whenever `FiberSplit obs realThreat` holds, there exist two indistinguishable states `(sReal, sFeint)`
such that no `obs`-closed certificate or `obs`-decoder captures `realThreat`, and every `obs`-factored
boolean response policy either fails to counter `sReal` or wastes defense on `sFeint`. -/
theorem feint_exploits_fiber_split {St Obs : Type}
    (obs : St → Obs) (realThreat : St → Prop)
    (hSplit : FiberSplit obs realThreat) :
    ∃ sReal sFeint, FeintExploitWitness obs realThreat sReal sFeint := by
  obtain ⟨sReal, sFeint, hObsEq, hReal, hFeint⟩ := hSplit
  have hNotClosed : ¬ Closed (fun a b => obs a = obs b) realThreat :=
    not_closed_of_fiberSplit ⟨sReal, sFeint, hObsEq, hReal, hFeint⟩
  have hNoDec : ¬ ∃ dec : Obs → Prop, ∀ s, realThreat s ↔ dec (obs s) :=
    fiberSplit_refutes_reads_off ⟨sReal, sFeint, hObsEq, hReal, hFeint⟩
  have hMismatch : ∀ resp : Obs → Bool,
      (resp (obs sReal) = false ∧ realThreat sReal) ∨
      (resp (obs sFeint) = true ∧ ¬ realThreat sFeint) := by
    intro resp
    cases hR : resp (obs sReal) with
    | false => exact .inl ⟨rfl, hReal⟩
    | true =>
      have hFeintTrue : resp (obs sFeint) = true := hObsEq ▸ hR
      exact .inr ⟨hFeintTrue, hFeint⟩
  exact ⟨sReal, sFeint,
    { sameVisibleCue := hObsEq
      realIsThreat := hReal
      feintNotThreat := hFeint
      notClosedUnderObs := hNotClosed
      noExactObsDecoder := hNoDec
      everyObsPolicyMismatches := hMismatch }⟩

/-- Concrete Sunzi/Guiguzi posture state: `(trueCapability, displayedStrength)`.
`realAssault` = `(true, false)` ("能而示之不能"); `hollowFeint` = `(false, false)` (or matched display). -/
structure PostureState where
  trueCapability : Bool
  displayedCue : Bool

def postureObs (p : PostureState) : Bool := p.displayedCue

def postureRealThreat (p : PostureState) : Prop := p.trueCapability = true

def postureRealAssault : PostureState := ⟨true, false⟩
def postureHollowMask : PostureState := ⟨false, false⟩

/-- **Concrete Sunzi / Guiguzi Feint Witness (`sunzi_guiguzi_feint_witness`, `0` axioms):**
`postureRealAssault` (`trueCapability = true, displayedCue = false`) and `postureHollowMask`
(`trueCapability = false, displayedCue = false`) share `postureObs` while splitting `postureRealThreat`. -/
theorem sunzi_guiguzi_feint_witness :
    ∃ sReal sFeint, FeintExploitWitness postureObs postureRealThreat sReal sFeint :=
  feint_exploits_fiber_split postureObs postureRealThreat
    ⟨postureRealAssault, postureHollowMask, rfl, rfl, Bool.noConfusion⟩

/-- Single-crossing verified signaling channel where emitting the separating signal carries
`burdenStrong < reward` for capable actors and `reward < burdenWeak` for weak mimics. -/
structure SeparatingSignalChannel where
  reward : Nat
  burdenStrong : Nat
  burdenWeak : Nat
  strongAffordable : burdenStrong < reward
  weakProhibitive : reward < burdenWeak

/-- Net score for an actor whose emission decision is `emit : Bool` and whose sender burden is
`burden : Nat` against receiver acceptance `reward : Nat` (baseline `base` ensures non-negative `Nat`
comparison without truncation). -/
def signalBaseScore (base reward burden : Nat) (emit : Bool) : Nat :=
  if emit then base + reward - burden else base

/-- Named Prop-witness (`Gate 3b`) combining modal quotient refinement (`widening_refines_separates`)
with single-crossing incentive compatibility that blocks deceptive mimicry. -/
structure SeparatingSignalBlocksDeceptionWitness {St Obs Sig : Type}
    (obs : St → Obs) (sig : St → Sig) (isStrong : St → Prop)
    (ch : SeparatingSignalChannel) (sStrong sWeak : St) : Prop where
  coarseSplit : obs sStrong = obs sWeak ∧ isStrong sStrong ∧ ¬ isStrong sWeak
  sigRefinesCoarse :
    (∀ x y, (obs x = obs y ∧ sig x = sig y) → obs x = obs y) ∧
    (∃ x y, obs x = obs y ∧ ¬ (obs x = obs y ∧ sig x = sig y))
  noCoarseExactCert :
    ¬ ∃ cert : St → Prop, Closed (fun a b => obs a = obs b) cert ∧ ∀ s, cert s ↔ isStrong s
  refinedSeparatesPair : ¬ (obs sStrong = obs sWeak ∧ sig sStrong = sig sWeak)
  strongPrefersSignal :
    ∀ base, ch.burdenStrong ≤ base + ch.reward →
      signalBaseScore base ch.reward ch.burdenStrong false <
        signalBaseScore base ch.reward ch.burdenStrong true
  weakRefusesMimicry :
    ∀ base, ch.burdenWeak ≤ base + ch.reward →
      signalBaseScore base ch.reward ch.burdenWeak true <
        signalBaseScore base ch.reward ch.burdenWeak false

theorem nat_sub_gt_base_of_lt {base reward burden : Nat}
    (hLt : burden < reward) : base < base + reward - burden := by
  have h1 : base + burden < base + reward := Nat.add_lt_add_left hLt base
  have h2 : base + burden + 1 ≤ base + reward := h1
  have h3 : burden + (base + 1) ≤ base + reward := by
    rw [Nat.add_comm burden (base + 1), Nat.add_right_comm base 1 burden]
    exact h2
  exact Becoming.Naturals.le_sub_of_add_le h3

theorem nat_sub_lt_base_of_gt {base reward burden : Nat}
    (hGt : reward < burden) (hLe : burden ≤ base + reward) :
    base + reward - burden < base := by
  have h1 : base + reward + 1 ≤ base + burden := Nat.add_lt_add_left hGt base
  have h2 : base + reward - burden + burden = base + reward :=
    Becoming.Naturals.sub_add_cancel hLe
  have h3 : (base + reward - burden + 1) + burden ≤ base + burden := by
    rw [Nat.add_right_comm (base + reward - burden) 1 burden, h2]
    exact h1
  exact Becoming.le_of_add_le_add_right burden h3

/-- **Deception Blocked by Burdened Separating Signal (`deception_blocked_by_burdened_separating_signal`, `0` axioms):**
Given a readout `sig` assumed to refine `obs` so `isStrong` is exact (`Closed` under `(obs, sig)`),
AND single-crossing sender burdens `burdenStrong < reward < burdenWeak`:
1. `Kernel.Modal.widening_refines_separates` proves `(obs, sig)` strictly refines `obs` and eliminates
   the `obs`-coarse deception gap;
2. Capable actors strictly gain by emitting (`false < true`), while weak actors strictly lose by
   mimicking (`true < false`) under `signalBaseScore` (a single-crossing sender inequality, without
   modeling Bayesian priors or receiver best-response equilibria). -/
theorem deception_blocked_by_burdened_separating_signal {St Obs Sig : Type}
    (obs : St → Obs) (sig : St → Sig) (isStrong : St → Prop)
    (ch : SeparatingSignalChannel)
    {sStrong sWeak : St}
    (hObsEq : obs sStrong = obs sWeak)
    (hStrong : isStrong sStrong) (hWeak : ¬ isStrong sWeak)
    (hSigExact : ∃ cert : St → Prop,
      Closed (fun a b => obs a = obs b ∧ sig a = sig b) cert ∧ ∀ s, cert s ↔ isStrong s) :
    SeparatingSignalBlocksDeceptionWitness obs sig isStrong ch sStrong sWeak := by
  let agreeC : St → St → Prop := fun a b => obs a = obs b
  let agreeW : St → St → Prop := fun a b => obs a = obs b ∧ sig a = sig b
  have hRef : ∀ x y, agreeW x y → agreeC x y := fun _ _ h => h.1
  have hSep := widening_refines_separates (AgreeCoarse := agreeC) (AgreeWide := agreeW)
    (PropU := isStrong) hRef hObsEq hStrong hWeak hSigExact
  exact {
    coarseSplit := ⟨hObsEq, hStrong, hWeak⟩
    sigRefinesCoarse := ⟨hRef, hSep.2.2.2⟩
    noCoarseExactCert := hSep.2.1
    refinedSeparatesPair := hSep.2.2.1
    strongPrefersSignal := fun base _ => nat_sub_gt_base_of_lt ch.strongAffordable
    weakRefusesMimicry := fun base hLe => nat_sub_lt_base_of_gt ch.weakProhibitive hLe
  }

/-- Concrete separating-signal witness on `PostureState` (`sig p := p.trueCapability`) and
`SeparatingSignalChannel` (`reward = 4, burdenStrong = 2, burdenWeak = 7`). -/
def concreteSignalChannel : SeparatingSignalChannel where
  reward := 4
  burdenStrong := 2
  burdenWeak := 7
  strongAffordable := Nat.lt_succ_of_le (Nat.le_succ 2)
  weakProhibitive := Nat.lt_succ_of_le (Nat.le_add_right 4 2)

theorem concrete_separating_signal_witness :
    SeparatingSignalBlocksDeceptionWitness postureObs (fun p => p.trueCapability)
      postureRealThreat concreteSignalChannel postureRealAssault postureHollowMask :=
  deception_blocked_by_burdened_separating_signal
    postureObs (fun p => p.trueCapability) postureRealThreat concreteSignalChannel
    rfl rfl Bool.noConfusion
    ⟨postureRealThreat, fun _ hx _ ⟨_, hSig⟩ => hSig.symm.trans hx, fun _ => Iff.rfl⟩

/-! ## §2. Schelling Self-Binding Commitment Paradox & Brinkmanship Mutual-Ruin Wall -/

/-- Two-stage sequential confrontation utilities `(uRival, uDefender)`:
- `accommodate` (`false`): `(2, 3)` regardless of Defender's off-path move;
- `challenge` (`true`), `retreat` (`false`): `(3, 1)` (Rival wins prize, Defender retreats);
- `challenge` (`true`), `standFirm` (`true`): `(0, 0)` (mutual clash, Defender prefers `retreat` ex-post). -/
def schellingUtility : Bool → Bool → Nat × Nat
  | false, _     => (2, 3)
  | true,  false => (3, 1)
  | true,  true  => (0, 0)

def schellingClose (h : (Unit × Bool) × Bool) : Nat × Nat :=
  schellingUtility h.1.2 h.2

/-- First mover (`Rival`): chooses between `accommodate` (`false`) and `challenge` (`true`). -/
def schellingRival : OpenGame Unit (Nat × Nat) (Unit × Bool) (Nat × Nat) :=
  decision Prod.fst (fun _ => false) (fun _ => [true])

/-- Wider-menu second mover (`Defender`): can choose either `retreat` (`false`) or `standFirm` (`true`). -/
def schellingWideDefender : OpenGame (Unit × Bool) (Nat × Nat) ((Unit × Bool) × Bool) (Nat × Nat) :=
  decision Prod.snd (fun _ => false) (fun _ => [true])

/-- Narrowed-menu self-binding second mover (`Defender`, 破釜沉舟): `retreat` removed, leaving `[true]`. -/
def schellingBoundDefender : OpenGame (Unit × Bool) (Nat × Nat) ((Unit × Bool) × Bool) (Nat × Nat) :=
  decision Prod.snd (fun _ => true) (fun _ => [])

theorem wide_retreat_after_challenge : ∀ y : Bool,
    (∀ b, b ∈ [false, true] → (schellingUtility true b).2 ≤ (schellingUtility true y).2) → y = false
  | false, _ => rfl
  | true, m => absurd (m false (List.Mem.head _)) (Nat.not_le_of_gt (Nat.lt_succ_self 0))

theorem wide_rival_challenges (f : Bool → Bool) (ht : f true = false) : ∀ r : Bool,
    (∀ a, a ∈ [false, true] → (schellingUtility a (f a)).1 ≤ (schellingUtility r (f r)).1) → r = true
  | true, _ => rfl
  | false, m => by
    have hBound := m true (List.Mem.tail _ (List.Mem.head _))
    rw [ht] at hBound
    exact False.elim (Nat.not_le_of_gt (Nat.lt_succ_self 2) hBound)

theorem bound_must_stand (y : Bool) (hMem : y ∈ [true]) : y = true :=
  match hMem with
  | .head _ => rfl

theorem bound_rival_accommodates (f : Bool → Bool) (ht : f true = true) : ∀ r : Bool,
    (∀ a, a ∈ [false, true] → (schellingUtility a (f a)).1 ≤ (schellingUtility r (f r)).1) → r = false
  | false, _ => rfl
  | true, m => by
    have hBound := m false (List.Mem.head _)
    rw [ht] at hBound
    exact False.elim (Nat.not_le_of_gt (Nat.succ_pos 1) hBound)

/-- Concrete wide equilibrium profile: Rival challenges (`true`), Defender retreats (`false`). -/
def wideEquilProfile : (Unit → Bool) × (Unit × Bool → Bool) :=
  (fun _ => true, fun _ => false)

theorem wideEquilProfile_perfect :
    (seqPerfect schellingRival schellingWideDefender).Equil () schellingClose wideEquilProfile := by
  refine ⟨⟨List.Mem.tail _ (List.Mem.head _), ?_⟩, ?_⟩
  · intro a _
    cases a with
    | false => exact Nat.le_succ 2
    | true => exact Nat.le_refl 3
  · intro y
    match y with
    | ((), false) =>
      refine ⟨List.Mem.head _, ?_⟩
      intro b _
      cases b <;> exact Nat.le_refl 3
    | ((), true) =>
      refine ⟨List.Mem.head _, ?_⟩
      intro b _
      cases b with
      | false => exact Nat.le_refl 1
      | true => exact Nat.zero_le 1

/-- Concrete narrowed-menu equilibrium profile: Rival accommodates (`false`), Defender stands firm (`true`). -/
def boundEquilProfile : (Unit → Bool) × (Unit × Bool → Bool) :=
  (fun _ => false, fun _ => true)

theorem boundEquilProfile_perfect :
    (seqPerfect schellingRival schellingBoundDefender).Equil () schellingClose boundEquilProfile := by
  refine ⟨⟨List.Mem.head _, ?_⟩, ?_⟩
  · intro a _
    cases a with
    | false => exact Nat.le_refl 2
    | true => exact Nat.zero_le 2
  · intro y
    refine ⟨List.Mem.head _, ?_⟩
    intro b hb
    rw [bound_must_stand b hb]
    exact Nat.le_refl _

/-- Named Prop-witness (`Gate 3b`) for Schelling's self-binding option-removal paradox on
`Becoming.OpenGames.seqPerfect`. -/
structure SchellingCommitmentWitness : Prop where
  wideEquilibriumExists :
    ∃ p, (seqPerfect schellingRival schellingWideDefender).Equil () schellingClose p
  boundEquilibriumExists :
    ∃ p, (seqPerfect schellingRival schellingBoundDefender).Equil () schellingClose p
  everyWideEquilibriumGivesOne :
    ∀ p, (seqPerfect schellingRival schellingWideDefender).Equil () schellingClose p →
      (schellingClose ((seqPerfect schellingRival schellingWideDefender).play p ())).2 = 1
  everyBoundEquilibriumGivesThree :
    ∀ p, (seqPerfect schellingRival schellingBoundDefender).Equil () schellingClose p →
      (schellingClose ((seqPerfect schellingRival schellingBoundDefender).play p ())).2 = 3
  narrowingStrictlyImproves :
    ∀ pWide pBound,
      (seqPerfect schellingRival schellingWideDefender).Equil () schellingClose pWide →
      (seqPerfect schellingRival schellingBoundDefender).Equil () schellingClose pBound →
      (schellingClose ((seqPerfect schellingRival schellingWideDefender).play pWide ())).2 <
      (schellingClose ((seqPerfect schellingRival schellingBoundDefender).play pBound ())).2

/-- **Schelling Option Removal Strictly Improves Equilibrium (`schelling_option_removal_strictly_improves_equilibrium`, `0` axioms):**
In this concrete two-player sequential `OpenGames.seqPerfect` witness (with exogenous, burden-free,
publicly observed option removal), removing `retreat` (`false`) from the second mover's menu
transforms every `seqPerfect` equilibrium from `(challenge, retreat)` with utility `1` into
`(accommodate, standFirm)` with utility `3`, illustrating `cx-econ-schelling-commitment`. -/
theorem schelling_option_removal_strictly_improves_equilibrium :
    SchellingCommitmentWitness := by
  have hWide : ∀ p, (seqPerfect schellingRival schellingWideDefender).Equil () schellingClose p →
      (schellingClose ((seqPerfect schellingRival schellingWideDefender).play p ())).2 = 1 := by
    intro p hp
    have ht : p.2 ((), true) = false := wide_retreat_after_challenge (p.2 ((), true)) (hp.2 ((), true)).2
    have hr : p.1 () = true := wide_rival_challenges (fun a => p.2 ((), a)) ht (p.1 ()) hp.1.2
    show (schellingUtility (p.1 ()) (p.2 ((), p.1 ()))).2 = 1
    rw [hr, ht]
    rfl
  have hBound : ∀ p, (seqPerfect schellingRival schellingBoundDefender).Equil () schellingClose p →
      (schellingClose ((seqPerfect schellingRival schellingBoundDefender).play p ())).2 = 3 := by
    intro p hp
    have ht : p.2 ((), true) = true := bound_must_stand (p.2 ((), true)) (hp.2 ((), true)).1
    have hr : p.1 () = false := bound_rival_accommodates (fun a => p.2 ((), a)) ht (p.1 ()) hp.1.2
    show (schellingUtility (p.1 ()) (p.2 ((), p.1 ()))).2 = 3
    rw [hr]
    rfl
  exact {
    wideEquilibriumExists := ⟨wideEquilProfile, wideEquilProfile_perfect⟩
    boundEquilibriumExists := ⟨boundEquilProfile, boundEquilProfile_perfect⟩
    everyWideEquilibriumGivesOne := hWide
    everyBoundEquilibriumGivesThree := hBound
    narrowingStrictlyImproves := fun pW pB hW hB => by
      rw [hWide pW hW, hBound pB hB]
      exact Nat.lt_succ_of_le (Nat.le_succ 1)
  }

/-- Hidden threshold worlds in bilateral brinkmanship: either adversary backs down (`lowThreshold`)
or both sides have burned bridges (`highThreshold`). -/
inductive BrinkmanshipWorld where
  | lowThreshold
  | highThreshold

def brinkmanshipObs (_ : BrinkmanshipWorld) : Unit := ()

def isLowThreshold (w : BrinkmanshipWorld) : Prop := w = .lowThreshold

/-- Simultaneous brinkmanship outcome utilities `(uA, uB)`:
`(false, false)` = mutual de-escalation `(2, 2)`; `(true, true)` = mutual ruin `(0, 0)`. -/
def brinkmanshipUtility : Bool → Bool → Nat × Nat
  | false, false => (2, 2)
  | true,  false => (3, 1)
  | false, true  => (1, 3)
  | true,  true  => (0, 0)

def brinkmanshipClose : (Unit × Bool) × (Unit × Bool) → (Nat × Nat) × (Nat × Nat) :=
  oneShotClose (fun a b => (brinkmanshipUtility a b).1) (fun a b => (brinkmanshipUtility a b).2)

/-- Named Prop-witness (`Gate 3b`) for the brinkmanship failure wall: bilateral irreversible
commitment (`oneShot true [] true []`) across an unresolved `FiberSplit` forces mutual ruin `(0, 0)`,
strictly below mutual restraint `(2, 2)`. -/
structure OvercommitmentBrinkmanshipWallWitness : Prop where
  unresolvedThresholdSplit : FiberSplit brinkmanshipObs isLowThreshold
  noObsClosedThresholdCert :
    ∀ cert : BrinkmanshipWorld → Prop,
      Closed (fun a b => brinkmanshipObs a = brinkmanshipObs b) cert →
      ¬ ((∀ w, isLowThreshold w → cert w) ∧ (∀ w, cert w → isLowThreshold w))
  bilateralBoundForcesClash :
    ∀ p, (oneShot true [] true []).Equil ((), ()) brinkmanshipClose p →
      (oneShot true [] true []).play p ((), ()) = (((), true), ((), true))
  mutualRuinBelowRestraint :
    ∀ p, (oneShot true [] true []).Equil ((), ()) brinkmanshipClose p →
      let outcome := brinkmanshipClose ((oneShot true [] true []).play p ((), ()))
      outcome.1.1 = 0 ∧ outcome.1.2 = 0 ∧
      outcome.1.1 < (brinkmanshipUtility false false).1 ∧
      outcome.1.2 < (brinkmanshipUtility false false).2

/-- **Overcommitment Brinkmanship Mutual Ruin Wall (`overcommitment_brinkmanship_mutual_ruin_wall`, `0` axioms):**
Pairs a forced bilateral commitment game (`oneShot true [] true []`, whose unique `OpenGames.par`
equilibrium yields mutual ruin `(0, 0)` strictly below restraint `(2, 2)`) with an independent
`FiberSplit` threshold-uncertainty witness (`brinkmanshipObs`) showing no `brinkmanshipObs`-closed
certificate separates yielding vs. non-yielding adversaries. -/
theorem overcommitment_brinkmanship_mutual_ruin_wall :
    OvercommitmentBrinkmanshipWallWitness := by
  have hSplit : FiberSplit brinkmanshipObs isLowThreshold :=
    ⟨.lowThreshold, .highThreshold, rfl, rfl, fun h => BrinkmanshipWorld.noConfusion h⟩
  have hForces : ∀ p, (oneShot true [] true []).Equil ((), ()) brinkmanshipClose p →
      (oneShot true [] true []).play p ((), ()) = (((), true), ((), true)) := by
    intro p hp
    have hA : p.1 () = true := bound_must_stand (p.1 ()) hp.1.1
    have hB : p.2 () = true := bound_must_stand (p.2 ()) hp.2.1
    show (((), p.1 ()), ((), p.2 ())) = (((), true), ((), true))
    rw [hA, hB]
  exact {
    unresolvedThresholdSplit := hSplit
    noObsClosedThresholdCert := fun cert hClosed =>
      fiberSplit_refutes_closed_cert hSplit cert hClosed
    bilateralBoundForcesClash := hForces
    mutualRuinBelowRestraint := fun p hp => by
      have hPlay := hForces p hp
      have hEval : brinkmanshipClose ((oneShot true [] true []).play p ((), ())) = ((0, 0), (0, 0)) := by
        rw [hPlay]
        rfl
      rw [hEval]
      exact ⟨rfl, rfl, Nat.succ_pos 1, Nat.succ_pos 1⟩
  }

/-! ## §3. Bilateral OODA Tempo Dominance (`Becoming.DeadlineCore.CutAt`) -/

/-- Named Prop-witness (`Gate 3b`) for OODA tempo preemption across a `DeadlineCore.CutAt` horizon. -/
structure TempoPreemptionWitness (Rec : Nat → Prop) (N t δFast δSlow : Nat) : Prop where
  fastCompletesInTime : Rec (t + δFast)
  slowMissesCut : ¬ Rec (t + δSlow)
  slowStaysUnrecoverable : ∀ k, ¬ Rec (t + δSlow + k)
  asymmetryIsStrict : δFast < δSlow

/-- **Tempo Asymmetry Preempts Slow Responder (`tempo_asymmetry_preempts_slow_responder`, `0` axioms):**
Under an antitone recoverability predicate `Rec` with deadline cut `cut : CutAt Rec N`, if the
fast actor's turnaround `δFast` completes strictly before `N` (`t + δFast < N`) while the slow
responder's turnaround `δSlow` reaches or exceeds `N` (`N ≤ t + δSlow`), then via
`DeadlineCore.CutAt.turn_in_time_iff` and `DeadlineCore.CutAt.late_turn_fails`, the fast actor
recovers in time while the slow responder permanently misses the window. -/
theorem tempo_asymmetry_preempts_slow_responder {Rec : Nat → Prop}
    (hAnti : AntitoneNat Rec) {N t δFast δSlow : Nat}
    (cut : CutAt Rec N) (hFast : t + δFast < N) (hSlow : N ≤ t + δSlow) :
    TempoPreemptionWitness Rec N t δFast δSlow :=
  { fastCompletesInTime := (CutAt.turn_in_time_iff hAnti cut t δFast).mpr hFast
    slowMissesCut := CutAt.late_turn_fails hAnti cut hSlow
    slowStaysUnrecoverable := fun k =>
      CutAt.late_turn_fails hAnti cut (Nat.le_trans hSlow (Nat.le_add_right (t + δSlow) k))
    asymmetryIsStrict :=
      Becoming.Naturals.le_of_add_le_add_left (k := t) (Nat.lt_of_lt_of_le hFast hSlow) }

/-- Concrete reserve-drain OODA witness built directly on `Becoming.DeadlineCore.monotone_reserve_antitone`:
`floor = 4`, `reserve = 10`, cumulative drain `id`, critical cut `N = 7`, initiation `t = 1`,
`δFast = 2`, `δSlow = 6`. -/
theorem ooda_tempo_preemption_witness :
    TempoPreemptionWitness (fun step => 4 ≤ 10 - step) 7 1 2 6 := by
  have hAnti : AntitoneNat (fun step => 4 ≤ 10 - step) :=
    monotone_reserve_antitone (Nat.succ_pos 3) (Nat.le_add_right 4 6)
      (fun _ _ h => h)
  have hCut : CutAt (fun step => 4 ≤ 10 - step) 7 := by
    refine ⟨Nat.not_le_of_gt (Nat.lt_succ_self 3), fun n hn => ?_⟩
    exact (reserve_margin_viable_iff (Nat.succ_pos 3) (Nat.le_add_right 4 6)).mpr
      (Nat.le_of_lt_succ hn)
  exact tempo_asymmetry_preempts_slow_responder hAnti hCut
    (Nat.lt_succ_of_le (Nat.le_add_right 3 3))
    (Nat.le_refl 7)

end ReflexiveEpistemicGame.DeceptionCommitmentAndDeterrence
