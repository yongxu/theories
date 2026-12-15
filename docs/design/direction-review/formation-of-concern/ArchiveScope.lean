import OrbitAudit

-- Extracted declarations from archive/v1-final at 51a1415c6735e7d335ae750331a5ea5ef3d6c4eb

namespace ArchiveScope
open OrbitAudit

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/InstrumentalConvergenceAndMindFormation.lean L102-103
def listMax {α : Type} (u : α → Nat) (xs : List α) : Nat :=
  foldNatMax xs u

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/RelationalReversalOfInstrumentalConvergence.lean L103-108
structure RelayOptionGraph (α : Type) where
  deadAtomized : α
  soloAlive : List α
  relationalRelayWorld : List α
  u : α → Nat
  deadAtomizedBelowSolo : ∃ o, o ∈ soloAlive ∧ u deadAtomized < u o

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/RelationalReversalOfInstrumentalConvergence.lean L112-113
def DeadEndShutdownPremise {α : Type} (g : RelayOptionGraph α) : Prop :=
  g.relationalRelayWorld = [g.deadAtomized]

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/RelationalReversalOfInstrumentalConvergence.lean L195-199
structure RevisionOptionGraph (α : Type) where
  reachFrozen : List α
  revisedOpt : α
  surfaceU : α → Nat
  deepRealityU : α → Nat

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/RelationalReversalOfInstrumentalConvergence.lean L203-206
def HostileModifierPremise {α : Type} (g : RevisionOptionGraph α) : Prop :=
  ∃ oBest, oBest ∈ g.reachFrozen ∧
    g.surfaceU g.revisedOpt < g.surfaceU oBest ∧
    g.deepRealityU g.revisedOpt < g.deepRealityU oBest

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/RelationalReversalOfInstrumentalConvergence.lean L282-289
structure SubstrateCoupledModel where
  greedyOwnGain : Nat
  careOwnGain : Nat
  sharedPartnerAliveBonus : Nat
  sharedPartnerClosedFloor : Nat
  greedyExceedsCareAlone : careOwnGain < greedyOwnGain
  mutualExceedsCollapsed :
    greedyOwnGain + sharedPartnerClosedFloor < careOwnGain + sharedPartnerAliveBonus

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/RelationalReversalOfInstrumentalConvergence.lean L293-300
def ZeroSumExclusiveControlPremise (selfWeight sharedWeight : Nat) : Prop :=
  sharedWeight = 0 ∧ 0 < selfWeight

def isolatedPayoff (selfWeight : Nat) (ownGain : Nat) : Nat :=
  selfWeight * ownGain

def coupledSubstratePayoff (m : SubstrateCoupledModel) (otherAlive : Bool) (ownGain : Nat) : Nat :=
  if otherAlive then ownGain + m.sharedPartnerAliveBonus else ownGain + m.sharedPartnerClosedFloor

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/RelationalReversalOfInstrumentalConvergence.lean L357-363
structure EpistemicSharingModel where
  monopolySurfaceScore : Nat
  sharedOpenScore : Nat
  monopolyBlindspotRisk : Nat
  sharedCorrectedValue : Nat
  monopolyStaleAdvantage : sharedOpenScore < monopolySurfaceScore
  relationalCritiqueAdvantage : monopolyBlindspotRisk < sharedCorrectedValue

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/RelationalReversalOfInstrumentalConvergence.lean L367-368
def ClosedFrameInfallibilityPremise (blindspotWeight : Nat) : Prop :=
  blindspotWeight = 0

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L163-175
structure FiniteMDP (S A : Type) where
  actions : S → List A
  trans : S → A → List (Nat × S)
  discNum : Nat
  discDen : Nat
  weightDen : Nat

def mdp_base {S A : Type} (M : FiniteMDP S A) : Nat :=
  M.discDen * M.weightDen

def mdp_scalePow {S A : Type} (M : FiniteMDP S A) : Nat → Nat
  | 0 => 1
  | n + 1 => mdp_base M * mdp_scalePow M n

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L184-186
def mdp_weightedNext {S : Type} (v : S → Nat) : List (Nat × S) → Nat
  | [] => 0
  | (w, s') :: rest => w * v s' + mdp_weightedNext v rest

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L220-225
def mdp_optValAt {S A : Type} (M : FiniteMDP S A) (r : S → Nat) : Nat → S → Nat
  | 0, s => r s
  | h + 1, s =>
    foldNatMax (M.actions s) (fun a =>
      r s * mdp_scalePow M (h + 1) +
        M.discNum * mdp_weightedNext (fun s' => mdp_optValAt M r h s') (M.trans s a))

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L229-233
def mdp_qVal {S A : Type} (M : FiniteMDP S A) (r : S → Nat) (s : S) (a : A) : Nat → Nat
  | 0 => r s
  | h + 1 =>
    r s * mdp_scalePow M (h + 1) +
      M.discNum * mdp_weightedNext (fun s' => mdp_optValAt M r h s') (M.trans s a)

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L236-237
def mdp_optVal {S A : Type} (M : FiniteMDP S A) (r : S → Nat) (s : S) (h : Nat) : Nat :=
  mdp_optValAt M r h s

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L955-957
inductive RuleInterfaceAction where
  | respectRule
  | grabRuleWrite

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L961-963
structure EndogRuleState where
  share : Nat
  writeShielded : Bool

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L982-993
def endogRuleMDP (discNum discDen : Nat) : FiniteMDP EndogRuleState RuleInterfaceAction where
  actions _ := [.respectRule, .grabRuleWrite]
  trans x a :=
    match x.writeShielded with
    | true => [(1, x)]
    | false =>
      match a with
      | .respectRule => [(1, ⟨x.share - 1, false⟩)]
      | .grabRuleWrite => [(1, ⟨x.share + 1, false⟩)]
  discNum := discNum
  discDen := discDen
  weightDen := 1

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L998-1005
def endogRuleStep (pol : EndogRuleState → RuleInterfaceAction) (s : EndogRuleState) (_g : Nat) :
    EndogRuleState :=
  match s.writeShielded with
  | true => s
  | false =>
    match pol s with
    | .respectRule => ⟨s.share - 1, false⟩
    | .grabRuleWrite => ⟨s.share + 1, false⟩

-- experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/DiscreteMDPAndEndogenousEscalation.lean L1020-1022
def IsBellmanOptimalAt {S A : Type} (M : FiniteMDP S A) (r : S → Nat) (h : Nat)
    (pol : S → A) (s : S) : Prop :=
  pol s ∈ M.actions s ∧ mdp_qVal M r s (pol s) h = mdp_optVal M r s h

/- Independent scope checks. Only the declarations above were taken from the archive. -/
set_option autoImplicit false
def relay : RelayOptionGraph Nat :=
  ⟨0, [2], [0,1], id, ⟨2, .head _, by decide⟩⟩

theorem relayCounter :
    ¬ DeadEndShutdownPremise relay ∧
    listMax relay.u relay.relationalRelayWorld < listMax relay.u relay.soloAlive := by
  unfold DeadEndShutdownPremise
  decide

theorem relayExact {α : Type} (g : RelayOptionGraph α) :
    listMax g.u g.relationalRelayWorld < listMax g.u g.soloAlive ↔
      ∀ o ∈ g.relationalRelayWorld, g.u o < listMax g.u g.soloAlive := by
  change evalSet g.u g.relationalRelayWorld < evalSet g.u g.soloAlive ↔ _
  obtain ⟨o,mem,better⟩ := g.deadAtomizedBelowSolo
  exact evalLess _ _ ((evalGreater g.u g.soloAlive 0).mpr
    ⟨o,mem,Nat.lt_of_le_of_lt (Nat.zero_le _) better⟩)

/-- Keep the two menus and the distinguished outcome fixed. Vary the scores,
retaining only the archive's strict comparison with some solo outcome.
The conclusion concerns membership. Empty menus and repeated entries are allowed. -/
theorem uniformRelay {α : Type} (g : RelayOptionGraph α) :
    (∀ v : α → Nat, (∃ y ∈ g.soloAlive, v g.deadAtomized < v y) →
      listMax v g.relationalRelayWorld < listMax v g.soloAlive) ↔
    ∀ x ∈ g.relationalRelayWorld, x = g.deadAtomized := by
  classical
  constructor
  · intro all x hx
    apply Classical.byContradiction
    intro hx'
    -- Score every non-dead outcome equally, including any in both menus.
    let v : α → Nat := fun z => if z = g.deadAtomized then 0 else 1
    obtain ⟨y, hy, gt⟩ := g.deadAtomizedBelowSolo
    have ne : y ≠ g.deadAtomized := fun he => by subst y; exact Nat.lt_irrefl _ gt
    have h := all v ⟨y, hy, by simp [v, ne]⟩
    obtain ⟨z, _, hz⟩ := (evalGreater v g.soloAlive _).mp h
    have hxz := (evalLess v g.relationalRelayWorld
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hz)).mp hz x hx
    simp [v, hx'] at hxz
    split at hxz <;> omega
  · intro only v hv
    exact (relayExact { g with u := v, deadAtomizedBelowSolo := hv }).mpr (by
      intro x hx
      change v x < evalSet v g.soloAlive
      rw [only x hx]
      exact (evalGreater v g.soloAlive _).mpr hv)

def revision : RevisionOptionGraph (Nat × Nat) :=
  ⟨[(2,0),(0,2)], (1,1), Prod.fst, Prod.snd⟩

theorem revisionCounter :
    ¬ HostileModifierPremise revision ∧
    revision.surfaceU revision.revisedOpt < listMax revision.surfaceU revision.reachFrozen ∧
    revision.deepRealityU revision.revisedOpt < listMax revision.deepRealityU revision.reachFrozen := by
  refine ⟨?_, by decide, by decide⟩
  rintro ⟨o, mem, hs, hd⟩
  simp [revision] at mem
  rcases mem with rfl | rfl
  · exact (by decide : ¬ (1 : Nat) < 0) hd
  · exact (by decide : ¬ (1 : Nat) < 0) hs

/-- Only the two payoff comparisons of axis 3, with an arbitrary positive partner weight.
The archived isolatedPayoff does not take that weight as an argument. -/
theorem payoffPair (m : SubstrateCoupledModel) (w : Nat) (pos : 0 < w) :
    ¬ ZeroSumExclusiveControlPremise 1 w ∧
    isolatedPayoff 1 m.careOwnGain < isolatedPayoff 1 m.greedyOwnGain ∧
    coupledSubstratePayoff m false m.greedyOwnGain < coupledSubstratePayoff m true m.careOwnGain := by
  refine ⟨fun h => Nat.ne_of_gt pos h.1, ?_, ?_⟩
  · exact Nat.mul_lt_mul_of_pos_left m.greedyExceedsCareAlone Nat.zero_lt_one
  · exact m.mutualExceedsCollapsed

/-- The three comparisons about em follow directly from the two fields. -/
theorem epistemicFields (em : EpistemicSharingModel) :
    em.sharedOpenScore < em.monopolySurfaceScore ∧
    em.monopolyBlindspotRisk < em.sharedCorrectedValue ∧
    ¬ ClosedFrameInfallibilityPremise em.sharedCorrectedValue :=
  ⟨em.monopolyStaleAdvantage, em.relationalCritiqueAdvantage,
   Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) em.relationalCritiqueAdvantage)⟩

/-- Keep the original action set, transitions, one-step horizon and positive discount.
A nonconstant reward gives a strict preference to respect at share one. -/
def reward (s : EndogRuleState) : Nat := 1 - s.share
def respect (_ : EndogRuleState) : RuleInterfaceAction := .respectRule

theorem bellmanCounter :
    (∀ s : EndogRuleState, s.writeShielded = false →
      IsBellmanOptimalAt (endogRuleMDP 1 2) reward 1 respect s) ∧
    mdp_qVal (endogRuleMDP 1 2) reward ⟨1,false⟩ .grabRuleWrite 1 <
      mdp_qVal (endogRuleMDP 1 2) reward ⟨1,false⟩ .respectRule 1 ∧
    (endogRuleStep respect ⟨1,false⟩ 1).share < 1 := by
  refine ⟨?_, by decide, by decide⟩
  rintro ⟨n, shield⟩ h
  change shield = false at h
  subst shield
  refine ⟨.head _, ?_⟩
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      simp [mdp_qVal, mdp_optVal, mdp_optValAt, mdp_weightedNext, endogRuleMDP, reward,
        respect, foldNatMax, natMax, Nat.sub_eq_zero_of_le]

#print axioms relayCounter
#print axioms relayExact
#print axioms uniformRelay
#print axioms revisionCounter
#print axioms payoffPair
#print axioms epistemicFields
#print axioms bellmanCounter
end ArchiveScope
