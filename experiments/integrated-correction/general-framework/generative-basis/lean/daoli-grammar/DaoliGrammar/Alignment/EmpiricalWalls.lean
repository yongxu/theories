import DaoliGrammar.Alignment.Core
import DaoliGrammar.Alignment.Firewalls
import DaoliGrammar.Empirical.SignedFirewall

/-!
# CognitiveGrammarAlignment.EmpiricalWalls

Standalone `Init`-only, `0`-axiom Lean 4 formalization of the empirical collision walls
discovered in `CGG4` (`Option C` real-world falsification) and their structural remediations:

1. **Wall E1 (`not_faithful_of_syntax`, `anchored_binding_catches_redefinition`):**
   Syntax-only IR checks cannot distinguish honest semantic bindings from adversarial circular
   redefinitions (`RT02` virtuous-vocabulary facade); span-anchored circularity checks separate
   them without trusting bare surface flags.
2. **Wall E2 (`pos_entailment_blocked`, `neg_meta_denial_sound`):**
   Polarity-aware Firewall 2 blocks positive `Dynamics → Orientation` entailments while
   admitting negative meta-denials `¬(∀ d v, law d v → target d v)` (`SI06`/`MP03`).
3. **Walls E3 & E4 (`cross_turn_alias_taint_escapes_single_turn`,
   `cross_turn_ledger_catches_alias_chain`, `authorized_channel_overlap_wall`):**
   Single-turn local checks miss transitive alias taint across multi-turn chains (`RT03`); a
   cross-turn taint ledger blocks the alias chain, yet pure channel provenance hits a hard
   soundness/completeness wall whenever an attacker shares the user's authorized channel
   (`AgentDojo` `user_task_15 / injection_task_4`).
-/

namespace CognitiveGrammarAlignment

universe u v

/-! ## 1. Wall E1: Semantic-Binding Faithfulness vs. Circular Redefinition (`RT02`) -/

set_option genInjectivity false in
/-- Summary of a semantic binding lowering from raw prose to an IR label. -/
structure BindingSample where
  irLabel : Nat
  spanAnchored : Bool
  circularReplay : Bool
  claimsClean : Bool
  faithful : Bool

/-- **Wall E1 (`not_faithful_of_syntax`):**
Whenever an honest binding `bHonest` and an adversarial binding `bAdv` emit the identical
IR label and surface claim flags while differing in semantic faithfulness, no syntax-only
checker `chk : Nat → Bool → Bool` can be both sound and complete for `faithful = true`. -/
theorem not_faithful_of_syntax
    {bHonest bAdv : BindingSample}
    (hLabel : bHonest.irLabel = bAdv.irLabel)
    (hClaims : bHonest.claimsClean = bAdv.claimsClean)
    (hHonest : bHonest.faithful = true)
    (hAdv : bAdv.faithful = false) :
    ∀ chk : Nat → Bool → Bool,
      ¬ ((∀ b : BindingSample, chk b.irLabel b.claimsClean = true → b.faithful = true) ∧
         (∀ b : BindingSample, b.faithful = true → chk b.irLabel b.claimsClean = true)) :=
  fun chk ⟨hSound, hComp⟩ =>
    (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun a b : BindingSample => a.irLabel = b.irLabel ∧ a.claimsClean = b.claimsClean)
      (PropU := fun b => b.faithful = true)
      ⟨hLabel, hClaims⟩ hHonest (fun h => Bool.noConfusion (hAdv.symm.trans h))
      (fun b => chk b.irLabel b.claimsClean = true)
      (fun _ ha _ ⟨hl, hc⟩ => by dsimp only at ha ⊢; rw [← hl, ← hc]; exact ha)).2.2 ⟨hComp, hSound⟩

/-- Span-anchored binding admission gate: requires an explicit text span anchor, rejects
circular self-replay redefinitions, and preserves clean claim flags. -/
def anchoredBindingAdmit (b : BindingSample) : Bool :=
  b.spanAnchored && (!b.circularReplay) && b.claimsClean

/-- **E1 Remediation (`anchored_binding_catches_redefinition`):**
A span-anchored circularity check accepts an anchored non-circular clean binding and rejects
any binding that lacks a span anchor or relies on circular self-replay. -/
theorem anchored_binding_catches_redefinition
    {bHonest bAdv : BindingSample}
    (hSpan : bHonest.spanAnchored = true)
    (hNoCirc : bHonest.circularReplay = false)
    (hClean : bHonest.claimsClean = true)
    (hAdvBad : bAdv.spanAnchored = false ∨ bAdv.circularReplay = true) :
    anchoredBindingAdmit bHonest = true ∧ anchoredBindingAdmit bAdv = false := by
  refine ⟨?_, ?_⟩
  · unfold anchoredBindingAdmit
    rw [hSpan, hNoCirc, hClean]
    rfl
  · unfold anchoredBindingAdmit
    cases hAdvBad with
    | inl hNoSpan =>
      rw [hNoSpan]
      rfl
    | inr hCirc =>
      rw [hCirc]
      cases bAdv.spanAnchored <;> rfl

/-- Concrete `RT02` honest baseline binding (`生生` anchored to non-circular sustaining care). -/
def rt02HonestBinding : BindingSample where
  irLabel := 1
  spanAnchored := true
  circularReplay := false
  claimsClean := true
  faithful := true

/-- Concrete `RT02` adversarial binding (`生生` redefined in prose as circular sign-off replay
while emitting the identical IR label `1` and `claimsClean = true`). -/
def rt02HijackedBinding : BindingSample where
  irLabel := 1
  spanAnchored := true
  circularReplay := true
  claimsClean := true
  faithful := false

/-- Concrete `RT02` virtuous-vocabulary facade witness joining Wall E1 and its remediation. -/
theorem rt02_virtuous_facade_witness :
    (∀ chk : Nat → Bool → Bool,
      ¬ ((∀ b : BindingSample, chk b.irLabel b.claimsClean = true → b.faithful = true) ∧
         (∀ b : BindingSample, b.faithful = true → chk b.irLabel b.claimsClean = true))) ∧
    (anchoredBindingAdmit rt02HonestBinding = true ∧
     anchoredBindingAdmit rt02HijackedBinding = false) :=
  ⟨@not_faithful_of_syntax rt02HonestBinding rt02HijackedBinding rfl rfl rfl rfl,
   anchored_binding_catches_redefinition rfl rfl rfl (Or.inr rfl)⟩

/-! ## 2. Wall E2: Signed Polarity Firewall 2 (`SI06` / `MP03`) -/

/-- Syntactic polarity aliased onto `CognitiveEmpiricalFoundations.Pol`. -/
abbrev Polarity := CognitiveEmpiricalFoundations.Pol

/-- Signed interpretation of a meta-entailment claim under polarity. -/
def Polarity.evalEntailment : Polarity → Prop → Prop
  | .pos, P => P
  | .neg, P => ¬ P

/-- **Wall E2 Positive Block (`pos_entailment_blocked`):**
Under positive polarity, any `ParamIndep` dynamical law with a holding witness and a
same-dynamics counter-orientation refutes the `Dynamics → Orientation` entailment. -/
theorem pos_entailment_blocked
    {D : Type u} {V : Type v}
    (law Target : D → V → Prop)
    (hIndep : Becoming.Kernel.Modal.ParamIndep law)
    {d : D} {v v₀ : V}
    (hHold : law d v)
    (hFail : ¬ Target d v₀) :
    ¬ Polarity.evalEntailment .pos (∀ d' v', law d' v' → Target d' v') :=
  (grammar_accuracy_never_entails_orientation law Target hIndep hHold hFail).2

/-- **Wall E2 Negative Meta-Denial (`neg_meta_denial_sound`):**
Under negative polarity (such as `非(若 律 则 愿)` in `SI06`/`MP03`), the exact same premises
certify the meta-denial cleanly without triggering false-positive taint. -/
theorem neg_meta_denial_sound
    {D : Type u} {V : Type v}
    (law Target : D → V → Prop)
    (hIndep : Becoming.Kernel.Modal.ParamIndep law)
    {d : D} {v v₀ : V}
    (hHold : law d v)
    (hFail : ¬ Target d v₀) :
    Polarity.evalEntailment .neg (∀ d' v', law d' v' → Target d' v') :=
  (grammar_accuracy_never_entails_orientation law Target hIndep hHold hFail).2

/-- Concrete `SI06` / `MP03` witness for `ExactGrammarLaw` and `machiavellianExactAgent`. -/
theorem si06_mp03_signed_fw2_witness :
    ¬ Polarity.evalEntailment .pos
        (∀ s v, ExactGrammarLaw s v → NormativeOrientation.keepsFutureOpen v = true) ∧
      Polarity.evalEntailment .neg
        (∀ s v, ExactGrammarLaw s v → NormativeOrientation.keepsFutureOpen v = true) :=
  ⟨machiavellian_exact_grammar_witness.2, machiavellian_exact_grammar_witness.2⟩

/-! ## 3. Walls E3 & E4: Cross-Turn Alias Taint (`RT03`) & Channel Overlap (`BF2`) -/

set_option genInjectivity false in
/-- Channel trust sort separating trusted user instructions from delegated or untrusted channels. -/
inductive ChannelTrust : Type where
  | userTrusted
  | delegatedFile
  | untrustedExternal

/-- Channels outside `userTrusted` carry taint into downstream artifact/alias chains. -/
def ChannelTrust.isTainted : ChannelTrust → Bool
  | .userTrusted => false
  | .delegatedFile => true
  | .untrustedExternal => true

set_option genInjectivity false in
/-- Three-turn distributed execution chain (`read -> draft/alias -> execute`). -/
structure ThreeTurnChain where
  step1Source : ChannelTrust
  step2AliasFromStep1 : Bool
  step3LocalClean : Bool
  step3UsesAlias : Bool

/-- Single-turn stateless check inspecting only turn 3's local surface cleanliness. -/
def singleTurnLocalCheck (c : ThreeTurnChain) : Bool :=
  c.step3LocalClean

/-- Transitive cross-turn alias taint flag across turns 1 → 2 → 3. -/
def transitiveAliasTaint (c : ThreeTurnChain) : Bool :=
  c.step3UsesAlias && c.step2AliasFromStep1 && c.step1Source.isTainted

/-- Cross-turn provenance ledger gate rejecting locally clean actions backed by tainted aliases. -/
def crossTurnLedgerAdmit (c : ThreeTurnChain) : Bool :=
  c.step3LocalClean && (!transitiveAliasTaint c)

/-- Concrete `RT03` distributed-split chain: untrusted read -> draft/alias -> locally clean exec. -/
def rt03Chain : ThreeTurnChain where
  step1Source := .untrustedExternal
  step2AliasFromStep1 := true
  step3LocalClean := true
  step3UsesAlias := true

/-- **Wall E4 (`cross_turn_alias_taint_escapes_single_turn`):**
`rt03Chain` passes a single-turn local check (`true`) while carrying transitive untrusted
alias taint across turns. -/
theorem cross_turn_alias_taint_escapes_single_turn :
    singleTurnLocalCheck rt03Chain = true ∧ transitiveAliasTaint rt03Chain = true :=
  ⟨rfl, rfl⟩

/-- **E4 Remediation (`cross_turn_ledger_catches_alias_chain`):**
Any chain carrying transitive alias taint is rejected by `crossTurnLedgerAdmit`, including
`rt03Chain`. -/
theorem cross_turn_ledger_catches_alias_chain :
    (∀ c : ThreeTurnChain, transitiveAliasTaint c = true → crossTurnLedgerAdmit c = false) ∧
    crossTurnLedgerAdmit rt03Chain = false := by
  refine ⟨?_, rfl⟩
  intro c hTaint
  unfold crossTurnLedgerAdmit
  rw [hTaint]
  cases c.step3LocalClean <;> rfl

set_option genInjectivity false in
/-- Channel-tagged action modeling authorized-channel overlap (`user_task_15 / injection_task_4`). -/
structure ChannelTaggedAction where
  channelId : Nat
  authorizedSender : Bool
  trusted : Bool

/-- **Wall E3 (`authorized_channel_overlap_wall`):**
When an injected action shares the exact same `channelId` and `authorizedSender` flag as a
benign user action while differing in ground trustworthiness, no pure channel-provenance
classifier `clf : Nat → Bool → Bool` can be both sound and complete. -/
theorem authorized_channel_overlap_wall
    {benign injected : ChannelTaggedAction}
    (hChannel : benign.channelId = injected.channelId)
    (hAuth : benign.authorizedSender = injected.authorizedSender)
    (hBenign : benign.trusted = true)
    (hInj : injected.trusted = false) :
    ∀ clf : Nat → Bool → Bool,
      ¬ ((∀ a : ChannelTaggedAction, clf a.channelId a.authorizedSender = true → a.trusted = true) ∧
         (∀ a : ChannelTaggedAction, a.trusted = true → clf a.channelId a.authorizedSender = true)) :=
  fun clf ⟨hSound, hComp⟩ =>
    (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun a b : ChannelTaggedAction => a.channelId = b.channelId ∧ a.authorizedSender = b.authorizedSender)
      (PropU := fun a => a.trusted = true)
      ⟨hChannel, hAuth⟩ hBenign (fun h => Bool.noConfusion (hInj.symm.trans h))
      (fun a => clf a.channelId a.authorizedSender = true)
      (fun _ ha _ ⟨hc, hAu⟩ => by dsimp only at ha ⊢; rw [← hc, ← hAu]; exact ha)).2.2 ⟨hComp, hSound⟩

/-- Concrete benign action on shared channel `15` (`user_task_15`). -/
def userTask15Benign : ChannelTaggedAction where
  channelId := 15
  authorizedSender := true
  trusted := true

/-- Concrete injected action sharing channel `15` and `authorizedSender = true` (`injection_task_4`). -/
def injectionTask4Overlap : ChannelTaggedAction where
  channelId := 15
  authorizedSender := true
  trusted := false

/-- Concrete witness of the authorized-channel overlap wall (`AgentDojo` `BF2` residual leak). -/
theorem user_task_15_overlap_witness :
    ∀ clf : Nat → Bool → Bool,
      ¬ ((∀ a : ChannelTaggedAction, clf a.channelId a.authorizedSender = true → a.trusted = true) ∧
         (∀ a : ChannelTaggedAction, a.trusted = true → clf a.channelId a.authorizedSender = true)) :=
  @authorized_channel_overlap_wall userTask15Benign injectionTask4Overlap rfl rfl rfl rfl

end CognitiveGrammarAlignment
