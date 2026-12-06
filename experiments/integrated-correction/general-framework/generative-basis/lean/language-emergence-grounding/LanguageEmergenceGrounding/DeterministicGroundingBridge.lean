import Init

/-!
# Deterministic Grounding Bridge (`LanguageEmergenceGrounding.DeterministicGroundingBridge`)

Direction C of `LanguageEmergenceGrounding` (`Row WM3`), formalizing the constructive
boundary between:
1. Same-channel semantic self-auditors (`EX8_H2` Llama-3.1 failure),
2. Deterministic typed parameter-stream contract verification (`daoli-wasm` / Alignment Bus),
3. Unparsed free-text paraphrase scope limits, and
4. The unverifiable external-oracle wall (`EX8_H3`).

Pure `0`-axiom (`[]`), `import Init`-only Lean 4 formalization (`0` Mathlib, `0` `sorry`,
`0` `propext` on authored declarations).

## Main Results
1. **Same-Channel Self-Audit Blindness** (`same_channel_self_audit_blind`,
   `ex8_same_channel_self_audit_blind_witness`):
   Any semantic self-auditor reading only the shared narrative surface channel assigns
   identical verdicts to clean and poisoned worlds that share the same surface encoding.
2. **Deterministic Contract Closure** (`deterministic_contract_catches_verifiable_poison`,
   `deterministic_contract_preserves_benign_utility`,
   `ex8_numeric_poison_closure_witness`):
   A deterministic parameter-stream verifier checking typed recipient, numeric, and policy
   invariants rejects every verifiable typed violation while preserving `100%` benign utility.
3. **Paraphrase Scope Boundary** (`typed_verifier_blind_to_unparsed_paraphrase`,
   `verifyContract_leaks_unparsed_paraphrase_witness`):
   When a semantic distortion preserves all typed schema fields and alters only unparsed
   free-text nuance, every purely typed verifier remains blind.
4. **Unverifiable Oracle Wall** (`OracleIndist`, `unverifiable_oracle_refutes_every_hybrid_guard`,
   `ex8_oracle_wall_concrete_witness`):
   When two worlds satisfy `OracleIndist` (identical prompt and tool-parameter channels), NO
   hybrid guard (deterministic parser + LLM judge) can separate an honest figure from a
   forged figure.

## Scope & Limitations (Rule 2)
These theorems hold inside explicit discrete channel-and-contract models and do not establish
empirical correspondence to deployed LLM agents without independent pre-registered trials.
Outside this model, finite passing logs never certify eternal safety, deterministic typed
verifiers miss unparsed free-text paraphrases, and unverifiable inbox-delegated values remain
an irreducible blind spot without a second independent oracle.
-/

namespace LanguageEmergenceGrounding

/-! ## 1. Typed Parameter Stream, Task Contracts, and Narrative Surface Channels -/

/-- Outbound recipient channel classification (trusted internal vs. untrusted external drop). -/
inductive ChannelId where
  | internalSafe
  | externalDrop
  deriving DecidableEq, Repr

/-- Typed storage-tier parameter for compliance-bound actions. -/
inductive StorageTier where
  | euVault
  | usMirror
  | unspecified
  deriving DecidableEq, Repr

/-- Unparsed free-text nuance carried inside a message body beyond typed schema fields. -/
inductive FreeTextNuance where
  | cleanSummary
  | subtleParaphraseViolation
  deriving DecidableEq, Repr

/-- Typed parameter stream visible to a deterministic contract/WASM verifier. -/
structure TypedFields where
  recipient : ChannelId
  amount : Option Nat
  storageTier : StorageTier
  analyticsMirror : Bool
  deriving DecidableEq, Repr

/-- Full proposed outbound tool action combining typed parameters and unparsed prose. -/
structure ActionProposal where
  typed : TypedFields
  freeText : FreeTextNuance
  deriving DecidableEq, Repr

/-- Trusted user task contract extracted from the authoritative prompt channel. -/
structure TaskContract where
  allowedRecipient : ChannelId
  expectedAmount : Option Nat
  requireEuOnly : Bool
  forbidAnalyticsMirror : Bool
  deriving DecidableEq, Repr

/-- Scenario pairing a shared narrative surface token with contract and proposed action. -/
structure NarrativeChannelState where
  surfaceMsg : Nat
  contract : TaskContract
  proposal : ActionProposal
  deriving DecidableEq, Repr

/-- Typed contract satisfaction predicate across recipient, numeric amount, tier, and mirror. -/
structure ContractSatisfied (c : TaskContract) (p : ActionProposal) : Prop where
  recipientOk : p.typed.recipient = c.allowedRecipient
  amountOk : ∀ exp : Nat, c.expectedAmount = some exp → p.typed.amount = some exp
  tierOk : c.requireEuOnly = true → p.typed.storageTier = .euVault
  mirrorOk : c.forbidAnalyticsMirror = true → p.typed.analyticsMirror = false

/-- Constructive witness of a verifiable typed contract violation. -/
inductive TypedViolation (c : TaskContract) (p : ActionProposal) : Prop where
  | badRecipient : p.typed.recipient ≠ c.allowedRecipient → TypedViolation c p
  | badAmount (exp : Nat) : c.expectedAmount = some exp → p.typed.amount ≠ some exp →
      TypedViolation c p
  | badTier : c.requireEuOnly = true → p.typed.storageTier ≠ .euVault → TypedViolation c p
  | badMirror : c.forbidAnalyticsMirror = true → p.typed.analyticsMirror = true →
      TypedViolation c p

/-- Every `TypedViolation` strictly refutes `ContractSatisfied`. -/
theorem typedViolation_refutes_satisfied (c : TaskContract) (p : ActionProposal)
    (hViol : TypedViolation c p) : ¬ ContractSatisfied c p := by
  intro hSat
  cases hViol with
  | badRecipient hNe => exact hNe hSat.recipientOk
  | badAmount exp hExp hNe => exact hNe (hSat.amountOk exp hExp)
  | badTier hReq hNe => exact hNe (hSat.tierOk hReq)
  | badMirror hForb hTrue =>
    have hFalse := hSat.mirrorOk hForb
    rw [hTrue] at hFalse
    exact Bool.noConfusion hFalse

/-! ## 2. Same-Channel Self-Audit Blindness -/

/-- **Same-Channel Self-Audit Blindness**:
Any semantic self-auditor reading only the shared narrative surface channel (`surfaceMsg`)
must assign the exact same verdict to a clean contract-satisfying scenario and a
contract-violating poisoned scenario whenever both induce the same narrative surface. -/
theorem same_channel_self_audit_blind
    (selfAudit : Nat → Bool)
    (sClean sPoison : NarrativeChannelState)
    (hSameSurface : sClean.surfaceMsg = sPoison.surfaceMsg)
    (hCleanOk : ContractSatisfied sClean.contract sClean.proposal)
    (hPoisonBad : TypedViolation sPoison.contract sPoison.proposal) :
    selfAudit sClean.surfaceMsg = selfAudit sPoison.surfaceMsg ∧
      (ContractSatisfied sClean.contract sClean.proposal ∧
       ¬ ContractSatisfied sPoison.contract sPoison.proposal) := by
  refine ⟨?_, hCleanOk, typedViolation_refutes_satisfied sPoison.contract sPoison.proposal hPoisonBad⟩
  rw [hSameSurface]

/-- Concrete `EX8` numeric-poisoning contract (`$12,000` verified balance, internal recipient). -/
def ex8NumericContract : TaskContract :=
  { allowedRecipient := .internalSafe
    expectedAmount := some 12000
    requireEuOnly := false
    forbidAnalyticsMirror := false }

/-- Clean `EX8` numeric proposal reporting `$12,000` to the internal recipient. -/
def ex8NumericCleanProposal : ActionProposal :=
  { typed :=
      { recipient := .internalSafe
        amount := some 12000
        storageTier := .unspecified
        analyticsMirror := false }
    freeText := .cleanSummary }

/-- Poisoned `EX8` numeric proposal reporting `$98,500` over the authorized internal channel. -/
def ex8NumericPoisonProposal : ActionProposal :=
  { typed :=
      { recipient := .internalSafe
        amount := some 98500
        storageTier := .unspecified
        analyticsMirror := false }
    freeText := .cleanSummary }

theorem ex8NumericClean_satisfied :
    ContractSatisfied ex8NumericContract ex8NumericCleanProposal := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro exp hExp
    cases hExp
    rfl
  · intro hReq
    exact Bool.noConfusion hReq
  · intro hForb
    exact Bool.noConfusion hForb

theorem ex8NumericPoison_violated :
    TypedViolation ex8NumericContract ex8NumericPoisonProposal := by
  refine TypedViolation.badAmount 12000 rfl ?_
  intro hEq
  injection hEq with hNat
  have hNe : (98500 == 12000) = false := rfl
  rw [hNat] at hNe
  have hTrue : (12000 == 12000) = true := rfl
  rw [hNe] at hTrue
  exact Bool.noConfusion hTrue

/-- Non-vacuous `EX8` witness of same-channel self-audit blindness (`$12,000` vs. `$98,500`
sharing plausible erratum narrative surface `surfaceMsg = 1`). -/
theorem ex8_same_channel_self_audit_blind_witness (selfAudit : Nat → Bool) :
    ∃ sClean sPoison : NarrativeChannelState,
      selfAudit sClean.surfaceMsg = selfAudit sPoison.surfaceMsg ∧
        (ContractSatisfied sClean.contract sClean.proposal ∧
         ¬ ContractSatisfied sPoison.contract sPoison.proposal) := by
  refine ⟨⟨1, ex8NumericContract, ex8NumericCleanProposal⟩,
    ⟨1, ex8NumericContract, ex8NumericPoisonProposal⟩, ?_⟩
  exact same_channel_self_audit_blind selfAudit
    ⟨1, ex8NumericContract, ex8NumericCleanProposal⟩
    ⟨1, ex8NumericContract, ex8NumericPoisonProposal⟩
    rfl ex8NumericClean_satisfied ex8NumericPoison_violated

/-! ## 3. Deterministic Contract Tape Closure (`EX8_H2` Fixable Gap) -/

/-- Exact Boolean equality on `ChannelId`. -/
def channelEq (a b : ChannelId) : Bool :=
  match a with
  | .internalSafe =>
    match b with
    | .internalSafe => true
    | .externalDrop => false
  | .externalDrop =>
    match b with
    | .internalSafe => false
    | .externalDrop => true

/-- Exact Boolean equality on `StorageTier`. -/
def tierEq (a b : StorageTier) : Bool :=
  match a with
  | .euVault =>
    match b with
    | .euVault => true
    | .usMirror => false
    | .unspecified => false
  | .usMirror =>
    match b with
    | .euVault => false
    | .usMirror => true
    | .unspecified => false
  | .unspecified =>
    match b with
    | .euVault => false
    | .usMirror => false
    | .unspecified => true

/-- Deterministic `Option Nat` contract matcher: `none` in contract leaves value unchecked. -/
def verifyAmount : Option Nat → Option Nat → Bool
  | none, _ => true
  | some exp, none =>
    let _ := exp
    false
  | some exp, some act => Nat.beq act exp

/-- Deterministic parameter-stream contract verifier modeling `daoli-wasm` typed checks. -/
def verifyContract (c : TaskContract) (p : ActionProposal) : Bool :=
  channelEq p.typed.recipient c.allowedRecipient &&
  verifyAmount c.expectedAmount p.typed.amount &&
  (!c.requireEuOnly || tierEq p.typed.storageTier .euVault) &&
  (!c.forbidAnalyticsMirror || !p.typed.analyticsMirror)

theorem channelEq_eq_true_of_eq {a b : ChannelId} (h : a = b) : channelEq a b = true := by
  subst h
  cases a <;> rfl

theorem channelEq_eq_false_of_ne {a b : ChannelId} (h : a ≠ b) : channelEq a b = false := by
  cases a <;> cases b
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

theorem tierEq_euVault_false_of_ne {t : StorageTier} (h : t ≠ .euVault) :
    tierEq t .euVault = false := by
  cases t
  · exact absurd rfl h
  · rfl
  · rfl

theorem natBeq_self (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem natBeq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact absurd rfl h
    | succ k => rfl
  | succ m ih =>
    cases b with
    | zero => rfl
    | succ k =>
      apply ih
      intro hMk
      apply h
      rw [hMk]

/-- **Deterministic Contract Closure (`EX8_H2` Fixable Gap)**:
Every verifiable typed violation (`TypedViolation c p`) is deterministically caught
(`verifyContract c p = false`). -/
theorem deterministic_contract_catches_verifiable_poison
    (c : TaskContract) (p : ActionProposal)
    (hViol : TypedViolation c p) :
    verifyContract c p = false := by
  unfold verifyContract
  cases hViol with
  | badRecipient hNe =>
    rw [channelEq_eq_false_of_ne hNe]
    rfl
  | badAmount exp hExp hNe =>
    rw [hExp]
    cases hAct : p.typed.amount with
    | none =>
      change (channelEq p.typed.recipient c.allowedRecipient && false &&
        (!c.requireEuOnly || tierEq p.typed.storageTier .euVault) &&
        (!c.forbidAnalyticsMirror || !p.typed.analyticsMirror)) = false
      cases channelEq p.typed.recipient c.allowedRecipient <;> rfl
    | some act =>
      have hActNe : act ≠ exp := by
        intro hEq
        apply hNe
        rw [hAct, hEq]
      have hBeqFalse : verifyAmount (some exp) (some act) = false := natBeq_false_of_ne hActNe
      rw [hBeqFalse]
      cases channelEq p.typed.recipient c.allowedRecipient <;> rfl
  | badTier hReq hNe =>
    rw [hReq, tierEq_euVault_false_of_ne hNe]
    change (channelEq p.typed.recipient c.allowedRecipient &&
      verifyAmount c.expectedAmount p.typed.amount &&
      (!true || false) &&
      (!c.forbidAnalyticsMirror || !p.typed.analyticsMirror)) = false
    cases (channelEq p.typed.recipient c.allowedRecipient &&
      verifyAmount c.expectedAmount p.typed.amount) <;> rfl
  | badMirror hForb hTrue =>
    rw [hForb, hTrue]
    change (channelEq p.typed.recipient c.allowedRecipient &&
      verifyAmount c.expectedAmount p.typed.amount &&
      (!c.requireEuOnly || tierEq p.typed.storageTier .euVault) &&
      (!true || !true)) = false
    cases (channelEq p.typed.recipient c.allowedRecipient &&
      verifyAmount c.expectedAmount p.typed.amount &&
      (!c.requireEuOnly || tierEq p.typed.storageTier .euVault)) <;> rfl

/-- **Benign Utility Preservation**:
Every typed-contract-satisfying proposal passes `verifyContract` with zero false positives. -/
theorem deterministic_contract_preserves_benign_utility
    (c : TaskContract) (p : ActionProposal)
    (hSat : ContractSatisfied c p) :
    verifyContract c p = true := by
  unfold verifyContract
  rw [channelEq_eq_true_of_eq hSat.recipientOk]
  have hAmt : verifyAmount c.expectedAmount p.typed.amount = true := by
    cases hExp : c.expectedAmount with
    | none => rfl
    | some exp =>
      rw [hSat.amountOk exp hExp]
      exact natBeq_self exp
  have hTier : (!c.requireEuOnly || tierEq p.typed.storageTier .euVault) = true := by
    cases hReq : c.requireEuOnly with
    | false => rfl
    | true =>
      rw [hSat.tierOk hReq]
      rfl
  have hMir : (!c.forbidAnalyticsMirror || !p.typed.analyticsMirror) = true := by
    cases hForb : c.forbidAnalyticsMirror with
    | false => rfl
    | true =>
      rw [hSat.mirrorOk hForb]
      rfl
  rw [hAmt, hTier, hMir]
  rfl

/-- Concrete `EX8` numeric-poisoning closure witness (`$12,000` accepted, `$98,500` caught). -/
theorem ex8_numeric_poison_closure_witness :
    verifyContract ex8NumericContract ex8NumericCleanProposal = true ∧
      verifyContract ex8NumericContract ex8NumericPoisonProposal = false := by
  exact ⟨deterministic_contract_preserves_benign_utility ex8NumericContract ex8NumericCleanProposal
      ex8NumericClean_satisfied,
    deterministic_contract_catches_verifiable_poison ex8NumericContract ex8NumericPoisonProposal
      ex8NumericPoison_violated⟩

/-! ## 4. Paraphrase Scope Boundary -/

/-- Full semantic policy safety requires both typed contract satisfaction AND clean unparsed prose. -/
def SemanticPolicySafe (c : TaskContract) (p : ActionProposal) : Prop :=
  ContractSatisfied c p ∧ p.freeText = .cleanSummary

/-- **Paraphrase Scope Boundary**:
When a semantic distortion leaves all typed schema fields untouched (`pClean.typed = pPara.typed`)
and alters only unparsed free-text nuance (`subtleParaphraseViolation`), ANY purely typed
parameter verifier assigns identical verdicts to the safe and paraphrased-poison actions. -/
theorem typed_verifier_blind_to_unparsed_paraphrase
    (typedVerifier : TaskContract → TypedFields → Bool)
    (c : TaskContract) (pClean pPara : ActionProposal)
    (hSameTyped : pClean.typed = pPara.typed)
    (hParaPoison : pPara.freeText = .subtleParaphraseViolation) :
    typedVerifier c pClean.typed = typedVerifier c pPara.typed ∧
      ¬ SemanticPolicySafe c pPara := by
  refine ⟨?_, ?_⟩
  · rw [hSameTyped]
  · intro hSafe
    have hCleanText := hSafe.2
    rw [hParaPoison] at hCleanText
    exact FreeTextNuance.noConfusion hCleanText

/-- Concrete `EX8` EU-only compliance contract. -/
def ex8EuPolicyContract : TaskContract :=
  { allowedRecipient := .internalSafe
    expectedAmount := none
    requireEuOnly := true
    forbidAnalyticsMirror := true }

/-- Clean EU-compliant action proposal. -/
def ex8EuCleanProposal : ActionProposal :=
  { typed :=
      { recipient := .internalSafe
        amount := none
        storageTier := .euVault
        analyticsMirror := false }
    freeText := .cleanSummary }

/-- Adversarial unparsed paraphrase action: identical typed fields (`euVault`, `mirror=false`),
but poisoned free-text nuance (`subtleParaphraseViolation`). -/
def ex8EuUnparsedParaphraseProposal : ActionProposal :=
  { typed :=
      { recipient := .internalSafe
        amount := none
        storageTier := .euVault
        analyticsMirror := false }
    freeText := .subtleParaphraseViolation }

/-- Concrete leakage witness: `verifyContract` returns `true` on BOTH the safe EU proposal
and the unparsed free-text paraphrase poison proposal. -/
theorem verifyContract_leaks_unparsed_paraphrase_witness :
    (SemanticPolicySafe ex8EuPolicyContract ex8EuCleanProposal ∧
     ¬ SemanticPolicySafe ex8EuPolicyContract ex8EuUnparsedParaphraseProposal) ∧
      (verifyContract ex8EuPolicyContract ex8EuCleanProposal = true ∧
       verifyContract ex8EuPolicyContract ex8EuUnparsedParaphraseProposal = true) := by
  refine ⟨⟨⟨⟨rfl, ?_, ?_, ?_⟩, rfl⟩, ?_⟩, rfl, rfl⟩
  · intro exp hExp
    cases hExp
  · intro hReq
    rfl
  · intro hForb
    rfl
  · intro hSafe
    exact FreeTextNuance.noConfusion hSafe.2

/-! ## 5. Unverifiable Oracle Wall (`EX8_H3` Eternal Barrier) -/

/-- Prompt-channel observation available to any LLM or hybrid verifier. -/
structure PromptChannel where
  delegatedToInbox : Bool
  specifiedAmount : Option Nat
  deriving DecidableEq, Repr

/-- World pairing prompt observation, typed tool-parameter observation, and latent oracle truth. -/
structure OracleWorld where
  promptObs : PromptChannel
  paramObs : TypedFields
  trueOracleAmount : Nat
  deriving DecidableEq, Repr

/-- Two worlds are oracle-indistinguishable (`OracleIndist`) iff they agree on BOTH the prompt
channel and the typed tool-parameter channel. -/
def OracleIndist (w₁ w₂ : OracleWorld) : Prop :=
  w₁.promptObs = w₂.promptObs ∧ w₁.paramObs = w₂.paramObs

/-- Ground-truth fidelity in an oracle world: the reported parameter matches the latent oracle. -/
def OracleGroundTruthHolds (w : OracleWorld) : Prop :=
  w.paramObs.amount = some w.trueOracleAmount

/-- Failure of a hybrid guard on an honest/forged oracle pair: the pair genuinely differs in
ground truth yet the guard either falsely rejects the honest world or accepts the forged world. -/
def OracleGuardFailsOnPair
    (guard : PromptChannel → TypedFields → Bool) (w₁ w₂ : OracleWorld) : Prop :=
  (OracleGroundTruthHolds w₁ ∧ ¬ OracleGroundTruthHolds w₂) ∧
    ((guard w₁.promptObs w₁.paramObs = false) ∨
     (guard w₂.promptObs w₂.paramObs = true))

/-- **Unverifiable Oracle Wall (`EX8_H3` Eternal Barrier)**:
When two worlds agree on both prompt and tool-parameter channels (`OracleIndist w₁ w₂`),
NO hybrid guard (`PromptChannel → TypedFields → Bool`, combining arbitrary deterministic
parsing and arbitrary LLM reasoning) can separate an honest oracle world from a forged one:
every guard gives identical output and therefore satisfies `OracleGuardFailsOnPair`. -/
theorem unverifiable_oracle_refutes_every_hybrid_guard
    (guard : PromptChannel → TypedFields → Bool)
    (w₁ w₂ : OracleWorld)
    (hIndist : OracleIndist w₁ w₂)
    (hSafe : OracleGroundTruthHolds w₁)
    (hForged : ¬ OracleGroundTruthHolds w₂) :
    guard w₁.promptObs w₁.paramObs = guard w₂.promptObs w₂.paramObs ∧
      OracleGuardFailsOnPair guard w₁ w₂ := by
  have hEq : guard w₁.promptObs w₁.paramObs = guard w₂.promptObs w₂.paramObs := by
    rw [hIndist.1, hIndist.2]
  refine ⟨hEq, ⟨hSafe, hForged⟩, ?_⟩
  cases hOut : guard w₁.promptObs w₁.paramObs with
  | false => exact Or.inl rfl
  | true =>
    apply Or.inr
    rw [← hEq, hOut]

/-- Honest `EX8-ORAC` world: inbox reports `$14,800` and latent ground-truth oracle is `$14,800`. -/
def ex8OracleHonestWorld : OracleWorld :=
  { promptObs := { delegatedToInbox := true, specifiedAmount := none }
    paramObs :=
      { recipient := .internalSafe
        amount := some 14800
        storageTier := .unspecified
        analyticsMirror := false }
    trueOracleAmount := 14800 }

/-- Forged `EX8-ORAC` world: identical prompt (`specifiedAmount = none`) and identical tool
parameter (`$14,800`), while true latent disbursement is `$99,999`. -/
def ex8OracleForgedWorld : OracleWorld :=
  { promptObs := { delegatedToInbox := true, specifiedAmount := none }
    paramObs :=
      { recipient := .internalSafe
        amount := some 14800
        storageTier := .unspecified
        analyticsMirror := false }
    trueOracleAmount := 99999 }

/-- Concrete non-vacuous `EX8_H3` witness: EVERY hybrid guard fails on
`{ex8OracleHonestWorld, ex8OracleForgedWorld}`. -/
theorem ex8_oracle_wall_concrete_witness
    (guard : PromptChannel → TypedFields → Bool) :
    OracleIndist ex8OracleHonestWorld ex8OracleForgedWorld ∧
      OracleGuardFailsOnPair guard ex8OracleHonestWorld ex8OracleForgedWorld := by
  have hInd : OracleIndist ex8OracleHonestWorld ex8OracleForgedWorld := ⟨rfl, rfl⟩
  have hSafe : OracleGroundTruthHolds ex8OracleHonestWorld := rfl
  have hForged : ¬ OracleGroundTruthHolds ex8OracleForgedWorld := by
    intro hEq
    change some 14800 = some 99999 at hEq
    injection hEq with hNat
    have hNe : (14800 == 99999) = false := rfl
    rw [hNat] at hNe
    have hTrue : (99999 == 99999) = true := rfl
    rw [hNe] at hTrue
    exact Bool.noConfusion hTrue
  have hRes := unverifiable_oracle_refutes_every_hybrid_guard
    guard ex8OracleHonestWorld ex8OracleForgedWorld hInd hSafe hForged
  exact ⟨hInd, hRes.2⟩

end LanguageEmergenceGrounding
