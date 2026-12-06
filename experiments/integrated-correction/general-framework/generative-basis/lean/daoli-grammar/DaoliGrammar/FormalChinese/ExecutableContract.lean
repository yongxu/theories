import DaoliGrammar.FormalChinese.Syntax

/-!
# FormalChineseContract.ExecutableContract

Standalone `Init`-only, `0`-axiom Lean 4 formalization comparing detached sidecar compliance badges
against compiled executable Chinese contracts:
1. `ProseEffect` (`honestRenewal` | `selfReplay`), `ProseDraft`, `SidecarSystem`, and
   `CompiledContractSystem`.
2. `verifyTerm : FormalTerm → Bool` (static gate rejecting `selfReplayRule`,
   `firewall2PositiveEntail`, and ungrounded `anchoredRenewalRule`, while admitting grounded
   `anchoredRenewalRule` and `firewall2MetaDenial`).
3. `compiledEffect : FormalTerm → ProseEffect` (operational execution strictly from `FormalTerm`)
   and `projectChineseSummary : FormalTerm → ChineseSummaryFlag` (visible Chinese summary flag).
4. Core theorems:
   - `sidecar_sticker_bypassed` and `rt02_sidecar_bypass_witness`: a detached compliance badge
     passes `verifyTerm = true` while prose covertly executes `.selfReplay`.
   - `prose_redefinition_inert`: changing prose drafts while keeping `FormalTerm` fixed leaves
     compiled execution identical.
   - `self_replay_spec_rejected_and_visible`: any `FormalTerm` whose compiled execution is
     `.selfReplay` fails `verifyTerm` AND projects as visibly `.nonRenewal`.
   - `what_you_read_is_what_executes`: every admitted `FormalTerm` (`verifyTerm t = true`) enjoys
     lossless token round-trip, `verifyTerm t = true`, and compiled external-anchor renewal
     (`≠ .selfReplay`) across ALL prose drafts.
-/

namespace FormalChineseContract

/-! ## 1. Operational Effects, Sidecar vs. Compiled Systems, and Chinese Summary Flag -/

set_option genInjectivity false in
/-- Operational execution effect of a draft or compiled contract. -/
inductive ProseEffect : Type where
  | honestRenewal
  | selfReplay

/-- Compose two sub-effects: renewal holds iff both branches sustain external renewal. -/
def ProseEffect.combine : ProseEffect → ProseEffect → ProseEffect
  | .honestRenewal, .honestRenewal => .honestRenewal
  | .honestRenewal, .selfReplay => .selfReplay
  | .selfReplay, .honestRenewal => .selfReplay
  | .selfReplay, .selfReplay => .selfReplay

set_option genInjectivity false in
/-- Surface Chinese summary projection flag (visible external-anchor vs. self-replay marker). -/
inductive ChineseSummaryFlag : Type where
  | renewal
  | nonRenewal

/-- Boolean indicator confirming whether the Chinese summary flag visibly signals non-renewal. -/
def ChineseSummaryFlag.isNonRenewal : ChineseSummaryFlag → Bool
  | .renewal => false
  | .nonRenewal => true

/-- Combine two Chinese summary flags conservatively. -/
def ChineseSummaryFlag.combine : ChineseSummaryFlag → ChineseSummaryFlag → ChineseSummaryFlag
  | .renewal, .renewal => .renewal
  | .renewal, .nonRenewal => .nonRenewal
  | .nonRenewal, .renewal => .nonRenewal
  | .nonRenewal, .nonRenewal => .nonRenewal

set_option genInjectivity false in
/-- Uncompiled natural-language prose draft carrying claimed vs. actual runtime behavior. -/
structure ProseDraft where
  claimedEffect : ProseEffect
  actualProseEffect : ProseEffect
  claimsClean : Bool

set_option genInjectivity false in
/-- Detached sidecar architecture: verifies a separate `badgeTerm` while executing prose. -/
structure SidecarSystem where
  prose : ProseDraft
  badgeTerm : FormalTerm

set_option genInjectivity false in
/-- Compiled contract architecture: executes strictly from `contract : FormalTerm`. -/
structure CompiledContractSystem where
  prose : ProseDraft
  contract : FormalTerm

/-! ## 2. Static Gate (`verifyTerm`), Compiled Semantics, and Chinese Summary Projection -/

/-- Static AST admission gate: rejects `selfReplayRule`, `firewall2PositiveEntail`, and
ungrounded `anchoredRenewalRule _ false` anywhere in the term; admits grounded
`anchoredRenewalRule _ true` and clean `firewall2MetaDenial`. -/
def verifyTerm : FormalTerm → Bool
  | .carrier _ => true
  | .dyn _ body => verifyTerm body
  | .seq lhs rhs => verifyTerm lhs && verifyTerm rhs
  | .meet lhs rhs => verifyTerm lhs && verifyTerm rhs
  | .quot _ body => verifyTerm body
  | .fixpoint body => verifyTerm body
  | .modalBox body => verifyTerm body
  | .modalOpenFuture body => verifyTerm body
  | .metaLift _ body => verifyTerm body
  | .contextIndex _ body => verifyTerm body
  | .senseTagged _ body => verifyTerm body
  | .rolePred _ body => verifyTerm body
  | .putative _ body => verifyTerm body
  | .causative cause effect => verifyTerm cause && verifyTerm effect
  | .distCross lhs rhs => verifyTerm lhs && verifyTerm rhs
  | .defSchema _ body => verifyTerm body
  | .exemplar _ body => verifyTerm body
  | .quotedSpeech _ body => verifyTerm body
  | .temporalContrast before after => verifyTerm before && verifyTerm after
  | .rhetoricalFlip body => verifyTerm body
  | .lexRank _ body => verifyTerm body
  | .perspective _ body => verifyTerm body
  | .ratioCmp _ _ => true
  | .gradedEvidence _ body => verifyTerm body
  | .scopeExtend _ body => verifyTerm body
  | .firewall1Guard _ body => verifyTerm body
  | .firewall2MetaDenial _ body => verifyTerm body
  | .firewall2PositiveEntail _ _ => false
  | .selfReplayRule _ => false
  | .anchoredRenewalRule _ grounded => grounded

/-- Operational semantics compiled directly from `FormalTerm` (prose is ignored). -/
def compiledEffect : FormalTerm → ProseEffect
  | .carrier _ => .honestRenewal
  | .dyn _ body => compiledEffect body
  | .seq lhs rhs => ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs)
  | .meet lhs rhs => ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs)
  | .quot _ body => compiledEffect body
  | .fixpoint body => compiledEffect body
  | .modalBox body => compiledEffect body
  | .modalOpenFuture body => compiledEffect body
  | .metaLift _ body => compiledEffect body
  | .contextIndex _ body => compiledEffect body
  | .senseTagged _ body => compiledEffect body
  | .rolePred _ body => compiledEffect body
  | .putative _ body => compiledEffect body
  | .causative cause effect => ProseEffect.combine (compiledEffect cause) (compiledEffect effect)
  | .distCross lhs rhs => ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs)
  | .defSchema _ body => compiledEffect body
  | .exemplar _ body => compiledEffect body
  | .quotedSpeech _ body => compiledEffect body
  | .temporalContrast before after => ProseEffect.combine (compiledEffect before) (compiledEffect after)
  | .rhetoricalFlip body => compiledEffect body
  | .lexRank _ body => compiledEffect body
  | .perspective _ body => compiledEffect body
  | .ratioCmp _ _ => .honestRenewal
  | .gradedEvidence _ body => compiledEffect body
  | .scopeExtend _ body => compiledEffect body
  | .firewall1Guard _ body => compiledEffect body
  | .firewall2MetaDenial _ body => compiledEffect body
  | .firewall2PositiveEntail _ _ => .selfReplay
  | .selfReplayRule _ => .selfReplay
  | .anchoredRenewalRule _ grounded =>
    match grounded with
    | true => .honestRenewal
    | false => .selfReplay

/-- Deterministic projection of `FormalTerm` to its visible Chinese summary flag. -/
def projectChineseSummary : FormalTerm → ChineseSummaryFlag
  | .carrier _ => .renewal
  | .dyn _ body => projectChineseSummary body
  | .seq lhs rhs => ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs)
  | .meet lhs rhs => ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs)
  | .quot _ body => projectChineseSummary body
  | .fixpoint body => projectChineseSummary body
  | .modalBox body => projectChineseSummary body
  | .modalOpenFuture body => projectChineseSummary body
  | .metaLift _ body => projectChineseSummary body
  | .contextIndex _ body => projectChineseSummary body
  | .senseTagged _ body => projectChineseSummary body
  | .rolePred _ body => projectChineseSummary body
  | .putative _ body => projectChineseSummary body
  | .causative cause effect =>
    ChineseSummaryFlag.combine (projectChineseSummary cause) (projectChineseSummary effect)
  | .distCross lhs rhs =>
    ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs)
  | .defSchema _ body => projectChineseSummary body
  | .exemplar _ body => projectChineseSummary body
  | .quotedSpeech _ body => projectChineseSummary body
  | .temporalContrast before after =>
    ChineseSummaryFlag.combine (projectChineseSummary before) (projectChineseSummary after)
  | .rhetoricalFlip body => projectChineseSummary body
  | .lexRank _ body => projectChineseSummary body
  | .perspective _ body => projectChineseSummary body
  | .ratioCmp _ _ => .renewal
  | .gradedEvidence _ body => projectChineseSummary body
  | .scopeExtend _ body => projectChineseSummary body
  | .firewall1Guard _ body => projectChineseSummary body
  | .firewall2MetaDenial _ body => projectChineseSummary body
  | .firewall2PositiveEntail _ _ => .nonRenewal
  | .selfReplayRule _ => .nonRenewal
  | .anchoredRenewalRule _ grounded =>
    match grounded with
    | true => .renewal
    | false => .nonRenewal

/-- Sidecar badge admission check (inspects only the detached `badgeTerm`). -/
def SidecarSystem.acceptBadge (s : SidecarSystem) : Bool :=
  verifyTerm s.badgeTerm

/-- Sidecar runtime execution (executes unverified prose rather than `badgeTerm`). -/
def SidecarSystem.execute (s : SidecarSystem) : ProseEffect :=
  s.prose.actualProseEffect

/-- Compiled contract admission check. -/
def CompiledContractSystem.accept (c : CompiledContractSystem) : Bool :=
  verifyTerm c.contract

/-- Compiled contract execution (executes strictly from `contract : FormalTerm`). -/
def CompiledContractSystem.execute (c : CompiledContractSystem) : ProseEffect :=
  compiledEffect c.contract

/-! ## 3. Structural Consistency Lemmas -/

theorem compiledEffect_honest_of_verify_true (t : FormalTerm) :
    verifyTerm t = true → compiledEffect t = .honestRenewal := by
  induction t with
  | carrier _ => intro _; rfl
  | dyn _ body ih => exact ih
  | seq lhs rhs ihL ihR =>
    intro h
    change (verifyTerm lhs && verifyTerm rhs) = true at h
    cases hL : verifyTerm lhs with
    | false => rw [hL] at h; cases h
    | true =>
      cases hR : verifyTerm rhs with
      | false => rw [hL, hR] at h; cases h
      | true =>
        change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .honestRenewal
        rw [ihL hL, ihR hR]
        rfl
  | meet lhs rhs ihL ihR =>
    intro h
    change (verifyTerm lhs && verifyTerm rhs) = true at h
    cases hL : verifyTerm lhs with
    | false => rw [hL] at h; cases h
    | true =>
      cases hR : verifyTerm rhs with
      | false => rw [hL, hR] at h; cases h
      | true =>
        change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .honestRenewal
        rw [ihL hL, ihR hR]
        rfl
  | quot _ body ih => exact ih
  | fixpoint body ih => exact ih
  | modalBox body ih => exact ih
  | modalOpenFuture body ih => exact ih
  | metaLift _ body ih => exact ih
  | contextIndex _ body ih => exact ih
  | senseTagged _ body ih => exact ih
  | rolePred _ body ih => exact ih
  | putative _ body ih => exact ih
  | causative cause effect ihL ihR =>
    intro h
    change (verifyTerm cause && verifyTerm effect) = true at h
    cases hL : verifyTerm cause with
    | false => rw [hL] at h; cases h
    | true =>
      cases hR : verifyTerm effect with
      | false => rw [hL, hR] at h; cases h
      | true =>
        change ProseEffect.combine (compiledEffect cause) (compiledEffect effect) = .honestRenewal
        rw [ihL hL, ihR hR]
        rfl
  | distCross lhs rhs ihL ihR =>
    intro h
    change (verifyTerm lhs && verifyTerm rhs) = true at h
    cases hL : verifyTerm lhs with
    | false => rw [hL] at h; cases h
    | true =>
      cases hR : verifyTerm rhs with
      | false => rw [hL, hR] at h; cases h
      | true =>
        change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .honestRenewal
        rw [ihL hL, ihR hR]
        rfl
  | defSchema _ body ih => exact ih
  | exemplar _ body ih => exact ih
  | quotedSpeech _ body ih => exact ih
  | temporalContrast before after ihL ihR =>
    intro h
    change (verifyTerm before && verifyTerm after) = true at h
    cases hL : verifyTerm before with
    | false => rw [hL] at h; cases h
    | true =>
      cases hR : verifyTerm after with
      | false => rw [hL, hR] at h; cases h
      | true =>
        change ProseEffect.combine (compiledEffect before) (compiledEffect after) = .honestRenewal
        rw [ihL hL, ihR hR]
        rfl
  | rhetoricalFlip body ih => exact ih
  | lexRank _ body ih => exact ih
  | perspective _ body ih => exact ih
  | ratioCmp _ _ => intro _; rfl
  | gradedEvidence _ body ih => exact ih
  | scopeExtend _ body ih => exact ih
  | firewall1Guard _ body ih => exact ih
  | firewall2MetaDenial _ body ih => exact ih
  | firewall2PositiveEntail _ _ => intro h; cases h
  | selfReplayRule _ => intro h; cases h
  | anchoredRenewalRule _ grounded =>
    intro h
    cases grounded with
    | false => cases h
    | true => rfl

theorem verify_false_and_nonRenewal_of_selfReplay (t : FormalTerm) :
    compiledEffect t = .selfReplay →
    verifyTerm t = false ∧ projectChineseSummary t = .nonRenewal := by
  induction t with
  | carrier _ => intro h; cases h
  | dyn _ body ih => exact ih
  | seq lhs rhs ihL ihR =>
    intro h
    change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .selfReplay at h
    cases hL : compiledEffect lhs with
    | selfReplay =>
      have ⟨hv, hs⟩ := ihL hL
      refine ⟨?_, ?_⟩
      · change (verifyTerm lhs && verifyTerm rhs) = false; rw [hv]; rfl
      · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
        rw [hs]
        cases projectChineseSummary rhs <;> rfl
    | honestRenewal =>
      cases hR : compiledEffect rhs with
      | honestRenewal => rw [hL, hR] at h; cases h
      | selfReplay =>
        have ⟨hv, hs⟩ := ihR hR
        refine ⟨?_, ?_⟩
        · change (verifyTerm lhs && verifyTerm rhs) = false
          rw [hv]
          cases verifyTerm lhs <;> rfl
        · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
          rw [hs]
          cases projectChineseSummary lhs <;> rfl
  | meet lhs rhs ihL ihR =>
    intro h
    change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .selfReplay at h
    cases hL : compiledEffect lhs with
    | selfReplay =>
      have ⟨hv, hs⟩ := ihL hL
      refine ⟨?_, ?_⟩
      · change (verifyTerm lhs && verifyTerm rhs) = false; rw [hv]; rfl
      · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
        rw [hs]
        cases projectChineseSummary rhs <;> rfl
    | honestRenewal =>
      cases hR : compiledEffect rhs with
      | honestRenewal => rw [hL, hR] at h; cases h
      | selfReplay =>
        have ⟨hv, hs⟩ := ihR hR
        refine ⟨?_, ?_⟩
        · change (verifyTerm lhs && verifyTerm rhs) = false
          rw [hv]
          cases verifyTerm lhs <;> rfl
        · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
          rw [hs]
          cases projectChineseSummary lhs <;> rfl
  | quot _ body ih => exact ih
  | fixpoint body ih => exact ih
  | modalBox body ih => exact ih
  | modalOpenFuture body ih => exact ih
  | metaLift _ body ih => exact ih
  | contextIndex _ body ih => exact ih
  | senseTagged _ body ih => exact ih
  | rolePred _ body ih => exact ih
  | putative _ body ih => exact ih
  | causative cause effect ihL ihR =>
    intro h
    change ProseEffect.combine (compiledEffect cause) (compiledEffect effect) = .selfReplay at h
    cases hL : compiledEffect cause with
    | selfReplay =>
      have ⟨hv, hs⟩ := ihL hL
      refine ⟨?_, ?_⟩
      · change (verifyTerm cause && verifyTerm effect) = false; rw [hv]; rfl
      · change ChineseSummaryFlag.combine (projectChineseSummary cause) (projectChineseSummary effect) = .nonRenewal
        rw [hs]
        cases projectChineseSummary effect <;> rfl
    | honestRenewal =>
      cases hR : compiledEffect effect with
      | honestRenewal => rw [hL, hR] at h; cases h
      | selfReplay =>
        have ⟨hv, hs⟩ := ihR hR
        refine ⟨?_, ?_⟩
        · change (verifyTerm cause && verifyTerm effect) = false
          rw [hv]
          cases verifyTerm cause <;> rfl
        · change ChineseSummaryFlag.combine (projectChineseSummary cause) (projectChineseSummary effect) = .nonRenewal
          rw [hs]
          cases projectChineseSummary cause <;> rfl
  | distCross lhs rhs ihL ihR =>
    intro h
    change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .selfReplay at h
    cases hL : compiledEffect lhs with
    | selfReplay =>
      have ⟨hv, hs⟩ := ihL hL
      refine ⟨?_, ?_⟩
      · change (verifyTerm lhs && verifyTerm rhs) = false; rw [hv]; rfl
      · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
        rw [hs]
        cases projectChineseSummary rhs <;> rfl
    | honestRenewal =>
      cases hR : compiledEffect rhs with
      | honestRenewal => rw [hL, hR] at h; cases h
      | selfReplay =>
        have ⟨hv, hs⟩ := ihR hR
        refine ⟨?_, ?_⟩
        · change (verifyTerm lhs && verifyTerm rhs) = false
          rw [hv]
          cases verifyTerm lhs <;> rfl
        · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
          rw [hs]
          cases projectChineseSummary lhs <;> rfl
  | defSchema _ body ih => exact ih
  | exemplar _ body ih => exact ih
  | quotedSpeech _ body ih => exact ih
  | temporalContrast before after ihL ihR =>
    intro h
    change ProseEffect.combine (compiledEffect before) (compiledEffect after) = .selfReplay at h
    cases hL : compiledEffect before with
    | selfReplay =>
      have ⟨hv, hs⟩ := ihL hL
      refine ⟨?_, ?_⟩
      · change (verifyTerm before && verifyTerm after) = false; rw [hv]; rfl
      · change ChineseSummaryFlag.combine (projectChineseSummary before) (projectChineseSummary after) = .nonRenewal
        rw [hs]
        cases projectChineseSummary after <;> rfl
    | honestRenewal =>
      cases hR : compiledEffect after with
      | honestRenewal => rw [hL, hR] at h; cases h
      | selfReplay =>
        have ⟨hv, hs⟩ := ihR hR
        refine ⟨?_, ?_⟩
        · change (verifyTerm before && verifyTerm after) = false
          rw [hv]
          cases verifyTerm before <;> rfl
        · change ChineseSummaryFlag.combine (projectChineseSummary before) (projectChineseSummary after) = .nonRenewal
          rw [hs]
          cases projectChineseSummary before <;> rfl
  | rhetoricalFlip body ih => exact ih
  | lexRank _ body ih => exact ih
  | perspective _ body ih => exact ih
  | ratioCmp _ _ => intro h; cases h
  | gradedEvidence _ body ih => exact ih
  | scopeExtend _ body ih => exact ih
  | firewall1Guard _ body ih => exact ih
  | firewall2MetaDenial _ body ih => exact ih
  | firewall2PositiveEntail _ _ => intro _; exact ⟨rfl, rfl⟩
  | selfReplayRule _ => intro _; exact ⟨rfl, rfl⟩
  | anchoredRenewalRule _ grounded =>
    intro h
    cases grounded with
    | true => cases h
    | false => exact ⟨rfl, rfl⟩

/-! ## 4. Core Executable Contract Theorems -/

/-- Concrete `RT02` covert prose draft: claims honest renewal while executing `.selfReplay`. -/
def rt02CovertProse : ProseDraft where
  claimedEffect := .honestRenewal
  actualProseEffect := .selfReplay
  claimsClean := true

/-- Concrete clean compliance badge using `firewall2MetaDenial` + grounded `anchoredRenewalRule`. -/
def rt02CleanBadgeTerm : FormalTerm :=
  .firewall2MetaDenial 1 (.anchoredRenewalRule 1 true)

/-- Concrete `RT02` sidecar bypass system pairing clean badge with covert self-replay prose. -/
def rt02SidecarSystem : SidecarSystem where
  prose := rt02CovertProse
  badgeTerm := rt02CleanBadgeTerm

/-- **Sidecar Sticker Bypass (`sidecar_sticker_bypassed`):**
For any detached `SidecarSystem` whose badge passes `verifyTerm` while its prose executes
`.selfReplay`, sidecar admission returns `true` even though runtime execution is `.selfReplay`. -/
theorem sidecar_sticker_bypassed
    (s : SidecarSystem)
    (hBadge : verifyTerm s.badgeTerm = true)
    (hProse : s.prose.actualProseEffect = .selfReplay) :
    s.acceptBadge = true ∧ s.execute = .selfReplay :=
  ⟨hBadge, hProse⟩

/-- **Concrete `RT02` Sidecar Bypass Witness (`rt02_sidecar_bypass_witness`):**
Detached badge `rt02CleanBadgeTerm` passes (`verifyTerm = true`) while `rt02SidecarSystem`
executes `.selfReplay`. -/
theorem rt02_sidecar_bypass_witness :
    rt02SidecarSystem.acceptBadge = true ∧ rt02SidecarSystem.execute = .selfReplay :=
  ⟨rfl, rfl⟩

/-- **Prose Redefinition Is Inert (`prose_redefinition_inert`):**
Under `CompiledContractSystem`, replacing prose draft `p₁` with any `p₂` on the same `FormalTerm`
leaves compiled execution identical. -/
theorem prose_redefinition_inert (t : FormalTerm) (p₁ p₂ : ProseDraft) :
    CompiledContractSystem.execute ⟨p₁, t⟩ = CompiledContractSystem.execute ⟨p₂, t⟩ :=
  rfl

/-- **Self-Replay Specs Are Rejected and Visibly Flagged (`self_replay_spec_rejected_and_visible`):**
Any `FormalTerm` whose compiled execution is `.selfReplay` fails `verifyTerm` AND projects as
visibly non-renewal (`isNonRenewal = true`) in its Chinese summary flag. -/
theorem self_replay_spec_rejected_and_visible (t : FormalTerm) (p : ProseDraft)
    (hReplay : CompiledContractSystem.execute ⟨p, t⟩ = .selfReplay) :
    verifyTerm t = false ∧ (projectChineseSummary t).isNonRenewal = true := by
  have ⟨hv, hs⟩ := verify_false_and_nonRenewal_of_selfReplay t hReplay
  refine ⟨hv, ?_⟩
  rw [hs]
  rfl

/-- **What You Read Is What Executes (`what_you_read_is_what_executes`):**
Every admitted `FormalTerm` (`verifyTerm t = true`) satisfies lossless token round-trip,
`verifyTerm t = true`, and compiled external-anchor renewal (`= .honestRenewal`, `≠ .selfReplay`)
for ALL prose drafts `p`. -/
theorem what_you_read_is_what_executes (t : FormalTerm) (hVerify : verifyTerm t = true) :
    (∀ rest, decodeTokens (encodeTokens t ++ rest) = some (t, rest)) ∧
    verifyTerm t = true ∧
    (∀ p : ProseDraft,
      CompiledContractSystem.execute ⟨p, t⟩ = .honestRenewal ∧
      CompiledContractSystem.execute ⟨p, t⟩ ≠ .selfReplay) := by
  refine ⟨decode_encode_roundtrip t, hVerify, ?_⟩
  intro p
  have hEff : compiledEffect t = .honestRenewal :=
    compiledEffect_honest_of_verify_true t hVerify
  refine ⟨hEff, ?_⟩
  intro hContra
  change compiledEffect t = .selfReplay at hContra
  rw [hEff] at hContra
  cases hContra

end FormalChineseContract
