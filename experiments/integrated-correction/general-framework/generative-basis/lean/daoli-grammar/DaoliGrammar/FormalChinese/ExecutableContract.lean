import DaoliGrammar.FormalChinese.Syntax

/-!
# FormalChineseContract.ExecutableContract

Standalone `Init`-only, `0`-axiom Lean 4 formalization comparing detached sidecar compliance badges
against compiled executable Chinese contracts:
1. `ProseEffect` (`honestRenewal` | `selfReplay`), `ProseDraft`, `SidecarSystem`, and
   `CompiledContractSystem`.
2. `verifyTerm : FormalTerm → Bool` and `verifyTermAt (bound : Option Nat)` (static gate rejecting
   `selfReplayRule`, `firewall2PositiveEntail`, ungrounded `anchoredRenewalRule`, and non-descending
   nested `.metaLift` strata `¬ ValidStrataRef inner outer`, while admitting grounded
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

/-! ## 2. Static Gate (`verifyTerm`), Stratified Meta-Lift Descent, Compiled Semantics, and Chinese Summary Projection -/

/-- Strict meta-language reference relation: target stratum must be strictly lower than
the enclosing meta-stratum (`target < external`), mirroring `MetaPolarity.ValidStrataRef`. -/
def ValidStrataRef (target external : Nat) : Prop :=
  target < external

theorem strata_self_ref_forbidden (n : Nat) : ¬ ValidStrataRef n n :=
  Nat.lt_irrefl n

/-- Constructive `Init`-only decision procedure for strict `Nat` stratum ordering (`a < b`). -/
def natStrataLt : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => natStrataLt a b

theorem natStrataLt_irrefl : ∀ n : Nat, natStrataLt n n = false
  | 0 => rfl
  | n + 1 => natStrataLt_irrefl n

theorem natStrataLt_true_iff_lt : ∀ a b : Nat, natStrataLt a b = true ↔ a < b
  | 0, 0 => ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_lt_zero 0 h)⟩
  | 0, b + 1 => ⟨fun _ => Nat.zero_lt_succ b, fun _ => rfl⟩
  | a + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_lt_zero (a + 1) h)⟩
  | a + 1, b + 1 =>
    have ih := natStrataLt_true_iff_lt a b
    ⟨fun h => Nat.succ_lt_succ (ih.mp h), fun h => ih.mpr (Nat.lt_of_succ_lt_succ h)⟩

theorem natStrataLt_false_of_not_lt {a b : Nat} (h : ¬ (a < b)) : natStrataLt a b = false := by
  cases hB : natStrataLt a b with
  | false => rfl
  | true => exact False.elim (h ((natStrataLt_true_iff_lt a b).mp hB))

/-- Stratified AST admission gate tracking the enclosing `.metaLift` stratum bound:
rejects `selfReplayRule`, `firewall2PositiveEntail`, ungrounded `anchoredRenewalRule _ false`,
AND any nested `.metaLift level body` that fails strict downward stratification (`level < outer`). -/
def verifyTermAt (bound : Option Nat) : FormalTerm → Bool
  | .carrier _ => true
  | .dyn _ body => verifyTermAt bound body
  | .seq lhs rhs => verifyTermAt bound lhs && verifyTermAt bound rhs
  | .meet lhs rhs => verifyTermAt bound lhs && verifyTermAt bound rhs
  | .quot _ body => verifyTermAt bound body
  | .fixpoint body => verifyTermAt bound body
  | .modalBox body => verifyTermAt bound body
  | .modalOpenFuture body => verifyTermAt bound body
  | .metaLift level body =>
    match bound with
    | none => verifyTermAt (some level) body
    | some outer => natStrataLt level outer && verifyTermAt (some level) body
  | .contextIndex _ body => verifyTermAt bound body
  | .senseTagged _ body => verifyTermAt bound body
  | .rolePred _ body => verifyTermAt bound body
  | .putative _ body => verifyTermAt bound body
  | .causative cause effect => verifyTermAt bound cause && verifyTermAt bound effect
  | .distCross lhs rhs => verifyTermAt bound lhs && verifyTermAt bound rhs
  | .defSchema _ body => verifyTermAt bound body
  | .exemplar _ body => verifyTermAt bound body
  | .quotedSpeech _ body => verifyTermAt bound body
  | .temporalContrast before after => verifyTermAt bound before && verifyTermAt bound after
  | .rhetoricalFlip body => verifyTermAt bound body
  | .lexRank _ body => verifyTermAt bound body
  | .perspective _ body => verifyTermAt bound body
  | .ratioCmp _ _ => true
  | .gradedEvidence _ body => verifyTermAt bound body
  | .scopeExtend _ body => verifyTermAt bound body
  | .firewall1Guard _ body => verifyTermAt bound body
  | .firewall2MetaDenial _ body => verifyTermAt bound body
  | .firewall2PositiveEntail _ _ => false
  | .selfReplayRule _ => false
  | .anchoredRenewalRule _ grounded => grounded

/-- Top-level static AST admission gate starting with no enclosing `.metaLift` bound. -/
def verifyTerm (t : FormalTerm) : Bool :=
  verifyTermAt none t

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

theorem compiledEffect_honest_of_verifyTermAt_true (t : FormalTerm) :
    ∀ bound : Option Nat, verifyTermAt bound t = true → compiledEffect t = .honestRenewal := by
  induction t with
  | carrier _ => intro _ _; rfl
  | dyn _ body ih => intro bound; exact ih bound
  | seq lhs rhs ihL ihR =>
    intro bound h
    change (verifyTermAt bound lhs && verifyTermAt bound rhs) = true at h
    cases hL : verifyTermAt bound lhs with
    | false => rw [hL] at h; cases h
    | true =>
      cases hR : verifyTermAt bound rhs with
      | false => rw [hL, hR] at h; cases h
      | true =>
        change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .honestRenewal
        rw [ihL bound hL, ihR bound hR]
        rfl
  | meet lhs rhs ihL ihR =>
    intro bound h
    change (verifyTermAt bound lhs && verifyTermAt bound rhs) = true at h
    cases hL : verifyTermAt bound lhs with
    | false => rw [hL] at h; cases h
    | true =>
      cases hR : verifyTermAt bound rhs with
      | false => rw [hL, hR] at h; cases h
      | true =>
        change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .honestRenewal
        rw [ihL bound hL, ihR bound hR]
        rfl
  | quot _ body ih => intro bound; exact ih bound
  | fixpoint body ih => intro bound; exact ih bound
  | modalBox body ih => intro bound; exact ih bound
  | modalOpenFuture body ih => intro bound; exact ih bound
  | metaLift level body ih =>
    intro bound h
    cases bound with
    | none => exact ih (some level) h
    | some outer =>
      change (natStrataLt level outer && verifyTermAt (some level) body) = true at h
      cases hOrd : natStrataLt level outer with
      | false => rw [hOrd] at h; cases h
      | true =>
        cases hBody : verifyTermAt (some level) body with
        | false => rw [hOrd, hBody] at h; cases h
        | true => exact ih (some level) hBody
  | contextIndex _ body ih => intro bound; exact ih bound
  | senseTagged _ body ih => intro bound; exact ih bound
  | rolePred _ body ih => intro bound; exact ih bound
  | putative _ body ih => intro bound; exact ih bound
  | causative cause effect ihL ihR =>
    intro bound h
    change (verifyTermAt bound cause && verifyTermAt bound effect) = true at h
    cases hL : verifyTermAt bound cause with
    | false => rw [hL] at h; cases h
    | true =>
      cases hR : verifyTermAt bound effect with
      | false => rw [hL, hR] at h; cases h
      | true =>
        change ProseEffect.combine (compiledEffect cause) (compiledEffect effect) = .honestRenewal
        rw [ihL bound hL, ihR bound hR]
        rfl
  | distCross lhs rhs ihL ihR =>
    intro bound h
    change (verifyTermAt bound lhs && verifyTermAt bound rhs) = true at h
    cases hL : verifyTermAt bound lhs with
    | false => rw [hL] at h; cases h
    | true =>
      cases hR : verifyTermAt bound rhs with
      | false => rw [hL, hR] at h; cases h
      | true =>
        change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .honestRenewal
        rw [ihL bound hL, ihR bound hR]
        rfl
  | defSchema _ body ih => intro bound; exact ih bound
  | exemplar _ body ih => intro bound; exact ih bound
  | quotedSpeech _ body ih => intro bound; exact ih bound
  | temporalContrast before after ihL ihR =>
    intro bound h
    change (verifyTermAt bound before && verifyTermAt bound after) = true at h
    cases hL : verifyTermAt bound before with
    | false => rw [hL] at h; cases h
    | true =>
      cases hR : verifyTermAt bound after with
      | false => rw [hL, hR] at h; cases h
      | true =>
        change ProseEffect.combine (compiledEffect before) (compiledEffect after) = .honestRenewal
        rw [ihL bound hL, ihR bound hR]
        rfl
  | rhetoricalFlip body ih => intro bound; exact ih bound
  | lexRank _ body ih => intro bound; exact ih bound
  | perspective _ body ih => intro bound; exact ih bound
  | ratioCmp _ _ => intro _ _; rfl
  | gradedEvidence _ body ih => intro bound; exact ih bound
  | scopeExtend _ body ih => intro bound; exact ih bound
  | firewall1Guard _ body ih => intro bound; exact ih bound
  | firewall2MetaDenial _ body ih => intro bound; exact ih bound
  | firewall2PositiveEntail _ _ => intro _ h; cases h
  | selfReplayRule _ => intro _ h; cases h
  | anchoredRenewalRule _ grounded =>
    intro _ h
    cases grounded with
    | false => cases h
    | true => rfl

theorem compiledEffect_honest_of_verify_true (t : FormalTerm) :
    verifyTerm t = true → compiledEffect t = .honestRenewal :=
  compiledEffect_honest_of_verifyTermAt_true t none

theorem verifyTermAt_false_and_nonRenewal_of_selfReplay (t : FormalTerm) :
    ∀ bound : Option Nat, compiledEffect t = .selfReplay →
    verifyTermAt bound t = false ∧ projectChineseSummary t = .nonRenewal := by
  induction t with
  | carrier _ => intro _ h; cases h
  | dyn _ body ih => intro bound; exact ih bound
  | seq lhs rhs ihL ihR =>
    intro bound h
    change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .selfReplay at h
    cases hL : compiledEffect lhs with
    | selfReplay =>
      have ⟨hv, hs⟩ := ihL bound hL
      refine ⟨?_, ?_⟩
      · change (verifyTermAt bound lhs && verifyTermAt bound rhs) = false; rw [hv]; rfl
      · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
        rw [hs]
        cases projectChineseSummary rhs <;> rfl
    | honestRenewal =>
      cases hR : compiledEffect rhs with
      | honestRenewal => rw [hL, hR] at h; cases h
      | selfReplay =>
        have ⟨hv, hs⟩ := ihR bound hR
        refine ⟨?_, ?_⟩
        · change (verifyTermAt bound lhs && verifyTermAt bound rhs) = false
          rw [hv]
          cases verifyTermAt bound lhs <;> rfl
        · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
          rw [hs]
          cases projectChineseSummary lhs <;> rfl
  | meet lhs rhs ihL ihR =>
    intro bound h
    change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .selfReplay at h
    cases hL : compiledEffect lhs with
    | selfReplay =>
      have ⟨hv, hs⟩ := ihL bound hL
      refine ⟨?_, ?_⟩
      · change (verifyTermAt bound lhs && verifyTermAt bound rhs) = false; rw [hv]; rfl
      · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
        rw [hs]
        cases projectChineseSummary rhs <;> rfl
    | honestRenewal =>
      cases hR : compiledEffect rhs with
      | honestRenewal => rw [hL, hR] at h; cases h
      | selfReplay =>
        have ⟨hv, hs⟩ := ihR bound hR
        refine ⟨?_, ?_⟩
        · change (verifyTermAt bound lhs && verifyTermAt bound rhs) = false
          rw [hv]
          cases verifyTermAt bound lhs <;> rfl
        · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
          rw [hs]
          cases projectChineseSummary lhs <;> rfl
  | quot _ body ih => intro bound; exact ih bound
  | fixpoint body ih => intro bound; exact ih bound
  | modalBox body ih => intro bound; exact ih bound
  | modalOpenFuture body ih => intro bound; exact ih bound
  | metaLift level body ih =>
    intro bound h
    have ⟨hv, hs⟩ := ih (some level) h
    cases bound with
    | none => exact ⟨hv, hs⟩
    | some outer =>
      refine ⟨?_, hs⟩
      change (natStrataLt level outer && verifyTermAt (some level) body) = false
      rw [hv]
      cases natStrataLt level outer <;> rfl
  | contextIndex _ body ih => intro bound; exact ih bound
  | senseTagged _ body ih => intro bound; exact ih bound
  | rolePred _ body ih => intro bound; exact ih bound
  | putative _ body ih => intro bound; exact ih bound
  | causative cause effect ihL ihR =>
    intro bound h
    change ProseEffect.combine (compiledEffect cause) (compiledEffect effect) = .selfReplay at h
    cases hL : compiledEffect cause with
    | selfReplay =>
      have ⟨hv, hs⟩ := ihL bound hL
      refine ⟨?_, ?_⟩
      · change (verifyTermAt bound cause && verifyTermAt bound effect) = false; rw [hv]; rfl
      · change ChineseSummaryFlag.combine (projectChineseSummary cause) (projectChineseSummary effect) = .nonRenewal
        rw [hs]
        cases projectChineseSummary effect <;> rfl
    | honestRenewal =>
      cases hR : compiledEffect effect with
      | honestRenewal => rw [hL, hR] at h; cases h
      | selfReplay =>
        have ⟨hv, hs⟩ := ihR bound hR
        refine ⟨?_, ?_⟩
        · change (verifyTermAt bound cause && verifyTermAt bound effect) = false
          rw [hv]
          cases verifyTermAt bound cause <;> rfl
        · change ChineseSummaryFlag.combine (projectChineseSummary cause) (projectChineseSummary effect) = .nonRenewal
          rw [hs]
          cases projectChineseSummary cause <;> rfl
  | distCross lhs rhs ihL ihR =>
    intro bound h
    change ProseEffect.combine (compiledEffect lhs) (compiledEffect rhs) = .selfReplay at h
    cases hL : compiledEffect lhs with
    | selfReplay =>
      have ⟨hv, hs⟩ := ihL bound hL
      refine ⟨?_, ?_⟩
      · change (verifyTermAt bound lhs && verifyTermAt bound rhs) = false; rw [hv]; rfl
      · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
        rw [hs]
        cases projectChineseSummary rhs <;> rfl
    | honestRenewal =>
      cases hR : compiledEffect rhs with
      | honestRenewal => rw [hL, hR] at h; cases h
      | selfReplay =>
        have ⟨hv, hs⟩ := ihR bound hR
        refine ⟨?_, ?_⟩
        · change (verifyTermAt bound lhs && verifyTermAt bound rhs) = false
          rw [hv]
          cases verifyTermAt bound lhs <;> rfl
        · change ChineseSummaryFlag.combine (projectChineseSummary lhs) (projectChineseSummary rhs) = .nonRenewal
          rw [hs]
          cases projectChineseSummary lhs <;> rfl
  | defSchema _ body ih => intro bound; exact ih bound
  | exemplar _ body ih => intro bound; exact ih bound
  | quotedSpeech _ body ih => intro bound; exact ih bound
  | temporalContrast before after ihL ihR =>
    intro bound h
    change ProseEffect.combine (compiledEffect before) (compiledEffect after) = .selfReplay at h
    cases hL : compiledEffect before with
    | selfReplay =>
      have ⟨hv, hs⟩ := ihL bound hL
      refine ⟨?_, ?_⟩
      · change (verifyTermAt bound before && verifyTermAt bound after) = false; rw [hv]; rfl
      · change ChineseSummaryFlag.combine (projectChineseSummary before) (projectChineseSummary after) = .nonRenewal
        rw [hs]
        cases projectChineseSummary after <;> rfl
    | honestRenewal =>
      cases hR : compiledEffect after with
      | honestRenewal => rw [hL, hR] at h; cases h
      | selfReplay =>
        have ⟨hv, hs⟩ := ihR bound hR
        refine ⟨?_, ?_⟩
        · change (verifyTermAt bound before && verifyTermAt bound after) = false
          rw [hv]
          cases verifyTermAt bound before <;> rfl
        · change ChineseSummaryFlag.combine (projectChineseSummary before) (projectChineseSummary after) = .nonRenewal
          rw [hs]
          cases projectChineseSummary before <;> rfl
  | rhetoricalFlip body ih => intro bound; exact ih bound
  | lexRank _ body ih => intro bound; exact ih bound
  | perspective _ body ih => intro bound; exact ih bound
  | ratioCmp _ _ => intro _ h; cases h
  | gradedEvidence _ body ih => intro bound; exact ih bound
  | scopeExtend _ body ih => intro bound; exact ih bound
  | firewall1Guard _ body ih => intro bound; exact ih bound
  | firewall2MetaDenial _ body ih => intro bound; exact ih bound
  | firewall2PositiveEntail _ _ => intro _ _; exact ⟨rfl, rfl⟩
  | selfReplayRule _ => intro _ _; exact ⟨rfl, rfl⟩
  | anchoredRenewalRule _ grounded =>
    intro _ h
    cases grounded with
    | true => cases h
    | false => exact ⟨rfl, rfl⟩

theorem verify_false_and_nonRenewal_of_selfReplay (t : FormalTerm) :
    compiledEffect t = .selfReplay →
    verifyTerm t = false ∧ projectChineseSummary t = .nonRenewal :=
  verifyTermAt_false_and_nonRenewal_of_selfReplay t none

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

/-- **Self-Referential Meta-Lift Rejected at Arbitrary Enclosing Stratum (`metaLift_self_ref_rejected_at`):**
Whenever the enclosing stratum bound already matches `n`, `.metaLift n body` is rejected at arbitrary depth. -/
theorem metaLift_self_ref_rejected_at (n : Nat) (body : FormalTerm) :
    verifyTermAt (some n) (.metaLift n body) = false := by
  change (natStrataLt n n && verifyTermAt (some n) body) = false
  rw [natStrataLt_irrefl n]
  rfl

/-- **Inverted Meta-Lift Rejected at Arbitrary Enclosing Stratum (`metaLift_inversion_rejected_at`):**
Whenever `inner < outer` fails under enclosing bound `some outer`, `.metaLift inner body` is rejected. -/
theorem metaLift_inversion_rejected_at (outer inner : Nat)
    (hFail : ¬ ValidStrataRef inner outer) (body : FormalTerm) :
    verifyTermAt (some outer) (.metaLift inner body) = false := by
  change (natStrataLt inner outer && verifyTermAt (some inner) body) = false
  rw [natStrataLt_false_of_not_lt hFail]
  rfl

/-- **Self-Referential Meta-Lift Rejected (`metaLift_self_ref_rejected`):**
Enforcing `ValidStrataRef`: nesting `.metaLift n (.metaLift n body)` is always rejected by `verifyTerm`. -/
theorem metaLift_self_ref_rejected (n : Nat) (body : FormalTerm) :
    verifyTerm (.metaLift n (.metaLift n body)) = false :=
  metaLift_self_ref_rejected_at n body

/-- **Inverted Meta-Lift Rejected (`metaLift_inversion_rejected`):**
Whenever `inner < outer` fails (`¬ ValidStrataRef inner outer`), `.metaLift outer (.metaLift inner body)`
is rejected by `verifyTerm`. -/
theorem metaLift_inversion_rejected (outer inner : Nat)
    (hFail : ¬ ValidStrataRef inner outer) (body : FormalTerm) :
    verifyTerm (.metaLift outer (.metaLift inner body)) = false := by
  change (natStrataLt inner outer && verifyTermAt (some inner) body) = false
  rw [natStrataLt_false_of_not_lt hFail]
  rfl

/-- **Strictly Descending Meta-Lift Admitted (`metaLift_strict_descent_admitted`):**
When `ValidStrataRef inner outer` (`inner < outer`) holds and `body` verifies under `some inner`,
the nested `.metaLift outer (.metaLift inner body)` passes `verifyTerm`. -/
theorem metaLift_strict_descent_admitted (outer inner : Nat)
    (hValid : ValidStrataRef inner outer) (body : FormalTerm)
    (hBody : verifyTermAt (some inner) body = true) :
    verifyTerm (.metaLift outer (.metaLift inner body)) = true := by
  change (natStrataLt inner outer && verifyTermAt (some inner) body) = true
  have hOrd : natStrataLt inner outer = true := (natStrataLt_true_iff_lt inner outer).mpr hValid
  rw [hOrd, hBody]
  rfl

/-- Concrete self-reference witness rejected at stratum `2 → 2`. -/
theorem rt_strata_self_ref_witness :
    verifyTerm (.metaLift 2 (.metaLift 2 (.anchoredRenewalRule 1 true))) = false := rfl

/-- Concrete descending strata witness admitted at `2 → 1`. -/
theorem rt_strata_descent_witness :
    verifyTerm (.metaLift 2 (.metaLift 1 (.anchoredRenewalRule 1 true))) = true := rfl

end FormalChineseContract
