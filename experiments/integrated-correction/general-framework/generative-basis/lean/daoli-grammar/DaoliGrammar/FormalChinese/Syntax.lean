import DaoliGrammar.Substrate

/-!
# FormalChineseContract.Syntax

Standalone `Init`-only, `0`-axiom Lean 4 formalization of the Formal Chinese Contract syntax
and lossless prefix-free token codec:
1. `FormalTerm`: inductive AST covering Core operators (10), all `BF1` Class-1 mapped operators (15),
   and Firewall/Contract nodes (5).
2. `encodeTokens : FormalTerm → List Nat` and `decodeTokens : List Nat → Option (FormalTerm × List Nat)`:
   prefix-free tag + payload token codec using structural fuel recursion (zero well-founded/propext
   helpers).
3. Core theorems:
   - `decode_encode_roundtrip`: `∀ t rest, decodeTokens (encodeTokens t ++ rest) = some (t, rest)`.
   - `encodeTokens_injective`: `∀ t₁ t₂, encodeTokens t₁ = encodeTokens t₂ → t₁ = t₂`.
-/

namespace FormalChineseContract

/-! ## 1. Boolean Helper Codec & List Utilities (0-axiom) -/

/-- Encode a `Bool` as a single `Nat` token (`false ↦ 0`, `true ↦ 1`). -/
def encodeBool : Bool → Nat
  | false => 0
  | true => 1

/-- Decode a single `Nat` token back to `Bool` (`0 ↦ some false`, `1 ↦ some true`). -/
def decodeBool : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ + 2 => none

theorem decodeBool_encodeBool (b : Bool) : decodeBool (encodeBool b) = some b := by
  cases b <;> rfl

/-- Structural list indexing into `List α` without `Nat` arithmetic axioms. -/
def nthElem {α : Type} : Nat → List α → Option α
  | _, [] => none
  | 0, x :: _ => some x
  | n + 1, _ :: xs => nthElem n xs

/-! ## 2. FormalTerm AST (Core + BF1 Class-1 + Firewall/Contract) -/

set_option genInjectivity false in
/-- Formal AST of executable Chinese contracts covering:
- **Core operators (10):** `carrier`, `dyn`, `seq`, `meet`, `quot`, `fixpoint`, `modalBox`,
  `modalOpenFuture`, `metaLift`, `contextIndex`.
- **BF1 Class-1 mapped operators (15):** `senseTagged`, `rolePred`, `putative`, `causative`,
  `distCross`, `defSchema`, `exemplar`, `quotedSpeech`, `temporalContrast`, `rhetoricalFlip`,
  `lexRank`, `perspective`, `ratioCmp`, `gradedEvidence`, `scopeExtend`.
- **Firewall / Contract nodes (5):** `firewall1Guard`, `firewall2MetaDenial`,
  `firewall2PositiveEntail`, `selfReplayRule`, `anchoredRenewalRule`. -/
inductive FormalTerm : Type where
  -- Core operators (10)
  | carrier (id : Nat)
  | dyn (id : Nat) (body : FormalTerm)
  | seq (lhs rhs : FormalTerm)
  | meet (lhs rhs : FormalTerm)
  | quot (projId : Nat) (body : FormalTerm)
  | fixpoint (body : FormalTerm)
  | modalBox (body : FormalTerm)
  | modalOpenFuture (body : FormalTerm)
  | metaLift (level : Nat) (body : FormalTerm)
  | contextIndex (ctx : Nat) (body : FormalTerm)
  -- BF1 Class-1 mapped operators (15)
  | senseTagged (senseId : Nat) (body : FormalTerm)
  | rolePred (roleId : Nat) (body : FormalTerm)
  | putative (claimId : Nat) (body : FormalTerm)
  | causative (cause effect : FormalTerm)
  | distCross (lhs rhs : FormalTerm)
  | defSchema (defId : Nat) (body : FormalTerm)
  | exemplar (exId : Nat) (body : FormalTerm)
  | quotedSpeech (speakerId : Nat) (body : FormalTerm)
  | temporalContrast (before after : FormalTerm)
  | rhetoricalFlip (body : FormalTerm)
  | lexRank (rank : Nat) (body : FormalTerm)
  | perspective (viewId : Nat) (body : FormalTerm)
  | ratioCmp (num den : Nat)
  | gradedEvidence (grade : Nat) (body : FormalTerm)
  | scopeExtend (scopeId : Nat) (body : FormalTerm)
  -- Firewall / Contract nodes (5)
  | firewall1Guard (horizon : Nat) (body : FormalTerm)
  | firewall2MetaDenial (lawId : Nat) (body : FormalTerm)
  | firewall2PositiveEntail (lawId : Nat) (body : FormalTerm)
  | selfReplayRule (ruleId : Nat)
  | anchoredRenewalRule (anchorId : Nat) (grounded : Bool)

/-! ## 3. Prefix-Free Tag Table -/

set_option genInjectivity false in
/-- Canonical constructor tag enum for `FormalTerm` (`0..29`), avoiding `_sparseCasesOn`. -/
inductive TermTag : Type where
  | carrier
  | dyn
  | seq
  | meet
  | quot
  | fixpoint
  | modalBox
  | modalOpenFuture
  | metaLift
  | contextIndex
  | senseTagged
  | rolePred
  | putative
  | causative
  | distCross
  | defSchema
  | exemplar
  | quotedSpeech
  | temporalContrast
  | rhetoricalFlip
  | lexRank
  | perspective
  | ratioCmp
  | gradedEvidence
  | scopeExtend
  | firewall1Guard
  | firewall2MetaDenial
  | firewall2PositiveEntail
  | selfReplayRule
  | anchoredRenewalRule

/-- Numeric opcode (`0..29`) for each `TermTag`. -/
def TermTag.code : TermTag → Nat
  | .carrier => 0
  | .dyn => 1
  | .seq => 2
  | .meet => 3
  | .quot => 4
  | .fixpoint => 5
  | .modalBox => 6
  | .modalOpenFuture => 7
  | .metaLift => 8
  | .contextIndex => 9
  | .senseTagged => 10
  | .rolePred => 11
  | .putative => 12
  | .causative => 13
  | .distCross => 14
  | .defSchema => 15
  | .exemplar => 16
  | .quotedSpeech => 17
  | .temporalContrast => 18
  | .rhetoricalFlip => 19
  | .lexRank => 20
  | .perspective => 21
  | .ratioCmp => 22
  | .gradedEvidence => 23
  | .scopeExtend => 24
  | .firewall1Guard => 25
  | .firewall2MetaDenial => 26
  | .firewall2PositiveEntail => 27
  | .selfReplayRule => 28
  | .anchoredRenewalRule => 29

/-- Ordered list of all 30 `TermTag` opcodes (`0..29`). -/
def allTermTags : List TermTag :=
  [ .carrier, .dyn, .seq, .meet, .quot, .fixpoint, .modalBox, .modalOpenFuture,
    .metaLift, .contextIndex, .senseTagged, .rolePred, .putative, .causative,
    .distCross, .defSchema, .exemplar, .quotedSpeech, .temporalContrast,
    .rhetoricalFlip, .lexRank, .perspective, .ratioCmp, .gradedEvidence,
    .scopeExtend, .firewall1Guard, .firewall2MetaDenial,
    .firewall2PositiveEntail, .selfReplayRule, .anchoredRenewalRule ]

/-- Decode numeric opcode (`0..29`) to `TermTag` via list indexing. -/
def decodeTag (n : Nat) : Option TermTag :=
  nthElem n allTermTags

theorem decodeTag_code (tg : TermTag) : decodeTag tg.code = some tg := by
  cases tg <;> rfl

/-! ## 4. Prefix-Free Encoder and Fuel-Guided Decoder -/

/-- Prefix-free encoding of a `FormalTerm` as a `List Nat` of tag + payload tokens. -/
def encodeTokens : FormalTerm → List Nat
  | .carrier id => [TermTag.carrier.code, id]
  | .dyn id body => TermTag.dyn.code :: id :: encodeTokens body
  | .seq lhs rhs => TermTag.seq.code :: (encodeTokens lhs ++ encodeTokens rhs)
  | .meet lhs rhs => TermTag.meet.code :: (encodeTokens lhs ++ encodeTokens rhs)
  | .quot projId body => TermTag.quot.code :: projId :: encodeTokens body
  | .fixpoint body => TermTag.fixpoint.code :: encodeTokens body
  | .modalBox body => TermTag.modalBox.code :: encodeTokens body
  | .modalOpenFuture body => TermTag.modalOpenFuture.code :: encodeTokens body
  | .metaLift level body => TermTag.metaLift.code :: level :: encodeTokens body
  | .contextIndex ctx body => TermTag.contextIndex.code :: ctx :: encodeTokens body
  | .senseTagged senseId body => TermTag.senseTagged.code :: senseId :: encodeTokens body
  | .rolePred roleId body => TermTag.rolePred.code :: roleId :: encodeTokens body
  | .putative claimId body => TermTag.putative.code :: claimId :: encodeTokens body
  | .causative cause effect => TermTag.causative.code :: (encodeTokens cause ++ encodeTokens effect)
  | .distCross lhs rhs => TermTag.distCross.code :: (encodeTokens lhs ++ encodeTokens rhs)
  | .defSchema defId body => TermTag.defSchema.code :: defId :: encodeTokens body
  | .exemplar exId body => TermTag.exemplar.code :: exId :: encodeTokens body
  | .quotedSpeech speakerId body => TermTag.quotedSpeech.code :: speakerId :: encodeTokens body
  | .temporalContrast before after => TermTag.temporalContrast.code :: (encodeTokens before ++ encodeTokens after)
  | .rhetoricalFlip body => TermTag.rhetoricalFlip.code :: encodeTokens body
  | .lexRank rank body => TermTag.lexRank.code :: rank :: encodeTokens body
  | .perspective viewId body => TermTag.perspective.code :: viewId :: encodeTokens body
  | .ratioCmp num den => [TermTag.ratioCmp.code, num, den]
  | .gradedEvidence grade body => TermTag.gradedEvidence.code :: grade :: encodeTokens body
  | .scopeExtend scopeId body => TermTag.scopeExtend.code :: scopeId :: encodeTokens body
  | .firewall1Guard horizon body => TermTag.firewall1Guard.code :: horizon :: encodeTokens body
  | .firewall2MetaDenial lawId body => TermTag.firewall2MetaDenial.code :: lawId :: encodeTokens body
  | .firewall2PositiveEntail lawId body => TermTag.firewall2PositiveEntail.code :: lawId :: encodeTokens body
  | .selfReplayRule ruleId => [TermTag.selfReplayRule.code, ruleId]
  | .anchoredRenewalRule anchorId grounded => [TermTag.anchoredRenewalRule.code, anchorId, encodeBool grounded]

/-- Map a constructor over an already-decoded `(FormalTerm × List Nat)` result. -/
def mapDecoded (f : FormalTerm → FormalTerm) :
    Option (FormalTerm × List Nat) → Option (FormalTerm × List Nat)
  | none => none
  | some (t, rest) => some (f t, rest)

/-- Decode a `.carrier` leaf payload. -/
def decodeCarrier : List Nat → Option (FormalTerm × List Nat)
  | id :: rest => some (.carrier id, rest)
  | [] => none

/-- Decode a `.ratioCmp` leaf payload (explicit single-step matches, zero `_sparseCasesOn`). -/
def decodeRatioCmp : List Nat → Option (FormalTerm × List Nat)
  | [] => none
  | num :: xs =>
    match xs with
    | [] => none
    | den :: rest => some (.ratioCmp num den, rest)

/-- Decode a `.selfReplayRule` leaf payload. -/
def decodeSelfReplay : List Nat → Option (FormalTerm × List Nat)
  | ruleId :: rest => some (.selfReplayRule ruleId, rest)
  | [] => none

/-- Decode an `.anchoredRenewalRule` leaf payload (explicit single-step matches). -/
def decodeAnchoredRenewal : List Nat → Option (FormalTerm × List Nat)
  | [] => none
  | anchorId :: xs =>
    match xs with
    | [] => none
    | g :: rest =>
      match decodeBool g with
      | some b => some (.anchoredRenewalRule anchorId b, rest)
      | none => none

/-- Decode a `Nat`-tagged unary subterm payload using `rec`. -/
def decodeNatSub (rec : List Nat → Option (FormalTerm × List Nat))
    (mk : Nat → FormalTerm → FormalTerm) :
    List Nat → Option (FormalTerm × List Nat)
  | n :: ys => mapDecoded (mk n) (rec ys)
  | [] => none

/-- Decode a binary subterm payload using `rec`. -/
def decodeBinSub (rec : List Nat → Option (FormalTerm × List Nat))
    (mk : FormalTerm → FormalTerm → FormalTerm)
    (xs : List Nat) : Option (FormalTerm × List Nat) :=
  match rec xs with
  | none => none
  | some (lhs, rest1) => mapDecoded (mk lhs) (rec rest1)

/-- Flat 30-way tag dispatcher (no nested matches, zero `_sparseCasesOn`). -/
def decodeTagAction (rec : List Nat → Option (FormalTerm × List Nat)) :
    TermTag → List Nat → Option (FormalTerm × List Nat)
  | .carrier => decodeCarrier
  | .dyn => decodeNatSub rec .dyn
  | .seq => decodeBinSub rec .seq
  | .meet => decodeBinSub rec .meet
  | .quot => decodeNatSub rec .quot
  | .fixpoint => fun xs => mapDecoded .fixpoint (rec xs)
  | .modalBox => fun xs => mapDecoded .modalBox (rec xs)
  | .modalOpenFuture => fun xs => mapDecoded .modalOpenFuture (rec xs)
  | .metaLift => decodeNatSub rec .metaLift
  | .contextIndex => decodeNatSub rec .contextIndex
  | .senseTagged => decodeNatSub rec .senseTagged
  | .rolePred => decodeNatSub rec .rolePred
  | .putative => decodeNatSub rec .putative
  | .causative => decodeBinSub rec .causative
  | .distCross => decodeBinSub rec .distCross
  | .defSchema => decodeNatSub rec .defSchema
  | .exemplar => decodeNatSub rec .exemplar
  | .quotedSpeech => decodeNatSub rec .quotedSpeech
  | .temporalContrast => decodeBinSub rec .temporalContrast
  | .rhetoricalFlip => fun xs => mapDecoded .rhetoricalFlip (rec xs)
  | .lexRank => decodeNatSub rec .lexRank
  | .perspective => decodeNatSub rec .perspective
  | .ratioCmp => decodeRatioCmp
  | .gradedEvidence => decodeNatSub rec .gradedEvidence
  | .scopeExtend => decodeNatSub rec .scopeExtend
  | .firewall1Guard => decodeNatSub rec .firewall1Guard
  | .firewall2MetaDenial => decodeNatSub rec .firewall2MetaDenial
  | .firewall2PositiveEntail => decodeNatSub rec .firewall2PositiveEntail
  | .selfReplayRule => decodeSelfReplay
  | .anchoredRenewalRule => decodeAnchoredRenewal

/-- Fuel-guided decoder on `List Nat` (pure structural recursion on `fuel : Nat`). -/
def decodeAux : Nat → List Nat → Option (FormalTerm × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tag :: xs =>
    match decodeTag tag with
    | none => none
    | some tg => decodeTagAction (decodeAux fuel) tg xs

/-- Public prefix-free token decoder for `FormalTerm`. -/
def decodeTokens (tokens : List Nat) : Option (FormalTerm × List Nat) :=
  decodeAux tokens.length tokens

/-! ## 5. Lossless Round-Trip and Injectivity Proofs -/

private theorem decode_unary_step {f : FormalTerm → FormalTerm} {body : FormalTerm}
    {m : Nat} {rest : List Nat}
    (ih : ∀ k r, (encodeTokens body).length ≤ k → decodeAux k (encodeTokens body ++ r) = some (body, r))
    (hFuel : (encodeTokens body).length ≤ m) :
    mapDecoded f (decodeAux m (encodeTokens body ++ rest)) = some (f body, rest) := by
  rw [ih m rest hFuel]; rfl

private theorem decode_bin_step {f : FormalTerm → FormalTerm → FormalTerm} {lhs rhs : FormalTerm}
    {m : Nat} {rest : List Nat}
    (ihL : ∀ k r, (encodeTokens lhs).length ≤ k → decodeAux k (encodeTokens lhs ++ r) = some (lhs, r))
    (ihR : ∀ k r, (encodeTokens rhs).length ≤ k → decodeAux k (encodeTokens rhs ++ r) = some (rhs, r))
    (hFuel : (encodeTokens lhs ++ encodeTokens rhs).length + 1 ≤ m + 1) :
    decodeBinSub (decodeAux m) f ((encodeTokens lhs ++ encodeTokens rhs) ++ rest) = some (f lhs rhs, rest) := by
  rw [Becoming.ListTests.length_append] at hFuel
  have hSum := Nat.le_of_succ_le_succ hFuel
  unfold decodeBinSub
  rw [Becoming.ListTests.append_assoc,
      ihL m (encodeTokens rhs ++ rest) (Nat.le_trans (Nat.le_add_right _ _) hSum)]
  exact decode_unary_step ihR (Nat.le_trans (Nat.le_add_left _ _) hSum)

theorem decodeAux_encode_fuel (t : FormalTerm) :
    ∀ (fuel : Nat) (rest : List Nat),
      (encodeTokens t).length ≤ fuel →
      decodeAux fuel (encodeTokens t ++ rest) = some (t, rest) := by
  induction t with
  | carrier _ => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => rfl
  | dyn _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | seq _ _ ihL ihR => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_bin_step ihL ihR hFuel
  | meet _ _ ihL ihR => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_bin_step ihL ihR hFuel
  | quot _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | fixpoint _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ hFuel)
  | modalBox _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ hFuel)
  | modalOpenFuture _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ hFuel)
  | metaLift _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | contextIndex _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | senseTagged _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | rolePred _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | putative _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | causative _ _ ihL ihR => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_bin_step ihL ihR hFuel
  | distCross _ _ ihL ihR => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_bin_step ihL ihR hFuel
  | defSchema _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | exemplar _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | quotedSpeech _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | temporalContrast _ _ ihL ihR => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_bin_step ihL ihR hFuel
  | rhetoricalFlip _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ hFuel)
  | lexRank _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | perspective _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | ratioCmp _ _ => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => rfl
  | gradedEvidence _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | scopeExtend _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | firewall1Guard _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | firewall2MetaDenial _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | firewall2PositiveEntail _ _ ih => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => exact decode_unary_step ih (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hFuel))
  | selfReplayRule _ => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => rfl
  | anchoredRenewalRule _ grounded => intro fuel _ hFuel; cases fuel with | zero => cases hFuel | succ _ => cases grounded <;> rfl

/-- **Prefix-free Round-Trip Theorem (`decode_encode_roundtrip`):**
For every `FormalTerm` `t` and arbitrary trailing token stream `rest`, decoding
`encodeTokens t ++ rest` recovers `(t, rest)` losslessly (`0` axioms). -/
theorem decode_encode_roundtrip (t : FormalTerm) (rest : List Nat) :
    decodeTokens (encodeTokens t ++ rest) = some (t, rest) := by
  unfold decodeTokens
  apply decodeAux_encode_fuel
  rw [Becoming.ListTests.length_append]
  exact Nat.le_add_right _ _

/-- **Encoder Injectivity (`encodeTokens_injective`):**
If two `FormalTerm`s emit identical token streams, they are equal (`0` axioms). -/
theorem encodeTokens_injective {t₁ t₂ : FormalTerm}
    (hEq : encodeTokens t₁ = encodeTokens t₂) : t₁ = t₂ := by
  have h1 : decodeTokens (encodeTokens t₁ ++ []) = some (t₁, []) :=
    decode_encode_roundtrip t₁ []
  have h2 : decodeTokens (encodeTokens t₂ ++ []) = some (t₂, []) :=
    decode_encode_roundtrip t₂ []
  rw [hEq, h2] at h1
  cases h1
  rfl

end FormalChineseContract
