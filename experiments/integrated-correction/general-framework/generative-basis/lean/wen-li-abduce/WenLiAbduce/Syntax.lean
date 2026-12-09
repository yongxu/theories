set_option genInjectivity false

/-!
# WenLiAbduce.Syntax — Core AST, 4-Wall Mode, Verdicts, and Canonical JSON (`wenli-abduce-v1`)

`0`-axiom, `Init`-only syntax and deterministic JSON serializer for the Classical-Chinese
compositional abducer (`WenLiAbduce`).
-/

namespace WenLiAbduce

/-- Pure, 0-axiom UTF-8 byte decoder to `List Char` (avoids Lean 4.30 `String.toList` axioms). -/
def utf8BytesToChars : List UInt8 → List Char
  | [] => []
  | b0 :: bs =>
    let n0 := b0.toNat
    if n0 < 0x80 then
      Char.ofNat n0 :: utf8BytesToChars bs
    else if n0 < 0xE0 then
      match bs with
      | [] => []
      | b1 :: rest =>
        let cp := (n0 % 32) * 64 + (b1.toNat % 64)
        Char.ofNat cp :: utf8BytesToChars rest
    else if n0 < 0xF0 then
      match bs with
      | [] => []
      | b1 :: bs1 =>
        match bs1 with
        | [] => []
        | b2 :: rest =>
          let cp := (n0 % 16) * 4096 + (b1.toNat % 64) * 64 + (b2.toNat % 64)
          Char.ofNat cp :: utf8BytesToChars rest
    else
      match bs with
      | [] => []
      | b1 :: bs1 =>
        match bs1 with
        | [] => []
        | b2 :: bs2 =>
          match bs2 with
          | [] => []
          | b3 :: rest =>
            let cp := (n0 % 8) * 262144 + (b1.toNat % 64) * 4096 + (b2.toNat % 64) * 64 + (b3.toNat % 64)
            Char.ofNat cp :: utf8BytesToChars rest

def strToChars (s : String) : List Char :=
  utf8BytesToChars s.toUTF8.data.toList

def strAppend (a b : String) : String :=
  String.ofList (strToChars a ++ strToChars b)

def strCat (xs : List String) : String :=
  String.ofList (xs.flatMap strToChars)

def strJoinChars (sep : List Char) : List String → List Char
  | [] => []
  | [x] => strToChars x
  | x :: y :: rest => strToChars x ++ sep ++ strJoinChars sep (y :: rest)

def strJoin (sep : String) (xs : List String) : String :=
  String.ofList (strJoinChars (strToChars sep) xs)

/-- Four-wall stratified mode (`格`): `理 S1@n | 验 S2 | 愿 S3 (∅_dyn) | 读 U`. -/
inductive Mode where
  | li (level : Nat)
  | yan
  | yuan
  | du
  deriving DecidableEq, Repr

def Mode.baseName : Mode → String
  | .li _ => "li"
  | .yan => "yan"
  | .yuan => "yuan"
  | .du => "du"

def Mode.levelNat : Mode → Nat
  | .li n => n
  | .yan => 0
  | .yuan => 0
  | .du => 0

def Mode.stratum : Mode → String
  | .li 0 => "S1"
  | .li n => strAppend "S1@" (toString n)
  | .yan => "S2"
  | .yuan => "S3"
  | .du => "U"

def Mode.rank : Mode → Nat
  | .li _ => 0
  | .yan => 1
  | .yuan => 2
  | .du => 3

def Mode.join (a b : Mode) : Mode :=
  if a.rank > b.rank then a
  else if b.rank > a.rank then b
  else match a with
    | .li n₁ =>
      match b with
      | .li n₂ => .li (if n₁ ≥ n₂ then n₁ else n₂)
      | .yan => a
      | .yuan => a
      | .du => a
    | .yan => a
    | .yuan => a
    | .du => a

/-- L2a/L2b epistemic verdict (`定 | 略 | 缺 | 退 | ⊥_空 | ⊥_伪`). -/
inductive Verdict where
  | ding
  | lue
  | que
  | tui
  | botConflict
  | botFalse
  deriving DecidableEq, Repr

def Verdict.kindName : Verdict → String
  | .ding => "DingV"
  | .lue => "LueV"
  | .que => "QueV"
  | .tui => "StepRetired"
  | .botConflict => "EmptyV"
  | .botFalse => "FalseV"

def Verdict.l1Status (v : Verdict) (hasOpenDebts : Bool) : String :=
  match v with
  | .ding => "定"
  | .lue => "略"
  | .que => "缺"
  | .tui => if hasOpenDebts then "缺" else "略"
  | .botConflict => "缺"
  | .botFalse => "定"

def Verdict.badge : Verdict → String
  | .ding => "定"
  | .lue => "略"
  | .que => "缺"
  | .tui => "退"
  | .botConflict => "⊥"
  | .botFalse => "⊥"

/-- Compositional Classical-Chinese clause/operator relation tag. -/
inductive ClauseRel where
  | implies
  | stepSeq
  | refineAnd
  | asymmetricOf
  | coBranch
  | forAll
  | modalCan
  | neg
  | roleExtract
  deriving DecidableEq, Repr

def ClauseRel.asStr : ClauseRel → String
  | .implies => "implies"
  | .stepSeq => "stepSeq"
  | .refineAnd => "refineAnd"
  | .asymmetricOf => "asymmetricOf"
  | .coBranch => "coBranch"
  | .forAll => "forAll"
  | .modalCan => "modalCan"
  | .neg => "neg"
  | .roleExtract => "roleExtract"

/-- Kind of extracted carrier or guarded atom (`anonCarrier` yields typed `?体_<w>`). -/
inductive AtomKind where
  | b0Dynamic
  | s1Entity
  | s2Entity
  | anonCarrier
  | atomicIdiom
  | unmappedYet
  | polysemyFork
  deriving DecidableEq, Repr

def AtomKind.asStr : AtomKind → String
  | .b0Dynamic => "b0Dynamic"
  | .s1Entity => "s1Entity"
  | .s2Entity => "s2Entity"
  | .anonCarrier => "anonCarrier"
  | .atomicIdiom => "atomicIdiom"
  | .unmappedYet => "unmappedYet"
  | .polysemyFork => "polysemyFork"

/-- Kind of abduced open debt (`缺`). -/
inductive DebtKind where
  | role
  | bridge
  | polaritySplit
  | replenishment
  | unmappedYet
  | finitePrefix
  | normativeOffer
  | readingGloss
  | anonCarrier
  deriving DecidableEq, Repr

def DebtKind.asStr : DebtKind → String
  | .role => "role"
  | .bridge => "bridge"
  | .polaritySplit => "polaritySplit"
  | .replenishment => "replenishment"
  | .unmappedYet => "unmappedYet"
  | .finitePrefix => "finitePrefix"
  | .normativeOffer => "normativeOffer"
  | .readingGloss => "readingGloss"
  | .anonCarrier => "anonCarrier"

/-- Extracted carrier/entity atom in the compositional skeleton. -/
structure CarrierAtom where
  name : String
  kind : AtomKind
  stratum : String
  props : List String
  clauseIndex : Nat
  deriving DecidableEq, Repr

/-- Compositional relation edge emitted across or within clauses. -/
structure RelationEdge where
  clauseIndex : Nat
  rel : ClauseRel
  source : String
  target : String
  polarity : String
  note : String
  deriving DecidableEq, Repr

/-- Per-clause structural trace after `Norm_0` + operator routing. -/
structure ClauseRecord where
  index : Nat
  raw : String
  normalized : String
  negated : Bool
  rel : ClauseRel
  carriers : List String
  ops : List String
  deriving DecidableEq, Repr

/-- An abduced open debt (`缺`) awaiting contextual or empirical grounding. -/
structure AbducedDebt where
  slot : String
  kind : DebtKind
  stratum : String
  prompt : String
  clauseIndex : Nat
  deriving DecidableEq, Repr

/-- A debt discharged across clauses with explicit `NoErasure` provenance. -/
structure DischargedWitness where
  slot : String
  value : String
  provenanceClause : Nat
  provenanceText : String
  stratum : String
  rule : String
  deriving DecidableEq, Repr

/-- Dynamic L2b retirement (`退`: `StepRetired`) + `Footprint` cascade without static `⊥`. -/
structure RetiredStep where
  clauseIndex : Nat
  trigger : String
  entity : String
  retiredProp : String
  footprint : List String
  postState : String
  deriving DecidableEq, Repr

/-- Static contradiction (`EmptyV` / `FalseV`). -/
structure ConflictRecord where
  kind : Verdict
  clauseIndex : Nat
  entity : String
  law : String
  detail : String
  deriving DecidableEq, Repr

/-- Meta-level polysemy fork (`⟨F₁∥F₂⟩`), distinct from object-level `或`. -/
structure MetaFork where
  locus : String
  branches : List String
  prunedTo : Option String
  clauseIndex : Nat
  deriving DecidableEq, Repr

/-- Four-wall mode separation buckets (`理 S1 / 验 S2 / 愿 S3 ∅_dyn / 读 U`). -/
structure ModeSplit where
  liS1 : List String
  yanS2 : List String
  yuanS3 : List String
  duU : List String
  deriving DecidableEq, Repr

/-- Complete abduced situation returned by `abduceText`. -/
structure WorkingSituation where
  rawText : String
  contextText : String
  normalizedText : String
  clauses : List ClauseRecord
  verdict : Verdict
  verdictReason : String
  mode : Mode
  sealable : Bool
  sealBlockers : List String
  informationPreserved : Bool
  carriers : List CarrierAtom
  relations : List RelationEdge
  dischargedWitnesses : List DischargedWitness
  openDebts : List AbducedDebt
  metaForks : List MetaFork
  retiredSteps : List RetiredStep
  conflicts : List ConflictRecord
  modeSplit : ModeSplit
  idiomsProtected : List String
  unmappedYet : List String
  fw1FiniteEternalBlocked : Bool
  deriving DecidableEq, Repr

/-! ## Canonical Deterministic JSON Serialization (`wenli-abduce-v1`) -/

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

private def escapeJsonChar (c : Char) : List Char :=
  if c == '"' then ['\\', '"']
  else if c == '\\' then ['\\', '\\']
  else if c == '\n' then ['\\', 'n']
  else if c == '\r' then ['\\', 'r']
  else if c == '\t' then ['\\', 't']
  else if c.toNat < 32 then
    let v := c.toNat
    ['\\', 'u', '0', '0', hexDigit (v / 16), hexDigit (v % 16)]
  else [c]

private def escapeJsonChars : List Char → List Char
  | [] => []
  | c :: cs => escapeJsonChar c ++ escapeJsonChars cs

def jsonStr (s : String) : String :=
  strCat ["\"", String.ofList (escapeJsonChars (strToChars s)), "\""]

def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

def jsonNat (n : Nat) : String :=
  toString n

def jsonOptStr : Option String → String
  | none => "null"
  | some s => jsonStr s

def joinComma (xs : List String) : String :=
  strJoin "," xs

def jsonArray (xs : List String) : String :=
  strCat ["[", joinComma xs, "]"]

def jsonStrArray (xs : List String) : String :=
  jsonArray (xs.map jsonStr)

def jsonObj (fields : List (String × String)) : String :=
  strCat ["{", joinComma (fields.map fun (k, v) => strCat [jsonStr k, ":", v]), "}"]

private def renderClauseJson (c : ClauseRecord) : String :=
  jsonObj [
    ("index", jsonNat c.index),
    ("raw", jsonStr c.raw),
    ("normalized", jsonStr c.normalized),
    ("negated", jsonBool c.negated),
    ("rel", jsonStr c.rel.asStr),
    ("carriers", jsonStrArray c.carriers),
    ("ops", jsonStrArray c.ops)
  ]

private def renderCarrierJson (c : CarrierAtom) : String :=
  jsonObj [
    ("name", jsonStr c.name),
    ("kind", jsonStr c.kind.asStr),
    ("stratum", jsonStr c.stratum),
    ("props", jsonStrArray c.props),
    ("clause_index", jsonNat c.clauseIndex)
  ]

private def renderRelationJson (r : RelationEdge) : String :=
  jsonObj [
    ("clause_index", jsonNat r.clauseIndex),
    ("rel", jsonStr r.rel.asStr),
    ("source", jsonStr r.source),
    ("target", jsonStr r.target),
    ("polarity", jsonStr r.polarity),
    ("note", jsonStr r.note)
  ]

private def renderDischargedJson (d : DischargedWitness) : String :=
  jsonObj [
    ("slot", jsonStr d.slot),
    ("value", jsonStr d.value),
    ("provenance_clause", jsonNat d.provenanceClause),
    ("provenance_text", jsonStr d.provenanceText),
    ("stratum", jsonStr d.stratum),
    ("rule", jsonStr d.rule)
  ]

private def renderDebtJson (d : AbducedDebt) : String :=
  jsonObj [
    ("slot", jsonStr d.slot),
    ("kind", jsonStr d.kind.asStr),
    ("stratum", jsonStr d.stratum),
    ("prompt", jsonStr d.prompt),
    ("clause_index", jsonNat d.clauseIndex)
  ]

private def renderMetaForkJson (m : MetaFork) : String :=
  jsonObj [
    ("locus", jsonStr m.locus),
    ("branches", jsonStrArray m.branches),
    ("pruned_to", jsonOptStr m.prunedTo),
    ("clause_index", jsonNat m.clauseIndex)
  ]

private def renderRetiredJson (r : RetiredStep) : String :=
  jsonObj [
    ("clause_index", jsonNat r.clauseIndex),
    ("trigger", jsonStr r.trigger),
    ("entity", jsonStr r.entity),
    ("retired_prop", jsonStr r.retiredProp),
    ("footprint", jsonStrArray r.footprint),
    ("post_state", jsonStr r.postState)
  ]

private def renderConflictJson (c : ConflictRecord) : String :=
  jsonObj [
    ("kind", jsonStr c.kind.kindName),
    ("clause_index", jsonNat c.clauseIndex),
    ("entity", jsonStr c.entity),
    ("law", jsonStr c.law),
    ("detail", jsonStr c.detail)
  ]

/-- Canonical deterministic JSON output conforming to `wenli-abduce-v1`. -/
def renderWorkingSituationJson (ws : WorkingSituation) : String :=
  let verdictObj := jsonObj [
    ("kind", jsonStr ws.verdict.kindName),
    ("l1_status", jsonStr (ws.verdict.l1Status (!ws.openDebts.isEmpty))),
    ("badge", jsonStr ws.verdict.badge),
    ("reason", jsonStr ws.verdictReason)
  ]
  let modeObj := jsonObj [
    ("base", jsonStr ws.mode.baseName),
    ("level", jsonNat ws.mode.levelNat),
    ("stratum", jsonStr ws.mode.stratum),
    ("sealable", jsonBool ws.sealable),
    ("seal_blockers", jsonStrArray ws.sealBlockers)
  ]
  let skeletonObj := jsonObj [
    ("carriers", jsonArray (ws.carriers.map renderCarrierJson)),
    ("relations", jsonArray (ws.relations.map renderRelationJson))
  ]
  let modeSplitObj := jsonObj [
    ("li_s1", jsonStrArray ws.modeSplit.liS1),
    ("yan_s2", jsonStrArray ws.modeSplit.yanS2),
    ("yuan_s3", jsonStrArray ws.modeSplit.yuanS3),
    ("du_u", jsonStrArray ws.modeSplit.duU)
  ]
  jsonObj [
    ("schema_version", jsonStr "wenli-abduce-v1"),
    ("ok", jsonBool true),
    ("raw_text", jsonStr ws.rawText),
    ("context_text", jsonStr ws.contextText),
    ("normalized_text", jsonStr ws.normalizedText),
    ("clauses", jsonArray (ws.clauses.map renderClauseJson)),
    ("verdict", verdictObj),
    ("mode", modeObj),
    ("certification", jsonStr "NEVER_CERTIFIED_BY_FINITE_LOGS"),
    ("information_preserved", jsonBool ws.informationPreserved),
    ("skeleton", skeletonObj),
    ("discharged_witnesses", jsonArray (ws.dischargedWitnesses.map renderDischargedJson)),
    ("open_debts", jsonArray (ws.openDebts.map renderDebtJson)),
    ("meta_forks", jsonArray (ws.metaForks.map renderMetaForkJson)),
    ("retired_steps", jsonArray (ws.retiredSteps.map renderRetiredJson)),
    ("conflicts", jsonArray (ws.conflicts.map renderConflictJson)),
    ("mode_split", modeSplitObj),
    ("idioms_protected", jsonStrArray ws.idiomsProtected),
    ("unmapped_yet", jsonStrArray ws.unmappedYet),
    ("fw1_finite_eternal_blocked", jsonBool ws.fw1FiniteEternalBlocked)
  ]

end WenLiAbduce
