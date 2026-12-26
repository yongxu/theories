import Lean

/-!
# Pillar & Refinement Metadata Attributes

**Main definition.** `PillarId`: enumerates the four structural pillars (`p1`–`p4`) tagged by compile-time metadata attributes.

Compile-time attribute infrastructure for tagging pillar obstructions/constructions (`P1`–`P4`)
and refinement links across `Dao.Core.*`.

Usage rule: theory modules importing `Dao.Core.Meta` use `@[pillar ...]`, `@[refines ...]`, and
`@[analogous_to ...]` attributes only; zero `def` or `theorem` in other `Dao.Core.*` modules may
reference `Dao.Core.Meta` constants. `Dao.Test.Axioms` invokes the index/audit checks via `run_cmd`.
`@[refines]` requires a direct or transitive proof-term dependency on the target declaration;
`@[analogous_to]` records structural/conceptual analogies without claiming proof-term refinement.
-/

namespace Dao.Core.Meta

/-- The four structural pillars of `Dao.Core`. -/
inductive PillarId where
  | p1
  | p2
  | p3
  | p4
  deriving Inhabited, BEq, DecidableEq

/-- Role of a flagship theorem within a pillar. -/
inductive PillarRole where
  | obstruction
  | construction
  deriving Inhabited, BEq, DecidableEq

/-- Metadata entry recorded by `@[pillar ...]`. -/
structure PillarEntry where
  declName : Lean.Name
  pillar : PillarId
  role : PillarRole
  deriving Inhabited, BEq, DecidableEq

/-- Metadata entry recorded by `@[refines ...]`. -/
structure RefinesEntry where
  declName : Lean.Name
  targetName : Lean.Name
  deriving Inhabited, BEq, DecidableEq

/-- Metadata entry recorded by `@[analogous_to ...]` (non-proof conceptual/structural analogy). -/
structure AnalogousEntry where
  declName : Lean.Name
  targetName : Lean.Name
  deriving Inhabited, BEq, DecidableEq

/-- Canonical string label for a `PillarId`. -/
def pillarIdLabel : PillarId → String
  | .p1 => "P1"
  | .p2 => "P2"
  | .p3 => "P3"
  | .p4 => "P4"

/-- Canonical string label for a `PillarRole`. -/
def pillarRoleLabel : PillarRole → String
  | .obstruction => "obstruction"
  | .construction => "construction"

private def parsePillarId (stx : Lean.Ident) : Lean.AttrM PillarId :=
  match stx.getId.toString with
  | "P1" | "p1" => pure .p1
  | "P2" | "p2" => pure .p2
  | "P3" | "p3" => pure .p3
  | "P4" | "p4" => pure .p4
  | n => throwError "invalid pillar id `{n}`, expected P1..P4"

private def parsePillarRole (stx : Lean.Ident) : Lean.AttrM PillarRole :=
  match stx.getId.toString with
  | "obstruction" => pure .obstruction
  | "construction" => pure .construction
  | n => throwError "invalid pillar role `{n}`, expected obstruction or construction"

syntax (name := pillar) "pillar" ppSpace ident ppSpace ident : attr
syntax (name := refines) "refines" ppSpace ident : attr
-- A cross-module analogy may point outside a lightweight import.
-- Only the full audit can check that target. Proof links always resolve here.
syntax (name := analogous_to) "analogous_to" ppSpace ident (ppSpace "(deferred)")? : attr

/-- Attribute tagging flagship theorems with their pillar (`P1`–`P4`) and role. -/
initialize pillarAttr : Lean.ParametricAttribute PillarEntry ←
  Lean.registerParametricAttribute {
    name := `pillar
    descr := "Tag a declaration with a Dao.Core pillar (P1..P4) and role (obstruction|construction)."
    getParam := fun declName stx => do
      match stx with
      | `(attr| pillar $p:ident $r:ident) =>
        let pillar ← parsePillarId p
        let role ← parsePillarRole r
        return { declName, pillar, role }
      | _ => throwError "invalid @[pillar] attribute syntax; expected @[pillar P1..P4 obstruction|construction]"
  }

/-- Attribute recording that a constructive theorem refines a referenced theorem (proof-backed). -/
initialize refinesAttr : Lean.ParametricAttribute RefinesEntry ←
  Lean.registerParametricAttribute {
    name := `refines
    descr := "Record that a declaration refines a target theorem (proof-term backed)."
    getParam := fun declName stx => do
      match stx with
      | `(attr| refines $target:ident) =>
        let targetName ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo target
        return { declName, targetName }
      | _ => throwError "invalid @[refines] attribute syntax; expected @[refines <ident>]"
  }

/-- Attribute recording a conceptual/structural analogy without claiming proof-term refinement. -/
initialize analogousAttr : Lean.ParametricAttribute AnalogousEntry ←
  Lean.registerParametricAttribute {
    name := `analogous_to
    descr := "Record a structural/conceptual analogy to a target theorem (no proof-term dependency required)."
    getParam := fun declName stx => do
      match stx with
      | `(attr| analogous_to $target:ident (deferred)) =>
        let targetName := target.getId
        unless (`Dao).isPrefixOf targetName do
          throwErrorAt target "a deferred analogy needs a fully qualified Dao name"
        return { declName, targetName }
      | `(attr| analogous_to $target:ident) =>
        let targetName ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo target
        return { declName, targetName }
      | _ => throwError "invalid @[analogous_to] attribute syntax; expected @[analogous_to <ident>] or @[analogous_to <Dao.name> (deferred)]"
  }

private def collectParamEntries {α : Type} [Inhabited α]
    (attr : Lean.ParametricAttribute α) (env : Lean.Environment) : Array α := Id.run do
  let mut out : Array α := #[]
  for modEntries in (attr.ext.toEnvExtension.getState env).importedEntries do
    for (_, entry) in modEntries do
      out := out.push entry
  let (_, localMap) := attr.ext.getState env
  out := localMap.foldl (fun acc _ entry => acc.push entry) out
  return out

private def pillarEntryLt (a b : PillarEntry) : Bool :=
  a.declName.toString < b.declName.toString

private def refinesEntryLt (a b : RefinesEntry) : Bool :=
  if a.declName.toString == b.declName.toString then
    a.targetName.toString < b.targetName.toString
  else
    a.declName.toString < b.declName.toString

private def analogousEntryLt (a b : AnalogousEntry) : Bool :=
  if a.declName.toString == b.declName.toString then
    a.targetName.toString < b.targetName.toString
  else
    a.declName.toString < b.declName.toString

/-- Deterministically formatted index of all `[pillar]`, `[refines]`, and `[analogous_to]` entries. -/
def formatPillarIndex : Lean.CoreM String := do
  let env ← Lean.getEnv
  let pillars := (collectParamEntries pillarAttr env).qsort pillarEntryLt
  let refines := (collectParamEntries refinesAttr env).qsort refinesEntryLt
  let analogous := (collectParamEntries analogousAttr env).qsort analogousEntryLt
  let mut lines : List String := ["[pillar]"]
  for entry in pillars do
    lines := lines ++ [s!"{pillarIdLabel entry.pillar} {pillarRoleLabel entry.role} {entry.declName}"]
  lines := lines ++ ["[refines]"]
  for entry in refines do
    lines := lines ++ [s!"{entry.declName} -> {entry.targetName}"]
  lines := lines ++ ["[analogous_to]"]
  for entry in analogous do
    lines := lines ++ [s!"{entry.declName} -> {entry.targetName}"]
  return String.intercalate "\n" lines

/-- Deterministically formatted index of `[analogous_to]` entries only. -/
def formatAnalogousIndex : Lean.CoreM String := do
  let env ← Lean.getEnv
  let analogous := (collectParamEntries analogousAttr env).qsort analogousEntryLt
  let mut lines : List String := ["[analogous_to]"]
  for entry in analogous do
    lines := lines ++ [s!"{entry.declName} -> {entry.targetName}"]
  return String.intercalate "\n" lines

end Dao.Core.Meta
