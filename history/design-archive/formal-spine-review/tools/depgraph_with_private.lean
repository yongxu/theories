import Dao.Core
import Dao.Analysis
import Dao.Learning
import Dao.Alignment
open Lean

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"

def valOf : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def userOf (n : Name) : Name := (Lean.privateToUserName? n).getD n

def isDao (n : Name) : Bool := (`Dao).isPrefixOf (userOf n)

def daoDeps (e : Expr) : Array Name :=
  (e.getUsedConstants.filter isDao).map userOf

def nonDaoCount (e : Expr) : Nat :=
  (e.getUsedConstants.filter (fun n => !isDao n)).size

def joinNames (ns : Array Name) : String :=
  String.intercalate "," (ns.toList.map (·.toString))

#eval show CoreM Unit from do
  let env ← getEnv
  let consts : Array (Name × ConstantInfo) :=
    env.constants.fold (init := #[]) fun acc n ci =>
      if isDao n then acc.push (n, ci) else acc
  let mut lines : Array String := #[]
  for (n, ci) in consts do
    let modName : String :=
      match env.getModuleIdxFor? n with
      | some idx => (env.header.moduleNames[idx.toNat]!).toString
      | none => "?"
    let rng ← findDeclarationRanges? n
    let (l0, l1) : Nat × Nat :=
      match rng with
      | some r => (r.range.pos.line, r.range.endPos.line)
      | none => (0, 0)
    let tdeps := daoDeps ci.type
    let (vdeps, vsize, vext) : Array Name × Nat × Nat :=
      match valOf ci with
      | some v => (daoDeps v, v.approxDepth.toNat, nonDaoCount v)
      | none => (#[], 0, 0)
    lines := lines.push
      (String.intercalate "\t"
        [(userOf n).toString, modName, kindOf ci, toString l0, toString l1,
         joinNames tdeps, joinNames vdeps, toString vsize, toString vext])
  IO.FS.writeFile "depgraph.tsv"
    (String.intercalate "\n" lines.toList)
  let idx ← Dao.Core.Meta.formatPillarIndex
  IO.FS.writeFile "pillar_index.txt" idx
  IO.println s!"constants: {consts.size}"
