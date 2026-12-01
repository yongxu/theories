import Lean
import Becoming.ScratchEdgeStub
open Lean

def modOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => toString env.header.moduleNames[idx.toNat]!
  | none => "?"
def isProj (env : Environment) (n : Name) : Bool :=
  let m := modOf env n
  m.startsWith "Becoming" || m == "GenerativeCore"

def auxLast : List String := ["rec","recOn","casesOn","brecOn","binductionOn","below","noConfusion",
  "noConfusionType","inj","injEq","sizeOf_spec","ctorIdx","toCtorIdx","eq_def","ndrec","ndrecOn"]
def isAux (n : Name) : Bool :=
  n.isInternal || (match n with
    | .str _ s => auxLast.contains s || s.startsWith "match_" || s.startsWith "proof_" ||
        s.startsWith "_proof_" || s.startsWith "eq_" || s.startsWith "_sizeOf" || s.startsWith "_"
    | _ => false)

def quoted (n : Name) : Bool := (toString n).contains '«' && !isAux n
def isThm (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.thmInfo _) => true
  | _ => false
partial def walkThru (env : Environment) (n : Name) (seen : NameSet) : NameSet :=
  if seen.contains n then seen else
  let seen := seen.insert n
  if !isProj env n then seen else
  match env.find? n with
  | none => seen
  | some ci =>
    let used := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants | none => #[])
    used.foldl (fun s c => walkThru env c s) seen

def bridges : List Name := [`Becoming.Kernel.Modal.closed_iff_grammar_closed, `Becoming.Kernel.Modal.closed_closure,
  `Becoming.Kernel.Modal.box_iff_grammar_held, `Becoming.Kernel.Modal.contextEq_is_grammar_class,
  `Becoming.Kernel.Modal.gfp_guardBoxOp_iff_within_closure]

partial def walk (env : Environment) (n : Name) (seen : NameSet) : NameSet :=
  if seen.contains n then seen else
  let seen := seen.insert n
  if !isProj env n then seen else
  if quoted n then seen else
  match env.find? n with
  | none => seen
  | some ci =>
    let used := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants | none => #[])
    used.foldl (fun s c => walk env c s) seen

def run : CoreM Unit := do
  let env ← getEnv
  let thms := env.constants.fold (init := #[]) fun acc n ci =>
    if (modOf env n).startsWith "Becoming.Kernel." && (match ci with | .thmInfo _ => true | _ => false)
      && !isAux n && !(env.isProjectionFn n) then acc.push n else acc
  for n in thms do
    match env.find? n with
    | none => pure ()
    | some ci =>
      let seeds := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstants | none => #[])
      let s := seeds.foldl (fun s c => walk env c s) {}
      let g := s.toList.filter fun m => quoted m && (modOf env m).startsWith "Becoming.Grammar"
      let laws := (g.filter (isThm env)).map toString
      let terms := (g.filter (fun m => !isThm env m)).map toString
      let kern := (s.toList.filter fun m => (modOf env m).startsWith "Becoming.Kernel." && isThm env m && m != n).length
      let t := seeds.foldl (fun s c => walkThru env c s) {}
      let br := (bridges.filter fun b => t.contains b && b != n).map toString
      IO.println s!"K\t{modOf env n}\t{n}\tLAWS={laws}\tTERMS={terms}\tBRIDGES={br}\tKERNEL_THMS_USED={kern}"

#eval run
