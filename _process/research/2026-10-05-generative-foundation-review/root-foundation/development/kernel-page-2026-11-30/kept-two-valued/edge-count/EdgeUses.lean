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

def consts (ci : ConstantInfo) (withValue : Bool) : Array Name :=
  ci.type.getUsedConstants ++
    (if withValue then (match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants | none => #[]) else #[])

/-- Walk from seeds. `stop`: do not descend below a quoted name. `stmt`: descend a theorem by its type only. -/
partial def walk (env : Environment) (stop stmt : Bool) (n : Name) (seen : NameSet) : NameSet :=
  if seen.contains n then seen else
  let seen := seen.insert n
  if !isProj env n then seen else
  if stop && quoted n then seen else
  match env.find? n with
  | none => seen
  | some ci =>
    let wv := !(stmt && isThm env n)
    (consts ci wv).foldl (fun s c => walk env stop stmt c s) seen

def closure (env : Environment) (stop stmt : Bool) (seeds : Array Name) : NameSet :=
  seeds.foldl (fun s c => walk env stop stmt c s) {}

def gram (env : Environment) (s : NameSet) (laws : Bool) : List String :=
  (s.toList.filter fun n => quoted n && (modOf env n).startsWith "Becoming.Grammar" &&
      (isThm env n == laws)).map toString

def has (s : NameSet) (names : List Name) : List String :=
  (names.filter s.contains).map toString

def flow : List Name := [`Becoming.Flow.Balances, `Becoming.Flow.BalancesOn, `Becoming.Flow.BalancesBetween]

def report (label : String) (mod : Name) (suffix : String) : CoreM Unit := do
  let env ← getEnv
  let hits := env.constants.fold (init := #[]) fun acc n _ =>
    if modOf env n == toString mod && (toString n == suffix || (toString n).endsWith ("." ++ suffix))
    then acc.push n else acc
  if hits.isEmpty then IO.println s!"ROW\t{label}\tMISSING\t{mod}\t{suffix}"
  for n in hits do
    match env.find? n with
    | none => pure ()
    | some ci =>
      let stmtSeeds := ci.type.getUsedConstants
      let allSeeds := consts ci true
      let sStop := closure env true true stmtSeeds
      let aStop := closure env true false allSeeds
      let aThru := closure env false false allSeeds
      let sThru := closure env false true stmtSeeds
      IO.println (s!"ROW\t{label}\t{n}\t{modOf env n}"
        ++ s!"\tSTMT_LAWS={gram env sStop true}\tSTMT_TERMS={gram env sStop false}"
        ++ s!"\tALL_LAWS={gram env aStop true}\tALL_TERMS={gram env aStop false}"
        ++ s!"\tFLOW_STMT={has sThru flow}\tFLOW_ALL={has aThru flow}"
        ++ s!"\tPRELUDE_BAL={has aThru [`Becoming.balance_over_stretch_on]}"
        ++ s!"\tWRITTEN_OUT={has (stmtSeeds.foldl (fun (s : NameSet) c => s.insert c) {}) [`Becoming.Dependence.level, `Becoming.Flow.taken, `Becoming.Flow.given]}"
        ++ s!"\tBRIDGES={has aThru [`Becoming.Kernel.Modal.closed_iff_grammar_closed, `Becoming.Kernel.Modal.closed_closure, `Becoming.Kernel.Modal.box_iff_grammar_held, `Becoming.Kernel.Modal.contextEq_is_grammar_class, `Becoming.Kernel.Modal.gfp_guardBoxOp_iff_within_closure]}"
        ++ s!"\tROOT_THRU={has aThru [`Becoming.«续», `Becoming.«有常», `Becoming.«核», `Becoming.«根», `Becoming.«闭», `Becoming.«所闭», `Becoming.«同行»]}"
        ++ s!"\tKERNEL_CLOSED={has aThru [`Becoming.Kernel.Modal.Closed, `Becoming.Kernel.Modal.Box, `Becoming.Kernel.Modal.Gfp]}")

#eval report "01 kept along reach" `Becoming.GrammarLaws "«闭之及»"
#eval report "01 kept along reach (process)" `Becoming.Frame "Invariant.reach"
#eval report "02 greatest kept region" `Becoming.Viability "Certificate.kernel"
#eval report "02 greatest kept region (largest)" `Becoming.Viability "kernel_largest"
#eval report "02 greatest kept region (kernel gfp)" `Becoming.Kernel.Modal "gfp_greatest"
#eval report "03 balance over a stretch" `Becoming.Prelude "balance_over_stretch_on"
#eval report "03 balance (le)" `Becoming.Prelude "le_over_stretch"
#eval report "03 balance (losses)" `Becoming.Amounts "losses_within"
#eval report "04 descent" `Becoming.Amounts "rests"
#eval report "04 descent (whole numbers)" `Becoming.Renewal "falls_not_recurring"
#eval report "05 drawdown of a family" `Becoming.Continuation "family_excess_ends"
#eval report "06 judge (agree refutes)" `Becoming.Kernel.Modal "agree_refutes_closed_cert"
#eval report "06 judge (exact summary)" `Becoming.Kernel.Modal "exactSummary_iff_fibers"
#eval report "06 judge (carries law)" `Becoming.Mechanism "carries_law_iff"
#eval report "06 judge (lumped)" `Becoming.LumpingCore "goAlike_iff_lumped"
#eval report "07 alike off the closure" `Becoming.Testing "alike_within_closed"
#eval report "08 the lock" `Becoming.RuleCapture "locked_stays"
#eval report "09 firewall" `Becoming.Kernel.Modal "Closed.not_entails"
#eval report "10 diagonal" `Becoming.Kernel.Diagonal "gap_unsaid"
#eval report "11 pigeonhole (revisits)" `Becoming.Prelude "revisits_within"
#eval report "11 pigeonhole (matched)" `Becoming.Prelude "length_le_of_matched"
#eval report "12 turning too late" `Becoming.DeadlineCore "NoReturnAt.recoverable_iff"
#eval report "13 composition (lax)" `Becoming.MultiScaleViability "lax_kernel_of_certificate"
#eval report "K1 box and closure" `Becoming.Kernel.Modal "closed_iff_process_invariant"
#eval report "K1 bridge to the grammar" `Becoming.Kernel.Modal "closed_iff_grammar_closed"
#eval report "K1 closed along closure" `Becoming.Kernel.Modal "closed_closure"
#eval report "K2 certificate iff closed" `Becoming.Kernel.Modal "factorizing_cert_iff_closed"
#eval report "K2 widening separates" `Becoming.Kernel.Modal "widening_refines_separates"
#eval report "K3 independence is closure" `Becoming.Kernel.Modal "paramIndep_iff_closed"
#eval report "K3 firewall (parameter)" `Becoming.Kernel.Modal "ParamIndep.not_entails"
#eval report "K3 entails iff universal" `Becoming.Kernel.Modal "ParamIndep.entails_iff_universal"
#eval report "K4 gfp fixed" `Becoming.Kernel.Modal "gfp_fixed"
#eval report "K4 gfp step viability" `Becoming.Kernel.Modal "gfp_step_viability"
#eval report "K4 gfp within closure" `Becoming.Kernel.Modal "gfp_guardBoxOp_iff_within_closure"
#eval report "K5 storage keeps sublevel" `Becoming.Kernel.DissipativeOpen "neutral_pair_invariant"
#eval report "K5 stretch balance (kernel)" `Becoming.Kernel.DissipativeOpen "nat_stretch_balance"
#eval report "K5 cyclic pair" `Becoming.Kernel.DissipativeOpen "cyclic_pair_dissipative_invariant"
#eval report "K6 non-expansion composes" `Becoming.Kernel.Enriched "dpi_scale_comp"
#eval report "K6 cone certifies gfp" `Becoming.Kernel.Enriched "BoundaryCone.certifies_gfp"
#eval report "K6 lax simulation of traces" `Becoming.Kernel.Enriched "VSimulation.trace_sim"
#eval report "K7 crossed contexts" `Becoming.Kernel.Enriched "total_refutes_crossed_relations"
#eval report "K8 bounded rank stabilizes" `Becoming.Kernel.Enriched "BoundedRankChain.stabilizes"
#eval report "K9 complete gives fixed point" `Becoming.Kernel.Diagonal "fixed_of_complete"
#eval report "K9 unfolding never returns" `Becoming.Kernel.Diagonal "Unfolds.never_returns"
#eval report "K10 pigeonhole (kernel)" `Becoming.Kernel.FiniteCounting "nat_pigeonhole_bounded"
#eval report "K10 stock unheld" `Becoming.Kernel.FiniteCounting "stock_unheld"
#eval report "K10 no two-three collision" `Becoming.Kernel.FiniteCounting "no_two_three_collision"
#eval report "R the root theorem" `Becoming.Grammar "«根»"
