import Lean
import Becoming.ScratchLawSortStub
open Lean

def isProj (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    m.getRoot == `Becoming || m == `GenerativeCore
  | none => false

partial def walk (env : Environment) (n : Name) (st : NameSet × NameSet) : NameSet × NameSet :=
  if st.1.contains n then st else
  let st := (st.1.insert n, st.2)
  match env.find? n with
  | none => st
  | some ci =>
    let used := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants | none => #[])
    used.foldl (fun st c => if isProj env c then walk env c st else (st.1, st.2.insert c)) st

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => toString env.header.moduleNames[idx.toNat]!
  | none => "?"

def report (label : String) (mod : Name) (suffix : String) : CoreM Unit := do
  let env ← getEnv
  let hits := env.constants.fold (init := #[]) fun acc n _ =>
    if moduleOf env n == toString mod && (toString n == suffix || (toString n).endsWith ("." ++ suffix))
    then acc.push n else acc
  if hits.isEmpty then IO.println s!"LAW\t{label}\tMISSING\t{mod}\t{suffix}"
  for n in hits do
    let (seen, core) := walk env n ({}, {})
    let seenL := seen.toList.map toString
    let coreL := core.toList.map toString
    IO.println s!"LAW\t{label}\t{n}\tPROJ\t{" ".intercalate seenL}"
    IO.println s!"LAW\t{label}\t{n}\tCORE\t{" ".intercalate coreL}"

#eval report "kept-along-reach" `Becoming.GrammarLaws "«闭之及»"
#eval report "kept-along-reach(process)" `Becoming.Frame "Invariant.reach"
#eval report "greatest-kept-region" `Becoming.Viability "Certificate.kernel"
#eval report "greatest-kept-region(largest)" `Becoming.Viability "kernel_largest"
#eval report "greatest-kept-region(gfp)" `Becoming.Kernel.Modal "gfp_greatest"
#eval report "balance-over-stretch" `Becoming.Prelude "balance_over_stretch_on"
#eval report "balance-over-stretch(le)" `Becoming.Prelude "le_over_stretch"
#eval report "balance-over-stretch(losses)" `Becoming.Amounts "losses_within"
#eval report "descent" `Becoming.Amounts "rests"
#eval report "descent(whole)" `Becoming.Renewal "falls_not_recurring"
#eval report "drawdown-of-a-family" `Becoming.Continuation "family_excess_ends"
#eval report "judge(agree-refutes)" `Becoming.Kernel.Modal "agree_refutes_closed_cert"
#eval report "judge(exact-summary)" `Becoming.Kernel.Modal "exactSummary_iff_fibers"
#eval report "judge(carries-law)" `Becoming.Mechanism "carries_law_iff"
#eval report "judge(lumped)" `Becoming.LumpingCore "goAlike_iff_lumped"
#eval report "alike-off-closure" `Becoming.Testing "alike_within_closed"
#eval report "lock" `Becoming.RuleCapture "locked_stays"
#eval report "firewall" `Becoming.Kernel.Modal "Closed.not_entails"
#eval report "diagonal" `Becoming.Kernel.Diagonal "gap_unsaid"
#eval report "pigeonhole(revisits)" `Becoming.Prelude "revisits_within"
#eval report "pigeonhole(matched)" `Becoming.Prelude "length_le_of_matched"
#eval report "turning-too-late" `Becoming.DeadlineCore "NoReturnAt.recoverable_iff"
#eval report "composition(lax)" `Becoming.MultiScaleViability "lax_kernel_of_certificate"
#eval report "storage(neutral-pair)" `Becoming.Kernel.DissipativeOpen "neutral_pair_invariant"
#eval report "storage(cyclic)" `Becoming.Kernel.DissipativeOpen "cyclic_pair_dissipative_invariant"
#eval report "non-expansion(compose)" `Becoming.Kernel.Enriched "dpi_scale_comp"
#eval report "rank-stabilizes" `Becoming.Kernel.Enriched "BoundedRankChain.stabilizes_within_slack"
