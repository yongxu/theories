#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `ProbabilityClosure` (`FPC2` Probability Minimal Closure).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`).
2. Forbidden-token & import scanner (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`,
   `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`, `run_elab`, `run_cmd`,
   `addDecl`, `addAndCompile`, `macro*`, `elab*`, `syntax`, `notation`, `app_unexpander`,
   `app_delab`, `private`, `lemma`, `class`).
3. Import-only root umbrella check on `ProbabilityClosure.lean`.
4. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-j2`, 0 errors, 0 warnings).
5. Full Lean kernel `Environment` audit (`Lean.collectAxioms`, `env.getModuleIdxFor?`,
   direct + transitive import audit, `isExtern`/`getImplementedBy?`/`isUnsafe`):
   - `ProbabilityClosure.CausalCore` (L1): strictly `0` axioms (`[]`) on every authored declaration
     (allowing Lean 4.30 compiler-generated `.mk.injEq` on `propext`, unreferenced by authored proofs)
     and strict isolation from Mathlib/L2/L3.
   - `ProbabilityClosure.{SequentialDetection,DriftCoupling,CausalSCM}` (L2): at most the 3 standard
     Mathlib axioms (`Classical.choice`, `Quot.sound`, `propext`), zero `QuantumOperatorLayer` imports.
6. Execution of `test_probability_closure_tampers.py` under `-B -O` unless `--skip-tampers` is passed.
7. Supports `--check-only` to validate live sources against `probability-closure-verification.json`
   without mutating `utc`.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
RECEIPT_PATH = HERE / "probability-closure-verification.json"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
ZERO_AXIOMS = frozenset()
COMPILER_L1_AXIOMS = frozenset({"propext"})

MODULES_ORDER = (
    "ProbabilityClosure.CausalCore",
    "ProbabilityClosure.SequentialDetection",
    "ProbabilityClosure.DriftCoupling",
    "ProbabilityClosure.CausalSCM",
    "ProbabilityClosure.CausalDoCalculus",
    "ProbabilityClosure",
)

L1_MODULES = frozenset({"ProbabilityClosure.CausalCore"})
ROOT_MODULE = "ProbabilityClosure"

FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\brun_elab\b",
    r"\brun_cmd\b",
    r"\baddDecl\b",
    r"\baddAndCompile\b",
    r"\bmacro_rules\b",
    r"\bmacro\b",
    r"\belab_rules\b",
    r"\belab\b",
    r"\bsyntax\b",
    r"\bnotation\b",
    r"\bapp_unexpander\b",
    r"\bapp_delab\b",
    r"\bprivate\b",
    r"\blemma\b",
    r"\bclass\b",
)

L1_ALLOWED_IMPORT_ROOTS = frozenset({
    "Becoming",
    "GenerativeCore",
    "Init",
    "InquirySufficiency",
    "RelationalRenewal",
    "Std",
})

L1_FORBIDDEN_IMPORTS = (
    "Mathlib",
    "ObservationalFidelity",
    "ObservationalChannels",
    "ProbabilityCore",
    "FreeEnergyReals",
    "OperationalSpace",
    "ConstructiveSynthesis",
    "QuantumOperatorLayer",
    "UniversalKernel",
)

L2_FORBIDDEN_IMPORTS = (
    "QuantumOperatorLayer",
    "UniversalKernel",
)

INDUCT_COMPILER_SUFFIXES = (
    ".mk.injEq",
    ".injEq",
    ".inj",
    ".noConfusion",
    ".noConfusionType",
    ".casesOn",
    ".recOn",
    ".rec",
    ".ctorIdx",
    ".toCtorIdx",
    ".sizeOf_spec",
    ".below",
    ".brecOn",
    ".binductionOn",
)

DEF_EQ_SUFFIXES = (
    ".eq_1",
    ".eq_2",
    ".eq_3",
    ".eq_4",
    ".eq_5",
    ".eq_6",
    ".eq_7",
    ".eq_8",
    ".eq_def",
)

EXPECTED_THEOREMS: dict[str, frozenset[str]] = {
    "ProbabilityClosure.CausalCore": frozenset({
        "ProbabilityClosure.CausalCore.relSCM_causalSystem_passive_vs_do",
        "ProbabilityClosure.CausalCore.relHelpSparse_obsRealized_iff",
        "ProbabilityClosure.CausalCore.relConfounded_obsRealized_iff",
        "ProbabilityClosure.CausalCore.rel_twins_obsAgree",
        "ProbabilityClosure.CausalCore.relHelpSparse_helps",
        "ProbabilityClosure.CausalCore.relConfounded_not_helps",
        "ProbabilityClosure.CausalCore.rel_confounding_refutes_obs_closed_cert",
        "ProbabilityClosure.CausalCore.relWideAgree_refines_obsAgree",
        "ProbabilityClosure.CausalCore.doHelpsEverywhere_closed_wide",
        "ProbabilityClosure.CausalCore.rel_backdoor_widening_separates",
        "ProbabilityClosure.CausalCore.delayedConfoundStream_prefix_agree",
        "ProbabilityClosure.CausalCore.delayedConfoundStream_not_eternal",
        "ProbabilityClosure.CausalCore.finite_obs_prefix_never_certifies_unconfounded",
        "ProbabilityClosure.CausalCore.prob_closure_firewall2",
        "ProbabilityClosure.CausalCore.causal_identifiability_firewall2_witness",
    }),
    "ProbabilityClosure.SequentialDetection": frozenset({
        "ProbabilityClosure.SequentialDetection.lrProcess_nil",
        "ProbabilityClosure.SequentialDetection.lrProcess_cons",
        "ProbabilityClosure.SequentialDetection.lrProcess_nonneg",
        "ProbabilityClosure.SequentialDetection.lrProcess_isNonnegSupermartingale",
        "ProbabilityClosure.SequentialDetection.treeProb_crossed_eq_one_of_crossed",
        "ProbabilityClosure.SequentialDetection.alarmProb_lrSeqTest_eq_treeProb",
        "ProbabilityClosure.SequentialDetection.lrSeqTest_anytime_typeI_le",
        "ProbabilityClosure.SequentialDetection.treeKL_constAct_eq",
        "ProbabilityClosure.SequentialDetection.pathProb_mul_leafWeight_constAct",
        "ProbabilityClosure.SequentialDetection.leafWeight_constAct_eq_pathProb",
        "ProbabilityClosure.SequentialDetection.pathProb_absCont",
        "ProbabilityClosure.SequentialDetection.stoppedLeaves_eq_singleton_of_stop",
        "ProbabilityClosure.SequentialDetection.maxLogJump_nonneg",
        "ProbabilityClosure.SequentialDetection.log_sub_le_maxLogJump",
        "ProbabilityClosure.SequentialDetection.lrSeqTest_leaf_log_lr_le",
        "ProbabilityClosure.SequentialDetection.lrSeqTest_expectedStop_le",
        "ProbabilityClosure.SequentialDetection.lrSeqTest_expectedStop_le_canonical",
        "ProbabilityClosure.SequentialDetection.lrSeqTest_uncrossed_leaf_length",
        "ProbabilityClosure.SequentialDetection.lrSeqTest_horizon_mul_missProb_le",
        "ProbabilityClosure.SequentialDetection.lrSeqTest_missProb_le",
        "ProbabilityClosure.SequentialDetection.exists_maxActionKL_achiever",
        "ProbabilityClosure.SequentialDetection.wald_chernoff_two_sided_sandwich",
        "ProbabilityClosure.SequentialDetection.constructive_competing_clocks_sufficiency",
        "ProbabilityClosure.SequentialDetection.statIndist_refl",
        "ProbabilityClosure.SequentialDetection.statIndist_symm",
        "ProbabilityClosure.SequentialDetection.statIndist_triangle",
        "ProbabilityClosure.SequentialDetection.statIndist_postprocess",
        "ProbabilityClosure.SequentialDetection.statIndist_prod",
        "ProbabilityClosure.SequentialDetection.abs_weighted_diff_le_tvDist",
        "ProbabilityClosure.SequentialDetection.adaptive_distinguishing_advantage_le",
        "ProbabilityClosure.SequentialDetection.statIndist_query_wall",
    }),
    "ProbabilityClosure.DriftCoupling": frozenset({
        "ProbabilityClosure.DriftCoupling.nonstatTV_step_le",
        "ProbabilityClosure.DriftCoupling.nonstatTV_iter_le",
        "ProbabilityClosure.DriftCoupling.nonstat_tv_certifies_viability_kernel",
        "ProbabilityClosure.DriftCoupling.discrete_to_continuous_exp_sandwich",
        "ProbabilityClosure.DriftCoupling.euler_drift_discrete_bound",
        "ProbabilityClosure.DriftCoupling.euler_drift_continuous_envelope",
        "ProbabilityClosure.DriftCoupling.grid_quantized_drift_tube",
        "ProbabilityClosure.DriftCoupling.tvDist_boolDist",
        "ProbabilityClosure.DriftCoupling.tv_drift_exceeds_contraction_wall",
        "ProbabilityClosure.DriftCoupling.eulerDriftSeq_closed_form",
        "ProbabilityClosure.DriftCoupling.continuous_drift_exceeds_contraction_wall",
    }),
    "ProbabilityClosure.CausalSCM": frozenset({
        "ProbabilityClosure.CausalSCM.obsJoint_apply",
        "ProbabilityClosure.CausalSCM.obsTreat_apply",
        "ProbabilityClosure.CausalSCM.doDist_apply",
        "ProbabilityClosure.CausalSCM.finSCM_causalSystem_recovers_obs_and_do",
        "ProbabilityClosure.CausalSCM.scmHelp_fullOverlap",
        "ProbabilityClosure.CausalSCM.scmHarm_fullOverlap",
        "ProbabilityClosure.CausalSCM.scm_twins_obsJoint_eq",
        "ProbabilityClosure.CausalSCM.scmHelp_doDist_values",
        "ProbabilityClosure.CausalSCM.scmHarm_doDist_values",
        "ProbabilityClosure.CausalSCM.observational_equivalence_opposite_do_wall",
        "ProbabilityClosure.CausalSCM.scm_confounding_refutes_obs_closed_cert",
        "ProbabilityClosure.CausalSCM.obsJointZ_apply",
        "ProbabilityClosure.CausalSCM.obsJointZ_marginal_eq_obsJoint",
        "ProbabilityClosure.CausalSCM.obsZX_apply",
        "ProbabilityClosure.CausalSCM.obsZMarg_apply",
        "ProbabilityClosure.CausalSCM.backdoor_identifies_of_treatment_unconfounded",
        "ProbabilityClosure.CausalSCM.backdoor_identifies_of_outcome_unconfounded",
        "ProbabilityClosure.CausalSCM.unconfounded_doDist_eq_obsCond",
        "ProbabilityClosure.CausalSCM.backdoorWideEquiv_refines_obsEquiv",
        "ProbabilityClosure.CausalSCM.stratumOverlap_id_of_fullOverlap",
        "ProbabilityClosure.CausalSCM.backdoorAdj_congr_obsJointZ",
        "ProbabilityClosure.CausalSCM.overlapPositiveATE_closed_backdoorWide",
        "ProbabilityClosure.CausalSCM.backdoor_widening_separates_scm",
        "ProbabilityClosure.CausalSCM.prob_scm_firewall2",
    }),
    "ProbabilityClosure.CausalDoCalculus": frozenset({
        "ProbabilityClosure.CausalDoCalculus.dag_ancStep_subset",
        "ProbabilityClosure.CausalDoCalculus.dag_ancStep_mono",
        "ProbabilityClosure.CausalDoCalculus.dag_anc_iter_mono",
        "ProbabilityClosure.CausalDoCalculus.dag_subset_anc_iter",
        "ProbabilityClosure.CausalDoCalculus.dag_ancStep_fixpoint",
        "ProbabilityClosure.CausalDoCalculus.dag_subset_anc",
        "ProbabilityClosure.CausalDoCalculus.dag_pa_mem_anc",
        "ProbabilityClosure.CausalDoCalculus.dag_anc_mono",
        "ProbabilityClosure.CausalDoCalculus.dag_anc_min",
        "ProbabilityClosure.CausalDoCalculus.dag_anc_graph_mono",
        "ProbabilityClosure.CausalDoCalculus.dag_anc_union",
        "ProbabilityClosure.CausalDoCalculus.dag_anc_marginal_prod_eq",
        "ProbabilityClosure.CausalDoCalculus.dag_jointOfKer_anc_marginal",
        "ProbabilityClosure.CausalDoCalculus.dag_doKernel_local",
        "ProbabilityClosure.CausalDoCalculus.dag_eventProb_nonneg",
        "ProbabilityClosure.CausalDoCalculus.dag_eventProb_mono",
        "ProbabilityClosure.CausalDoCalculus.dag_mutilateIn_empty",
        "ProbabilityClosure.CausalDoCalculus.dag_jointOfKer_marginal_eq",
        "ProbabilityClosure.CausalDoCalculus.dag_jointOfKer_restrict_dirac",
        "ProbabilityClosure.CausalDoCalculus.dag_doDist_restrict_X",
        "ProbabilityClosure.CausalDoCalculus.dag_activeState_not_mem_C",
        "ProbabilityClosure.CausalDoCalculus.dag_activeState_subgraph",
        "ProbabilityClosure.CausalDoCalculus.dag_dSep_subgraph",
        "ProbabilityClosure.CausalDoCalculus.dag_dSep_mono_right",
        "ProbabilityClosure.CausalDoCalculus.dag_moralStep_subset",
        "ProbabilityClosure.CausalDoCalculus.dag_subset_moralComp",
        "ProbabilityClosure.CausalDoCalculus.dag_moralComp_subset",
        "ProbabilityClosure.CausalDoCalculus.dag_moralComp_fixpoint",
        "ProbabilityClosure.CausalDoCalculus.dag_moralComp_adj_closed",
        "ProbabilityClosure.CausalDoCalculus.dag_activeState_anc_bwd",
        "ProbabilityClosure.CausalDoCalculus.dag_activeState_anc_fwd",
        "ProbabilityClosure.CausalDoCalculus.dag_dSep_implies_moralSep",
        "ProbabilityClosure.CausalDoCalculus.dag_moralPartition_eventProb_sub_eq",
        "ProbabilityClosure.CausalDoCalculus.dag_moralSep_factor",
        "ProbabilityClosure.CausalDoCalculus.dag_dSep_factor",
        "ProbabilityClosure.CausalDoCalculus.dag_moralSep_kernel_mod_factor",
        "ProbabilityClosure.CausalDoCalculus.doCalc_rule1_factor",
        "ProbabilityClosure.CausalDoCalculus.doCalc_rule1_sound",
        "ProbabilityClosure.CausalDoCalculus.doCalc_rule2_factor",
        "ProbabilityClosure.CausalDoCalculus.doCalc_rule2_sound",
        "ProbabilityClosure.CausalDoCalculus.doCalc_rule3_factor",
        "ProbabilityClosure.CausalDoCalculus.doCalc_rule3_sound",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_obs_eq_doEmpty",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_eventProb_empty",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_eventProb_eq_of_eq_on",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_condProb_eq_of_eq_on",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_eventProb_total_partition",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_identifies_doDist",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_bool_sum",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_direct_obs_weight",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_direct_do_weight",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_direct_witness_obs_prob",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_direct_witness_do_prob",
        "ProbabilityClosure.CausalDoCalculus.frontdoor_direct_effect_breaks_formula_wall",
        "ProbabilityClosure.CausalDoCalculus.TopoDAG.topo",
        "ProbabilityClosure.CausalDoCalculus.FinDAGSCM.local_pa",
        "ProbabilityClosure.CausalDoCalculus.MoralPartition.U₁_closed",
        "ProbabilityClosure.CausalDoCalculus.MoralPartition.U₂_closed",
        "ProbabilityClosure.CausalDoCalculus.MoralPartition.disj",
        "ProbabilityClosure.CausalDoCalculus.MoralPartition.union_eq",
        "ProbabilityClosure.CausalDoCalculus.MoralPartition.A_sub",
        "ProbabilityClosure.CausalDoCalculus.MoralPartition.B_sub",
        "ProbabilityClosure.CausalDoCalculus.MoralPartition.base_sub",
    }),
    "ProbabilityClosure": frozenset(),
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module_source_path(mod_name: str) -> Path:
    return HERE / (mod_name.replace(".", "/") + ".lean")


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                out.append("  ")
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                out.append("  ")
                block_depth -= 1
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" \n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                out.append(" ")
                in_string = False
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "/" and nxt == "-":
                out.append("  ")
                block_depth = 1
                i += 2
            elif ch == '"':
                out.append(" ")
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    require(block_depth == 0, "Unclosed block comment in Lean source")
    require(not in_string, "Unclosed string in Lean source")
    return "".join(out)


def scan_source(path: Path, forbidden_imports: tuple[str, ...], *, import_only: bool = False) -> None:
    text = path.read_text(encoding="utf-8")
    require("/Users/" not in text, f"Hardcoded user path in {path.name}")
    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} found in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )
    if import_only:
        nonempty = [ln.strip() for ln in code.splitlines() if ln.strip()]
        require(
            bool(nonempty) and all(ln.startswith("import ProbabilityClosure.") for ln in nonempty),
            f"Root umbrella {path.name} must contain only `import ProbabilityClosure.*` lines",
        )


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    threads = env.setdefault("LEAN_NUM_THREADS", "1")
    jobs = threads if threads.isdigit() and int(threads) >= 1 else "1"
    lean_bin = os.environ.get("LEAN") or (str(mc.DEFAULT_LEAN) if mc.DEFAULT_LEAN.is_file() else "lean")
    common_olean = mc.resolve_common_lean_root() / ".lake" / "build" / "lib" / "lean"
    mpaths = mc.mathlib_path(mc.DEFAULT_MATHLIB_REVISION, TOOLCHAIN)
    lp_parts = ([str(extra_lean_path)] if extra_lean_path is not None else []) + [
        str(common_olean),
        *(str(p) for p in mpaths),
    ]
    env["LEAN_PATH"] = ":".join(lp_parts)
    return subprocess.run(
        [lean_bin, f"-j{jobs}", *args],
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


COMPILER_AUX_THEOREM_RE = re.compile(
    r"\.(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|match_\d+(?:_\d+)*"
    r"|eq_\d+|eq_def|_aux_\d+|congr_simp|_sparseCasesOn_\d+(?:\.else_eq)?)$"
)


def is_compiler_helper(
    name: str,
    kind: str,
    has_decl_range: bool,
    parent_is_induct: bool,
    parent_is_def: bool,
) -> bool:
    if has_decl_range:
        return False
    if kind in ("ctor", "recursor"):
        return True
    if parent_is_induct and name.endswith(INDUCT_COMPILER_SUFFIXES):
        return True
    if kind == "theorem" and parent_is_def and name.endswith(DEF_EQ_SUFFIXES):
        return True
    if kind == "theorem" and COMPILER_AUX_THEOREM_RE.search(name):
        return True
    return False


def audit_module_in_build_dir(
    build_dir: Path,
    source_path: Path,
    mod_name: str,
    *,
    is_l1: bool,
    is_root: bool,
    expected_theorems: frozenset[str],
) -> dict:
    olean_path = build_dir / (mod_name.replace(".", "/") + ".olean")
    olean_path.parent.mkdir(parents=True, exist_ok=True)

    comp = run_lean_cmd(
        ["-R", str(HERE), "-o", str(olean_path), str(source_path)],
        extra_lean_path=build_dir,
    )
    require(
        comp.returncode == 0,
        f"Compile failed for {mod_name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
    )
    require(
        "warning:" not in (comp.stdout + comp.stderr).lower(),
        f"Unexpected Lean warning in {mod_name}:\n{comp.stdout}\n{comp.stderr}",
    )

    safe_tag = mod_name.replace(".", "_")
    audit_driver = build_dir / f"_audit_{safe_tag}.lean"
    audit_driver.write_text(
        f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Structure
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod_name} | throwError "missing module {mod_name}"
  if h : idx.toNat < env.header.moduleData.size then
    for imp in (env.header.moduleData[idx.toNat]'h).imports do
      IO.println s!"AUDIT_IMPORT\\t{{imp.module}}"
  let mut nameToIdx : Lean.NameMap Nat := {{}}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  let mut visited : Array Bool := Array.replicate env.header.moduleNames.size false
  let mut queue : List Nat := [idx.toNat]
  visited := visited.set! idx.toNat true
  while !queue.isEmpty do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      if hcur : cur < env.header.moduleData.size then
        for imp in (env.header.moduleData[cur]'hcur).imports do
          if let some ni := nameToIdx.find? imp.module then
            if hni : ni < visited.size then
              if !visited[ni]'hni then
                visited := visited.set! ni true
                IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
                queue := ni :: queue
          else
            IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
  if hmod : idx.toNat < env.header.moduleData.size then
    for name in (env.header.moduleData[idx.toNat]'hmod).constNames do
      if let some cinfo := env.find? name then
        if env.getModuleIdxFor? name == some idx then
          let axs ← liftCoreM <| Lean.collectAxioms name
          let dr ← liftCoreM <| findDeclarationRangesCore? name
          let parent := name.getPrefix
          let parentUser := Lean.privateToUserName parent
          let sameModule := fun n => env.getModuleIdxFor? n == some idx
          let parentIsInduct := sameModule parent && (match env.find? parent with
            | some (.inductInfo _) => true
            | some (.ctorInfo c) => c.induct == parent.getPrefix && sameModule c.induct
            | _ => false)
          let isDefInMod := fun n => sameModule n && (match env.find? n with
            | some (.defnInfo _) => true
            | _ => false)
          let parentIsDef := isDefInMod parent || isDefInMod parentUser
          let isExt := Lean.isExtern env name
          let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
          let isUns := cinfo.isUnsafe
          let axStr := String.intercalate "," (axs.toList.map Name.toString)
          let kind := match cinfo with
            | .thmInfo _ => "theorem"
            | .defnInfo _ => "def"
            | .inductInfo _ => "inductive"
            | .ctorInfo _ => "ctor"
            | .recInfo _ => "recursor"
            | .axiomInfo _ => "axiom"
            | .opaqueInfo _ => "opaque"
            | .quotInfo _ => "quot"
          IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInduct}}\\t{{parentIsDef}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
""",
        encoding="utf-8",
    )

    proc = run_lean_cmd(["-R", str(build_dir), str(audit_driver)], extra_lean_path=build_dir)
    require(
        proc.returncode == 0,
        f"Lean env audit failed on {mod_name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    require(
        "warning:" not in (proc.stdout + proc.stderr).lower(),
        f"Unexpected Lean warning in audit of {mod_name}:\n{proc.stdout}\n{proc.stderr}",
    )

    forbidden_imports = L1_FORBIDDEN_IMPORTS if is_l1 else L2_FORBIDDEN_IMPORTS
    allowed_authored = ZERO_AXIOMS if is_l1 else STANDARD_AXIOMS
    allowed_compiler = COMPILER_L1_AXIOMS if is_l1 else STANDARD_AXIOMS

    direct_imports: list[str] = []
    trans_imports: list[str] = []
    authored_theorems: dict[str, list[str]] = {}
    authored_defs: dict[str, list[str]] = {}
    compiler_helpers: dict[str, list[str]] = {}
    total_env_constants = 0

    for line in proc.stdout.splitlines():
        if line.startswith(("AUDIT_IMPORT\t", "AUDIT_TRANS_IMPORT\t")):
            tag, imp = line.split("\t", 1)
            imp = imp.strip()
            if tag == "AUDIT_IMPORT":
                direct_imports.append(imp)
            else:
                trans_imports.append(imp)
            if is_l1:
                root = imp.split(".", 1)[0]
                require(
                    root in L1_ALLOWED_IMPORT_ROOTS,
                    f"Disallowed L1 import root {root!r} ({imp!r}) in {mod_name}",
                )
            for bad in forbidden_imports:
                require(
                    not (imp == bad or imp.startswith(bad + ".")),
                    f"Kernel-reported forbidden import {imp!r} in {mod_name}",
                )
            continue
        if not line.startswith("AUDIT_CONST\t"):
            continue
        parts = line.split("\t")
        require(len(parts) == 10, f"Malformed AUDIT_CONST line: {line!r}")
        _, kind, name, has_dr_s, p_ind_s, p_def_s, is_ext_s, is_impl_s, is_uns_s, ax_str = parts
        total_env_constants += 1
        has_dr = has_dr_s == "true"
        parent_is_induct = p_ind_s == "true"
        parent_is_def = p_def_s == "true"
        require(is_ext_s != "true", f"Forbidden @[extern] constant {name} in {mod_name}")
        require(is_impl_s != "true", f"Forbidden @[implemented_by] constant {name} in {mod_name}")
        require(is_uns_s != "true", f"Forbidden unsafe constant {name} in {mod_name}")
        require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {mod_name}")
        axs = sorted([a for a in ax_str.split(",") if a])

        if is_compiler_helper(name, kind, has_dr, parent_is_induct, parent_is_def):
            require(
                set(axs).issubset(allowed_compiler),
                f"Disallowed axioms {axs} on compiler helper {name} in {mod_name}",
            )
            compiler_helpers[name] = axs
        elif kind == "theorem":
            require(has_dr, f"Range-free unexpected theorem {name} in {mod_name}")
            require(
                set(axs).issubset(allowed_authored),
                f"Disallowed axioms {axs} on authored theorem {name} in {mod_name} (allowed: {sorted(allowed_authored)})",
            )
            authored_theorems[name] = axs
        else:
            require(
                set(axs).issubset(allowed_authored),
                f"Disallowed axioms {axs} on declaration {name} ({kind}) in {mod_name}",
            )
            authored_defs[name] = axs

    if is_root:
        require(
            total_env_constants == 0,
            f"Root umbrella {mod_name} must register 0 environment constants, got {total_env_constants}",
        )
    else:
        missing = sorted(expected_theorems - set(authored_theorems.keys()))
        extra = sorted(set(authored_theorems.keys()) - expected_theorems)
        require(not missing, f"Missing expected theorems in {mod_name}: {missing}")
        require(not extra, f"Unexpected extra theorems in {mod_name}: {extra}")

    return {
        "layer": "L1-zero-axiom" if is_l1 else ("root-umbrella" if is_root else "L2-mathlib-std3"),
        "source_path": str(source_path.relative_to(LEAN_ROOT)),
        "source_sha256": sha256_file(source_path),
        "direct_imports": sorted(direct_imports),
        "transitive_import_count": len(set(trans_imports)),
        "authored_theorem_count": len(authored_theorems),
        "authored_def_count": len(authored_defs),
        "compiler_helper_count": len(compiler_helpers),
        "total_env_constants": total_env_constants,
        "authored_axioms_union": sorted({a for ax in (*authored_theorems.values(), *authored_defs.values()) for a in ax}),
        "authored_theorems": dict(sorted(authored_theorems.items())),
    }


def verify_all(*, check_only: bool = False, skip_tampers: bool = False) -> dict:
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}

    for mod in MODULES_ORDER:
        sp = module_source_path(mod)
        require(sp.is_file(), f"Missing Lean module file: {sp}")
        is_l1 = mod in L1_MODULES
        is_root = mod == ROOT_MODULE
        scan_source(
            sp,
            L1_FORBIDDEN_IMPORTS if is_l1 else L2_FORBIDDEN_IMPORTS,
            import_only=is_root,
        )
        rel = str(sp.relative_to(LEAN_ROOT))
        source_paths[mod] = rel
        source_sha256[mod] = sha256_file(sp)

    modules_report: dict[str, dict] = {}
    with tempfile.TemporaryDirectory(prefix="_fpc2_olean_") as td:
        build_dir = Path(td)
        for mod in MODULES_ORDER:
            sp = module_source_path(mod)
            modules_report[mod] = audit_module_in_build_dir(
                build_dir,
                sp,
                mod,
                is_l1=(mod in L1_MODULES),
                is_root=(mod == ROOT_MODULE),
                expected_theorems=EXPECTED_THEOREMS[mod],
            )

        if not skip_tampers:
            tamper_script = HERE / "test_probability_closure_tampers.py"
            require(tamper_script.is_file(), f"Missing tamper suite: {tamper_script}")
            tamper_env = {**os.environ, "BECOMING_OLEAN_ROOT": str(build_dir)}
            tp = subprocess.run(
                [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
                cwd=str(HERE),
                env=tamper_env,
                capture_output=True,
                text=True,
                check=False,
            )
            require(
                tp.returncode == 0,
                f"Tamper suite failed:\nSTDOUT:\n{tp.stdout}\nSTDERR:\n{tp.stderr}",
            )

    total_theorems = sum(m["authored_theorem_count"] for m in modules_report.values())
    total_defs = sum(m["authored_def_count"] for m in modules_report.values())
    total_env = sum(m["total_env_constants"] for m in modules_report.values())

    receipt = {
        "package": "ProbabilityClosure",
        "track": "FPC2",
        "status": "passed",
        "scope": (
            "FPC2 Probability Minimal Closure (ProbabilityClosure, L1 0-axiom CausalCore + "
            "L2 Mathlib SequentialDetection, DriftCoupling, CausalSCM): proves relational SCM "
            "do-intervention vs. passive observation separation, sequential detection & drift-coupling "
            "bounds. Limitations: finite/discrete probability spaces and stated Markov/bounded-drift "
            "premises only; empirical correspondence (Rule 2) and normative selection remain outside Lean."
        ),
        "toolchain": TOOLCHAIN,
        "python_optimize": not __debug__,
        "tampers_checked": not skip_tampers,
        "tamper_count": 9 if not skip_tampers else 0,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "summary": {
            "module_count": len(MODULES_ORDER),
            "l1_zero_axiom_theorems": modules_report["ProbabilityClosure.CausalCore"]["authored_theorem_count"],
            "l2_mathlib_theorems": total_theorems - modules_report["ProbabilityClosure.CausalCore"]["authored_theorem_count"],
            "total_authored_theorems": total_theorems,
            "total_authored_defs_and_types": total_defs,
            "total_env_constants": total_env,
        },
        "modules": modules_report,
    }

    if check_only:
        require(RECEIPT_PATH.is_file(), f"Missing receipt for --check-only: {RECEIPT_PATH}")
        existing = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
        require(existing.get("status") == "passed", "Existing receipt status is not 'passed'")
        require(existing.get("toolchain") == TOOLCHAIN, "Existing receipt toolchain mismatch")
        require(existing.get("source_sha256") == source_sha256, "Live source SHA-256 differs from committed receipt")
        require(existing.get("summary") == receipt["summary"], "Live theorem/decl summary differs from committed receipt")
        return existing

    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify FPC2 ProbabilityClosure Lean 4 package.")
    parser.add_argument("--check-only", action="store_true", help="Validate live sources against committed receipt.")
    parser.add_argument("--with-tampers", action="store_true", help="Run tamper suite (default unless --skip-tampers).")
    parser.add_argument("--skip-tampers", action="store_true", help="Skip running the tamper test suite.")
    args = parser.parse_args()
    skip_tampers = bool(args.skip_tampers and not args.with_tampers)

    receipt = verify_all(check_only=args.check_only, skip_tampers=skip_tampers)
    s = receipt["summary"]
    print(
        f"ProbabilityClosure CHECK PASSED: {s['module_count']} modules, "
        f"{s['total_authored_theorems']} authored theorems "
        f"({s['l1_zero_axiom_theorems']} L1 0-axiom + {s['l2_mathlib_theorems']} L2 Std-3), "
        f"{s['total_authored_defs_and_types']} defs/types, "
        f"{s['total_env_constants']} env constants, python_optimize={receipt['python_optimize']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
