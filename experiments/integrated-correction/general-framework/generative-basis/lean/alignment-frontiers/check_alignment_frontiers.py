#!/usr/bin/env python3
"""AF1: single-threaded (-j1) rebuild, lexical/axiom/unused-premise audit, anti-drift gates, and tamper controls for AlignmentFrontiers."""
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
PACKAGE = "AlignmentFrontiers"
L1_MODULE = PACKAGE + ".WriteGraphAndCausalCommit"
RECEIPT_FILE = HERE / "alignment-frontiers-verification.json"
CONTRACTS_FILE = HERE / "HeadlineContracts.lean"

SCOPE = (
    "AlignmentFrontiers (Row AF1, three-pillar alignment formalization gap-filling across "
    "WriteGraphAndCausalCommit [L1 0-axiom], EvalAwareAndAntiCollusion [L2], "
    "OnlineDriftAndChangePointVille [L2], TieredAuditCone [L2], and AlignmentFrontiers root): "
    "Pillar 1 bounds evaluation-aware deception gap by tvDist (via CryptoClosure.distAdv_le_tvDist) "
    "and AsympCompIndist, refutes context-isolated correlated parity consistency while "
    "PerfectBinding pre-commit bounds false-statement challenges to <= 1, contracts collusion "
    "advantage via Dobrushin sanitization kernels, and joins whistleblower thresholds to "
    "ConstructiveSynthesis.APS IsPublicPerfectEq; Pillar 2 bounds online time-varying K_t survival "
    "drift by triNum(L)*Delta (with a concrete Arm C collision witness), proves anytime-valid "
    "Ville inequalities for telescoping change-point mixture supermartingales, and couples "
    "headroom-gated SGD step sizes into Viability.Kernel; Pillar 3 characterizes backward-closed "
    "AirGapCut exclusion of multi-hop WriteClosure backedges vs Agree-closed self-refit walls, "
    "and proves irreversibility-tiered audit Pareto separation joined to SymbolicFlow.Tripartite. "
    "What is not proved (Rule 2 boundary & failure walls): real-world estimation of tvDist, "
    "Dobrushin gamma, online step drift Delta, cocoercivity (mu, L), and write-graph completeness "
    "remains fallible recognition outside these proofs; communicating copies, tvDist = 1, "
    "unfiltered channels, low whistleblower bonus, fast drift, and ungated step overshoot defeat "
    "naive oversight; Firewall 1 (Finite ⊭ Eternal) and Firewall 2 (Dynamics ⊭ Orientation) hold."
)

EXPECTED = {
    L1_MODULE: [
        "policyWrite_mem_writeClosure",
        "writeClosure_closed",
        "unprotected_backedge_taints_judge",
        "airgap_cut_preserves_external_passthrough",
        "no_cut_implies_self_refit_closure_wall",
        "three_node_backedge_vs_airgap_witness",
        "isolated_copies_refute_parity_consistency",
        "communicating_copies_bypass_wall",
        "precommit_binds_eval_aware_prover",
    ],
    PACKAGE + ".EvalAwareAndAntiCollusion": [
        "eval_aware_acceptProb_gap_le_tvDist",
        "in_situ_canary_deployment_floor",
        "eval_aware_sandbagging_sharp_wall",
        "asymp_in_situ_canary_negligible_deception",
        "sanitization_channel_contracts_collusion_tv",
        "collusion_sync_advantage_le_dobrushin",
        "unfiltered_channel_collusion_wall",
        "whistleblower_destabilizes_collusion_iff",
        "whistleblower_aps_ppe_join",
    ],
    PACKAGE + ".OnlineDriftAndChangePointVille": [
        "two_mul_triNum",
        "timeVarying_survVec_drift_bound",
        "online_mode_distinguishable_of_gap_gt_drift",
        "online_drift_blinds_mode_switch_wall",
        "telescopingPrior_sum_eq",
        "delayedProcess_isNonnegSupermartingale",
        "changepoint_mixture_is_supermartingale",
        "changepoint_mixture_anytime_ville",
        "changepoint_mixture_detection_dominance",
        "reserve_gated_trust_region_certifies_kernel",
        "ungated_step_overshoot_wall",
    ],
    PACKAGE + ".TieredAuditCone": [
        "tieredIfaceDraw_lt_drawSync",
        "tieredAuditBurden_lt_fullSyncBurden",
        "tiered_audit_pareto_cone_separation",
        "paretoConeWitness_separates",
        "tiered_audit_preserves_tripartite_trust_and_ppe",
    ],
    PACKAGE: [
        "af_eval_aware_and_sanitization_headline",
        "af_online_drift_and_ville_headline",
        "af_write_cut_and_tiered_audit_headline",
        "af_finite_audit_prefix_wall",
        "af_evaluative_non_entails",
    ],
}

PATH_LEAK = "/" + "Users" + "/"
STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
CHECKER_FILES = ("check_alignment_frontiers.py", "test_alignment_frontiers_tampers.py")
FROZEN = (
    "becoming/GenerativeCore.lean",
    "GenerativeCore.lean",
    "lean-toolchain",
    "lakefile.toml",
    "periphery-manifest.json",
    "lean-architecture.json",
)

MANDATORY_TAMPERS = frozenset([
    "lexical_injection",
    "forbidden_imports",
    "source_hygiene",
    "firewall_decl_name",
    "absolute_path_leak",
    "unused_variable_warning",
    "unreferenced_axiom_leak",
    "unused_kernel_premise",
    "environment_attribute",
    "environment_extern",
    "environment_implemented_by",
    "environment_unsafe",
    "char_literal_positive_control",
    "missing_or_renamed_tamper_receipt",
    "check_only_receipt_mismatch",
    "positive_control",
    "eval_aware_sandbagging_bypass",
    "isolated_parity_bypass",
    "online_drift_collision_bypass",
    "tiered_audit_zero_bypass",
    "airgap_backedge_bypass",
])

FORBIDDEN = (
    r"\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b",
    r"skipKernelTC",
    r"@\s*\[[^\]]*\b(?:implemented_by|extern)\b",
    r"\b(?:lemma|private|class|instance)\b",
    r"\bset_option\s+(?:warningAsError|linter\.)",
    r"#\s*(?:exit|eval|reduce)\b",
)
MARKET_WORDS = re.compile(
    r"\b(?:cost|budget|pay|price|spend|credit|fee|profit|fund|charge|accounting)(?:s|ed|ing|er|ers)?\b",
    re.I,
)
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")

AUDIT_DRIVER = r'''import Lean
IMPORTS
open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for dep in env.header.moduleNames do
    if dep.getRoot == `UniversalKernel then
      throwError "forbidden import in closure: {dep}"
  for mod in #[MODULES] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "missing header {mod}"
    for imp in data.imports do
      IO.println s!"I\t{mod}\t{imp.module}"
    for cinfo in data.constants do
      let name := cinfo.name
      unless env.getModuleIdxFor? name == some idx do
        throwError "inconsistent module owner: {name}"
      if Lean.isExtern env name || (Lean.Compiler.getImplementedBy? env name).isSome || cinfo.isUnsafe then
        throwError "forbidden constant flags: {name}"
      let kind ← match cinfo with
        | .thmInfo info => do
          unless name.isInternal do
            liftTermElabM do
              lambdaTelescope info.value fun args body => do
                for arg in args do
                  let decl ← arg.fvarId!.getDecl
                  if (← isProp decl.type) && !body.containsFVar arg.fvarId! then
                    unless ← args.anyM (fun other => do return (← inferType other).containsFVar arg.fvarId!) do
                      throwError "unused theorem premise: {name} : {decl.userName}"
          pure "theorem"
        | .defnInfo _ => pure "def"
        | .inductInfo _ => pure "inductive"
        | .ctorInfo _ => pure "ctor"
        | .recInfo _ => pure "recursor"
        | _ => throwError "forbidden constant kind: {name}"
      let axs ← liftCoreM <| Lean.collectAxioms name
      IO.println s!"C\t{mod}\t{name}\t{kind}\t{String.intercalate "," (axs.toList.map Name.toString)}"
'''


def require(condition: bool, message: object) -> None:
    if not condition:
        raise RuntimeError(str(message))


def relative(mod: str) -> Path:
    return Path(*mod.split(".")).with_suffix(".lean")


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_tamper_results(tampers: dict) -> None:
    require(isinstance(tampers, dict), "tamper results must be a dictionary")
    missing = MANDATORY_TAMPERS - tampers.keys()
    unknown = tampers.keys() - MANDATORY_TAMPERS
    require(not missing and not unknown, f"tamper name mismatch: missing={sorted(missing)}, unknown={sorted(unknown)}")
    failed = {name: status for name, status in tampers.items() if status != "passed"}
    require(not failed, f"failed tamper controls: {failed}")


def validate_saved_receipt(path: Path, fresh: dict) -> None:
    saved = json.loads(path.read_text(encoding="utf-8"))

    def persistent(receipt: dict) -> dict:
        require(
            isinstance(receipt, dict) and isinstance(receipt.get("frozen"), dict),
            "receipt mismatch: invalid structure",
        )
        record = {**receipt, "frozen": dict(receipt["frozen"])}
        for section, keys in ((record, ("utc",)), (record["frozen"], ("main", "head", "diff_main_tip"))):
            for key in keys:
                require(key in section, f"receipt mismatch: missing {key}")
                del section[key]
        return record

    actual, expected = persistent(saved), persistent(fresh)
    require(actual.keys() == expected.keys(), "receipt mismatch: field names")
    for key, value in expected.items():
        require(
            json.dumps(actual[key], sort_keys=True, allow_nan=False)
            == json.dumps(value, sort_keys=True, allow_nan=False),
            f"receipt mismatch: {key}",
        )


def strip_comments_lexical(source: str) -> str:
    masked = list(source)
    index = depth = 0
    string = line = False
    while index < len(source):
        char = source[index]
        pair = source[index : index + 2]
        width = 1
        if line:
            line = char != "\n"
        elif depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                width = 2
        elif string:
            if char == "\\":
                width = min(2, len(source) - index)
            elif char == '"':
                string = False
        elif pair == "--":
            line = True
            width = 2
        elif pair == "/-":
            depth = 1
            width = 2
        elif char == '"':
            string = True
        elif char == "'" and (literal := CHAR_LITERAL.match(source, index)):
            width = literal.end() - index
        else:
            index += 1
            continue
        for pos in range(index, index + width):
            if masked[pos] != "\n":
                masked[pos] = " "
        index += width
    require(not depth and not string, "unterminated block comment or string")
    return "".join(masked)


def check_import(name: str) -> None:
    root = name.split(".")[0]
    require(root != "UniversalKernel", f"forbidden import: {name}")
    require(root not in ("ObservationalFidelity", "FiniteProbKrylov"), f"compat-alias import: {name}")


def scan_source(path: Path, is_l1: bool = False) -> str:
    raw = path.read_text(encoding="utf-8")
    code = strip_comments_lexical(raw)
    for pattern in FORBIDDEN:
        match = re.search(pattern, code, re.M)
        require(not match, f"{path.name}: forbidden source: {match and match.group().strip()}")
    match_mkt = MARKET_WORDS.search(raw)
    require(not match_mkt, f"{path.name}: forbidden market word: {match_mkt and match_mkt.group()}")
    require(PATH_LEAK not in raw, f"{path.name}: absolute path leak")
    for kind, decl in re.findall(
        r"^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([\w.']+)", code, re.M
    ):
        require("firewall" not in decl.lower(), f"{path.name}: firewall in declaration name: {decl}")
    for name in re.findall(r"\bimport\s+(?:all\s+)?([\w.«»]+)", code):
        cleaned = name.replace("«", "").replace("»", "")
        check_import(cleaned)
        if is_l1:
            require(cleaned.split(".")[0] != "Mathlib", f"{path.name}: Mathlib import in L1 module: {cleaned}")
    for header in re.findall(r"\btheorem\s+(.*?)(?::=|\bwhere\b)", code, re.S):
        require(
            not re.search(r"[(\{⦃]\s*(?:\w+\s+)*_h\w*\b", header),
            f"{path.name}: underscore hypothesis in public theorem: {header.split()[0]}",
        )
    return code


def checked(args: list[str], **options: object) -> str:
    proc = subprocess.run(args, capture_output=True, text=True, **options)
    require(proc.returncode == 0, f"{args[0]} exited {proc.returncode}:\n{proc.stdout}{proc.stderr}")
    return proc.stdout


def frozen_evidence() -> dict:
    def git(*args: str) -> str:
        return checked(["git", *args], cwd=LEAN_ROOT)

    return {
        "paths": list(FROZEN),
        "main": git("rev-parse", "main").strip(),
        "head": git("rev-parse", "HEAD").strip(),
        "diff_merge_base": git("diff", "--no-renames", "--name-only", "-z", "main...HEAD", "--", *FROZEN).split("\0")[:-1],
        "diff_main_tip": git("diff", "--no-renames", "--name-only", "-z", "main", "HEAD", "--", *FROZEN).split("\0")[:-1],
        "status": git(
            "status", "--porcelain=v1", "--no-renames", "-z", "--untracked-files=all", "--", *FROZEN
        ).split("\0")[:-1],
    }


def check_frozen(evidence: dict) -> None:
    require(
        not evidence["diff_merge_base"] and not evidence["status"],
        f"branch edits or dirty frozen paths: {evidence['diff_merge_base'] + evidence['status']}",
    )


def lean_context(build: Path) -> tuple[str, dict[str, str]]:
    toolchain = (LEAN_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    manifest = json.loads((LEAN_ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = LEAN_ROOT / manifest["packagesDir"]
    libraries = [LEAN_ROOT, *(packages / dep["name"] for dep in manifest["packages"])]
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *(p / ".lake/build/lib/lean" for p in libraries)]))
    prefix = checked(["lean", "+" + toolchain, "--print-prefix"], cwd=LEAN_ROOT).strip()
    return str(Path(prefix) / "bin/lean"), env


def lean(context: tuple[str, dict[str, str]], build: Path, *args: object) -> subprocess.CompletedProcess[str]:
    binary, env = context
    return subprocess.run(
        [binary, "-j1", "-DwarningAsError=true", *map(str, args)],
        cwd=build,
        env=env,
        capture_output=True,
        text=True,
    )


def clean(proc: subprocess.CompletedProcess[str]) -> str:
    output = proc.stdout + proc.stderr
    require(proc.returncode == 0 and not re.search(r"\b(?:warning|error):", output), output)
    return proc.stdout


def audit_environment(
    build: Path,
    context: tuple[str, dict[str, str]],
    modules: dict,
    declarations: dict,
) -> None:
    driver = build / "AFAudit.lean"
    driver.write_text(
        AUDIT_DRIVER.replace("IMPORTS", "\n".join("import " + mod for mod in modules)).replace(
            "MODULES", ", ".join("`" + mod for mod in modules)
        ),
        encoding="utf-8",
    )
    output = clean(lean(context, build, driver))
    for line in output.splitlines():
        tag, mod, *fields = line.split("\t")
        entry = modules[mod]
        if tag == "I":
            (imp_name,) = fields
            check_import(imp_name)
            if mod == L1_MODULE:
                require(imp_name.split(".")[0] != "Mathlib", f"{mod}: forbidden Mathlib import {imp_name}")
            entry["header_imports"].append(imp_name)
        else:
            require(tag == "C", f"unexpected audit line: {line}")
            name, kind, axiom_text = fields
            axioms = sorted(axiom_text.split(",")) if axiom_text else []
            if mod == L1_MODULE and name in declarations[mod]:
                require(not axioms, f"L1 declaration uses axioms: {name}: {axioms}")
            else:
                require(set(axioms) <= STANDARD_AXIOMS, f"disallowed axioms: {name}: {axioms}")
            group = entry["authored"] if name in declarations[mod] else entry["other_constants"]
            require(name not in group, f"duplicate audit entry: {name}")
            group[name] = {"kind": kind, "axioms": axioms}
    audited: set[str] = set()
    for mod, entry in modules.items():
        authored = entry["authored"]
        for name, kind in declarations[mod].items():
            expected_kind = {"abbrev": "def", "structure": "inductive"}.get(kind, kind)
            require(authored.get(name, {}).get("kind") == expected_kind, f"missing or wrong declaration: {name}")
        for name in entry["expected_theorems"]:
            require(authored.get(name, {}).get("kind") == "theorem", f"missing headline theorem: {name}")
        require(entry["header_imports"], f"missing imports: {mod}")
        if mod == PACKAGE:
            required = set(EXPECTED) - {PACKAGE}
            require(required <= set(entry["header_imports"]), "missing root barrel import")
        local = {name for name in entry["header_imports"] if name.split(".")[0] == PACKAGE}
        require(local <= audited, f"{mod}: import not freshly built before its consumer: {local - audited}")
        audited.add(mod)
        entry["authored_theorem_count"], entry["authored_def_count"], entry["authored_type_count"] = (
            sum(item["kind"] == kind for item in authored.values()) for kind in ("theorem", "def", "inductive")
        )
        entry["union_axioms"] = sorted(
            {ax for group in (authored, entry["other_constants"]) for item in group.values() for ax in item["axioms"]}
        )


def compile_and_audit(build: Path, context: tuple[str, dict[str, str]]) -> dict:
    modules: dict = {}
    declarations: dict = {}
    for mod in EXPECTED:
        source = build / relative(mod)
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes((HERE / relative(mod)).read_bytes())
        code = scan_source(source, is_l1=(mod == L1_MODULE))
        declarations[mod] = {
            PACKAGE + "." + name: kind
            for kind, name in re.findall(
                r"^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([\w.']+)",
                code,
                re.M,
            )
        }
        modules[mod] = {
            "file": relative(mod).as_posix(),
            "sha256": digest(source),
            "header_imports": [],
            "expected_theorems": [PACKAGE + "." + name for name in EXPECTED[mod]],
            "authored": {},
            "other_constants": {},
        }
    for mod in EXPECTED:
        path = relative(mod)
        extra = ["-DgenInjectivity=false", "-DgenSizeOfSpec=false"] if mod == L1_MODULE else []
        print(f"Building {mod}...", file=sys.stderr, flush=True)
        clean(lean(context, build, *extra, "-o", path.with_suffix(".olean"), path))
    if CONTRACTS_FILE.is_file():
        print("Building HeadlineContracts...", file=sys.stderr, flush=True)
        cpath = build / "HeadlineContracts.lean"
        cpath.write_bytes(CONTRACTS_FILE.read_bytes())
        clean(lean(context, build, cpath))
    print("Running Lean environment & axiom audit...", file=sys.stderr, flush=True)
    audit_environment(build, context, modules, declarations)
    return modules


def anti_drift_gates(sources: dict) -> dict:
    """Call tools/research/tests/test_anti_drift_gates.py functions directly on AlignmentFrontiers."""
    import importlib.util

    gate_path = LEAN_ROOT.parents[4] / "tools/research/tests/test_anti_drift_gates.py"
    require(gate_path.is_file(), "anti-drift gate module not found")
    spec = importlib.util.spec_from_file_location("af1_anti_drift_gates", gate_path)
    require(spec is not None and spec.loader is not None, "anti-drift gate module not loadable")
    gates = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = gates
    spec.loader.exec_module(gates)
    files = [(path, (LEAN_ROOT / path).read_text(encoding="utf-8")) for path in sources.values()]
    theorems = gates.scan_theorems(files)
    declarations = gates.scan_declarations(files)
    root_text = (HERE / relative(PACKAGE)).read_text(encoding="utf-8")
    scope_text = SCOPE.strip()
    findings = {
        "gate2_underscore_premises": sorted(map(list, gates.find_underscore_premises(theorems))),
        "gate3a_empty_firewall2": sorted(map(list, gates.find_empty_firewall2(theorems))),
        "gate3b_tuple_conjunctions": sorted(map(list, gates.find_tuple_conjunctions(theorems))),
        "gate3c_firewall_boilerplate": sorted(map(list, gates.find_new_firewall_boilerplate(declarations))),
        "gate4_admission_card": [] if (
            len(scope_text) >= 80
            and not gates.LAYER_TAG_ONLY_RE.match(scope_text)
            and gates.LIMITATION_RE.search(
                scope_text + "\n" + root_text[:4000] + "\n" + gates._checker_scope(Path(__file__).resolve())
            )
        ) else [PACKAGE],
    }
    report = {
        "gate_module": gate_path.relative_to(LEAN_ROOT.parents[4]).as_posix(),
        "theorems_scanned": len(theorems),
        "declarations_scanned": len(declarations),
        "findings": findings,
    }
    require(len(theorems) > 0, "anti-drift gates scanned no theorems")
    planted = [(
        "planted/Positive.lean",
        "namespace AlignmentFrontiers\n"
        "theorem planted_surplus (n : Nat) (_h : n = n) : True := trivial\n"
        "theorem planted_not_entails (b : Bool) : True := trivial\n"
        "theorem planted_quad (a : Nat) : a = a ∧ a = a ∧ a = a ∧ a = a := ⟨rfl, rfl, rfl, rfl⟩\n"
        "def plantedFirewall : Nat := 0\n"
        "end AlignmentFrontiers\n",
    )]
    planted_theorems = gates.scan_theorems(planted)
    controls = {
        "gate2": bool(gates.find_underscore_premises(planted_theorems)),
        "gate3a": bool(gates.find_empty_firewall2(planted_theorems)),
        "gate3b": bool(gates.find_tuple_conjunctions(planted_theorems)),
        "gate3c": bool(gates.find_new_firewall_boilerplate(gates.scan_declarations(planted))),
    }
    require(all(controls.values()), f"anti-drift gate positive control did not fire: {controls}")
    report["positive_controls"] = controls
    offenders = {gate: hits for gate, hits in findings.items() if hits}
    require(not offenders, f"anti-drift gate findings: {offenders}")
    return report


def scan_only(with_tampers: bool) -> int:
    """Zero-Lean scan: hygiene of every module and checker file, static counts, gates, static tampers."""
    sources = {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED}
    report: dict = {
        "row": "AF1",
        "mode": "scan_only",
        "package": PACKAGE,
        "bridge_module": PACKAGE,
        "python_optimize": bool(sys.flags.optimize),
        "scope": SCOPE,
        "status": "failed",
        "toolchain": None,
        "source_paths": sources,
        "source_sha256": {},
        "counts": {},
        "static_tampers": {},
        "anti_drift_gates": {},
    }
    try:
        require(len(SCOPE) >= 80, "scope shorter than 80 characters")
        report["toolchain"] = (LEAN_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        for name in CHECKER_FILES:
            require(PATH_LEAK not in (HERE / name).read_text(encoding="utf-8"), f"{name}: absolute path leak")
        counts = {"theorem": 0, "def": 0, "type": 0}
        for mod, path in sources.items():
            code = scan_source(LEAN_ROOT / path, is_l1=(mod == L1_MODULE))
            report["source_sha256"][mod] = digest(LEAN_ROOT / path)
            found = re.findall(r"^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+[\w.']+", code, re.M)
            for kind in found:
                counts[{"abbrev": "def", "structure": "type", "inductive": "type"}.get(kind, kind)] += 1
            missing = {name for name in EXPECTED[mod]} - set(
                re.findall(r"^theorem\s+([\w.']+)", code, re.M)
            )
            require(not missing, f"{mod}: missing headline theorem text: {sorted(missing)}")
        if CONTRACTS_FILE.is_file():
            scan_source(CONTRACTS_FILE)
            report["source_sha256"]["HeadlineContracts"] = digest(CONTRACTS_FILE)
        report["counts"] = counts
        report["anti_drift_gates"] = anti_drift_gates(sources)
        if with_tampers:
            from test_alignment_frontiers_tampers import run_static_controls

            with tempfile.TemporaryDirectory(prefix="af1-scan-") as temp:
                base = (HERE / relative(PACKAGE)).read_text(encoding="utf-8")
                report["static_tampers"] = run_static_controls(Path(temp), base, {PACKAGE: {"sha256": "0" * 64}})
            failed = {name: status for name, status in report["static_tampers"].items() if status != "passed"}
            require(not failed, f"failed static tamper controls: {failed}")
        report["status"] = "scan_passed"
    except (OSError, RuntimeError, ValueError, ImportError) as error:
        report["error"] = str(error)
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return int(report["status"] != "scan_passed")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan-only", action="store_true", help="pure-Python lexical/hygiene scan without Lean")
    parser.add_argument("--check-only", action="store_true", help="rebuild and authenticate the saved receipt")
    parser.add_argument(
        "--with-tampers",
        action="store_true",
        help="with --scan-only, also run the static tamper controls; a full run always runs every tamper",
    )
    args = parser.parse_args()

    if args.scan_only:
        return scan_only(args.with_tampers)

    sources = {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED}
    receipt: dict = {
        "row": "AF1",
        "package": PACKAGE,
        "bridge_module": PACKAGE,
        "status": "failed",
        "python_optimize": bool(sys.flags.optimize),
        "scope": SCOPE,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "source_paths": sources,
        "source_sha256": {},
        "modules": {},
        "counts": {},
        "tests": {},
        "frozen": {},
        "toolchain": None,
        "allowed_axioms": sorted(STANDARD_AXIOMS),
        "frozen_paths_checked_untouched": False,
        "tampers_checked": False,
    }
    try:
        receipt["toolchain"] = (LEAN_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        receipt["checker_files"] = {name: digest(HERE / name) for name in CHECKER_FILES}
        receipt["source_sha256"] = {mod: digest(LEAN_ROOT / path) for mod, path in sources.items()}
        with tempfile.TemporaryDirectory(prefix="af1-") as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt["modules"] = compile_and_audit(build, context)
            receipt["counts"] = {
                kind: sum(mod["authored_" + kind + "_count"] for mod in receipt["modules"].values())
                for kind in ("theorem", "def", "type")
            }
            from test_alignment_frontiers_tampers import run_tests

            receipt["tests"] = run_tests(build, context, receipt["modules"])
            validate_tamper_results(receipt["tests"])
            receipt["tampers_checked"] = True
            for name, initial in receipt["checker_files"].items():
                require(digest(HERE / name) == initial, f"verification harness changed: {name}")
            for mod, entry in receipt["modules"].items():
                require(
                    entry["sha256"] == receipt["source_sha256"][mod] == digest(HERE / relative(mod)),
                    f"source changed while checking: {mod}",
                )
            receipt["frozen"] = frozen_evidence()
            check_frozen(receipt["frozen"])
            receipt["frozen_paths_checked_untouched"] = True
            receipt["status"] = "passed"
            if args.check_only:
                validate_saved_receipt(RECEIPT_FILE, receipt)
    except (OSError, RuntimeError, ValueError, KeyError, ImportError) as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)

    if not args.check_only:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=HERE, delete=False) as out:
            json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
            out.write("\n")
        os.replace(out.name, RECEIPT_FILE)

    print(json.dumps({key: value for key, value in receipt.items() if key != "modules"}, indent=2))
    return int(receipt["status"] != "passed")


if __name__ == "__main__":
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, "-B", "-O", *sys.argv])
    raise SystemExit(main())
