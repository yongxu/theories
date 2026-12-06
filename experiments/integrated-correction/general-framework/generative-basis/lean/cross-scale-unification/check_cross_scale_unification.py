#!/usr/bin/env python3
"""CSU1 (Direction C): single-threaded (-j1) rebuild, lexical/axiom/unused-premise audit, and tamper controls for CrossScaleUnification."""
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
PACKAGE = "CrossScaleUnification"
RECEIPT_FILE = HERE / "cross-scale-unification-verification.json"

SCOPE = (
    "CrossScaleUnification (Direction C + Row CS2 Wave U1-U2A + Row CS3 Third Mother Pillar, grand-unification bridge over "
    "landed main packages KRWComposition #111, ScaleRenormalization #109, OpenCarrierEmergence #110, "
    "QuantumShallowAdvantage #112, InfiniteDimOperational #115, OverlapGapGluing #116, "
    "PolyTimeOversight #121, ProbabilityCore, OperationalSpace, Becoming.Kernel.Modal, Becoming.FinitePrefixFirewall): strong composition "
    "KW_f ⊛ KW_g = KW_{f ⋄ g} strengthened by KW_f pulled back along evalBlocks g; SC2 gap "
    "splits FiberRel g; conditioning chain rule KL_S(q||pi) = KL_E(q||pi/P) + log(1/P) across "
    "full theta in (0, +inf] (tendsto_dv_conditioning_atTop, conditioning_axis_full_bridge, "
    "min_entropy_bound_via_conditioning) lifted upward to arbitrary [MeasurableSpace] with zero "
    "StandardBorelSpace (MeasureLedger: measure_kl_supported_chain_rule, "
    "measure_markovKernel_dpi_blindness, finite_conditioning_from_measure); WindowOrder unifying "
    "KRW1 SC2, BGK1 light cone, WG1 lag window, PTO1 QTree path window, and RG2 bilateral "
    "Z-indexed sampling towers; exact finite biconditional fiberSplit_iff_exists_kl_witness; "
    "honest TwoLayerObstruction (0D bounded-window evolution -> 1D overlap-gap trap vs global "
    "gaussianJumpSolver escape, plus 1D parity gluing holonomy); and Third Mother Pillar CS3 "
    "(strictly 0-axiom Init-only ExteriorCAR {L_i,L_j}=0, {D_i,D_j}=0, {D_j,L_i}=delta_ij I + "
    "unsigned Rule-2 break; GeometricCapacity finite-suite meanWidth intersecting-hull "
    "submodularity with disjoint break, W_1 path duality with dual attainment and equal-TV "
    "separation, CAT(0) CN identity vs S^2 positive-curvature break, cross-pillar "
    "w1_tv_window_split_coarsens_to_kl_witness, and Two Proved Non-Entailments "
    "w1_prefix_monitor_cannot_certify_tail / geometric_capacity_not_entails_target). Not proved "
    "here (Rule 2): complexity-class separations (P != NP, P != BQP, P not subseteq NC^1, the KRW "
    "conjecture; out of scope), unbounded submodularity without convex-hull overlap, or empirical premise satisfaction."
)

EXPECTED = {
    PACKAGE + ".CompositionAsRenormalization": [
        "strongComposeKW_eq_blockSpin_pullback",
        "pullRel_accepts_closed",
        "strongAccepts_iff_composed_not_fiberRel",
        "bool_ne_split",
        "composed_gap_iff_fiber",
        "composed_gap_fiberSplit",
        "blockSpin_fiberSplit_iff",
        "composed_gap_refutes_block_cert",
        "sc2_witness_splits_andTwo_fiber",
        "sc2_valid_gap_is_fiberRel_pair",
    ],
    PACKAGE + ".ConditioningLedger": [
        "supported_sum_eq_one",
        "supported_mass_pos",
        "kl_supported_chain_rule",
        "log_inv_mass_le_kl",
        "exp_neg_kl_le_mass",
        "kl_support_density_uniform_case",
        "kl_exceeds_of_small_mass",
        "condLaw_supported",
        "condLaw_isSimplexDist",
        "kl_condLaw_eq_log_inv_mass",
        "condLaw_singleton",
        "kl_dirac_eq_log_inv_mass",
        "dv_conditioning_gap_eq",
        "dv_conditioning_le",
        "condLaw_isFullSupportPrior",
        "tendsto_dv_conditioning_atTop",
        "conditioning_axis_full_bridge",
        "min_entropy_bound_via_conditioning",
    ],
    PACKAGE + ".WindowOrder": [
        "fiberSplit_coarsen",
        "readable_refine",
        "rg_comp_preserves_fiberSplit",
        "lightCone_blind_to_split_target",
        "lag_window_closed",
        "lag_window_wall_via_kernel",
        "qtree_path_window_closed",
        "qtree_path_window_wall_via_kernel",
        "bilateralTower_window_coarsen",
        "bilateralTower_preserves_fiberSplit",
        "bilateralTower_originAligned_vs_unaligned",
    ],
    PACKAGE + ".SplitDivergence": [
        "push_massShift",
        "massShift_isFullSupportPrior",
        "fiber_split_kl_witness",
        "fiberSplit_kl_witness",
        "kl_witness_implies_fiberSplit",
        "fiberSplit_iff_exists_kl_witness",
    ],
    PACKAGE + ".MeasureLedger": [
        "condMeasure_univ_eq_one",
        "condMeasure_ac",
        "ac_restrict_of_compl_zero",
        "measure_kl_supported_chain_rule",
        "measure_log_inv_mass_le_kl",
        "measure_dv_conditioning_gap_eq",
        "measure_markovKernel_dpi_blindness",
        "finite_conditioning_from_measure",
    ],
    PACKAGE + ".TwoLayerObstruction": [
        "bounded_window_evolution_hits_overlap_gap",
        "non_window_jump_bypasses_1d_gap",
        "two_layer_obstruction_synthesis",
    ],
    PACKAGE + ".ExteriorCAR": [
        "car_LL_anticomm",
        "car_DD_anticomm",
        "car_DL_anticomm",
        "unsigned_create_breaks_anticomm",
        "exterior_car_holds",
    ],
    PACKAGE + ".GeometricCapacity": [
        "dirWidth_intersecting_hull_submodular",
        "meanWidth_intersecting_hull_submodular",
        "meanWidth_disjoint_hull_breaks_submodularity",
        "lip1_expectation_diff_le_w1PathDist",
        "w1PathDist_attained_by_lip1",
        "w1_separates_equal_tv_and_baseDist",
        "euclidean_cat0_cn_identity",
        "sphere_s2_breaks_cat0_cn_inequality",
        "w1_tv_window_split_coarsens_to_kl_witness",
        "w1_prefix_monitor_cannot_certify_tail",
        "geometric_capacity_not_entails_target",
    ],
    PACKAGE: [
        "composed_gap_blind_up_the_tower",
    ],
}

ZERO_AXIOM_MODULES = frozenset([PACKAGE + ".ExteriorCAR"])

PATH_LEAK = "/" + "Users" + "/"  # built from parts so this file carries no machine path
STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
CHECKER_FILES = ("check_cross_scale_unification.py", "test_cross_scale_unification_tampers.py")
FROZEN = ("becoming/GenerativeCore.lean", "GenerativeCore.lean", "lean-toolchain")

MANDATORY_TAMPERS = frozenset([
    "lexical_injection",
    "forbidden_imports",
    "source_hygiene",
    "firewall_decl_name",
    "absolute_path_leak",
    "unused_variable_warning",
    "unreferenced_axiom_leak",
    "zero_axiom_propext_leak",
    "unused_kernel_premise",
    "environment_attribute",
    "environment_extern",
    "environment_implemented_by",
    "environment_unsafe",
    "char_literal_positive_control",
    "missing_or_renamed_tamper_receipt",
    "check_only_receipt_mismatch",
    "positive_control",
    "strong_equals_composed_bypass",
    "conditioning_bound_bypass",
    "light_cone_exact_bypass",
    "split_divergence_bypass",
    "mean_width_disjoint_bypass",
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
    r"\b(?:cost|budget|pay|price|spend|credit|fee|profit|fund|charge|accounting)\b",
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
    require(name.split(".")[0] != "UniversalKernel", f"forbidden import: {name}")


def scan_source(path: Path) -> str:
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
        check_import(name.replace("«", "").replace("»", ""))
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
    zero_axiom_modules: frozenset[str] = ZERO_AXIOM_MODULES,
) -> None:
    driver = build / "CSUAudit.lean"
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
            entry["header_imports"].append(imp_name)
        else:
            require(tag == "C", f"unexpected audit line: {line}")
            name, kind, axiom_text = fields
            axioms = sorted(axiom_text.split(",")) if axiom_text else []
            allowed = set() if mod in zero_axiom_modules else STANDARD_AXIOMS
            require(set(axioms) <= allowed, f"disallowed axioms: {name}: {axioms}")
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
        if mod in zero_axiom_modules:
            require(
                set(entry["header_imports"]) == {"Init"},
                f"zero-axiom module must import only Init: {mod}: {entry['header_imports']}",
            )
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
        code = scan_source(source)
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
        print(f"Building {mod}...", file=sys.stderr, flush=True)
        clean(lean(context, build, "-o", path.with_suffix(".olean"), path))
    print("Running Lean environment & axiom audit...", file=sys.stderr, flush=True)
    audit_environment(build, context, modules, declarations)
    return modules


def anti_drift_gates(sources: dict) -> dict:
    """Call the anti-drift gate functions of tools/research/tests/test_anti_drift_gates.py on this
    package's files directly. The live gate tests only scan packages listed in lakefile.toml, which
    this package is not yet, so running that test file would not see it."""
    import importlib.util

    gate_path = LEAN_ROOT.parents[4] / "tools/research/tests/test_anti_drift_gates.py"
    require(gate_path.is_file(), "anti-drift gate module not found")
    spec = importlib.util.spec_from_file_location("csu1_anti_drift_gates", gate_path)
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
    # Positive controls: each gate function must fire on a planted offender inside this namespace.
    planted = [(
        "planted/Positive.lean",
        "namespace CrossScaleUnification\n"
        "theorem planted_surplus (n : Nat) (_h : n = n) : True := trivial\n"
        "theorem planted_not_entails (b : Bool) : True := trivial\n"
        "theorem planted_quad (a : Nat) : a = a ∧ a = a ∧ a = a ∧ a = a := ⟨rfl, rfl, rfl, rfl⟩\n"
        "def plantedFirewall : Nat := 0\n"
        "end CrossScaleUnification\n",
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
    """Zero-Lean scan: hygiene of every module and checker file, static counts, static tampers."""
    sources = {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED}
    report: dict = {
        "row": "GU0",
        "mode": "scan_only",
        "package": PACKAGE,
        "bridge_module": PACKAGE,
        "python_optimize": bool(sys.flags.optimize),
        "scope": SCOPE,
        "status": "failed",
        "toolchain": None,
        "zero_axiom_modules": sorted(ZERO_AXIOM_MODULES),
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
            code = scan_source(LEAN_ROOT / path)
            report["source_sha256"][mod] = digest(LEAN_ROOT / path)
            found = re.findall(r"^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+[\w.']+", code, re.M)
            for kind in found:
                counts[{"abbrev": "def", "structure": "type", "inductive": "type"}.get(kind, kind)] += 1
            missing = {name for name in EXPECTED[mod]} - set(
                re.findall(r"^theorem\s+([\w.']+)", code, re.M)
            )
            require(not missing, f"{mod}: missing headline theorem text: {sorted(missing)}")
        report["counts"] = counts
        report["anti_drift_gates"] = anti_drift_gates(sources)
        if with_tampers:
            from test_cross_scale_unification_tampers import run_static_controls

            with tempfile.TemporaryDirectory(prefix="csu1-scan-") as temp:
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
        "row": "GU0",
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
        "zero_axiom_modules": sorted(ZERO_AXIOM_MODULES),
        "frozen_paths_checked_untouched": False,
        "tampers_checked": False,
    }
    try:
        receipt["toolchain"] = (LEAN_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        receipt["checker_files"] = {name: digest(HERE / name) for name in CHECKER_FILES}
        receipt["source_sha256"] = {mod: digest(LEAN_ROOT / path) for mod, path in sources.items()}
        with tempfile.TemporaryDirectory(prefix="csu1-") as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt["modules"] = compile_and_audit(build, context)
            receipt["counts"] = {
                kind: sum(mod["authored_" + kind + "_count"] for mod in receipt["modules"].values())
                for kind in ("theorem", "def", "type")
            }
            from test_cross_scale_unification_tampers import run_tests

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
