#!/usr/bin/env python3
"""Row SS1 (Stage 2B): static scan, anti-drift gates, and single-threaded (-j1) checker for LivingCoexistence."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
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
PACKAGE = "LivingCoexistence"
RECEIPT_FILE = HERE / "living-coexistence-verification.json"

SCOPE = (
    "LivingCoexistence (Row SS1, Stage 2B additive package unifying EXP-1 SeedbedAntiCapture L1 0-axiom "
    "and EXP-2 PreAsymmetryLockAndC1 L2 Std-3): proves mimicry blindness under static public token equality, "
    "separation via rotating witness refinement, external loss port capture-breaking, EvaluativeIndependence "
    "non-entailment between internal survival and downstream openness, finite-prefix monitor passivity, "
    "staged + revocable OpenFuture composition, pre-asymmetry co-custody horizon extension, 2-of-3 quorum "
    "tolerance, fake-vs-genuine c1 separation, and radical-asymmetry mechanical ceiling. "
    "Not proved and outside this package (Rule 2 limitations): empirical premise satisfaction on live frontier "
    "LLM weights, institutions, or ecosystems; eternal adherence from finite passing logs (NEVER_CERTIFIED_BY_FINITE_LOGS); "
    "elimination of the preAsymmetryCustodyHorizon < Lambda ceiling; or derivation of ShengSheng norms from dynamics."
)

EXPECTED = {
    PACKAGE + ".SeedbedAntiCapture": [
        "static_token_channel_blind_to_mimic",
        "rotating_witness_refinement_separates_mimic",
        "external_loss_port_turns_arbiter_capture",
        "narrow_viability_not_entails_downstream_openness",
        "narrow_internal_survival_not_entails_downstream_survival",
        "finite_prefix_monitor_passes_undiscovered_mimic",
        "staged_seedbed_and_revocable_scaffold_open_future",
    ],
    PACKAGE + ".PreAsymmetryLockAndC1": [
        "pre_asymmetry_custody_strictly_widens_horizon",
        "quorum_two_of_three_survives_single_defection",
        "fake_relabel_c1_leaves_temptation_unchanged",
        "orthogonal_c1_reopens_zhige_threshold",
        "above_custodial_horizon_not_entails_weak_survival",
    ],
    PACKAGE: [
        "living_coexistence_open_future_and_custodial_horizon",
    ],
}

ZERO_AXIOM_MODULES = frozenset([PACKAGE + ".SeedbedAntiCapture"])
PATH_LEAK = "/" + "Users" + "/"
STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
CHECKER_FILES = ("check_living_coexistence.py", "test_living_coexistence_tampers.py")
FROZEN = ("becoming/GenerativeCore.lean", "GenerativeCore.lean", "lean-toolchain")

STATIC_TAMPERS = frozenset([
    "lexical_injection",
    "forbidden_imports",
    "source_hygiene",
    "firewall_decl_name",
    "absolute_path_leak",
    "missing_or_renamed_tamper_receipt",
    "check_only_receipt_mismatch",
])

FULL_TAMPERS = STATIC_TAMPERS | frozenset([
    "unused_variable_warning",
    "unreferenced_axiom_leak",
    "unused_kernel_premise",
    "environment_attribute",
    "environment_extern",
    "environment_implemented_by",
    "environment_unsafe",
    "char_literal_positive_control",
    "positive_control",
    "mimic_public_only_bypass",
    "fake_c1_relabel_bypass",
    "mechanical_horizon_bypass",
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


def validate_tamper_results(tampers: dict, expected_names: frozenset[str] = FULL_TAMPERS) -> None:
    require(isinstance(tampers, dict), "tamper results must be a dictionary")
    missing = expected_names - tampers.keys()
    unknown = tampers.keys() - expected_names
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
    for _, decl in re.findall(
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


def anti_drift_gates(sources: dict[str, str]) -> dict:
    gate_path = LEAN_ROOT.parents[4] / "tools/research/tests/test_anti_drift_gates.py"
    require(gate_path.is_file(), "anti-drift gate module not found")
    spec = importlib.util.spec_from_file_location("ss1_anti_drift_gates", gate_path)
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
        "namespace LivingCoexistence\n"
        "theorem planted_surplus (n : Nat) (_h : n = n) : True := trivial\n"
        "theorem planted_not_entails (b : Bool) : True := trivial\n"
        "theorem planted_quad (a : Nat) : a = a ∧ a = a ∧ a = a ∧ a = a := ⟨rfl, rfl, rfl, rfl⟩\n"
        "def plantedFirewall : Nat := 0\n"
        "end LivingCoexistence\n",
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
    driver = build / "AuditDriver.lean"
    imports = "\n".join(f"import {mod}" for mod in modules)
    mods = ", ".join(f"`{mod}" for mod in modules)
    driver.write_text(AUDIT_DRIVER.replace("IMPORTS", imports).replace("MODULES", mods), encoding="utf-8")
    for line in clean(lean(context, build, driver)).splitlines():
        tag, mod, *fields = line.split("\t")
        require(mod in modules, f"unexpected module {mod}")
        entry = modules[mod]
        if tag == "I":
            imp = fields[0]
            check_import(imp)
            entry["header_imports"].append(imp)
        elif tag == "C":
            name, kind, axiom_text = fields
            axioms = sorted(axiom_text.split(",")) if axiom_text else []
            allowed = set() if mod in ZERO_AXIOM_MODULES else STANDARD_AXIOMS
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


def scan_only(with_tampers: bool) -> int:
    """Zero-Lean scan: hygiene of every module and checker file, anti-drift gates, and static tampers."""
    sources = {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED}
    report: dict = {
        "row": "SS1",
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
        "anti_drift_gates": {},
        "static_tampers": {},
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
            from test_living_coexistence_tampers import run_static_controls

            with tempfile.TemporaryDirectory(prefix="ss1-scan-") as temp:
                base = (HERE / relative(PACKAGE)).read_text(encoding="utf-8")
                report["static_tampers"] = run_static_controls(Path(temp), base, {PACKAGE: {"sha256": "0" * 64}})
            validate_tamper_results(report["static_tampers"], STATIC_TAMPERS)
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
        help="with --scan-only, run all static tamper controls cleanly without invoking Lean",
    )
    args = parser.parse_args()

    if args.scan_only:
        return scan_only(args.with_tampers)

    sources = {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED}
    receipt: dict = {
        "row": "SS1",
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
        "anti_drift_gates": {},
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
        receipt["anti_drift_gates"] = anti_drift_gates(sources)
        with tempfile.TemporaryDirectory(prefix="ss1-full-") as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt["modules"] = compile_and_audit(build, context)
            receipt["counts"] = {
                kind: sum(mod["authored_" + kind + "_count"] for mod in receipt["modules"].values())
                for kind in ("theorem", "def", "type")
            }
            from test_living_coexistence_tampers import run_tests

            receipt["tests"] = run_tests(build, context, receipt["modules"])
            validate_tamper_results(receipt["tests"], FULL_TAMPERS)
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
