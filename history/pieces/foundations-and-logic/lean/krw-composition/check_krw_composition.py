#!/usr/bin/env python3
"""KRW1: single-threaded (-j1) rebuild, lexical/axiom/unused-premise audit, and tamper controls for KRWComposition."""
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
PACKAGE = "KRWComposition"
RECEIPT_FILE = HERE / "krw-composition-verification.json"

SCOPE = (
    "KRWComposition (KRW1, L1-L3-constructive): genuine two-stage composed search relations "
    "and EIRS/Hastad-Wigderson additive depth for U_m ⋄ U_k (2^(m+k) <= 4 * leaves, "
    "m + k <= depth + 2, tight at m = k = 1) plus 1/16 nonnegative rectangle leaf wall; "
    "Or Meir / CKM Strong Composition KW_f ⊛ KW_g gap witness, unconditional fiber-normalized "
    "multiplicative lower bound breaking CB4's unbalanced XOR_2 ⋄ AND_2 gap, and sharp "
    "quadratic ceiling kappaHalf <= k; static-DV log2(2N) ceiling (O1), Renyi-(1+theta) "
    "heavy-branch drift & s=4 Shannon switching-component arbitrage (O3), agreement-compatible "
    "alpha=1/2 spectral DV lift on standard KW_{f ⋄ g} proving >= 8 leaves for XOR_2 ⋄ AND_2 "
    "and >= 16 leaves / depth >= 4 for XOR_2 ⋄ MAJ_3 (P1), and sharpened e^{-B} KL-DPI decay "
    "for bounded-MI relaxed strong composition (SC5). What is not proved here (Rule 2): full "
    "non-monotone KRW conjecture, N^(3+gamma-o(1)) super-cubic formula lower bounds, "
    "P not subseteq NC^1, or empirical correspondence outside the stated hypotheses."
)

EXPECTED = {
    PACKAGE + ".TwoStageUniversal": [
        "kw_of_composedKW",
        "composed_rel_upper",
        "univ_two_stage_compose_upper",
        "univ_direct_prod_of_two_stage",
        "univ_two_stage_compose_leaves_lower_bound",
        "univ_two_stage_compose_depth_lower_bound",
        "univ_two_stage_compose_tight_at_one",
        "rel_protocol_dv_leaves_lower_bound",
        "rel_protocol_dv_log_depth_lower_bound",
        "dv_uniform_min_entropy_depth_bound",
        "univ_direct_prod_nonneg_leaf_wall",
    ],
    PACKAGE + ".StrongComposition": [
        "solves_composedKW_of_strong",
        "strong_compose_formula_upper",
        "strong_compose_protocol_upper",
        "strong_vs_std_compose_gap_witness",
        "sqrt_khrap_le_kappaHalf",
        "strong_compose_kappa_lower_bound",
        "strong_compose_unconditional_khrap_product",
        "strong_compose_xor_and_breaks_cb4_gap",
        "kappaHalf_triv_le_k",
    ],
    PACKAGE + ".FrontierBridge": [
        "static_dv_log_two_n_ceiling",
        "renyi_heavy_branch_drift",
        "min_entropy_heavy_branch_drift",
        "switching_component_kl_jump_witness",
        "specBound_protocol_leaves",
        "specBound_directSum",
        "specBound_block_lift",
        "specBound_product",
        "specBound_fiber_tensor",
        "compat_bilinear_compose_leaves_bound",
        "xor2_and2_exact_eight_leaves",
        "specBound_maj3_hammingOne",
        "xor2_maj3_sixteen_leaves",
        "kl_support_density_lower_bound",
        "relaxed_strong_compose_mi_decay",
    ],
    PACKAGE: [
        "strong_compose_xor2_and2_exact_eight_leaves",
        "xor2_maj3_beats_static_dv_ceiling",
    ],
}

STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
CHECKER_FILES = ("check_krw_composition.py", "test_krw_composition_tampers.py")
FROZEN = ("becoming/GenerativeCore.lean", "GenerativeCore.lean", "lean-toolchain")

MANDATORY_TAMPERS = frozenset([
    "lexical_injection",
    "forbidden_imports",
    "source_hygiene",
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
    "univ_slack_drop_wall",
    "nonneg_leaf_wall_bypass",
    "strong_vs_std_gap_bypass",
    "kappa_quadratic_ceiling_bypass",
    "switching_kl_one_bit_bypass",
    "xor2_maj3_static_dv_bypass",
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
) -> None:
    driver = build / "KRWAudit.lean"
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


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan-only", action="store_true", help="pure-Python lexical/hygiene scan without Lean")
    parser.add_argument("--check-only", action="store_true", help="rebuild and authenticate the saved receipt")
    parser.add_argument("--with-tampers", action="store_true", help="no-op: tamper controls always run during verification")
    args = parser.parse_args()

    if args.scan_only:
        for mod in EXPECTED:
            scan_source(HERE / relative(mod))
        print(json.dumps({"status": "scan_passed", "modules": list(EXPECTED)}, indent=2))
        return 0

    sources = {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED}
    receipt: dict = {
        "row": "KRW1",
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
        with tempfile.TemporaryDirectory(prefix="krw1-") as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt["modules"] = compile_and_audit(build, context)
            receipt["counts"] = {
                kind: sum(mod["authored_" + kind + "_count"] for mod in receipt["modules"].values())
                for kind in ("theorem", "def", "type")
            }
            from test_krw_composition_tampers import run_tests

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
