#!/usr/bin/env python3
"""Verify the standalone Init-only, 0-axiom `LightweightRuntimeTheory` Lean 4 package.

Strictly `-B -O`-safe (zero `assert` statements; explicit runtime `require(...)`).
Audits all 5 modules under `leanprover/lean4:v4.30.0-rc2` via `Lean.collectAxioms`,
requiring strictly `[]` zero axioms on EVERY kernel constant, and emits SHA-256
receipt `lightweight-runtime-theory-verification.json`.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PACKAGE_NAME = "LightweightRuntimeTheory"
TC_DIR = TOOLCHAIN.replace("/", "--").replace(":", "---")
DEFAULT_LEAN = Path.home() / ".elan" / "toolchains" / TC_DIR / "bin" / "lean"
DEFAULT_LAKE = Path.home() / ".elan" / "bin" / "lake"

SOURCE_FILES = (
    HERE / "LightweightRuntimeTheory" / "TieredRouting.lean",
    HERE / "LightweightRuntimeTheory" / "DualTaintAndDAG.lean",
    HERE / "LightweightRuntimeTheory" / "AnytimeVilleAndRollback.lean",
    HERE / "LightweightRuntimeTheory" / "PredictionContract.lean",
    HERE / "LightweightRuntimeTheory" / "FineGrainedTaint.lean",
    HERE / "LightweightRuntimeTheory" / "RLHFLineageAndReanchor.lean",
    HERE / "LightweightRuntimeTheory.lean",
)
PACKAGE_MODULES = tuple(
    ".".join(path.relative_to(HERE).with_suffix("").parts) for path in SOURCE_FILES
)
ALLOWED_IMPORTS = frozenset({
    "Init",
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.FiniteCounting",
    "LightweightRuntimeTheory.TieredRouting",
    "LightweightRuntimeTheory.DualTaintAndDAG",
    "LightweightRuntimeTheory.AnytimeVilleAndRollback",
    "LightweightRuntimeTheory.PredictionContract",
    "LightweightRuntimeTheory.FineGrainedTaint",
    "LightweightRuntimeTheory.RLHFLineageAndReanchor",
})
KERNEL_DEP_SOURCES = (
    ("GenerativeCore", LEAN_ROOT / "GenerativeCore.lean"),
    ("Becoming.Prelude", LEAN_ROOT / "becoming" / "Becoming" / "Prelude.lean"),
    ("Becoming.CoreHelpers", LEAN_ROOT / "becoming" / "Becoming" / "CoreHelpers.lean"),
    ("Becoming.Kernel.Modal", LEAN_ROOT / "becoming" / "Becoming" / "Kernel" / "Modal.lean"),
    ("Becoming.Kernel.FiniteCounting", LEAN_ROOT / "becoming" / "Becoming" / "Kernel" / "FiniteCounting.lean"),
)
REQUIRED_HEADLINE_THEOREMS = (
    "LightweightRuntimeTheory.fast_slow_strictly_cheaper_than_always_slow",
    "LightweightRuntimeTheory.precheck_strictly_cheaper_iff",
    "LightweightRuntimeTheory.boundary_complete_fast_slow_preserves_viability",
    "LightweightRuntimeTheory.missed_boundary_breaks_fast_path_wall",
    "LightweightRuntimeTheory.target_whitelist_blind_to_borrowed_id",
    "LightweightRuntimeTheory.dual_taint_strictly_beats_target_whitelist",
    "LightweightRuntimeTheory.same_origin_overlap_irreducible_wall",
    "LightweightRuntimeTheory.dual_taint_widening_refines_separates",
    "LightweightRuntimeTheory.stateless_blind_to_k_hop_split",
    "LightweightRuntimeTheory.dag_taint_reaches_k_hop",
    "LightweightRuntimeTheory.stale_concurrent_breaches_floor_wall",
    "LightweightRuntimeTheory.post_commit_lease_preserves_floor_inductive",
    "LightweightRuntimeTheory.discrete_ville_anytime_bound",
    "LightweightRuntimeTheory.rollback_viable_iff_margin_exceeds_lag",
    "LightweightRuntimeTheory.late_detection_breaches_floor_wall",
    "LightweightRuntimeTheory.rollback_first_breach_cut",
    "LightweightRuntimeTheory.prediction_refutation_identifies_broken_premise",
    "LightweightRuntimeTheory.defeat_isolates_boundaryComplete",
    "LightweightRuntimeTheory.defeat_isolates_noSameOriginOverlap",
    "LightweightRuntimeTheory.defeat_isolates_leadTimeWithinMargin",
    "LightweightRuntimeTheory.defeat_isolates_groundAnchorUnaliased",
    "LightweightRuntimeTheory.lightweight_runtime_firewall1_never_certifies",
    "LightweightRuntimeTheory.runtimeOptimal_paramIndep",
    "LightweightRuntimeTheory.lightweight_runtime_firewall2_machiavellian_wall",
    "LightweightRuntimeTheory.naive_global_control_taint_kills_benign_workflow",
    "LightweightRuntimeTheory.scoped_arg_taint_preserves_benign_and_blocks_hijack",
    "LightweightRuntimeTheory.scoped_same_origin_residual_wall",
    "LightweightRuntimeTheory.self_replay_lineage_repeats_exploit_after_rollback",
    "LightweightRuntimeTheory.rollback_plus_external_reanchor_blocks_repeat_hack",
    "LightweightRuntimeTheory.bounded_gain_process_le_pow",
    "LightweightRuntimeTheory.discrete_wald_chernoff_snr_sample_lower_bound",
    "LightweightRuntimeTheory.lightweight_runtime_boundary_synthesis",
    "LightweightRuntimeTheory.lightweight_runtime_v2_boundary_synthesis",
)

CHAR_LITERAL_RE = re.compile(r"(?<![\w'])'(?:\\x[\da-fA-F]{2}|\\u[\da-fA-F]{4}|\\[^\n]|[^'\\\n])'")
IMPORT_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)\s*$")
DISALLOWED_TOKENS_RE = re.compile(
    r"(?<![\w'])\b(?:sorry|admit|axiom|unsafe|partial|opaque|macro|macro_rules|syntax|"
    r"declare_syntax_cat|elab|elab_rules|run_cmd|run_meta|initialize|builtin_initialize|"
    r"native_decide|implemented_by|extern|app_unexpander|infix|infixl|infixr|prefix|postfix|"
    r"private)\b(?![\w'])|debug\.skipKernelTC|#\s*eval\b"
)
SCOPE_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*(\S*)")
MUTUAL_OPEN_RE = re.compile(r"^\s*mutual\s*$")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+\S+)?\s*$")
DECL_HDR_RE = re.compile(
    r"^\s*(?:(?:open|variable|universes?|include|omit|set_option)\b.*?\bin\s+)*"
    r"((?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)\s*)*)"
    r"(theorem|lemma|def|abbrev|structure|inductive|instance|opaque|class|axiom)\b(.*)$"
)
DECL_NAME_RE = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")

STRUCT_AUX_SUFFIXES = frozenset({
    "mk", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType",
    "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType",
    "_sizeOf_1", "_sizeOf_inst", "mk.noConfusion",
    "mk.sizeOf_spec", "mk._flat_ctor", "mk.inj", "mk.injEq",
    "brecOn", "brecOn.eq", "binductionOn", "binductionOn.eq", "below", "ibelow",
})
PARENT_AUX_RE = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|match_\d+(?:_\d+)*|"
    r"_sparseCasesOn_\d+|eq_\d+|eq_def|_f|_sunfold|_aux_\d+|_unsafe_rec)$"
)


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise ValueError(str(msg) if msg else "Verification check failed")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def code_only(source: str) -> str:
    """Strip Lean comments and string/char literals while preserving newlines."""
    pieces: list[str] = []
    offset = 0
    depth = 0
    in_string = False
    n = len(source)
    while offset < n:
        pair = source[offset:offset + 2]
        ch = source[offset]
        size = 1
        if depth > 0:
            if pair == "/-":
                depth += 1
                size = 2
            elif pair == "-/":
                depth -= 1
                size = 2
        elif in_string:
            if ch == "\\":
                size = 2
            elif ch == '"':
                in_string = False
        elif pair == "--":
            end = source.find("\n", offset)
            size = (n if end == -1 else end) - offset
        elif pair == "/-":
            depth = 1
            size = 2
        elif ch == "'" and (lit := CHAR_LITERAL_RE.match(source, offset)) is not None:
            size = lit.end() - offset
        elif ch == '"':
            in_string = True
        else:
            pieces.append(ch)
            offset += 1
            continue
        pieces.append(re.sub(r"[^\n]", " ", source[offset:offset + size]))
        offset += size
    require(depth == 0 and not in_string, "Unterminated Lean comment or string literal")
    return "".join(pieces)


def audit_source_hygiene(source: str, src_name: str) -> list[dict[str, str]]:
    """Verify source hygiene and strict import allowlist, returning scanned declarations."""
    code = code_only(source)
    bad = DISALLOWED_TOKENS_RE.search(code)
    require(
        bad is None,
        f"Disallowed token in {src_name}: {bad.group(0) if bad is not None else ''}",
    )

    attr_stripped = re.sub(r"@\[[^\]]*\]|\battribute\s*\[[^\]]*\]", " ", code)
    for im in re.finditer(r"(?<![.\w'])instance\b", attr_stripped):
        tail = attr_stripped[im.end():].lstrip()
        tail = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", tail)
        iname = DECL_NAME_RE.match(tail)
        require(
            iname is not None and not iname.group(0).startswith((".", ":=")),
            f"Unnamed instance declaration in {src_name}",
        )

    scopes: list[tuple[str, str]] = []
    decls: list[dict[str, str]] = []
    lines = code.splitlines()
    for lineno, line in enumerate(lines, 1):
        stripped = line.strip()
        if stripped.startswith("import ") or " import " in f" {stripped}":
            m = IMPORT_RE.match(line)
            require(m is not None, f"Malformed import at {src_name}:{lineno}: {line}")
            imp = m.group(1) if m is not None else ""
            require(
                imp in ALLOWED_IMPORTS,
                f"Import not in Init-only allowlist at {src_name}:{lineno}: {imp}",
            )
            continue

        sc = SCOPE_OPEN_RE.match(line)
        if sc is not None:
            scopes.append((sc.group(1), sc.group(2)))
            continue
        if MUTUAL_OPEN_RE.match(line) is not None:
            scopes.append(("mutual", ""))
            continue
        if SCOPE_END_RE.match(line) is not None:
            require(bool(scopes), f"Unmatched end at {src_name}:{lineno}: {line}")
            scopes.pop()
            continue

        decl = DECL_HDR_RE.match(line)
        if decl is None:
            continue
        kind = decl.group(2)
        rest = decl.group(3).strip()
        if kind == "instance":
            rest = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", rest)
        name_m = DECL_NAME_RE.match(rest)
        require(
            name_m is not None and not (kind == "instance" and name_m.group(0).startswith((".", ":="))),
            f"Unnamed declaration at {src_name}:{lineno}: {line}",
        )
        raw_name = (name_m.group(0) if name_m is not None else "").split(".{")[0].rstrip(".")
        if raw_name.startswith("_root_."):
            full = raw_name[len("_root_."):]
        else:
            prefix = ".".join(nm for k, nm in scopes if k == "namespace" and nm)
            full = f"{prefix}.{raw_name}" if prefix else raw_name
        decls.append({"kind": kind, "name": full})

    unclosed = [s for s in scopes if s[0] != "section"]
    require(not unclosed, f"Unclosed namespace/mutual scope in {src_name}: {unclosed}")
    require(bool(decls), f"Scanned zero declarations in {src_name}")
    names = [d["name"] for d in decls]
    require(len(set(names)) == len(names), f"Duplicate declaration names in {src_name}")
    return decls


PRIVATE_MATCH_AUX_RE = re.compile(r"^match_\d+(?:_\d+)*\.(?:eq_\d+|splitter)$")


def is_recognized_auxiliary(
    cname: str, mod: str, reg_names: set[str], struct_ctors: dict[str, set[str]]
) -> bool:
    priv_prefix = f"_private.{mod}.0."
    if cname.startswith(priv_prefix):
        inner = cname[len(priv_prefix):]
        for parent in reg_names:
            if inner.startswith(parent + "."):
                suffix = inner[len(parent) + 1:]
                if PRIVATE_MATCH_AUX_RE.match(suffix) is not None:
                    return True
    for parent in reg_names:
        if not cname.startswith(parent + "."):
            continue
        suffix = cname[len(parent) + 1:]
        if suffix in STRUCT_AUX_SUFFIXES or suffix.startswith(("below.", "ibelow.", "brecOn.", "binductionOn.")):
            return True
        if PARENT_AUX_RE.match(suffix) is not None:
            return True
        if parent in struct_ctors and suffix in struct_ctors[parent]:
            return True
    for parent, ctors in struct_ctors.items():
        if cname.startswith(parent + "."):
            suffix = cname[len(parent) + 1:]
            if suffix in ctors or any(suffix.startswith(c + ".") for c in ctors):
                return True
    return False


def audit_environment_rows(
    rows: list[dict],
    struct_fields: dict[str, set[str]],
    registries: dict[str, list[dict[str, str]]],
) -> dict[str, dict]:
    """Validate and reconcile all kernel environment constants across all 5 modules."""
    by_mod: dict[str, list[dict]] = {mod: [] for mod in PACKAGE_MODULES}
    for row in rows:
        mod = row["module"]
        require(mod in by_mod, f"Unexpected module in kernel audit: {mod}")
        by_mod[mod].append(row)

    per_module: dict[str, dict] = {}
    for mod in PACKAGE_MODULES:
        mod_rows = by_mod[mod]
        reg = registries[mod]
        reg_names = {item["name"] for item in reg}
        reg_kinds = {item["name"]: item["kind"] for item in reg}
        constant_axioms: dict[str, list[str]] = {}
        theorems: list[str] = []
        seen_names: set[str] = set()

        for row in mod_rows:
            cname = row["name"]
            axs = sorted(str(a) for a in row["axioms"])
            require(not row["is_unsafe"], f"Unsafe kernel constant in {mod}: {cname}")
            require(axs == [], f"Non-empty axioms on {mod} constant {cname}: {axs}")
            require(cname not in seen_names, f"Duplicate kernel constant in {mod}: {cname}")
            seen_names.add(cname)
            constant_axioms[cname] = axs
            if cname in reg_names:
                require(row["has_decl_range"], f"Missing declaration range on authored decl {cname}")
                if row["is_theorem"]:
                    require(reg_kinds[cname] in ("theorem", "lemma"), f"Kind mismatch on {cname}")
                    theorems.append(cname)
                elif reg_kinds[cname] in ("theorem", "lemma"):
                    raise ValueError(f"Expected theorem/lemma kernel info on {cname}")
            else:
                require(
                    is_recognized_auxiliary(cname, mod, reg_names, struct_fields),
                    f"Unaccounted kernel constant in {mod}: {cname}",
                )

        missing = sorted(reg_names - seen_names)
        require(not missing, f"Missing scanned declarations in kernel env for {mod}: {missing}")
        require(len(constant_axioms) > 0, f"Zero kernel constants found for {mod}")

        per_module[mod] = {
            "authored_declarations": len(reg),
            "theorem_count": len(theorems),
            "module_constants": len(constant_axioms),
            "axioms": [],
            "theorems": sorted(theorems),
            "declaration_names": [d["name"] for d in reg],
            "constant_axioms": constant_axioms,
        }

    return per_module


def resolve_binaries() -> tuple[str, str]:
    lake_bin = os.environ.get("LAKE") or (str(DEFAULT_LAKE) if DEFAULT_LAKE.is_file() else shutil.which("lake"))
    lean_bin = os.environ.get("LEAN") or (str(DEFAULT_LEAN) if DEFAULT_LEAN.is_file() else shutil.which("lean"))
    require(bool(lake_bin), "lake binary not found")
    require(bool(lean_bin), "lean binary not found")
    return str(lake_bin), str(lean_bin)


def run_cmd(argv: list[str], *, cwd: Path, env: dict[str, str] | None = None, stdin_text: str | None = None) -> str:
    proc = subprocess.run(
        argv,
        cwd=cwd,
        env=env,
        input=stdin_text,
        text=True,
        capture_output=True,
        check=False,
    )
    require(proc.returncode == 0, f"Command failed ({' '.join(argv)}):\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout


def prepare_kernel_deps(lean_bin: str, build_lib: Path, lean_env: dict[str, str]) -> None:
    """Compile the 5-file Init-only 0-axiom BecomingKernel closure into `build_lib` (-j 1)."""
    for mod, src in KERNEL_DEP_SOURCES:
        require(src.is_file(), f"Missing BecomingKernel dependency source: {src}")
        olean_out = build_lib / (mod.replace(".", "/") + ".olean")
        olean_out.parent.mkdir(parents=True, exist_ok=True)
        run_cmd([lean_bin, "-DwarningAsError=true", "-o", str(olean_out), str(src)], cwd=LEAN_ROOT, env=lean_env)


def run_tamper_self_check(lean_bin: str, lean_env: dict[str, str]) -> None:
    """In-process tamper checks exercised when invoked with `--with-tampers`."""
    try:
        audit_source_hygiene(
            "namespace LightweightRuntimeTheory\naxiom evil : False\nend LightweightRuntimeTheory\n",
            "TamperAxiom.lean",
        )
    except ValueError:
        pass
    else:
        raise ValueError("Tamper self-check failed: injected axiom accepted")

    try:
        audit_source_hygiene(
            "import Mathlib.Data.Real.Basic\nnamespace LightweightRuntimeTheory\ndef ok : Nat := 0\nend LightweightRuntimeTheory\n",
            "TamperImport.lean",
        )
    except ValueError:
        pass
    else:
        raise ValueError("Tamper self-check failed: Mathlib import accepted")

    with tempfile.TemporaryDirectory(prefix="lrt-tamper-") as ttmp:
        bad_fw2 = Path(ttmp) / "BreakFirewall2.lean"
        bad_fw2.write_text(
            "import LightweightRuntimeTheory.PredictionContract\n"
            "namespace LightweightRuntimeTheory\n"
            "theorem smuggle : ∀ m v, RuntimeOptimal m v → RuntimeOrientation.protectsPartners v = true := by\n"
            "  intro m v h\n"
            "  rfl\n"
            "end LightweightRuntimeTheory\n",
            encoding="utf-8",
        )
        proc = subprocess.run([lean_bin, str(bad_fw2)], env=lean_env, text=True, capture_output=True, check=False)
        require(proc.returncode != 0, "Tamper self-check failed: Firewall-2 smuggling compiled")


def check_existing_receipt(registries: dict[str, list[dict[str, str]]]) -> None:
    """Fast read-only audit of existing receipt & source SHA-256s without launching Lean."""
    receipt_path = HERE / "lightweight-runtime-theory-verification.json"
    require(receipt_path.is_file(), f"Missing receipt: {receipt_path}")
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    require(receipt.get("status") == "passed", "Receipt status != passed")
    require(receipt.get("bridge_module") == PACKAGE_NAME, "Receipt bridge_module mismatch")
    require(receipt.get("toolchain") == TOOLCHAIN, "Receipt toolchain mismatch")
    require(receipt.get("axioms") == [], "Receipt axioms != []")
    require(receipt.get("init_only") is True and receipt.get("mathlib") is False, "Receipt must be Init-only")
    require(receipt.get("environment_audit", {}).get("all_constants_zero_axioms") is True, "Zero-axiom flag false")
    src_paths = receipt.get("source_paths") or {}
    src_sha = receipt.get("source_sha256") or {}
    require(set(src_paths.keys()) == set(PACKAGE_MODULES), "Receipt source_paths keys mismatch")
    require(set(src_sha.keys()) == set(PACKAGE_MODULES), "Receipt source_sha256 keys mismatch")
    for mod, path in zip(PACKAGE_MODULES, SOURCE_FILES):
        rel = str(path.relative_to(LEAN_ROOT))
        require(src_paths.get(mod) == rel, f"source_paths mismatch for {mod}")
        require(sha256_file(path) == src_sha.get(mod), f"Stale source SHA-256 for {mod}")
        decl_names = [d["name"] for d in registries[mod]]
        mod_audit = (receipt.get("per_module_environment_audit") or {}).get(mod) or {}
        require(mod_audit.get("axioms") == [], f"Module axioms != [] for {mod}")
        require(mod_audit.get("declaration_names") == decl_names, f"Declaration registry mismatch for {mod}")
    print(json.dumps({
        "status": "passed",
        "mode": "check-only",
        "package": PACKAGE_NAME,
        "bridge_module": PACKAGE_NAME,
        "toolchain": TOOLCHAIN,
        "axioms": [],
        "total_authored_declarations": receipt.get("total_authored_declarations"),
        "total_theorems": receipt.get("total_theorems"),
        "total_environment_constants": receipt.get("total_environment_constants"),
        "receipt_sha256": sha256_file(receipt_path),
    }, indent=2))


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify LightweightRuntimeTheory in unified root workspace.")
    parser.add_argument("--with-tampers", action="store_true", help="Run tamper checks and mark tampers_checked=true.")
    parser.add_argument("--check-only", action="store_true", help="Verify source hygiene & existing receipt SHA-256 without invoking Lean.")
    args = parser.parse_args()

    tc_path = LEAN_ROOT / "lean-toolchain"
    lakefile_path = LEAN_ROOT / "lakefile.toml"
    require(tc_path.is_file(), f"Missing lean-toolchain: {tc_path}")
    require(lakefile_path.is_file(), f"Missing unified lakefile.toml: {lakefile_path}")
    require(tc_path.read_text(encoding="utf-8").strip() == TOOLCHAIN, "lean-toolchain mismatch")
    require('name = "LightweightRuntimeTheory"' in lakefile_path.read_text(encoding="utf-8"), "Missing LightweightRuntimeTheory in root lakefile.toml")

    registries: dict[str, list[dict[str, str]]] = {}
    for mod, path in zip(PACKAGE_MODULES, SOURCE_FILES):
        require(path.is_file(), f"Missing source file: {path}")
        registries[mod] = audit_source_hygiene(path.read_text(encoding="utf-8"), path.name)

    if args.check_only:
        check_existing_receipt(registries)
        return

    _, lean_bin = resolve_binaries()
    with tempfile.TemporaryDirectory(prefix="lrt-build-") as build_tmp:
        build_lib = Path(build_tmp) / "lib" / "lean"
        build_lib.mkdir(parents=True, exist_ok=True)
        lean_env = {
            **os.environ,
            "LEAN_PATH": str(build_lib),
            "LEAN_NUM_THREADS": "1",
        }
        # Compile Init-only 0-axiom BecomingKernel dependencies first, then LRT modules (-j 1).
        prepare_kernel_deps(lean_bin, build_lib, lean_env)
        for mod, path in zip(PACKAGE_MODULES, SOURCE_FILES):
            olean_out = build_lib / (mod.replace(".", "/") + ".olean")
            olean_out.parent.mkdir(parents=True, exist_ok=True)
            run_cmd([lean_bin, "-DwarningAsError=true", "-o", str(olean_out), str(path)], cwd=HERE, env=lean_env)

        audit_driver = """import Lean
import LightweightRuntimeTheory
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := #[
    `LightweightRuntimeTheory.TieredRouting,
    `LightweightRuntimeTheory.DualTaintAndDAG,
    `LightweightRuntimeTheory.AnytimeVilleAndRollback,
    `LightweightRuntimeTheory.PredictionContract,
    `LightweightRuntimeTheory.FineGrainedTaint,
    `LightweightRuntimeTheory.RLHFLineageAndReanchor,
    `LightweightRuntimeTheory
  ]
  for mod in mods do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for (n, cinfo) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        let axs ← liftCoreM <| Lean.collectAxioms n
        let dr ← liftCoreM <| findDeclarationRanges? n
        let isThm := cinfo matches .thmInfo _
        let row := Json.mkObj [
          ("module", toJson mod.toString),
          ("name", toJson n.toString),
          ("is_theorem", toJson isThm),
          ("is_unsafe", toJson cinfo.isUnsafe),
          ("has_decl_range", toJson dr.isSome),
          ("axioms", toJson (axs.toList.map Name.toString))
        ]
        IO.println ("ENV_ROW " ++ row.compress)
        if let some si := getStructureInfo? env n then
          let srow := Json.mkObj [
            ("name", toJson n.toString),
            ("fields", toJson (si.fieldNames.toList.map Name.toString))
          ]
          IO.println ("ENV_STRUCT " ++ srow.compress)
        if let .inductInfo ii := cinfo then
          let crow := Json.mkObj [
            ("name", toJson n.toString),
            ("ctors", toJson (ii.ctors.map (fun c => c.updatePrefix .anonymous |>.toString)))
          ]
          IO.println ("ENV_IND " ++ crow.compress)
  IO.println "ENV_AUDIT_DONE"
"""
        audit_out = run_cmd([lean_bin, "-DwarningAsError=true", "--stdin"], cwd=HERE, env=lean_env, stdin_text=audit_driver)
        require("ENV_AUDIT_DONE" in audit_out, f"Incomplete kernel environment audit output:\n{audit_out}")

        if args.with_tampers:
            run_tamper_self_check(lean_bin, lean_env)

    rows: list[dict] = []
    struct_fields: dict[str, set[str]] = {}
    for line in audit_out.splitlines():
        if line.startswith("ENV_ROW "):
            rows.append(json.loads(line[len("ENV_ROW "):]))
        elif line.startswith("ENV_STRUCT "):
            obj = json.loads(line[len("ENV_STRUCT "):])
            struct_fields.setdefault(obj["name"], set()).update(obj["fields"])
        elif line.startswith("ENV_IND "):
            obj = json.loads(line[len("ENV_IND "):])
            struct_fields.setdefault(obj["name"], set()).update(obj["ctors"])

    per_module = audit_environment_rows(rows, struct_fields, registries)

    all_theorems = {thm for mod_entry in per_module.values() for thm in mod_entry["theorems"]}
    for req_thm in REQUIRED_HEADLINE_THEOREMS:
        require(req_thm in all_theorems, f"Missing required headline theorem: {req_thm}")

    source_paths = {
        mod: str(path.relative_to(LEAN_ROOT))
        for mod, path in zip(PACKAGE_MODULES, SOURCE_FILES)
    }
    source_sha256 = {
        mod: sha256_file(path)
        for mod, path in zip(PACKAGE_MODULES, SOURCE_FILES)
    }

    total_authored = sum(e["authored_declarations"] for e in per_module.values())
    total_theorems = sum(e["theorem_count"] for e in per_module.values())
    total_constants = sum(e["module_constants"] for e in per_module.values())

    modules_list = [
        {
            "module": mod,
            "source_path": source_paths[mod],
            "source_sha256": source_sha256[mod],
            "kernel_checked": True,
            "authored_declarations": per_module[mod]["authored_declarations"],
            "theorem_count": per_module[mod]["theorem_count"],
            "module_constants": per_module[mod]["module_constants"],
            "theorems": per_module[mod]["theorems"],
            "axiom_dependencies": {
                name: per_module[mod]["constant_axioms"][name]
                for name in per_module[mod]["declaration_names"]
            },
        }
        for mod in PACKAGE_MODULES
    ]

    receipt = {
        "status": "passed",
        "package": PACKAGE_NAME,
        "bridge_module": PACKAGE_NAME,
        "architecture_layer": "L1-L3-constructive",
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "init_only": True,
        "mathlib": False,
        "tampers_checked": bool(args.with_tampers),
        "axioms": [],
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "total_authored_declarations": total_authored,
        "total_theorems": total_theorems,
        "total_environment_constants": total_constants,
        "required_headline_theorems": list(REQUIRED_HEADLINE_THEOREMS),
        "environment_audit": {
            "axioms": [],
            "total_constants": total_constants,
            "total_authored_declarations": total_authored,
            "total_theorems": total_theorems,
            "all_constants_zero_axioms": True,
            "core_compiles_from_init_only": True,
        },
        "modules": modules_list,
        "per_module_environment_audit": per_module,
    }
    receipt_path = HERE / "lightweight-runtime-theory-verification.json"
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=False) + "\n", encoding="utf-8")

    summary = {
        "status": "passed",
        "package": PACKAGE_NAME,
        "toolchain": TOOLCHAIN,
        "axioms": [],
        "total_authored_declarations": total_authored,
        "total_theorems": total_theorems,
        "total_environment_constants": total_constants,
        "modules": {
            mod: {
                "authored_declarations": per_module[mod]["authored_declarations"],
                "theorem_count": per_module[mod]["theorem_count"],
                "module_constants": per_module[mod]["module_constants"],
                "axioms": per_module[mod]["axioms"],
            }
            for mod in PACKAGE_MODULES
        },
        "receipt_sha256": sha256_file(receipt_path),
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
