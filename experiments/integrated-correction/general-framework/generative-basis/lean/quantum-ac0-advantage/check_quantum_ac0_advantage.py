#!/usr/bin/env python3
"""WKST1 (GU0 Track A): single-threaded (-j1) rebuild, lexical/axiom/unused-premise audit, and tamper
controls for QuantumAC0Advantage, with a Lean-free `--scan-only` mode (Gates 2/3a/3b/3c/4)."""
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
REPO_ROOT = LEAN_ROOT.parents[4]
PACKAGE = "QuantumAC0Advantage"
RECEIPT_FILE = HERE / "quantum-ac0-advantage-verification.json"

SCOPE = (
    "QuantumAC0Advantage (WKST1, GU0 Track A, L1-L3-constructive). Proved: "
    "(A1) a measurement-dependence ceiling for bounded-leakage LeakyStrategy on finite games: "
    "Donsker-Varadhan line c*win <= B + log(w e^c + 1 - w), certainty needs leakage B >= log(1/w) via "
    "KRW1 SC5 kl_support_density_lower_bound; on the 4-input Mermin-GHZ relation B = 0 is BGK1's "
    "isolated local 3/4 ceiling and the threshold log(4/3) is attained exactly; (A2) classical AC0SwitchingWall "
    "(no quantum import): parity full sensitivity, decision-tree locality (< 2^t queried variables), "
    "sensitivity depth wall, parity never collapses below the alive count, trees are width-t DNFs/CNFs, "
    "parity DNF width wall; WKSTSeparation: cat-state and poor man's cat exactness for PHP/RPHP, "
    "separated-set bias wall, greedy separated sets, NC0 ceiling 1/2 + 1/sqrt(2)^|S|, RPHP -> PHP "
    "reduction, pair-gate sharpness; root join: collapsed (depth <= t) solvers obey the WKST ceiling and "
    "lose an even input on large alive sets, for PHP and for RPHP through the parity-lifted reduction "
    "family (collapsed_rphp_success_le, collapsed_rphp_loses_somewhere), contrasted with the poor man's "
    "cat exactness rphp_quantum_exact. Open / deferred (Rule 2): the Hastad switching lemma "
    "(random-restriction collapse with probability bound), hence unconditional QNC0 not subset AC0 and "
    "Parity not in AC0 size bounds; the 2D-grid gate layout and routing of the poor man's cat circuit; "
    "the A1 bridging premise that overlapping classical light cones on a general grid induce a "
    "bounded-B LeakyStrategy (so BGK1's dichotomy is not yet a curve across grids); that any physical "
    "device realizes a given leakage B."
)

EXPECTED = {
    PACKAGE + ".QuantitativeLeakageBGK": [
        "posterior_mass_dv_bound",
        "leaky_dv_win_bound",
        "post_supported_of_win_one",
        "leaky_perfect_win_requires_leakage",
        "leaky_win_lt_one_of_leakage_lt",
        "leaky_zero_leakage_win_le",
        "ghz_card_eq_listFilter",
        "ghz_local_won_density",
        "leaky_ghz_win_dv",
        "leaky_ghz_explicit_curve",
        "leaky_ghz_win_lt_one",
        "leaky_ghz_isolated_three_quarters",
        "leaky_pauli_framed_win_lt_one",
        "leaky_ghz_threshold_tight",
    ],
    PACKAGE + ".AC0SwitchingWall": [
        "xorParity_flipAt",
        "DTree.eval_congr",
        "DTree.card_vars_lt",
        "DTree.depth_ge_of_sensitive",
        "parity_dtree_depth_ge",
        "parity_not_collapses",
        "DTree.toDNF_eval",
        "DTree.toDNF_width",
        "DTree.toDNF_neg_eval",
        "parity_dnf_term_covers",
        "parity_dnf_width_ge",
        "parity_dnf_wide_term",
    ],
    PACKAGE + ".WKSTSeparation": [
        "stateAmp_ne_zero_wins",
        "php_cat_exact",
        "php_cat_amp_eq",
        "php_cat_born_total",
        "rphp_quantum_exact",
        "subslice_norm",
        "slice_signal_norm_le",
        "slice_php_bias_bound",
        "slice_php_success_le",
        "greedy_independent",
        "exists_separated_large",
        "php_local_success_le",
        "walk_telescope",
        "rphp_reduction_correct",
        "reduction_readsOnly",
        "reduction_locality",
        "rphp_local_success_le",
        "php_pair_gates_solve",
    ],
    PACKAGE: [
        "subcube_eq_slice",
        "dtree_family_readsOnly",
        "collapsed_php_success_le",
        "collapsed_php_loses_somewhere",
        "collapsed_rphp_success_le",
        "collapsed_rphp_loses_somewhere",
    ],
}

# Modules that must stay classical: no quantum / complex / project imports (RP3 synergy).
CLASSICAL_MODULES = {PACKAGE + ".AC0SwitchingWall"}
CLASSICAL_IMPORT_ALLOWED = re.compile(r"^Mathlib\.(?!Analysis\.Complex|Data\.Complex|Analysis\.InnerProductSpace)")

STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
CHECKER_FILES = ("check_quantum_ac0_advantage.py", "test_quantum_ac0_tampers.py")
FROZEN = ("becoming/GenerativeCore.lean", "GenerativeCore.lean", "lean-toolchain")
OWNED_TEXT_PATHS = (
    HERE,
    REPO_ROOT / "experiments" / "quantum-ac0-lab",
    REPO_ROOT / "drafts" / "2026-12-06-grand-unification" / "wkst-ac0-blueprint.md",
)

MANDATORY_TAMPERS = frozenset([
    # static (Lean-free) controls
    "lexical_injection",
    "forbidden_imports",
    "source_hygiene",
    "firewall_decl_name",
    "tuple_conjunction_theorem",
    "unused_prop_premise_static",
    "classical_wall_quantum_import",
    "users_path_leak",
    "scope_gate4",
    "missing_or_renamed_tamper_receipt",
    "check_only_receipt_mismatch",
    # Lean-backed controls (Phase 2 only)
    "unused_variable_warning",
    "unreferenced_axiom_leak",
    "unused_kernel_premise",
    "environment_attribute",
    "environment_extern",
    "environment_implemented_by",
    "environment_unsafe",
    "char_literal_positive_control",
    "positive_control",
    "leaky_threshold_strict_bypass",
    "parity_shallow_tree_bypass",
    "parity_narrow_dnf_bypass",
    "pair_gates_sharpness_bypass",
])
STATIC_TAMPERS = frozenset([
    "lexical_injection",
    "forbidden_imports",
    "source_hygiene",
    "firewall_decl_name",
    "tuple_conjunction_theorem",
    "unused_prop_premise_static",
    "classical_wall_quantum_import",
    "users_path_leak",
    "scope_gate4",
    "missing_or_renamed_tamper_receipt",
    "check_only_receipt_mismatch",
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
DECL_HEAD = re.compile(
    r"^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([\w.'₀-₉]+)", re.M
)
TOP_LEVEL = re.compile(
    r"^(?:noncomputable\s+|@\[[^\]]*\]\s*)*(?:theorem|def|abbrev|structure|inductive|namespace|section|end|"
    r"variable|open|universe|import)\b",
    re.M,
)
# Tactics that consume the local context without naming hypotheses.
CONTEXT_TACTICS = re.compile(
    r"\b(?:omega|linarith|nlinarith|positivity|assumption|simp_all|aesop|tauto|decide|norm_num|"
    r"field_simp|gcongr|exact_mod_cast|push_cast|contradiction|trivial|simpa|interval_cases)\b|‹|\[\*"
)
USERS_PATH = re.compile("/" + "Users" + "/")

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
          let isSizeOfSpec := match name with | .str _ s => s == "sizeOf_spec" | _ => false
          unless name.isInternal || isSizeOfSpec do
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


def validate_tamper_results(tampers: dict, expected: frozenset = MANDATORY_TAMPERS) -> None:
    require(isinstance(tampers, dict), "tamper results must be a dictionary")
    missing = expected - tampers.keys()
    unknown = tampers.keys() - expected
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


def imports_of(code: str) -> list[str]:
    return [
        name.replace("«", "").replace("»", "")
        for name in re.findall(r"\bimport\s+(?:all\s+)?([\w.«»]+)", code)
    ]


def theorem_blocks(code: str) -> list[tuple[str, str, str]]:
    """(name, header, body) for every top-level theorem, from comment-stripped code."""
    starts = [m.start() for m in TOP_LEVEL.finditer(code)] + [len(code)]
    blocks = []
    for begin, end in zip(starts, starts[1:]):
        chunk = code[begin:end]
        match = re.match(r"(?:noncomputable\s+)?theorem\s+([\w.'₀-₉]+)", chunk)
        if not match:
            continue
        split = re.search(r":=|\n\s*\|\s", chunk)
        header, body = (chunk[: split.start()], chunk[split.start() :]) if split else (chunk, "")
        blocks.append((match.group(1), header, body))
    return blocks


def tuple_conjunction(body: str) -> bool:
    """A body that only packs existing names into an anonymous tuple (`⟨a, b⟩`) is a pure conjunction."""
    flat = " ".join(body.split())
    flat = re.sub(r"^:=\s*", "", flat)
    flat = re.sub(r"^by\s+(?:exact|refine|constructor\s*<;>\s*exact)\s+", "", flat)
    match = re.fullmatch(r"⟨([^⟨⟩()]*)⟩", flat)
    if not match or "," not in match.group(1):
        return False
    parts = [part.strip() for part in match.group(1).split(",")]
    return all(
        re.fullmatch(r"[\w.'₀-₉]+(?:\s+[\w.'₀-₉_]+)*", part) and not re.match(r"(?:by|fun|show)\b", part)
        for part in parts
    )


BRACKETS = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}


def binder_groups(header: str) -> list[str]:
    """Leading bracketed binder groups of a theorem header, stopping at the statement colon."""
    text = re.sub(r"^(?:noncomputable\s+)?theorem\s+[\w.'₀-₉]+", "", header)
    groups, index = [], 0
    while True:
        while index < len(text) and text[index].isspace():
            index += 1
        if index >= len(text) or text[index] not in BRACKETS:
            return groups
        opener, depth, start = text[index], 0, index
        while index < len(text):
            if text[index] in BRACKETS:
                depth += 1
            elif text[index] in BRACKETS.values():
                depth -= 1
                if depth == 0:
                    break
            index += 1
        if opener == "(":
            groups.append(text[start + 1 : index])
        index += 1


def binder_hypotheses(header: str) -> list[str]:
    names = []
    for group in binder_groups(header):
        head = group.split(" : ", 1)[0] if " : " in group else ""
        names += [name for name in head.split() if re.fullmatch(r"h[\w'₀-₉]*", name)]
    return names


def unused_premises(code: str) -> tuple[list[str], list[str]]:
    """Signature hypotheses never named in the proof: hard (no context tactic) and soft (Phase-2 audit)."""
    hard, soft = [], []
    for name, header, body in theorem_blocks(code):
        for hyp in binder_hypotheses(header):
            if re.search(r"(?<![\w'])" + re.escape(hyp) + r"(?![\w'₀-₉])", body):
                continue
            (soft if CONTEXT_TACTICS.search(body) else hard).append(f"{name}:{hyp}")
    return hard, soft


def scan_source(path: Path, mod: str | None = None) -> str:
    raw = path.read_text(encoding="utf-8")
    code = strip_comments_lexical(raw)
    for pattern in FORBIDDEN:
        match = re.search(pattern, code, re.M)
        require(not match, f"{path.name}: forbidden source: {match and match.group().strip()}")
    match_mkt = MARKET_WORDS.search(raw)
    require(not match_mkt, f"{path.name}: forbidden market word: {match_mkt and match_mkt.group()}")
    leak = USERS_PATH.search(raw)
    require(not leak, f"{path.name}: absolute user path leak")
    imports = imports_of(code)
    for name in imports:
        check_import(name)
    if mod in CLASSICAL_MODULES:
        for name in imports:
            require(CLASSICAL_IMPORT_ALLOWED.match(name), f"{path.name}: classical wall imports non-classical {name}")
    for header in re.findall(r"\btheorem\s+(.*?)(?::=|\bwhere\b)", code, re.S):
        require(
            not re.search(r"[(\{⦃]\s*(?:\w+\s+)*_h\w*\b", header),
            f"{path.name}: underscore hypothesis in public theorem: {header.split()[0]}",
        )
    for _, name in DECL_HEAD.findall(code):
        require("firewall" not in name.lower(), f"{path.name}: firewall in declaration name: {name}")
    for name, _, body in theorem_blocks(code):
        require(not tuple_conjunction(body), f"{path.name}: pure tuple conjunction theorem: {name}")
    hard, _ = unused_premises(code)
    require(not hard, f"{path.name}: unused theorem premise (static): {hard}")
    return code


def check_scope(scope: str) -> None:
    require(len(scope) >= 80, "scope gate 4: scope shorter than 80 characters")
    lowered = scope.lower()
    require("proved" in lowered, "scope gate 4: scope does not state what is proved")
    require("open" in lowered or "deferred" in lowered, "scope gate 4: scope does not state what is open")
    require("rule 2" in lowered, "scope gate 4: scope does not cite Rule 2")


def owned_text_files() -> list[Path]:
    files = []
    for root in OWNED_TEXT_PATHS:
        if root.is_file():
            files.append(root)
        elif root.is_dir():
            files += [
                p for p in sorted(root.rglob("*"))
                if p.is_file() and p.suffix in {".lean", ".py", ".md", ".json"} and "__pycache__" not in p.parts
            ]
    return files


def check_no_user_paths(files: list[Path]) -> None:
    for path in files:
        require(not USERS_PATH.search(path.read_text(encoding="utf-8")), f"absolute user path leak: {path.name}")


def static_scan() -> dict:
    check_scope(SCOPE)
    modules = {}
    soft_total = []
    for mod, expected in EXPECTED.items():
        path = HERE / relative(mod)
        code = scan_source(path, mod)
        declared = {name for kind, name in DECL_HEAD.findall(code) if kind == "theorem"}
        missing = [name for name in expected if name not in declared]
        require(not missing, f"{path.name}: missing headline theorem(s): {missing}")
        if mod == PACKAGE:
            require(set(EXPECTED) - {PACKAGE} <= set(imports_of(code)), "missing root barrel import")
        _, soft = unused_premises(code)
        soft_total += soft
        modules[mod] = {
            "file": relative(mod).as_posix(),
            "sha256": digest(path),
            "theorems": len(declared),
            "defs": sum(kind in ("def", "abbrev") for kind, _ in DECL_HEAD.findall(code)),
            "types": sum(kind in ("structure", "inductive") for kind, _ in DECL_HEAD.findall(code)),
            "headline_theorems": len(expected),
        }
    files = owned_text_files()
    check_no_user_paths(files)
    gate_sources = [
        (relative(mod).as_posix(), (HERE / relative(mod)).read_text(encoding="utf-8")) for mod in EXPECTED
    ]
    return {
        "modules": modules,
        "owned_files_scanned": len(files),
        "premises_for_phase2_kernel_audit": soft_total,
        "anti_drift_gates": check_anti_drift_gates(gate_sources),
    }


def check_anti_drift_gates(sources: list[tuple[str, str]]) -> dict:
    """The repository's own Gate 2/3a/3b/4 functions (tools/research/tests/test_anti_drift_gates.py),
    run on this package's sources, so the scan does not rely only on this checker's re-implementation."""
    tools_tests = REPO_ROOT / "tools" / "research" / "tests"
    if str(tools_tests) not in sys.path:
        sys.path.insert(0, str(tools_tests))
    import test_anti_drift_gates as gates

    theorems = gates.scan_theorems(sources)
    gate2 = sorted(gates.find_underscore_premises(theorems))
    gate3a = gates.find_empty_firewall2(theorems)
    gate3b = sorted(gates.find_tuple_conjunctions(theorems))
    require(theorems, "anti-drift gates: no theorems scanned")
    require(not gate2, f"Gate 2 violation, unused underscore premises: {gate2}")
    require(not gate3a, f"Gate 3a violation, empty Firewall 2 over primitives: {gate3a}")
    require(not gate3b, f"Gate 3b violation, pure tuple-conjunction master theorems: {gate3b}")
    scope = SCOPE.strip()
    require(
        len(scope) >= 80 and not gates.LAYER_TAG_ONLY_RE.match(scope) and gates.LIMITATION_RE.search(scope),
        "Gate 4 violation: scope shorter than 80 characters or without limitation wording",
    )
    return {
        "scanned_theorems": len(theorems),
        "gate2_underscore_premises": len(gate2),
        "gate3a_empty_firewall2": len(gate3a),
        "gate3b_tuple_conjunctions": len(gate3b),
        "gate4_scope_valid": True,
    }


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
    driver = build / "WKSTAudit.lean"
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
            if mod in CLASSICAL_MODULES:
                require(CLASSICAL_IMPORT_ALLOWED.match(imp_name) or imp_name == "Init", f"classical wall imports {imp_name}")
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
        code = scan_source(source, mod)
        declarations[mod] = {PACKAGE + "." + name: kind for kind, name in DECL_HEAD.findall(code)}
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
    parser.add_argument("--scan-only", action="store_true", help="pure-Python Gate 2/3a/3b/3c/4 scan without Lean")
    parser.add_argument("--check-only", action="store_true", help="rebuild and authenticate the saved receipt")
    parser.add_argument("--with-tampers", action="store_true",
                        help="with --scan-only: also run the static tamper controls; tampers always run in full mode")
    args = parser.parse_args()

    if args.scan_only:
        summary: dict = {"status": "failed", "package": PACKAGE, "mode": "scan_only", "lean_invoked": False,
                         "python_optimize": bool(sys.flags.optimize)}
        try:
            summary.update(static_scan())
            if args.with_tampers:
                from test_quantum_ac0_tampers import run_static_only

                summary["tests"] = run_static_only()
                validate_tamper_results(summary["tests"], STATIC_TAMPERS)
            summary["status"] = "scan_passed"
        except (OSError, RuntimeError, ValueError, KeyError, ImportError) as error:
            summary["error"] = str(error)
        print(json.dumps(summary, indent=2, ensure_ascii=False))
        return int(summary["status"] != "scan_passed")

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
        "frozen_paths_checked_untouched": False,
        "tampers_checked": False,
    }
    try:
        check_scope(SCOPE)
        receipt["toolchain"] = (LEAN_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        receipt["checker_files"] = {name: digest(HERE / name) for name in CHECKER_FILES}
        receipt["source_sha256"] = {mod: digest(LEAN_ROOT / path) for mod, path in sources.items()}
        with tempfile.TemporaryDirectory(prefix="wkst1-") as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt["modules"] = compile_and_audit(build, context)
            receipt["counts"] = {
                kind: sum(mod["authored_" + kind + "_count"] for mod in receipt["modules"].values())
                for kind in ("theorem", "def", "type")
            }
            from test_quantum_ac0_tampers import run_tests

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
