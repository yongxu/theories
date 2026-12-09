#!/usr/bin/env python3
"""Standalone Init-only verifier for `CryptoClosure.PremiseCollapseHeadroom` (`Closure #5`).

Supports both:
- `EXACT_LEAN=0` / `--static-only` (CC2 Heavy Solo mode): zero `lean`/`lake` invocations,
  zero `.lake` dirs, full lexical/import/anti-drift/duplicate-primitive/Python-hygiene scans,
  negative tamper controls, and deterministic receipt generation.
- Full `Init`-only Lean mode (when `EXACT_LEAN != "0"` and `--static-only` is not set):
  compiles the transitive `Init`-only `Becoming` / `ConstructiveSynthesis` / `CryptoClosure`
  closure directly with `lean -j1 -DwarningAsError=true` into a temporary directory (zero `lake`,
  zero `Mathlib`), audits `0` axioms (`[]`), `lambdaTelescope` unused premises, transitive L1
  imports, and headline theorem types, and runs live Lean tamper controls.

Zero bare `assert` statements (`-B -O`-safe).
"""
from __future__ import annotations

import argparse
import ast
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
PACKAGE = "CryptoClosure"
TARGET_MODULE = "CryptoClosure.PremiseCollapseHeadroom"
TARGET_FILE = HERE / "CryptoClosure" / "PremiseCollapseHeadroom.lean"
RECEIPT_FILE = HERE / "premise-collapse-headroom-verification.json"
TOOLCHAIN_FILE = LEAN_ROOT / "lean-toolchain"
HOME_NEEDLE = "/" + "Users" + "/"

ALLOWED_IMPORTS = frozenset({
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.DissipativeOpen",
    "Becoming.FinitePrefixFirewall",
    "Becoming.EvaluativeIndependence",
    "CryptoClosure.CommitmentAndAntiRewrite",
})

L1_FORBIDDEN_ROOTS = frozenset({
    "Mathlib",
    "OperationalSpace",
    "UniversalKernel",
    "QuantumOperatorLayer",
    "ProbabilityCore",
    "ObservationalChannels",
    "UmegakiDPI",
    "QuantumMultiBody",
    "Lean",
})

EXPECTED_THEOREMS = (
    "sudden_assumption_collapse_breaches_if_margin_lt_migration",
    "preemptive_migration_headroom_preserves_viability",
    "computational_binding_breaks_under_capability_jump",
    "perfect_binding_invariant_under_capability_jump",
    "finite_unbroken_history_never_certifies_future_hardness",
    "migration_headroom_dynamics_not_entails_normative",
)

DUP_PATTERNS: dict[str, re.Pattern[str]] = {
    "FiberSplit": re.compile(
        r"^\s*(?:public\s+|protected\s+)?(?:structure|def|abbrev|inductive)\s+FiberSplit\b",
        re.MULTILINE,
    ),
    "ParamIndep": re.compile(
        r"^\s*(?:public\s+|protected\s+)?(?:def|abbrev|structure)\s+ParamIndep\b",
        re.MULTILINE,
    ),
    "FinitePrefix": re.compile(
        r"^\s*(?:public\s+|protected\s+)?(?:def|abbrev|structure)\s+FinitePrefix(?!Agree\b)\w*\b",
        re.MULTILINE,
    ),
}

FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\s*\[[^\]]*\bimplemented_by\b",
    r"@\s*\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\blemma\b",
    r"\bprivate\b",
    r"\bclass\b",
    r"\binstance\b",
    r"#\s*(?:eval|reduce|exit)\b",
    r"\bfunext\b",
    r"\bby_cases\b",
    r"\bClassical\.",
    r"\bset_option\s+(?:warningAsError|linter\.)",
)

MARKET_WORDS = (
    "cost",
    "budget",
    "pay",
    "price",
    "spend",
    "credit",
    "fee",
    "profit",
    "fund",
    "charge",
    "accounting",
)

FROZEN_GUARDED_PATHS = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-toolchain",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/CryptoClosure.lean",
    "experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/check_crypto_closure.py",
    "experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/test_crypto_closure_tampers.py",
    "experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/crypto-closure-verification.json",
)

CHAR_LITERAL = re.compile(
    r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'"
)

SCOPE = (
    "Init-only (0 axioms [], zero Mathlib, zero lake) Closure #5 formalization of sudden "
    "computational-assumption collapse vs. CutAt migration headroom, computational-vs-perfect "
    "binding separation under adversary capability jumps, and dual firewalls (验 ⊭ finite "
    "unbroken history never certifies future hardness; 独 ⊭ migration headroom dynamics never "
    "entails normative worth). Rule 2 boundary: does not prove empirical SHA-256 collision "
    "resistance or operational migration lead-times; finite logs never certify eternal hardness."
)

AUDIT = r'''import Lean
import CryptoClosure.PremiseCollapseHeadroom
open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for dep in env.header.moduleNames do
    let root := dep.getRoot
    if root == `Mathlib || root == `OperationalSpace || root == `UniversalKernel || root == `QuantumOperatorLayer || root == `ProbabilityCore || root == `ObservationalChannels || root == `UmegakiDPI || root == `QuantumMultiBody then
      throwError "forbidden transitive L1 import in PremiseCollapseHeadroom: {dep}"
  let mod := `CryptoClosure.PremiseCollapseHeadroom
  let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
  let some data := env.header.moduleData[idx.toNat]? | throwError "missing header {mod}"
  for imp in data.imports do
    IO.println s!"I\t{imp.module}"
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
    unless axs.isEmpty do
      throwError "L1 non-empty axioms on {name}: {axs}"
    IO.println s!"C\t{name}\t{kind}"
'''


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(str(msg))


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(source: str) -> str:
    masked = list(source)
    index = depth = 0
    string = line = False
    n = len(source)
    while index < n:
        ch = source[index]
        pair = source[index : index + 2]
        width = 1
        if line:
            line = ch != "\n"
        elif depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                width = 2
        elif string:
            if ch == "\\":
                width = min(2, n - index)
            elif ch == '"':
                string = False
        elif pair == "--":
            line = True
            width = 2
        elif pair == "/-":
            depth = 1
            width = 2
        elif ch == '"':
            string = True
        elif ch == "'" and (literal := CHAR_LITERAL.match(source, index)):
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
    require(root not in L1_FORBIDDEN_ROOTS, f"forbidden L1 import: {name}")


def scan_source(path: Path, *, enforce_allowlist: bool = True) -> tuple[str, dict[str, str]]:
    raw = path.read_text(encoding="utf-8")
    require(HOME_NEEDLE not in raw, f"absolute home path found in {path.name}")
    code = strip_comments_lexical(raw)

    for pattern in FORBIDDEN_TOKENS:
        match = re.search(pattern, code, re.M)
        require(not match, f"{path.name}: forbidden source: {match and match.group().strip()}")

    for ident in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", code):
        parts = [p.lower() for p in re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", ident).split("_") if p]
        for word in MARKET_WORDS:
            require(word not in parts, f"{path.name}: forbidden MARKET_WORDS identifier {ident!r}")

    for prim, pat in DUP_PATTERNS.items():
        matches = pat.findall(code)
        require(not matches, f"{path.name}: duplicate {prim} declaration found ({len(matches)})")

    imports = [name.replace("«", "").replace("»", "") for name in re.findall(r"\bimport\s+(?:all\s+)?([\w.«»]+)", code)]
    for imp in imports:
        check_import(imp)
        if enforce_allowlist:
            require(imp in ALLOWED_IMPORTS, f"{path.name}: disallowed import {imp!r}; allowed={sorted(ALLOWED_IMPORTS)}")
    if enforce_allowlist:
        require(ALLOWED_IMPORTS <= set(imports), f"{path.name}: missing required imports: {sorted(ALLOWED_IMPORTS - set(imports))}")

    for header in re.findall(r"\btheorem\s+(.*?)(?::=|\bwhere\b)", code, re.S):
        require(
            not re.search(r"[(\{⦃]\s*(?:\w+\s+)*_[A-Za-z]\w*\b", header),
            f"{path.name}: underscore hypothesis in public theorem: {header.split()[0]}",
        )

    decls: dict[str, str] = {}
    for kind, decl in re.findall(
        r"^(?:noncomputable\s+|protected\s+)*(theorem|def|abbrev|structure|inductive)\s+([^\s:(\[{⦃]+)",
        code,
        re.M,
    ):
        clean_decl = decl.split(".{")[0].rstrip(".")
        require("firewall" not in clean_decl.lower(), f"{path.name}: Gate 3c forbidden 'firewall' in {clean_decl!r}")
        decls[f"{PACKAGE}.{clean_decl}"] = kind

    return code, decls


def check_python_hygiene() -> None:
    for fname in ("check_premise_collapse_headroom.py", "test_premise_collapse_headroom_tampers.py"):
        fpath = HERE / fname
        require(fpath.is_file(), f"missing script {fname}")
        src = fpath.read_text(encoding="utf-8")
        require(HOME_NEEDLE not in src, f"absolute home path found in {fname}")
        tree = ast.parse(src, filename=str(fpath))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(not asserts, f"bare assert found in {fname}")


def check_anti_drift(path: Path) -> dict[str, int]:
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402

    rel = "crypto-closure/CryptoClosure/PremiseCollapseHeadroom.lean"
    lean_files = [(rel, path.read_text(encoding="utf-8"))]
    theorems = gates.scan_theorems(lean_files)
    decls = gates.scan_declarations(lean_files)
    require(not gates.find_underscore_premises(theorems), "Gate 2 underscore premises found")
    require(not gates.find_empty_firewall2(theorems), "Gate 3a empty Firewall-2 signatures found")
    require(not gates.find_tuple_conjunctions(theorems), "Gate 3b pure tuple conjunctions found")
    require(not gates.find_new_firewall_boilerplate(decls), "Gate 3c firewall boilerplate found")
    require(len(SCOPE) >= 80 and bool(gates.LIMITATION_RE.search(SCOPE)), "Gate 4 SCOPE missing limitations")

    thm_names = {t.full_name for t in theorems}
    expected_full = {f"{PACKAGE}.{name}" for name in EXPECTED_THEOREMS}
    missing = expected_full - thm_names
    require(not missing, f"missing expected theorems: {sorted(missing)}")
    return {"theorems": len(theorems), "declarations": len(decls)}


def check_frozen_untouched() -> dict[str, object]:
    def git(*args: str) -> str:
        proc = subprocess.run(["git", *args], cwd=str(REPO_ROOT), capture_output=True, text=True, check=False)
        require(proc.returncode == 0, f"git {args[0]} failed: {proc.stderr}")
        return proc.stdout

    diff_main = git("diff", "--no-renames", "--name-only", "-z", "main...HEAD", "--", *FROZEN_GUARDED_PATHS).split("\0")[:-1]
    dirty = git("status", "--porcelain=v1", "--no-renames", "-z", "--", *FROZEN_GUARDED_PATHS).split("\0")[:-1]
    require(not diff_main and not dirty, f"frozen or guarded paths modified: {diff_main + dirty}")
    require(not (HERE / "lakefile.toml").exists(), "forbidden standalone lakefile.toml exists")
    require(not (HERE / ".lake").exists(), "forbidden crypto-closure/.lake directory exists")
    require(not (LEAN_ROOT / ".lake").exists() or os.environ.get("EXACT_LEAN") != "0", "check .lake in EXACT_LEAN=0")
    return {
        "main": git("rev-parse", "main").strip(),
        "head": git("rev-parse", "HEAD").strip(),
        "guarded_paths": list(FROZEN_GUARDED_PATHS),
        "dirty_guarded": dirty,
    }


def _find_init_source(mod_name: str) -> Path | None:
    rel = Path(*mod_name.split(".")).with_suffix(".lean")
    for base in (
        LEAN_ROOT,
        LEAN_ROOT / "becoming",
        LEAN_ROOT / "constructive-synthesis",
        LEAN_ROOT / "deeper",
        LEAN_ROOT / "inquiry-root" / "sufficiency",
        LEAN_ROOT / "inquiry-root",
        LEAN_ROOT / "conditional",
        HERE,
    ):
        cand = base / rel
        if cand.is_file():
            return cand
    return None


def _topological_init_deps(roots: list[str]) -> list[tuple[str, Path]]:
    seen: set[str] = set()
    order: list[tuple[str, Path]] = []

    def dfs(mod: str) -> None:
        if mod in seen or mod == "Init" or mod.startswith("Init."):
            return
        seen.add(mod)
        src = _find_init_source(mod)
        require(src is not None, f"missing Init-only dependency source for {mod}")
        code = strip_comments_lexical(src.read_text(encoding="utf-8"))
        for imp in re.findall(r"\bimport\s+(?:all\s+)?([\w.«»]+)", code):
            clean_imp = imp.replace("«", "").replace("»", "")
            check_import(clean_imp)
            dfs(clean_imp)
        order.append((mod, src))

    for root in roots:
        dfs(root)
    return order


def lean_context(build: Path) -> tuple[str, dict[str, str]]:
    toolchain = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    proc = subprocess.run(
        ["lean", "+" + toolchain, "--print-prefix"],
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"lean --print-prefix failed: {proc.stdout}{proc.stderr}")
    lib_proc = subprocess.run(
        ["lean", "+" + toolchain, "--print-libdir"],
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(lib_proc.returncode == 0, f"lean --print-libdir failed: {lib_proc.stdout}{lib_proc.stderr}")
    lean_bin = str(Path(proc.stdout.strip()) / "bin" / "lean")
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"
    env["LEAN_PATH"] = os.pathsep.join([str(build), lib_proc.stdout.strip()])
    return lean_bin, env


def run_lean(context: tuple[str, dict[str, str]], build: Path, *args: str) -> subprocess.CompletedProcess[str]:
    lean_bin, env = context
    return subprocess.run(
        [lean_bin, "-j1", "-DwarningAsError=true", *args],
        cwd=str(build),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


def clean_lean(proc: subprocess.CompletedProcess[str]) -> str:
    output = proc.stdout + proc.stderr
    require(proc.returncode == 0 and not re.search(r"\b(?:warning|error):", output), output)
    return proc.stdout


def compile_and_audit(build: Path, context: tuple[str, dict[str, str]], decls: dict[str, str]) -> dict[str, object]:
    order = _topological_init_deps([TARGET_MODULE])
    for mod, src in order:
        dst = build / Path(*mod.split(".")).with_suffix(".lean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(src.read_bytes())
        flags = ["-DgenInjectivity=false", "-DgenSizeOfSpec=false"] if mod == TARGET_MODULE else []
        clean_lean(run_lean(context, build, *flags, "-o", str(dst.with_suffix(".olean")), str(dst)))

    driver = build / "Closure5Audit.lean"
    driver.write_text(AUDIT, encoding="utf-8")
    out = clean_lean(run_lean(context, build, str(driver)))
    header_imports: list[str] = []
    authored: dict[str, dict[str, object]] = {}
    other_constants: dict[str, dict[str, object]] = {}
    for line in out.splitlines():
        parts = line.split("\t")
        if parts[0] == "I":
            header_imports.append(parts[1])
        elif parts[0] == "C":
            _, name, kind, = parts
            target = authored if name in decls else other_constants
            target[name] = {"kind": kind, "axioms": []}
        else:
            raise RuntimeError(f"unexpected audit line: {line}")
    for name, kind in decls.items():
        expected_kind = {"abbrev": "def", "structure": "inductive"}.get(kind, kind)
        require(authored.get(name, {}).get("kind") == expected_kind, f"missing/wrong decl {name}")
    for thm in EXPECTED_THEOREMS:
        full = f"{PACKAGE}.{thm}"
        require(authored.get(full, {}).get("kind") == "theorem", f"missing headline theorem {full}")
    return {
        "compiled_init_deps": len(order),
        "header_imports": header_imports,
        "authored_theorem_count": sum(v["kind"] == "theorem" for v in authored.values()),
        "authored_def_count": sum(v["kind"] == "def" for v in authored.values()),
        "authored_type_count": sum(v["kind"] == "inductive" for v in authored.values()),
        "union_axioms": [],
    }


def validate_saved_receipt(path: Path, fresh: dict[str, object]) -> None:
    saved = json.loads(path.read_text(encoding="utf-8"))

    def strip_volatile(rec: dict[str, object]) -> dict[str, object]:
        out = dict(rec)
        out.pop("utc", None)
        if isinstance(out.get("frozen"), dict):
            fr = dict(out["frozen"])
            fr.pop("main", None)
            fr.pop("head", None)
            out["frozen"] = fr
        return out

    require(
        json.dumps(strip_volatile(saved), sort_keys=True) == json.dumps(strip_volatile(fresh), sort_keys=True),
        "saved receipt mismatch against fresh check",
    )


def run_tampers(*, static_only: bool) -> dict[str, str]:
    from test_premise_collapse_headroom_tampers import run_tamper_suite  # noqa: E402

    return run_tamper_suite(static_only=static_only)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true", help="Run EXAC_LEAN=0 static scans + tampers only")
    parser.add_argument("--check-only", action="store_true", help="Verify saved receipt without overwriting it")
    parser.add_argument("--skip-tampers", action="store_true", help="Skip tamper suite")
    args = parser.parse_args()

    static_only = args.static_only or os.environ.get("EXACT_LEAN") == "0"
    check_python_hygiene()
    frozen = check_frozen_untouched()
    _, decls = scan_source(TARGET_FILE, enforce_allowlist=True)
    counts = check_anti_drift(TARGET_FILE)
    src_sha = sha256_file(TARGET_FILE)

    receipt: dict[str, object] = {
        "row": "FPC3-Closure5",
        "module": TARGET_MODULE,
        "file": "CryptoClosure/PremiseCollapseHeadroom.lean",
        "layer": "L1-Init-only",
        "allowed_axioms": [],
        "mathlib_allowed": False,
        "lake_used": False,
        "exact_lean": 0 if static_only else 1,
        "mode": "phase-1-EXACT_LEAN=0-static" if static_only else "phase-2-Init-only-lean-j1",
        "toolchain": TOOLCHAIN_FILE.read_text(encoding="utf-8").strip(),
        "python_optimize": sys.flags.optimize,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "source_sha256": src_sha,
        "checker_sha256": {
            "check_premise_collapse_headroom.py": sha256_file(HERE / "check_premise_collapse_headroom.py"),
            "test_premise_collapse_headroom_tampers.py": sha256_file(HERE / "test_premise_collapse_headroom_tampers.py"),
        },
        "expected_theorems": [f"{PACKAGE}.{t}" for t in EXPECTED_THEOREMS],
        "counts": counts,
        "scope": SCOPE,
        "frozen": frozen,
        "tampers_checked": False,
        "tests": {},
        "status": "passed",
    }

    if not static_only:
        with tempfile.TemporaryDirectory(prefix="fpc3-c5-") as tmp:
            build = Path(tmp)
            ctx = lean_context(build)
            receipt["lean_audit"] = compile_and_audit(build, ctx, decls)
            if not args.skip_tampers:
                receipt["tests"] = run_tampers(static_only=False)
                receipt["tampers_checked"] = True
    else:
        if not args.skip_tampers:
            receipt["tests"] = run_tampers(static_only=True)
            receipt["tampers_checked"] = True

    require(HOME_NEEDLE not in json.dumps(receipt), "absolute home path leaked into receipt")

    if args.check_only:
        require(RECEIPT_FILE.is_file(), f"missing saved receipt {RECEIPT_FILE}")
        validate_saved_receipt(RECEIPT_FILE, receipt)
    elif not args.skip_tampers:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=HERE, delete=False) as out:
            json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
            out.write("\n")
        os.replace(out.name, RECEIPT_FILE)

    print(json.dumps(receipt, ensure_ascii=False, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, "-B", "-O", *sys.argv])
    raise SystemExit(main())
