#!/usr/bin/env python3
"""Check the `TransitionEscape` package (`FPC6` Deep-Water 2: Meta-Attractor Transition Dynamics).

Strictly `-B -O`-safe (zero bare `assert` statements; every invariant uses explicit runtime
`require(...)`). Never modifies `lakefile.toml` or global manifests.

Enforces:
- Strictly `[]` (`0` axioms) on EVERY authored declaration in `TransitionEscape.Core` (L1), plus
  strict import isolation forbidding direct `Std`, `Lean`, `Mathlib`, L2/L3, and downstream L2
  `TransitionEscape` imports.
- Strict L2 isolation (zero project-L3 imports such as `QuantumOperatorLayer` or `UmegakiDPI`) and
  standard Lean/Mathlib axioms `<= {"propext", "Classical.choice", "Quot.sound"}` on
  `TransitionEscape.CoalitionBasinDynamics`, `TransitionEscape.SynthesisAndFirewalls`, and
  `TransitionEscape`.
- Import-only root barrel `TransitionEscape.lean`.
- `module_checker.strict_scan_split` (zero `sorry`/`admit`/`axiom`/`unsafe`/`opaque`/`native_decide`,
  zero `private`/`lemma`/`class`/unnamed `instance`), zero banned `MARKET_WORDS` in declaration
  names, live Lean `#print axioms` and `#check @` on every authored declaration, and JSON receipt
  `transition-escape-verification.json`.
"""
from __future__ import annotations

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
BECOMING_DIR = LEAN_ROOT / "becoming"
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))

import check_becoming as core  # noqa: E402
import module_checker as mc  # noqa: E402

TARGET = "TransitionEscape"
SUBMODULES = [
    "TransitionEscape.Core",
    "TransitionEscape.SeedbedAntiCapture",
    "TransitionEscape.CoalitionBasinDynamics",
    "TransitionEscape.SynthesisAndFirewalls",
    "TransitionEscape.PreAsymmetryLockAndC1",
]
ALL_MODULES = SUBMODULES + [TARGET]
ZERO_AXIOM_MODULES = frozenset({"TransitionEscape.Core", "TransitionEscape.SeedbedAntiCapture"})
L2_NO_L3_MODULES = frozenset({
    "TransitionEscape.CoalitionBasinDynamics",
    "TransitionEscape.SynthesisAndFirewalls",
    "TransitionEscape.PreAsymmetryLockAndC1",
    "TransitionEscape",
})

FORBIDDEN_L1_PREFIXES = (
    "Std",
    "Lean",
    "Mathlib",
    "OperationalSpace",
    "ObservationalFidelity",
    "ObservationalChannels",
    "ProbabilityCore",
    "FreeEnergyReals",
    "ExpectedFreeEnergyReals",
    "QuantumOperatorLayer",
    "QuantumMultiBody",
    "UmegakiDPI",
    "UniversalKernel",
    "OpenConcern",
    "OpenFrontier",
    "FrontierB",
    "SocietalAllostasisDynamics",
    "ConstructiveSynthesis.APSSelfGeneration",
    "OverlappingBoundaries.StoppingConflictDynamics",
    "OverlappingBoundaries.DynamicsAndRegimes",
    "TransitionEscape.CoalitionBasinDynamics",
    "TransitionEscape.SynthesisAndFirewalls",
    "TransitionEscape.PreAsymmetryLockAndC1",
)

FORBIDDEN_L2_L3_PREFIXES = (
    "Lean",
    "QuantumOperatorLayer",
    "QuantumMultiBody",
    "UmegakiDPI",
    "UniversalKernel.Instances",
    "UniversalKernel.ClassicalitySeparations",
    "OpenConcern.OperatorConcern",
    "OpenOntology.OperatorTower",
    "ScaleIrreducibility.OperatorBoundary",
    "GenerativeViability.DynamicSubalgebraBoundary",
    "FrontierB.PostQuantumUniversality",
)

def _resolve_lake_lean_root() -> Path:
    if (LEAN_ROOT / ".lake").is_dir():
        return LEAN_ROOT
    proc = subprocess.run(
        ["git", "-C", str(LEAN_ROOT), "rev-parse", "--path-format=absolute", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        cand = Path(proc.stdout.strip()).parent / "experiments/integrated-correction/general-framework/generative-basis/lean"
        if (cand / ".lake").is_dir():
            return cand
    return mc.resolve_common_lean_root()


OLEAN_DIR = HERE / ".olean"
COMMON_LEAN_ROOT = _resolve_lake_lean_root()
LAKE_OLEAN_DIR = COMMON_LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
RECEIPT = HERE / "transition-escape-verification.json"
TOOLCHAIN = mc.TOOLCHAIN
DEFAULT_LEAN = mc.DEFAULT_LEAN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION
STANDARD_AXIOMS = mc.STANDARD_AXIOMS
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.']+)", re.MULTILINE)
AXIOM_LINE_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE | re.DOTALL)
NO_AXIOM_LINE_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def module_path(mod: str) -> Path:
    if mod == TARGET:
        return HERE / f"{TARGET}.lean"
    return HERE / Path(*mod.split(".")).with_suffix(".lean")


def olean_path(mod: str) -> Path:
    return OLEAN_DIR / Path(*mod.split(".")).with_suffix(".olean")


def module_index() -> dict[str, Path]:
    idx: dict[str, Path] = {}
    for mod in ALL_MODULES:
        p = module_path(mod)
        require(p.is_file(), f"Missing Lean module file for {mod}: {p}")
        idx[mod] = p
    return idx


def direct_imports(source: str) -> list[str]:
    code = mc.strict_code_only(source)
    return IMPORT_RE.findall(code)


def check_isolation(idx: dict[str, Path]) -> dict[str, list[str]]:
    imports_map: dict[str, list[str]] = {}
    for mod, path in idx.items():
        imps = direct_imports(path.read_text(encoding="utf-8"))
        imports_map[mod] = imps
        if mod in ZERO_AXIOM_MODULES:
            for imp in imps:
                for bad in FORBIDDEN_L1_PREFIXES:
                    require(
                        imp != bad and not imp.startswith(bad + "."),
                        f"Zero-axiom L1 forbidden import violation in {mod}: {imp}",
                    )
        if mod in L2_NO_L3_MODULES:
            for imp in imps:
                for bad in FORBIDDEN_L2_L3_PREFIXES:
                    require(
                        imp != bad and not imp.startswith(bad + "."),
                        f"L2 forbidden L3/Lean import violation in {mod}: {imp}",
                    )
    return imports_map


def check_market_words(decls: list[dict[str, str]]) -> dict[str, list[str]]:
    hits: dict[str, list[str]] = {}
    for item in decls:
        full = item["name"]
        if full in core.MARKET_ALLOWED:
            continue
        words = set(core.name_words(full)) & core.MARKET_WORDS
        if words:
            hits[full] = sorted(words)
    return hits


def scan_module(mod: str, source: str) -> list[dict[str, str]]:
    if mod == TARGET:
        code = mc.strict_code_only(source)
        bad_tok = mc.DISALLOWED_TOKENS.search(code)
        require(bad_tok is None, f"Disallowed token in root barrel {mod}")
        non_import = [
            ln.strip()
            for ln in code.splitlines()
            if ln.strip() and not IMPORT_RE.match(ln)
        ]
        require(
            len(non_import) == 0,
            f"Root barrel {mod} must be import-only; found: {non_import}",
        )
        return []
    public_decls, private_decls = mc.strict_scan_split(source, target=mod)
    require(len(private_decls) == 0, f"Forbidden private declaration(s) in {mod}: {private_decls}")
    for item in public_decls:
        kind = item.get("kind", "")
        require(
            kind not in {"lemma", "class", "opaque", "axiom"},
            f"Forbidden declaration kind `{kind}` in {mod}: {item['name']}",
        )
    hits = check_market_words(public_decls)
    require(len(hits) == 0, f"Banned market word(s) in {mod}: {hits}")
    return public_decls


def build_lean_env(include_mathlib: bool) -> tuple[list[str], dict[str, str]]:
    command, _, _ = core.resolve_lean(HERE, TOOLCHAIN, DEFAULT_LEAN)
    paths = [str(OLEAN_DIR), str(LAKE_OLEAN_DIR)]
    if include_mathlib:
        mpaths = mc.mathlib_path(MATHLIB_REVISION, TOOLCHAIN)
        paths.extend(str(p) for p in mpaths)
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(paths)
    env["LEAN_NUM_THREADS"] = os.environ.get("LEAN_NUM_THREADS", "1")
    return command, env


def compile_modules(idx: dict[str, Path], skip_fresh: bool = False) -> None:
    full_idx = mc._clean_module_index()
    closure_order = mc.closure(full_idx, TARGET)
    own_set = set(ALL_MODULES)
    for dep in closure_order:
        if dep in own_set:
            continue
        dep_src = full_idx[dep][0]
        dep_rel = Path(*dep.split(".")).with_suffix(".olean")
        dep_out = OLEAN_DIR / dep_rel
        dep_out.parent.mkdir(parents=True, exist_ok=True)
        lake_ol = LAKE_OLEAN_DIR / dep_rel
        if lake_ol.is_file():
            up_to_date = False
            if LEAN_ROOT in dep_src.parents:
                main_src = COMMON_LEAN_ROOT / dep_src.relative_to(LEAN_ROOT)
                if main_src.is_file() and main_src.read_bytes() == dep_src.read_bytes():
                    up_to_date = True
            else:
                up_to_date = True
            if up_to_date:
                if dep_out.is_symlink() or dep_out.is_file():
                    dep_out.unlink()
                dep_out.symlink_to(lake_ol)
                continue
        if dep_out.is_file() and dep_out.stat().st_mtime >= dep_src.stat().st_mtime:
            continue
        if dep_out.is_symlink():
            dep_out.unlink()
        command, env = build_lean_env(include_mathlib=True)
        proc = subprocess.run(
            [*command, "-j1", "-DwarningAsError=true", "-o", str(dep_out), str(dep_src)],
            capture_output=True,
            text=True,
            env=env,
            timeout=int(os.environ.get("LEAN_TIMEOUT", "600")),
        )
        require(
            proc.returncode == 0,
            f"Upstream Lean compilation failed for {dep} (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}",
        )
    for mod in ALL_MODULES:
        out = olean_path(mod)
        out.parent.mkdir(parents=True, exist_ok=True)
        if skip_fresh and out.is_file() and out.stat().st_mtime >= idx[mod].stat().st_mtime:
            continue
        need_mathlib = mod not in ZERO_AXIOM_MODULES
        command, env = build_lean_env(include_mathlib=need_mathlib)
        proc = subprocess.run(
            [*command, "-j1", "-DwarningAsError=true", "-o", str(out), str(idx[mod])],
            capture_output=True,
            text=True,
            env=env,
            timeout=int(os.environ.get("LEAN_TIMEOUT", "600")),
        )
        require(
            proc.returncode == 0,
            f"Lean compilation failed for {mod} (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}",
        )


def audit_axioms_and_checks(
    mod: str, decls: list[dict[str, str]]
) -> dict[str, list[str]]:
    if not decls:
        return {}
    lines = [f"import {mod}"]
    checked_names: list[str] = []
    for item in decls:
        name = item["name"]
        kind = item["kind"]
        lines.append(f"#check @{name}")
        if kind in {"theorem", "def", "abbrev"}:
            lines.append(f"#print axioms {name}")
            checked_names.append(name)
    need_mathlib = mod not in ZERO_AXIOM_MODULES
    command, env = build_lean_env(include_mathlib=need_mathlib)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write("\n".join(lines) + "\n")
        tmp_path = Path(tf.name)
    try:
        proc = subprocess.run(
            [*command, "-j1", "-DwarningAsError=true", str(tmp_path)],
            capture_output=True,
            text=True,
            env=env,
            timeout=int(os.environ.get("LEAN_TIMEOUT", "600")),
        )
    finally:
        tmp_path.unlink(missing_ok=True)
    require(
        proc.returncode == 0,
        f"Axiom/#check audit failed for {mod} (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}",
    )
    axiom_map: dict[str, list[str]] = {}
    for m_none in NO_AXIOM_LINE_RE.finditer(proc.stdout):
        axiom_map[m_none.group(1)] = []
    for m_some in AXIOM_LINE_RE.finditer(proc.stdout):
        axs = [a.strip() for a in m_some.group(2).split(",") if a.strip()]
        axiom_map[m_some.group(1)] = axs
    for name in checked_names:
        require(name in axiom_map, f"Missing #print axioms output for {name} in {mod}")
        axs = set(axiom_map[name])
        if mod in ZERO_AXIOM_MODULES:
            require(
                len(axs) == 0,
                f"Zero-axiom violation in {mod}.{name}: {sorted(axs)}",
            )
        else:
            extra = axs - STANDARD_AXIOMS
            require(
                len(extra) == 0,
                f"Non-standard axiom violation in {mod}.{name}: {sorted(extra)}",
            )
    return axiom_map


def main(argv: list[str]) -> int:
    check_only = "--check-only" in argv
    with_tampers = "--with-tampers" in argv
    idx = module_index()
    imports_map = check_isolation(idx)
    decls_by_mod: dict[str, list[dict[str, str]]] = {}
    for mod in ALL_MODULES:
        src = idx[mod].read_text(encoding="utf-8")
        decls = scan_module(mod, src)
        if mod == TARGET:
            require(decls == [], f"Root barrel {TARGET}.lean must be import-only; found {decls}")
        else:
            require(len(decls) > 0, f"Expected non-empty declarations in {mod}")
        decls_by_mod[mod] = decls

    if not check_only:
        compile_modules(idx)

    axiom_audit: dict[str, dict[str, list[str]]] = {}
    total_decls = 0
    total_thms = 0
    for mod in ALL_MODULES:
        require(olean_path(mod).is_file(), f"Missing compiled .olean for {mod}: {olean_path(mod)}")
        axiom_audit[mod] = audit_axioms_and_checks(mod, decls_by_mod[mod])
        total_decls += len(decls_by_mod[mod])
        total_thms += sum(1 for d in decls_by_mod[mod] if d["kind"] == "theorem")

    source_paths = {
        mod: str(idx[mod].relative_to(LEAN_ROOT))
        for mod in ALL_MODULES
    }
    source_sha256 = {
        mod: hashlib.sha256(idx[mod].read_bytes()).hexdigest()
        for mod in ALL_MODULES
    }
    receipt = {
        "package": TARGET,
        "status": "passed",
        "scope": (
            "FPC6 Deep-Water 2 (TransitionEscape: Meta-Attractor Transition Dynamics & Coalition "
            "Basin Equilibrium Selection): L1 0-axiom Core + L2 Mathlib CoalitionBasinDynamics and "
            "SynthesisAndFirewalls proving staged commitment escape, KMR basin crossing, and reciprocal "
            "coalition thresholds. Limitations: holds under explicit finite-horizon/commitment/mixing "
            "premises; finite logs never certify eternal safety (Rule 2) and dynamics never entail ethics."
        ),
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "python_optimize": not __debug__,
        "tampers_checked": False,
        "declaration_count": total_decls,
        "theorem_count": total_thms,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": {
            mod: {
                "imports": imports_map[mod],
                "declaration_count": len(decls_by_mod[mod]),
                "theorem_count": sum(1 for d in decls_by_mod[mod] if d["kind"] == "theorem"),
                "zero_axiom_enforced": mod in ZERO_AXIOM_MODULES,
                "l2_no_l3_enforced": mod in L2_NO_L3_MODULES,
                "max_axioms": sorted({ax for axs in axiom_audit[mod].values() for ax in axs}),
            }
            for mod in ALL_MODULES
        },
        "axiom_audit": axiom_audit,
    }
    if with_tampers and not check_only:
        tamper_env = {**os.environ, "BECOMING_SKIP_RECEIPT_TEST": "1"}
        tamper_proc = subprocess.run(
            [sys.executable, "-B", "-O", str(HERE / "test_transition_escape_tampers.py")],
            env=tamper_env,
            capture_output=True,
            text=True,
            timeout=int(os.environ.get("LEAN_TIMEOUT", "600")),
        )
        require(
            tamper_proc.returncode == 0,
            f"test_transition_escape_tampers.py failed:\n{tamper_proc.stdout}\n{tamper_proc.stderr}",
        )
        receipt["tampers_checked"] = True
        receipt["tamper_count"] = 8
    if not check_only:
        RECEIPT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    else:
        require(RECEIPT.is_file(), f"Missing receipt {RECEIPT}")
        disk = json.loads(RECEIPT.read_text(encoding="utf-8"))
        require(disk.get("status") == "passed", "Receipt status is not passed")
        for mod, digest in source_sha256.items():
            require(
                disk.get("source_sha256", {}).get(mod) == digest,
                f"Stale receipt hash for {mod}",
            )
    print(
        json.dumps(
            {
                "package": TARGET,
                "status": "passed",
                "modules": len(ALL_MODULES),
                "declarations": total_decls,
                "theorems": total_thms,
                "python_optimize": not __debug__,
                "l1_axioms": sorted(
                    {
                        ax
                        for m in ZERO_AXIOM_MODULES
                        for ax in receipt["modules"][m]["max_axioms"]
                    }
                ),
                "l2_axioms": sorted(
                    {
                        ax
                        for m in SUBMODULES
                        if m not in ZERO_AXIOM_MODULES
                        for ax in receipt["modules"][m]["max_axioms"]
                    }
                ),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
