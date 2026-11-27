#!/usr/bin/env python3
"""Check the isolated Layer 3 Mathlib periphery package `QuantumOperatorLayer`.

AI-written (Worker M4, 26 November 2026).

`QuantumOperatorLayer` extends the Theory of Becoming formal map to a finite-dimensional
non-commutative operator algebra & quantum channel layer across six submodules
(`QuantumOperatorBase`, `IncompatibleObservables`, `SubalgebraBoundary`, `BellBlindness`,
`PetzRecovery`, `QuantumCommutativeBridge`) and root re-export `QuantumOperatorLayer`,
compiled with Lean 4.30.0-rc2 against the pinned Mathlib (`SYSTEMS_MATHLIB_PROJECT`,
default `~/repos/生生不息`, rev `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`), reusing cached
transitive `Becoming.*` and `ObservationalFidelity` `.olean`s from `~/.cache/becoming-lean/`.

This checker is strictly `-O`-safe (zero `assert` statements for verification checks;
all invariants use explicit runtime `require(...)`). Every transitive inherited module
must match a passed receipt, every Layer 3 declaration's `#print axioms` must lie within
`{"propext", "Classical.choice", "Quot.sound"}`, every `#check @<decl>` must succeed,
all Mathlib imports must come from the verified prebuilt `.olean` whitelist, and source
files must contain `0` `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`/`implemented_by`/
`debug.skipKernelTC`/`private`/`lemma`/`class`/unnamed `instance`/forbidden market words.
"""
from __future__ import annotations

import argparse
from contextlib import nullcontext
from datetime import datetime, timezone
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
sys.path.insert(0, str(LEAN_ROOT / "becoming"))
import check_becoming as core  # noqa: E402

TARGET = "QuantumOperatorLayer"
LAYER3_MODULES = [
    "QuantumOperatorLayer.QuantumOperatorBase",
    "QuantumOperatorLayer.IncompatibleObservables",
    "QuantumOperatorLayer.SubalgebraBoundary",
    "QuantumOperatorLayer.BellBlindness",
    "QuantumOperatorLayer.PetzRecovery",
    "QuantumOperatorLayer.QuantumCommutativeBridge",
    "QuantumOperatorLayer.EvaluativeFirewallBridge",
    "QuantumOperatorLayer",
]
RECEIPT = HERE / "quantum-operator-layer-verification.json"
RETAINED = HERE / "quantum-operator-layer-checks"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
DEFAULT_LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean"
MATHLIB_REVISION = "ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa"
EXTERNAL = {"Init", "Std", "Lean", "Mathlib"}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "900"))

FORBIDDEN_UNBUILT_MATHLIB = (
    "Mathlib.LinearAlgebra.Matrix.PosDef",
    "Mathlib.LinearAlgebra.Matrix.Hermitian",
    "Mathlib.Analysis.Matrix.",
    "Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus",
    "Mathlib.Analysis.InnerProductSpace.Spectrum",
    "Mathlib.Analysis.CStarAlgebra.Matrix",
    "Mathlib.Analysis.CStarAlgebra.CStarMatrix",
    "Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap",
    "Mathlib.Analysis.CStarAlgebra.PositiveLinearMap",
    "Mathlib.Analysis.CStarAlgebra.Spectrum",
)

SCOPE = (
    "On QuantumOperatorLayer (QuantumOperatorBase, IncompatibleObservables, SubalgebraBoundary, "
    "BellBlindness, PetzRecovery, QuantumCommutativeBridge, and root QuantumOperatorLayer), "
    "extending the Theory of Becoming formal map from Layers 1-2 to finite-dimensional "
    "non-commutative Type I operator algebras and CPTP channels under Lean v4.30.0-rc2: "
    "(1) QuantumOperatorBase: IsHermitian, IsPosSemidef, IsPosDef, Cholesky/Gram factorization "
    "IsPosSemidef.exists_gram, IsPosSemidef.kronecker, IsPosSemidef.trace_mul_nonneg, "
    "IsPosDef.invertible, Schur-complement block PSD criterion, DensityState, SpectralWitness, "
    "PosSpectralWitness, KrausChannel, Hermitian split trace norm traceNormSplit, and traceDist "
    "(triangle inequality, definiteness, universal CPTP data processing, spectral_traceNormSplit); "
    "(2) IncompatibleObservables (Cap 1 / R2.1): intrinsic Pauli (X, Z) joint-POVM impossibility "
    "pauli_xz_no_joint_povm without diagSupport, exact Luders non-disturbance characterization "
    "luders_nondisturb_iff_commute, Robertson uncertainty & saturation, commuting joint Born laws "
    "commuting_observables_joint_dist, and classical_vs_quantum_incompatibility_contrast; "
    "(3) SubalgebraBoundary (Cap 2 / R2.2): Type I block subalgebra localSubalgebra, endogenous "
    "commutant typeI_commutant_eq, double-commutant typeI_double_commutant, center/edge-mode algebra "
    "typeI_center_eq_span_centralProj, CPTP conditional expectations condExpChannel & "
    "commutantCondExpChannel, classical sector law edgeLaw, separated-port OpenComponents "
    "inducedLocalComponent & inducedCommutantComponent glued via OpenComponent.compose, "
    "commutant_drain_blind_to_local, widening_subalgebra_heals_blindness, 8x8 two-sector witness, "
    "and n_alpha=1 commutative specialization; "
    "(4) BellBlindness (Cap 3 / R3.3): Bell states Phi+/Phi- with identical I_2/2 local marginals, "
    "identical Z x Z joint law diagLift fairBool, global orthogonality & traceDist = 1, "
    "lhv_chsh_le_two & separable_chsh_le_two <= 2 vs Tsirelson 2*sqrt(2) > 2, non-separability "
    "bell_not_separable, and three_layer_blindness_separation; "
    "(5) PetzRecovery (Cap 4 / R3.4): Kraus Petz transpose channel petzChannel, petz_is_cptp, "
    "petz_fixes_reference, unitary & sector-local conditional-expectation exact recovery, "
    "amplitude-damping non-recovery witness, Barnum-Knill bound barnum_knill_petz_bound & strict "
    "suboptimality witness, quantum chi2_1 Schur-complement DPI & traceNorm_sq_le_chi2, "
    "continuous_chi2_headroom_margin, classical_pinsker, classical_bayes_petz_recovery_bound, "
    "kl_zero_exact_reversibility, kl_loss_margin_transfer, and oplax_paced_petz_summary; "
    "(6) QuantumCommutativeBridge (R4): diagState_traceDist_eq_tvDist, diagState_chi2_eq_pearson, "
    "kernelToKraus_apply_diag, petz_specializes_to_bayes, diagonal_state_obeys_chsh_two, "
    "commutative_subalgebra_induced_openComponent, and three_layer_operator_synthesis."
)


def require(cond: bool, msg: object) -> None:
    """-O-safe runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def code_only(source: str) -> str:
    """Strip Lean comments and string literals while preserving line structure (-O-safe)."""
    output, i, depth, quoted = [], 0, 0, False
    n = len(source)
    while i < n:
        pair, char = source[i:i + 2], source[i]
        if depth:
            if pair == "/-":
                depth += 1
                output.append("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                output.append("  ")
                i += 2
            else:
                output.append("\n" if char == "\n" else " ")
                i += 1
        elif quoted:
            if char == "\\" and i + 1 < n:
                output.append("  ")
                i += 2
            else:
                quoted = char != '"'
                output.append("\n" if char == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            output.append("  ")
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            end = n if end == -1 else end
            output.append(" " * (end - i))
            i = end
        elif char == '"':
            quoted = True
            output.append(" ")
            i += 1
        else:
            output.append(char)
            i += 1
    require(not depth and not quoted, "Unclosed source comment or string literal")
    return "".join(output)


SCOPE_OPEN = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*(\S*)")
MUTUAL_OPEN = re.compile(r"^\s*mutual\s*$")
SCOPE_END = re.compile(r"^\s*end(?:\s+\S+)?\s*$")
DECLARATION = re.compile(
    r"^\s*(?:open\b.*?\bin\s+)?"
    r"((?:(?:@\[[^\]]*\]|private|protected|noncomputable|partial|nonrec|unsafe|scoped|local)\s*)*)"
    r"(theorem|def|abbrev|structure|inductive|instance)\b(.*)$"
)
DECLARED_NAME = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")


def scan_module(name: str, data: bytes, allow_empty: bool = False) -> dict:
    """Scan a Lean module for declarations and style compliance (-O-safe)."""
    source = data.decode("utf-8")
    code = code_only(source)
    escape = re.search(
        r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|debug\.skipKernelTC",
        code,
    )
    require(escape is None, (name, "Proof escape or forbidden token in source", escape.group(0) if escape else None))
    bad_kw = re.search(r"\b(?:lemma|class)\b", code)
    require(bad_kw is None, (name, "Disallowed declaration keyword (lemma/class)", bad_kw.group(0) if bad_kw else None))

    body_without_imports = re.sub(r"^import\s+.+$", "", code, flags=re.M).strip()
    if not body_without_imports:
        require(allow_empty, (name, "Module has no declarations"))
        return {"declarations": [], "private": [], "unnamed_instances": []}

    scopes, named, private, unnamed = [], [], [], []
    for number, line in enumerate(code.splitlines(), 1):
        scope = SCOPE_OPEN.match(line)
        if scope:
            scopes.append((scope[1], scope[2]))
            continue
        if MUTUAL_OPEN.match(line):
            scopes.append(("mutual", ""))
            continue
        if SCOPE_END.match(line):
            require(bool(scopes), (name, "Unmatched end", number, line))
            scopes.pop()
            continue
        declaration = DECLARATION.match(line)
        if not declaration:
            continue
        modifiers, kind, rest = declaration[1], declaration[2], declaration[3].strip()
        if kind == "instance":
            rest = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", rest)
        decl_name = DECLARED_NAME.match(rest)
        if not decl_name:
            require(kind == "instance", (name, "Declaration missing name", number, line))
            unnamed.append(number)
            continue
        ident = decl_name[0].split(".{")[0].rstrip(".")
        if ident.startswith("_root_."):
            full = ident[len("_root_."):]
        else:
            prefix = ".".join(n for k, n in scopes if k == "namespace" and n)
            full = prefix + "." + ident if prefix else ident
        (private if re.search(r"\bprivate\b", modifiers) else named).append({"kind": kind, "name": full})

    unclosed = [s for s in scopes if s[0] != "section"]
    require(not unclosed, (name, "Unclosed namespace/mutual scope", unclosed))
    if not allow_empty:
        require(bool(named), (name, "No public declarations found"))
    require(len({item["name"] for item in named}) == len(named), (name, "Duplicate declaration name"))
    require(not private, (name, "Private declarations are forbidden", private))
    require(not unnamed, (name, "Unnamed instances are forbidden", unnamed))

    market = {
        item["name"]: sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
        for item in named
        if item["name"] not in core.MARKET_ALLOWED and (set(core.name_words(item["name"])) & core.MARKET_WORDS)
    }
    require(not market, (name, "Disallowed market words in declaration names", market))
    return {"declarations": named, "private": private, "unnamed_instances": unnamed}


def resolve_lean_binary() -> Path:
    given = os.environ.get("LEAN")
    binary = Path(given).expanduser().resolve() if given else DEFAULT_LEAN
    require(binary.is_file(), ("Lean binary not found", str(binary)))
    return binary


def module_index() -> dict[str, list[Path]]:
    """Combine `lean/` module index with explicit Layer 3 `QuantumOperatorLayer` module paths."""
    index = core.module_index()
    for mod in LAYER3_MODULES:
        path = HERE / (mod.replace(".", "/") + ".lean")
        require(path.is_file(), ("Missing Layer 3 module file", str(path)))
        index[mod] = [path]
    return index


def imports_of_bytes(data: bytes) -> list[str]:
    code = code_only(data.decode("utf-8"))
    return [m.strip() for m in re.findall(r"^import\s+(.+)$", code, re.M) if m.strip() != "Std"]


def closure(index: dict[str, list[Path]], root: str = TARGET) -> list[str]:
    order, seen = [], set()

    def visit(name: str, stack: list[str]) -> None:
        require(name not in stack, ("Import cycle detected", stack + [name]))
        if name in seen or name.split(".")[0] in EXTERNAL:
            return
        paths = index.get(name, [])
        require(len(paths) == 1, ("Module resolution failed", name, [str(p) for p in paths]))
        for dep in imports_of_bytes(paths[0].read_bytes()):
            visit(dep, stack + [name])
        seen.add(name)
        order.append(name)

    visit(root, [])
    return order


def shown(path: Path) -> str:
    return str(path.relative_to(HERE)) if HERE in path.parents else str(path)


def mathlib_path() -> list[Path]:
    project = Path(os.environ.get("SYSTEMS_MATHLIB_PROJECT", str(Path.home() / "repos/生生不息")))
    manifest_file = project / "lake-manifest.json"
    require(manifest_file.is_file(), ("Missing lake-manifest.json", str(manifest_file)))
    manifest = json.loads(manifest_file.read_text())
    packages = project / manifest.get("packagesDir", ".lake/packages")
    mathlib_entry = next((p for p in manifest.get("packages", []) if p.get("name") == "mathlib"), None)
    require(mathlib_entry is not None, "mathlib entry missing from lake-manifest.json")
    require(
        mathlib_entry.get("rev") == MATHLIB_REVISION,
        ("Mathlib revision mismatch in lake-manifest.json", mathlib_entry.get("rev"), MATHLIB_REVISION),
    )
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=packages / "mathlib", text=True).strip()
    require(head == MATHLIB_REVISION, ("Mathlib git HEAD mismatch", head, MATHLIB_REVISION))
    tc = (packages / "mathlib/lean-toolchain").read_text().strip()
    require(tc == TOOLCHAIN, ("Mathlib toolchain mismatch", tc, TOOLCHAIN))
    return [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if (p / ".lake/build/lib/lean").is_dir()]


def check_mathlib_whitelist(sources: dict[str, bytes], mpaths: list[Path]) -> dict[str, list[str]]:
    """Verify every Mathlib import in Layer 3 is prebuilt and not on the unbuilt forbidden list."""
    used: dict[str, list[str]] = {}
    for mod in LAYER3_MODULES:
        m_imports = [imp for imp in imports_of_bytes(sources[mod]) if imp.split(".")[0] in EXTERNAL]
        for imp in m_imports:
            require(
                not any(imp == bad or imp.startswith(bad) for bad in FORBIDDEN_UNBUILT_MATHLIB),
                (mod, "Forbidden unbuilt Mathlib import", imp),
            )
            if imp.split(".")[0] == "Mathlib":
                rel = imp.replace(".", "/") + ".olean"
                require(
                    any((base / rel).is_file() for base in mpaths),
                    (mod, "Mathlib .olean not prebuilt on mathlib_path", imp),
                )
        used[mod] = m_imports
    return used


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Verify QuantumOperatorLayer Lean 4 package (-O-safe).")
    parser.add_argument(
        "--with-countermodels",
        action="store_true",
        help="Also run verify_countermodels.py and record its exit status in the receipt.",
    )
    args = parser.parse_args(argv)

    toolchain_file = HERE / "lean-toolchain"
    require(toolchain_file.is_file(), ("Missing lean-toolchain", str(toolchain_file)))
    require(
        toolchain_file.read_text().strip() == TOOLCHAIN,
        ("lean-toolchain mismatch", toolchain_file.read_text().strip(), TOOLCHAIN),
    )

    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    receipt_path, runs = core.output_paths(RECEIPT, RETAINED)
    retained = runs / stamp
    retained.mkdir(parents=True, exist_ok=False)

    index = module_index()
    order = closure(index, TARGET)
    for mod in LAYER3_MODULES:
        require(mod in order, ("Layer 3 module missing from import closure", mod))

    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}
    helper_paths = [Path(__file__).resolve(), LEAN_ROOT / "becoming/check_becoming.py"]
    helpers = {p.name: p.read_bytes() for p in helper_paths}
    commit, held = core.held_in_main(
        {**{p: helpers[p.name] for p in helper_paths}, **{paths[name]: sources[name] for name in order}}
    )
    copied = {p.name: helpers[p.name] for p in helper_paths if p not in held}
    copied.update({name + ".lean": sources[name] for name in order if paths[name] not in held})
    for fname, data in copied.items():
        (retained / fname).write_bytes(data)

    digest = core.audit_support.digest
    receipt: dict[str, object] = {
        "status": "checking",
        "utc": stamp,
        "toolchain": TOOLCHAIN,
        "mathlib_revision": MATHLIB_REVISION,
        "python_optimize": not __debug__,
        "retained_run": shown(retained),
        "target_module": TARGET,
        "bridge_module": TARGET,
        "layer3_modules": LAYER3_MODULES,
        "compile_order": order,
        "source_paths": {name: str(paths[name].relative_to(LEAN_ROOT)) for name in order},
        "source_sha256": {name: digest(data) for name, data in sources.items()},
        "checker_sha256": {name: digest(data) for name, data in helpers.items()},
        "source_commit": {"main": commit, "copied": sorted(copied)},
        "scope": SCOPE,
    }
    steps: dict[str, object] = {
        "cache": str(core.CACHE),
        "fresh": core.FRESH,
        "ran": [],
        "reused": {},
        "keys": {},
    }
    receipt["lean_steps"] = steps

    try:
        core_closure = closure(index, "Becoming")
        for mod in LAYER3_MODULES:
            require(mod not in core_closure, ("Frozen Becoming core imports Layer 3 module", mod))

        inherited = [name for name in order if name not in LAYER3_MODULES]
        receipts = core.passed_receipts(exclude=(RECEIPT, RETAINED, receipt_path, runs))
        matches = {}
        for name in inherited:
            found = core.receipts_for(name, paths[name], receipt["source_sha256"][name], receipts)
            require(bool(found), ("Inherited module has no passed receipt for its current bytes", name))
            matches[name] = found
        receipt["inherited_receipts"] = matches

        mpaths = mathlib_path()
        receipt["mathlib_imports"] = check_mathlib_whitelist(sources, mpaths)

        scans = {
            mod: scan_module(mod, sources[mod], allow_empty=(mod == TARGET))
            for mod in LAYER3_MODULES
        }
        registries = {mod: scans[mod]["declarations"] for mod in LAYER3_MODULES}

        lean_bin = resolve_lean_binary()
        receipt["lean_binary_sha256"] = digest(lean_bin.read_bytes())
        context = [TOOLCHAIN, receipt["lean_binary_sha256"], MATHLIB_REVISION]
        keys = core.module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": str(retained)}

        with tempfile.TemporaryDirectory(prefix="quantum-operator-layer-") as scratch:
            work = Path(scratch)
            env = {**os.environ, "LEAN_PATH": ":".join([str(work)] + [str(p) for p in mpaths])}

            def run(lean_args: list[str], log: str, key: str | None = None,
                    outputs: tuple[str, ...] = (), driver: str | None = None) -> str:
                out_paths = [work / out for out in outputs]
                if key:
                    steps["keys"][log] = key
                found = core.reuse(key, out_paths) if key else None
                if found:
                    output, steps["reused"][log] = found
                    return output
                with core.step_lock(key) if key else nullcontext(lambda: None) as beat:
                    found = core.reuse(key, out_paths) if key else None
                    if found:
                        output, steps["reused"][log] = found
                        return output
                    if driver:
                        (retained / driver).write_bytes((work / driver).read_bytes())
                    with core.lean_slot(beat):
                        proc = subprocess.run(
                            [str(lean_bin)] + lean_args,
                            cwd=work,
                            env=env,
                            text=True,
                            stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT,
                            timeout=TIMEOUT,
                        )
                    (retained / log).write_text(proc.stdout)
                    require(proc.returncode == 0, (log, proc.stdout))
                    require(re.search(r"\b(?:error|warning):", proc.stdout) is None, (log, proc.stdout))
                    steps["ran"].append(log)
                    if key:
                        core.store(key, out_paths, proc.stdout, origin)
                    return proc.stdout

            receipt["lean_version"] = run(["--version"], "version.log").strip()
            require("version 4.30.0-rc2" in str(receipt["lean_version"]), receipt["lean_version"])

            for name, data in sources.items():
                target = work / core.source_file(name)
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)

            audited_mods = [mod for mod in LAYER3_MODULES if registries[mod]]
            audits: dict[str, str] = {}
            sigs: dict[str, str] = {}
            for mod in audited_mods:
                flat = mod.replace(".", "")
                audit_text = f"import {mod}\n" + "".join(
                    f"#print axioms {d['name']}\n" for d in registries[mod]
                )
                sig_text = f"import {mod}\n" + "".join(
                    f"#check @{d['name']}\n" for d in registries[mod] if d["kind"] == "theorem"
                )
                audits[mod] = audit_text
                sigs[mod] = sig_text
                (work / (flat + "AxiomAudit.lean")).write_text(audit_text)
                (work / (flat + "Signatures.lean")).write_text(sig_text)

            def compile_step(name: str):
                olean = core.source_file(name)[:-5] + ".olean"
                return lambda: run(
                    ["-o", olean, core.source_file(name)],
                    name + ".log",
                    key=keys[name],
                    outputs=(olean,),
                )

            def driver_step(mod: str, label: str, text: str):
                flat = mod.replace(".", "")
                driver = flat + label + ".lean"
                log = flat + label + ".log"
                return lambda: run(
                    [driver],
                    log,
                    key=core.step_key(context, driver, text.encode(), keys),
                    driver=driver,
                )

            tasks = {
                "compile " + name: (
                    ["compile " + m for m in imports_of_bytes(sources[name]) if m in keys],
                    compile_step(name),
                )
                for name in order
            }
            for mod in audited_mods:
                tasks["audit " + mod] = (["compile " + mod], driver_step(mod, "AxiomAudit", audits[mod]))
                tasks["signatures " + mod] = (["compile " + mod], driver_step(mod, "Signatures", sigs[mod]))

            sequence = (
                ["version.log"]
                + [name + ".log" for name in order]
                + [mod.replace(".", "") + "AxiomAudit.log" for mod in audited_mods]
                + [mod.replace(".", "") + "Signatures.log" for mod in audited_mods]
            )
            try:
                outputs = core.run_graph(tasks)
            finally:
                core.in_serial_order(steps, sequence)

        module_records = []
        for mod in LAYER3_MODULES:
            registry = registries[mod]
            dependencies: dict[str, list[str]] = {}
            if mod in audited_mods:
                output = outputs["audit " + mod]
                for item in registry:
                    dname = item["name"]
                    if f"'{dname}' does not depend on any axioms" in output:
                        dependencies[dname] = []
                        continue
                    found = re.search(r"'" + re.escape(dname) + r"' depends on axioms: \[([^\]]*)\]", output)
                    require(found is not None, (mod, dname, output))
                    axioms = sorted(a.strip() for a in found.group(1).split(",") if a.strip())
                    require(set(axioms) <= STANDARD_AXIOMS, (mod, dname, axioms))
                    dependencies[dname] = axioms
            module_records.append(
                {
                    "module": mod,
                    "layer": "periphery-layer3",
                    "theorems": sum(d["kind"] == "theorem" for d in registry),
                    "declarations": registry,
                    "axiom_dependencies": dependencies,
                    "kernel_checked": True,
                }
            )

        receipt["source_unchanged_during_check"] = all(
            paths[name].read_bytes() == data for name, data in sources.items()
        )
        require(bool(receipt["source_unchanged_during_check"]), "Source changed; only snapshot checked")
        receipt["modules"] = module_records

        if args.with_countermodels:
            cm_script = HERE / "verify_countermodels.py"
            require(cm_script.is_file(), ("Missing verify_countermodels.py", str(cm_script)))
            cm_cmd = [sys.executable, "-B"] + (["-O"] if not __debug__ else []) + [str(cm_script)]
            cm_proc = subprocess.run(
                cm_cmd,
                cwd=HERE,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=TIMEOUT,
            )
            (retained / "countermodels.log").write_text(cm_proc.stdout)
            require(cm_proc.returncode == 0, ("verify_countermodels.py failed", cm_proc.stdout))
            receipt["countermodels_checked"] = True
            receipt["countermodels_exit"] = cm_proc.returncode
        else:
            receipt["countermodels_checked"] = False

        receipt["artifact_sha256"] = {
            p.name: digest(p.read_bytes()) for p in sorted(retained.iterdir()) if p.is_file()
        }
        receipt["status"] = "passed"
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)
        raise
    finally:
        serialized = json.dumps(receipt, indent=2, ensure_ascii=False) + "\n"
        (retained / "verification.json").write_text(serialized)
        receipt_path.write_text(serialized)

    all_axioms = sorted(
        {a for r in receipt["modules"] for aa in r["axiom_dependencies"].values() for a in aa}
    )
    print(
        json.dumps(
            {
                "status": receipt["status"],
                "python_optimize": receipt["python_optimize"],
                "modules": {r["module"]: len(r["declarations"]) for r in receipt["modules"]},
                "total_theorems": sum(r["theorems"] for r in receipt["modules"]),
                "total_declarations": sum(len(r["declarations"]) for r in receipt["modules"]),
                "axioms": all_axioms,
                "inherited_modules": len(inherited),
                "countermodels_checked": receipt["countermodels_checked"],
                "lean_steps_run": len(steps["ran"]),
                "lean_steps_reused": len(steps["reused"]),
                "receipt": str(receipt_path),
            }
        )
    )


if __name__ == "__main__":
    main()
