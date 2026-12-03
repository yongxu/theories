#!/usr/bin/env python3
"""Check the unified Mathlib universal process kernel package `UniversalKernel`.

AI-written (Phase C2, 27 November 2026).

`UniversalKernel` (`Tier 0b`, layer `L0-universal`, package `BecomingUniversal`) spans
`Becoming.Frame` (`Tier 0a`), `Becoming.SeamLoop` / `Becoming.MasterSpine` (`L1`),
`ObservationalFidelity` / `BecomingReals` (`L2`), and `QuantumOperatorLayer` (`L3`) under
unified `leanprover/lean4:v4.30.0-rc2` and pinned Mathlib.

This checker is strictly `-O`-safe (zero `assert` statements for verification checks;
every invariant uses explicit runtime `require(...)`). Every transitive inherited module
must match a passed receipt, every declaration across `UniversalKernel.{Base,UniversalLaws,
ClassicalitySeparations,Instances}` and root `UniversalKernel` must have `#print axioms` inside
`{"propext", "Classical.choice", "Quot.sound"}`, every theorem must pass `#check @<decl>`,
and source files must contain zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/
`implemented_by`/`debug.skipKernelTC`/`private`/`lemma`/`class`/unnamed `instance`/forbidden
market words.
"""
from __future__ import annotations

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
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
sys.path.insert(0, str(LEAN_ROOT / "becoming"))
import check_becoming as core  # noqa: E402
import module_checker as mc  # noqa: E402

TARGET = "UniversalKernel"
UNIVERSAL_MODULES = [
    "UniversalKernel.Base",
    "UniversalKernel.UniversalLaws",
    "UniversalKernel.ClassicalitySeparations",
    "UniversalKernel.Instances",
    "UniversalKernel",
]
QOL_ROOT = LEAN_ROOT / "quantum-operator-layer"
QOL_MODULES = [
    "QuantumOperatorLayer.QuantumOperatorBase",
    "QuantumOperatorLayer.IncompatibleObservables",
    "QuantumOperatorLayer.SubalgebraBoundary",
    "QuantumOperatorLayer.BellBlindness",
    "QuantumOperatorLayer.PetzRecovery",
    "QuantumOperatorLayer.QuantumCommutativeBridge",
    "QuantumOperatorLayer.EvaluativeFirewallBridge",
    "QuantumOperatorLayer",
]
OPERATIONAL_SPACE_ROOT = LEAN_ROOT / "operational-space"
OPERATIONAL_SPACE_MODULES = [
    "OperationalSpace.RealScale",
    "OperationalSpace.Base",
    "OperationalSpace.Classicality",
    "OperationalSpace.DonskerVaradhan",
    "OperationalSpace.WillemsDissipative",
    "OperationalSpace.PureMarginalFactorization",
    "OperationalSpace.Models.ClassicalL2",
    "OperationalSpace.Models.QuantumL3",
    "OperationalSpace",
]
RECEIPT = HERE / "universal-kernel-verification.json"
RETAINED = HERE / "universal-kernel-checks"
TOOLCHAIN = mc.TOOLCHAIN
DEFAULT_LEAN = mc.DEFAULT_LEAN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION
EXTERNAL = {"Init", "Std", "Lean", "Mathlib"}
STANDARD_AXIOMS = mc.STANDARD_AXIOMS
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "900"))

SCOPE = (
    "UniversalKernel (Tier 0b, downward-inverted onto Core Kernel II OperationalSpace & L0): "
    "substrate-independent AdmissibleMap, Distinguishability -> L0 QuasiDist over realOrderedScale, "
    "IsNonExpansiveDPI / IsContractiveMap (dpi_id / dpi_comp / dpi_iter derived directly from "
    "OperationalSpace.Base and 0-axiom Becoming.Viability), constructive ContractiveTube -> "
    "Becoming.Viability.ScaleTube -> Becoming.Viability.Certificate derivation, L3 SubalgebraBoundary "
    "commutant-drain viability split & widening calling Tier 0a Becoming.agree_refutes_factorizing_cert "
    "and Becoming.widening_heals_pair_breaks_agree, standalone MetaethicalFirewallWitness grounded in "
    "Becoming.dynamicsLaw_cannot_entail_unrestricted, four separated Tier +1 predicates joined to "
    "OperationalSpace's matrix-free four (JointPOVMCompatiblePair iff JointEffectCompatible on effect "
    "matrices through QuantumL3.jointEffectCompatible_iff_psd_table; ProjectiveNonDisturbing gives "
    "InstrumentNonDisturbing of QuantumL3.ludersInstrument, with l3_pauliZ_not_nondisturbing the "
    "contrapositive of l3_pauliZ_instrument_disturbs; CHSHBounded gives UniversalBellLocality, with "
    "l3_separable_bell_local a call of l3_chsh_separable_vs_entangled; UniversalBroadcastable iff "
    "StateBroadcastable on every state, with l3_no_universal_quantum_cloning a call of "
    "QuantumL3.l3_no_cloning_zeroQubit_plusState from OperationalSpace.no_cloning_of_product_dist_expansion), "
    "and L1/L2/L3 instances backed directly by OperationalSpace.Models.{ClassicalL2,QuantumL3} "
    "(l2_kernel_tv_dpi_via_operational_space, compatibility wrapper l2_kernel_tv_dpi_from_quantum, "
    "l3_kraus_obeys_dpi, and l3_mixDensity_contractive a case of OperationalSpace.baseDist_mixState_le)."
)

SCOPE_OPEN = re.compile(r"^\s*(namespace|section)\s+([^\s]+)")
MUTUAL_OPEN = re.compile(r"^\s*mutual\b")
SCOPE_END = re.compile(r"^\s*end(?:\s+([^\s]+))?\s*$")
DECLARATION = re.compile(
    r"^\s*((?:(?:noncomputable|protected|private|unsafe|partial|scoped|local|@[A-Za-z0-9_.]+(?:\s+[^\s]+)*)\s+)*)"
    r"(theorem|def|abbrev|structure|inductive|instance|opaque)\b(.*)$"
)
DECLARED_NAME = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")


def require(cond: bool, msg: object) -> None:
    """-O-safe runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def code_only(source: str) -> str:
    """Strip Lean comments and string literals while preserving line structure (-O-safe)."""
    output, i, depth, quoted = [], 0, 0, False
    n = len(source)
    while i < n:
        ch = source[i]
        nxt = source[i : i + 2]
        if depth > 0:
            if nxt == "/-":
                depth += 1
                output.append("  ")
                i += 2
            elif nxt == "-/":
                depth -= 1
                output.append("  ")
                i += 2
            else:
                output.append("\n" if ch == "\n" else " ")
                i += 1
        elif quoted:
            if ch == "\\" and i + 1 < n:
                output.append("  ")
                i += 2
            else:
                if ch == '"':
                    quoted = False
                output.append("\n" if ch == "\n" else " ")
                i += 1
        elif nxt == "/-":
            depth = 1
            output.append("  ")
            i += 2
        elif nxt == "--":
            while i < n and source[i] != "\n":
                output.append(" ")
                i += 1
        elif ch == '"':
            quoted = True
            output.append(" ")
            i += 1
        else:
            output.append(ch)
            i += 1
    return "".join(output)


def module_index() -> dict[str, list[Path]]:
    """The `lean/` module index; each listed `UniversalKernel.*`, `QuantumOperatorLayer.*` and `OperationalSpace.*` module resolves to its one file."""
    index = core.module_index()
    for mod in UNIVERSAL_MODULES:
        path = HERE / (mod.replace(".", "/") + ".lean")
        require(path.is_file(), ("Missing UniversalKernel module file", str(path)))
        require(index.get(mod) == [path], ("UniversalKernel module not resolved to its one file", mod, [str(p) for p in index.get(mod, [])]))
    for mod in QOL_MODULES:
        path = QOL_ROOT / (mod.replace(".", "/") + ".lean")
        require(path.is_file(), ("Missing QuantumOperatorLayer module file", str(path)))
        require(index.get(mod) == [path], ("QuantumOperatorLayer module not resolved to its one file", mod, [str(p) for p in index.get(mod, [])]))
    for mod in OPERATIONAL_SPACE_MODULES:
        path = OPERATIONAL_SPACE_ROOT / (mod.replace(".", "/") + ".lean")
        require(path.is_file(), ("Missing OperationalSpace module file", str(path)))
        require(index.get(mod) == [path], ("OperationalSpace module not resolved to its one file", mod, [str(p) for p in index.get(mod, [])]))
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


def scan_module(name: str, data: bytes) -> dict:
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
    # The root `UniversalKernel` is an import-only umbrella since row NPC retired its conjunction:
    # it may hold no declaration only if every line of its code (comments stripped) is an import.
    import_only = all(line.strip().startswith("import ") for line in code.splitlines() if line.strip())
    require(bool(named) or (name == TARGET and import_only), (name, "No public declarations found"))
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


def shown(path: Path) -> str:
    return str(path.relative_to(HERE)) if HERE in path.parents else str(path)


def main() -> None:
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out_receipt, out_runs = core.output_paths(RECEIPT, RETAINED)
    retained = out_runs / stamp
    retained.mkdir(parents=True, exist_ok=False)

    index = module_index()
    order = closure(index, TARGET)
    for mod in UNIVERSAL_MODULES:
        require(mod in order, ("UniversalKernel module missing from import closure", mod))

    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}
    helper_paths = [
        Path(__file__).resolve(),
        LEAN_ROOT / "module_checker.py",
        LEAN_ROOT / "becoming/check_becoming.py",
        LEAN_ROOT / "audit_support.py",
    ]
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
        "architecture_layer": "L0-universal",
        "package": "BecomingUniversal",
        "python_optimize": not __debug__,
        "retained_run": shown(retained),
        "target_module": TARGET,
        "bridge_module": TARGET,
        "universal_modules": UNIVERSAL_MODULES,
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
        for mod in UNIVERSAL_MODULES:
            require(mod not in core_closure, ("Frozen Becoming core imports UniversalKernel module", mod))

        inherited = [name for name in order if name not in UNIVERSAL_MODULES]
        receipts = core.passed_receipts(exclude=(RECEIPT, RETAINED, out_receipt, out_runs))
        matches = {}
        for name in inherited:
            found = core.receipts_for(name, paths[name], receipt["source_sha256"][name], receipts)
            require(bool(found), ("Inherited module has no passed receipt for its current bytes", name))
            matches[name] = found
        receipt["inherited_receipts"] = matches

        mpaths = mc.mathlib_path(MATHLIB_REVISION, TOOLCHAIN)
        scans = {mod: scan_module(mod, sources[mod]) for mod in UNIVERSAL_MODULES}
        registries = {mod: scans[mod]["declarations"] for mod in UNIVERSAL_MODULES}

        command, lean_bin, receipt["lean_resolution"] = core.resolve_lean(HERE, TOOLCHAIN, DEFAULT_LEAN)
        receipt["lean_binary_sha256"] = digest(lean_bin.read_bytes())
        context = [TOOLCHAIN, receipt["lean_binary_sha256"], MATHLIB_REVISION]
        keys = core.module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": str(retained)}

        with tempfile.TemporaryDirectory(prefix="universal-kernel-") as scratch:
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
                            command + lean_args,
                            cwd=work,
                            env=env,
                            text=True,
                            stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT,
                            timeout=TIMEOUT,
                        )
                    (retained / log).write_text(proc.stdout, encoding="utf-8")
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

            audits: dict[str, str] = {}
            sigs: dict[str, str] = {}
            for mod in UNIVERSAL_MODULES:
                flat = mod.replace(".", "")
                audit_text = f"import {mod}\n" + "".join(
                    f"#print axioms {d['name']}\n" for d in registries[mod]
                )
                sig_text = f"import {mod}\n" + "".join(
                    f"#check @{d['name']}\n" for d in registries[mod] if d["kind"] == "theorem"
                )
                audits[mod] = audit_text
                sigs[mod] = sig_text
                (work / (flat + "AxiomAudit.lean")).write_text(audit_text, encoding="utf-8")
                (work / (flat + "Signatures.lean")).write_text(sig_text, encoding="utf-8")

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
            for mod in UNIVERSAL_MODULES:
                tasks["audit " + mod] = (["compile " + mod], driver_step(mod, "AxiomAudit", audits[mod]))
                tasks["signatures " + mod] = (["compile " + mod], driver_step(mod, "Signatures", sigs[mod]))

            sequence = (
                ["version.log"]
                + [name + ".log" for name in order]
                + [mod.replace(".", "") + "AxiomAudit.log" for mod in UNIVERSAL_MODULES]
                + [mod.replace(".", "") + "Signatures.log" for mod in UNIVERSAL_MODULES]
            )
            try:
                outputs = core.run_graph(tasks)
            finally:
                core.in_serial_order(steps, sequence)

        module_records = []
        # Place root module `UniversalKernel` alongside all submodules with exact `name in registry`.
        for mod in UNIVERSAL_MODULES:
            registry = registries[mod]
            output = outputs["audit " + mod]
            dependencies: dict[str, list[str]] = {}
            for item in registry:
                dname = item["name"]
                if f"'{dname}' does not depend on any axioms" in output:
                    dependencies[dname] = []
                    continue
                found = re.search(r"'" + re.escape(dname) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
                require(found is not None, (mod, dname, output))
                axioms = sorted(a.strip() for a in found.group(1).split(",") if a.strip())
                require(set(axioms) <= set(STANDARD_AXIOMS), (mod, dname, axioms))
                dependencies[dname] = axioms
            module_records.append(
                {
                    "module": mod,
                    "layer": "L0-universal",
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
        receipt["artifact_sha256"] = {
            p.name: digest(p.read_bytes()) for p in sorted(retained.iterdir()) if p.is_file()
        }
        receipt["status"] = "passed"
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)
        raise
    finally:
        core.publish_receipt(out_receipt, retained, receipt)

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
                "lean_steps_run": len(steps["ran"]),
                "lean_steps_reused": len(steps["reused"]),
                "receipt": str(out_receipt),
            }
        )
    )


if __name__ == "__main__":
    main()
