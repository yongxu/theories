#!/usr/bin/env python3
"""Verify the three-layer `GenerativeViability` Lean 4 package (-O-safe).

AI-written (Stage 2B, 27 November 2026) on branch `feat/generative-viability-core-20261127`.

Compiles and audits all eleven modules of `GenerativeViability`:
- `GenerativeViability.Core` (`L1`: `Init` + frozen `Becoming.*`, zero Mathlib imports, strictly 0 axioms)
- the five reading modules `GenerativeViability.{ReserveCoupledReading, HoldBeforeSteering,
  RefinedReadingPartitions, CoRegulationAndNetworks, PlanTransferAndOptions}` (`L1`: `Init` + `Becoming.*` +
  `Core` and earlier reading modules, zero Mathlib imports, strictly 0 axioms; split on 30 November 2026, row NPF)
- `GenerativeViability.NonPossessiveSupport` (`L1`: `Init` + `Becoming.*` + `Core`, zero Mathlib imports, strictly 0 axioms)
- `GenerativeViability.ContinuousFEPBridge` (`L2`: Mathlib + `ObservationalFidelity` +
  `FreeEnergyReals` + `ExpectedFreeEnergyReals`, axioms within `{propext, Classical.choice, Quot.sound}`)
- `GenerativeViability.DynamicSubalgebraBoundary` (`L3`: Mathlib + `QuantumOperatorLayer.*`,
  axioms within `{propext, Classical.choice, Quot.sound}`)
- `GenerativeViability.ReserveCoupledReadingBridges` (`L2`/`L3`: Mathlib + `UniversalKernel.Base` +
  `ContinuousFEPBridge` + `DynamicSubalgebraBoundary`, axioms within `{propext, Classical.choice, Quot.sound}`)
- `GenerativeViability` (root re-export)

Strictly `-O`-safe (zero `assert` statements; all checks use runtime `require(...)`).
Resolves Lean `v4.30.0-rc2` and pinned Mathlib (`lean/.lake/packages` first, falling back
to `SYSTEMS_MATHLIB_PROJECT` / `~/repos/生生不息`), reuses cached `.olean`s from
`~/.cache/becoming-lean/`, checks inherited receipts match current source bytes, verifies
the prebuilt Mathlib `.olean` whitelist (`FORBIDDEN_UNBUILT_MATHLIB`), enforces zero forbidden
tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`,
`debug.skipKernelTC`, `private`, `lemma`, `class`, `opaque`, unnamed `instance`s) and zero
`MARKET_WORDS` in declaration names, runs `#check @<decl>` and `#print axioms` on every
declaration, and writes `generative-viability-verification.json` plus retained artifacts under
`generative-viability-checks/<utc>/verification.json`.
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

TARGET = "GenerativeViability"
CORE_MODULE = "GenerativeViability.Core"
COGNITIVE_CORE_MODULE = "GenerativeViability.ReserveCoupledReading"
HOLD_MODULE = "GenerativeViability.HoldBeforeSteering"
PARTITIONS_MODULE = "GenerativeViability.RefinedReadingPartitions"
COREGULATION_MODULE = "GenerativeViability.CoRegulationAndNetworks"
PLAN_TRANSFER_MODULE = "GenerativeViability.PlanTransferAndOptions"
NON_POSSESSIVE_SUPPORT_MODULE = "GenerativeViability.NonPossessiveSupport"
L2_MODULE = "GenerativeViability.ContinuousFEPBridge"
L3_MODULE = "GenerativeViability.DynamicSubalgebraBoundary"
COGNITIVE_BRIDGE_MODULE = "GenerativeViability.ReserveCoupledReadingBridges"
L1_ZERO_AXIOM_MODULES = {
    CORE_MODULE,
    COGNITIVE_CORE_MODULE,
    HOLD_MODULE,
    PARTITIONS_MODULE,
    COREGULATION_MODULE,
    PLAN_TRANSFER_MODULE,
    NON_POSSESSIVE_SUPPORT_MODULE,
}
PACKAGE_MODULES = [
    CORE_MODULE,
    COGNITIVE_CORE_MODULE,
    HOLD_MODULE,
    PARTITIONS_MODULE,
    COREGULATION_MODULE,
    PLAN_TRANSFER_MODULE,
    NON_POSSESSIVE_SUPPORT_MODULE,
    L2_MODULE,
    L3_MODULE,
    COGNITIVE_BRIDGE_MODULE,
    TARGET,
]
QUANTUM_MODULES = [
    "QuantumOperatorLayer.QuantumOperatorBase",
    "QuantumOperatorLayer.IncompatibleObservables",
    "QuantumOperatorLayer.SubalgebraBoundary",
    "QuantumOperatorLayer.BellBlindness",
    "QuantumOperatorLayer.PetzRecovery",
    "QuantumOperatorLayer.QuantumCommutativeBridge",
    "QuantumOperatorLayer.EvaluativeFirewallBridge",
    "QuantumOperatorLayer",
]
UNIVERSAL_MODULES = [
    "UniversalKernel.Base",
    "UniversalKernel.UniversalLaws",
    "UniversalKernel.ClassicalitySeparations",
    "UniversalKernel.Instances",
    "UniversalKernel",
]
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

RECEIPT = HERE / "generative-viability-verification.json"
RETAINED = HERE / "generative-viability-checks"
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
    "On GenerativeViability (GenerativeViability.Core, the five L1 reading modules GenerativeViability.ReserveCoupledReading, "
    "HoldBeforeSteering, RefinedReadingPartitions, CoRegulationAndNetworks and PlanTransferAndOptions, "
    "GenerativeViability.NonPossessiveSupport, "
    "GenerativeViability.ContinuousFEPBridge, GenerativeViability.DynamicSubalgebraBoundary, "
    "GenerativeViability.ReserveCoupledReadingBridges, and root GenerativeViability) under Lean v4.30.0-rc2: "
    "(1) L1 Core, reading modules & NonPossessiveSupport (0 axioms, Init + Becoming.* only): closed-loop variational cone "
    "floor + V_O(b) + ifaceDraw(O) <= reserve, inductive safety -> Viability.Certificate & Kernel, "
    "universal tension-triggered splitBy concept birth, boundary sweet-spot sandwich & partition optimality, "
    "witness pooling, OpenComponent composition, SharedPoolProcess gates, Rule 9 bridges, "
    "coupled inhibitory hold x HeldForReading + V_O avoidance, bidirectional res <-> s attentional-material "
    "coupling, parametric OrderedEcologySpec/OrderedFlowSpec over OrderedScale, PacedStock/SeamLoop "
    "ThreePhasePlant specialization, Diagonal covering-stock reserve growth, Wave 2-5 cognitive flow & "
    "skill-compilation/coregulation/imagination/option laws, and inhabited witnesses for the core not_entails schemas; "
    "(2) L2 ContinuousFEPBridge & ReserveCoupledReadingBridges (<= standard axioms): viable_kernel_via_slack_refinement, "
    "Fin 3 macro-refinement kernel contraction, dual-branch l2Burden minimax and FreeEnergyReals KL-evidence "
    "equivalence, ExpectedFreeEnergyReals compatibility, parametric l2EcologySpec/l2FlowSpec over "
    "realOrderedScale, Bernoulli Fin T_pre -> Bool CF2 precision-agility tradeoff over R, and Wave 3-5 "
    "plasticity/network-diameter/imagination-horizon sandwiches; "
    "(3) L3 DynamicSubalgebraBoundary & ReserveCoupledReadingBridges (<= standard axioms): operational POVM "
    "subalgebraHeadroom V_A^wc, operational_subalgebra_widening_lowers_burden on (|+>, |->), commutative "
    "reduction to L1 singleton-fiber headroom, l3FlowSpec commuting widening vs. non-commuting Pauli break "
    "via maxDisturbDraw."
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
    r"^\s*(?:(?:open|variable|universe|include|omit)\b.*?\bin\s+)*"
    r"((?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)\s*)*)"
    r"(theorem|def|abbrev|structure|inductive|instance|opaque|class|axiom)\b(.*)$"
)
DECLARED_NAME = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")
STRUCT_DR_SUFFIXES = {
    "mk", "rec", "recOn", "casesOn", "noConfusion", "mk.noConfusion",
}
STRUCT_AUX_SUFFIXES = STRUCT_DR_SUFFIXES | {
    "mk._flat_ctor", "mk.inj", "mk.injEq", "mk.sizeOf_spec",
    "ctorIdx", "noConfusionType", "_sizeOf_1", "_sizeOf_inst",
}
PARENT_AUX_RE = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|match_\d+(?:_\d+)*|eq_\d+|eq_def|_f|_aux_\d+|_sunfold|_unsafe_rec|congr_simp)$"
)


def compiler_private_re(target: str) -> re.Pattern[str]:
    return re.compile(
        rf"^_private\.{re.escape(target)}\.0\.[A-Za-z0-9_.']+\.match_\d+\.(?:eq_\d+|splitter)$"
    )


def audit_environment(
    env_output: str,
    registry: list[dict[str, str]],
    target: str,
    allowed_axioms: set[str],
) -> dict:
    """Verify and reconcile every compiled constant owned by `target` in the Lean environment."""
    comp_priv_re = compiler_private_re(target)
    done = re.search(rf"^ENV_AUDIT_DONE\t{re.escape(target)}\t(\d+)$", env_output, re.M)
    require(done is not None, ("Missing ENV_AUDIT_DONE", target, env_output))
    reported_count = int(done.group(1))
    struct_fields: dict[str, set[str]] = {}
    for sm in re.finditer(
        rf"^ENV_STRUCT\t{re.escape(target)}\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M
    ):
        struct_fields[sm.group(1).strip()] = {
            f.strip() for f in sm.group(2).split(",") if f.strip()
        }
    reg_kinds = {item["name"]: item["kind"] for item in registry}
    env_consts: dict[str, tuple[list[str], bool, bool, bool]] = {}
    all_axioms: set[str] = set()
    struct_inj_eq_propext: list[str] = []
    compiler_priv_count = 0
    for m in re.finditer(
        rf"^ENV_CONST\t{re.escape(target)}\t([^\t\n]+)\t\[([^\]]*)\]\t(true|false)\t(true|false)\t(true|false)$",
        env_output,
        re.M,
    ):
        cname = m.group(1).strip()
        axs = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
        is_inst, has_dr, eq_stem_imp = (
            m.group(3) == "true",
            m.group(4) == "true",
            m.group(5) == "true",
        )
        if "._private." in cname or cname.startswith("_private."):
            require(
                comp_priv_re.fullmatch(cname) is not None and not has_dr and not is_inst,
                ("Private user or unclassified private constant in environment", target, cname),
            )
            compiler_priv_count += 1
        is_struct_inj_eq = (
            not has_dr
            and not is_inst
            and any(
                reg_kinds.get(p) in ("structure", "inductive") and cname == f"{p}.mk.injEq"
                for p in reg_kinds
            )
        )
        if is_struct_inj_eq and axs == ["propext"] and not allowed_axioms:
            struct_inj_eq_propext.append(cname)
        else:
            require(
                set(axs) <= set(allowed_axioms),
                ("Disallowed axiom in environment constant", target, cname, axs, sorted(allowed_axioms)),
            )
            all_axioms.update(axs)
        bad_words = sorted(set(core.name_words(cname)) & core.MARKET_WORDS)
        require(
            not bad_words,
            ("Market word in environment constant", target, cname, bad_words),
        )
        env_consts[cname] = (axs, is_inst, has_dr, eq_stem_imp)
    require(
        len(env_consts) == reported_count and reported_count >= len(registry),
        ("Environment constant count mismatch", target, len(env_consts), reported_count, len(registry)),
    )
    missing_from_env = [item["name"] for item in registry if item["name"] not in env_consts]
    require(not missing_from_env, ("Scanned declarations missing from environment", target, missing_from_env))
    missing_from_registry: list[str] = []
    for cname, (_, is_inst, has_dr, eq_stem_imp) in env_consts.items():
        if is_inst:
            is_size_of = any(
                reg_kinds.get(p) in ("structure", "inductive") and cname == f"{p}._sizeOf_inst"
                for p in reg_kinds
            )
            if not (is_size_of or reg_kinds.get(cname) == "instance"):
                missing_from_registry.append(cname)
                continue
        if has_dr and cname not in reg_kinds:
            struct_dr = any(
                reg_kinds.get(p) in ("structure", "inductive")
                and cname.startswith(p + ".")
                and (
                    cname[len(p) + 1:] in STRUCT_DR_SUFFIXES
                    or cname[len(p) + 1:] in struct_fields.get(p, set())
                )
                for p in reg_kinds
            )
            if not struct_dr:
                missing_from_registry.append(cname)
                continue
        if cname in reg_kinds or comp_priv_re.fullmatch(cname):
            continue
        matched = False
        for p, kind in reg_kinds.items():
            if cname.startswith(p + "."):
                suf = cname[len(p) + 1:]
                if not has_dr and PARENT_AUX_RE.fullmatch(suf):
                    matched = True
                    break
                if kind in ("structure", "inductive") and (
                    suf in STRUCT_AUX_SUFFIXES or suf in struct_fields.get(p, set())
                ):
                    matched = True
                    break
        if not matched:
            ext_eq = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.']*)\.(?:eq_\d+|eq_def|congr_simp)", cname)
            if ext_eq and not has_dr and not is_inst and eq_stem_imp:
                matched = True
        if not matched:
            missing_from_registry.append(cname)
    require(
        not missing_from_registry,
        ("Non-auxiliary environment constants missing from registry", target, missing_from_registry),
    )
    return {
        "module_constants": reported_count,
        "compiler_private_constants": compiler_priv_count,
        "env_axioms": sorted(all_axioms),
        "struct_inj_eq_propext": sorted(struct_inj_eq_propext),
    }


def scan_module(name: str, data: bytes, allow_empty: bool = False) -> dict:
    """Scan a Lean module for declarations and hygiene compliance (-O-safe)."""
    source = data.decode("utf-8")
    user_prefix = "/" + "Users/"
    require(user_prefix not in source, (name, "Hardcoded user home path found in source"))

    code = code_only(source)
    escape = re.search(
        r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|debug\.skipKernelTC",
        code,
    )
    require(escape is None, (name, "Proof escape or forbidden token in source", escape.group(0) if escape else None))
    bad_kw = re.search(r"\b(?:lemma|class|opaque)\b", code)
    require(bad_kw is None, (name, "Disallowed declaration keyword (lemma/class/opaque)", bad_kw.group(0) if bad_kw else None))

    attr_stripped = re.sub(r"@\[[^\]]*\]|\battribute\s*\[[^\]]*\]", " ", code)
    for im in re.finditer(r"\binstance\b", attr_stripped):
        tail = attr_stripped[im.end():].lstrip()
        tail = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", tail)
        iname = DECLARED_NAME.match(tail)
        require(
            iname is not None and not iname[0].startswith((".", ":=")),
            (name, "Unnamed instance declaration in source", attr_stripped[im.start():im.start() + 60]),
        )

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
        if set(core.name_words(item["name"])) & core.MARKET_WORDS
    }
    require(not market, (name, "Disallowed market words in declaration names", market))
    return {"declarations": named, "private": private, "unnamed_instances": unnamed}


def resolve_lean_binary() -> Path:
    given = os.environ.get("LEAN")
    if given:
        binary = Path(given).expanduser().resolve()
        require(binary.is_file(), ("Lean binary not found", str(binary)))
        return binary
    require(DEFAULT_LEAN.is_file(), ("Lean binary not found", str(DEFAULT_LEAN)))
    return DEFAULT_LEAN


def module_index() -> dict[str, list[Path]]:
    """The `lean/` module index; each listed `QuantumOperatorLayer`, `OperationalSpace`, `UniversalKernel` and `GenerativeViability` module resolves to its one file."""
    index = core.module_index()
    qol_root = LEAN_ROOT / "quantum-operator-layer"
    for mod in QUANTUM_MODULES:
        path = qol_root / (mod.replace(".", "/") + ".lean")
        require(path.is_file(), ("Missing QuantumOperatorLayer module file", str(path)))
        require(index.get(mod) == [path], ("QuantumOperatorLayer module not resolved to its one file", mod, [str(p) for p in index.get(mod, [])]))
    os_root = LEAN_ROOT / "operational-space"
    for mod in OPERATIONAL_SPACE_MODULES:
        path = os_root / (mod.replace(".", "/") + ".lean")
        require(path.is_file(), ("Missing OperationalSpace module file", str(path)))
        require(index.get(mod) == [path], ("OperationalSpace module not resolved to its one file", mod, [str(p) for p in index.get(mod, [])]))
    uk_root = LEAN_ROOT / "universal-kernel"
    for mod in UNIVERSAL_MODULES:
        path = uk_root / (mod.replace(".", "/") + ".lean")
        require(path.is_file(), ("Missing UniversalKernel module file", str(path)))
        require(index.get(mod) == [path], ("UniversalKernel module not resolved to its one file", mod, [str(p) for p in index.get(mod, [])]))
    for mod in PACKAGE_MODULES:
        path = HERE / (mod.replace(".", "/") + ".lean")
        require(path.is_file(), ("Missing GenerativeViability module file", str(path)))
        require(index.get(mod) == [path], ("GenerativeViability module not resolved to its one file", mod, [str(p) for p in index.get(mod, [])]))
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


def resolve_mathlib_project() -> Path:
    env_proj = os.environ.get("SYSTEMS_MATHLIB_PROJECT")
    if env_proj:
        return Path(env_proj).expanduser().resolve()
    local_pkgs = LEAN_ROOT / ".lake" / "packages"
    if (LEAN_ROOT / "lake-manifest.json").is_file() and (local_pkgs / "mathlib").is_dir():
        return LEAN_ROOT
    return Path.home() / "repos/生生不息"


def mathlib_path() -> list[Path]:
    project = resolve_mathlib_project()
    manifest_file = project / "lake-manifest.json"
    require(manifest_file.is_file(), ("Missing lake-manifest.json", str(manifest_file)))
    manifest = json.loads(manifest_file.read_text(encoding="utf-8"))
    packages = project / manifest.get("packagesDir", ".lake/packages")
    mathlib_entry = next((p for p in manifest.get("packages", []) if p.get("name") == "mathlib"), None)
    require(mathlib_entry is not None, "mathlib entry missing from lake-manifest.json")
    require(
        mathlib_entry.get("rev") == MATHLIB_REVISION,
        ("Mathlib revision mismatch in lake-manifest.json", mathlib_entry.get("rev"), MATHLIB_REVISION),
    )
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=packages / "mathlib", text=True).strip()
    require(head == MATHLIB_REVISION, ("Mathlib git HEAD mismatch", head, MATHLIB_REVISION))
    tc = (packages / "mathlib/lean-toolchain").read_text(encoding="utf-8").strip()
    require(tc == TOOLCHAIN, ("Mathlib toolchain mismatch", tc, TOOLCHAIN))
    return [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if (p / ".lake/build/lib/lean").is_dir()]


def check_mathlib_whitelist(sources: dict[str, bytes], mpaths: list[Path]) -> dict[str, list[str]]:
    """Verify Core has zero external imports and L2/L3 Mathlib imports are prebuilt & whitelisted."""
    used: dict[str, list[str]] = {}
    for mod in PACKAGE_MODULES:
        m_imports = [imp for imp in imports_of_bytes(sources[mod]) if imp.split(".")[0] in EXTERNAL]
        if mod in L1_ZERO_AXIOM_MODULES:
            require(not m_imports, (mod, "L1 Core, reading and NonPossessiveSupport modules must have zero external/Mathlib imports", m_imports))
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
    parser = argparse.ArgumentParser(description="Verify GenerativeViability Lean 4 package (-O-safe).")
    parser.add_argument(
        "--with-tampers",
        action="store_true",
        help="Also run test_generative_viability_tampers.py and record its exit status.",
    )
    args = parser.parse_args(argv)

    user_prefix = "/" + "Users/"
    require(user_prefix not in Path(__file__).read_text(encoding="utf-8"), "Hardcoded user home path in checker")

    toolchain_file = HERE / "lean-toolchain" if (HERE / "lean-toolchain").is_file() else LEAN_ROOT / "lean-toolchain"
    require(toolchain_file.is_file(), ("Missing lean-toolchain", str(toolchain_file)))
    require(
        toolchain_file.read_text(encoding="utf-8").strip() == TOOLCHAIN,
        ("lean-toolchain mismatch", toolchain_file.read_text(encoding="utf-8").strip(), TOOLCHAIN),
    )

    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    receipt_path, runs = core.output_paths(RECEIPT, RETAINED)
    retained = runs / stamp
    retained.mkdir(parents=True, exist_ok=False)

    index = module_index()
    order = closure(index, TARGET)
    for mod in PACKAGE_MODULES:
        require(mod in order, ("GenerativeViability module missing from import closure", mod))

    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}
    tamper_script = HERE / "test_generative_viability_tampers.py"
    require(tamper_script.is_file(), ("Missing test_generative_viability_tampers.py", str(tamper_script)))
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
        "package_modules": PACKAGE_MODULES,
        "compile_order": order,
        "source_paths": {name: str(paths[name].relative_to(LEAN_ROOT)) for name in order},
        "source_sha256": {name: digest(data) for name, data in sources.items()},
        "checker_sha256": {name: digest(data) for name, data in helpers.items()},
        "tamper_script_sha256": digest(tamper_script.read_bytes()),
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
        for mod in PACKAGE_MODULES:
            require(mod not in core_closure, ("Frozen Becoming core imports GenerativeViability module", mod))

        inherited = [name for name in order if name not in PACKAGE_MODULES]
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
            for mod in PACKAGE_MODULES
        }
        registries = {mod: scans[mod]["declarations"] for mod in PACKAGE_MODULES}

        lean_bin = resolve_lean_binary()
        receipt["lean_binary_sha256"] = digest(lean_bin.read_bytes())
        context = [TOOLCHAIN, receipt["lean_binary_sha256"], MATHLIB_REVISION]
        keys = core.module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": shown(retained)}

        with tempfile.TemporaryDirectory(prefix="generative-viability-") as scratch:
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

            audited_mods = [mod for mod in PACKAGE_MODULES if registries[mod]]
            audits: dict[str, str] = {}
            sigs: dict[str, str] = {}
            for mod in audited_mods:
                flat = mod.replace(".", "")
                audit_text = f"import {mod}\n" + "".join(
                    f"#print axioms {d['name']}\n" for d in registries[mod]
                )
                sig_text = f"import {mod}\n" + "".join(
                    f"#check @{d['name']}\n" for d in registries[mod]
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
            for mod in audited_mods:
                tasks["audit " + mod] = (["compile " + mod], driver_step(mod, "AxiomAudit", audits[mod]))
                tasks["signatures " + mod] = (["compile " + mod], driver_step(mod, "Signatures", sigs[mod]))

            env_mod_list = ", ".join(f"`{m}" for m in PACKAGE_MODULES)
            env_audit_src = (
                f"import Lean\nimport {TARGET}\nopen Lean Elab Command\n\n"
                f"#eval show CommandElabM Unit from do\n"
                f"  let env ← getEnv\n"
                f"  let modules : Array Name := #[{env_mod_list}]\n"
                f"  let mut position : Std.HashMap Nat Nat := {{}}\n"
                f"  for i in [0:modules.size] do\n"
                f"    let m := modules[i]!\n"
                f"    let some idx := env.getModuleIdx? m | throwError m!\"missing module {{m}}\"\n"
                f"    position := position.insert idx.toNat i\n"
                f"  let mut counts : Array Nat := Array.replicate modules.size 0\n"
                f"  for (n, _) in env.constants.map₁.toList do\n"
                f"    if let some idx := env.getModuleIdxFor? n then\n"
                f"      if let some i := position[idx.toNat]? then\n"
                f"        counts := counts.set! i (counts[i]! + 1)\n"
                f"        let axs ← liftCoreM <| Lean.collectAxioms n\n"
                f"        let isInst ← liftCoreM <| Lean.Meta.isInstance n\n"
                f"        let dr ← liftCoreM <| findDeclarationRanges? n\n"
                f"        let eqStemImp := match env.getModuleIdxFor? n.getPrefix with | some pidx => pidx != idx | none => false\n"
                f"        IO.println s!\"ENV_CONST\\t{{modules[i]!}}\\t{{n}}\\t{{axs.toList}}\\t{{isInst}}\\t{{dr.isSome}}\\t{{eqStemImp}}\"\n"
                f"        if let some si := getStructureInfo? env n then\n"
                f"          IO.println s!\"ENV_STRUCT\\t{{modules[i]!}}\\t{{n}}\\t{{si.fieldNames.toList}}\"\n"
                f"  for i in [0:modules.size] do\n"
                f"    IO.println s!\"ENV_AUDIT_DONE\\t{{modules[i]!}}\\t{{counts[i]!}}\"\n"
            )
            env_driver = TARGET + "EnvAudit.lean"
            (work / env_driver).write_text(env_audit_src, encoding="utf-8")
            tasks["env_audit"] = (
                ["compile " + TARGET],
                lambda: run(
                    [env_driver],
                    TARGET + "EnvAudit.log",
                    key=core.step_key(context, env_driver, env_audit_src.encode(), keys),
                    driver=env_driver,
                ),
            )

            sequence = (
                ["version.log"]
                + [name + ".log" for name in order]
                + [mod.replace(".", "") + "AxiomAudit.log" for mod in audited_mods]
                + [mod.replace(".", "") + "Signatures.log" for mod in audited_mods]
                + [TARGET + "EnvAudit.log"]
            )
            try:
                outputs = core.run_graph(tasks)
            finally:
                core.in_serial_order(steps, sequence)

        module_records = []
        layer_map = {
            CORE_MODULE: "layer1-core",
            COGNITIVE_CORE_MODULE: "layer1-cognitive-flow",
            HOLD_MODULE: "layer1-hold-before-steering",
            PARTITIONS_MODULE: "layer1-refined-reading-partitions",
            COREGULATION_MODULE: "layer1-coregulation-and-networks",
            PLAN_TRANSFER_MODULE: "layer1-plan-transfer-and-options",
            NON_POSSESSIVE_SUPPORT_MODULE: "layer1-non-possessive-support",
            L2_MODULE: "layer2-fep-bridge",
            L3_MODULE: "layer3-subalgebra-boundary",
            COGNITIVE_BRIDGE_MODULE: "layer2-3-cognitive-bridges",
            TARGET: "root-reexport",
        }
        env_audit_out = outputs["env_audit"]
        for mod in PACKAGE_MODULES:
            registry = registries[mod]
            dependencies: dict[str, list[str]] = {}
            allowed = set() if mod in L1_ZERO_AXIOM_MODULES else STANDARD_AXIOMS
            env_summary = audit_environment(env_audit_out, registry, mod, allowed)
            if mod in audited_mods:
                output = outputs["audit " + mod]
                for item in registry:
                    dname = item["name"]
                    if f"'{dname}' does not depend on any axioms" in output:
                        dependencies[dname] = []
                        continue
                    found = re.search(r"'" + re.escape(dname) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
                    require(found is not None, (mod, dname, output))
                    axioms = sorted(a.strip() for a in found.group(1).split(",") if a.strip())
                    require(set(axioms) <= allowed, (mod, dname, axioms, sorted(allowed)))
                    dependencies[dname] = axioms
            module_records.append(
                {
                    "module": mod,
                    "layer": layer_map[mod],
                    "theorems": sum(d["kind"] == "theorem" for d in registry),
                    "declarations": registry,
                    "axiom_dependencies": dependencies,
                    "allowed_axioms": sorted(allowed),
                    "env_audit": env_summary,
                    "kernel_checked": True,
                }
            )

        receipt["source_unchanged_during_check"] = all(
            paths[name].read_bytes() == data for name, data in sources.items()
        )
        require(bool(receipt["source_unchanged_during_check"]), "Source changed; only snapshot checked")
        receipt["modules"] = module_records

        if args.with_tampers:
            tamper_script = HERE / "test_generative_viability_tampers.py"
            require(tamper_script.is_file(), ("Missing test_generative_viability_tampers.py", str(tamper_script)))
            t_cmd = [sys.executable, "-B"] + (["-O"] if not __debug__ else []) + [str(tamper_script)]
            t_proc = subprocess.run(
                t_cmd,
                cwd=HERE,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=TIMEOUT,
            )
            (retained / "tampers.log").write_text(t_proc.stdout, encoding="utf-8")
            require(t_proc.returncode == 0, ("test_generative_viability_tampers.py failed", t_proc.stdout))
            receipt["tampers_checked"] = True
            receipt["tampers_exit"] = t_proc.returncode
        else:
            receipt["tampers_checked"] = False

        receipt["artifact_sha256"] = {
            p.name: digest(p.read_bytes()) for p in sorted(retained.iterdir()) if p.is_file()
        }
        receipt["status"] = "passed"
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)
        raise
    finally:
        core.publish_receipt(receipt_path, retained, receipt)

    per_mod_axioms = {
        r["module"]: sorted({a for aa in r["axiom_dependencies"].values() for a in aa})
        for r in receipt["modules"]
    }
    print(
        json.dumps(
            {
                "status": receipt["status"],
                "python_optimize": receipt["python_optimize"],
                "modules": {r["module"]: len(r["declarations"]) for r in receipt["modules"]},
                "theorems": {r["module"]: r["theorems"] for r in receipt["modules"]},
                "total_theorems": sum(r["theorems"] for r in receipt["modules"]),
                "total_declarations": sum(len(r["declarations"]) for r in receipt["modules"]),
                "axioms_by_module": per_mod_axioms,
                "inherited_modules": len(inherited),
                "tampers_checked": receipt["tampers_checked"],
                "lean_steps_run": len(steps["ran"]),
                "lean_steps_reused": len(steps["reused"]),
                "receipt": str(receipt_path),
            }
        )
    )


if __name__ == "__main__":
    main()
