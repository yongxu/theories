#!/usr/bin/env python3
"""Check the 7-module Constructive Synthesis flagship package `ConstructiveSynthesis`.

AI-written (Wave 3A/3B Packaging, 28 November 2026).

`ConstructiveSynthesis` (`Wave 3A/3B`, layer `L1/L2-constructive-synthesis`, package
`ConstructiveSynthesis`) unites seven flagship constructive synthesis, strategic self-generation,
reflective capture, anytime-valid monitoring, exponential barrier-crossing, active sequential detection, and
non-stationary online tracking modules plus the umbrella root `ConstructiveSynthesis`:

1. `ConstructiveSynthesis.PartialObsSynthesis` (Knaster-Tarski belief games, executable
   `<= 2^|X|` finite-state synthesis, sharp probe headroom threshold, coupled bus-sag viability).
2. `ConstructiveSynthesis.APSSelfGeneration` (Abreu-Pearce-Stacchetti self-generation, PPE
   extraction, Guarded-Commons `(delta, gamma)` phase transition, `not_entails` firewall).
3. `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture` (pure `0`-axiom `Init` + `Becoming.*`
   module: rule-stateful capture, active self-blinding rewrite, Lawvere blind spot, sharp
   reflective competing-clocks iff, `AG EF` open-future revocable handoff, Firewall 2).
4. `ConstructiveSynthesis.VilleSupermartingale` (anytime-valid finite-tree Ville maximal
   inequality, sharpness witness, composite-null Krichevsky-Trofimov / Jeffreys e-process).
5. `ConstructiveSynthesis.ExponentialBarrierCrossing` (exponential-supermartingale bound on
   crossing a barrier from the Donsker-Varadhan variational premise, additive-slack
   finite-horizon bound, +-1 walk drifting away from the barrier at the Cramer tilt).
6. `ConstructiveSynthesis.WaldChernoffDetection` (adaptive KL chain rule, binary KL DPI,
   Wald-Chernoff expected sample-time lower bound, passive-vs-active probe separation,
   stochastic competing-clocks impossibility).
7. `ConstructiveSynthesis.NonStationarySGDTracking` (moving-target SGD eternal
   `Becoming.Viability.Kernel` certificate, stochastic RMS invariance, sharp overshoot wall
   `eta > 2 / L`, drift-ceiling escape wall).
8. `ConstructiveSynthesis` (root umbrella module, imports only).

This checker is strictly `-O`-safe (zero bare `assert` statements; every verification invariant
uses explicit runtime `require(...)`). It enforces:
- Pure `0` axioms (`[]`) on EVERY declaration in `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`
  (recording only Lean 4.30's compiler-generated constructor `*.injEq` lemmas on `propext`, which no
  source declaration depends on) and strict import isolation from Mathlib/L2/L3.
- Standard Mathlib axioms (`{"propext", "Classical.choice", "Quot.sound"}`) on the remaining 7
  modules.
- Frozen `Becoming` core never imports any `ConstructiveSynthesis` module.
- Every transitive inherited module matches a passed receipt under `lean/` via `core.passed_receipts`
  (including `becoming-verification.json`, `periphery-manifest.json`, and
  `operational-space/operational-space-verification.json`).
- Full `module_checker.strict_scan`, legacy-scanner cross-check, `MARKET_WORDS` compliance,
  `#print axioms`, `#check @` on every theorem, and kernel environment constant reconciliation
  (`audit_module_environment`), writing `constructive-synthesis-verification.json` plus a retained
  run folder under `constructive-synthesis-checks/<utc>/`.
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
import threading
import time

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

TARGET = "ConstructiveSynthesis"
SUBMODULES = [
    "ConstructiveSynthesis.PartialObsSynthesis",
    "ConstructiveSynthesis.APSSelfGeneration",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "ConstructiveSynthesis.VilleSupermartingale",
    "ConstructiveSynthesis.ExponentialBarrierCrossing",
    "ConstructiveSynthesis.WaldChernoffDetection",
    "ConstructiveSynthesis.NonStationarySGDTracking",
    "ConstructiveSynthesis.StochasticDissipativity",
    "ConstructiveSynthesis.ControlBridge",
    "ConstructiveSynthesis.GfpBridge",
]
CONSTRUCTIVE_MODULES = SUBMODULES + [TARGET]
ZERO_AXIOM_MODULES = frozenset({
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
})
FORBIDDEN_ZERO_AXIOM_PREFIXES = (
    "Mathlib",
    "OperationalSpace",
    "ObservationalFidelity",
    "FreeEnergyReals",
    "QuantumOperatorLayer",
    "UniversalKernel",
    "GenerativeViability",
    "ScaleIrreducibility",
)
PACKAGE_ROOTS = (
    ("ConstructiveSynthesis", HERE),
    ("OperationalSpace", LEAN_ROOT / "operational-space"),
    ("QuantumOperatorLayer", LEAN_ROOT / "quantum-operator-layer"),
    ("GenerativeViability", LEAN_ROOT / "generative-viability"),
    ("ScaleIrreducibility", LEAN_ROOT / "scale-irreducibility"),
    ("UniversalKernel", LEAN_ROOT / "universal-kernel"),
)

RECEIPT = HERE / "constructive-synthesis-verification.json"
RETAINED = HERE / "constructive-synthesis-checks"
TOOLCHAIN = mc.TOOLCHAIN
DEFAULT_LEAN = mc.DEFAULT_LEAN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION
EXTERNAL = mc.EXTERNAL
STANDARD_AXIOMS = mc.STANDARD_AXIOMS
ZERO_AXIOMS = mc.ZERO_AXIOMS
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "900"))

EXTENDED_PARENT_AUX_RE = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|match_\d+(?:_\d+)*|eq_\d+|eq_def|_f|_aux_\d+"
    r"|_sunfold|_unsafe_rec|congr_simp|_sparseCasesOn_\d+(?:\.else_eq)?)$"
)
INDUCT_TYPE_DR_SUFFIXES = mc.STRUCT_DR_SUFFIXES | {"ctorElim"}
INDUCT_TYPE_AUX_SUFFIXES = mc.STRUCT_AUX_SUFFIXES | {
    "ctorElim",
    "ctorElimType",
    "toCtorIdx",
    "below",
    "below.casesOn",
    "below.rec",
    "brecOn",
    "ibelow",
    "binductionOn",
}
CTOR_DR_SUFFIXES = ("", ".elim", ".noConfusion")
CTOR_AUX_SUFFIXES = ("", ".elim", ".noConfusion", "._flat_ctor", ".inj", ".injEq", ".sizeOf_spec")

SCOPE = (
    "ConstructiveSynthesis (7-module flagship constructive synthesis package, 3 kernel-join modules + root umbrella): "
    "PartialObsSynthesis (Knaster-Tarski belief games, computable <= 2^|X| finite-state synthesis, "
    "sharp probe resolution-reserve threshold, safety-active coupled bus-sag separation), "
    "APSSelfGeneration (Abreu-Pearce-Stacchetti self-generation, PPE extraction, Guarded-Commons "
    "(delta, gamma) phase transition & coexistence preserving Becoming.EvaluativeIndependence "
    "not_entails firewall), ReflectiveCaptureAndOpenFuture (0-axiom Init + Becoming.* rule-stateful "
    "capture, active self-blinding rewrite, Lawvere blind spot via Becoming.Diagonal.gap_unsaid, "
    "sharp reflective competing-clocks iff, AG EF open-future revocable handoff & Firewall 2), "
    "VilleSupermartingale (anytime-valid finite-tree Ville maximal inequality, exact sharpness, "
    "composite-null KT/Jeffreys e-process), ExponentialBarrierCrossing (exponential bound on "
    "crossing a barrier via OperationalSpace.DonskerVaradhan.dvObjective_tiltedLaw, additive-slack "
    "finite-horizon bound, +-1 walk at the Cramer tilt), WaldChernoffDetection (adaptive KL chain rule, "
    "binary KL DPI, Wald-Chernoff expected sample-time lower bound, passive-vs-active probe "
    "separation, stochastic competing-clocks impossibility), NonStationarySGDTracking (moving-target "
    "SGD Becoming.Viability.Kernel certificate, stochastic RMS invariance, sharp overshoot wall "
    "eta > 2/L, drift-ceiling escape wall), and the import-only root ConstructiveSynthesis."
)


def require(cond: bool, msg: object) -> None:
    """-O-safe runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def _register_package(index: dict[str, list[Path]], pkg_name: str, pkg_root: Path) -> None:
    """Register `<pkg_name>` and all dotted `<pkg_name>.*` Lean modules under `pkg_root`."""
    if not pkg_root.is_dir():
        return
    root_file = pkg_root / f"{pkg_name}.lean"
    if root_file.is_file():
        index[pkg_name] = [root_file]
    sub_dir = pkg_root / pkg_name
    if not sub_dir.is_dir():
        return
    for walk_root, dirs, files in os.walk(sub_dir):
        walk_path = Path(walk_root)
        dirs[:] = sorted(
            d for d in dirs
            if not d.startswith(".") and d != "__pycache__" and not core.ARCHIVE.search(d)
        )
        for fname in sorted(files):
            if not fname.endswith(".lean"):
                continue
            fpath = walk_path / fname
            mod = ".".join(fpath.relative_to(pkg_root).with_suffix("").parts)
            index[mod] = [fpath]


def module_index(require_all_constructive: bool = True) -> dict[str, list[Path]]:
    """Combine `lean/` module index with explicit package paths for `ConstructiveSynthesis.*`,
    `OperationalSpace.*`, `QuantumOperatorLayer.*`, `GenerativeViability.*`,
    `ScaleIrreducibility.*`, and `UniversalKernel.*`."""
    index = core.module_index()
    for pkg_name, pkg_root in PACKAGE_ROOTS:
        _register_package(index, pkg_name, pkg_root)
    if require_all_constructive:
        for mod in CONSTRUCTIVE_MODULES:
            expected = HERE / (mod.replace(".", "/") + ".lean")
            require(
                expected.is_file(),
                ("Missing ConstructiveSynthesis module file", mod, str(expected)),
            )
            index[mod] = [expected]
    return index


def imports_of_bytes(data: bytes) -> list[str]:
    """Parse non-Std Lean imports from source bytes after comment/string stripping (-O-safe)."""
    code = mc.strict_code_only(data.decode("utf-8"))
    return [m.strip() for m in re.findall(r"^import\s+(.+)$", code, re.M) if m.strip() != "Std"]


def closure(index: dict[str, list[Path]], root: str = TARGET) -> list[str]:
    """Compute topological non-external import closure of `root`, failing on cycles or ambiguity."""
    order: list[str] = []
    seen: set[str] = set()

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


def check_zero_axiom_isolation(index: dict[str, list[Path]]) -> None:
    """Verify `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture` stays strictly inside pure
    `Becoming.*` / `Init` and never imports Mathlib or any L2/L3/ConstructiveSynthesis sibling."""
    for mod in sorted(ZERO_AXIOM_MODULES):
        require(mod in index and len(index[mod]) == 1, ("Missing zero-axiom module", mod))
        direct = imports_of_bytes(index[mod][0].read_bytes())
        for dep in direct:
            require(
                dep.startswith("Becoming."),
                ("Zero-axiom module direct import outside Becoming.*", mod, dep),
            )
        trans = closure(index, mod)
        for dep in trans:
            if dep == mod:
                continue
            require(
                dep != TARGET and not dep.startswith(TARGET + "."),
                ("Zero-axiom module imports sibling ConstructiveSynthesis module", mod, dep),
            )
            for forbidden in FORBIDDEN_ZERO_AXIOM_PREFIXES:
                require(
                    dep != forbidden and not dep.startswith(forbidden + "."),
                    ("Zero-axiom isolation violation", mod, dep, forbidden),
                )
            for raw_dep in imports_of_bytes(index[dep][0].read_bytes()):
                for forbidden in FORBIDDEN_ZERO_AXIOM_PREFIXES:
                    require(
                        raw_dep != forbidden and not raw_dep.startswith(forbidden + "."),
                        ("Zero-axiom transitive external import violation", mod, dep, raw_dep),
                    )


def scan_constructive_module(name: str, data: bytes) -> list[dict[str, str]]:
    """Run `-O`-safe hygiene, `module_checker.strict_scan`, legacy-scanner cross-check,
    and `MARKET_WORDS` compliance on one `ConstructiveSynthesis` module."""
    source = data.decode("utf-8")
    user_prefix = "/" + "Users/"
    require(user_prefix not in source, (name, "Hardcoded user home path found in source"))

    code = mc.strict_code_only(source)
    bad_tok = mc.DISALLOWED_TOKENS.search(code)
    require(
        bad_tok is None,
        (name, "Disallowed token or declaration keyword in source", bad_tok.group(0) if bad_tok else None),
    )

    # The root `ConstructiveSynthesis` is an import-only umbrella since row NPC retired its
    # conjunction: it has no declaration to scan, and is accepted only if every line of its code
    # (comments stripped) is an import.
    if name == TARGET:
        import_only = all(line.strip().startswith("import ") for line in code.splitlines() if line.strip())
        require(import_only, (name, "Root umbrella must hold imports only"))
        return []
    registry = mc.strict_scan(source, target=name)
    legacy = mc.normalized_legacy_scan(source)
    require(
        not legacy["private"] and not legacy["unnamed_instances"],
        (name, "Unaudited private or unnamed-instance declarations", legacy["private"], legacy["unnamed_instances"]),
    )
    require(
        legacy["declarations"] == registry,
        (name, "Scanner mismatch between module_checker.strict_scan and legacy scanner"),
    )

    market = {
        item["name"]: sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
        for item in registry
        if item["name"] not in core.MARKET_ALLOWED and (set(core.name_words(item["name"])) & core.MARKET_WORDS)
    }
    require(not market, (name, "Disallowed market words in declaration names", market))
    return registry


def _short_ctors(induct_name: str, full_ctors: set[str]) -> set[str]:
    """Extract constructor short names belonging to inductive/structure `induct_name`."""
    prefix = induct_name + "."
    return {c[len(prefix):] for c in full_ctors if c.startswith(prefix)}


def audit_module_environment(
    env_output: str,
    registry: list[dict[str, str]],
    target: str,
    allowed_axioms: frozenset[str],
) -> dict:
    """Reconcile every compiled constant owned by `target` in the Lean environment.

    Enforces:
    - Exact constant count reconciliation against `ENV_AUDIT_DONE COUNT=...`.
    - Zero user `private` declarations and zero unnamed typeclass instances.
    - Zero forbidden `MARKET_WORDS` in every environment constant name.
    - Strict axiom ceiling: for `ZERO_AXIOMS` (`ReflectiveCaptureAndOpenFuture`), every
      declaration and helper constant must use `[]` axioms, permitting ONLY Lean 4.30's
      compiler-generated constructor injectivity lemmas `*.<ctor>.injEq` on `["propext"]`
      (never referenced by source declarations, explicitly reported in `compiler_inj_eq_propext`).
    - Exact reconciliation of `structure` fields (`ENV_STRUCT`), `inductive` constructors
      (`ENV_INDUCT`) and their Lean 4.30 auxiliary definitions, plus compiler-generated parent
      match/simp/sparseCases helpers.
    """
    comp_priv_re = mc.compiler_private_re(target)
    done = re.search(r"^ENV_AUDIT_DONE COUNT=(\d+)$", env_output, re.M)
    require(done is not None, ("Missing ENV_AUDIT_DONE", target, env_output))
    reported_count = int(done.group(1))

    struct_fields: dict[str, set[str]] = {}
    for sm in re.finditer(r"^ENV_STRUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        struct_fields[sm.group(1).strip()] = {
            f.strip() for f in sm.group(2).split(",") if f.strip()
        }

    induct_ctors: dict[str, set[str]] = {}
    for im in re.finditer(r"^ENV_INDUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        induct_ctors[im.group(1).strip()] = {
            c.strip() for c in im.group(2).split(",") if c.strip()
        }

    reg_kinds = {item["name"]: item["kind"] for item in registry}
    ctor_shorts_by_parent: dict[str, set[str]] = {
        p: _short_ctors(p, induct_ctors.get(p, set()))
        for p, kind in reg_kinds.items()
        if kind in ("structure", "inductive")
    }

    env_consts: dict[str, tuple[list[str], bool, bool, bool]] = {}
    all_axioms: set[str] = set()
    compiler_inj_eq_propext: list[str] = []
    compiler_priv_count = 0

    for m in re.finditer(
        r"^ENV_CONST\t([^\t\n]+)\t\[([^\]]*)\]\t(true|false)\t(true|false)\t(true|false)$",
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

        is_compiler_ctor_inj_eq = (
            not has_dr
            and not is_inst
            and cname not in reg_kinds
            and any(
                cname == f"{p}.{ctor}.injEq"
                for p, ctors in ctor_shorts_by_parent.items()
                for ctor in ctors
            )
        )
        if is_compiler_ctor_inj_eq and axs == ["propext"] and not allowed_axioms:
            compiler_inj_eq_propext.append(cname)
        else:
            require(
                set(axs) <= set(allowed_axioms),
                ("Disallowed axiom in environment constant", target, cname, axs, sorted(allowed_axioms)),
            )
            all_axioms.update(axs)

        bad_words = sorted(set(core.name_words(cname)) & core.MARKET_WORDS)
        require(
            cname in core.MARKET_ALLOWED or not bad_words,
            ("Market word in environment constant", target, cname, bad_words),
        )
        env_consts[cname] = (axs, is_inst, has_dr, eq_stem_imp)

    require(
        len(env_consts) == reported_count and reported_count >= len(registry),
        ("Environment constant count mismatch", target, len(env_consts), reported_count, len(registry)),
    )
    missing = [item["name"] for item in registry if item["name"] not in env_consts]
    require(not missing, ("Scanned declarations missing from environment", target, missing))

    for cname, (_, is_inst, has_dr, eq_stem_imp) in env_consts.items():
        if is_inst:
            is_size_of = any(
                reg_kinds.get(p) in ("structure", "inductive") and cname == f"{p}._sizeOf_inst"
                for p in reg_kinds
            )
            require(
                is_size_of or reg_kinds.get(cname) == "instance",
                ("Undeclared or unnamed typeclass instance in environment", target, cname),
            )
        if has_dr and cname not in reg_kinds:
            type_dr = False
            for p, kind in reg_kinds.items():
                if kind in ("structure", "inductive") and cname.startswith(p + "."):
                    suf = cname[len(p) + 1:]
                    if suf in INDUCT_TYPE_DR_SUFFIXES or suf in struct_fields.get(p, set()):
                        type_dr = True
                        break
                    ctors = ctor_shorts_by_parent.get(p, set())
                    if any(suf == ctor + csuf for ctor in ctors for csuf in CTOR_DR_SUFFIXES):
                        type_dr = True
                        break
            require(type_dr, ("Source-authored declaration missing from registry", target, cname))

        if cname in reg_kinds or comp_priv_re.fullmatch(cname):
            continue

        matched = False
        for p, kind in reg_kinds.items():
            if cname.startswith(p + "."):
                suf = cname[len(p) + 1:]
                if not has_dr and EXTENDED_PARENT_AUX_RE.fullmatch(suf):
                    matched = True
                    break
                if kind in ("structure", "inductive"):
                    if suf in INDUCT_TYPE_AUX_SUFFIXES or suf in struct_fields.get(p, set()):
                        matched = True
                        break
                    ctors = ctor_shorts_by_parent.get(p, set())
                    if any(
                        suf == ctor + csuf or suf == f"below.{ctor}"
                        for ctor in ctors
                        for csuf in CTOR_AUX_SUFFIXES
                    ):
                        matched = True
                        break
        if not matched:
            ext_eq = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.']*)\.(?:eq_\d+|eq_def|congr_simp)", cname)
            if ext_eq and not has_dr and not is_inst and eq_stem_imp:
                matched = True
        require(matched, ("Unaccounted non-registry constant in environment", target, cname))

    summary: dict[str, object] = {
        "module_constants": reported_count,
        "source_private_declarations": 0,
        "compiler_private_constants": compiler_priv_count,
        "axioms": sorted(all_axioms),
    }
    if compiler_inj_eq_propext:
        summary["compiler_inj_eq_propext"] = sorted(compiler_inj_eq_propext)
    return summary


def make_env_audit_driver(mod: str) -> str:
    """Build the Lean `CommandElabM` kernel environment audit script for `mod`."""
    return (
        f"import Lean\nimport {mod}\nopen Lean Elab Command\n\n"
        f"#eval show CommandElabM Unit from do\n"
        f"  let env ← getEnv\n"
        f"  let some idx := env.getModuleIdx? `{mod} | throwError \"missing module {mod}\"\n"
        f"  let mut count : Nat := 0\n"
        f"  for (n, _) in env.constants.map₁.toList do\n"
        f"    if env.getModuleIdxFor? n == some idx then\n"
        f"      count := count + 1\n"
        f"      let axs ← liftCoreM <| Lean.collectAxioms n\n"
        f"      let isInst ← liftCoreM <| Lean.Meta.isInstance n\n"
        f"      let dr ← liftCoreM <| findDeclarationRanges? n\n"
        f"      let eqStemImp := match env.getModuleIdxFor? n.getPrefix with | some pidx => pidx != idx | none => false\n"
        f"      IO.println s!\"ENV_CONST\\t{{n}}\\t{{axs.toList}}\\t{{isInst}}\\t{{dr.isSome}}\\t{{eqStemImp}}\"\n"
        f"      if let some si := getStructureInfo? env n then\n"
        f"        IO.println s!\"ENV_STRUCT\\t{{n}}\\t{{si.fieldNames.toList}}\"\n"
        f"      if let some (.inductInfo ii) := env.find? n then\n"
        f"        IO.println s!\"ENV_INDUCT\\t{{n}}\\t{{ii.ctors}}\"\n"
        f"  IO.println s!\"ENV_AUDIT_DONE COUNT={{count}}\"\n"
    )


def shown(path: Path) -> str:
    return str(path.relative_to(HERE)) if HERE in path.parents else str(path)


def main() -> None:
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out_receipt, out_runs = core.output_paths(RECEIPT, RETAINED)
    retained = out_runs / stamp
    retained.mkdir(parents=True, exist_ok=False)

    index = module_index(require_all_constructive=True)
    order = closure(index, TARGET)
    for mod in CONSTRUCTIVE_MODULES:
        require(mod in order, ("ConstructiveSynthesis module missing from import closure", mod))

    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}
    helper_paths = [
        Path(__file__).resolve(),
        LEAN_ROOT / "module_checker.py",
        LEAN_ROOT / "becoming/check_becoming.py",
        LEAN_ROOT / "universal-ethics/generative-capacity/check.py",
    ]
    helpers = {p.name: p.read_bytes() for p in helper_paths}
    digest = core.audit_support.digest
    runner_id = digest(
        json.dumps(
            {
                "checker": digest(helpers["check_constructive_synthesis.py"]),
                "engine": digest(helpers["module_checker.py"]),
                "check_becoming": digest(helpers["check_becoming.py"]),
                "scanner": digest(helpers["check.py"]),
                "core_runner": core.RUNNER,
            },
            sort_keys=True,
        ).encode()
    )
    commit, held = core.held_in_main(
        {**{p: helpers[p.name] for p in helper_paths}, **{paths[name]: sources[name] for name in order}}
    )
    copied = {p.name: helpers[p.name] for p in helper_paths if p not in held}
    copied.update({name + ".lean": sources[name] for name in order if paths[name] not in held})
    for fname, data in copied.items():
        (retained / fname).write_bytes(data)

    receipt: dict[str, object] = {
        "status": "checking",
        "utc": stamp,
        "toolchain": TOOLCHAIN,
        "mathlib_revision": MATHLIB_REVISION,
        "architecture_layer": "L1/L2-constructive-synthesis",
        "package": "ConstructiveSynthesis",
        "python_optimize": not __debug__,
        "retained_run": shown(retained),
        "target_module": TARGET,
        "bridge_module": TARGET,
        "constructive_modules": CONSTRUCTIVE_MODULES,
        "zero_axiom_modules": sorted(ZERO_AXIOM_MODULES),
        "compile_order": order,
        "source_paths": {name: str(paths[name].relative_to(LEAN_ROOT)) for name in order},
        "source_sha256": {name: digest(data) for name, data in sources.items()},
        "checker_sha256": {name: digest(data) for name, data in helpers.items()},
        "runner_sha256": runner_id,
        "source_commit": {"main": commit, "copied": sorted(copied)},
        "scope": SCOPE,
    }
    steps: dict[str, object] = {
        "cache": str(core.CACHE),
        "fresh": core.FRESH,
        "ran": [],
        "reused": {},
        "keys": {},
        "seconds": {},
    }
    receipt["lean_steps"] = steps

    try:
        core_closure = closure(index, "Becoming")
        for mod in CONSTRUCTIVE_MODULES:
            require(mod not in core_closure, ("Frozen Becoming core imports ConstructiveSynthesis module", mod))
        check_zero_axiom_isolation(index)

        inherited = [name for name in order if name not in CONSTRUCTIVE_MODULES]
        receipts = core.passed_receipts(exclude=(RECEIPT, RETAINED, out_receipt, out_runs))
        matches = {}
        for name in inherited:
            found = core.receipts_for(name, paths[name], receipt["source_sha256"][name], receipts)
            require(bool(found), ("Inherited module has no passed receipt for its current bytes", name))
            matches[name] = found
        receipt["inherited_receipts"] = matches

        mc.regression_self_test(target=TARGET)
        mpaths = mc.mathlib_path(MATHLIB_REVISION, TOOLCHAIN)
        registries = {
            mod: scan_constructive_module(mod, sources[mod])
            for mod in CONSTRUCTIVE_MODULES
        }
        receipt["not_audited_by_name"] = {"private": [], "unnamed_instance_lines": []}

        command, lean_bin, receipt["lean_resolution"] = core.resolve_lean(HERE, TOOLCHAIN, DEFAULT_LEAN)
        receipt["lean_binary_sha256"] = digest(lean_bin.read_bytes())
        context = [TOOLCHAIN, receipt["lean_binary_sha256"], MATHLIB_REVISION]
        keys = core.module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": str(retained)}
        steps_lock = threading.Lock()
        short_ver = TOOLCHAIN.split(":")[-1].lstrip("v")

        with tempfile.TemporaryDirectory(prefix="constructive-synthesis-") as scratch:
            work = Path(scratch)
            env = {**os.environ, "LEAN_PATH": ":".join([str(work)] + [str(p) for p in mpaths])}

            def accept(log: str, driver: str | None, output: str) -> str:
                (retained / log).write_text(output, encoding="utf-8")
                if driver:
                    (retained / driver).write_bytes((work / driver).read_bytes())
                require(re.search(r"\b(?:error|warning):", output) is None, (log, output))
                return output

            def run(
                lean_args: list[str],
                log: str,
                key: str | None = None,
                outputs: tuple[str, ...] = (),
                driver: str | None = None,
            ) -> str:
                out_paths = [work / out for out in outputs]
                if key:
                    with steps_lock:
                        steps["keys"][log] = key
                found = core.reuse(key, out_paths, runner=runner_id) if key else None
                if found:
                    output, origin_info = found
                    with steps_lock:
                        steps["reused"][log] = origin_info
                    return accept(log, driver, output)
                with core.step_lock(key) if key else nullcontext(lambda: None) as beat:
                    found = core.reuse(key, out_paths, runner=runner_id) if key else None
                    if found:
                        output, origin_info = found
                        with steps_lock:
                            steps["reused"][log] = origin_info
                        return accept(log, driver, output)
                    t0 = time.perf_counter()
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
                    elapsed = round(time.perf_counter() - t0, 3)
                    output = accept(log, driver, proc.stdout)
                    require(proc.returncode == 0, (log, output))
                    with steps_lock:
                        steps["ran"].append(log)
                        steps["seconds"][log] = elapsed
                    if key:
                        core.store(key, out_paths, output, origin, elapsed, runner=runner_id)
                    return output

            started = time.perf_counter()
            receipt["lean_version"] = run(["--version"], "version.log").strip()
            require(
                re.match(rf"^Lean \(version {re.escape(short_ver)}(?:,|\)|\s|$)", str(receipt["lean_version"]))
                is not None,
                receipt["lean_version"],
            )

            for name, data in sources.items():
                target_file = work / core.source_file(name)
                target_file.parent.mkdir(parents=True, exist_ok=True)
                target_file.write_bytes(data)

            audits: dict[str, str] = {}
            sigs: dict[str, str] = {}
            env_audits: dict[str, str] = {}
            for mod in CONSTRUCTIVE_MODULES:
                flat = mod.replace(".", "")
                audit_text = f"import {mod}\n" + "".join(
                    f"#print axioms {d['name']}\n" for d in registries[mod]
                )
                sig_text = f"import {mod}\n" + "".join(
                    f"#check @{d['name']}\n" for d in registries[mod] if d["kind"] == "theorem"
                )
                env_text = make_env_audit_driver(mod)
                audits[mod] = audit_text
                sigs[mod] = sig_text
                env_audits[mod] = env_text
                (work / (flat + "AxiomAudit.lean")).write_text(audit_text, encoding="utf-8")
                (work / (flat + "Signatures.lean")).write_text(sig_text, encoding="utf-8")
                (work / (flat + "EnvAudit.lean")).write_text(env_text, encoding="utf-8")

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
            for mod in CONSTRUCTIVE_MODULES:
                tasks["audit " + mod] = (["compile " + mod], driver_step(mod, "AxiomAudit", audits[mod]))
                tasks["signatures " + mod] = (["compile " + mod], driver_step(mod, "Signatures", sigs[mod]))
                tasks["env_audit " + mod] = (["compile " + mod], driver_step(mod, "EnvAudit", env_audits[mod]))

            sequence = (
                ["version.log"]
                + [name + ".log" for name in order]
                + [mod.replace(".", "") + "AxiomAudit.log" for mod in CONSTRUCTIVE_MODULES]
                + [mod.replace(".", "") + "Signatures.log" for mod in CONSTRUCTIVE_MODULES]
                + [mod.replace(".", "") + "EnvAudit.log" for mod in CONSTRUCTIVE_MODULES]
            )
            try:
                outputs = core.run_graph(tasks)
            finally:
                core.in_serial_order(steps, sequence)
                steps["wall_seconds"] = round(time.perf_counter() - started, 3)

        module_records = []
        env_summaries: dict[str, dict] = {}
        for mod in CONSTRUCTIVE_MODULES:
            registry = registries[mod]
            allowed = ZERO_AXIOMS if mod in ZERO_AXIOM_MODULES else STANDARD_AXIOMS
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
                require(set(axioms) <= set(allowed), (mod, dname, axioms, sorted(allowed)))
                dependencies[dname] = axioms
            env_summary = audit_module_environment(
                outputs["env_audit " + mod],
                registry,
                target=mod,
                allowed_axioms=allowed,
            )
            env_summaries[mod] = env_summary
            module_records.append(
                {
                    "module": mod,
                    "layer": "L1-zero-axiom" if mod in ZERO_AXIOM_MODULES else "L2-constructive-synthesis",
                    "allowed_axioms": sorted(allowed),
                    "theorems": sum(d["kind"] == "theorem" for d in registry),
                    "declarations": registry,
                    "axiom_dependencies": dependencies,
                    "environment_constants": env_summary["module_constants"],
                    "kernel_checked": True,
                }
            )

        receipt["source_unchanged_during_check"] = all(
            paths[name].read_bytes() == data for name, data in sources.items()
        )
        require(bool(receipt["source_unchanged_during_check"]), "Source changed; only snapshot checked")
        require(all(p.read_bytes() == helpers[p.name] for p in helper_paths), "Checker changed during run")
        require(digest(lean_bin.read_bytes()) == receipt["lean_binary_sha256"], "Compiler changed during run")
        receipt["environment_audit"] = env_summaries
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
    zero_axiom_actual = sorted(
        {
            a
            for r in receipt["modules"]
            if r["module"] in ZERO_AXIOM_MODULES
            for aa in r["axiom_dependencies"].values()
            for a in aa
        }
    )
    print(
        json.dumps(
            {
                "status": receipt["status"],
                "python_optimize": receipt["python_optimize"],
                "modules": {r["module"]: len(r["declarations"]) for r in receipt["modules"]},
                "total_theorems": sum(r["theorems"] for r in receipt["modules"]),
                "total_declarations": sum(len(r["declarations"]) for r in receipt["modules"]),
                "total_environment_constants": sum(r["environment_constants"] for r in receipt["modules"]),
                "axioms": all_axioms,
                "zero_axiom_modules_actual_axioms": zero_axiom_actual,
                "inherited_modules": len(inherited),
                "lean_steps_run": len(steps["ran"]),
                "lean_steps_reused": len(steps["reused"]),
                "receipt": str(out_receipt),
            }
        )
    )


if __name__ == "__main__":
    main()
