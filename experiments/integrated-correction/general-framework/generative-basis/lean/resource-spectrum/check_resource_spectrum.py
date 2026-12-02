#!/usr/bin/env python3
"""Check the Mathlib periphery package `ResourceSpectrum` (`AsymptoticSpectrum` + `SharedObservationGeometry`).

AI-written (`ResourceSpectrum` package checker, 2 December 2026).

`ResourceSpectrum` (`L2-resource-spectrum`, package `ResourceSpectrum`) joins Core Kernel I
(`Becoming.Kernel.DissipativeOpen.OrderedScale`, `Becoming.Viability`) and Core Kernel II
(`OperationalSpace.Base`, `OperationalSpace.RealScale`, `OperationalSpace.DonskerVaradhan`,
`OperationalSpace.WillemsDissipative`) with:
1. `ResourceSpectrum.AsymptoticSpectrum`: cancellative, difference-product-compatible Archimedean
   `ResourceOrder`, 4-stage Strassen–Fritz Positivstellensatz via `strict_comparison_integer_multiple`
   and `strassen_fritz_strict_comparison`, resource-level direct-sum branch bound
   `spectral_directSum_branch_bound`, Donsker–Varadhan & Willems joins, and the concrete
   `Fin n → ℕ` witness.
2. `ResourceSpectrum.SharedObservationGeometry`: `SpectralLabelSystem` + `spectral_diag_log_scaling`
   + `toSharedLabelSystem`, `GluingTree` Eq. (2.1) sandwich, Proposition 5.2 copying-bound
   submodularity & `cutLabelSystem`, Euclidean `projWidth` half-perimeter identity, Behrend 3-AP
   half-perimeter upper bound (`HasSemiringThreeAPRestriction` → `HasThreeAPTriangleBound` →
   `sharedDraw_triple_le_half_perimeter`), the `euclidDiamLabelSystem` gap counterexample (`1 < 3/2`),
   and the classical Steiner (`√3`) vs. coded cycle (`3/2`) viability window.
3. `ResourceSpectrum`: import-only umbrella root.

This checker is strictly `-O`-safe (zero bare `assert` statements; every verification invariant
uses explicit runtime `require(...)`). It enforces architectural import isolation (`ResourceSpectrum`
never imports `QuantumOperatorLayer` or `UniversalKernel`; frozen `Becoming` core never imports
`ResourceSpectrum`), requires every transitive inherited module to match a passed receipt, scans
every module with `module_checker.strict_scan` and `check_becoming.MARKET_WORDS`, runs
`#print axioms` (⊆ `STANDARD_AXIOMS`), `#check @`, and kernel environment constant reconciliation,
and writes `resource-spectrum-verification.json` plus a retained run folder under
`resource-spectrum-checks/<utc>/`.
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

TARGET = "ResourceSpectrum"
RESOURCE_MODULES = [
    "ResourceSpectrum.AsymptoticSpectrum",
    "ResourceSpectrum.SharedObservationGeometry",
    "ResourceSpectrum",
]
FORBIDDEN_IMPORT_PREFIXES = (
    "QuantumOperatorLayer",
    "UniversalKernel",
)

REQUIRED_DECLARATIONS = {
    "ResourceSpectrum.AsymptoticSpectrum": (
        "ResourceSpectrum.AsymptoticSpectrum.ResourceOrder",
        "ResourceSpectrum.AsymptoticSpectrum.ResourceOrder.NonCollapsing",
        "ResourceSpectrum.AsymptoticSpectrum.ResourceOrder.toMulOrderedScale",
        "ResourceSpectrum.AsymptoticSpectrum.toMulOrderedScale_interchange",
        "ResourceSpectrum.AsymptoticSpectrum.SpectralPoint",
        "ResourceSpectrum.AsymptoticSpectrum.AsymptoticLe",
        "ResourceSpectrum.AsymptoticSpectrum.asymptoticLe_implies_spectral_le",
        "ResourceSpectrum.AsymptoticSpectrum.isCompact_spectralSet",
        "ResourceSpectrum.AsymptoticSpectrum.riesz_extension_rat",
        "ResourceSpectrum.AsymptoticSpectrum.spectrum_nonempty_iff",
        "ResourceSpectrum.AsymptoticSpectrum.collapsing_spectrum_empty",
        "ResourceSpectrum.AsymptoticSpectrum.strict_comparison_integer_multiple",
        "ResourceSpectrum.AsymptoticSpectrum.strassen_fritz_strict_comparison",
        "ResourceSpectrum.AsymptoticSpectrum.spectral_sum_branch_bound",
        "ResourceSpectrum.AsymptoticSpectrum.resourceSum",
        "ResourceSpectrum.AsymptoticSpectrum.spectral_directSum_branch_bound",
        "ResourceSpectrum.AsymptoticSpectrum.scaled_logSumExp_variational_sSup",
        "ResourceSpectrum.AsymptoticSpectrum.spectralReductionToWillems",
        "ResourceSpectrum.AsymptoticSpectrum.spectralReduction_sublevel_certifies_kernel",
        "ResourceSpectrum.AsymptoticSpectrum.finNatResourceOrder_strict_witness",
    ),
    "ResourceSpectrum.SharedObservationGeometry": (
        "ResourceSpectrum.SharedObservationGeometry.SharedLabelSystem",
        "ResourceSpectrum.SharedObservationGeometry.SpectralLabelSystem",
        "ResourceSpectrum.SharedObservationGeometry.spectral_diag_log_scaling",
        "ResourceSpectrum.SharedObservationGeometry.SpectralLabelSystem.toSharedLabelSystem",
        "ResourceSpectrum.SharedObservationGeometry.wireDistinguishability",
        "ResourceSpectrum.SharedObservationGeometry.sharedDraw_le_gluingTree",
        "ResourceSpectrum.SharedObservationGeometry.sharedDraw_submodular_of_copying",
        "ResourceSpectrum.SharedObservationGeometry.cutLabelSystem_submodular",
        "ResourceSpectrum.SharedObservationGeometry.projWidth_submodular",
        "ResourceSpectrum.SharedObservationGeometry.projWidth_insert_convexComb_eq",
        "ResourceSpectrum.SharedObservationGeometry.projWidth_triple_eq_half_perimeter",
        "ResourceSpectrum.SharedObservationGeometry.threeAP_triangle_local_bijection",
        "ResourceSpectrum.SharedObservationGeometry.HasThreeAPTriangleBound",
        "ResourceSpectrum.SharedObservationGeometry.sharedDraw_triple_le_half_perimeter",
        "ResourceSpectrum.SharedObservationGeometry.HasSemiringThreeAPRestriction",
        "ResourceSpectrum.SharedObservationGeometry.SpectralLabelSystem.hasThreeAPTriangleBound_of_semiring",
        "ResourceSpectrum.SharedObservationGeometry.SpectralLabelSystem.sharedDraw_triple_le_half_perimeter_of_semiring",
        "ResourceSpectrum.SharedObservationGeometry.treeExpLabelSystem",
        "ResourceSpectrum.SharedObservationGeometry.treeExpLabelSystem_wire_eq_one",
        "ResourceSpectrum.SharedObservationGeometry.treeExpLabelSystem_triple_eq_two",
        "ResourceSpectrum.SharedObservationGeometry.treeExpLabelSystem_not_threeAPRestriction",
        "ResourceSpectrum.SharedObservationGeometry.equilateral_steiner_ge_sqrt_three",
        "ResourceSpectrum.SharedObservationGeometry.equilateral_steiner_attained",
        "ResourceSpectrum.SharedObservationGeometry.coded_vs_steiner_strict_separation",
        "ResourceSpectrum.SharedObservationGeometry.coded_viable_where_steiner_breaches_floor",
        "ResourceSpectrum.SharedObservationGeometry.euclidDiamLabelSystem",
        "ResourceSpectrum.SharedObservationGeometry.euclidDiamLabelSystem_wire",
        "ResourceSpectrum.SharedObservationGeometry.euclidDiam_eqTri_eq_one",
        "ResourceSpectrum.SharedObservationGeometry.euclidDiamLabelSystem_threeAPTriangleBound",
    ),
}

RECEIPT = HERE / "resource-spectrum-verification.json"
RETAINED = HERE / "resource-spectrum-checks"
TOOLCHAIN = mc.TOOLCHAIN
DEFAULT_LEAN = mc.DEFAULT_LEAN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION
EXTERNAL = mc.EXTERNAL
STANDARD_AXIOMS = mc.STANDARD_AXIOMS
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "900"))

EXTENDED_PARENT_AUX_RE = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|match_\d+(?:_\d+)*|eq_\d+|eq_def|_f|_aux_\d+"
    r"|_sunfold|_unsafe_rec|congr_simp)$"
)
EXTENDED_STRUCT_AUX_SUFFIXES = mc.STRUCT_AUX_SUFFIXES | {
    "mk.congr_simp", "congr_simp", "brecOn", "brecOn_1", "below", "below_1", "rec_1",
    "_sizeOf_2", "_sizeOf_2_eq", "brecOn.go", "brecOn.eq", "brecOn_1.go", "brecOn_1.eq",
}
IND_DR_SUFFIXES = mc.STRUCT_DR_SUFFIXES | {"brecOn", "brecOn_1", "below", "below_1", "rec_1"}
CTOR_DR_SUFFIXES = ("", ".noConfusion")
CTOR_AUX_SUFFIXES = ("", ".noConfusion", ".inj", ".injEq", ".sizeOf_spec", ".congr_simp", "._flat_ctor")

SCOPE = (
    "ResourceSpectrum (L2-resource-spectrum): (1) ResourceSpectrum.AsymptoticSpectrum formalizes "
    "cancellative, difference-product-compatible Archimedean ordered semirings (ResourceOrder), "
    "the 4-stage Strassen-Fritz Positivstellensatz via strict_comparison_integer_multiple and "
    "strassen_fritz_strict_comparison, resource-level direct-sum branch bound "
    "spectral_directSum_branch_bound (via OperationalSpace.DonskerVaradhan.riskSensitiveValue_le_sup), "
    "Willems kernel certification spectralReduction_sublevel_certifies_kernel, and the Fin n -> Nat "
    "model; (2) ResourceSpectrum.SharedObservationGeometry joins SpectralLabelSystem to "
    "SharedLabelSystem via spectral_diag_log_scaling and HasSemiringThreeAPRestriction, proves the "
    "Eq. (2.1) Steiner gluing-tree sandwich, Proposition 5.2 copying submodularity + cutLabelSystem, "
    "Euclidean projWidth half-perimeter identity, Behrend 3-AP upper bound <= P/2, the "
    "euclidDiamLabelSystem counterexample (= 1 < 3/2), and the sqrt(3) vs 3/2 viability window."
)


def require(cond: bool, msg: object) -> None:
    """-O-safe runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def module_index(require_all: bool = True) -> dict[str, list[Path]]:
    """Return the `lean/` module index and verify all `ResourceSpectrum` files resolve cleanly."""
    index = core.module_index()
    if require_all:
        for mod in RESOURCE_MODULES:
            expected = HERE / (mod.replace(".", "/") + ".lean")
            require(expected.is_file(), ("Missing ResourceSpectrum module file", mod, str(expected)))
            require(
                index.get(mod) == [expected],
                ("ResourceSpectrum module resolution mismatch", mod, [str(p) for p in index.get(mod, [])]),
            )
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


def check_import_isolation(index: dict[str, list[Path]]) -> None:
    """Verify `ResourceSpectrum` never imports `QuantumOperatorLayer` or `UniversalKernel`,
    and frozen `Becoming` never imports `ResourceSpectrum`."""
    core_closure = closure(index, "Becoming")
    for mod in RESOURCE_MODULES:
        require(mod not in core_closure, ("Frozen Becoming core imports ResourceSpectrum module", mod))
        require(mod in index and len(index[mod]) == 1, ("Missing ResourceSpectrum module", mod))
        deps = closure(index, mod)
        for dep in deps:
            for forbidden in FORBIDDEN_IMPORT_PREFIXES:
                require(
                    dep != forbidden and not dep.startswith(forbidden + "."),
                    ("Forbidden import in ResourceSpectrum closure", mod, dep, forbidden),
                )


def scan_resource_module(name: str, data: bytes, allow_empty: bool = False) -> list[dict[str, str]]:
    """Run `-O`-safe hygiene, `module_checker.strict_scan`, legacy-scanner cross-check,
    and `MARKET_WORDS` compliance on one `ResourceSpectrum` module."""
    source = data.decode("utf-8")
    user_prefix = "/" + "Users/"
    require(user_prefix not in source, (name, "Hardcoded user home path found in source"))

    code = mc.strict_code_only(source)
    bad_tok = mc.DISALLOWED_TOKENS.search(code)
    require(
        bad_tok is None,
        (name, "Disallowed token or declaration keyword in source", bad_tok.group(0) if bad_tok else None),
    )

    body_without_imports = re.sub(r"^import\s+.+$", "", code, flags=re.M).strip()
    if not body_without_imports:
        require(allow_empty, (name, "Module has no declarations"))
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

    req_names = REQUIRED_DECLARATIONS.get(name, ())
    if req_names:
        reg_set = {item["name"] for item in registry}
        missing = [r for r in req_names if r not in reg_set]
        require(not missing, (name, "Missing required declarations", missing))

    return registry


def audit_module_environment(
    env_output: str,
    registry: list[dict[str, str]],
    target: str,
    allowed_axioms: frozenset[str] = STANDARD_AXIOMS,
) -> dict:
    """Reconcile every compiled constant owned by `target` in the Lean environment."""
    try:
        return mc.audit_environment(
            env_output,
            registry,
            target=target,
            allowed_axioms=allowed_axioms,
        )
    except ValueError:
        pass

    comp_priv_re = re.compile(
        rf"^_private\.{re.escape(target)}\.0\.[A-Za-z0-9_.']+\.match_\d+\.(?:eq_\d+|splitter|_arg_pusher)$"
    )
    done = re.search(r"^ENV_AUDIT_DONE COUNT=(\d+)$", env_output, re.M)
    require(done is not None, ("Missing ENV_AUDIT_DONE", target, env_output))
    reported_count = int(done.group(1))
    struct_fields: dict[str, set[str]] = {}
    for sm in re.finditer(r"^ENV_STRUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        struct_fields[sm.group(1).strip()] = {f.strip() for f in sm.group(2).split(",") if f.strip()}
    ind_ctors: dict[str, set[str]] = {}
    for im in re.finditer(r"^ENV_IND\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        ind_ctors[im.group(1).strip()] = {c.strip() for c in im.group(2).split(",") if c.strip()}
    env_consts: dict[str, tuple[list[str], bool, bool, bool]] = {}
    all_axioms: set[str] = set()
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
        require(
            set(axs) <= set(allowed_axioms),
            ("Non-standard axiom in environment constant", target, cname, axs),
        )
        bad_words = sorted(set(core.name_words(cname)) & core.MARKET_WORDS)
        require(
            cname in core.MARKET_ALLOWED or not bad_words,
            ("Market word in environment constant", target, cname, bad_words),
        )
        env_consts[cname] = (axs, is_inst, has_dr, eq_stem_imp)
        all_axioms.update(axs)
    require(
        len(env_consts) == reported_count and reported_count >= len(registry),
        ("Environment constant count mismatch", target, len(env_consts), reported_count, len(registry)),
    )
    missing = [item["name"] for item in registry if item["name"] not in env_consts]
    require(not missing, ("Scanned declarations missing from environment", target, missing))
    reg_kinds = {item["name"]: item["kind"] for item in registry}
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
            struct_dr = any(
                reg_kinds.get(p) in ("structure", "inductive")
                and cname.startswith(p + ".")
                and (
                    cname[len(p) + 1:] in IND_DR_SUFFIXES
                    or cname[len(p) + 1:] in struct_fields.get(p, set())
                    or any(
                        cname[len(p) + 1:] == c.split(".")[-1] + csuf
                        for c in ind_ctors.get(p, set())
                        for csuf in CTOR_DR_SUFFIXES
                    )
                )
                for p in reg_kinds
            )
            require(struct_dr, ("Source-authored declaration missing from registry", target, cname))
        if cname in reg_kinds or comp_priv_re.fullmatch(cname):
            continue
        matched = False
        for p, kind in reg_kinds.items():
            if cname.startswith(p + "."):
                suf = cname[len(p) + 1:]
                if not has_dr and EXTENDED_PARENT_AUX_RE.fullmatch(suf):
                    matched = True
                    break
                if kind in ("structure", "inductive") and (
                    suf in EXTENDED_STRUCT_AUX_SUFFIXES
                    or suf in struct_fields.get(p, set())
                    or any(
                        suf == c.split(".")[-1] + csuf
                        for c in ind_ctors.get(p, set())
                        for csuf in CTOR_AUX_SUFFIXES
                    )
                ):
                    matched = True
                    break
        if not matched:
            ext_eq = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.']*)\.(?:eq_\d+|eq_def|congr_simp)", cname)
            if ext_eq and not has_dr and not is_inst and eq_stem_imp:
                matched = True
        require(matched, ("Unaccounted non-registry constant in environment", target, cname))
    return {
        "module_constants": reported_count,
        "source_private_declarations": 0,
        "compiler_private_constants": compiler_priv_count,
        "axioms": sorted(all_axioms),
    }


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
        f"      if let some (.inductInfo iv) := env.find? n then\n"
        f"        IO.println s!\"ENV_IND\\t{{n}}\\t{{iv.ctors}}\"\n"
        f"  IO.println s!\"ENV_AUDIT_DONE COUNT={{count}}\"\n"
    )


def shown(path: Path) -> str:
    return str(path.relative_to(HERE)) if HERE in path.parents else str(path)


def main() -> None:
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out_receipt, out_runs = core.output_paths(RECEIPT, RETAINED)
    retained = out_runs / stamp
    retained.mkdir(parents=True, exist_ok=False)

    index = module_index(require_all=True)
    order = closure(index, TARGET)
    for mod in RESOURCE_MODULES:
        require(mod in order, ("ResourceSpectrum module missing from import closure", mod))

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
                "checker": digest(helpers["check_resource_spectrum.py"]),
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
        "architecture_layer": "L2-resource-spectrum",
        "package": "ResourceSpectrum",
        "python_optimize": not __debug__,
        "retained_run": shown(retained),
        "target_module": TARGET,
        "bridge_module": TARGET,
        "resource_modules": RESOURCE_MODULES,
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
        check_import_isolation(index)

        inherited = [name for name in order if name not in RESOURCE_MODULES]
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
            mod: scan_resource_module(mod, sources[mod], allow_empty=(mod == TARGET))
            for mod in RESOURCE_MODULES
        }
        receipt["not_audited_by_name"] = {"private": [], "unnamed_instance_lines": []}

        command, lean_bin, receipt["lean_resolution"] = core.resolve_lean(HERE, TOOLCHAIN, DEFAULT_LEAN)
        receipt["lean_binary_sha256"] = digest(lean_bin.read_bytes())
        context = [TOOLCHAIN, receipt["lean_binary_sha256"], MATHLIB_REVISION]
        keys = core.module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": str(retained)}
        steps_lock = threading.Lock()
        short_ver = TOOLCHAIN.split(":")[-1].lstrip("v")

        with tempfile.TemporaryDirectory(prefix="resource-spectrum-") as scratch:
            work = Path(scratch)
            env = {**os.environ, "LEAN_PATH": ":".join([str(work)] + [str(p) for p in mpaths])}

            def accept(log: str, driver: str | None, output: str) -> str:
                (retained / log).write_text(output, encoding="utf-8")
                if driver:
                    (retained / driver).write_bytes((work / driver).read_bytes())
                require(re.search(r"\b(?:error|warning)(?:\([^)]*\))?:", output) is None, (log, output))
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
            for mod in RESOURCE_MODULES:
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
            for mod in RESOURCE_MODULES:
                tasks["audit " + mod] = (["compile " + mod], driver_step(mod, "AxiomAudit", audits[mod]))
                tasks["signatures " + mod] = (["compile " + mod], driver_step(mod, "Signatures", sigs[mod]))
                tasks["env_audit " + mod] = (["compile " + mod], driver_step(mod, "EnvAudit", env_audits[mod]))

            sequence = (
                ["version.log"]
                + [name + ".log" for name in order]
                + [mod.replace(".", "") + "AxiomAudit.log" for mod in RESOURCE_MODULES]
                + [mod.replace(".", "") + "Signatures.log" for mod in RESOURCE_MODULES]
                + [mod.replace(".", "") + "EnvAudit.log" for mod in RESOURCE_MODULES]
            )
            try:
                outputs = core.run_graph(tasks)
            finally:
                core.in_serial_order(steps, sequence)
                steps["wall_seconds"] = round(time.perf_counter() - started, 3)

        module_records = []
        env_summaries: dict[str, dict] = {}
        for mod in RESOURCE_MODULES:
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
            env_summary = audit_module_environment(
                outputs["env_audit " + mod],
                registry,
                target=mod,
                allowed_axioms=STANDARD_AXIOMS,
            )
            env_summaries[mod] = env_summary
            module_records.append(
                {
                    "module": mod,
                    "layer": "L2-resource-spectrum",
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
                "inherited_modules": len(inherited),
                "lean_steps_run": len(steps["ran"]),
                "lean_steps_reused": len(steps["reused"]),
                "receipt": str(out_receipt),
            }
        )
    )


if __name__ == "__main__":
    main()
