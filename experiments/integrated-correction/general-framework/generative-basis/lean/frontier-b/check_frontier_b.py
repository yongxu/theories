#!/usr/bin/env python3
"""Check the `FrontierB` package (`FB1`–`FB4` + `FrontierB.Synthesis`).

AI-written (Rows `FB1`–`FB4` package verifier, 3 December 2026).

Strictly `-O`-safe (zero bare `assert` statements; every verification invariant uses
explicit runtime `require(...)`). Enforces:
- Strictly `[]` (`0` axioms) on EVERY authored declaration in `FrontierB.RevealedPreferenceCore`
  (only compiler-generated `.injEq` lemmas, if any, may depend on `propext`), plus strict import
  isolation forbidding direct `Std` and direct/transitive `Mathlib`, L2/L3, and downstream L2
  `FrontierB` imports (`Std` enters transitively only via upstream frozen
  `Becoming.Kernel.Modal -> GenerativeCore`).
- Strict L2 isolation (zero project-L3 imports such as `QuantumOperatorLayer` or `UmegakiDPI`) on
  `FrontierB.MarkovBasinStability`, `FrontierB.ContinuousOntologyDiscovery`, and
  `FrontierB.TrustWriteSeparation`.
- Standard Lean/Mathlib axioms `<= {"propext", "Classical.choice", "Quot.sound"}` on
  `FrontierB.MarkovBasinStability`, `FrontierB.PostQuantumUniversality`,
  `FrontierB.ContinuousOntologyDiscovery`, `FrontierB.TrustWriteSeparation`,
  `FrontierB.Synthesis`, and `FrontierB`.
- Frozen `Becoming` core never imports any `FrontierB` module.
- Every transitive inherited module matches a passed receipt under `lean/` via `core.passed_receipts`.
- Full `module_checker.strict_scan`, legacy-scanner cross-check, `MARKET_WORDS` compliance,
  `#print axioms`, `#check @`, and kernel environment constant reconciliation, writing
  `frontier-b-verification.json` plus a retained run folder.
"""
from __future__ import annotations

from contextlib import nullcontext
from datetime import datetime, timezone
import argparse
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

TARGET = "FrontierB"
SUBMODULES = [
    "FrontierB.RevealedPreferenceCore",
    "FrontierB.MarkovBasinStability",
    "FrontierB.PostQuantumUniversality",
    "FrontierB.ContinuousOntologyDiscovery",
    "FrontierB.TrustWriteSeparation",
    "FrontierB.Synthesis",
]
FB_MODULES = SUBMODULES + [TARGET]
ZERO_AXIOM_MODULES = frozenset({
    "FrontierB.RevealedPreferenceCore",
})
L2_NO_L3_MODULES = frozenset({
    "FrontierB.MarkovBasinStability",
    "FrontierB.ContinuousOntologyDiscovery",
    "FrontierB.TrustWriteSeparation",
})
FORBIDDEN_ZERO_AXIOM_PREFIXES = (
    "Std",
    "Lean",
    "Mathlib",
    "OperationalSpace",
    "ProbabilityCore",
    "ObservationalChannels",
    "RealDynamics",
    "FreeEnergyReals",
    "ExpectedFreeEnergyReals",
    "QuantumOperatorLayer",
    "QuantumMultiBody",
    "UmegakiDPI",
    "UniversalKernel",
    "ResourceSpectrum",
    "PassThrough",
    "OverlappingBoundaries",
    "OpenConcern",
    "ScaleIrreducibility",
    "ConstructiveSynthesis",
    "SymbolicFlow",
    "OpenFrontier.EvolvingCertificates",
    "OpenFrontier.NonMarkovRobustness",
    "OpenFrontier.BasinSelectionFirewall",
    "OpenFrontier.InfiniteDimAndRecovery",
    "OpenFrontier.AsymmetricZhige",
    "OpenFrontier.Synthesis",
    "FrontierB.MarkovBasinStability",
    "FrontierB.PostQuantumUniversality",
    "FrontierB.ContinuousOntologyDiscovery",
    "FrontierB.TrustWriteSeparation",
    "FrontierB.Synthesis",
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

RECEIPT = HERE / "frontier-b-verification.json"
RETAINED = HERE / "frontier-b-checks"
TOOLCHAIN = mc.TOOLCHAIN
DEFAULT_LEAN = mc.DEFAULT_LEAN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION
EXTERNAL = mc.EXTERNAL
STANDARD_AXIOMS = mc.STANDARD_AXIOMS
ZERO_AXIOMS = mc.ZERO_AXIOMS
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "900"))
EXTRA_DISALLOWED_TOKENS = re.compile(r"\b(?:partial|unsafe)\b")

# Note: Lean 4 generates safe (`ConstantInfo.isUnsafe = false`, `has_dr = false`) `._unsafe_rec`
# codegen helpers for total structurally recursive `def`s; genuine `partial`/`unsafe` definitions
# are blocked BOTH by `EXTRA_DISALLOWED_TOKENS` at scan time and by `require(not is_unsafe, ...)`
# on every kernel `ENV_CONST` record.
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
CTOR_AUX_SUFFIXES = ("", ".elim", ".noConfusion", "._flat_ctor", ".inj", ".injEq", ".sizeOf_spec", ".congr_simp")

SCOPE = (
    "FrontierB (Rows FB1-FB4, 4-track L1/L2/L3 Lean-first advance on Section B Substantive Frontiers): "
    "FB1 RevealedPreferenceCore (0-axiom Init L1: operational revealed-preference emergence without supplied "
    "Weighting, 3-active-item ordinally non-additive synergy3 witness + cardinally non-additive clearing witness, "
    "Condorcet/proxy-capture countermodels, Firewall 2) "
    "+ MarkovBasinStability (L2: finite-state birth-death KMR Markov-chain stationary uniqueness kmrStationary_unique "
    "and Filter.Tendsto eps -> 0+ stochastic stability driven by invariant-payoff interface knobs, Firewall-1 coupled "
    "unrefutedScenarios Donsker-Varadhan precautionary widening on conePlantRun at T=5, and Firewall-2 ceiling); "
    "FB2 PostQuantumUniversality (L2/L3: infinite-dimensional non-commutative hybrid Type I l1(Nat, HermMat (Fin 2)) "
    "BaseNormSpace with Pauli incompatibility, CPTP DPI, nontrivial block-0 PassThrough stack contraction, Heisenberg "
    "fixed-point blindness; post-quantum gbit square-base BaseNormSpace + PR-box CHSH = 4 + universal finite-dimensional "
    "quantum Tsirelson bound |CHSH| <= 2*sqrt(2); substrate-universal four-state midpoint BBLW no-broadcasting obstruction "
    "unifying classical simplex, quantum L3, and post-quantum gbit; and honest ContractiveDivergenceSystem JRSWW "
    "recovery interface instantiated with strict contraction by UmegakiDPI); "
    "FB3 ContinuousOntologyDiscovery (L2 Track C: continuous neural null-space blindness, constructive Gram-Schmidt "
    "orthogonal rank-1 feature birth without prestated catalogs with zero interference on prior span, physically "
    "realizable ViabilityConeState.ofFrame with orthonormalFrame_card_le_dim and clearingBirth_finite_step_ceiling, "
    "nontrivial Bernoulli(3/8) drift-biased deflated Ville witness, concrete d=3 m=1->2 witness, Firewalls 1-2); "
    "FB4 TrustWriteSeparation (L2 B6+B2: 4 non-oracle trust-reserve observables, open-loop coupled policy-judge self-refit "
    "vs. fixed-reference write-access isolation & SymbolicOrgGame trust phase flip, observation-dependent canaryEFactor "
    "product e-process firing at t_star=2 into TwoPhaseCliffSpec.atAlarm + beyond-radius/lag walls, conditional "
    "dUntrustedGivenB2 B2+DAOLI defense-in-depth + file/aggregate H_NOISY & correlated-failure witnesses, Firewalls 1-2); "
    "plus full-coverage Synthesis and import-only root FrontierB."
)


def require(cond: bool, msg: object) -> None:
    """-O-safe runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def module_index(require_all: bool = True) -> dict[str, list[Path]]:
    """Return the `lean/` module index and verify all `FrontierB` files resolve."""
    index = core.module_index()
    for mod, paths in list(index.items()):
        if "." not in mod and len(paths) > 1:
            rooted = [p for p in paths if p.parent.parent == LEAN_ROOT]
            if rooted:
                index[mod] = rooted
    if require_all:
        for mod in FB_MODULES:
            expected = HERE / (mod.replace(".", "/") + ".lean")
            require(expected.is_file(), ("Missing FrontierB module file", mod, str(expected)))
            require(
                index.get(mod) == [expected],
                ("FrontierB module resolution mismatch", mod, [str(p) for p in index.get(mod, [])]),
            )
    return index


def imports_of_bytes(data: bytes, include_std: bool = False) -> list[str]:
    """Parse non-Std Lean imports (or all imports when `include_std=True`) from source bytes (-O-safe)."""
    code = mc.strict_code_only(data.decode("utf-8"))
    found = re.findall(
        r"^\s*(?:(?:public|private)\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.'-]+)\b",
        code,
        re.M,
    )
    return [
        m.strip()
        for m in found
        if include_std or (m.strip() != "Std" and not m.strip().startswith("Std."))
    ]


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


def check_isolation(index: dict[str, list[Path]]) -> None:
    """Enforce zero-axiom L1 isolation, L2-no-L3 isolation, and Becoming core immutability."""
    core_closure = closure(index, "Becoming")
    for mod in FB_MODULES:
        require(mod not in core_closure, ("Frozen Becoming core imports FrontierB module", mod))

    for mod in sorted(L2_NO_L3_MODULES):
        require(mod in index and len(index[mod]) == 1, ("Missing L2-isolated module", mod))
        for raw_self_dep in imports_of_bytes(index[mod][0].read_bytes(), include_std=True):
            for forbidden in FORBIDDEN_L2_L3_PREFIXES:
                require(
                    raw_self_dep != forbidden and not raw_self_dep.startswith(forbidden + "."),
                    ("Forbidden L3/meta direct import in L2 FrontierB module", mod, raw_self_dep, forbidden),
                )
        trans = closure(index, mod)
        for dep in trans:
            for forbidden in FORBIDDEN_L2_L3_PREFIXES:
                require(
                    dep != forbidden and not dep.startswith(forbidden + "."),
                    ("Forbidden L3/operator package in L2 FrontierB module closure", mod, dep, forbidden),
                )
            for raw_dep in imports_of_bytes(index[dep][0].read_bytes(), include_std=True):
                for forbidden in FORBIDDEN_L2_L3_PREFIXES:
                    require(
                        raw_dep != forbidden and not raw_dep.startswith(forbidden + "."),
                        ("Forbidden L3/meta transitive import in L2 FrontierB module", mod, dep, raw_dep, forbidden),
                    )

    for mod in sorted(ZERO_AXIOM_MODULES):
        require(mod in index and len(index[mod]) == 1, ("Missing zero-axiom module", mod))
        for raw_self_dep in imports_of_bytes(index[mod][0].read_bytes(), include_std=True):
            for forbidden in FORBIDDEN_ZERO_AXIOM_PREFIXES:
                require(
                    raw_self_dep != forbidden and not raw_self_dep.startswith(forbidden + "."),
                    ("Zero-axiom direct forbidden import violation", mod, raw_self_dep, forbidden),
                )
        trans = closure(index, mod)
        for dep in trans:
            if dep == mod:
                continue
            for forbidden in FORBIDDEN_ZERO_AXIOM_PREFIXES:
                require(
                    dep != forbidden and not dep.startswith(forbidden + "."),
                    ("Zero-axiom isolation violation", mod, dep, forbidden),
                )
            for raw_dep in imports_of_bytes(index[dep][0].read_bytes(), include_std=True):
                for forbidden in FORBIDDEN_ZERO_AXIOM_PREFIXES:
                    if forbidden == "Std" and dep == "GenerativeCore":
                        continue
                    require(
                        raw_dep != forbidden and not raw_dep.startswith(forbidden + "."),
                        ("Zero-axiom transitive external import violation", mod, dep, raw_dep),
                    )


def scan_fb_module(name: str, data: bytes) -> list[dict[str, str]]:
    """Run `-O`-safe hygiene, `module_checker.strict_scan`, legacy cross-check, and `MARKET_WORDS`."""
    source = data.decode("utf-8")
    user_prefix = "/" + "Users/"
    require(user_prefix not in source, (name, "Hardcoded user home path found in source"))

    code = mc.strict_code_only(source)
    bad_tok = mc.DISALLOWED_TOKENS.search(code)
    require(
        bad_tok is None,
        (name, "Disallowed token or declaration keyword in source", bad_tok.group(0) if bad_tok else None),
    )
    extra_bad = EXTRA_DISALLOWED_TOKENS.search(code)
    require(
        extra_bad is None,
        (name, "Disallowed partial/unsafe keyword in source", extra_bad.group(0) if extra_bad else None),
    )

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
    prefix = induct_name + "."
    return {c[len(prefix):] for c in full_ctors if c.startswith(prefix)}


def audit_module_environment(
    env_output: str,
    registry: list[dict[str, str]],
    target: str,
    allowed_axioms: frozenset[str],
) -> dict:
    """Reconcile every compiled constant owned by `target` in the Lean environment."""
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
        r"^ENV_CONST\t([^\t\n]+)\t\[([^\]]*)\]\t(true|false)\t(true|false)\t(true|false)\t(true|false)$",
        env_output,
        re.M,
    ):
        cname = m.group(1).strip()
        axs = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
        is_inst, has_dr, eq_stem_imp, is_unsafe = (
            m.group(3) == "true",
            m.group(4) == "true",
            m.group(5) == "true",
            m.group(6) == "true",
        )
        require(not is_unsafe, ("Unsafe constant in environment", target, cname))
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
        f"      let isUnsafe := match env.find? n with | some ci => ci.isUnsafe | none => false\n"
        f"      IO.println s!\"ENV_CONST\\t{{n}}\\t{{axs.toList}}\\t{{isInst}}\\t{{dr.isSome}}\\t{{eqStemImp}}\\t{{isUnsafe}}\"\n"
        f"      if let some si := getStructureInfo? env n then\n"
        f"        IO.println s!\"ENV_STRUCT\\t{{n}}\\t{{si.fieldNames.toList}}\"\n"
        f"      if let some (.inductInfo ii) := env.find? n then\n"
        f"        IO.println s!\"ENV_INDUCT\\t{{n}}\\t{{ii.ctors}}\"\n"
        f"  IO.println s!\"ENV_AUDIT_DONE COUNT={{count}}\"\n"
    )


def shown(path: Path) -> str:
    return str(path.relative_to(HERE)) if HERE in path.parents else str(path)


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify FrontierB package (supports --with-tampers).")
    parser.add_argument(
        "--with-tampers",
        action="store_true",
        help="Run test_frontier_b_tampers.py against the freshly compiled workspace.",
    )
    args, _ = parser.parse_known_args()
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out_receipt, out_runs = core.output_paths(RECEIPT, RETAINED)
    retained = out_runs / stamp
    retained.mkdir(parents=True, exist_ok=False)

    index = module_index(require_all=True)
    order = closure(index, TARGET)
    for mod in FB_MODULES:
        require(mod in order, ("FrontierB module missing from import closure", mod))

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
                "checker": digest(helpers["check_frontier_b.py"]),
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
        "architecture_layer": "L1/L2/L3-frontier-b",
        "package": "FrontierB",
        "python_optimize": not __debug__,
        "tampers_checked": False,
        "retained_run": shown(retained),
        "target_module": TARGET,
        "bridge_module": TARGET,
        "frontier_b_modules": FB_MODULES,
        "zero_axiom_modules": sorted(ZERO_AXIOM_MODULES),
        "l2_no_l3_modules": sorted(L2_NO_L3_MODULES),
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
        check_isolation(index)

        inherited = [name for name in order if name not in FB_MODULES]
        receipts = [
            item
            for item in core.passed_receipts(exclude=(RECEIPT, RETAINED, out_receipt, out_runs))
            if item[1].get("toolchain") == TOOLCHAIN
        ]
        matches = {}
        for name in inherited:
            found = core.receipts_for(name, paths[name], receipt["source_sha256"][name], receipts)
            require(
                bool(found),
                ("Inherited module has no toolchain-matching passed receipt for its current bytes", name, TOOLCHAIN),
            )
            matches[name] = found
        receipt["inherited_receipts"] = matches

        mc.regression_self_test(target=TARGET)
        mpaths = mc.mathlib_path(MATHLIB_REVISION, TOOLCHAIN)
        registries = {
            mod: scan_fb_module(mod, sources[mod])
            for mod in FB_MODULES
        }
        receipt["not_audited_by_name"] = {"private": [], "unnamed_instance_lines": []}

        command, lean_bin, receipt["lean_resolution"] = core.resolve_lean(HERE, TOOLCHAIN, DEFAULT_LEAN)
        receipt["lean_binary_sha256"] = digest(lean_bin.read_bytes())
        context = [TOOLCHAIN, receipt["lean_binary_sha256"], MATHLIB_REVISION]
        keys = core.module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": str(retained)}
        steps_lock = threading.Lock()
        short_ver = TOOLCHAIN.split(":")[-1].lstrip("v")

        with tempfile.TemporaryDirectory(prefix="frontier-b-") as scratch:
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
            for mod in FB_MODULES:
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
            for mod in FB_MODULES:
                tasks["audit " + mod] = (["compile " + mod], driver_step(mod, "AxiomAudit", audits[mod]))
                tasks["signatures " + mod] = (["compile " + mod], driver_step(mod, "Signatures", sigs[mod]))
                tasks["env_audit " + mod] = (["compile " + mod], driver_step(mod, "EnvAudit", env_audits[mod]))

            sequence = (
                ["version.log"]
                + [name + ".log" for name in order]
                + [mod.replace(".", "") + "AxiomAudit.log" for mod in FB_MODULES]
                + [mod.replace(".", "") + "Signatures.log" for mod in FB_MODULES]
                + [mod.replace(".", "") + "EnvAudit.log" for mod in FB_MODULES]
            )
            try:
                outputs = core.run_graph(tasks)
            finally:
                core.in_serial_order(steps, sequence)
                steps["wall_seconds"] = round(time.perf_counter() - started, 3)

            if args.with_tampers:
                tamper_env = {
                    **os.environ,
                    "BECOMING_OLEAN_ROOT": str(work),
                    "BECOMING_SKIP_RECEIPT_TEST": "1",
                }
                tamper_proc = subprocess.run(
                    [sys.executable, "-B", "-O", str(HERE / "test_frontier_b_tampers.py")],
                    env=tamper_env,
                    capture_output=True,
                    text=True,
                    timeout=max(TIMEOUT, 600),
                )
                require(
                    tamper_proc.returncode == 0,
                    ("test_frontier_b_tampers.py failed", tamper_proc.stdout, tamper_proc.stderr),
                )
                receipt["tampers_checked"] = True
                receipt["tamper_count"] = 14

        module_records = []
        env_summaries: dict[str, dict] = {}
        for mod in FB_MODULES:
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
            layer_name = (
                "L1-zero-axiom"
                if mod in ZERO_AXIOM_MODULES
                else ("L2-frontier-b" if mod in L2_NO_L3_MODULES else "L2/L3-frontier-b")
            )
            module_records.append(
                {
                    "module": mod,
                    "layer": layer_name,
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
        all_axioms = sorted(
            {a for r in module_records for aa in r["axiom_dependencies"].values() for a in aa}
        )
        zero_axiom_actual = sorted(
            {
                a
                for r in module_records
                if r["module"] in ZERO_AXIOM_MODULES
                for aa in r["axiom_dependencies"].values()
                for a in aa
            }
        )
        inj_eq_by_mod = {
            mod: env_summaries[mod].get("compiler_inj_eq_propext", [])
            for mod in sorted(ZERO_AXIOM_MODULES)
        }
        receipt["summary"] = {
            "total_theorems": sum(r["theorems"] for r in module_records),
            "total_declarations": sum(len(r["declarations"]) for r in module_records),
            "total_environment_constants": sum(r["environment_constants"] for r in module_records),
            "authored_axioms": all_axioms,
            "authored_zero_axiom_modules_axioms": zero_axiom_actual,
            "compiler_inj_eq_propext_count": sum(len(v) for v in inj_eq_by_mod.values()),
            "compiler_inj_eq_propext_by_module": inj_eq_by_mod,
            "inherited_modules": len(inherited),
            "inherited_toolchain": TOOLCHAIN,
        }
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

    summary_out = {
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "modules": {r["module"]: len(r["declarations"]) for r in receipt["modules"]},
        **receipt["summary"],
        "lean_steps_run": len(steps["ran"]),
        "lean_steps_reused": len(steps["reused"]),
        "receipt": str(out_receipt),
    }
    print(json.dumps(summary_out))


if __name__ == "__main__":
    main()
