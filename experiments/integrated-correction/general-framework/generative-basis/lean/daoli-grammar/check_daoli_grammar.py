#!/usr/bin/env python3
"""Verify the unified 0-axiom Init-only `DaoliGrammar` Lean 4 package (Row LU1).

Strictly `-O`-safe (zero `assert` statements; runtime `mc.require(...)`).
Enforces:
- Strict `Init`-only + `Becoming.Kernel.*` + `DaoliGrammar.*` import allowlist across all
  30 `DaoliGrammar` source modules (zero `Mathlib`, zero `OperationalSpace`, zero `Std`).
- Strictly `0` axioms (`[]` — zero `propext`, `Classical.choice`, `Quot.sound`) across every
  authored declaration (public and `private`) and kernel environment constant (`ZERO_AXIOMS`).
- Full kernel environment constant reconciliation (`ENV_CONST`, `ENV_STRUCT`, `ENV_INDUCT`)
  accounting for multi-constructor inductives and Lean 4.30 `_sunfold`/`_sparseCasesOn`/`congr_simp`
  compiler auxiliaries without altering shared `module_checker.py`.
- Zero metaprogramming/escape tokens (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`,
  `partial`, `macro`, `syntax`, `elab`, `run_cmd`, `initialize`).
- Emits `daoli-grammar-verification.json` carrying all standard `check_periphery.py`,
  `check_foundation_freeze.py`, `test_cgg.py`, and Paper 15 `verify_citations.py` fields.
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
import threading
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

core = mc.core
require = mc.require

TARGET = "DaoliGrammar"
RECEIPT = HERE / "daoli-grammar-verification.json"
RETAINED = HERE / "daoli-grammar-checks"
TOOLCHAIN = mc.TOOLCHAIN
DEFAULT_LEAN = mc.DEFAULT_LEAN
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "900"))
ZERO_AXIOMS = mc.ZERO_AXIOMS

EXTRA_DISALLOWED = re.compile(
    r"\b(?:macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|run_cmd|run_meta|"
    r"initialize|builtin_initialize|partial|app_unexpander|infix|infixl|infixr|prefix|postfix)\b"
)
IMPORT_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)\s*$")
ALLOWED_IMPORT_PREFIXES = (
    "Init",
    "Becoming.Kernel.",
    "DaoliGrammar.",
)

EXTENDED_PARENT_AUX_RE = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|match_\d+(?:_\d+)*|eq_\d+|eq_def|_f|_aux_\d+"
    r"|_sunfold|_unsafe_rec|congr_simp|_sparseCasesOn_\d+(?:\.else_eq)?|mutual_\d+)$"
)
INDUCT_TYPE_DR_SUFFIXES = mc.STRUCT_DR_SUFFIXES | {
    "ctorElim",
    "below",
    "brecOn",
    "ibelow",
    "binductionOn",
}
INDUCT_TYPE_AUX_SUFFIXES = mc.STRUCT_AUX_SUFFIXES | {
    "ctorElim",
    "ctorElimType",
    "toCtorIdx",
    "below",
    "below_1",
    "below.casesOn",
    "below.rec",
    "brecOn",
    "brecOn.go",
    "brecOn.eq",
    "brecOn_1",
    "brecOn_1.go",
    "brecOn_1.eq",
    "rec_1",
    "mk.congr_simp",
    "congr_simp",
    "ibelow",
    "binductionOn",
    "binductionOn.go",
    "binductionOn.eq",
    "_sizeOf_2",
    "_sizeOf_2_eq",
}
CTOR_DR_SUFFIXES = ("", ".elim", ".noConfusion")
CTOR_AUX_SUFFIXES = ("", ".elim", ".noConfusion", "._flat_ctor", ".inj", ".injEq", ".sizeOf_spec")

REQUIRED_DECLARATIONS = (
    "DaoliGrammar.valueBase_is_kernel_orderedScale",
    "DaoliGrammar.quasiMetric_is_kernel_quasiDist",
    "DaoliGrammar.unified_substrate_synthesis",
    "CognitiveGrammarAlignment.machiavellian_exact_grammar_witness",
    "FormalChineseContract.formal_chinese_contract_master_theorem",
    "FormalChineseContract.exported_showcases_all_verified_and_safe",
    "FormalChineseContract.metaLift_self_ref_rejected",
    "FormalChineseContract.metaLift_strict_descent_admitted",
    "DaoliGrammar.ClassicalClosure.clf1_huayan_tong_of_yi_conditional",
    "DaoliGrammar.ClassicalClosure.clf1_copresent_padoa_independent",
    "DaoliGrammar.ClassicalClosure.clf1_madhyamaka_second_horn_empty",
    "DaoliGrammar.ClassicalClosure.clf1_bare_reappearance_cannot_separate_xu_from_xinsheng",
    "DaoliGrammar.ClassicalClosure.clf1_g1_eval_iff_holds",
    "DaoliGrammar.ClassicalClosure.clf1_closure_hierarchy_ranking_stance_dependent",
    "DaoliGrammar.ClassicalClosure.clf1_hall_criterion_iff",
    "DaoliGrammar.ClassicalClosure.clf1_classical_closure_master",
    "CognitiveEmpiricalFoundations.slotDisjoint_iff_exactSummary",
    "CognitiveEmpiricalFoundations.relator_erasure_breaks_lossless",
    "CognitiveEmpiricalFoundations.wei_fw2_conflation_leaks",
    "CognitiveEmpiricalFoundations.wei_fw2_split_restores_isolation",
    "DaoliGrammar.FiniteBasisRefinement.b0_spans_wall3_and_mingen11",
    "DaoliGrammar.FiniteBasisRefinement.translateWall3AST_preserves_evalWall3",
    # Atom-level freeness + 8 Wall-3 semantic separations; per-primitive semantic witnesses remain Phase 2.
    "DaoliGrammar.FiniteBasisRefinement.b0_pairwise_padoa_minimal",
    "DaoliGrammar.FiniteBasisRefinement.b0_open_world_incompleteness_boundary",
    "DaoliGrammar.FiniteBasisRefinement.false_specificity_detects_empty_meet",
    "DaoliGrammar.FiniteBasisRefinement.no_emergent_split_under_shared_scope",
    "DaoliGrammar.FiniteBasisRefinement.composition_requires_scope_join",
    "DaoliGrammar.FiniteBasisRefinement.safe_omission_sound_and_compresses",
    "DaoliGrammar.FiniteBasisRefinement.binary_collapse_loses_soundness_compression_or_certainty",
    "DaoliGrammar.FiniteBasisRefinement.fiberSplit_refutes_sound_safelyOmitted",
    "DaoliGrammar.FiniteBasisRefinement.underspecified_known_glyphs_require_guidance",
    "DaoliGrammar.FiniteBasisRefinement.situation_shift_elevates_omitted_to_guidance",
    "DaoliGrammar.FiniteBasisRefinement.monotone_guidance_resolution_respects_fw1",
    "DaoliGrammar.FiniteBasisRefinement.unmapped_yet_routes_strictly_to_open_locus",
    "DaoliGrammar.FiniteBasisRefinement.idiom_drift_atomic_rejects_compositional_split",
    "DaoliGrammar.FiniteBasisRefinement.exemplar_tokens_routing_spec",
    "DaoliGrammar.FiniteBasisRefinement.b0_dynamics_never_entails_s3_stance",
)

SCOPE = (
    "Rule-9 unified 0-axiom Init-only DaoliGrammar package (Row LU1), collapsing "
    "CognitiveSubstrate (CGG2), CognitiveGrammar (CGG1), CognitiveGrammarAlignment (CGG3), "
    "CognitiveEmpiricalFoundations (CGG4), and FormalChineseContract (CGG6) directly onto "
    "Becoming.Kernel.{DissipativeOpen.OrderedScale, Enriched.QuasiDist, Modal}."
)


def audit_source_hygiene(src_path: Path) -> None:
    """Enforce zero meta-escape tokens and strictly Init/Becoming.Kernel/DaoliGrammar imports."""
    text = src_path.read_text(encoding="utf-8")
    code = mc.strict_code_only(text)
    bad = EXTRA_DISALLOWED.search(code)
    require(bad is None, f"Disallowed meta/escape token in {src_path.name}: {bad.group(0) if bad else ''}")
    for lineno, line in enumerate(code.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("import ") or " import " in f" {stripped}":
            m = IMPORT_RE.match(line)
            require(m is not None, f"Malformed import at {src_path.name}:{lineno}: {line}")
            imp = m.group(1)
            require(
                imp.startswith(ALLOWED_IMPORT_PREFIXES),
                f"Disallowed non-Init import at {src_path.name}:{lineno}: {imp}",
            )


def _ctor_shorts(parent: str, ctors_raw: set[str]) -> set[str]:
    shorts: set[str] = set()
    for c in ctors_raw:
        if c.startswith(parent + "."):
            shorts.add(c[len(parent) + 1 :])
        else:
            shorts.add(c.rsplit(".", 1)[-1])
    return shorts


def make_env_audit_driver(mod: str) -> str:
    """Build Lean CommandElabM kernel environment audit script emitting constants, structs, inductives."""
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


def audit_dg_environment(
    env_output: str,
    registry: list[dict[str, str]],
    target: str,
    private_registry: list[dict[str, str]] | None = None,
) -> dict:
    """Strictly verify and reconcile every constant in `target` under ZERO_AXIOMS."""
    comp_priv_re = mc.compiler_private_re(target)
    reg_kinds = {item["name"]: item["kind"] for item in registry}
    priv_prefix = f"_private.{target}.0."
    priv_reg_kinds = {priv_prefix + item["name"]: item["kind"] for item in (private_registry or [])}
    all_reg_kinds = {**reg_kinds, **priv_reg_kinds}

    done = re.search(r"^ENV_AUDIT_DONE COUNT=(\d+)$", env_output, re.M)
    require(done is not None, (target, "Missing ENV_AUDIT_DONE", env_output))
    reported_count = int(done.group(1))

    struct_fields: dict[str, set[str]] = {}
    for sm in re.finditer(r"^ENV_STRUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        struct_fields[sm.group(1).strip()] = {f.strip() for f in sm.group(2).split(",") if f.strip()}

    ctor_shorts_by_parent: dict[str, set[str]] = {}
    for im in re.finditer(r"^ENV_INDUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        pname = im.group(1).strip()
        raw_ctors = {c.strip() for c in im.group(2).split(",") if c.strip()}
        ctor_shorts_by_parent[pname] = _ctor_shorts(pname, raw_ctors)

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
        is_inst, has_dr, eq_stem_imp = m.group(3) == "true", m.group(4) == "true", m.group(5) == "true"
        if "._private." in cname or cname.startswith("_private."):
            if comp_priv_re.fullmatch(cname) is not None and not has_dr and not is_inst:
                compiler_priv_count += 1
            else:
                declared_priv = cname in priv_reg_kinds or any(
                    cname.startswith(p + ".") for p in priv_reg_kinds
                )
                require(declared_priv, ("Private user or unclassified private constant in environment", target, cname))
        require(set(axs) <= ZERO_AXIOMS, ("Non-zero axiom in environment constant", target, cname, axs))
        bad_words = sorted(set(core.name_words(cname)) & core.MARKET_WORDS)
        require(
            cname in core.MARKET_ALLOWED or not bad_words,
            ("Market word in environment constant", target, cname, bad_words),
        )
        env_consts[cname] = (axs, is_inst, has_dr, eq_stem_imp)
        all_axioms.update(axs)

    require(
        len(env_consts) == reported_count and reported_count >= len(all_reg_kinds),
        ("Environment constant count mismatch", target, len(env_consts), reported_count, len(all_reg_kinds)),
    )
    missing = [item["name"] for item in registry if item["name"] not in env_consts]
    require(not missing, ("Scanned declarations missing from environment", target, missing))
    missing_priv = [
        item["name"] for item in (private_registry or [])
        if (priv_prefix + item["name"]) not in env_consts
    ]
    require(not missing_priv, ("Scanned private declarations missing from environment", target, missing_priv))

    for cname, (_, is_inst, has_dr, eq_stem_imp) in env_consts.items():
        if is_inst:
            is_size_of = any(
                all_reg_kinds.get(p) in ("structure", "inductive", "class") and cname == f"{p}._sizeOf_inst"
                for p in all_reg_kinds
            )
            is_class_parent_proj = any(
                all_reg_kinds.get(p) == "class"
                and cname.startswith(p + ".")
                and cname[len(p) + 1 :] in struct_fields.get(p, set())
                for p in all_reg_kinds
            )
            require(
                is_size_of or is_class_parent_proj or all_reg_kinds.get(cname) == "instance",
                ("Undeclared or unnamed typeclass instance in environment", target, cname),
            )
        if has_dr and cname not in all_reg_kinds:
            type_dr = False
            for p, kind in all_reg_kinds.items():
                if kind in ("structure", "inductive", "class") and cname.startswith(p + "."):
                    suf = cname[len(p) + 1 :]
                    if suf in INDUCT_TYPE_DR_SUFFIXES or suf in struct_fields.get(p, set()):
                        type_dr = True
                        break
                    ctors = ctor_shorts_by_parent.get(p, set())
                    if any(suf == ctor + csuf for ctor in ctors for csuf in CTOR_DR_SUFFIXES):
                        type_dr = True
                        break
            require(type_dr, ("Source-authored declaration missing from registry", target, cname))
        if cname in all_reg_kinds or comp_priv_re.fullmatch(cname):
            continue
        matched = False
        for p, kind in all_reg_kinds.items():
            if cname.startswith(p + "."):
                suf = cname[len(p) + 1 :]
                if not has_dr and EXTENDED_PARENT_AUX_RE.fullmatch(suf):
                    matched = True
                    break
                if kind in ("structure", "inductive", "class"):
                    if (
                        suf in INDUCT_TYPE_AUX_SUFFIXES
                        or suf in struct_fields.get(p, set())
                        or (suf.endswith("._default") and suf[: -len("._default")] in struct_fields.get(p, set()))
                        or re.fullmatch(r"_sizeOf_\d+(?:_eq)?", suf)
                    ):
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

    return {
        "module_constants": reported_count,
        "source_private_declarations": len(priv_reg_kinds),
        "compiler_private_constants": compiler_priv_count,
        "axioms": sorted(all_axioms),
    }


def shown(path: Path) -> str:
    return str(path.relative_to(HERE)) if HERE in path.parents else core.shown(path)


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Verify DaoliGrammar Lean 4 package.")
    parser.add_argument("--with-tampers", action="store_true", help="Also run test_daoli_grammar_tampers.py.")
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Run source hygiene, scanner, and market-word checks only without invoking Lean.",
    )
    args = parser.parse_args(argv if argv is not None else sys.argv[1:])
    lean_files = [HERE / "DaoliGrammar.lean", *sorted((HERE / "DaoliGrammar").rglob("*.lean"))]
    require(len(lean_files) == 30, f"Expected 30 Lean files in daoli-grammar/, found {len(lean_files)}")
    for path in lean_files:
        audit_source_hygiene(path)

    index = core.module_index()
    order = mc.closure(index, TARGET)
    own_mods = [m for m in order if m == TARGET or m.startswith(TARGET + ".")]
    require(len(own_mods) == 30, f"Expected 30 DaoliGrammar modules in closure, found {len(own_mods)}")
    for m in order:
        require(m == "GenerativeCore" or m.startswith(("Becoming.", "DaoliGrammar")),
                f"Unexpected non-Kernel/Grammar module in closure: {m}")

    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}

    if args.static_only:
        mc.regression_self_test(target=TARGET)
        total_static_decls = 0
        total_static_thms = 0
        scanned_names: set[str] = set()
        for mod in own_mods:
            src_text = sources[mod].decode("utf-8")
            registry, private_registry = mc.strict_scan_split(src_text, target=mod)
            legacy_scan = mc.normalized_legacy_scan(src_text)
            require(
                not legacy_scan["unnamed_instances"],
                ("unaudited unnamed instances in module", mod, legacy_scan["unnamed_instances"]),
            )
            require(legacy_scan["declarations"] == registry, ("Scanner mismatch", mod))
            require(legacy_scan["private"] == private_registry, ("Private scanner mismatch", mod))
            market = {
                item["name"]: sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
                for item in [*registry, *private_registry]
                if item["name"] not in core.MARKET_ALLOWED and set(core.name_words(item["name"])) & core.MARKET_WORDS
            }
            require(not market, ("disallowed market words in declaration names", mod, market))
            total_static_decls += len(registry)
            total_static_thms += sum(1 for d in registry if d["kind"] in ("theorem", "lemma"))
            scanned_names.update(d["name"] for d in registry)
        for req in REQUIRED_DECLARATIONS:
            require(req in scanned_names, f"Missing required declaration in static scan: {req}")
        print(json.dumps({
            "status": "static_ok",
            "own_modules": len(own_mods),
            "theorem_count": total_static_thms,
            "declarations_count": total_static_decls,
        }))
        return

    out_receipt, out_runs = core.output_paths(RECEIPT, RETAINED)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    retained = out_runs / stamp
    retained.mkdir(parents=True, exist_ok=False)
    helper_paths = [
        Path(__file__).resolve(),
        LEAN_ROOT / "module_checker.py",
        LEAN_ROOT / "becoming/check_becoming.py",
        LEAN_ROOT / "audit_support.py",
    ]
    helpers = {p.name: p.read_bytes() for p in helper_paths}
    digest = core.audit_support.digest
    runner_id = digest(
        json.dumps(
            {
                "checker": digest(helpers["check_daoli_grammar.py"]),
                "engine": digest(helpers["module_checker.py"]),
                "check_becoming": digest(helpers["check_becoming.py"]),
                "scanner": digest(helpers["audit_support.py"]),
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
        "architecture_layer": "L1-L3-constructive",
        "package": "BecomingConstructive",
        "mathlib": False,
        "python_optimize": not __debug__,
        "retained_run": shown(retained),
        "bridge_module": TARGET,
        "compile_order": order,
        "source_paths": {name: str(paths[name].relative_to(LEAN_ROOT)) for name in order},
        "source_sha256": {name: digest(data) for name, data in sources.items()},
        "checker_sha256": {name: digest(data) for name, data in helpers.items()},
        "runner_sha256": runner_id,
        "source_commit": {"main": commit, "copied": sorted(copied)},
        "scope": SCOPE,
        "tampers_checked": False,
        "tamper_count": 0,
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
        mc.regression_self_test(target=TARGET)
        registries: dict[str, list[dict[str, str]]] = {}
        private_registries: dict[str, list[dict[str, str]]] = {}
        for mod in own_mods:
            src_text = sources[mod].decode("utf-8")
            registry, private_registry = mc.strict_scan_split(src_text, target=mod)
            legacy_scan = mc.normalized_legacy_scan(src_text)
            require(
                not legacy_scan["unnamed_instances"],
                ("unaudited unnamed instances in module", mod, legacy_scan["unnamed_instances"]),
            )
            require(legacy_scan["declarations"] == registry, ("Scanner mismatch", mod))
            require(legacy_scan["private"] == private_registry, ("Private scanner mismatch", mod))
            market = {
                item["name"]: sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
                for item in [*registry, *private_registry]
                if item["name"] not in core.MARKET_ALLOWED and set(core.name_words(item["name"])) & core.MARKET_WORDS
            }
            require(not market, ("disallowed market words in declaration names", mod, market))
            registries[mod] = registry
            private_registries[mod] = private_registry

        command, lean_bin, receipt["lean_resolution"] = core.resolve_lean(HERE, TOOLCHAIN, DEFAULT_LEAN)
        receipt["lean_binary_sha256"] = digest(lean_bin.read_bytes())
        context = [TOOLCHAIN, receipt["lean_binary_sha256"]]
        step_runner = core.RUNNER
        keys = core.module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": str(retained)}
        steps_lock = threading.Lock()
        short_ver = TOOLCHAIN.split(":")[-1].lstrip("v")

        with tempfile.TemporaryDirectory(prefix="daoligrammar-") as scratch:
            work = Path(scratch)
            env = {**os.environ, "LEAN_PATH": str(work)}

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
                found = core.reuse(key, out_paths, runner=step_runner) if key else None
                if found:
                    output, origin_info = found
                    with steps_lock:
                        steps["reused"][log] = origin_info
                    return accept(log, driver, output)
                with core.step_lock(key) if key else nullcontext(lambda: None) as beat:
                    found = core.reuse(key, out_paths, runner=step_runner) if key else None
                    if found:
                        output, origin_info = found
                        with steps_lock:
                            steps["reused"][log] = origin_info
                        return accept(log, driver, output)
                    t0 = time.perf_counter()
                    with core.lean_slot(beat, lane="light"):
                        proc = subprocess.run(
                            core.with_lean_threads(command + lean_args),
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
                        core.store(key, out_paths, output, origin, elapsed, runner=step_runner)
                    return output

            started = time.perf_counter()
            receipt["lean_version"] = run(["--version"], "version.log").strip()
            require(
                re.match(rf"^Lean \(version {re.escape(short_ver)}(?:,|\)|\s|$)", str(receipt["lean_version"]))
                is not None,
                receipt["lean_version"],
            )

            for name, data in sources.items():
                dst = work / core.source_file(name)
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(data)

            tasks: dict[str, tuple[list[str], object]] = {}
            for name in order:
                olean = core.source_file(name)[:-5] + ".olean"
                tasks["compile " + name] = (
                    ["compile " + m for m in core.imports_of(sources[name]) if m in keys],
                    lambda n=name, ol=olean: run(["-DwarningAsError=true", "-o", ol, core.source_file(n)], n + ".log", key=keys[n], outputs=(ol,)),
                )

            sequence = ["version.log"] + [name + ".log" for name in order]
            for mod in own_mods:
                reg = registries[mod]
                audit_src = f"import {mod}\n" + "".join(f"#print axioms {d['name']}\n" for d in reg)
                sig_src = f"import {mod}\n" + "".join(
                    f"#check @{d['name']}\n" for d in reg if d["kind"] in ("theorem", "lemma")
                )
                env_src = make_env_audit_driver(mod)
                for label, text in [("AxiomAudit", audit_src), ("Signatures", sig_src), ("EnvAudit", env_src)]:
                    driver = mod.replace(".", "") + label + ".lean"
                    log = mod.replace(".", "") + label + ".log"
                    (work / driver).write_text(text, encoding="utf-8")
                    tasks[f"{label.lower()} {mod}"] = (
                        ["compile " + mod],
                        lambda d=driver, lg=log, t=text: run(
                            [d], lg, key=core.step_key(context, d, t.encode(), keys), driver=d
                        ),
                    )
                    sequence.append(log)

            try:
                results_map = core.run_graph(tasks)
            finally:
                core.in_serial_order(steps, sequence)
                steps["wall_seconds"] = round(time.perf_counter() - started, 3)

            if args.with_tampers:
                tamper_proc = subprocess.run(
                    [sys.executable, "-B", "-O", str(HERE / "test_daoli_grammar_tampers.py")],
                    cwd=str(HERE),
                    env={
                        **os.environ,
                        "BECOMING_OLEAN_ROOT": str(work),
                        "BECOMING_SKIP_RECEIPT_TEST": "1",
                    },
                    text=True,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    timeout=TIMEOUT,
                )
                require(tamper_proc.returncode == 0, ("DaoliGrammar tamper suite failed", tamper_proc.stdout))
                cc_tamper_proc = subprocess.run(
                    [sys.executable, "-B", "-O", str(HERE / "test_classical_closure_tampers.py")],
                    cwd=str(HERE),
                    env={
                        **os.environ,
                        "BECOMING_OLEAN_ROOT": str(work),
                        "BECOMING_SKIP_RECEIPT_TEST": "1",
                    },
                    text=True,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    timeout=TIMEOUT,
                )
                require(cc_tamper_proc.returncode == 0, ("ClassicalClosure tamper suite failed", cc_tamper_proc.stdout))
                receipt["tampers_checked"] = True
                receipt["tamper_count"] = 16

        module_records = []
        env_summaries: dict[str, dict] = {}
        flagships: dict[str, list[str]] = {}
        total_theorems = 0
        total_decls = 0
        for mod in own_mods:
            reg = registries[mod]
            output = results_map[f"axiomaudit {mod}"]
            dependencies: dict[str, list[str]] = {}
            for item in reg:
                dname = item["name"]
                if f"'{dname}' does not depend on any axioms" in output:
                    dependencies[dname] = []
                    continue
                found = re.search(r"'" + re.escape(dname) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
                require(found is not None, (mod, dname, output))
                axs = sorted(a.strip() for a in found.group(1).split(",") if a.strip())
                require(set(axs) <= ZERO_AXIOMS, (mod, dname, axs))
                dependencies[dname] = axs
            for sym, axs in dependencies.items():
                if sym.startswith((
                    "DaoliGrammar.", "CognitiveSubstrate.", "CognitiveGrammar.",
                    "CognitiveGrammarAlignment.", "CognitiveEmpiricalFoundations.", "FormalChineseContract.",
                )):
                    flagships[sym] = axs
            env_summary = audit_dg_environment(
                results_map[f"envaudit {mod}"],
                reg,
                target=mod,
                private_registry=private_registries[mod],
            )
            env_summaries[mod] = env_summary
            thm_cnt = sum(1 for d in reg if d["kind"] in ("theorem", "lemma"))
            total_theorems += thm_cnt
            total_decls += len(reg)
            module_records.append({
                "module": mod,
                "source": str(paths[mod].relative_to(LEAN_ROOT)),
                "theorem_count": thm_cnt,
                "declaration_count": len(reg),
                "declarations": reg,
                "axiom_dependencies": dependencies,
                "env_audit": env_summary,
                "kernel_checked": True,
            })

        for req in REQUIRED_DECLARATIONS:
            require(req in flagships, f"Missing required flagship theorem in receipt: {req}")
            require(flagships[req] == [], f"Expected 0 axioms on {req}, got {flagships[req]}")

        require(all(paths[n].read_bytes() == data for n, data in sources.items()), "Sources changed during run")
        require(all(p.read_bytes() == helpers[p.name] for p in helper_paths), "Checker changed during run")
        require(digest(lean_bin.read_bytes()) == receipt["lean_binary_sha256"], "Compiler changed during run")

        receipt["axiom_profile"] = []
        receipt["own_module_count"] = len(own_mods)
        receipt["theorem_count"] = total_theorems
        receipt["declarations_count"] = total_decls
        receipt["flagship_theorems"] = flagships
        receipt["environment_audit"] = env_summaries
        receipt["modules"] = module_records
        receipt["artifact_sha256"] = {
            p.name: digest(p.read_bytes()) for p in sorted(retained.iterdir()) if p.is_file()
        }
        receipt["status"] = "passed"
    except Exception as exc:
        receipt["status"] = "failed"
        receipt["error"] = str(exc)
        raise
    finally:
        core.publish_receipt(out_receipt, retained, receipt)

    print(json.dumps({
        "status": receipt["status"],
        "own_modules": len(own_mods),
        "theorem_count": total_theorems,
        "declarations_count": total_decls,
        "axiom_profile": receipt["axiom_profile"],
        "lean_steps_ran": len(steps["ran"]),
        "lean_steps_reused": len(steps["reused"]),
    }))


if __name__ == "__main__":
    main()
