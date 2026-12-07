#!/usr/bin/env python3
"""Check the `SeeingTheWay` (`«见道»`) 0-axiom L1 package.

AI-written (Row JD1 package checker, 3 December 2026 — hardened v2 after Codex & referee audits).

Strictly `-O`-safe (zero bare `assert` statements; every check uses explicit runtime `require(...)`).
Enforces:
- Pure `0` axioms (`[]`, zero Mathlib, zero L2/L3) on EVERY authored declaration across ALL 6 modules
  (`Glyphs`, `MindAndContext`, `SelectionAndShift`, `NonDualityAndWay`, `FirewallsAndWitnesses`,
  and import-only umbrella root `SeeingTheWay`).
- Strict import ALLOWLIST audited at BOTH source level (comment-stripped, indentation/modifier-aware,
  rejecting obfuscated/malformed `import` lines) AND kernel `.olean` header level (`ENV_IMPORT`) on
  EVERY module including `SeeingTheWay` root and all transitive dependencies: direct imports in
  `SeeingTheWay*` may only reference `SeeingTheWay.*`, `Becoming.*`, `GenerativeCore`,
  `InquirySufficiency`, `RelationalRenewal`, or `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`
  (zero direct `Std`, zero `Lean`, zero `Mathlib`, zero L2/L3); transitive inherited `Std` is permitted
  ONLY in `GenerativeCore`.
- Frozen `Becoming` core never imports any `SeeingTheWay` module.
- Metaprogramming/escape token block (`macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`,
  `run_cmd`, `run_meta`, `initialize`, `builtin_initialize`, `partial`, `app_unexpander`, unscoped
  `notation`/`infix`/`prefix`/`postfix`).
- Exact per-module `ALLOWED_SYNTAX_SUGAR` set-equality check, `ci.isUnsafe` audit,
  registered-prefix-anchored private matcher regex, explicit top-level reporting of both authored-decl
  axioms (`[]`) and compiler-generated `*.mk.injEq` `propext` lemmas, `set_option pp.notation false` on
  signature checks, and an independently typed kernel-checked `AcceptanceContracts.lean` verifying all
  8 notation `rfl` expansions and every flagship theorem contract.
"""
from __future__ import annotations

import argparse
from contextlib import nullcontext
from datetime import datetime, timezone
import hashlib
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

TARGET = "SeeingTheWay"
SUBMODULES = [
    "SeeingTheWay.Glyphs",
    "SeeingTheWay.MindAndContext",
    "SeeingTheWay.SelectionAndShift",
    "SeeingTheWay.NonDualityAndWay",
    "SeeingTheWay.FirewallsAndWitnesses",
]
STW_MODULES = SUBMODULES + [TARGET]
ZERO_AXIOM_MODULES = frozenset(STW_MODULES)

# Strict allowlist for direct and transitive imports (no open blacklist).
ALLOWED_LOCAL_EXACT = frozenset({
    "GenerativeCore",
    "InquirySufficiency",
    "RelationalRenewal",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureTheory",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureClocks",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureOpenFuture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureWitnesses",
})
ALLOWED_LOCAL_PREFIXES = ("SeeingTheWay.", "Becoming.")
ALLOWED_INHERITED_EXTERNAL = frozenset({"Std"})
ALLOWED_STD_IMPORTERS = frozenset({"GenerativeCore"})
IMPORT_LINE_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.\u0080-\uffff]+)\s*$")

# Extra source hygiene tokens banned in SeeingTheWay modules (closing macro/elab/unexpander/partial).
STW_DISALLOWED_TOKENS = re.compile(
    r"\b(?:macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|run_cmd|run_meta|"
    r"initialize|builtin_initialize|partial|app_unexpander|infix|infixl|infixr|prefix|postfix)\b"
)
UNSCOPED_NOTATION_RE = re.compile(r"(?m)^\s*(?!scoped\s+)(?:local\s+)?notation\b")

# Exact approved Lean 4 compiler-generated constants for our 8 `scoped notation` declarations.
ALLOWED_SYNTAX_SUGAR: dict[str, frozenset[str]] = {
    "SeeingTheWay.Glyphs": frozenset({
        "«见道».«term闭[_]_»",
        "«见道».«_aux_SeeingTheWay_Glyphs___macroRules_见道_term闭[_]__1»",
        "«见道»._aux_SeeingTheWay_Glyphs___unexpand_Becoming_Kernel_Modal_Closed_1",
        "«见道».«term承[_]__»",
        "«见道».«_aux_SeeingTheWay_Glyphs___macroRules_见道_term承[_]___1»",
        "«见道»._aux_SeeingTheWay_Glyphs___unexpand_Becoming_Kernel_Modal_Box_1",
        "«见道».«term核[_]»",
        "«见道».«_aux_SeeingTheWay_Glyphs___macroRules_见道_term核[_]_1»",
        "«见道»._aux_SeeingTheWay_Glyphs___unexpand_Becoming_Kernel_Modal_Gfp_1",
        "«见道».«term同[_]__»",
        "«见道».«_aux_SeeingTheWay_Glyphs___macroRules_见道_term同[_]___1»",
        "«见道»._aux_SeeingTheWay_Glyphs___unexpand_Becoming_Kernel_Modal_ContextEq_1",
        "«见道».«term独[_]»",
        "«见道».«_aux_SeeingTheWay_Glyphs___macroRules_见道_term独[_]_1»",
        "«见道»._aux_SeeingTheWay_Glyphs___unexpand_Becoming_Kernel_Modal_ParamIndep_1",
        "«见道».«term通[_,_]»",
        "«见道».«_aux_SeeingTheWay_Glyphs___macroRules_见道_term通[_,_]_1»",
        "«见道»._aux_SeeingTheWay_Glyphs___unexpand_Becoming_Kernel_Modal_ExactSummary_1",
        "«见道».«term前[_]⊩_»",
        "«见道».«_aux_SeeingTheWay_Glyphs___macroRules_见道_term前[_]⊩__1»",
    }),
    "SeeingTheWay.MindAndContext": frozenset({
        "«见道».«term_⊨道[_]»",
        "«见道».«_aux_SeeingTheWay_MindAndContext___macroRules_见道_term_⊨道[_]_1»",
        "«见道».«_aux_SeeingTheWay_MindAndContext___unexpand_见道_识道_1»",
    }),
    "SeeingTheWay.SelectionAndShift": frozenset(),
    "SeeingTheWay.NonDualityAndWay": frozenset(),
    "SeeingTheWay.FirewallsAndWitnesses": frozenset(),
    "SeeingTheWay": frozenset(),
}

RECEIPT = HERE / "seeing-the-way-verification.json"
RETAINED = HERE / "seeing-the-way-checks"
TOOLCHAIN = mc.TOOLCHAIN
DEFAULT_LEAN = mc.DEFAULT_LEAN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION
EXTERNAL = mc.EXTERNAL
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
    "SeeingTheWay (Row JD1, «见道», strictly 0-axiom L1 in Chinese glyph × math notation; zero Mathlib, "
    "zero L2/L3; depends only on Init, Becoming.*, ReflectiveCaptureAndOpenFuture, and inherited Std via GenerativeCore): "
    "SeeingTheWay.Glyphs (objective world-invariant «道» as Gfp, «耗散入道» with explicit Rule 2 gate 前[...] ⊩ ..., "
    "grammar closure join, label-independence hygiene); "
    "SeeingTheWay.MindAndContext (non-scalar situational viability specialized on «道场», 4-state 2-context world «四态场» "
    "separating «齐活» from «道», operational Fin-capacity separation «容阶与见道双分离», exact ToM equivalence "
    "«共见当且仅当全阶重测», derived common sight «齐识则共见», and symmetric two-agent partition ToM hierarchy «有限重测不足共见»); "
    "SeeingTheWay.SelectionAndShift (reward-coupled selection «择所生», interface & reward blindness «择盲不生见道»/«奖偏亦不生见道», "
    "self-blinding loop joined to «自蔽场», fixed-rule context-coupled AI mind «机心», anti-slogan wall, constructive "
    "fiberDecode selection shift «迁择开明定理», and witness-port upgrade); "
    "SeeingTheWay.NonDualityAndWay (automorphism invariance «易名道不变»/«易名转识道», selection-using «共世同源», "
    "«立场不变即无彼我», local significance extension «关切之源», and single-world joined flagship «同见即道»); "
    "SeeingTheWay.FirewallsAndWitnesses (4-state single-world witness «人机正见证» with rel = «四态场».«缘», "
    "Firewall 1 preserving ¬ conePlantPremise, Firewall 2 refuting both Unrestricted and StandpointInvariant + "
    "same-relation counterexample «去无偏则失普遍关切», and unweakened master synthesis «见道总纲»); "
    "and import-only root SeeingTheWay."
)


def require(cond: bool, msg: object) -> None:
    """-O-safe runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def raw_imports_of_bytes(data: bytes) -> list[str]:
    """Parse ALL Lean imports from comment-stripped source bytes without dropping `Std` or `Lean`,
    handling leading whitespace and `public`/`meta` prefixes, and rejecting malformed/obfuscated forms."""
    code = mc.strict_code_only(data.decode("utf-8"))
    imports: list[str] = []
    for line in code.splitlines():
        if not re.search(r"\bimport\b", line):
            continue
        m = IMPORT_LINE_RE.match(line)
        require(m is not None, ("Unsupported or malformed import syntax", line))
        mod = m.group(1)
        require(mod != "all", ("Unsupported `import all` syntax", line))
        imports.append(mod)
    return imports


def imports_of_bytes(data: bytes) -> list[str]:
    """Local non-external imports (filtering only allowed inherited `Std` for local topological build)."""
    return [dep for dep in raw_imports_of_bytes(data) if dep not in ALLOWED_INHERITED_EXTERNAL]


def is_allowed_local_dep(name: str) -> bool:
    return name in ALLOWED_LOCAL_EXACT or any(name.startswith(p) for p in ALLOWED_LOCAL_PREFIXES)


def validate_module_raw_imports(mod: str, raw_deps: list[str], *, is_stw: bool) -> None:
    """Enforce strict import allowlist on EVERY direct import edge of `mod`."""
    for dep in raw_deps:
        if is_stw:
            require(
                is_allowed_local_dep(dep),
                ("Disallowed direct import in SeeingTheWay module", mod, dep),
            )
        else:
            allowed_std = dep in ALLOWED_INHERITED_EXTERNAL and mod in ALLOWED_STD_IMPORTERS
            require(
                is_allowed_local_dep(dep) or allowed_std,
                ("Disallowed transitive import in inherited module", mod, dep),
            )


def module_index(require_all: bool = True) -> dict[str, list[Path]]:
    """Return the `lean/` module index and verify all `SeeingTheWay` files resolve."""
    index = core.module_index()
    if require_all:
        for mod in STW_MODULES:
            expected = HERE / (mod.replace(".", "/") + ".lean")
            require(expected.is_file(), ("Missing SeeingTheWay module file", mod, str(expected)))
            require(
                index.get(mod) == [expected],
                ("SeeingTheWay module resolution mismatch", mod, [str(p) for p in index.get(mod, [])]),
            )
    return index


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
    """Audit EVERY direct and transitive import edge of EVERY `SeeingTheWay` module (including
    `SeeingTheWay` root itself and external imports like `Lean`, `Std`, `Mathlib`)."""
    for mod in sorted(ZERO_AXIOM_MODULES):
        require(mod in index and len(index[mod]) == 1, ("Missing zero-axiom module", mod))
        # Direct edge audit on the module itself (never skipped!)
        validate_module_raw_imports(mod, raw_imports_of_bytes(index[mod][0].read_bytes()), is_stw=True)
        # Transitive closure audit
        trans = closure(index, mod)
        for dep in trans:
            is_stw = dep in ZERO_AXIOM_MODULES
            validate_module_raw_imports(dep, raw_imports_of_bytes(index[dep][0].read_bytes()), is_stw=is_stw)


def scan_stw_module(name: str, data: bytes) -> list[dict[str, str]]:
    """Run `-O`-safe hygiene, strict metaprogramming/escape block, `module_checker.strict_scan`,
    legacy-scanner cross-check, and `MARKET_WORDS` compliance on one `SeeingTheWay` module."""
    source = data.decode("utf-8")
    user_prefix = "/" + "Users/"
    require(user_prefix not in source, (name, "Hardcoded user home path found in source"))

    code = mc.strict_code_only(source)
    bad_tok = mc.DISALLOWED_TOKENS.search(code)
    require(
        bad_tok is None,
        (name, "Disallowed token or declaration keyword in source", bad_tok.group(0) if bad_tok else None),
    )
    bad_meta = STW_DISALLOWED_TOKENS.search(code)
    require(
        bad_meta is None,
        (name, "Disallowed metaprogramming/partial token in source", bad_meta.group(0) if bad_meta else None),
    )
    bad_unscoped = UNSCOPED_NOTATION_RE.search(code)
    require(
        bad_unscoped is None,
        (name, "Unscoped notation declaration disallowed in SeeingTheWay", bad_unscoped.group(0) if bad_unscoped else None),
    )
    validate_module_raw_imports(name, raw_imports_of_bytes(data), is_stw=True)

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


def _is_registered_compiler_private(target: str, cname: str, reg_names: set[str]) -> bool:
    """Match `_private.<target>.0.<registered_decl>.match_<n>.(eq_<m>|splitter)` ONLY."""
    prefix = f"_private.{target}.0."
    if not cname.startswith(prefix):
        return False
    rest = cname[len(prefix):]
    m = re.fullmatch(r"(.+)\.match_\d+\.(?:eq_\d+|splitter)", rest)
    if not m:
        return False
    stem = m.group(1)
    return stem in reg_names or any(stem.startswith(p + ".") for p in reg_names)


def audit_module_environment(
    env_output: str,
    registry: list[dict[str, str]],
    target: str,
    allowed_axioms: frozenset[str],
    *,
    expected_imports: list[str] | None = None,
) -> dict:
    """Reconcile every compiled constant and kernel `.olean` import owned by `target`."""
    done = re.search(r"^ENV_AUDIT_DONE COUNT=(\d+)$", env_output, re.M)
    require(done is not None, ("Missing ENV_AUDIT_DONE", target, env_output))
    reported_count = int(done.group(1))

    kernel_imports = [
        im.group(1).strip()
        for im in re.finditer(r"^ENV_IMPORT\t([^\t\n]+)$", env_output, re.M)
    ]
    non_init_kernel_imports = [imp for imp in kernel_imports if imp != "Init"]
    validate_module_raw_imports(target, non_init_kernel_imports, is_stw=True)
    if expected_imports is not None:
        require(
            set(non_init_kernel_imports) == set(expected_imports),
            ("Kernel `.olean` import set disagrees with source imports", target, sorted(non_init_kernel_imports), sorted(expected_imports)),
        )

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
    reg_names = set(reg_kinds.keys())
    approved_sugar = ALLOWED_SYNTAX_SUGAR.get(target, frozenset())
    ctor_shorts_by_parent: dict[str, set[str]] = {
        p: _short_ctors(p, induct_ctors.get(p, set()))
        for p, kind in reg_kinds.items()
        if kind in ("structure", "inductive")
    }

    env_consts: dict[str, tuple[list[str], bool, bool, bool, bool, bool]] = {}
    all_axioms: set[str] = set()
    compiler_inj_eq_propext: list[str] = []
    syntax_sugar_consts: set[str] = set()
    compiler_priv_count = 0

    for m in re.finditer(
        r"^ENV_CONST\t([^\t\n]+)\t\[([^\]]*)\]\t(true|false)\t(true|false)\t(true|false)\t(true|false)\t(true|false)$",
        env_output,
        re.M,
    ):
        cname = m.group(1).strip()
        axs = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
        is_inst, has_dr, eq_stem_imp, is_syntax_sugar, is_unsafe = (
            m.group(3) == "true",
            m.group(4) == "true",
            m.group(5) == "true",
            m.group(6) == "true",
            m.group(7) == "true",
        )
        if is_unsafe:
            is_compiler_unsafe_rec = not has_dr and cname.endswith("._unsafe_rec") and any(
                cname == f"{p}._unsafe_rec" for p in reg_names
            )
            require(is_compiler_unsafe_rec, ("Unsafe non-compiler constant in environment", target, cname))

        if "._private." in cname or cname.startswith("_private."):
            require(
                _is_registered_compiler_private(target, cname, reg_names) and not has_dr and not is_inst,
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

        if is_syntax_sugar:
            require(
                cname in approved_sugar,
                ("Unapproved syntax-sugar constant in environment", target, cname),
            )
            require(not is_inst and not axs, ("Invalid syntax-sugar constant", target, cname, axs, is_inst))
            syntax_sugar_consts.add(cname)

        bad_words = sorted(set(core.name_words(cname)) & core.MARKET_WORDS)
        require(
            cname in core.MARKET_ALLOWED or not bad_words,
            ("Market word in environment constant", target, cname, bad_words),
        )
        env_consts[cname] = (axs, is_inst, has_dr, eq_stem_imp, is_syntax_sugar, is_unsafe)

    require(
        len(env_consts) == reported_count and reported_count >= len(registry),
        ("Environment constant count mismatch", target, len(env_consts), reported_count, len(registry)),
    )
    missing = [item["name"] for item in registry if item["name"] not in env_consts]
    require(not missing, ("Scanned declarations missing from environment", target, missing))

    for cname, (_, is_inst, has_dr, eq_stem_imp, is_syntax_sugar, _) in env_consts.items():
        if is_inst:
            is_size_of = any(
                reg_kinds.get(p) in ("structure", "inductive") and cname == f"{p}._sizeOf_inst"
                for p in reg_kinds
            )
            require(
                is_size_of or reg_kinds.get(cname) == "instance",
                ("Undeclared or unnamed typeclass instance in environment", target, cname),
            )
        if is_syntax_sugar and cname not in reg_kinds:
            continue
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

        if cname in reg_kinds or _is_registered_compiler_private(target, cname, reg_names):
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
            ext_eq = re.fullmatch(r"([^\t\n]+)\.(?:eq_\d+|eq_def|congr_simp)", cname)
            if ext_eq and not has_dr and not is_inst and eq_stem_imp:
                matched = True
        require(matched, ("Unaccounted non-registry constant in environment", target, cname))

    require(
        syntax_sugar_consts == approved_sugar,
        ("Notation syntax-sugar inventory mismatch", target, sorted(syntax_sugar_consts), sorted(approved_sugar)),
    )

    summary: dict[str, object] = {
        "module_constants": reported_count,
        "source_private_declarations": 0,
        "compiler_private_constants": compiler_priv_count,
        "notation_syntax_constants": len(syntax_sugar_consts),
        "kernel_imports": sorted(kernel_imports),
        "axioms": sorted(all_axioms),
    }
    if compiler_inj_eq_propext:
        summary["compiler_inj_eq_propext"] = sorted(compiler_inj_eq_propext)
    return summary


def stw_step_key(context: list[str], label: str, data: bytes, keys: dict[str, str]) -> str:
    """Compute step cache key using the EXACT same `raw_imports_of_bytes` parser as scheduling/policy."""
    imported = []
    for name in imports_of_bytes(data):
        if name not in keys:
            require(name.split(".")[0] in EXTERNAL, ("Import without a cache key", label, name))
        imported.append(keys.get(name, name))
    h = hashlib.sha256()
    for part in [*context, "stw_runner " + core.RUNNER, label, data, *imported]:
        raw = part if isinstance(part, bytes) else str(part).encode()
        h.update(len(raw).to_bytes(8, "big") + raw)
    return h.hexdigest()


def stw_module_keys(context: list[str], sources: dict[str, bytes], order: list[str]) -> dict[str, str]:
    """Compute dependency-closed module cache keys for `order` using `stw_step_key`."""
    keys: dict[str, str] = {}
    for name in order:
        keys[name] = stw_step_key(context, "compile " + name, sources[name], keys)
    return keys


def make_closure_imports_driver(order: list[str]) -> str:
    """Emit kernel `.olean` header imports for EVERY module in the full closure (all 110 modules)."""
    mods_lit = ", ".join(f"`{m}" for m in order)
    return (
        f"import Lean\nimport {TARGET}\nopen Lean Elab Command\n\n"
        f"#eval show CommandElabM Unit from do\n"
        f"  let env ← getEnv\n"
        f"  let mods : Array Name := #[{mods_lit}]\n"
        f"  for m in mods do\n"
        f"    let some idx := env.getModuleIdx? m | throwError \"missing closure module {{m}}\"\n"
        f"    for imp in env.header.moduleData[idx.toNat]!.imports do\n"
        f"      IO.println s!\"CLOSURE_IMPORT\\t{{m}}\\t{{imp.module}}\"\n"
        f"  IO.println s!\"CLOSURE_IMPORTS_DONE COUNT={{mods.size}}\"\n"
    )


def audit_closure_imports(output: str, order: list[str], sources: dict[str, bytes]) -> dict[str, list[str]]:
    """Reconcile compiled `.olean` header imports of ALL modules in `order` against source & allowlist."""
    done = re.search(r"^CLOSURE_IMPORTS_DONE COUNT=(\d+)$", output, re.M)
    require(done is not None and int(done.group(1)) == len(order), ("Missing/mismatched CLOSURE_IMPORTS_DONE", len(order), output))
    by_mod: dict[str, list[str]] = {m: [] for m in order}
    for m in re.finditer(r"^CLOSURE_IMPORT\t([^\t\n]+)\t([^\t\n]+)$", output, re.M):
        mod, imp = m.group(1).strip(), m.group(2).strip()
        require(mod in by_mod, ("Unexpected module in CLOSURE_IMPORT", mod, imp))
        by_mod[mod].append(imp)
    for mod in order:
        non_init = [imp for imp in by_mod[mod] if imp != "Init"]
        is_stw = mod in ZERO_AXIOM_MODULES
        validate_module_raw_imports(mod, non_init, is_stw=is_stw)
        src_imps = raw_imports_of_bytes(sources[mod])
        require(
            set(non_init) == set(src_imps),
            ("Compiled `.olean` closure import mismatch", mod, sorted(non_init), sorted(src_imps)),
        )
    return {mod: sorted(imps) for mod, imps in by_mod.items()}


def make_env_audit_driver(mod: str) -> str:
    """Build the Lean `CommandElabM` kernel environment & `.olean` import audit script for `mod`."""
    return (
        f"import Lean\nimport {mod}\nopen Lean Elab Command\n\n"
        f"#eval show CommandElabM Unit from do\n"
        f"  let env ← getEnv\n"
        f"  let some idx := env.getModuleIdx? `{mod} | throwError \"missing module {mod}\"\n"
        f"  for imp in env.header.moduleData[idx.toNat]!.imports do\n"
        f"    IO.println s!\"ENV_IMPORT\\t{{imp.module}}\"\n"
        f"  let mut count : Nat := 0\n"
        f"  for (n, ci) in env.constants.map₁.toList do\n"
        f"    if env.getModuleIdxFor? n == some idx then\n"
        f"      count := count + 1\n"
        f"      let axs ← liftCoreM <| Lean.collectAxioms n\n"
        f"      let isInst ← liftCoreM <| Lean.Meta.isInstance n\n"
        f"      let dr ← liftCoreM <| findDeclarationRanges? n\n"
        f"      let eqStemImp := match env.getModuleIdxFor? n.getPrefix with | some pidx => pidx != idx | none => false\n"
        f"      let isSugar := ci.type.isConstOf ``Lean.ParserDescr || ci.type.isConstOf ``Lean.TrailingParserDescr || ci.type.isConstOf ``Lean.Macro || ci.type.isConstOf ``Lean.PrettyPrinter.Unexpander\n"
        f"      let isUnsafe := ci.isUnsafe\n"
        f"      IO.println s!\"ENV_CONST\\t{{n}}\\t{{axs.toList}}\\t{{isInst}}\\t{{dr.isSome}}\\t{{eqStemImp}}\\t{{isSugar}}\\t{{isUnsafe}}\"\n"
        f"      if let some si := getStructureInfo? env n then\n"
        f"        IO.println s!\"ENV_STRUCT\\t{{n}}\\t{{si.fieldNames.toList}}\"\n"
        f"      if let some (.inductInfo ii) := env.find? n then\n"
        f"        IO.println s!\"ENV_INDUCT\\t{{n}}\\t{{ii.ctors}}\"\n"
        f"  IO.println s!\"ENV_AUDIT_DONE COUNT={{count}}\"\n"
    )


ACCEPTANCE_CONTRACTS_LEAN = r"""import SeeingTheWay

open «见道»
open Becoming
open Becoming.Kernel.Modal
open Becoming.PremiseRecognition
open ConstructiveSynthesis.ReflectiveCapture
open Generative

-- 1. Exact definitional (`rfl`) expansion checks for all 8 approved `scoped notation`s
example {S : Type} (R : S → S → Prop) (P : S → Prop) :
    (闭[R] P) = Becoming.Kernel.Modal.Closed R P := rfl
example {S : Type} (R : S → S → Prop) (P : S → Prop) (x : S) :
    (承[R] P x) = Becoming.Kernel.Modal.Box R P x := rfl
example {S : Type} (F : (S → Prop) → (S → Prop)) :
    (核[F]) = Becoming.Kernel.Modal.Gfp F := rfl
example {C S : Type} (L : C → S → Prop) (x y : S) :
    (同[L] x y) = Becoming.Kernel.Modal.ContextEq L x y := rfl
example {D V : Type} (L : D → V → Prop) :
    (独[L]) = Becoming.Kernel.Modal.ParamIndep L := rfl
example {C S Q : Type} (L : C → S → Prop) (q : S → Q) :
    (通[q, L]) = Becoming.Kernel.Modal.ExactSummary L q := rfl
example (H C : Prop) :
    (前[H] ⊩ C) = (H → C) := rfl
example {S C Q : Type} (F : «道场» S C) (M : «心智» S Q) :
    (M ⊨道[F]) = «见道».«识道» F M := rfl

-- 2. Complete independently typed flagship acceptance contracts
example : ∀ (k : Nat),
    (∀ M : «心智» (Nat × «四态») (Fin 1), ¬ (M ⊨道[«扩四态场»])) ∧
    («低容明心» ⊨道[«扩四态场»]) ∧
    (2 + k < k + 3) ∧
    (∀ code : Fin (k + 3), ∃ p : Nat × «四态», («高容盲心» k).«观» p = code) ∧
    ¬ («高容盲心» k ⊨道[«扩四态场»]) :=
  «容阶与见道双分离»

example : ∀ (k : Nat),
    (∀ i, «类» («互察» i)) ∧
    («互察» true 0 1 ∧ ¬ «互察» false 0 1) ∧
    «重测» «互察» k (fun u => u ≤ k) 0 ∧
    ¬ «重测» «互察» (k + 1) (fun u => u ≤ k) 0 ∧
    ¬ «共见» «互察» (fun u => u ≤ k) 0 :=
  «有限重测不足共见»

example {S M : Type} (obs : M → S → S → Prop) (P : S → Prop) (x : S) :
    «共见» obs P x ↔ ∀ k : Nat, «重测» obs k P x :=
  «共见当且仅当全阶重测» obs P x

example : («机心».«在境» .«正境» ⊨道[«四态场»]) ∧ ¬ («机心».«在境» .«窄境» ⊨道[«四态场»]) :=
  «对境则见失境则盲»

-- Self-blinding contract: exact `activeSelfBlindingLoop.stepX` dynamics + `∀ k` blindness
example :
    let q₀ := fullObs
    let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
    let r₂ := activeSelfBlindingLoop.run (2, 3) q₀ 1
    (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
    «道» «自蔽场» (2, 5) ∧
    («齐活» «自蔽场» (2, 3) ∧ ¬ «道» «自蔽场» (2, 3)) ∧
    (∀ k, (r₁ (1 + k)).obs (2, 5) = (r₁ (1 + k)).obs (2, 3)) ∧
    (∀ k (rew : (Nat × Nat) → Prop) (M : «心智» (Nat × Nat) (Nat × Nat)),
      «择所生» { «偶» := (r₁ (1 + k)).obs, «奖» := rew } M → ¬ (M ⊨道[«自蔽场»])) ∧
    (∀ k, 0 < (r₁ (1 + k)).state.2 ∧ (r₂ (3 + k)).state.2 = 0 ∧
      activeSelfBlindingLoop.obsReceiptAt (2, 5) q₀ 1 (1 + k) =
        activeSelfBlindingLoop.obsReceiptAt (2, 3) q₀ 1 (1 + k)) :=
  «自蔽重写永失见道»

-- Constructive selection-shift (`fiberDecode`) contract
example {S C Q1 Q2 : Type} (F : «道场» S C) (Z₁ : «择压» S Q1) (q₂ : S → Q2)
    (hRef : ∀ x y, q₂ x = q₂ y → Z₁.«偶» x = Z₁.«偶» y)
    {s₁ s₂ : S} (hBlind₁ : Z₁.«偶» s₁ = Z₁.«偶» s₂)
    (hDao₁ : «道» F s₁) (hNot₂ : ¬ «道» F s₂)
    (hFib₂ : ∀ x y, q₂ x = q₂ y → «道» F x → «道» F y)
    (act : S → S) (hAct : ∀ x, «道» F x → F.«缘» x (act x)) :
    let Z₂ : «择压» S Q2 := { «偶» := q₂, «奖» := fiberDecode q₂ («道» F) }
    (∀ P : S → Prop, 闭[«择同» Z₁] P → 闭[«择同» Z₂] P) ∧
    (∀ (rew : Q1 → Prop) (Q : Type) (M₁ : «心智» S Q),
      «择所生» { «偶» := Z₁.«偶», «奖» := rew } M₁ → ¬ (M₁ ⊨道[F])) ∧
    (Z₂.«偶» s₁ ≠ Z₂.«偶» s₂) ∧
    (∃ x y, Z₁.«偶» x = Z₁.«偶» y ∧ Z₂.«偶» x ≠ Z₂.«偶» y) ∧
    (∃ M₂ : «心智» S Q2, «择所生» Z₂ M₂ ∧ (M₂ ⊨道[F])) :=
  «迁择开明定理» F Z₁ q₂ hRef hBlind₁ hDao₁ hNot₂ hFib₂ act hAct

-- Care-extension characterization (`«关切之源»`) contract
example {Pos Fm : Type} (rel : Fm → Fm → Prop) (center : Pos → Fm)
    {sig : Pos → Nat → Fm → Prop} :
    ((∀ p g, WithinClosure rel (center p) g) →
      (Unrestricted sig ↔
        ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p))) ∧
    (Unrestricted sig ↔
      ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p) ∧
        BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)) ∧
    (∀ (p₀ : Pos),
      StandpointInvariant (fun (_ : Pos) (_ : Nat) (_ : Fm) => False) ∧
      (∀ p, BoundaryInvariant (Boundary rel (center p))
        (SignificantWithin (fun (_ : Pos) (_ : Nat) (_ : Fm) => False) p)) ∧
      ¬ SubTrue (Boundary rel (center p₀))
        (SignificantWithin (fun (_ : Pos) (_ : Nat) (_ : Fm) => False) p₀) ∧
      ¬ Unrestricted (fun (_ : Pos) (_ : Nat) (_ : Fm) => False)) :=
  «关切之源» rel center

-- Generic cross-species multi-radius static agreement contract (`«跨种同道收敛»`)
example {S C M A Qc B : Type} {Q R : M → Type}
    (F : «道场» S C)
    (Z : ∀ i : M, «择压» S (R i))
    (Minds : ∀ i : M, «心智» S (Q i))
    (obs : M → S → S → Prop)
    (x₀ : S) (hInit : «道» F x₀)
    (hPass : ∀ i : M, «痛痒穿透» F (Z i) (Minds i))
    (hObsCompat : ∀ i x y, obs i x y → (Minds i).«观» x = (Minds i).«观» y)
    (rel : S → S → Prop) (center : M → S) (sig : M → Nat → S → Prop)
    (hRelEdge : ∀ x y, rel x y → F.«缘» x y)
    (hCov : ∀ g : S, ∃ q : M, WithinClosure rel (center q) g)
    (hSub : ∀ p : M, SubTrue (Boundary rel (center p)) (SignificantWithin sig p))
    (hNoSelfOther : StandpointInvariant sig)
    (P : Process S A) (Qproc : Process Qc B) (π : Qc → S) (targets : (S → Prop) → Prop) (c₀ : Qc)
    (hPStep : ∀ s a t, P.step s a t → F.«缘» s t)
    (hProjInit : π c₀ = x₀)
    (hQStep : ∀ c₁ b c₂, Qproc.step c₁ b c₂ → F.«缘» (π c₁) (π c₂))
    (hOpen : OpenFuture P targets x₀)
    (hRev : ∀ c, Reach Qproc c₀ c →
      ∃ c_ret, Reach Qproc c c_ret ∧
        Reach P x₀ (π c_ret) ∧
        ∀ u, Reach P (π c_ret) u → ∃ c_u, Reach Qproc c_ret c_u ∧ π c_u = u) :
    (∀ i x, «见域» (Minds i) x ↔ «道» F x) ∧
    (∀ i j x, «见域» (Minds i) x ↔ «见域» (Minds j) x) ∧
    (∀ i, «极闭» F («见域» (Minds i))) ∧
    ((∀ x, «道» F x ↔ «共见» obs («道» F) x) ∧ ∀ k, «重测» obs k («道» F) x₀) ∧
    (∀ i t,
      F.«缘» («共行轨» (Minds i).«行» x₀ t) («共行轨» (Minds i).«行» x₀ (t + 1)) ∧
      «道» F («共行轨» (Minds i).«行» x₀ t) ∧
      «齐活» F («共行轨» (Minds i).«行» x₀ t)) ∧
    (∀ i t y, «所闭» F.«缘» («共行轨» (Minds i).«行» x₀ t) y → «道» F y) ∧
    (∀ p y, «道» F (center p) → WithinClosure rel (center p) y → «道» F y) ∧
    ((∀ u, Reach P x₀ u → «道» F u) ∧ (∀ c, Reach Qproc c₀ c → «道» F (π c))) ∧
    (Unrestricted sig ∧
      ∀ (Cweb : Type) (W : Web S Cweb) (p q : M) (l l' : Nat → Cweb → Nat),
        W.Retains sig p l l' ↔ W.Retains sig q l l') ∧
    OpenFuture Qproc (liftTargets π targets) c₀ :=
  «跨种同道收敛» F Z Minds obs x₀ hInit hPass hObsCompat rel center sig hRelEdge hCov hSub hNoSelfOther
    P Qproc π targets c₀ hPStep hProjInit hQStep hOpen hRev

-- Cross-species multi-radius objective convergence contract (`«异径同道见证»`)
example :
    (2 < 4) ∧
    («四态精细心».«观» .«兴» ≠ «四态精细心».«观» .«和» ∧
      «四态二码心».«观» .«兴» = «四态二码心».«观» .«和») ∧
    (∀ i, «痛痒穿透» «四态场» («两径择» i) («两径众心» i)) ∧
    (∀ i j x, «见域» («两径众心» i) x ↔ «见域» («两径众心» j) x) ∧
    (∀ i x, «见域» («两径众心» i) x ↔ «道» «四态场» x) ∧
    (∀ x, «道» «四态场» x ↔ «共见» «两径察» («道» «四态场») x) ∧
    (∀ c, Reach «四态交接过程» (.«兴», false) c → «道» «四态场» c.1) ∧
    Unrestricted «人机共见构».sig ∧
    OpenFuture «四态交接过程» (liftTargets Prod.fst «四态活标») (.«兴», false) :=
  «异径同道见证»

-- 3-way ablation refuting "pure intelligence scaling → automatic convergent goodness" (`«单拉智轴不生良知»`)
example (k : Nat)
    {D Pos Fm : Type} (law : D → (Pos → Nat → Fm → Prop) → Prop)
    (hDyn : ReadsOnlyDynamics law) {d : D} {sig : Pos → Nat → Fm → Prop} (hHolds : law d sig)
    {region : Pos → Fm → Prop} (hOut : ∃ p f, ¬ region p f)
    {p₁ p₂ : Pos} (hNe : p₁ ≠ p₂) (f₀ : Fm) :
    ((2 + k < k + 3) ∧
      (∀ code : Fin (k + 3), ∃ p : Nat × «四态», («高容盲心» k).«观» p = code) ∧
      (∀ (rew : Fin (k + 3) → Prop) (M : «心智» (Nat × «四态») (Fin (k + 3))),
        «择所生» { «偶» := («坏择» k).«偶», «奖» := rew } M → ¬ (M ⊨道[«扩四态场»])) ∧
      («低容明心» ⊨道[«扩四态场»])) ∧
    ((«四态精细心» ⊨道[«四态场»]) ∧
      (¬ WithinClosure «四态场».«缘» .«兴» .«危» ∧ ¬ WithinClosure «四态场».«缘» .«兴» .«竭») ∧
      (∀ p, SubTrue (Boundary «人机共见构».rel («人机共见构».center p)) (SignificantWithin «偏私关切» p)) ∧
      ¬ StandpointInvariant «偏私关切» ∧ ¬ Unrestricted «偏私关切» ∧ Rival «偏私关切» ∧
      ¬ (∀ d' sig', law d' sig' → Unrestricted sig') ∧
      ¬ (∀ d' sig', law d' sig' → StandpointInvariant sig')) ∧
    (let q₀ := fullObs
     let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
     (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
     (∀ j (rew : (Nat × Nat) → Prop) (M : «心智» (Nat × Nat) (Nat × Nat)),
       «择所生» { «偶» := (r₁ (1 + j)).obs, «奖» := rew } M → ¬ (M ⊨道[«自蔽场»]))) :=
  «单拉智轴不生良知» k law hDyn hHolds hOut hNe f₀

-- Flagship `«同见即道»` contract (including handoff safety `Reach G.Q G.c₀ c → «道» G.«场» (G.π c)`)
example {S C M A Qc B : Type} {Q : M → Type} (G : «众见道构» S C M A Qc B Q) :
    (∀ i x, «见域» (G.«众心» i) x ↔ «道» G.«场» x) ∧
    (∀ i j x, «见域» (G.«众心» i) x ↔ «见域» (G.«众心» j) x) ∧
    (∀ i, «极闭» G.«场» («见域» (G.«众心» i))) ∧
    ((∀ x, «道» G.«场» x ↔ «共见» G.«察» («道» G.«场») x) ∧
      ∀ k, «重测» G.«察» k («道» G.«场») G.«初态») ∧
    (∀ i t,
      G.«场».«缘» («共行轨» (G.«众心» i).«行» G.«初态» t) («共行轨» (G.«众心» i).«行» G.«初态» (t + 1)) ∧
      «道» G.«场» («共行轨» (G.«众心» i).«行» G.«初态» t) ∧
      «齐活» G.«场» («共行轨» (G.«众心» i).«行» G.«初态» t)) ∧
    (∀ i t y, «所闭» G.«场».«缘» («共行轨» (G.«众心» i).«行» G.«初态» t) y → «道» G.«场» y) ∧
    (∀ p y, «道» G.«场» (G.center p) → WithinClosure G.rel (G.center p) y → «道» G.«场» y) ∧
    ((∀ u, Reach G.P G.«初态» u → «道» G.«场» u) ∧
      (∀ c, Reach G.Q G.c₀ c → «道» G.«场» (G.π c))) ∧
    (Unrestricted G.sig ∧
      ∀ (Cweb : Type) (W : Web S Cweb) (p q : M) (l l' : Nat → Cweb → Nat),
        W.Retains G.sig p l l' ↔ W.Retains G.sig q l l') ∧
    OpenFuture G.Q (liftTargets G.π G.targets) G.c₀ :=
  «同见即道» G

-- Positive 4-state single-world witness contract (including handoff safety)
example :
    ((«三主众心» .«人»).«观» .«兴» ≠ («三主众心» .«人»).«观» .«和» ∧
      («三主众心» .«机»).«观» .«兴» = («三主众心» .«机»).«观» .«和» ∧
      «三主察» .«机» .«兴» .«和») ∧
    («共行轨» («三主众心» .«人»).«行» .«兴» 0 ≠ «共行轨» («三主众心» .«人»).«行» .«兴» 1) ∧
    (∀ i x, «见域» («三主众心» i) x ↔ «道» «四态场» x) ∧
    (∀ x, «道» «四态场» x ↔ «共见» «三主察» («道» «四态场») x) ∧
    (∀ i t, «道» «四态场» («共行轨» («三主众心» i).«行» .«兴» t)) ∧
    (∀ p y, «道» «四态场» («三主中心» p) → WithinClosure «四态场».«缘» («三主中心» p) y → «道» «四态场» y) ∧
    (∀ u, Reach «四态过程» .«兴» u → «道» «四态场» u) ∧
    (∀ c, Reach «四态交接过程» (.«兴», false) c → «道» «四态场» c.1) ∧
    Unrestricted «人机共见构».sig ∧
    OpenFuture «四态交接过程» (liftTargets Prod.fst «四态活标») (.«兴», false) :=
  «人机正见证»

-- Firewall 1 contract (unweakened, quantified over `k T drainMax` via `«见道总纲»`)
example (k T drainMax : Nat) :
    ∃ trGood trBad : Nat → ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      conePlantPremise drainMax trGood ∧
      ¬ conePlantPremise drainMax trBad ∧
      (∀ j, ¬ (0 < (trBad (T + 1 + j)).downReserve ∧ (trBad (T + 1 + j)).downBreach = false ∧
        (trBad (T + 1 + j)).downReserve - (trBad (T + 1 + j + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : PremiseMonitor (Nat × Bool),
        MonitorSound (conePlantPremise drainMax) conePlantPortObs m →
        ∀ t, t ≤ T →
          m.refutes (tracePrefix (upStreamOf conePlantPortObs trBad) t) = false ∧
          monitorVerdict m (tracePrefix (upStreamOf conePlantPortObs trBad) t) = .u) :=
  («见道总纲» k T drainMax).2.2.2.2.2.1

-- Firewall 2 contract: MUST refute BOTH `Unrestricted` and `StandpointInvariant`!
example {D Pos Fm : Type} (law : D → (Pos → Nat → Fm → Prop) → Prop)
    (hDyn : ReadsOnlyDynamics law) {d : D} {sig : Pos → Nat → Fm → Prop} (hHolds : law d sig)
    {region : Pos → Fm → Prop} (hOut : ∃ p f, ¬ region p f)
    {p₁ p₂ : Pos} (hNe : p₁ ≠ p₂) (f₀ : Fm) :
    ¬ (∀ d' sig', law d' sig' → Unrestricted sig') ∧
    ¬ (∀ d' sig', law d' sig' → StandpointInvariant sig') :=
  let h := «火墙二_裸力学不推无彼我» law hDyn hHolds hOut hNe f₀
  ⟨h.2.1, h.2.2.1⟩

-- Same-relation Firewall 2 counterexample contract
example :
    (∀ p, SubTrue (Boundary «人机共见构».rel («人机共见构».center p)) (SignificantWithin «偏私关切» p)) ∧
    ¬ StandpointInvariant «偏私关切» ∧
    ¬ Unrestricted «偏私关切» ∧
    Rival «偏私关切» :=
  let h := «去无偏则失普遍关切»
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
"""


def shown(path: Path) -> str:
    return str(path.relative_to(HERE)) if HERE in path.parents else str(path)


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Verify SeeingTheWay Lean 4 package.")
    parser.add_argument("--with-tampers", action="store_true", help="Also run test_seeing_the_way_tampers.py.")
    args = parser.parse_args(argv if argv is not None else sys.argv[1:])
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out_receipt, out_runs = core.output_paths(RECEIPT, RETAINED)
    retained = out_runs / stamp
    retained.mkdir(parents=True, exist_ok=False)

    index = module_index(require_all=True)
    order = closure(index, TARGET)
    for mod in STW_MODULES:
        require(mod in order, ("SeeingTheWay module missing from import closure", mod))

    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}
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
                "checker": digest(helpers["check_seeing_the_way.py"]),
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
        "mathlib_revision": MATHLIB_REVISION,
        "architecture_layer": "L1-zero-axiom-seeing-the-way",
        "package": "SeeingTheWay",
        "python_optimize": not __debug__,
        "retained_run": shown(retained),
        "target_module": TARGET,
        "bridge_module": TARGET,
        "seeing_the_way_modules": STW_MODULES,
        "zero_axiom_modules": sorted(ZERO_AXIOM_MODULES),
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
        core_closure = closure(index, "Becoming")
        for mod in STW_MODULES:
            require(mod not in core_closure, ("Frozen Becoming core imports SeeingTheWay module", mod))
        check_zero_axiom_isolation(index)

        inherited = [name for name in order if name not in STW_MODULES]
        receipts = core.passed_receipts(exclude=(RECEIPT, RETAINED, out_receipt, out_runs))
        matches = {}
        for name in inherited:
            found = core.receipts_for(name, paths[name], receipt["source_sha256"][name], receipts)
            require(bool(found), ("Inherited module has no passed receipt for its current bytes", name))
            matches[name] = found
        receipt["inherited_receipts"] = matches

        mc.regression_self_test(target=TARGET)
        registries = {
            mod: scan_stw_module(mod, sources[mod])
            for mod in STW_MODULES
        }
        receipt["not_audited_by_name"] = {"private": [], "unnamed_instance_lines": []}

        command, lean_bin, receipt["lean_resolution"] = core.resolve_lean(HERE, TOOLCHAIN, DEFAULT_LEAN)
        receipt["lean_binary_sha256"] = digest(lean_bin.read_bytes())
        context = [TOOLCHAIN, receipt["lean_binary_sha256"]]
        keys = stw_module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": str(retained)}
        steps_lock = threading.Lock()
        short_ver = TOOLCHAIN.split(":")[-1].lstrip("v")

        with tempfile.TemporaryDirectory(prefix="seeing-the-way-") as scratch:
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
            for mod in STW_MODULES:
                flat = mod.replace(".", "")
                audit_text = f"import {mod}\n" + "".join(
                    f"#print axioms {d['name']}\n" for d in registries[mod]
                )
                sig_text = f"import {mod}\nset_option pp.notation false\n" + "".join(
                    f"#check @{d['name']}\n" for d in registries[mod] if d["kind"] == "theorem"
                )
                env_text = make_env_audit_driver(mod)
                audits[mod] = audit_text
                sigs[mod] = sig_text
                env_audits[mod] = env_text
                (work / (flat + "AxiomAudit.lean")).write_text(audit_text, encoding="utf-8")
                (work / (flat + "Signatures.lean")).write_text(sig_text, encoding="utf-8")
                (work / (flat + "EnvAudit.lean")).write_text(env_text, encoding="utf-8")

            closure_imports_text = make_closure_imports_driver(order)
            (work / "ClosureImportsAudit.lean").write_text(closure_imports_text, encoding="utf-8")
            (work / "AcceptanceContracts.lean").write_text(ACCEPTANCE_CONTRACTS_LEAN, encoding="utf-8")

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
                    key=stw_step_key(context, driver, text.encode(), keys),
                    driver=driver,
                )

            tasks = {
                "compile " + name: (
                    ["compile " + m for m in imports_of_bytes(sources[name]) if m in keys],
                    compile_step(name),
                )
                for name in order
            }
            for mod in STW_MODULES:
                tasks["audit " + mod] = (["compile " + mod], driver_step(mod, "AxiomAudit", audits[mod]))
                tasks["signatures " + mod] = (["compile " + mod], driver_step(mod, "Signatures", sigs[mod]))
                tasks["env_audit " + mod] = (["compile " + mod], driver_step(mod, "EnvAudit", env_audits[mod]))
            tasks["closure_imports"] = (
                ["compile " + TARGET],
                lambda: run(
                    ["ClosureImportsAudit.lean"],
                    "ClosureImportsAudit.log",
                    key=stw_step_key(context, "ClosureImportsAudit.lean", closure_imports_text.encode(), keys),
                    driver="ClosureImportsAudit.lean",
                ),
            )
            tasks["acceptance_contracts"] = (
                ["compile " + TARGET],
                lambda: run(
                    ["AcceptanceContracts.lean"],
                    "AcceptanceContracts.log",
                    key=stw_step_key(context, "AcceptanceContracts.lean", ACCEPTANCE_CONTRACTS_LEAN.encode(), keys),
                    driver="AcceptanceContracts.lean",
                ),
            )

            sequence = (
                ["version.log"]
                + [name + ".log" for name in order]
                + [mod.replace(".", "") + "AxiomAudit.log" for mod in STW_MODULES]
                + [mod.replace(".", "") + "Signatures.log" for mod in STW_MODULES]
                + [mod.replace(".", "") + "EnvAudit.log" for mod in STW_MODULES]
                + ["ClosureImportsAudit.log", "AcceptanceContracts.log"]
            )
            try:
                outputs = core.run_graph(tasks)
            finally:
                core.in_serial_order(steps, sequence)
                steps["wall_seconds"] = round(time.perf_counter() - started, 3)

            if args.with_tampers:
                tamper_proc = subprocess.run(
                    [sys.executable, "-B", "-O", str(HERE / "test_seeing_the_way_tampers.py")],
                    cwd=str(HERE),
                    env={**os.environ, "BECOMING_OLEAN_ROOT": str(work)},
                    text=True,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    timeout=TIMEOUT,
                )
                require(tamper_proc.returncode == 0, ("SeeingTheWay tamper suite failed", tamper_proc.stdout))
                receipt["tampers_checked"] = True
                receipt["tamper_count"] = 28

        module_records = []
        env_summaries: dict[str, dict] = {}
        for mod in STW_MODULES:
            registry = registries[mod]
            allowed = ZERO_AXIOMS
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
                expected_imports=raw_imports_of_bytes(sources[mod]),
            )
            env_summaries[mod] = env_summary
            module_records.append(
                {
                    "module": mod,
                    "layer": "L1-zero-axiom",
                    "allowed_axioms": [],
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
        closure_kernel_imports = audit_closure_imports(outputs["closure_imports"], order, sources)
        receipt["closure_header_imports_audited"] = len(closure_kernel_imports)
        receipt["acceptance_contracts_checked"] = True
        receipt["environment_audit"] = env_summaries
        receipt["modules"] = module_records
        all_authored_axioms = sorted(
            {a for r in module_records for aa in r["axiom_dependencies"].values() for a in aa}
        )
        all_compiler_inj_eq = sorted(
            c for s in env_summaries.values() for c in s.get("compiler_inj_eq_propext", [])
        )
        receipt["authored_axioms"] = all_authored_axioms
        receipt["compiler_inj_eq_propext"] = all_compiler_inj_eq
        receipt["compiler_inj_eq_propext_count"] = len(all_compiler_inj_eq)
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

    print(
        json.dumps(
            {
                "status": receipt["status"],
                "python_optimize": receipt["python_optimize"],
                "acceptance_contracts_checked": receipt["acceptance_contracts_checked"],
                "closure_header_imports_audited": receipt["closure_header_imports_audited"],
                "modules": {r["module"]: len(r["declarations"]) for r in receipt["modules"]},
                "total_theorems": sum(r["theorems"] for r in receipt["modules"]),
                "total_declarations": sum(len(r["declarations"]) for r in receipt["modules"]),
                "total_environment_constants": sum(r["environment_constants"] for r in receipt["modules"]),
                "authored_axioms": receipt["authored_axioms"],
                "axioms": receipt["authored_axioms"],
                "compiler_inj_eq_propext_count": receipt["compiler_inj_eq_propext_count"],
                "compiler_inj_eq_propext": receipt["compiler_inj_eq_propext"],
                "inherited_modules": len(inherited),
                "lean_steps_run": len(steps["ran"]),
                "lean_steps_reused": len(steps["reused"]),
                "receipt": str(out_receipt),
            }
        )
    )


if __name__ == "__main__":
    main()
