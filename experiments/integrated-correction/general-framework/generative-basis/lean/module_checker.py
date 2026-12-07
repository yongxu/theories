#!/usr/bin/env python3
"""Unified, -O-safe verification engine for Becoming L2 math extensions and bridges.

Replaces 18 duplicated per-module checkers with one hardened driver built atop
`becoming/check_becoming.py`:
  - Reads the unified workspace `lean/lean-toolchain` (`leanprover/lean4:v4.30.0-rc2`).
  - Resolves Mathlib `.olean`s from repo-local `lean/.lake/packages` first, falling
    back to `SYSTEMS_MATHLIB_PROJECT` / `~/repos/生生不息` only if absent.
  - Supports Mathlib modules (standard 3 axioms), constructive legacy bridges
    (`propext`, `Quot.sound`), and 0-axiom legacy bridges (`set()`).
  - Enforces `-O`-safe checks (`require`, zero `assert`), zero `opaque`/proof
    escapes, zero unnamed-instance leaks, zero unpinned market words, and
    environment constant reconciliation (`strict_env_audit=True` or when `private`
    declarations are present), while allowing `lemma`, `class`, `private`, and
    named/scoped `instance` declarations.
"""
from __future__ import annotations

import argparse
from contextlib import nullcontext
from datetime import datetime, timezone
import functools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any

sys.dont_write_bytecode = True

LEAN_ROOT = Path(__file__).resolve().parent
BECOMING_DIR = LEAN_ROOT / "becoming"
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))
import check_becoming as core  # noqa: E402

EXTERNAL = {"Init", "Std", "Lean", "Mathlib"}
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
CONSTRUCTIVE_AXIOMS = frozenset({"propext", "Quot.sound"})
ZERO_AXIOMS = frozenset()

_TC_FILE = LEAN_ROOT / "lean-toolchain"
TOOLCHAIN = _TC_FILE.read_text(encoding="utf-8").strip() if _TC_FILE.is_file() else "leanprover/lean4:v4.30.0-rc2"
_TC_DIR = TOOLCHAIN.replace("/", "--").replace(":", "---")
DEFAULT_LEAN = Path.home() / ".elan/toolchains" / _TC_DIR / "bin/lean"

_MANIFEST_FILE = LEAN_ROOT / "periphery-manifest.json"
DEFAULT_MATHLIB_REVISION = (
    json.loads(_MANIFEST_FILE.read_text(encoding="utf-8")).get("mathlib_revision", "")
    if _MANIFEST_FILE.is_file()
    else "ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa"
)

TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "900"))

DISALLOWED_TOKENS = re.compile(
    r"\b(?:opaque|sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|debug\.skipKernelTC"
)
SCOPE_OPEN = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*(\S*)")
MUTUAL_OPEN = re.compile(r"^\s*mutual\s*$")
SCOPE_END = re.compile(r"^\s*end(?:\s+\S+)?\s*$")
DECL_HDR = re.compile(
    r"^\s*(?:(?:open|variable|universes?|include|omit|set_option)\b.*?\bin\s+)*"
    r"((?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)\s*)*)"
    r"(theorem|lemma|def|abbrev|structure|inductive|instance|opaque|class|axiom)\b(.*)$"
)
DECL_NAME = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")
STRUCT_DR_SUFFIXES = {
    "mk", "rec", "recOn", "casesOn", "noConfusion", "mk.noConfusion",
}
STRUCT_AUX_SUFFIXES = STRUCT_DR_SUFFIXES | {
    "mk._flat_ctor", "mk.inj", "mk.injEq", "mk.sizeOf_spec", "mk.congr_simp",
    "ctorIdx", "noConfusionType", "_sizeOf_1", "_sizeOf_inst",
}
PARENT_AUX_RE = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|_abel_\d+(?:_\d+)*|match_\d+(?:_\d+)*|eq_\d+|eq_def|_f|_aux_\d+|_sunfold|_unsafe_rec|congr_simp)$"
)


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise ValueError(str(msg) if msg else "Verification check failed")


def compiler_private_re(target: str) -> re.Pattern[str]:
    # Lean identifiers include Unicode letters and subscripts (for example pingV₁).
    return re.compile(
        rf"^_private\.{re.escape(target)}\.0\.[\w.']+\.match_\d+\.(?:eq_\d+|splitter|_arg_pusher)$"
    )


def strict_code_only(source: str) -> str:
    """Strip comments and string literals using `audit_support.code_only` without assert so -O preserves checks."""
    try:
        return core.audit_support.code_only(source)
    except core.audit_support.VerificationError as exc:
        raise ValueError(str(exc)) from exc


def strict_scan_split(
    source: str, target: str = "Module", allow_empty: bool = False
) -> tuple[list[dict[str, str]], list[dict[str, str]]]:
    """-O-safe declaration and token scan returning `(public_decls, private_decls)`."""
    code = strict_code_only(source)
    bad_tok = DISALLOWED_TOKENS.search(code)
    require(bad_tok is None, f"Disallowed token/declaration keyword in source: {bad_tok.group(0) if bad_tok else ''}")
    attr_stripped = re.sub(r"@\[[^\]]*\]|\battribute\s*\[[^\]]*\]", " ", code)
    for im in re.finditer(r"(?<![.\w'])instance\b", attr_stripped):
        tail = attr_stripped[im.end():].lstrip()
        tail = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", tail)
        iname = DECL_NAME.match(tail)
        require(iname is not None and not iname[0].startswith((".", ":=")),
                ("Unnamed instance declaration in source", attr_stripped[im.start():im.start() + 60]))
    scopes, named, private_named = [], [], []
    lines = code.splitlines()
    for number, line in enumerate(lines, 1):
        scope = SCOPE_OPEN.match(line)
        if scope:
            scopes.append((scope[1], scope[2]))
            continue
        if MUTUAL_OPEN.match(line):
            scopes.append(("mutual", ""))
            continue
        if SCOPE_END.match(line):
            require(bool(scopes), (number, line))
            scopes.pop()
            continue
        decl = DECL_HDR.match(line)
        if not decl:
            continue
        modifiers, kind, rest = decl[1], decl[2], decl[3].strip()
        if kind == "instance":
            rest = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", rest)
        name = DECL_NAME.match(rest)
        require(name is not None and not (kind == "instance" and name[0].startswith((".", ":="))),
                ("Unnamed declaration/instance", number, line))
        raw_name = name[0].split(".{")[0].rstrip(".")
        if raw_name.startswith("_root_."):
            full = raw_name[len("_root_."):]
        else:
            prefix = ".".join(nm for k, nm in scopes if k == "namespace" and nm)
            full = prefix + "." + raw_name if prefix else raw_name
        (private_named if core.audit_support.has_private_modifier(lines, number - 1, modifiers) else named).append({"kind": kind, "name": full})
    require(not [s for s in scopes if s[0] != "section"], ("Unclosed namespace/mutual scope", scopes))
    if not allow_empty:
        require(bool(named), f"Scanned zero declarations in {target}")
    require(len({item["name"] for item in named}) == len(named), "Duplicate declaration names")
    require(len({item["name"] for item in private_named}) == len(private_named), "Duplicate private declaration names")
    return named, private_named


def strict_scan(source: str, target: str = "Module") -> list[dict[str, str]]:
    """-O-safe declaration and token scan returning public auditable declarations."""
    named, _ = strict_scan_split(source, target=target)
    return named


def normalized_legacy_scan(src_text: str) -> dict:
    """Consistent comparison against shared scanner (`audit_support.scan`)."""
    return core.scanned(src_text.encode("utf-8"))


PRIVATE_KW_RE = re.compile(r"(?<![\w.'«»])private(?![\w.'«»])")


def env_audit_targets(
    audited: list[str],
    strict_env_audit: bool,
    private_registries: dict[str, list[dict[str, str]]],
    code_by_mod: dict[str, str],
) -> list[str]:
    target = audited[0] if audited else None
    return [
        mod for mod in audited
        if mod != target or strict_env_audit or private_registries[mod] or PRIVATE_KW_RE.search(code_by_mod[mod])
    ]


def audit_environment(
    env_output: str,
    registry: list[dict[str, str]],
    target: str = "Module",
    allowed_axioms: frozenset[str] | set[str] = STANDARD_AXIOMS,
    private_registry: list[dict[str, str]] | None = None,
) -> dict:
    """Verify and reconcile every compiled constant belonging to `target` in the Lean environment."""
    comp_priv_re = compiler_private_re(target)
    reg_kinds = {item["name"]: item["kind"] for item in registry}
    priv_prefix = f"_private.{target}.0."
    priv_reg_kinds = {priv_prefix + item["name"]: item["kind"] for item in (private_registry or [])}
    all_reg_kinds = {**reg_kinds, **priv_reg_kinds}

    done = re.search(r"^ENV_AUDIT_DONE COUNT=(\d+)$", env_output, re.M)
    require(done is not None, ("Missing ENV_AUDIT_DONE", env_output))
    reported_count = int(done.group(1))
    struct_fields = {}
    for sm in re.finditer(r"^ENV_STRUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        struct_fields[sm.group(1).strip()] = {f.strip() for f in sm.group(2).split(",") if f.strip()}
    env_consts = {}
    all_axioms = set()
    compiler_priv_count = 0
    for m in re.finditer(r"^ENV_CONST\t([^\t\n]+)\t\[([^\]]*)\]\t(true|false)\t(true|false)\t(true|false)$", env_output, re.M):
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
                require(declared_priv, ("Private user or unclassified private constant in environment", cname))
        require(set(axs) <= set(allowed_axioms), ("Non-standard axiom in environment constant", cname, axs))
        bad_words = sorted(set(core.name_words(cname)) & core.MARKET_WORDS)
        require(cname in core.MARKET_ALLOWED or not bad_words,
                ("Market word in environment constant", cname, bad_words))
        env_consts[cname] = (axs, is_inst, has_dr, eq_stem_imp)
        all_axioms.update(axs)
    require(len(env_consts) == reported_count and reported_count >= len(all_reg_kinds),
            ("Environment constant count mismatch", len(env_consts), reported_count, len(all_reg_kinds)))
    missing = [item["name"] for item in registry if item["name"] not in env_consts]
    require(not missing, ("Scanned declarations missing from environment", missing))
    missing_priv = [
        item["name"] for item in (private_registry or [])
        if (priv_prefix + item["name"]) not in env_consts
    ]
    require(not missing_priv, ("Scanned private declarations missing from environment", missing_priv))
    for cname, (_, is_inst, has_dr, eq_stem_imp) in env_consts.items():
        if is_inst:
            is_size_of = any(
                all_reg_kinds.get(p) in ("structure", "inductive", "class") and cname == f"{p}._sizeOf_inst"
                for p in all_reg_kinds
            )
            is_class_parent_proj = any(
                all_reg_kinds.get(p) == "class"
                and cname.startswith(p + ".")
                and cname[len(p) + 1:] in struct_fields.get(p, set())
                for p in all_reg_kinds
            )
            require(is_size_of or is_class_parent_proj or all_reg_kinds.get(cname) == "instance",
                    ("Undeclared or unnamed typeclass instance in environment", cname))
        if has_dr and cname not in all_reg_kinds:
            struct_dr = any(
                all_reg_kinds.get(p) in ("structure", "inductive", "class")
                and cname.startswith(p + ".")
                and (cname[len(p) + 1:] in STRUCT_DR_SUFFIXES or cname[len(p) + 1:] in struct_fields.get(p, set()))
                for p in all_reg_kinds
            )
            require(struct_dr, ("Source-authored declaration missing from registry", cname))
        if cname in all_reg_kinds or comp_priv_re.fullmatch(cname):
            continue
        matched = False
        for p, kind in all_reg_kinds.items():
            if cname.startswith(p + "."):
                suf = cname[len(p) + 1:]
                if not has_dr and PARENT_AUX_RE.fullmatch(suf):
                    matched = True
                    break
                if kind in ("structure", "inductive", "class") and (
                    suf in STRUCT_AUX_SUFFIXES or suf in struct_fields.get(p, set())
                ):
                    matched = True
                    break
        if not matched:
            ext_eq = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.']*)\.(?:eq_\d+|eq_def|congr_simp)", cname)
            if ext_eq and not has_dr and not is_inst and eq_stem_imp:
                matched = True
        require(matched, ("Unaccounted non-registry constant in environment", cname))
    return {
        "module_constants": reported_count,
        "source_private_declarations": len(priv_reg_kinds),
        "compiler_private_constants": compiler_priv_count,
        "axioms": sorted(all_axioms),
    }


def regression_self_test(target: str = "Module") -> None:
    """-O-safe regression tests covering allowed syntax (`lemma`, `private`, `class`, named/scoped
    `instance`) and strict rejections (unnamed/anonymous instances, proof escapes, undeclared `_private`)."""
    pub_inst_src = "namespace Demo\npublic instance instDemoNat : Inhabited Nat := ⟨0⟩\nend Demo\n"
    decls_inst = strict_scan(pub_inst_src, target=target)
    require(decls_inst == [{"kind": "instance", "name": "Demo.instDemoNat"}], decls_inst)
    require(normalized_legacy_scan(pub_inst_src)["declarations"] == decls_inst, "legacy/strict mismatch on public instance")
    audit_environment("ENV_CONST\tDemo.instDemoNat\t[]\ttrue\ttrue\tfalse\nENV_AUDIT_DONE COUNT=1\n", decls_inst, target=target)

    char_src = """def c1 : Char := '"'
def c2 : Char := '\\''
def f' : Nat := 0
def g' : Nat := 1
def bangChar : Bool := !'"'.isAlpha
def qChar : Nat := ?'a'
def «q'"» : Nat := 0
def interpStr : String := s!"{'"'}"
def plainBangStr : Nat := myFun! "hello {unclosed"
theorem sumPrimes : Nat := f' + g'
theorem ok' : True := trivial
"""
    char_decls, char_private = strict_scan_split(char_src)
    require(
        [d["name"] for d in char_decls]
        == ["c1", "c2", "f'", "g'", "bangChar", "qChar", "«q'\"»", "interpStr", "plainBangStr", "sumPrimes", "ok'"]
        and not char_private,
        char_decls,
    )
    require(normalized_legacy_scan(char_src)["declarations"] == char_decls, "legacy Char scan mismatch")
    require(strict_code_only(char_src) == core.audit_support.code_only(char_src), "Char lexer mismatch")

    for hidden_axiom_src in (
        """def c1 : Char := '"'
axiom sneakyAx : False
theorem sneakyThm : False := sneakyAx
def c2 : Char :=
'"'
theorem ok : True := trivial
""",
        """def bangChar : Bool := !'"'.isAlpha
axiom sneakyAfterBang : False
theorem ok : True := trivial
""",
    ):
        for scanner, error in ((strict_scan_split, ValueError), (normalized_legacy_scan, core.audit_support.VerificationError)):
            try:
                scanner(hidden_axiom_src)
            except error:
                continue
            require(False, f"{scanner.__name__} missed axiom after Char literal")

    private_src = (
        "namespace Demo\n"
        "set_option pp.universes true in private theorem hiddenPriv : True := trivial\n"
        "open Nat in set_option pp.universes true in private def hiddenDef : Nat := 0\n"
        "private\ntheorem nlPriv : True := trivial\n"
        "theorem pub : True := trivial\nend Demo\n"
    )
    public, private = strict_scan_split(private_src)
    require([d["name"] for d in public] == ["Demo.pub"], public)
    require([d["name"] for d in private] == ["Demo.hiddenPriv", "Demo.hiddenDef", "Demo.nlPriv"], private)
    legacy = normalized_legacy_scan(private_src)
    require((legacy["declarations"], legacy["private"]) == (public, private), "legacy private scan mismatch")

    audited = ["Module", "Dep"]
    code = {"Module": "theorem ok := trivial", "Dep": "private theorem priv := trivial"}
    for dep_registry in ([{"kind": "theorem", "name": "Dep.priv"}], []):
        require(env_audit_targets(audited, False, {"Module": [], "Dep": dep_registry}, code) == ["Dep"],
                "Missing environment audit for unreceipted private declaration")
    require(
        env_audit_targets(
            ["Module", "PubDep"],
            False,
            {"Module": [], "PubDep": []},
            {"Module": "theorem ok := trivial", "PubDep": "theorem depOk : True := trivial"},
        ) == ["PubDep"],
        "Missing unconditional environment audit for non-private unreceipted dependency",
    )

    # Positive syntax cases: lemma, private theorem/def, class, scoped and local named instances.
    modern_src = (
        "namespace Demo\n"
        "lemma myLemma : True := trivial\n"
        "private theorem privHelper : True := trivial\n"
        "private def privDef : Nat := 0\n"
        "class MyClass (α : Type) where\n  val : α\n"
        "scoped instance instScopedNat : Inhabited Nat := ⟨0⟩\n"
        "local instance instLocalBool : Inhabited Bool := ⟨true⟩\n"
        "end Demo\n"
    )
    pub_modern, priv_modern = strict_scan_split(modern_src, target=target)
    require(
        pub_modern == [
            {"kind": "lemma", "name": "Demo.myLemma"},
            {"kind": "class", "name": "Demo.MyClass"},
            {"kind": "instance", "name": "Demo.instScopedNat"},
            {"kind": "instance", "name": "Demo.instLocalBool"},
        ],
        pub_modern,
    )
    require(
        priv_modern == [
            {"kind": "theorem", "name": "Demo.privHelper"},
            {"kind": "def", "name": "Demo.privDef"},
        ],
        priv_modern,
    )
    legacy_modern = normalized_legacy_scan(modern_src)
    require(legacy_modern["declarations"] == pub_modern, ("legacy/strict public mismatch", legacy_modern))
    require(legacy_modern["private"] == priv_modern, ("legacy/strict private mismatch", legacy_modern))
    require(not legacy_modern["unnamed_instances"], ("unexpected unnamed instances", legacy_modern))

    # Positive environment audit with class projections + declared _private.<target>.0.<name>.
    priv_env = (
        "ENV_STRUCT\tDemo.MyClass\t[val]\n"
        "ENV_CONST\tDemo.myLemma\t[]\tfalse\ttrue\tfalse\n"
        "ENV_CONST\tDemo.MyClass\t[]\tfalse\ttrue\tfalse\n"
        "ENV_CONST\tDemo.MyClass.mk\t[]\tfalse\ttrue\tfalse\n"
        "ENV_CONST\tDemo.MyClass.val\t[]\tfalse\ttrue\tfalse\n"
        "ENV_CONST\tDemo.MyClass._sizeOf_inst\t[]\ttrue\tfalse\tfalse\n"
        "ENV_CONST\tDemo.instScopedNat\t[]\ttrue\ttrue\tfalse\n"
        "ENV_CONST\tDemo.instLocalBool\t[]\ttrue\ttrue\tfalse\n"
        f"ENV_CONST\t_private.{target}.0.Demo.privHelper\t[]\tfalse\ttrue\tfalse\n"
        f"ENV_CONST\t_private.{target}.0.Demo.privDef\t[]\tfalse\ttrue\tfalse\n"
        f"ENV_CONST\t_private.{target}.0.Demo.privDef._proof_1\t[]\tfalse\tfalse\tfalse\n"
        "ENV_AUDIT_DONE COUNT=10\n"
    )
    env_res = audit_environment(priv_env, pub_modern, target=target, private_registry=priv_modern)
    require(env_res["source_private_declarations"] == 2, env_res)

    # M0's coin-dependent pingV₁ produces Unicode-named private match auxiliaries.
    # Their names alone never exempt source declarations, instances, or forbidden axioms.
    for parent in ("Demo.pingV₁", "Demo.观"):
        registry = [{"kind": "def", "name": parent}]
        prefix = f"ENV_CONST\t{parent}\t[]\tfalse\ttrue\tfalse\n"
        for suffix in ("eq_1", "splitter"):
            auxiliary = f"_private.{target}.0.{parent}.match_1.{suffix}"
            def fixture(axioms: str, instance: str, source: str) -> str:
                return (prefix + f"ENV_CONST\t{auxiliary}\t[{axioms}]\t{instance}\t{source}\tfalse\n"
                        + "ENV_AUDIT_DONE COUNT=2\n")
            audit_environment(fixture("", "false", "false"), registry, target=target)
            for flags in (("", "false", "true"), ("", "true", "false"), ("sorryAx", "false", "false")):
                rejected = False
                try:
                    audit_environment(fixture(*flags), registry, target=target)
                except ValueError:
                    rejected = True
                require(rejected, ("Expected Unicode auxiliary tamper rejection", auxiliary, flags))

    # Negative source syntax cases: anonymous instances and all disallowed proof-escape tokens.
    for bad_src in [
        "instance : Inhabited Nat := ⟨0⟩\n",
        "scoped instance : Inhabited Nat := ⟨0⟩\n",
        "theorem badSorry : True := by sorry\n",
        "theorem badAdmit : True := by admit\n",
        "axiom badAxiom : False\n",
        "opaque badOpaque : Nat\n",
        "unsafe def badUnsafe : Nat := 0\n",
        "theorem badNative : True := by native_decide\n",
        "@[implemented_by Nat.succ] def badImpl (n : Nat) : Nat := n\n",
        "set_option debug.skipKernelTC true in theorem badSkip : True := trivial\n",
    ]:
        rejected = False
        try:
            strict_scan_split(bad_src, target=target)
        except ValueError:
            rejected = True
        require(rejected, ("Expected strict_scan_split rejection", bad_src))

    eq_src = "namespace Evil\npublic theorem foo.eq_1 : True := trivial\nend Evil\n"
    decls_eq = strict_scan(eq_src, target=target)
    require(decls_eq == [{"kind": "theorem", "name": "Evil.foo.eq_1"}], decls_eq)
    require(normalized_legacy_scan(eq_src)["declarations"] == decls_eq, "legacy/strict mismatch on public .eq_1")
    audit_environment("ENV_CONST\tEvil.foo.eq_1\t[]\tfalse\ttrue\tfalse\nENV_AUDIT_DONE COUNT=1\n", decls_eq, target=target)

    ok_reg = [{"kind": "theorem", "name": f"Becoming.{target}.ok"}]
    for bad_env in [
        f"ENV_CONST\tBecoming.{target}.ok\t[]\tfalse\ttrue\tfalse\nENV_CONST\tEvil.foo.eq_1\t[]\tfalse\ttrue\tfalse\nENV_AUDIT_DONE COUNT=2\n",
        f"ENV_CONST\tBecoming.{target}.ok\t[]\tfalse\ttrue\tfalse\nENV_CONST\tEvil.foo.eq_1\t[]\tfalse\tfalse\tfalse\nENV_AUDIT_DONE COUNT=2\n",
        f"ENV_CONST\tBecoming.{target}.ok\t[]\tfalse\ttrue\tfalse\nENV_CONST\tBecoming.{target}.instHidden\t[]\ttrue\ttrue\tfalse\nENV_AUDIT_DONE COUNT=2\n",
        f"ENV_CONST\tBecoming.{target}.ok\t[]\tfalse\ttrue\tfalse\nENV_CONST\t_private.{target}.0.sneaky\t[]\tfalse\ttrue\tfalse\nENV_AUDIT_DONE COUNT=2\n",
        f"ENV_CONST\tBecoming.{target}.ok\t[]\tfalse\ttrue\tfalse\nENV_CONST\t_private.{target}.0.sneaky\t[]\tfalse\tfalse\tfalse\nENV_AUDIT_DONE COUNT=2\n",
    ]:
        rejected = False
        try:
            audit_environment(bad_env, ok_reg, target=target)
        except ValueError:
            rejected = True
        require(rejected, ("Expected EnvAudit rejection", bad_env))
    audit_environment(
        f"ENV_CONST\tBecoming.{target}.ok\t[]\tfalse\ttrue\tfalse\n"
        "ENV_CONST\tBecoming.OplaxHistory.powTwo.eq_1\t[]\tfalse\tfalse\ttrue\nENV_AUDIT_DONE COUNT=2\n",
        ok_reg,
        target=target,
    )


def closure(index: dict, target: str) -> list[str]:
    order, seen = [], set()

    def visit(name: str) -> None:
        if name in seen or name.split(".")[0] in EXTERNAL:
            return
        paths = index.get(name, [])
        require(len(paths) == 1, (name, [str(p) for p in paths]))
        for dependency in core.imports_of(paths[0].read_bytes()):
            visit(dependency)
        seen.add(name)
        order.append(name)

    visit(target)
    return order


def resolve_common_lean_root() -> Path:
    if (LEAN_ROOT / ".lake").is_dir():
        return LEAN_ROOT
    git_file = LEAN_ROOT.parents[3] / ".git"
    if git_file.is_file():
        txt = git_file.read_text(encoding="utf-8").strip()
        if txt.startswith("gitdir:"):
            gd = Path(txt.split(":", 1)[1].strip())
            if not gd.is_absolute():
                gd = (LEAN_ROOT.parents[3] / gd).resolve()
            cand = gd.parent.parent.parent / "experiments/integrated-correction/general-framework/generative-basis/lean"
            if (cand / ".lake").is_dir():
                return cand
    return LEAN_ROOT


def resolve_mathlib_project() -> Path:
    env_proj = os.environ.get("SYSTEMS_MATHLIB_PROJECT")
    if env_proj:
        return Path(env_proj).expanduser().resolve()
    local_pkgs = LEAN_ROOT / ".lake" / "packages"
    if (LEAN_ROOT / "lake-manifest.json").is_file() and (local_pkgs / "mathlib").is_dir():
        return LEAN_ROOT
    common_root = resolve_common_lean_root()
    if (common_root / "lake-manifest.json").is_file() and (common_root / ".lake/packages/mathlib").is_dir():
        return common_root
    return Path.home() / "repos/生生不息"


def mathlib_path(
    mathlib_revision: str = DEFAULT_MATHLIB_REVISION,
    toolchain: str = TOOLCHAIN,
) -> list[Path]:
    project = resolve_mathlib_project()
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = project / manifest.get("packagesDir", ".lake/packages")
    ml_rev = next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"]
    require(ml_rev == mathlib_revision, f"Mathlib revision mismatch in lake-manifest.json: {ml_rev}")
    head_rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=packages / "mathlib", text=True).strip()
    require(head_rev == mathlib_revision, f"Mathlib git HEAD mismatch: {head_rev}")
    ml_tc = (packages / "mathlib/lean-toolchain").read_text(encoding="utf-8").strip()
    require(ml_tc == toolchain, f"Mathlib lean-toolchain mismatch: {ml_tc} != {toolchain}")
    return [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir())
            if (p / ".lake/build/lib/lean").is_dir()]


def _rel_source_path(path: Path) -> str:
    return str(path.relative_to(LEAN_ROOT)) if LEAN_ROOT in path.parents else os.path.relpath(path, LEAN_ROOT)


def _clean_module_index() -> dict[str, list[Path]]:
    index = core.module_index()
    cleaned: dict[str, list[Path]] = {}
    for name, paths in index.items():
        if len(paths) > 1:
            filtered: list[Path] = []
            for path in paths:
                if LEAN_ROOT not in path.parents:
                    filtered.append(path)
                    continue
                pkg_dotted = None
                for package in reversed(path.relative_to(LEAN_ROOT).parents):
                    folder = LEAN_ROOT / package
                    if package.name and folder.with_suffix(".lean").is_file():
                        pkg_dotted = ".".join(path.relative_to(folder.parent).with_suffix("").parts)
                        break
                if pkg_dotted is None or pkg_dotted == name:
                    filtered.append(path)
            cleaned[name] = filtered if filtered else paths
        else:
            cleaned[name] = paths
    return cleaned


def run_module_check(
    *,
    target: str,
    here: Path,
    receipt_path: Path,
    retained_dir: Path,
    scope: str,
    caller_file: Path,
    mathlib: bool = True,
    allowed_axioms: frozenset[str] | set[str] = STANDARD_AXIOMS,
    layer: str = "periphery",
    package: str | None = None,
    required_declarations: tuple[str, ...] = (),
    strict_env_audit: bool = False,
    allow_unreceipted_deps: bool = False,
    allow_empty_target: bool = False,
    tampers_file: Path | None = None,
    with_tampers: bool | None = None,
    mathlib_revision: str = DEFAULT_MATHLIB_REVISION,
    toolchain: str = TOOLCHAIN,
    argv: list[str] | None = None,
) -> None:
    """Compile, axiom-audit, run optional `tampers.json`, and write a verification receipt for one Lean module."""
    if with_tampers is None:
        parser = argparse.ArgumentParser(description=f"Verify {target} Lean 4 module (-O-safe).")
        parser.add_argument("--with-tampers", action="store_true", help="Also run sibling tampers.json suite.")
        parsed = parser.parse_args(argv if argv is not None else sys.argv[1:])
        with_tampers = bool(parsed.with_tampers)
    tamp_path = tampers_file if tampers_file is not None else (here / "tampers.json")

    out_receipt, out_runs = core.output_paths(receipt_path, retained_dir)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    retained = out_runs / stamp
    retained.mkdir(parents=True, exist_ok=False)

    def shown(p: Path) -> str:
        if here in p.parents:
            return str(p.relative_to(here))
        return core.shown(p)

    index = _clean_module_index()
    order = closure(index, target)
    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}
    helper_paths = [
        caller_file.resolve(),
        Path(__file__).resolve(),
        LEAN_ROOT / "becoming/check_becoming.py",
        LEAN_ROOT / "audit_support.py",
    ]
    helpers = {p.name: p.read_bytes() for p in helper_paths}
    digest = core.audit_support.digest
    runner_id = digest(json.dumps({
        "engine": digest(helpers["module_checker.py"]),
        "scanner": digest(helpers["audit_support.py"]),
        "core_runner": core.RUNNER,
    }, sort_keys=True).encode())
    commit, held = core.held_in_main({
        **{p: helpers[p.name] for p in helper_paths},
        **{paths[name]: sources[name] for name in order},
    })
    copied = {p.name: helpers[p.name] for p in helper_paths if p not in held}
    copied.update({name + ".lean": sources[name] for name in order if paths[name] not in held})
    for name, data in copied.items():
        (retained / name).write_bytes(data)

    receipt: dict = {
        "status": "checking",
        "utc": stamp,
        "toolchain": toolchain,
        **({"mathlib_revision": mathlib_revision} if mathlib else {}),
        **({"architecture_layer": layer} if layer else {}),
        **({"package": package} if package else {}),
        "retained_run": shown(retained),
        "bridge_module": target,
        "compile_order": order,
        "source_paths": {name: _rel_source_path(paths[name]) for name in order},
        "source_sha256": {name: digest(data) for name, data in sources.items()},
        "checker_sha256": {name: digest(data) for name, data in helpers.items()},
        "runner_sha256": runner_id,
        "source_commit": {"main": commit, "copied": sorted(copied)},
        "scope": scope,
        "tampers_checked": False,
        "tamper_count": 0,
    }
    steps = receipt["lean_steps"] = {
        "cache": str(core.CACHE),
        "fresh": core.FRESH,
        "ran": [],
        "reused": {},
        "keys": {},
        "seconds": {},
    }
    try:
        require(target not in core.closure(index, core.CORE), "the core imports the target module")
        receipts = core.passed_receipts(exclude=(receipt_path, retained_dir, out_receipt, out_runs))
        matches = {}
        unreceipted = []
        for name in order[:-1]:
            found = (
                core.receipts_for(name, paths[name], receipt["source_sha256"][name], receipts)
                if LEAN_ROOT in paths[name].parents
                else []
            )
            if found:
                matches[name] = found
            elif allow_unreceipted_deps:
                unreceipted.append(name)
            else:
                require(False, ("module has no passed receipt for its current bytes", name))
        receipt["inherited_receipts"] = matches
        if allow_unreceipted_deps:
            receipt["unreceipted_dependencies"] = unreceipted

        regression_self_test(target=target)
        audited = [target] + unreceipted
        registries = {}
        private_registries = {}
        code_by_mod = {}
        for mod in audited:
            src_text = sources[mod].decode("utf-8")
            code_by_mod[mod] = strict_code_only(src_text)
            registry, private_registry = strict_scan_split(
                src_text, target=mod, allow_empty=(allow_empty_target and (mod == target or mod in unreceipted))
            )
            legacy_scan = normalized_legacy_scan(src_text)
            require(
                not legacy_scan["unnamed_instances"],
                ("unaudited unnamed instances in module", mod, legacy_scan["unnamed_instances"]),
            )
            require(legacy_scan["declarations"] == registry, ("Scanner mismatch between strict_scan and legacy scanner", mod))
            require(legacy_scan["private"] == private_registry, ("Private scanner mismatch between strict_scan and legacy scanner", mod))
            market = {
                item["name"]: sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
                for item in [*registry, *private_registry]
                if item["name"] not in core.MARKET_ALLOWED and set(core.name_words(item["name"])) & core.MARKET_WORDS
            }
            require(not market, ("disallowed market words in declaration names", mod, market))
            registries[mod] = registry
            private_registries[mod] = private_registry

        if required_declarations:
            reg_names = {item["name"] for item in registries[target]}
            missing_required = [name for name in required_declarations if name not in reg_names]
            require(not missing_required, ("Missing required declarations in module", missing_required))

        receipt["not_audited_by_name"] = {
            "private": [item["name"] for item in private_registries[target]],
            "unnamed_instance_lines": [],
        }
        unreceipted_private = {
            mod: [item["name"] for item in private_registries[mod]]
            for mod in unreceipted if private_registries[mod]
        }
        if unreceipted_private:
            receipt["not_audited_by_name"]["unreceipted_private"] = unreceipted_private
        command, lean_bin, receipt["lean_resolution"] = core.resolve_lean(here, toolchain, DEFAULT_LEAN)
        receipt["lean_binary_sha256"] = digest(lean_bin.read_bytes())
        context = [toolchain, receipt["lean_binary_sha256"], *([mathlib_revision] if mathlib else [])]
        step_runner = runner_id if mathlib else core.RUNNER
        keys = core.module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": str(retained)}
        steps_lock = threading.Lock()
        prefix = re.sub(r"[^a-zA-Z0-9_-]+", "-", target.lower()).strip("-") + "-"
        short_ver = toolchain.split(":")[-1].lstrip("v")

        with tempfile.TemporaryDirectory(prefix=prefix) as scratch:
            work = Path(scratch)
            extra_paths = mathlib_path(mathlib_revision, toolchain) if mathlib else []
            env = {**os.environ, "LEAN_PATH": ":".join([str(work)] + [str(p) for p in extra_paths])}

            def accept(log: str, driver: str | None, output: str) -> str:
                (retained / log).write_text(output, encoding="utf-8")
                if driver:
                    (retained / driver).write_bytes((work / driver).read_bytes())
                require(not re.search(r"\b(?:error|warning):", output), output)
                return output

            def run(args: list[str], log: str, key: str | None = None, outputs: tuple[str, ...] = (), driver: str | None = None) -> str:
                out_files = [work / output for output in outputs]
                if key:
                    with steps_lock:
                        steps["keys"][log] = key
                found = core.reuse(key, out_files, runner=step_runner) if key else None
                if found:
                    output, origin_info = found
                    with steps_lock:
                        steps["reused"][log] = origin_info
                    return accept(log, driver, output)
                with core.step_lock(key) if key else nullcontext(lambda: None) as beat:
                    found = core.reuse(key, out_files, runner=step_runner) if key else None
                    if found:
                        output, origin_info = found
                        with steps_lock:
                            steps["reused"][log] = origin_info
                        return accept(log, driver, output)
                    t0 = time.perf_counter()
                    with core.lean_slot(beat, lane="heavy" if mathlib else "light"):
                        p = subprocess.run(
                            core.with_lean_threads(command + args),
                            cwd=work,
                            env=env,
                            text=True,
                            stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT,
                            timeout=TIMEOUT,
                        )
                    elapsed = round(time.perf_counter() - t0, 3)
                    output = accept(log, driver, p.stdout)
                    require(p.returncode == 0, output)
                    with steps_lock:
                        steps["ran"].append(log)
                        steps["seconds"][log] = elapsed
                    if key:
                        core.store(key, out_files, output, origin, elapsed, runner=step_runner)
                    return output

            started = time.perf_counter()
            receipt["lean_version"] = run(["--version"], "version.log").strip()
            require(
                re.match(rf"^Lean \(version {re.escape(short_ver)}(?:,|\)|\s|$)", receipt["lean_version"]) is not None,
                receipt["lean_version"],
            )
            for name, data in sources.items():
                dst = work / core.source_file(name)
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(data)

            tasks = {}
            for name in order:
                olean = core.source_file(name)[:-5] + ".olean"
                tasks["compile " + name] = (
                    ["compile " + m for m in core.imports_of(sources[name]) if m in keys],
                    lambda n=name, ol=olean: run(["-o", ol, core.source_file(n)], n + ".log", key=keys[n], outputs=(ol,)),
                )

            sequence = ["version.log"] + [name + ".log" for name in order]
            for mod in audited:
                reg = registries[mod]
                audit_src = f"import {mod}\n" + "".join(f"#print axioms {d['name']}\n" for d in reg)
                sig_src = f"import {mod}\n" + "".join(
                    f"#check @{d['name']}\n" for d in reg if d["kind"] in ("theorem", "lemma")
                )
                for label, text in [("AxiomAudit", audit_src), ("Signatures", sig_src)]:
                    driver = mod + label + ".lean"
                    (work / driver).write_text(text, encoding="utf-8")
                    tasks[f"{label.lower()} {mod}"] = (
                        ["compile " + mod],
                        lambda d=driver, m=mod, lbl=label, t=text: run(
                            [d], m + lbl + ".log", key=core.step_key(context, d, t.encode(), keys), driver=d
                        ),
                    )
                    sequence.append(mod + label + ".log")

            env_audited = env_audit_targets(audited, strict_env_audit, private_registries, code_by_mod)
            for mod in env_audited:
                env_audit_src = (
                    f"import Lean\nimport {mod}\nopen Lean Elab Command\n\n"
                    f"#eval show CommandElabM Unit from do\n"
                    f"  let env ← getEnv\n"
                    f"  let some idx := env.getModuleIdx? `{mod} | throwError \"missing module\"\n"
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
                    f"  IO.println s!\"ENV_AUDIT_DONE COUNT={{count}}\"\n"
                )
                env_driver = mod + "EnvAudit.lean"
                (work / env_driver).write_text(env_audit_src, encoding="utf-8")
                tasks[f"env_audit {mod}"] = (
                    ["compile " + mod],
                    lambda d=env_driver, m=mod, src=env_audit_src: run(
                        [d],
                        m + "EnvAudit.log",
                        key=core.step_key(context, d, src.encode(), keys),
                        driver=d,
                    ),
                )
                sequence.append(mod + "EnvAudit.log")

            try:
                results_map = core.run_graph(tasks)
            finally:
                core.in_serial_order(steps, sequence)
                steps["wall_seconds"] = round(time.perf_counter() - started, 3)

            if with_tampers:
                require(tamp_path.is_file(), ("--with-tampers requested but tamper file missing", str(tamp_path)))
                tamper_res = run_tamper_suite(
                    tamp_path,
                    here=here,
                    package_modules=audited,
                    zero_axiom_modules=(frozenset([target]) if set(allowed_axioms) == set(ZERO_AXIOMS) else frozenset()),
                    isolation_rules={"allow_private": True},
                    expect_empty_root_barrel=False,
                    target=target,
                    mathlib=mathlib,
                    mathlib_revision=mathlib_revision,
                    toolchain=toolchain,
                    olean_root=work,
                    lean_bin_override=lean_bin,
                    mpaths_override=extra_paths,
                )
                receipt["tampers_checked"] = True
                receipt["tamper_count"] = tamper_res["tamper_count"]
                receipt["tamper_suite"] = tamper_res

        all_deps = {}
        for mod in audited:
            output = results_map[f"axiomaudit {mod}"]
            dependencies = {}
            for item in registries[mod]:
                name = item["name"]
                empty = f"'{name}' does not depend on any axioms" in output
                if empty:
                    dependencies[name] = []
                    continue
                found = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
                require(found is not None, (mod, name, output))
                axioms = sorted(a.strip() for a in found.group(1).split(",") if a.strip())
                require(set(axioms) <= set(allowed_axioms), (mod, name, axioms))
                dependencies[name] = axioms
            all_deps[mod] = dependencies

        env_summaries = {
            mod: audit_environment(
                results_map[f"env_audit {mod}"],
                registries[mod],
                target=mod,
                allowed_axioms=allowed_axioms,
                private_registry=private_registries[mod],
            )
            for mod in env_audited
        }
        if target in env_summaries:
            receipt["environment_audit"] = env_summaries[target]
        dep_summaries = {mod: env_summaries[mod] for mod in unreceipted if mod in env_summaries}
        if dep_summaries:
            receipt["unreceipted_environment_audits"] = dep_summaries

        receipt["source_unchanged_during_check"] = all(
            paths[name].read_bytes() == data for name, data in sources.items()
        )
        require(receipt["source_unchanged_during_check"], "Source changed; only snapshot checked")
        require(all(p.read_bytes() == helpers[p.name] for p in helper_paths), "Checker changed")
        require(digest(lean_bin.read_bytes()) == receipt["lean_binary_sha256"], "Compiler changed")

        receipt["modules"] = [
            {
                "module": mod,
                "layer": layer if mod == target else "unreceipted dependency (compiled and audited)",
                "theorems": sum(d["kind"] in ("theorem", "lemma") for d in registries[mod]),
                "declarations": registries[mod],
                "axiom_dependencies": all_deps[mod],
                **({"environment_constants": env_summaries[mod]["module_constants"]} if mod in env_summaries else {}),
                "kernel_checked": True,
            }
            for mod in audited
        ]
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

    summary = {
        "status": receipt["status"],
        "layer": layer,
        "theorems": receipt["modules"][0]["theorems"],
        "declaration_audits": len(registries[target]),
        **({"environment_constants": env_summaries[target]["module_constants"]} if target in env_summaries else {}),
        "axioms": sorted({a for deps in all_deps[target].values() for a in deps}),
        "inherited_modules": len(order) - 1,
        "tampers_checked": receipt["tampers_checked"],
        "tamper_count": receipt["tamper_count"],
        **({"unreceipted_audited": unreceipted} if allow_unreceipted_deps else {}),
        "lean_steps_run": len(steps["ran"]),
        "lean_steps_reused": len(steps["reused"]),
        "receipt": str(out_receipt),
    }
    print(json.dumps(summary))


# ---------------------------------------------------------------------------
# Multi-file package checking, isolation, declarative tampers, & --self-test
# ---------------------------------------------------------------------------

FORBIDDEN_UNBUILT_MATHLIB = (
    "Mathlib.LinearAlgebra.Matrix.PosDef",
    "Mathlib.LinearAlgebra.Matrix.Hermitian",
    "Mathlib.Analysis.Matrix.PosDef",
    "Mathlib.Analysis.Matrix.Spectrum",
    "Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus",
    "Mathlib.Analysis.InnerProductSpace.Spectrum",
    "Mathlib.Analysis.CStarAlgebra.Matrix",
    "Mathlib.Analysis.CStarAlgebra.CStarMatrix",
    "Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap",
    "Mathlib.Analysis.CStarAlgebra.PositiveLinearMap",
    "Mathlib.Analysis.CStarAlgebra.Spectrum",
)

METAPROGRAMMING_TOKENS_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|run_cmd|run_meta|"
    r"initialize|builtin_initialize|partial|app_unexpander|infix|infixl|infixr|prefix|postfix)\b"
)
UNSCOPED_NOTATION_RE = re.compile(r"(?m)^\s*(?!scoped\s+)(?:local\s+)?notation\b")

EXTENDED_PARENT_AUX_RE = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|_abel_\d+(?:_\d+)*|match_\d+(?:_\d+)*|eq_\d+|eq_def|_f|_aux_\d+"
    r"|_sunfold|_unsafe_rec|congr_simp|_sparseCasesOn_\d+(?:\.else_eq)?)$"
)
INDUCT_TYPE_DR_SUFFIXES = STRUCT_DR_SUFFIXES | {
    "ctorElim", "brecOn", "brecOn_1", "below", "below_1", "rec_1",
}
INDUCT_TYPE_AUX_SUFFIXES = STRUCT_AUX_SUFFIXES | {
    "ctorElim", "ctorElimType", "toCtorIdx", "ofNat_ctorIdx", "below", "below_1",
    "below.casesOn", "below.rec", "brecOn", "brecOn_1",
    "brecOn.go", "brecOn.eq", "brecOn_1.go", "brecOn_1.eq",
    "ibelow", "binductionOn", "rec_1", "mk.congr_simp", "congr_simp",
    "_sizeOf_2", "_sizeOf_2_eq",
}
CTOR_DR_SUFFIXES = ("", ".elim", ".noConfusion")
CTOR_AUX_SUFFIXES = (
    "", ".elim", ".noConfusion", "._flat_ctor", ".inj", ".injEq", ".sizeOf_spec", ".congr_simp",
)


@functools.lru_cache(maxsize=None)
def _raw_imports_cached(data: bytes) -> tuple[str, ...]:
    code = strict_code_only(data.decode("utf-8"))
    return tuple(core.audit_support.extract_imports(code, include_std=True, already_stripped=True))


def raw_imports_of_bytes(data: bytes) -> list[str]:
    """Extract all Lean imports from source bytes after comment/string stripping (-O-safe)."""
    return list(_raw_imports_cached(bytes(data)))


def imports_of_bytes(data: bytes, include_std: bool = False) -> list[str]:
    """Extract Lean imports from source bytes (filtering `Std` unless `include_std=True`)."""
    imps = _raw_imports_cached(bytes(data))
    if include_std:
        return list(imps)
    return [m for m in imps if m != "Std" and not m.startswith("Std.")]


def package_closure(index: dict[str, list[Path]], root: str | list[str] | tuple[str, ...]) -> list[str]:
    """Topological non-external import closure of `root` (or roots), failing on cycles or ambiguity."""
    order: list[str] = []
    seen: set[str] = set()

    def visit(name: str, stack: list[str]) -> None:
        require(name not in stack, ("Import cycle detected", stack + [name]))
        if name in seen or name.split(".")[0] in EXTERNAL:
            return
        paths = index.get(name, [])
        require(len(paths) == 1, ("Module resolution failed", name, [str(p) for p in paths]))
        for dep in imports_of_bytes(paths[0].read_bytes(), include_std=False):
            visit(dep, stack + [name])
        seen.add(name)
        order.append(name)

    roots = [root] if isinstance(root, str) else list(root)
    for r in roots:
        visit(r, [])
    return order


def scan_package_module(
    mod_name: str,
    data: bytes,
    *,
    expect_import_only: bool = False,
    expect_empty_barrel: bool = False,
    allow_private: bool = False,
    ban_metaprogramming: bool = False,
    allow_unscoped_notation: bool = True,
) -> tuple[list[dict[str, str]], list[dict[str, str]]]:
    """Run `-O`-safe hygiene, `strict_scan_split`, legacy cross-check, and `MARKET_WORDS` check."""
    source = data.decode("utf-8")
    user_prefix = "/" + "Users/"
    require(user_prefix not in source, (mod_name, "Hardcoded user home path found in source"))

    code = strict_code_only(source)
    bad_tok = DISALLOWED_TOKENS.search(code)
    require(
        bad_tok is None,
        (mod_name, "Disallowed token or declaration keyword in source", bad_tok.group(0) if bad_tok else None),
    )
    if ban_metaprogramming:
        bad_meta = METAPROGRAMMING_TOKENS_RE.search(code)
        require(
            bad_meta is None,
            (mod_name, "Disallowed metaprogramming/partial token", bad_meta.group(0) if bad_meta else None),
        )
    if not allow_unscoped_notation:
        bad_not = UNSCOPED_NOTATION_RE.search(code)
        require(bad_not is None, (mod_name, "Unscoped notation declaration disallowed"))

    if expect_import_only:
        non_empty = [ln.strip() for ln in code.splitlines() if ln.strip()]
        import_only = all(
            re.match(r"^(?:(?:public|private|meta)\s+)*import\s+\S+(?:\s+\S+)*$", ln) is not None
            for ln in non_empty
        )
        require(import_only, (mod_name, "Root umbrella must hold imports only"))
        return [], []

    registry, private_reg = strict_scan_split(source, target=mod_name, allow_empty=expect_empty_barrel)
    if expect_empty_barrel:
        require(not registry and not private_reg, (mod_name, "Barrel module must not declare constants"))
        return [], []
    legacy = normalized_legacy_scan(source)
    require(
        not legacy["unnamed_instances"],
        (mod_name, "Unaudited unnamed-instance declarations", legacy["unnamed_instances"]),
    )
    if not allow_private:
        require(not private_reg and not legacy["private"], (mod_name, "Private declarations disallowed", private_reg))
    require(legacy["declarations"] == registry, (mod_name, "Scanner mismatch between strict_scan and legacy scanner"))
    require(legacy["private"] == private_reg, (mod_name, "Private scanner mismatch between strict_scan and legacy scanner"))

    market = {
        item["name"]: sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
        for item in [*registry, *private_reg]
        if item["name"] not in core.MARKET_ALLOWED and (set(core.name_words(item["name"])) & core.MARKET_WORDS)
    }
    require(not market, (mod_name, "Disallowed market words in declaration names", market))
    return registry, private_reg


def _matches_prefix(mod: str, prefixes: tuple[str, ...] | list[str]) -> str | None:
    for pref in prefixes:
        if mod == pref or mod.startswith(pref + "."):
            return pref
    return None


def check_package_isolation(
    index: dict[str, list[Path]],
    *,
    package_modules: list[str] | tuple[str, ...],
    zero_axiom_modules: frozenset[str] | set[str] = frozenset(),
    isolation_rules: dict[str, Any] | None = None,
    mathlib: bool = True,
    mpaths: list[Path] | None = None,
) -> dict[str, list[str]]:
    """Enforce frozen-importer, zero-axiom, per-submodule, and Mathlib whitelist isolation rules."""
    rules = isolation_rules or {}
    pkg_set = set(package_modules)

    # 1. Frozen upstream packages never import this package (single-pass DFS over frozen roots).
    frozen_roots = rules.get("frozen_importers") or ("Becoming",)
    frozen_seen: set[str] = set()
    for root_mod in frozen_roots:
        matching_roots = [
            m for m in sorted(index)
            if m == root_mod or m.startswith(root_mod + ".")
        ]
        stack = [m for m in matching_roots if m not in pkg_set]
        while stack:
            cur = stack.pop()
            if cur in frozen_seen or cur.split(".")[0] in EXTERNAL:
                continue
            frozen_seen.add(cur)
            require(
                cur not in pkg_set and not any(cur.startswith(p + ".") for p in pkg_set),
                ("Frozen upstream module imports target package", root_mod, cur),
            )
            paths_c = index.get(cur, [])
            if len(paths_c) == 1:
                for dep in raw_imports_of_bytes(paths_c[0].read_bytes()):
                    if dep.split(".")[0] not in EXTERNAL:
                        require(
                            dep not in pkg_set and not any(dep.startswith(p + ".") for p in pkg_set),
                            ("Frozen upstream module imports target package", root_mod, cur, dep),
                        )
                        if dep not in frozen_seen:
                            stack.append(dep)

    # 2. Strict allowlist mode (if configured).
    allowed_exact = set(rules.get("allowed_import_exact") or ())
    allowed_prefixes = tuple(rules.get("allowed_import_prefixes") or ())
    allowed_ext = set(rules.get("allowed_inherited_external") or ())
    allowed_std_importers = set(rules.get("allowed_std_importers") or ("GenerativeCore",))
    if allowed_exact or allowed_prefixes:
        for mod in package_modules:
            for dep in raw_imports_of_bytes(index[mod][0].read_bytes()):
                ok = dep in allowed_exact or any(dep.startswith(p) for p in allowed_prefixes)
                require(ok, ("Disallowed direct import in strict-allowlist module", mod, dep))
            for tdep in package_closure(index, mod):
                if tdep in pkg_set:
                    continue
                for rdep in raw_imports_of_bytes(index[tdep][0].read_bytes()):
                    if rdep in allowed_ext:
                        require(tdep in allowed_std_importers, ("Disallowed transitive import in inherited module", tdep, rdep))
                    else:
                        ok = rdep in allowed_exact or any(rdep.startswith(p) for p in allowed_prefixes)
                        require(ok, ("Disallowed transitive import in inherited module", tdep, rdep))

    # 3. Zero-axiom modules forbidden prefixes (direct and transitive).
    zero_forbidden = tuple(rules.get("zero_axiom_forbidden_prefixes") or ())
    std_importers = set(rules.get("allowed_std_importers") or ("GenerativeCore",))
    if zero_forbidden:
        for mod in sorted(zero_axiom_modules):
            require(mod in index and len(index[mod]) == 1, ("Missing zero-axiom module", mod))
            for raw_dep in raw_imports_of_bytes(index[mod][0].read_bytes()):
                if raw_dep == "Std" and mod in std_importers:
                    continue
                hit = _matches_prefix(raw_dep, zero_forbidden)
                require(hit is None, ("Zero-axiom transitive external import violation", mod, mod, raw_dep, hit))
            for dep in package_closure(index, mod):
                if dep != mod:
                    hit = _matches_prefix(dep, zero_forbidden)
                    require(hit is None, ("Zero-axiom isolation violation", mod, dep, hit))
                for raw_dep in raw_imports_of_bytes(index[dep][0].read_bytes()):
                    if raw_dep == "Std" and dep in std_importers:
                        continue
                    hit = _matches_prefix(raw_dep, zero_forbidden)
                    require(hit is None, ("Zero-axiom transitive external import violation", mod, dep, raw_dep, hit))

    # 4. Per-module / package-wide forbidden prefixes (e.g. L2 must not import L3).
    pkg_forbidden = tuple(rules.get("package_forbidden_prefixes") or ())
    per_mod_forbidden: dict[str, tuple[str, ...] | list[str]] = rules.get("per_module_forbidden_prefixes") or {}
    for mod in package_modules:
        mod_forbidden = tuple(per_mod_forbidden.get(mod, ())) + pkg_forbidden
        if not mod_forbidden:
            continue
        for raw_dep in raw_imports_of_bytes(index[mod][0].read_bytes()):
            hit = _matches_prefix(raw_dep, mod_forbidden)
            require(hit is None, ("Package isolation violation", mod, raw_dep, hit))
        for dep in package_closure(index, mod):
            if dep != mod:
                hit = _matches_prefix(dep, mod_forbidden)
                require(hit is None, ("Package isolation violation", mod, dep, hit))
            for raw_dep in raw_imports_of_bytes(index[dep][0].read_bytes()):
                hit = _matches_prefix(raw_dep, mod_forbidden)
                require(hit is None, ("Transitive isolation violation", mod, dep, raw_dep, hit))

    # 5. Mathlib prebuilt whitelist check.
    mathlib_used: dict[str, list[str]] = {}
    forbidden_ml = tuple(rules.get("forbidden_mathlib_prefixes", FORBIDDEN_UNBUILT_MATHLIB if mathlib else ()))
    for mod in package_modules:
        raw_imps = raw_imports_of_bytes(index[mod][0].read_bytes())
        ext_imps = [imp for imp in raw_imps if imp.split(".")[0] in EXTERNAL]
        if forbidden_ml:
            for imp in ext_imps:
                require(
                    not any(imp == bad or imp.startswith(bad) for bad in forbidden_ml),
                    (mod, "Forbidden unbuilt Mathlib import", imp),
                )
        if mathlib and mpaths is not None:
            for imp in ext_imps:
                if imp.split(".")[0] == "Mathlib":
                    rel = imp.replace(".", "/") + ".olean"
                    require(
                        any((base / rel).is_file() for base in mpaths),
                        (mod, "Mathlib .olean not prebuilt on mathlib_path", imp),
                    )
        mathlib_used[mod] = ext_imps
    return mathlib_used


def _short_ctors(induct_name: str, full_ctors: set[str]) -> set[str]:
    prefix = induct_name + "."
    return {c[len(prefix):] for c in full_ctors if c.startswith(prefix)}


def audit_package_environment(
    env_output: str,
    registry: list[dict[str, str]],
    *,
    target: str,
    allowed_axioms: frozenset[str] | set[str] = STANDARD_AXIOMS,
    private_registry: list[dict[str, str]] | None = None,
    allowed_syntax_sugar: frozenset[str] = frozenset(),
    expected_imports: list[str] | None = None,
) -> dict[str, Any]:
    """Extended environment reconciliation supporting Lean 4.30 inductive/ctor suffixes,
    `isUnsafe` flags, `ENV_IMPORT`, `ENV_INDUCT`, and compiler-generated `.injEq` `propext`."""
    comp_priv_re = compiler_private_re(target)
    reg_kinds = {item["name"]: item["kind"] for item in registry}
    priv_prefix = f"_private.{target}.0."
    priv_reg_kinds = {priv_prefix + item["name"]: item["kind"] for item in (private_registry or [])}
    all_reg_kinds = {**reg_kinds, **priv_reg_kinds}

    done = re.search(r"^ENV_AUDIT_DONE COUNT=(\d+)$", env_output, re.M)
    require(done is not None, ("Missing ENV_AUDIT_DONE", target, env_output))
    reported_count = int(done.group(1))

    if expected_imports is not None:
        env_imports = [m.group(1).strip() for m in re.finditer(r"^ENV_IMPORT\t([^\t\n]+)$", env_output, re.M)]
        actual_local = {m for m in env_imports if m.split(".")[0] not in EXTERNAL}
        expected_local = {m for m in expected_imports if m.split(".")[0] not in EXTERNAL}
        expected_ext = {m for m in expected_imports if m.split(".")[0] in EXTERNAL}
        require(actual_local == expected_local, ("Kernel .olean import set disagrees with source imports", target, sorted(actual_local), sorted(expected_local)))
        require(expected_ext <= set(env_imports), ("Kernel .olean missing external source imports", target, sorted(expected_ext - set(env_imports))))

    struct_fields: dict[str, set[str]] = {}
    for sm in re.finditer(r"^ENV_STRUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        struct_fields[sm.group(1).strip()] = {f.strip() for f in sm.group(2).split(",") if f.strip()}

    induct_ctors: dict[str, set[str]] = {}
    for im in re.finditer(r"^ENV_INDUCT\t([^\t\n]+)\t\[([^\]]*)\]$", env_output, re.M):
        induct_ctors[im.group(1).strip()] = {c.strip() for c in im.group(2).split(",") if c.strip()}

    ctor_shorts_by_parent: dict[str, set[str]] = {
        p: _short_ctors(p, induct_ctors.get(p, set()))
        for p, kind in all_reg_kinds.items()
        if kind in ("structure", "inductive")
    }

    env_consts: dict[str, tuple[list[str], bool, bool, bool]] = {}
    all_axioms: set[str] = set()
    compiler_priv_count = 0
    syntax_sugar_seen: set[str] = set()
    compiler_inj_eq_propext: list[str] = []

    const_pat = re.compile(
        r"^ENV_CONST\t([^\t\n]+)\t\[([^\]]*)\]\t(true|false)\t(true|false)\t(true|false)"
        r"(?:\t(true|false)\t(true|false))?$",
        re.M,
    )
    for m in const_pat.finditer(env_output):
        cname = m.group(1).strip()
        axs = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
        is_inst, has_dr, eq_stem_imp = m.group(3) == "true", m.group(4) == "true", m.group(5) == "true"
        is_syntax = m.group(6) == "true" if m.group(6) is not None else False
        is_unsafe = m.group(7) == "true" if m.group(7) is not None else False
        require(not is_unsafe, ("Unsafe non-compiler constant in environment", target, cname))

        if "._private." in cname or cname.startswith("_private."):
            if comp_priv_re.fullmatch(cname) is not None and not has_dr and not is_inst:
                compiler_priv_count += 1
            else:
                declared_priv = cname in priv_reg_kinds or any(cname.startswith(p + ".") for p in priv_reg_kinds)
                require(declared_priv, ("Private user or unclassified private constant in environment", target, cname))

        is_compiler_ctor_inj_eq = (
            not has_dr
            and not is_inst
            and cname not in all_reg_kinds
            and any(
                cname == f"{p}.{ctor}.injEq"
                for p, ctors in ctor_shorts_by_parent.items()
                for ctor in ctors
            )
        )
        if is_compiler_ctor_inj_eq and axs == ["propext"] and not allowed_axioms:
            compiler_inj_eq_propext.append(cname)
        else:
            require(set(axs) <= set(allowed_axioms), ("Disallowed axiom in environment constant", target, cname, axs))
            all_axioms.update(axs)

        bad_words = sorted(set(core.name_words(cname)) & core.MARKET_WORDS)
        require(cname in core.MARKET_ALLOWED or not bad_words, ("Market word in environment constant", target, cname, bad_words))

        if is_syntax and cname not in all_reg_kinds:
            require(cname in allowed_syntax_sugar, ("Unapproved syntax-sugar constant in environment", target, cname))
            syntax_sugar_seen.add(cname)

        env_consts[cname] = (axs, is_inst, has_dr, eq_stem_imp)

    if allowed_syntax_sugar:
        require(syntax_sugar_seen == set(allowed_syntax_sugar), ("Notation syntax-sugar inventory mismatch", target, sorted(syntax_sugar_seen), sorted(allowed_syntax_sugar)))

    require(len(env_consts) == reported_count and reported_count >= len(all_reg_kinds),
            ("Environment constant count mismatch", target, len(env_consts), reported_count, len(all_reg_kinds)))
    missing = [item["name"] for item in registry if item["name"] not in env_consts]
    require(not missing, ("Scanned declarations missing from environment", target, missing))
    missing_priv = [item["name"] for item in (private_registry or []) if (priv_prefix + item["name"]) not in env_consts]
    require(not missing_priv, ("Scanned private declarations missing from environment", target, missing_priv))

    for cname, (_, is_inst, has_dr, eq_stem_imp) in env_consts.items():
        if cname in syntax_sugar_seen:
            continue
        if is_inst:
            is_size_of = any(
                all_reg_kinds.get(p) in ("structure", "inductive", "class")
                and (cname == f"{p}._sizeOf_inst" or cname.startswith(f"{p}._sizeOf_inst"))
                for p in all_reg_kinds
            )
            is_class_parent_proj = any(
                all_reg_kinds.get(p) == "class"
                and cname.startswith(p + ".")
                and cname[len(p) + 1:] in struct_fields.get(p, set())
                for p in all_reg_kinds
            )
            require(is_size_of or is_class_parent_proj or all_reg_kinds.get(cname) == "instance",
                    ("Undeclared or unnamed typeclass instance in environment", target, cname))
        if has_dr and cname not in all_reg_kinds:
            struct_dr = any(
                all_reg_kinds.get(p) in ("structure", "inductive", "class")
                and cname.startswith(p + ".")
                and (cname[len(p) + 1:] in INDUCT_TYPE_DR_SUFFIXES or cname[len(p) + 1:] in struct_fields.get(p, set()))
                for p in all_reg_kinds
            )
            ctor_dr = any(
                cname == f"{p}.{ctor}{suf}"
                for p, ctors in ctor_shorts_by_parent.items()
                for ctor in ctors
                for suf in CTOR_DR_SUFFIXES
            )
            require(struct_dr or ctor_dr, ("Source-authored declaration missing from registry", target, cname))
        if cname in all_reg_kinds or comp_priv_re.fullmatch(cname):
            continue
        matched = False
        for p, kind in all_reg_kinds.items():
            if cname.startswith(p + "."):
                suf = cname[len(p) + 1:]
                if not has_dr and EXTENDED_PARENT_AUX_RE.fullmatch(suf):
                    matched = True
                    break
                if kind in ("structure", "inductive", "class") and (
                    suf in INDUCT_TYPE_AUX_SUFFIXES
                    or suf in struct_fields.get(p, set())
                    or re.fullmatch(r"_sizeOf_\d+", suf) is not None
                ):
                    matched = True
                    break
                if kind == "inductive" and any(
                    suf == f"{ctor}{csuf}" or suf in (f"below.{ctor}", f"ibelow.{ctor}")
                    for ctor in ctor_shorts_by_parent.get(p, set())
                    for csuf in CTOR_AUX_SUFFIXES
                ):
                    matched = True
                    break
        if not matched:
            ext_eq = re.fullmatch(r"([^\W\d_][\w.']*)\.(?:eq_\d+|eq_def|mk\.congr_simp|congr_simp)", cname)
            if ext_eq and not has_dr and not is_inst and eq_stem_imp:
                matched = True
        require(matched, ("Unaccounted non-registry constant in environment", target, cname))

    return {
        "module_constants": reported_count,
        "source_private_declarations": len(priv_reg_kinds),
        "compiler_private_constants": compiler_priv_count,
        "compiler_inj_eq_propext": sorted(compiler_inj_eq_propext),
        "axioms": sorted(all_axioms),
    }


def _apply_source_mutation(orig_text: str, mutation: dict[str, Any]) -> str:
    op = mutation.get("op", "append")
    if op == "inline_source":
        return str(mutation["source"])
    if op == "append":
        return orig_text + str(mutation["text"])
    if op == "prepend":
        return str(mutation["text"]) + orig_text
    if op == "replace":
        old = str(mutation["old"])
        new = str(mutation["new"])
        require(old in orig_text, ("Mutation target string not found", old))
        return orig_text.replace(old, new, int(mutation.get("count", 1)))
    if op == "insert_before":
        marker = str(mutation["marker"])
        text = str(mutation["text"])
        require(marker in orig_text, ("Mutation marker not found", marker))
        return orig_text.replace(marker, text + "\n" + marker, 1)
    if op == "regex_sub":
        pat = str(mutation["pattern"])
        repl = str(mutation["repl"])
        res, count = re.subn(pat, repl, orig_text, count=int(mutation.get("count", 1)))
        require(count > 0, ("Mutation regex pattern did not match", pat))
        return res
    if op == "sequence":
        cur = orig_text
        for step in mutation["steps"]:
            cur = _apply_source_mutation(cur, step)
        return cur
    raise ValueError(f"Unknown source mutation op: {op!r}")


_LEAN_INFRA_ERRORS = (
    "unknown module prefix",
    "bad import",
    "object file",
    "file not found",
    "no such file or directory",
)


def run_tamper_suite(
    tampers_path: Path,
    *,
    here: Path | None = None,
    package_modules: list[str] | tuple[str, ...] = (),
    zero_axiom_modules: frozenset[str] | set[str] = frozenset(),
    isolation_rules: dict[str, Any] | None = None,
    expect_empty_root_barrel: bool = True,
    target: str | None = None,
    mathlib: bool = True,
    mathlib_revision: str = DEFAULT_MATHLIB_REVISION,
    toolchain: str = TOOLCHAIN,
    olean_root: Path | None = None,
    lean_bin_override: Path | None = None,
    mpaths_override: list[Path] | None = None,
    extra_roots: tuple[Path, ...] = (),
) -> dict[str, Any]:
    """Execute a declarative `<pkg>/tampers.json` suite supporting:
      - `source_mutation`: mutates temporary file copy & verifies genuine checker/scanner/isolation rejection
      - `lean_negative`: compiles temporary Lean probe or mutated `.lean` copy & verifies non-zero type/proof error
      - `lean_positive`: compiles temporary Lean probe & verifies exit 0
      - `olean_freshness`: verifies `.olean` exists and `mtime >= source_mtime`
    """
    spec = json.loads(tampers_path.read_text(encoding="utf-8"))
    cases = spec.get("cases")
    require(isinstance(cases, list) and len(cases) > 0, ("tampers.json must define nonempty 'cases' list", str(tampers_path)))
    pkg_dir = here if here is not None else tampers_path.parent
    pkg_target = target or spec.get("target") or (package_modules[-1] if package_modules else pkg_dir.name)
    built_lib = olean_root or (LEAN_ROOT / ".lake" / "build" / "lib" / "lean")

    needs_lean = any(c.get("kind") in ("lean_negative", "lean_positive") for c in cases)
    command: list[str] = []
    lean_env: dict[str, str] = {}
    if needs_lean:
        if lean_bin_override is not None:
            command = [str(lean_bin_override)]
        else:
            command, _, _ = core.resolve_lean(pkg_dir, toolchain, DEFAULT_LEAN)
        mpaths = mpaths_override if mpaths_override is not None else (
            mathlib_path(mathlib_revision, toolchain) if mathlib else []
        )
        lean_env = {**os.environ, "LEAN_PATH": ":".join([str(built_lib)] + [str(p) for p in mpaths])}

    results: list[dict[str, Any]] = []
    rules = isolation_rules or {}
    ban_meta = bool(rules.get("ban_metaprogramming", False))
    allow_unscoped = bool(rules.get("allow_unscoped_notation", True))
    allow_priv = bool(rules.get("allow_private", False))
    cached_index: dict[str, list[Path]] | None = None

    def _base_index() -> dict[str, list[Path]]:
        nonlocal cached_index
        if cached_index is None:
            idx = core.module_index()
            for extra_root in extra_roots:
                resolved_extra = Path(extra_root).resolve()
                if resolved_extra.is_dir():
                    for p in sorted(resolved_extra.rglob("*.lean")):
                        rel = p.relative_to(resolved_extra)
                        if any(part.startswith(".") or part.endswith("-checks") for part in rel.parts):
                            continue
                        idx[".".join(rel.with_suffix("").parts)] = [p]
            cached_index = idx
        return cached_index

    for idx, case in enumerate(cases):
        cname = str(case.get("name") or f"case_{idx}")
        kind = str(case.get("kind") or "")

        if kind == "source_mutation":
            check_mode = str(case.get("check", "scan"))
            mod = str(case.get("module") or (package_modules[0] if package_modules else pkg_target))
            src_rel = case.get("source_rel")
            mutation = case.get("mutation") or {}
            expect_err = str(case.get("expect_error", ""))

            with tempfile.TemporaryDirectory(prefix="mc-src-mut-") as td:
                tdir = Path(td)
                if src_rel:
                    src_path = (pkg_dir / str(src_rel)) if (pkg_dir / str(src_rel)).is_file() else (LEAN_ROOT / str(src_rel))
                    require(src_path.is_file(), ("source_mutation source_rel missing", cname, str(src_rel)))
                    orig = src_path.read_text(encoding="utf-8")
                elif "inline_source" == mutation.get("op"):
                    orig = ""
                else:
                    mod_file = pkg_dir / (mod.replace(".", "/") + ".lean")
                    orig = mod_file.read_text(encoding="utf-8") if mod_file.is_file() else ""

                mutated = _apply_source_mutation(orig, mutation)
                tmp_file = tdir / (mod.replace(".", "_") + ".lean")
                tmp_file.write_text(mutated, encoding="utf-8")
                mut_bytes = tmp_file.read_bytes()

                raised_msg: str | None = None
                try:
                    if check_mode == "scan":
                        is_root_barrel = expect_empty_root_barrel and mod == pkg_target
                        scan_package_module(
                            mod,
                            mut_bytes,
                            expect_import_only=is_root_barrel,
                            allow_private=allow_priv,
                            ban_metaprogramming=ban_meta,
                            allow_unscoped_notation=allow_unscoped,
                        )
                    elif check_mode == "isolation":
                        fake_idx = dict(_base_index())
                        fake_idx[mod] = [tmp_file]
                        check_package_isolation(
                            fake_idx,
                            package_modules=list(package_modules) or [mod],
                            zero_axiom_modules=zero_axiom_modules,
                            isolation_rules=rules,
                            mathlib=mathlib,
                        )
                    elif check_mode == "env_audit":
                        fake_reg = case.get("registry") or [{"kind": "theorem", "name": f"{mod}.ok"}]
                        mod_axioms = ZERO_AXIOMS if mod in zero_axiom_modules else STANDARD_AXIOMS
                        audit_package_environment(mutated, fake_reg, target=mod, allowed_axioms=mod_axioms)
                    else:
                        raise ValueError(f"Unknown source_mutation check mode: {check_mode!r}")
                except (ValueError, RuntimeError, core.audit_support.VerificationError) as exc:
                    raised_msg = str(exc)

                require(raised_msg is not None, ("source_mutation tamper was NOT rejected!", cname, check_mode))
                if expect_err:
                    require(
                        re.search(expect_err, raised_msg or "") is not None,
                        ("source_mutation diagnostic mismatch", cname, expect_err, raised_msg),
                    )
                results.append({"name": cname, "kind": kind, "passed": True, "error": raised_msg})

        elif kind == "lean_negative":
            mode = str(case.get("mode", "snippet"))
            expect_diag = case.get("expect_diagnostic")
            with tempfile.TemporaryDirectory(prefix="mc-lean-neg-") as td:
                tdir = Path(td)
                src_text_cached: str | None = None
                src_name_cached = "Tamper.lean"
                if mode == "mutate_file":
                    src_rel = str(case["source_rel"])
                    src_path = (pkg_dir / src_rel) if (pkg_dir / src_rel).is_file() else (LEAN_ROOT / src_rel)
                    require(src_path.is_file(), ("lean_negative source_rel missing", cname, src_rel))
                    src_text_cached = src_path.read_text(encoding="utf-8")
                    src_name_cached = src_path.name

                if case.get("control"):
                    ctrl_file = tdir / "Control.lean"
                    ctrl_file.write_text(str(case["control"]), encoding="utf-8")
                    ctrl = subprocess.run(
                        [*command, str(ctrl_file)],
                        cwd=str(LEAN_ROOT),
                        env=lean_env,
                        text=True,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,
                        timeout=TIMEOUT,
                    )
                    require(ctrl.returncode == 0, ("lean_negative control failed", cname, ctrl.stdout))

                if case.get("control_mutation") and src_text_cached is not None:
                    ctrl_mut_text = _apply_source_mutation(src_text_cached, case["control_mutation"])
                    ctrl_file = tdir / f"Control_{src_name_cached}"
                    ctrl_file.write_text(ctrl_mut_text, encoding="utf-8")
                    ctrl = subprocess.run(
                        [*command, str(ctrl_file)],
                        cwd=str(LEAN_ROOT),
                        env=lean_env,
                        text=True,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,
                        timeout=TIMEOUT,
                    )
                    require(ctrl.returncode == 0, ("lean_negative control_mutation failed", cname, ctrl.stdout))

                if mode == "mutate_file":
                    assert_src = src_text_cached if src_text_cached is not None else ""
                    mutated = _apply_source_mutation(assert_src, case["mutation"])
                    target_file = tdir / src_name_cached
                    target_file.write_text(mutated, encoding="utf-8")
                else:
                    body = str(case["body"])
                    target_file = tdir / "Tamper.lean"
                    target_file.write_text(body, encoding="utf-8")

                proc = subprocess.run(
                    [*command, str(target_file)],
                    cwd=str(LEAN_ROOT),
                    env=lean_env,
                    text=True,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    timeout=TIMEOUT,
                )
                combined = proc.stdout or ""
                require(proc.returncode != 0, ("lean_negative tamper unexpectedly compiled cleanly!", cname, combined))
                low = combined.lower()
                for infra in _LEAN_INFRA_ERRORS:
                    require(infra not in low, ("lean_negative failed for infra error", cname, infra, combined))
                if not case.get("allow_unknown_ident", False):
                    for bad_id in ("unknown identifier", "unknown constant"):
                        require(bad_id not in low, ("lean_negative failed due to missing symbol", cname, bad_id, combined))
                if expect_diag:
                    require(
                        re.search(str(expect_diag), combined) is not None,
                        ("lean_negative diagnostic mismatch", cname, expect_diag, combined),
                    )
                results.append({"name": cname, "kind": kind, "passed": True, "returncode": proc.returncode})

        elif kind == "lean_positive":
            body = str(case["body"])
            with tempfile.TemporaryDirectory(prefix="mc-lean-pos-") as td:
                target_file = Path(td) / "Positive.lean"
                target_file.write_text(body, encoding="utf-8")
                proc = subprocess.run(
                    [*command, str(target_file)],
                    cwd=str(LEAN_ROOT),
                    env=lean_env,
                    text=True,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    timeout=TIMEOUT,
                )
                require(proc.returncode == 0, ("lean_positive failed", cname, proc.stdout))
                require(not re.search(r"\b(?:error|warning):", proc.stdout or ""), ("lean_positive warning/error", cname, proc.stdout))
                results.append({"name": cname, "kind": kind, "passed": True, "returncode": 0})

        elif kind == "olean_freshness":
            mods = list(case.get("modules") or package_modules)
            require(bool(mods), ("olean_freshness requires modules", cname))
            idx = _base_index()
            for mod in mods:
                ol = built_lib / (mod.replace(".", "/") + ".olean")
                require(ol.is_file(), ("Missing .olean artifact", cname, mod, str(ol)))
                local_src = pkg_dir / (mod.replace(".", "/") + ".lean")
                if local_src.is_file():
                    src_file = local_src
                else:
                    src_paths = idx.get(mod, [])
                    require(len(src_paths) == 1, ("Missing source for olean_freshness", cname, mod))
                    src_file = src_paths[0]
                require(
                    ol.stat().st_mtime >= src_file.stat().st_mtime,
                    ("Stale .olean older than source", cname, mod, str(ol), str(src_file)),
                )
            results.append({"name": cname, "kind": kind, "passed": True, "modules_checked": len(mods)})

        else:
            raise ValueError(f"Unknown tamper case kind {kind!r} in {cname}")

    return {"tamper_count": len(results), "passed": len(results), "cases": results}


def run_package_check(
    *,
    target: str,
    submodules: list[str] | tuple[str, ...] = (),
    here: Path,
    receipt_path: Path | None = None,
    retained_dir: Path | None = None,
    scope: str,
    caller_file: Path,
    mathlib: bool = True,
    allowed_axioms: frozenset[str] | set[str] = STANDARD_AXIOMS,
    zero_axiom_modules: frozenset[str] | set[str] = frozenset(),
    isolation_rules: dict[str, Any] | None = None,
    required_declarations: dict[str, tuple[str, ...] | list[str]] | tuple[str, ...] | list[str] = (),
    strict_env_audit: bool = True,
    expect_empty_root_barrel: bool = True,
    barrel_modules: frozenset[str] | set[str] | tuple[str, ...] = (),
    layer: str = "periphery",
    package: str | None = None,
    tampers_file: Path | None = None,
    with_tampers: bool | None = None,
    foundation_freeze_check: bool = False,
    allow_unreceipted_deps: bool = False,
    extra_roots: tuple[Path, ...] = (),
    mathlib_revision: str = DEFAULT_MATHLIB_REVISION,
    toolchain: str = TOOLCHAIN,
    argv: list[str] | None = None,
) -> None:
    """Compile, isolation-check, axiom/env-audit, run optional `tampers.json`, and emit unified receipt."""
    if with_tampers is None:
        parser = argparse.ArgumentParser(description=f"Verify {target} Lean 4 package (-O-safe).")
        parser.add_argument("--with-tampers", action="store_true", help="Also run sibling tampers.json suite.")
        parsed = parser.parse_args(argv if argv is not None else sys.argv[1:])
        with_tampers = bool(parsed.with_tampers)

    pkg_slug = here.name
    rec_arg = receipt_path or (here / f"{pkg_slug}-verification.json")
    ret_arg = retained_dir or (here / f"{pkg_slug}-checks")
    tamp_path = tampers_file if tampers_file is not None else (here / "tampers.json")

    out_receipt, out_runs = core.output_paths(rec_arg, ret_arg)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    retained = out_runs / stamp
    retained.mkdir(parents=True, exist_ok=False)

    def shown(p: Path) -> str:
        return str(p.relative_to(here)) if here in p.parents else core.shown(p)

    pkg_modules = list(submodules) + ([target] if target not in submodules else [])
    zero_set = frozenset(zero_axiom_modules)
    barrel_set = frozenset(barrel_modules)
    rules = isolation_rules or {}
    ban_meta = bool(rules.get("ban_metaprogramming", False))
    allow_unscoped = bool(rules.get("allow_unscoped_notation", True))
    allow_priv = bool(rules.get("allow_private", False))

    index = _clean_module_index()
    for extra_root in extra_roots:
        resolved_extra = extra_root.resolve()
        if resolved_extra.is_dir():
            for p in sorted(resolved_extra.rglob("*.lean")):
                rel = p.relative_to(resolved_extra)
                if any(part.startswith(".") or part.endswith("-checks") for part in rel.parts):
                    continue
                index[".".join(rel.with_suffix("").parts)] = [p]
    for mod in pkg_modules:
        expected_p = here / (mod.replace(".", "/") + ".lean")
        require(expected_p.is_file(), ("Missing package module file", mod, str(expected_p)))
        require(index.get(mod) == [expected_p], ("Module resolution mismatch", mod, [str(p) for p in index.get(mod, [])]))

    order = package_closure(index, target)
    for mod in pkg_modules:
        require(mod in order, ("Package module missing from import closure", mod))

    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}
    pkg_set = set(pkg_modules)
    inherited = [name for name in order if name not in pkg_set]

    helper_paths = [
        caller_file.resolve(),
        Path(__file__).resolve(),
        LEAN_ROOT / "becoming/check_becoming.py",
        LEAN_ROOT / "audit_support.py",
    ]
    helpers = {p.name: p.read_bytes() for p in helper_paths}
    digest = core.audit_support.digest
    runner_id = digest(json.dumps({
        "engine": digest(helpers["module_checker.py"]),
        "scanner": digest(helpers["audit_support.py"]),
        "core_runner": core.RUNNER,
    }, sort_keys=True).encode())
    commit, held = core.held_in_main({
        **{p: helpers[p.name] for p in helper_paths},
        **{paths[name]: sources[name] for name in order},
    })
    copied = {p.name: helpers[p.name] for p in helper_paths if p not in held}
    copied.update({name + ".lean": sources[name] for name in order if paths[name] not in held})
    for name, data in copied.items():
        (retained / name).write_bytes(data)

    def lean_rel(p: Path) -> str:
        try:
            return str(p.relative_to(LEAN_ROOT))
        except ValueError:
            return os.path.relpath(p, LEAN_ROOT)

    receipt: dict[str, Any] = {
        "status": "checking",
        "utc": stamp,
        "toolchain": toolchain,
        **({"mathlib_revision": mathlib_revision} if mathlib else {}),
        "architecture_layer": layer,
        "package": package or target,
        "python_optimize": not __debug__,
        "tampers_checked": False,
        "tamper_count": 0,
        "retained_run": shown(retained),
        "bridge_module": target,
        "compile_order": order,
        "source_paths": {name: lean_rel(paths[name]) for name in pkg_modules},
        "source_sha256": {name: digest(sources[name]) for name in pkg_modules},
        "transitive_import_artifact_paths": {name: lean_rel(paths[name]) for name in inherited},
        "transitive_import_artifact_sha256": {name: digest(sources[name]) for name in inherited},
        "checker_sha256": {name: digest(data) for name, data in helpers.items()},
        "runner_sha256": runner_id,
        "source_commit": {"main": commit, "copied": sorted(copied)},
        "scope": scope,
        "tampers_checked": False,
        "tamper_count": 0,
    }
    steps = receipt["lean_steps"] = {
        "cache": str(core.CACHE),
        "fresh": core.FRESH,
        "ran": [],
        "reused": {},
        "keys": {},
        "seconds": {},
    }
    try:
        require(target not in package_closure(index, core.CORE), "the core imports the target module")
        if foundation_freeze_check:
            freeze = core.audit_support.read_foundation_freeze()
            tier_a = (next((b for b in freeze.get("freeze_bar", []) if b.get("id") == "bar_3_three_tier_contracts"), {})).get("tier_a", {})
            expected_utc = tier_a.get("expected_core_receipt_utc")
            core_rec_path = BECOMING_DIR / "becoming-verification.json"
            require(core_rec_path.is_file(), ("Missing Tier A core receipt", str(core_rec_path)))
            core_rec = json.loads(core_rec_path.read_text(encoding="utf-8"))
            require(core_rec.get("status") == "passed", "Tier A core receipt not passed")
            if expected_utc:
                require(core_rec.get("utc") == expected_utc, ("Tier A core receipt UTC mismatch", core_rec.get("utc"), expected_utc))

        receipts = core.passed_receipts(exclude=(rec_arg, ret_arg, out_receipt, out_runs))
        matches = {}
        unreceipted = []
        for name in inherited:
            found = (
                core.receipts_for(name, paths[name], digest(sources[name]), receipts)
                if LEAN_ROOT in paths[name].parents
                else []
            )
            if found:
                matches[name] = found
            elif allow_unreceipted_deps:
                unreceipted.append(name)
            else:
                require(False, ("module has no passed receipt for its current bytes", name))
        receipt["inherited_receipts"] = matches
        if allow_unreceipted_deps:
            receipt["unreceipted_dependencies"] = unreceipted

        regression_self_test(target=target)
        mpaths = mathlib_path(mathlib_revision, toolchain) if mathlib else []
        receipt["mathlib_imports"] = check_package_isolation(
            index,
            package_modules=pkg_modules,
            zero_axiom_modules=zero_set,
            isolation_rules=rules,
            mathlib=mathlib,
            mpaths=mpaths,
        )

        registries: dict[str, list[dict[str, str]]] = {}
        private_registries: dict[str, list[dict[str, str]]] = {}
        for mod in pkg_modules:
            is_root_barrel = expect_empty_root_barrel and mod == target
            reg, priv_reg = scan_package_module(
                mod,
                sources[mod],
                expect_import_only=is_root_barrel,
                expect_empty_barrel=(mod in barrel_set),
                allow_private=allow_priv,
                ban_metaprogramming=ban_meta,
                allow_unscoped_notation=allow_unscoped,
            )
            registries[mod] = reg
            private_registries[mod] = priv_reg

        if isinstance(required_declarations, dict):
            for mod, req_list in required_declarations.items():
                reg_names = {item["name"] for item in registries.get(mod, [])}
                missing_req = [n for n in req_list if n not in reg_names]
                require(not missing_req, ("Missing required declarations in module", mod, missing_req))
        elif required_declarations:
            all_reg_names = {item["name"] for reg in registries.values() for item in reg}
            missing_req = [n for n in required_declarations if n not in all_reg_names]
            require(not missing_req, ("Missing required declarations in package", missing_req))

        command, lean_bin, receipt["lean_resolution"] = core.resolve_lean(here, toolchain, DEFAULT_LEAN)
        receipt["lean_binary_sha256"] = digest(lean_bin.read_bytes())
        context = [toolchain, receipt["lean_binary_sha256"], *([mathlib_revision] if mathlib else [])]
        step_runner = runner_id if mathlib else core.RUNNER
        keys = core.module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": str(retained)}
        steps_lock = threading.Lock()
        prefix = re.sub(r"[^a-zA-Z0-9_-]+", "-", target.lower()).strip("-") + "-"
        short_ver = toolchain.split(":")[-1].lstrip("v")

        with tempfile.TemporaryDirectory(prefix=prefix) as scratch:
            work = Path(scratch)
            env = {**os.environ, "LEAN_PATH": ":".join([str(work)] + [str(p) for p in mpaths])}

            def accept(log: str, driver: str | None, output: str) -> str:
                (retained / log).write_text(output, encoding="utf-8")
                if driver:
                    (retained / driver).write_bytes((work / driver).read_bytes())
                require(not re.search(r"\b(?:error|warning):", output), output)
                return output

            def run(args: list[str], log: str, key: str | None = None, outputs: tuple[str, ...] = (), driver: str | None = None) -> str:
                out_files = [work / output for output in outputs]
                if key:
                    with steps_lock:
                        steps["keys"][log] = key
                found = core.reuse(key, out_files, runner=step_runner) if key else None
                if found:
                    output, origin_info = found
                    with steps_lock:
                        steps["reused"][log] = origin_info
                    return accept(log, driver, output)
                with core.step_lock(key) if key else nullcontext(lambda: None) as beat:
                    found = core.reuse(key, out_files, runner=step_runner) if key else None
                    if found:
                        output, origin_info = found
                        with steps_lock:
                            steps["reused"][log] = origin_info
                        return accept(log, driver, output)
                    t0 = time.perf_counter()
                    with core.lean_slot(beat, lane="heavy" if mathlib else "light"):
                        p = subprocess.run(
                            core.with_lean_threads(command + args),
                            cwd=work,
                            env=env,
                            text=True,
                            stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT,
                            timeout=TIMEOUT,
                        )
                    elapsed = round(time.perf_counter() - t0, 3)
                    output = accept(log, driver, p.stdout)
                    require(p.returncode == 0, output)
                    with steps_lock:
                        steps["ran"].append(log)
                        steps["seconds"][log] = elapsed
                    if key:
                        core.store(key, out_files, output, origin, elapsed, runner=step_runner)
                    return output

            started = time.perf_counter()
            receipt["lean_version"] = run(["--version"], "version.log").strip()
            require(
                re.match(rf"^Lean \(version {re.escape(short_ver)}(?:,|\)|\s|$)", receipt["lean_version"]) is not None,
                receipt["lean_version"],
            )
            for name, data in sources.items():
                dst = work / core.source_file(name)
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(data)

            tasks = {}
            for name in order:
                olean = core.source_file(name)[:-5] + ".olean"
                tasks["compile " + name] = (
                    ["compile " + m for m in core.imports_of(sources[name]) if m in keys],
                    lambda n=name, ol=olean: run(["-o", ol, core.source_file(n)], n + ".log", key=keys[n], outputs=(ol,)),
                )

            sequence = ["version.log"] + [name + ".log" for name in order]
            audited_nonempty = [mod for mod in pkg_modules if registries[mod]]
            for mod in audited_nonempty:
                flat = mod.replace(".", "_")
                reg = registries[mod]
                audit_src = f"import {mod}\n" + "".join(f"#print axioms {d['name']}\n" for d in reg)
                sig_src = f"import {mod}\n" + "".join(
                    f"#check @{d['name']}\n" for d in reg if d["kind"] in ("theorem", "lemma")
                )
                for label, text in [("AxiomAudit", audit_src), ("Signatures", sig_src)]:
                    driver = flat + label + ".lean"
                    log_name = flat + label + ".log"
                    (work / driver).write_text(text, encoding="utf-8")
                    tasks[f"{label.lower()} {mod}"] = (
                        ["compile " + mod],
                        lambda d=driver, ln=log_name, t=text: run(
                            [d], ln, key=core.step_key(context, d, t.encode(), keys), driver=d
                        ),
                    )
                    sequence.append(log_name)

            if strict_env_audit:
                for mod in pkg_modules:
                    flat = mod.replace(".", "_")
                    env_audit_src = (
                        f"import Lean\nimport {mod}\nopen Lean Elab Command\n\n"
                        f"#eval show CommandElabM Unit from do\n"
                        f"  let env ← getEnv\n"
                        f"  let some idx := env.getModuleIdx? `{mod} | throwError \"missing module\"\n"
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
                        f"      let isUns := ci.isUnsafe\n"
                        f"      IO.println s!\"ENV_CONST\\t{{n}}\\t{{axs.toList}}\\t{{isInst}}\\t{{dr.isSome}}\\t{{eqStemImp}}\\t{{isSugar}}\\t{{isUns}}\"\n"
                        f"      if let some si := getStructureInfo? env n then\n"
                        f"        IO.println s!\"ENV_STRUCT\\t{{n}}\\t{{si.fieldNames.toList}}\"\n"
                        f"      if let some (.inductInfo ii) := env.find? n then\n"
                        f"        IO.println s!\"ENV_INDUCT\\t{{n}}\\t{{ii.ctors}}\"\n"
                        f"  IO.println s!\"ENV_AUDIT_DONE COUNT={{count}}\"\n"
                    )
                    env_driver = flat + "EnvAudit.lean"
                    env_log = flat + "EnvAudit.log"
                    (work / env_driver).write_text(env_audit_src, encoding="utf-8")
                    tasks[f"env_audit {mod}"] = (
                        ["compile " + mod],
                        lambda d=env_driver, ln=env_log, src=env_audit_src: run(
                            [d], ln, key=core.step_key(context, d, src.encode(), keys), driver=d
                        ),
                    )
                    sequence.append(env_log)

            try:
                results_map = core.run_graph(tasks)
            finally:
                core.in_serial_order(steps, sequence)
                steps["wall_seconds"] = round(time.perf_counter() - started, 3)

            if with_tampers:
                require(tamp_path.is_file(), ("--with-tampers requested but tamper file missing", str(tamp_path)))
                tamper_res = run_tamper_suite(
                    tamp_path,
                    here=here,
                    package_modules=audited,
                    zero_axiom_modules=(frozenset([target]) if set(allowed_axioms) == set(ZERO_AXIOMS) else frozenset()),
                    isolation_rules={"allow_private": True},
                    expect_empty_root_barrel=False,
                    target=target,
                    mathlib=mathlib,
                    mathlib_revision=mathlib_revision,
                    toolchain=toolchain,
                    olean_root=work,
                    lean_bin_override=lean_bin,
                    mpaths_override=extra_paths,
                )
                receipt["tampers_checked"] = True
                receipt["tamper_count"] = tamper_res["tamper_count"]
                receipt["tamper_suite"] = tamper_res

            all_deps: dict[str, dict[str, list[str]]] = {}
            env_summaries: dict[str, dict[str, Any]] = {}
            for mod in pkg_modules:
                mod_axioms = ZERO_AXIOMS if mod in zero_set else allowed_axioms
                deps: dict[str, list[str]] = {}
                if mod in audited_nonempty:
                    output = results_map[f"axiomaudit {mod}"]
                    for item in registries[mod]:
                        dname = item["name"]
                        if f"'{dname}' does not depend on any axioms" in output:
                            deps[dname] = []
                            continue
                        found = re.search(r"'" + re.escape(dname) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
                        require(found is not None, (mod, dname, output))
                        axs = sorted(a.strip() for a in found.group(1).split(",") if a.strip())
                        require(set(axs) <= set(mod_axioms), (mod, dname, axs, sorted(mod_axioms)))
                        deps[dname] = axs
                all_deps[mod] = deps
                if strict_env_audit:
                    syntax_sugar_map = rules.get("allowed_syntax_sugar") or {}
                    exp_imps = raw_imports_of_bytes(sources[mod]) if rules.get("check_kernel_imports") else None
                    env_summaries[mod] = audit_package_environment(
                        results_map[f"env_audit {mod}"],
                        registries[mod],
                        target=mod,
                        allowed_axioms=mod_axioms,
                        private_registry=private_registries[mod],
                        allowed_syntax_sugar=frozenset(syntax_sugar_map.get(mod, ())),
                        expected_imports=exp_imps,
                    )

            if with_tampers and tamp_path.is_file():
                tamper_res = run_tamper_suite(
                    tamp_path,
                    here=here,
                    package_modules=pkg_modules,
                    zero_axiom_modules=zero_set,
                    isolation_rules=rules,
                    expect_empty_root_barrel=expect_empty_root_barrel,
                    target=target,
                    mathlib=mathlib,
                    mathlib_revision=mathlib_revision,
                    toolchain=toolchain,
                    olean_root=work,
                    lean_bin_override=lean_bin,
                    mpaths_override=mpaths,
                    extra_roots=extra_roots,
                )
                receipt["tampers_checked"] = True
                receipt["tamper_count"] = tamper_res["tamper_count"]
                receipt["tamper_suite"] = tamper_res

        receipt["source_unchanged_during_check"] = all(paths[name].read_bytes() == data for name, data in sources.items())
        require(receipt["source_unchanged_during_check"], "Source changed; only snapshot checked")
        require(all(p.read_bytes() == helpers[p.name] for p in helper_paths), "Checker changed")
        require(digest(lean_bin.read_bytes()) == receipt["lean_binary_sha256"], "Compiler changed")

        receipt["modules"] = [
            {
                "module": mod,
                "layer": "L1-zero-axiom" if mod in zero_set else layer,
                "theorems": sum(d["kind"] in ("theorem", "lemma") for d in registries[mod]),
                "declarations": registries[mod],
                "axiom_dependencies": all_deps[mod],
                **({"environment_constants": env_summaries[mod]["module_constants"]} if mod in env_summaries else {}),
                "kernel_checked": True,
            }
            for mod in pkg_modules
        ]
        receipt["artifact_sha256"] = {p.name: digest(p.read_bytes()) for p in sorted(retained.iterdir()) if p.is_file()}
        receipt["status"] = "passed"
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)
        raise
    finally:
        core.publish_receipt(out_receipt, retained, receipt)

    print(json.dumps({
        "status": receipt["status"],
        "package": receipt["package"],
        "architecture_layer": layer,
        "modules": {r["module"]: len(r["declarations"]) for r in receipt["modules"]},
        "total_theorems": sum(r["theorems"] for r in receipt["modules"]),
        "tampers_checked": receipt["tampers_checked"],
        "tamper_count": receipt["tamper_count"],
        "lean_steps_run": len(steps["ran"]),
        "lean_steps_reused": len(steps["reused"]),
        "receipt": str(out_receipt),
    }))


def _self_test_package_engine() -> None:
    """Exercise multi-file scanning, isolation, extended env audit, and `run_tamper_suite`."""
    regression_self_test(target="Module")

    # 1. Extended inductive/constructor `.injEq` propext handling on 0-axiom L1 modules
    induct_env = (
        "ENV_IMPORT\tInit\n"
        "ENV_CONST\tDemo.MyKind\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        "ENV_CONST\tDemo.MyKind.a\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        "ENV_CONST\tDemo.MyKind.a.injEq\t[propext]\tfalse\tfalse\tfalse\tfalse\tfalse\n"
        "ENV_CONST\tDemo.MyKind.casesOn\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        "ENV_CONST\tDemo.MyKind.rec\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        "ENV_INDUCT\tDemo.MyKind\t[Demo.MyKind.a]\n"
        "ENV_AUDIT_DONE COUNT=5\n"
    )
    induct_res = audit_package_environment(
        induct_env,
        [{"kind": "inductive", "name": "Demo.MyKind"}],
        target="Demo",
        allowed_axioms=ZERO_AXIOMS,
        expected_imports=[],
    )
    require(induct_res["compiler_inj_eq_propext"] == ["Demo.MyKind.a.injEq"], induct_res)

    # 2. Unsafe constant must be rejected
    unsafe_env = "ENV_CONST\tDemo.bad\t[]\tfalse\ttrue\tfalse\tfalse\ttrue\nENV_AUDIT_DONE COUNT=1\n"
    rejected_unsafe = False
    try:
        audit_package_environment(unsafe_env, [{"kind": "def", "name": "Demo.bad"}], target="Demo", allowed_axioms=ZERO_AXIOMS)
    except ValueError:
        rejected_unsafe = True
    require(rejected_unsafe, "Expected unsafe constant rejection")

    # 3. Declarative run_tamper_suite with genuine source_mutation + optional lean_negative/positive/freshness
    with tempfile.TemporaryDirectory(prefix="mc-selftest-") as td:
        root = Path(td)
        pkg = root / "demo-pkg"
        (pkg / "DemoPkg").mkdir(parents=True)
        (pkg / "DemoPkg" / "Core.lean").write_text("namespace DemoPkg\ntheorem ok : True := trivial\nend DemoPkg\n", encoding="utf-8")
        (pkg / "DemoPkg.lean").write_text("import DemoPkg.Core\n", encoding="utf-8")

        cases: list[dict[str, Any]] = [
            {
                "name": "reject_sorry_injection",
                "kind": "source_mutation",
                "module": "DemoPkg.Core",
                "source_rel": "DemoPkg/Core.lean",
                "mutation": {"op": "append", "text": "\ntheorem bad : False := by sorry\n"},
                "expect_error": "Disallowed token",
            },
            {
                "name": "reject_nonempty_root_barrel",
                "kind": "source_mutation",
                "module": "DemoPkg",
                "source_rel": "DemoPkg.lean",
                "mutation": {"op": "append", "text": "\ndef extra : Nat := 0\n"},
                "expect_error": "Root umbrella must hold imports only",
            },
        ]

        if DEFAULT_LEAN.is_file():
            ol_dir = root / "olean"
            ol_core = ol_dir / "DemoPkg" / "Core.olean"
            ol_core.parent.mkdir(parents=True)
            env = {**os.environ, "LEAN_PATH": str(ol_dir)}
            p = subprocess.run(
                [str(DEFAULT_LEAN), "-o", str(ol_core), str(pkg / "DemoPkg" / "Core.lean")],
                cwd=str(pkg), env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
            )
            require(p.returncode == 0, ("Self-test lean compile failed", p.stdout))
            cases.extend([
                {
                    "name": "freshness_check",
                    "kind": "olean_freshness",
                    "modules": ["DemoPkg.Core"],
                },
                {
                    "name": "positive_check",
                    "kind": "lean_positive",
                    "body": "import DemoPkg.Core\n#check @DemoPkg.ok\n",
                },
                {
                    "name": "negative_false_claim",
                    "kind": "lean_negative",
                    "mode": "snippet",
                    "control": "import DemoPkg.Core\n#check @DemoPkg.ok\n",
                    "body": "import DemoPkg.Core\nexample : False := DemoPkg.ok\n",
                    "expect_diagnostic": "Type mismatch",
                },
            ])

        tampers_file = pkg / "tampers.json"
        tampers_file.write_text(json.dumps({"target": "DemoPkg", "cases": cases}), encoding="utf-8")
        res = run_tamper_suite(
            tampers_file,
            here=pkg,
            package_modules=["DemoPkg.Core", "DemoPkg"],
            zero_axiom_modules={"DemoPkg.Core"},
            expect_empty_root_barrel=True,
            target="DemoPkg",
            mathlib=False,
            olean_root=root / "olean",
            lean_bin_override=DEFAULT_LEAN if DEFAULT_LEAN.is_file() else None,
            mpaths_override=[],
        )
        require(res["passed"] == len(cases) and res["tamper_count"] == len(cases), res)

        # Verify a no-op mutation raises ValueError (no cheating!)
        bad_tampers = pkg / "bad_tampers.json"
        bad_tampers.write_text(json.dumps({
            "target": "DemoPkg",
            "cases": [{
                "name": "noop_must_fail",
                "kind": "source_mutation",
                "module": "DemoPkg.Core",
                "source_rel": "DemoPkg/Core.lean",
                "mutation": {"op": "append", "text": "\n-- harmless comment\n"},
                "expect_error": "Disallowed token",
            }],
        }), encoding="utf-8")
        noop_rejected = False
        try:
            run_tamper_suite(bad_tampers, here=pkg, package_modules=["DemoPkg.Core", "DemoPkg"], target="DemoPkg", mathlib=False)
        except ValueError:
            noop_rejected = True
        require(noop_rejected, "run_tamper_suite failed to reject a no-op mutation")


def main() -> int:
    parser = argparse.ArgumentParser(description="Unified Becoming Lean module/package checker.")
    parser.add_argument("--self-test", action="store_true", help="Run -O-safe regression and package/tamper engine self-tests.")
    args = parser.parse_args()
    if args.self_test:
        _self_test_package_engine()
        print(json.dumps({"status": "passed", "self_test": "ok", "python_optimize": not __debug__}))
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
