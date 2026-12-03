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
    "mk._flat_ctor", "mk.inj", "mk.injEq", "mk.sizeOf_spec",
    "ctorIdx", "noConfusionType", "_sizeOf_1", "_sizeOf_inst",
}
PARENT_AUX_RE = re.compile(
    r"^(?:_proof_\d+(?:_\d+)*|_simp_\d+(?:_\d+)*|match_\d+(?:_\d+)*|eq_\d+|eq_def|_f|_aux_\d+)$"
)


def require(cond: bool, msg: object = "") -> None:
    if not cond:
        raise ValueError(str(msg) if msg else "Verification check failed")


def compiler_private_re(target: str) -> re.Pattern[str]:
    # Lean identifiers include Unicode letters and subscripts (for example pingV₁).
    return re.compile(
        rf"^_private\.{re.escape(target)}\.0\.[\w.']+\.match_\d+\.(?:eq_\d+|splitter)$"
    )


CHAR_LIT_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|U[0-9a-fA-F]{8}|[^\n])|[^'\\\n])'"
)


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?»."


def strict_code_only(source: str) -> str:
    """Strip comments and string literals without assert so -O preserves checks."""
    out, i, depth, quoted = [], 0, 0, False
    n = len(source)
    while i < n:
        ch, pair = source[i], source[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif quoted:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            else:
                quoted = ch != '"'
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            end = n if end == -1 else end
            out.append(" " * (end - i))
            i = end
        elif (
            ch == "'" and (i == 0 or not _is_lean_ident_char(source[i - 1]))
            and (literal := CHAR_LIT_RE.match(source, i))
        ):
            out.append(" " * (literal.end() - i))
            i = literal.end()
        elif ch == '"':
            quoted = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    require(not depth and not quoted, "Unclosed source comment/string")
    return "".join(out)


def strict_scan_split(source: str, target: str = "Module") -> tuple[list[dict[str, str]], list[dict[str, str]]]:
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
    return core.scanned(strict_code_only(src_text).encode())


PRIVATE_KW_RE = re.compile(r"(?<![\w.'«»])private(?![\w.'«»])")


def env_audit_targets(
    audited: list[str],
    strict_env_audit: bool,
    private_registries: dict[str, list[dict[str, str]]],
    code_by_mod: dict[str, str],
) -> list[str]:
    return [
        mod for mod in audited
        if strict_env_audit or private_registries[mod] or PRIVATE_KW_RE.search(code_by_mod[mod])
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
            ext_eq = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_.']*)\.(?:eq_\d+|eq_def)", cname)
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
theorem ok' : True := trivial
"""
    char_decls, char_private = strict_scan_split(char_src)
    require([d["name"] for d in char_decls] == ["c1", "c2", "f'", "ok'"] and not char_private, char_decls)
    require(normalized_legacy_scan(char_src)["declarations"] == char_decls, "legacy Char scan mismatch")
    require(strict_code_only(char_src) == core.audit_support.code_only(char_src), "Char lexer mismatch")

    hidden_axiom_src = """def c1 : Char := '"'
axiom sneakyAx : False
theorem sneakyThm : False := sneakyAx
def c2 : Char :=
'"'
theorem ok : True := trivial
"""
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


def resolve_mathlib_project() -> Path:
    env_proj = os.environ.get("SYSTEMS_MATHLIB_PROJECT")
    if env_proj:
        return Path(env_proj).expanduser().resolve()
    local_pkgs = LEAN_ROOT / ".lake" / "packages"
    if (LEAN_ROOT / "lake-manifest.json").is_file() and (local_pkgs / "mathlib").is_dir():
        return LEAN_ROOT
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
    mathlib_revision: str = DEFAULT_MATHLIB_REVISION,
    toolchain: str = TOOLCHAIN,
) -> None:
    """Compile, axiom-audit, and write a verification receipt for one Lean module."""
    out_receipt, out_runs = core.output_paths(receipt_path, retained_dir)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    retained = out_runs / stamp
    retained.mkdir(parents=True, exist_ok=False)

    def shown(p: Path) -> str:
        if here in p.parents:
            return str(p.relative_to(here))
        return core.shown(p)

    index = core.module_index()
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
        "check_becoming": digest(helpers["check_becoming.py"]),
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
        "source_paths": {name: str(paths[name].relative_to(LEAN_ROOT)) for name in order},
        "source_sha256": {name: digest(data) for name, data in sources.items()},
        "checker_sha256": {name: digest(data) for name, data in helpers.items()},
        "runner_sha256": runner_id,
        "source_commit": {"main": commit, "copied": sorted(copied)},
        "scope": scope,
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
            found = core.receipts_for(name, paths[name], receipt["source_sha256"][name], receipts)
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
            registry, private_registry = strict_scan_split(src_text, target=mod)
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
                    with core.lean_slot(beat):
                        p = subprocess.run(
                            command + args,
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
        **({"unreceipted_audited": unreceipted} if allow_unreceipted_deps else {}),
        "lean_steps_run": len(steps["ran"]),
        "lean_steps_reused": len(steps["reused"]),
        "receipt": str(out_receipt),
    }
    print(json.dumps(summary))
