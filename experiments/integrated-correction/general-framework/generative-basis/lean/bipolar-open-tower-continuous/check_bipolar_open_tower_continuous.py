#!/usr/bin/env python3
"""Row BOT2 verifier: static hygiene, single-threaded (-j1) Lean 4.30.0-rc2 build, Std-3 axiom audit, and tamper suite.

Strictly `-B -O -W error` safe (zero bare `assert` statements, pure Python 3 stdlib).
Supports:
  - `--scan-only` (`EXACT_LEAN=0`): full static hygiene, Gate 2 / 3b / 3c / B8, path-leak, and AST bare-assert audit.
  - default / `--with-tampers`: compiles all 4 modules via `lean -DwarningAsError=true` with dynamically resolved
    `LEAN_PATH` (never cloning `.lake`), audits EVERY authored declaration via `#print axioms` (`Std 3` only),
    optionally runs all 5 tamper controls, and writes `bipolar-open-tower-continuous-verification.json`.
  - `--check-only`: validates `bipolar-open-tower-continuous-verification.json` SHA-256 hashes and invariants without Lean.
"""
from __future__ import annotations

import argparse
import ast
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
PACKAGE = "BipolarOpenTowerContinuous"
RECEIPT_FILE = HERE / "bipolar-open-tower-continuous-verification.json"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PATH_LEAK = "/" + "Users" + "/"
STD3_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})

SCOPE = (
    "BipolarOpenTowerContinuous (Row BOT2, L2/L3 Mathlib Std-3 lift of BOT1): formalizes "
    "OperationalSeatTube (channel_induces_real_vsim lifting PositiveUnitMap via baseDist_dpi "
    "to Becoming.Kernel.Enriched.VSimulation over realOrderedScale, operational_seat_tube_absorbing_iff "
    "alpha * R + eps <= R <-> eps <= (1 - alpha) * R, operational_seat_tube_certifies_kernel, "
    "mixState_contractive_tube_certifies_kernel, and finite-step supercritical drift escape "
    "witnesses over R); ContinuousFourWallCone (ContinuousFourWallEnvelope over R, genuine <-> "
    "continuous_four_wall_headroom_iff, eternal Becoming.Viability.Kernel certification via "
    "RelDissipative.sublevel_certifies_kernel, continuous_time_four_wall_antitone and "
    "continuous_time_four_wall_gronwall_bound via OperationalSpace.ContinuousDissipative, "
    "willems_small_gain_dichotomy_witness joining gamma1=1/2 vs gamma1=2, and four surgical "
    "single-wall breach witnesses real_breach_{coarse,interface,lag,pooled}_only); and "
    "LosslessSymmetryLimit (InvertibleChannel baseDist isometry via two-sided baseDist_dpi, "
    "groupoid closure id/comp/symm/comp_assoc/symm_comp_cancel, and strict-contraction "
    "obstruction mixChannel_breaks_invertible_witness on pairBaseNormSpace). "
    "Not proved and outside this package (Rule 2 limitations): empirical calibration of base "
    "distances, contraction factors, continuous draw rates, or Gronwall drift parameters on "
    "physical or learned substrates; finite-prefix certification of eternal viability "
    "(NEVER_CERTIFIED_BY_FINITE_LOGS); or normative selection among viable envelopes."
)

MODULES: list[tuple[str, str]] = [
    (
        "BipolarOpenTowerContinuous.OperationalSeatTube",
        "bipolar-open-tower-continuous/BipolarOpenTowerContinuous/OperationalSeatTube.lean",
    ),
    (
        "BipolarOpenTowerContinuous.ContinuousFourWallCone",
        "bipolar-open-tower-continuous/BipolarOpenTowerContinuous/ContinuousFourWallCone.lean",
    ),
    (
        "BipolarOpenTowerContinuous.LosslessSymmetryLimit",
        "bipolar-open-tower-continuous/BipolarOpenTowerContinuous/LosslessSymmetryLimit.lean",
    ),
    (
        "BipolarOpenTowerContinuous",
        "bipolar-open-tower-continuous/BipolarOpenTowerContinuous.lean",
    ),
]

ROOT_MODULE = "BipolarOpenTowerContinuous"
SUBMODULES = (
    "BipolarOpenTowerContinuous.OperationalSeatTube",
    "BipolarOpenTowerContinuous.ContinuousFourWallCone",
    "BipolarOpenTowerContinuous.LosslessSymmetryLimit",
)

ALLOWED_IMPORTS: dict[str, frozenset[str]] = {
    "BipolarOpenTowerContinuous.OperationalSeatTube": frozenset({
        "Mathlib.Tactic",
        "Becoming.Kernel.Enriched",
        "OperationalSpace.Base",
        "OperationalSpace.RealScale",
        "OperationalSpace.WillemsDissipative",
        "OperationalSpace.DPIAsDissipation",
    }),
    "BipolarOpenTowerContinuous.ContinuousFourWallCone": frozenset({
        "Mathlib.Tactic",
        "OperationalSpace.Base",
        "OperationalSpace.WillemsDissipative",
        "OperationalSpace.ContinuousDissipative",
        "Becoming.Viability",
    }),
    "BipolarOpenTowerContinuous.LosslessSymmetryLimit": frozenset({
        "Mathlib.Tactic",
        "OperationalSpace.Base",
        "OperationalSpace.WillemsDissipative",
        "OperationalSpace.DPIAsDissipation",
    }),
    "BipolarOpenTowerContinuous": frozenset(SUBMODULES),
}

REQUIRED_DECLARATIONS = (
    "BipolarOpenTowerContinuous.SeatTube.channel_induces_real_vsim",
    "BipolarOpenTowerContinuous.SeatTube.operational_seat_tube_absorbing_iff",
    "BipolarOpenTowerContinuous.SeatTube.operational_seat_tube_certifies_kernel",
    "BipolarOpenTowerContinuous.SeatTube.mixState_contractive_tube_certifies_kernel",
    "BipolarOpenTowerContinuous.SeatTube.supercritical_operational_drift_escapes",
    "BipolarOpenTowerContinuous.SeatTube.supercritical_gain_gt_one_escapes",
    "BipolarOpenTowerContinuous.FourWall.ContinuousFourWallEnvelope",
    "BipolarOpenTowerContinuous.FourWall.continuous_four_wall_headroom_iff",
    "BipolarOpenTowerContinuous.FourWall.continuous_four_wall_certifies_kernel",
    "BipolarOpenTowerContinuous.FourWall.continuous_time_four_wall_antitone",
    "BipolarOpenTowerContinuous.FourWall.continuous_time_four_wall_gronwall_bound",
    "BipolarOpenTowerContinuous.FourWall.willems_small_gain_dichotomy_witness",
    "BipolarOpenTowerContinuous.FourWall.real_breach_coarse_only",
    "BipolarOpenTowerContinuous.FourWall.real_breach_interface_only",
    "BipolarOpenTowerContinuous.FourWall.real_breach_lag_only",
    "BipolarOpenTowerContinuous.FourWall.real_breach_pooled_only",
    "BipolarOpenTowerContinuous.SymmetryLimit.InvertibleChannel",
    "BipolarOpenTowerContinuous.SymmetryLimit.invertible_channel_is_baseDist_isometry",
    "BipolarOpenTowerContinuous.SymmetryLimit.invertible_channel_state_isometry",
    "BipolarOpenTowerContinuous.SymmetryLimit.InvertibleChannel.comp_assoc",
    "BipolarOpenTowerContinuous.SymmetryLimit.InvertibleChannel.symm_comp_cancel",
    "BipolarOpenTowerContinuous.SymmetryLimit.strict_contraction_breaks_channel_inverse",
    "BipolarOpenTowerContinuous.SymmetryLimit.mixState_breaks_channel_inverse",
    "BipolarOpenTowerContinuous.SymmetryLimit.mixChannel_breaks_invertible_witness",
)

MARKET_WORDS = frozenset({
    "cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted", "price", "prices", "priced", "pricing",
    "market", "markets", "profit", "profits", "profitable", "revenue", "tax", "taxes",
    "money", "dollar", "dollars", "pay", "pays", "paid", "paying", "payment", "payments",
    "spend", "spends", "spending", "spent", "accounting", "credit", "credits", "credited",
    "crediting", "fee", "fees", "fund", "funds", "funded", "funding",
})

B8_RELIGIOUS_PHIL_WORDS = frozenset({
    "god", "gods", "soul", "souls", "sin", "sins", "prayer", "prayers",
    "karma", "dharma", "nirvana", "dao", "tao", "zen", "buddha", "heaven",
    "hell", "sacred", "divine", "holy", "spirit", "spiritual", "ethics",
    "moral", "morality", "virtue", "virtuous",
})

FORBIDDEN_CODE_RE = re.compile(
    r"\b(?:sorry|admit|axiom|opaque|partial|unsafe|private|lemma|class|"
    r"native_decide|implemented_by|extern|macro|macro_rules|syntax|"
    r"declare_syntax_cat|elab|elab_rules|run_cmd|run_meta|initialize|"
    r"builtin_initialize|infix|infixl|infixr|prefix|postfix)\b|"
    r"debug\.skipKernelTC"
)
HAVE_DISCARD_RE = re.compile(r"\bhave\s+_\s*:=")
IMPORT_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)\s*$")
DECL_HDR_RE = re.compile(
    r"^\s*(?:(?:open|variable|universes?|include|omit|set_option)\b.*?\bin\s+)*"
    r"((?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped(?:\[[^\]]*\])?|local)\s*)*)"
    r"(theorem|lemma|def|abbrev|inductive|structure|instance|opaque|class|axiom)\b(.*)$"
)
DECL_NAME_RE = re.compile(r"[^\s:()\[\]{}⦃⦄,]+")
SCOPE_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*(\S*)")
MUTUAL_OPEN_RE = re.compile(r"^\s*mutual\s*$")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+\S+)?\s*$")
AXIOMS_OUT_RE = re.compile(
    r"^'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.M | re.S,
)
BODY_TACTIC_RE = re.compile(
    r"\b(?:have|let|rw|simp|calc|cases|induction|match|intro|fun|linarith|omega|"
    r"nlinarith|positivity|ring|aesop|norm_num|ext|apply|refine)\b"
)
ETA_RE = re.compile(
    r"\bfun\s+((?:[A-Za-z_][\w']*\s+)+)=>\s*([A-Za-z_][\w.']*)((?:\s+[A-Za-z_][\w']*)+)(?=\s*[,⟩)])"
)
LIMITATION_RE = re.compile(
    r"not proved|outside this|rule 2|failure|wall|countermodel|limitation",
    re.I,
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def strip_comments_and_strings(source: str) -> str:
    """Blank Lean comments (nested `/- ... -/`, `-- ...`) and string literals while preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def name_words(full: str) -> list[str]:
    return [
        w.lower()
        for part in re.split(r"[._']", full)
        for w in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[0-9]+", part)
    ]


def _top_level_chars(text: str):
    depth = 0
    for idx, char in enumerate(text):
        if char in ")]}⦄":
            depth -= 1
        if depth == 0:
            yield idx, char
        if char in "([{⦃":
            depth += 1


def _strip_outer_parens(text: str) -> str:
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        close = next((idx for idx, ch in _top_level_chars(text) if ch == ")"), None)
        if close != len(text) - 1:
            break
        text = text[1:-1].strip()
    return text


def _binder_names(header: str) -> list[str]:
    names: list[str] = []
    start = 0
    for idx, char in _top_level_chars(header):
        if char in "([{⦃:":
            names.extend(header[start:idx].split())
            if char == ":":
                break
            start = idx + 1
        elif char in ")]}⦄":
            group = header[start:idx]
            if ":" in group:
                names.extend(group.split(":", 1)[0].split())
            start = idx + 1
    else:
        names.extend(header[start:].split())
    return [n for n in names if len(n) > 1 and n.startswith("_") and n[1].isalpha()]


def _split_forall(ret_type: str) -> tuple[str, str]:
    if ret_type.startswith("∀"):
        for idx, char in _top_level_chars(ret_type):
            if char == ",":
                return ret_type[1:idx], ret_type[idx + 1:].strip()
    return "", ret_type


def _parse_theorem_sig_and_body(
    lines: list[str], start_idx: int, raw_token: str
) -> tuple[tuple[str, ...], str, str]:
    sig_parts: list[str] = []
    body_lines: list[str] = []
    depth = 0
    end_idx = start_idx
    for j in range(start_idx, len(lines)):
        end_idx = j
        line = lines[j]
        if j > start_idx and depth == 0 and re.match(r"^\s*(?:where\b|\|)", line):
            body_lines.append(line)
            break
        found_assign = False
        for token in re.finditer(r":=|[()\[\]{}⦃⦄]", line):
            if token[0] == ":=":
                if depth == 0:
                    sig_parts.append(line[:token.start()])
                    body_lines.append(line[token.end():])
                    found_assign = True
                    break
            elif token[0] in "([{⦃":
                depth += 1
            else:
                depth -= 1
        if found_assign:
            break
        sig_parts.append(line)
    sig = " ".join(sig_parts)
    m = re.search(r"\b(?:theorem|lemma)\s+" + re.escape(raw_token) + r"(?=\s|[:(\[{⦃]|$)", sig)
    if m is None:
        return (), "", ""
    sig_after = sig[m.end():]
    colon = next((idx for idx, ch in _top_level_chars(sig_after) if ch == ":"), len(sig_after))
    binders = tuple(_binder_names(sig_after[:colon]))
    ret_type = sig_after[colon + 1:].strip()

    decl_indent = len(lines[start_idx]) - len(lines[start_idx].lstrip())
    for k in range(end_idx + 1, len(lines)):
        following = lines[k].lstrip()
        indent = len(lines[k]) - len(following)
        if following and indent <= decl_indent and not following.startswith("|"):
            break
        body_lines.append(lines[k])
    body_clean = re.sub(r"\s+", " ", " ".join(body_lines).strip())
    return binders, ret_type, body_clean


def scan_module(mod_name: str, rel_from_lean_root: str, text: str) -> dict:
    errors: list[str] = []
    if "AI-written" not in text[:1500]:
        errors.append(f"{rel_from_lean_root}: missing AI-written provenance header")
    if not LIMITATION_RE.search(text[:4000]):
        errors.append(f"{rel_from_lean_root}: missing Rule 2 / limitation statement in header")
    if PATH_LEAK in text:
        errors.append(f"{rel_from_lean_root}: absolute user path literal leak")

    code = strip_comments_and_strings(text)
    bad = FORBIDDEN_CODE_RE.search(code)
    if bad:
        errors.append(f"{rel_from_lean_root}: forbidden token {bad.group(0)!r}")
    if HAVE_DISCARD_RE.search(code):
        errors.append(f"{rel_from_lean_root}: forbidden `have _ :=` discard")

    attr_stripped = re.sub(r"@\[[^\]]*\]|\battribute\s*\[[^\]]*\]", " ", code)
    for im in re.finditer(r"(?<![.\w'])instance\b", attr_stripped):
        tail = attr_stripped[im.end():].lstrip()
        tail = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", tail)
        iname = DECL_NAME_RE.match(tail)
        if iname is None or iname[0].startswith((".", ":=")):
            errors.append(f"{rel_from_lean_root}: unnamed instance declaration")

    allowed_imports = ALLOWED_IMPORTS[mod_name]
    header_imports: list[str] = []
    non_import_lines: list[str] = []
    scopes: list[tuple[str, str]] = []
    authored: dict[str, str] = {}
    theorem_count = 0
    def_count = 0
    type_count = 0

    lines = code.splitlines()
    for idx, line in enumerate(lines):
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith("import ") or " import " in f" {stripped}":
            im = IMPORT_RE.match(line)
            if im is None:
                errors.append(f"{rel_from_lean_root}:{idx + 1}: malformed import {stripped!r}")
            else:
                imp = im.group(1)
                header_imports.append(imp)
                if imp not in allowed_imports:
                    errors.append(f"{rel_from_lean_root}:{idx + 1}: disallowed import {imp!r}")
            continue
        non_import_lines.append(stripped)

        sc = SCOPE_OPEN_RE.match(line)
        if sc:
            scopes.append((sc[1], sc[2]))
            continue
        if MUTUAL_OPEN_RE.match(line):
            scopes.append(("mutual", ""))
            continue
        if SCOPE_END_RE.match(line):
            if not scopes:
                errors.append(f"{rel_from_lean_root}:{idx + 1}: unmatched `end`")
            else:
                scopes.pop()
            continue

        dm = DECL_HDR_RE.match(line)
        if not dm:
            continue
        modifiers, kind, rest = dm[1], dm[2], dm[3].strip()
        if re.search(r"\bprivate\b", modifiers):
            errors.append(f"{rel_from_lean_root}:{idx + 1}: forbidden private declaration")
        if kind == "instance":
            rest = re.sub(r"^\(priority\s*:=[^)]*\)\s*", "", rest)
        nm = DECL_NAME_RE.match(rest)
        if nm is None:
            errors.append(f"{rel_from_lean_root}:{idx + 1}: unnamed declaration")
            continue
        raw_token = nm[0]
        raw_name = raw_token.split(".{")[0].rstrip(".")
        if raw_name.startswith("_root_."):
            full = raw_name[len("_root_."):]
        else:
            prefix = ".".join(name for skind, name in scopes if skind == "namespace" and name)
            full = f"{prefix}.{raw_name}" if prefix else raw_name

        if full in authored:
            errors.append(f"{rel_from_lean_root}:{idx + 1}: duplicate declaration {full}")
        authored[full] = kind
        if kind in ("theorem", "lemma"):
            theorem_count += 1
        elif kind in ("def", "abbrev"):
            def_count += 1
        else:
            type_count += 1

        words = set(name_words(full))
        bad_mkt = sorted(words & MARKET_WORDS)
        if bad_mkt:
            errors.append(f"{rel_from_lean_root}:{idx + 1}: MARKET_WORDS in {full}: {bad_mkt}")
        bad_b8 = sorted(words & B8_RELIGIOUS_PHIL_WORDS)
        if bad_b8:
            errors.append(f"{rel_from_lean_root}:{idx + 1}: B8 isolation breach in {full}: {bad_b8}")

        short_name = full.rsplit(".", 1)[-1]
        if "firewall" in short_name.lower():
            errors.append(f"{rel_from_lean_root}:{idx + 1}: Gate 3c firewall name in {full}")
        if "not_entails" in short_name.lower() or "never_entails" in short_name.lower():
            errors.append(f"{rel_from_lean_root}:{idx + 1}: Gate 3c boilerplate name in {full}")

        if kind in ("theorem", "lemma"):
            binders, ret_type, body_clean = _parse_theorem_sig_and_body(lines, idx, raw_token)
            # Gate 2: unused `_name` premises
            forall_hdr, ret_tail = _split_forall(ret_type)
            all_underscores = [*binders, *_binder_names(forall_hdr)]
            if all_underscores:
                uses = ret_tail + " " + re.sub(r"\bfun\s+[^=>]+=>", " ", body_clean)
                for b in all_underscores:
                    if not re.search(r"(?<![\w.'!?])" + re.escape(b) + r"(?![\w.'!?])", uses):
                        errors.append(f"{rel_from_lean_root}:{idx + 1}: Gate 2 unused underscore premise {b} in {full}")
            # Gate 3b: n >= 4 pure tuple-conjunction theorems
            if ret_type.count("∧") >= 3:
                body = re.sub(r"^(?:by\s+)?(?:exact|refine)\s+", "", body_clean)
                body = _strip_outer_parens(body)
                if body.startswith("⟨") and body.endswith("⟩"):
                    body = ETA_RE.sub(lambda m: m[2] if m[1].split() == m[3].split() else m[0], body)
                    if not BODY_TACTIC_RE.search(body):
                        errors.append(f"{rel_from_lean_root}:{idx + 1}: Gate 3b pure tuple conjunction in {full}")

    if any(skind != "section" for skind, _ in scopes):
        errors.append(f"{rel_from_lean_root}: unclosed namespace/mutual scope {scopes}")

    if mod_name == ROOT_MODULE:
        if non_import_lines:
            errors.append(f"{rel_from_lean_root}: root barrel must be import-only")
        if set(header_imports) != set(SUBMODULES):
            errors.append(f"{rel_from_lean_root}: root barrel must import {list(SUBMODULES)}, got {header_imports}")
    elif not authored:
        errors.append(f"{rel_from_lean_root}: zero declarations scanned")

    return {
        "errors": errors,
        "header_imports": header_imports,
        "authored": authored,
        "theorem_count": theorem_count,
        "def_count": def_count,
        "type_count": type_count,
    }


def scan_package(pkg_dir: Path, check_python_files: bool = True) -> dict:
    errors: list[str] = []
    modules: dict[str, dict] = {}
    all_authored: dict[str, str] = {}
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0
    total_types = 0

    if check_python_files:
        for py_name in (
            "check_bipolar_open_tower_continuous.py",
            "test_bipolar_open_tower_continuous_tampers.py",
        ):
            py_path = pkg_dir / py_name
            if not py_path.is_file():
                continue
            py_text = py_path.read_text(encoding="utf-8")
            if PATH_LEAK in py_text:
                errors.append(f"{py_name}: absolute user path literal leak")
            tree = ast.parse(py_text, filename=py_name)
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            if bare_asserts:
                errors.append(f"{py_name}: bare assert at lines {bare_asserts}")

    for mod_name, rel_from_lean_root in MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        src_path = pkg_dir / rel_in_pkg
        if not src_path.is_file():
            errors.append(f"Missing source file: {rel_from_lean_root}")
            continue
        text = src_path.read_text(encoding="utf-8")
        scan = scan_module(mod_name, rel_from_lean_root, text)
        errors.extend(scan["errors"])
        digest = sha256_file(src_path)
        source_paths[mod_name] = rel_from_lean_root
        source_sha256[mod_name] = digest
        modules[mod_name] = {
            "file": rel_from_lean_root,
            "sha256": digest,
            "header_imports": scan["header_imports"],
            "authored": scan["authored"],
            "authored_theorem_count": scan["theorem_count"],
            "authored_def_count": scan["def_count"],
            "authored_type_count": scan["type_count"],
        }
        all_authored.update(scan["authored"])
        total_thms += scan["theorem_count"]
        total_defs += scan["def_count"]
        total_types += scan["type_count"]

    for req in REQUIRED_DECLARATIONS:
        if req not in all_authored:
            errors.append(f"Missing required declaration: {req}")

    return {
        "errors": errors,
        "modules": modules,
        "all_authored": all_authored,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "counts": {
            "modules": len(MODULES),
            "declarations": len(all_authored),
            "theorem": total_thms,
            "def": total_defs,
            "type": total_types,
        },
    }


def find_lean_binary() -> str:
    env_lean = os.environ.get("LEAN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    toolchain_bin = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if toolchain_bin.is_file():
        return str(toolchain_bin)
    elan = shutil.which("elan")
    if elan:
        res = subprocess.run([elan, "which", "lean"], capture_output=True, text=True, check=False)
        if res.returncode == 0 and res.stdout.strip():
            return res.stdout.strip()
    lean = shutil.which("lean")
    if lean:
        return lean
    raise RuntimeError("Could not locate Lean binary")


def find_lean_stdlib_dir(lean_bin: str) -> Path | None:
    bin_path = Path(lean_bin).resolve()
    cand = bin_path.parent.parent / "lib" / "lean"
    if cand.is_dir():
        return cand
    return None


def resolve_main_lean_dir() -> Path:
    """Resolve main checkout's `lean/` dir dynamically via `git rev-parse --git-common-dir`."""
    candidates: list[Path] = []
    res = subprocess.run(
        ["git", "-C", str(LEAN_ROOT), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode == 0 and res.stdout.strip():
        common = Path(res.stdout.strip())
        if not common.is_absolute():
            common = (LEAN_ROOT / common).resolve()
        repo_main = common.parent
        candidates.append(
            repo_main
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
        )
    candidates.append(LEAN_ROOT)
    for cand in candidates:
        if (cand / ".lake" / "build" / "lib" / "lean").is_dir():
            return cand
    raise RuntimeError("Could not locate precompiled .lake/build/lib/lean directory")


def build_lean_env(tmp_out: Path, main_lean: Path, lean_bin: str) -> dict[str, str]:
    main_lean_build_lib = main_lean / ".lake" / "build" / "lib" / "lean"
    pkg_oleans = sorted((main_lean / ".lake" / "packages").glob("*/.lake/build/lib/lean"))
    stdlib_dir = find_lean_stdlib_dir(lean_bin)

    parts: list[str] = [str(tmp_out), str(main_lean_build_lib)]
    for p in pkg_oleans:
        if p.is_dir():
            parts.append(str(p))
    if stdlib_dir is not None:
        parts.append(str(stdlib_dir))

    seen: set[str] = set()
    deduped: list[str] = []
    for p in parts:
        if p not in seen:
            seen.add(p)
            deduped.append(p)

    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(deduped)
    env["LEAN_NUM_THREADS"] = os.environ.get("LEAN_NUM_THREADS", "1")
    return env


def ensure_missing_operational_oleans(
    tmp_out: Path,
    main_lean: Path,
    lean_bin: str,
    env: dict[str, str],
) -> list[str]:
    """Ensure all OperationalSpace .oleans are visible in tmp_out and compile any missing ones."""
    main_op_dir = main_lean / ".lake" / "build" / "lib" / "lean" / "OperationalSpace"
    tmp_op_dir = tmp_out / "OperationalSpace"
    tmp_op_dir.mkdir(parents=True, exist_ok=True)
    if main_op_dir.is_dir():
        for entry in main_op_dir.iterdir():
            dst = tmp_op_dir / entry.name
            if not dst.exists():
                dst.symlink_to(entry)

    deps_cache = Path(tempfile.gettempdir()) / "bot2-opspace-deps-v1"
    deps_cache.mkdir(parents=True, exist_ok=True)
    extra_mods = (
        ("OperationalSpace.DPIAsDissipation", "operational-space/OperationalSpace/DPIAsDissipation.lean"),
        ("OperationalSpace.ContinuousDissipative", "operational-space/OperationalSpace/ContinuousDissipative.lean"),
    )
    errors: list[str] = []
    for mod_name, rel_src in extra_mods:
        rel_ol = Path(mod_name.replace(".", "/") + ".olean")
        out_ol = tmp_out / rel_ol
        if out_ol.is_file():
            continue
        src = LEAN_ROOT / rel_src
        if not src.is_file():
            src = main_lean / rel_src
        if not src.is_file():
            errors.append(f"Missing dependency source for {mod_name}: {rel_src}")
            break
        cached_ol = deps_cache / rel_ol
        if cached_ol.is_file() and cached_ol.stat().st_mtime >= src.stat().st_mtime:
            out_ol.symlink_to(cached_ol)
            continue
        out_ol.parent.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-o", str(out_ol), str(src)],
            cwd=str(LEAN_ROOT),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            errors.append(
                f"Prebuild dependency {mod_name} failed: {proc.stderr.strip() or proc.stdout.strip()}"
            )
            break
        cached_ol.parent.mkdir(parents=True, exist_ok=True)
        cached_ol.write_bytes(out_ol.read_bytes())
    return errors


def compile_and_audit(pkg_dir: Path, lean_bin: str | None = None, main_lean: Path | None = None) -> dict:
    scan = scan_package(pkg_dir, check_python_files=(pkg_dir == HERE))
    errors = list(scan["errors"])
    if errors:
        return {
            "errors": errors,
            "modules": scan["modules"],
            "source_paths": scan["source_paths"],
            "source_sha256": scan["source_sha256"],
            "counts": scan["counts"],
            "union_axioms": [],
        }

    lean_bin = lean_bin or find_lean_binary()
    main_lean = main_lean or resolve_main_lean_dir()

    module_records: dict[str, dict] = {}
    all_authored_list: list[tuple[str, str, str]] = []
    for mod_name, rel_from_lean_root in MODULES:
        m = scan["modules"][mod_name]
        module_records[mod_name] = {
            "file": m["file"],
            "sha256": m["sha256"],
            "header_imports": m["header_imports"],
            "authored": {},
            "authored_theorem_count": m["authored_theorem_count"],
            "authored_def_count": m["authored_def_count"],
            "authored_type_count": m["authored_type_count"],
            "union_axioms": [],
        }
        for decl_name, kind in m["authored"].items():
            all_authored_list.append((mod_name, decl_name, kind))

    union_axioms: set[str] = set()
    with tempfile.TemporaryDirectory(prefix="bot2_lean_build_") as tmp:
        tmp_out = Path(tmp)
        env = build_lean_env(tmp_out, main_lean, lean_bin)
        dep_errors = ensure_missing_operational_oleans(tmp_out, main_lean, lean_bin, env)
        errors.extend(dep_errors)

        if not errors:
            for mod_name, rel_from_lean_root in MODULES:
                rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
                src_path = pkg_dir / rel_in_pkg
                olean_out = tmp_out / (mod_name.replace(".", "/") + ".olean")
                olean_out.parent.mkdir(parents=True, exist_ok=True)
                proc = subprocess.run(
                    [lean_bin, "-DwarningAsError=true", "-o", str(olean_out), str(src_path)],
                    cwd=str(pkg_dir),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if proc.returncode != 0:
                    errors.append(
                        f"Lean compile failed for {mod_name}: {proc.stderr.strip() or proc.stdout.strip()}"
                    )
                    break

        if not errors and all_authored_list:
            audit_file = tmp_out / "_AxiomAudit.lean"
            audit_lines = [f"import {ROOT_MODULE}", ""]
            for _, decl_name, _ in all_authored_list:
                audit_lines.append(f"#print axioms {decl_name}")
            audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
            proc = subprocess.run(
                [lean_bin, "-DwarningAsError=false", str(audit_file)],
                cwd=str(pkg_dir),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0:
                errors.append(f"Axiom audit failed: {proc.stderr.strip() or proc.stdout.strip()}")
            else:
                parsed: dict[str, list[str]] = {}
                combined_out = proc.stdout + "\n" + proc.stderr
                for m in AXIOMS_OUT_RE.finditer(combined_out):
                    name = m.group(1)
                    if m.group(2) == "does not depend on any axioms":
                        parsed[name] = []
                    else:
                        axs = sorted(
                            a.strip()
                            for a in re.sub(r"\s+", " ", m.group(3)).split(",")
                            if a.strip()
                        )
                        parsed[name] = axs
                mod_axioms: dict[str, set[str]] = {m: set() for m, _ in MODULES}
                for mod_name, decl_name, kind in all_authored_list:
                    if decl_name not in parsed:
                        errors.append(f"Missing #print axioms entry for {decl_name}")
                        continue
                    axs = parsed[decl_name]
                    bad_axs = [a for a in axs if a not in STD3_AXIOMS]
                    if bad_axs:
                        errors.append(f"{decl_name} uses non-Std3 axioms {bad_axs}")
                    module_records[mod_name]["authored"][decl_name] = {
                        "axioms": axs,
                        "kind": kind,
                    }
                    mod_axioms[mod_name].update(axs)
                    union_axioms.update(axs)
                for mod_name, _ in MODULES:
                    module_records[mod_name]["union_axioms"] = sorted(mod_axioms[mod_name])

    return {
        "errors": errors,
        "modules": module_records,
        "source_paths": scan["source_paths"],
        "source_sha256": scan["source_sha256"],
        "counts": scan["counts"],
        "union_axioms": sorted(union_axioms),
    }


def verify_existing_receipt(receipt_path: Path, pkg_dir: Path) -> dict:
    if not receipt_path.is_file():
        raise ValueError(f"Missing receipt: {receipt_path}")
    data = json.loads(receipt_path.read_text(encoding="utf-8"))
    for key in ("status", "toolchain", "utc", "scope", "source_paths", "source_sha256", "counts", "modules", "allowed_axioms"):
        if key not in data:
            raise ValueError(f"Missing receipt key: {key}")
    if data["status"] != "passed":
        raise ValueError(f"Receipt status is not passed: {data['status']}")
    if data["toolchain"] != TOOLCHAIN:
        raise ValueError(f"Toolchain mismatch: {data['toolchain']}")
    if not set(data.get("allowed_axioms", [])) <= STD3_AXIOMS:
        raise ValueError(f"Disallowed axioms in receipt: {data.get('allowed_axioms')}")
    if not set(data.get("union_axioms", [])) <= STD3_AXIOMS:
        raise ValueError(f"Disallowed union_axioms in receipt: {data.get('union_axioms')}")
    scan = scan_package(pkg_dir, check_python_files=True)
    if scan["errors"]:
        raise ValueError(f"Static scan failed: {scan['errors']}")
    for mod_name, rel in MODULES:
        if data["source_paths"].get(mod_name) != rel:
            raise ValueError(f"source_paths mismatch for {mod_name}")
        if data["source_sha256"].get(mod_name) != scan["source_sha256"].get(mod_name):
            raise ValueError(f"source_sha256 mismatch for {mod_name}")
        mod_rec = data["modules"].get(mod_name, {})
        if mod_name == ROOT_MODULE:
            if len(mod_rec.get("authored", {})) != 0:
                raise ValueError("Root module must have 0 authored declarations")
        else:
            for decl_name in scan["modules"][mod_name]["authored"]:
                decl_rec = mod_rec.get("authored", {}).get(decl_name)
                if decl_rec is None:
                    raise ValueError(f"Missing authored declaration in receipt: {decl_name}")
                if not set(decl_rec.get("axioms", [])) <= STD3_AXIOMS:
                    raise ValueError(f"Disallowed axioms on {decl_name}: {decl_rec.get('axioms')}")
    return data


def run_tamper_suite(pkg_dir: Path, lean_bin: str, main_lean: Path) -> dict[str, str]:
    tamper_mod_path = pkg_dir / "test_bipolar_open_tower_continuous_tampers.py"
    if not tamper_mod_path.is_file():
        return {"tamper_suite_present": "failed: missing test_bipolar_open_tower_continuous_tampers.py"}
    spec = importlib.util.spec_from_file_location("bot2_tampers", tamper_mod_path)
    if spec is None or spec.loader is None:
        return {"tamper_suite_load": "failed"}
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.run_all_controls(pkg_dir=pkg_dir, lean_bin=lean_bin, main_lean=main_lean)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify BipolarOpenTowerContinuous (Row BOT2).")
    parser.add_argument("--scan-only", action="store_true", help="Static hygiene/Gate scan only (EXACT_LEAN=0).")
    parser.add_argument("--with-tampers", action="store_true", help="Run negative tamper controls after Lean audit.")
    parser.add_argument("--check-only", action="store_true", help="Validate existing receipt hashes without Lean.")
    args = parser.parse_args()

    if args.scan_only:
        scan = scan_package(HERE, check_python_files=True)
        if scan["errors"]:
            print(json.dumps({"mode": "scan-only", "status": "failed", "errors": scan["errors"]}, indent=2), file=sys.stderr)
            return 1
        print(json.dumps({
            "mode": "scan-only",
            "status": "scan_passed",
            "package": PACKAGE,
            "row": "BOT2",
            "counts": scan["counts"],
            "required_declarations": len(REQUIRED_DECLARATIONS),
            "python_optimize": not __debug__,
        }, indent=2))
        return 0

    if args.check_only:
        try:
            data = verify_existing_receipt(RECEIPT_FILE, HERE)
        except ValueError as exc:
            print(json.dumps({"mode": "check-only", "status": "failed", "error": str(exc)}, indent=2), file=sys.stderr)
            return 1
        receipt_sha = sha256_file(RECEIPT_FILE)
        print(json.dumps({
            "mode": "check-only",
            "status": data["status"],
            "package": data["package"],
            "counts": data["counts"],
            "union_axioms": data.get("union_axioms", []),
            "tampers_checked": data.get("tampers_checked", False),
            "receipt_sha256": receipt_sha,
            "python_optimize": not __debug__,
        }, indent=2))
        return 0

    lean_bin = find_lean_binary()
    main_lean = resolve_main_lean_dir()
    audit = compile_and_audit(HERE, lean_bin=lean_bin, main_lean=main_lean)
    if audit["errors"]:
        print(json.dumps({"status": "failed", "errors": audit["errors"]}, indent=2), file=sys.stderr)
        return 1

    tests_map: dict[str, str] = {"std3_axiom_audit": "passed", "compile_warning_as_error": "passed"}
    tampers_checked = False
    if args.with_tampers:
        tampers_checked = True
        tamper_results = run_tamper_suite(HERE, lean_bin=lean_bin, main_lean=main_lean)
        tests_map.update(tamper_results)
        bad = {k: v for k, v in tamper_results.items() if v != "passed"}
        if bad:
            print(json.dumps({"status": "failed", "tamper_failures": bad}, indent=2), file=sys.stderr)
            return 1

    checker_hashes = {
        "check_bipolar_open_tower_continuous.py": sha256_file(HERE / "check_bipolar_open_tower_continuous.py"),
    }
    tamper_script = HERE / "test_bipolar_open_tower_continuous_tampers.py"
    if tamper_script.is_file():
        checker_hashes["test_bipolar_open_tower_continuous_tampers.py"] = sha256_file(tamper_script)

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "row": "BOT2",
        "layer": "L1-L3-constructive",
        "status": "passed",
        "toolchain": TOOLCHAIN,
        "allowed_axioms": sorted(STD3_AXIOMS),
        "union_axioms": audit["union_axioms"],
        "scope": SCOPE,
        "tampers_checked": tampers_checked,
        "counts": audit["counts"],
        "modules": audit["modules"],
        "source_paths": audit["source_paths"],
        "source_sha256": audit["source_sha256"],
        "checker_files": checker_hashes,
        "tests": tests_map,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
    }
    RECEIPT_FILE.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    receipt_sha = sha256_file(RECEIPT_FILE)
    print(json.dumps({
        "status": "passed",
        "counts": audit["counts"],
        "union_axioms": audit["union_axioms"],
        "tampers_checked": tampers_checked,
        "tests": tests_map,
        "receipt": str(RECEIPT_FILE.relative_to(LEAN_ROOT)),
        "receipt_sha256": receipt_sha,
        "python_optimize": not __debug__,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
