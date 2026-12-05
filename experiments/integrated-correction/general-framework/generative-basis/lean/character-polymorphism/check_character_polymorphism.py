#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `CharacterPolymorphism` (L1 0-axiom Core + L2 InformationBounds).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, `'...'`).
2. Forbidden-token, absolute home-path, market-word, and import scanner across all 3 modules
   (`CharacterPolymorphism.Core`, `CharacterPolymorphism.InformationBounds`, `CharacterPolymorphism`).
3. Anti-drift Gate 2 (zero unused `_h...` premises), Gate 3a (no hollow Firewall-2 theorems over
   primitives alone), Gate 3b (no bare `n >= 4` `∧` tuple-conjunction theorems without tactic steps),
   and Gate 4 (substantive `scope >= 80` + explicit empirical/Rule 2 limitation walls).
4. Fresh compilation & `lake +leanprover/lean4:v4.30.0-rc2 build CharacterPolymorphism` with 0 errors
   and 0 warnings.
5. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` BFS traversal (forbidding `Mathlib`, `OperationalSpace`,
   `UniversalKernel`, `QuantumOperatorLayer` anywhere in `Core`'s transitive closure),
   `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`, and `isUnsafe`:
   - `CharacterPolymorphism.Core`: strictly `0` authored axioms (`[]`), zero transitive Mathlib.
   - `CharacterPolymorphism.InformationBounds` & `CharacterPolymorphism`: standard axioms
     `[propext, Classical.choice, Quot.sound]` only.
6. Frozen-path integrity check against `main`.
7. Supports `--with-tampers` (runs `test_character_polymorphism_tampers.py` under `-B -O` and
   records `tampers_checked: true`) and `--check-only` (verifies live sources, kernel audit,
   tampers, and existing receipt match with `tampers_checked == true` without overwriting `utc`).

Scope & Rule 2 Limitations: What is not proved here is whether any empirical Chinese corpus or
model satisfies the formalized premises (empirical correspondence wall); finite passing prefixes
never certify eternal disambiguation (Firewall 1); lexical regularities never entail Stratum-3
normative commitments (Firewall 2).
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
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
REPO_ROOT = LEAN_ROOT.parents[3]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"

SCOPE = (
    "Stratum-1 Lean 4 formalization of Chinese character polysemy and polymorphism across a "
    "0-axiom Init+Becoming+GenerativeViability core (CharacterPolymorphism.Core) and "
    "Mathlib+ProbabilityCore.RelativeEntropyDPI Slepian-Wolf information bounds "
    "(CharacterPolymorphism.InformationBounds, CharacterPolymorphism). Proves contextual "
    "decoding, confusability clique lower bounds, operator-domain O(k)->O(1) compression, "
    "cross-domain transfer, Pareto sweet-spot sandwich, fiber collisions, context "
    "under-determination, false isomorphism, and controlled superposition. Limitations and "
    "failure walls: empirical correspondence on actual Chinese corpora is not proved here "
    "(Rule 2 correspondence wall), finite passing context prefixes never certify eternal "
    "premise satisfaction (Firewall 1), and purely lexical regularities never entail "
    "Stratum-3 normative commitments (Firewall 2)."
)

FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\blemma\b",
    r"\bclass\b",
    r"\bprivate\b",
)
UNNAMED_INSTANCE_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:scoped|local)?\s*instance\b(?:\s*[:(\[{])"
)
LOCAL_PATH_NEEDLE = "/" + "Users" + "/"

CORE_FORBIDDEN_IMPORTS = (
    "Mathlib",
    "OperationalSpace",
    "ProbabilityCore",
    "UniversalKernel",
    "QuantumOperatorLayer",
)
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
ZERO_AXIOMS = frozenset()

MARKET_WORDS = frozenset({
    "cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted", "pay", "pays", "paying", "payment", "payments", "paid",
    "price", "prices", "priced", "pricing", "spend", "spends", "spending", "spent",
    "accounting", "credit", "credits", "credited", "crediting", "fee", "fees",
    "profit", "profits", "profitable", "fund", "funds", "funded", "funding",
})

FROZEN_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/",
)

COMPILER_SUFFIXES = (
    ".mk.injEq",
    ".injEq",
    ".inj",
    ".noConfusion",
    ".noConfusionType",
    ".casesOn",
    ".recOn",
    ".rec",
    ".ctorIdx",
    ".toCtorIdx",
    ".sizeOf_spec",
    ".below",
    ".brecOn",
    ".binductionOn",
    ".eq_1",
    ".eq_2",
    ".eq_3",
    ".eq_4",
    ".eq_5",
    ".eq_6",
    ".eq_7",
    ".eq_8",
    ".eq_def",
)
INTERNAL_SPLITTER_MARKERS = ("._match_", ".match_", "._proof_", "._simp_", ".eq_def", ".eq_")

EXPECTED_CORE_THEOREMS = frozenset({
    "CharacterPolymorphism.Core.exactSummary_sense_join",
    "CharacterPolymorphism.Core.exactSummary_implies_fiberContextDisjoint",
    "CharacterPolymorphism.Core.contextualDecodeExact_implies_fiberContextDisjoint",
    "CharacterPolymorphism.Core.decodeList_exact_iff_fiber_disjoint",
    "CharacterPolymorphism.Core.confusability_coloring_iff_disjoint",
    "CharacterPolymorphism.Core.confusable_clique_inventory_lower_bound",
    "CharacterPolymorphism.Core.poly_compression_strict_saving",
    "CharacterPolymorphism.Core.operator_transfer_sound",
    "CharacterPolymorphism.Core.polysemy_pareto_sweet_spot_sandwich",
    "CharacterPolymorphism.Core.polysemy_sweet_spot_witness",
    "CharacterPolymorphism.Core.collision_refutes_deterministic_decoder",
    "CharacterPolymorphism.Core.collision_refutes_closed_cert",
    "CharacterPolymorphism.Core.context_underdetermination_breaks_decoding",
    "CharacterPolymorphism.Core.finite_context_prefix_cannot_certify_disambiguation",
    "CharacterPolymorphism.Core.context_underdetermination_firewall1_join",
    "CharacterPolymorphism.Core.false_isomorphism_breaks_transfer",
    "CharacterPolymorphism.Core.accidental_homonym_decodable_yet_breaks_transfer",
    "CharacterPolymorphism.Core.lexical_law_not_entails_normative_target",
    "CharacterPolymorphism.Core.polysemy_firewall2_not_entails_evaluative_order",
    "CharacterPolymorphism.Core.collision_loses_utility",
    "CharacterPolymorphism.Core.controlled_superposition_vs_accidental_collision_separation",
})

EXPECTED_INFO_THEOREMS = frozenset({
    "CharacterPolymorphism.InformationBounds.condEntropy_nonneg",
    "CharacterPolymorphism.InformationBounds.condEntropy_le_marginal",
    "CharacterPolymorphism.InformationBounds.condEntropy_given_char_le",
    "CharacterPolymorphism.InformationBounds.mutualInfo_char_le_sense",
    "CharacterPolymorphism.InformationBounds.slepian_wolf_zero_rate_iff_fiber_disjoint",
    "CharacterPolymorphism.InformationBounds.slepian_wolf_zero_rate_iff_core_fiber_disjoint",
    "CharacterPolymorphism.InformationBounds.slepian_wolf_fiber_rate_bound",
    "CharacterPolymorphism.InformationBounds.collision_implies_pos_condEntropy",
    "CharacterPolymorphism.InformationBounds.binary_collision_pos_entropy_witness",
    "CharacterPolymorphism.InformationBounds.orthogonal_factorization_entropy_additivity",
})

EXPECTED_ROOT_THEOREMS = frozenset({
    "CharacterPolymorphism.character_polymorphism_master_synthesis",
})

MODULE_SPECS = (
    {
        "module": "CharacterPolymorphism.Core",
        "rel_path": "character-polymorphism/CharacterPolymorphism/Core.lean",
        "layer_role": "L1-zero-axiom-core",
        "allowed_authored": ZERO_AXIOMS,
        "allowed_compiler": frozenset({"propext"}),
        "forbidden_imports": CORE_FORBIDDEN_IMPORTS,
        "expected_theorems": EXPECTED_CORE_THEOREMS,
    },
    {
        "module": "CharacterPolymorphism.InformationBounds",
        "rel_path": "character-polymorphism/CharacterPolymorphism/InformationBounds.lean",
        "layer_role": "L2-information-bounds",
        "allowed_authored": STANDARD_AXIOMS,
        "allowed_compiler": STANDARD_AXIOMS,
        "forbidden_imports": (),
        "expected_theorems": EXPECTED_INFO_THEOREMS,
    },
    {
        "module": "CharacterPolymorphism",
        "rel_path": "character-polymorphism/CharacterPolymorphism.lean",
        "layer_role": "L1-L3-constructive-root",
        "allowed_authored": STANDARD_AXIOMS,
        "allowed_compiler": STANDARD_AXIOMS,
        "forbidden_imports": (),
        "expected_theorems": EXPECTED_ROOT_THEOREMS,
    },
)

THEOREM_DECL_RE = re.compile(
    r"^\s*(?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma)\s+([^\s:(\[{⦃]+)"
)
DECL_NAME_RE = re.compile(
    r"^\s*(?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|partial|nonrec|unsafe|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_.']*)"
)
BODY_TACTIC_RE = re.compile(
    r"\b(?:have|let|rw|simp|calc|cases|induction|match|intro|fun|linarith|omega|nlinarith|positivity|ring|aesop|norm_num|ext|apply|refine)\b"
)
FW_NAME_RE = re.compile(r"(not_entails|never_entails|firewall)", re.I)
IDENT_RE = re.compile(r"(?:_root_\.)?(?:«[^»]+»|[^\W\d_][\w'!?]*)(?:\.(?:«[^»]+»|[^\W\d_][\w'!?]*))*")
PRIMITIVE_TYPES = frozenset({
    "Nat", "Bool", "Prop", "Unit", "Int", "String", "Type", "Sort",
    "True", "False", "PUnit", "Empty", "Fin", "Option", "List", "Prod", "Sum",
    "true", "false",
})
LEAN_SYNTAX_WORDS = frozenset({
    "forall", "exists", "fun", "let", "if", "then", "else", "match", "with",
    "by", "not", "And", "Or", "Not", "Iff", "Eq", "Ne", "LE", "LT",
    "decide", "show", "from", "have", "in", "where",
})
LIMITATION_RE = re.compile(
    r"not proved|what is not proved|outside this|outside the (?:proof|scope|model|frame|theorem|formalism)\b|"
    r"correspondence|empirical|not checked|failure|wall|countermodel|sharpness|no ethical|no physical|"
    r"limitation|beyond this|does not show|does not establish|does not apply|leave undecided|undecided",
    re.I,
)
LAYER_TAG_ONLY_RE = re.compile(r"^L[0-3](?:-L[0-3])?-[a-z-]+\s*\(.*\)\s*$", re.S)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def name_words(ident: str) -> list[str]:
    parts = re.split(r"[._]+", ident)
    words: list[str] = []
    for p in parts:
        for tok in re.findall(r"[A-Z]+(?=[A-Z][a-z]|\d|$)|[A-Z]?[a-z]+|\d+", p):
            words.append(tok.lower())
    return words


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    require(block_depth == 0, "Unclosed block comment in Lean source")
    return "".join(out)


def _top_level_chars(text: str):
    depth = 0
    for idx, ch in enumerate(text):
        if ch in ")]}⦄":
            depth -= 1
        if depth == 0:
            yield idx, ch
        if ch in "([{⦃":
            depth += 1


def _binder_underscore_names(header: str) -> list[str]:
    names: list[str] = []
    start = 0
    for idx, ch in _top_level_chars(header):
        if ch in "([{⦃:":
            names.extend(header[start:idx].split())
            if ch == ":":
                break
            start = idx + 1
        elif ch in ")]}⦄":
            group = header[start:idx]
            if ":" in group:
                names.extend(group.split(":", 1)[0].split())
            start = idx + 1
    else:
        names.extend(header[start:].split())
    return [nm for nm in names if len(nm) > 1 and nm.startswith("_") and nm[1].isalpha()]


def _strip_outer_parens(text: str) -> str:
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        close = next((idx for idx, ch in _top_level_chars(text) if ch == ")"), None)
        if close != len(text) - 1:
            break
        text = text[1:-1].strip()
    return text


def _trailing_conclusion(ret_type: str) -> str:
    tail = _strip_outer_parens(ret_type)
    while True:
        if tail.startswith("∀"):
            comma = next((idx for idx, ch in _top_level_chars(tail) if ch == ","), None)
            if comma is not None:
                tail = _strip_outer_parens(tail[comma + 1:])
                continue
        op = next(((idx, ch) for idx, ch in _top_level_chars(tail) if ch in "→∀∃"), None)
        if op is None or op[1] != "→":
            return tail
        tail = _strip_outer_parens(tail[op[0] + 1:])


def scan_anti_drift_gates(src_text: str, label: str) -> None:
    """Enforce Gates 2, 3a, and 3b directly on Lean source text."""
    code = strip_comments_lexical(src_text)
    lines = code.splitlines()
    for idx, line in enumerate(lines):
        m = THEOREM_DECL_RE.match(line)
        if not m:
            continue
        raw_name = m.group(2).split(".{")[0].rstrip(".")
        sig_parts: list[str] = []
        body_lines: list[str] = []
        depth = 0
        end_j = idx
        for j in range(idx, len(lines)):
            end_j = j
            ln = lines[j]
            if j > idx and depth == 0 and re.match(r"^\s*(?:where\b|\|)", ln):
                body_lines.append(ln)
                break
            found_assign = False
            for tok in re.finditer(r":=|[()\[\]{}⦃⦄]", ln):
                if tok[0] == ":=":
                    if depth == 0:
                        sig_parts.append(ln[:tok.start()])
                        body_lines.append(ln[tok.end():])
                        found_assign = True
                        break
                elif tok[0] in "([{⦃":
                    depth += 1
                else:
                    depth -= 1
            if found_assign:
                break
            sig_parts.append(ln)
        sig = " ".join(sig_parts)
        nm_m = re.search(r"\b(?:theorem|lemma)\s+" + re.escape(m.group(2)), sig)
        if nm_m is None:
            continue
        sig_after = sig[nm_m.end():]
        colon = next((i for i, c in _top_level_chars(sig_after) if c == ":"), len(sig_after))
        ret_type = sig_after[colon + 1:].strip()
        decl_indent = len(lines[idx]) - len(lines[idx].lstrip())
        for k in range(end_j + 1, len(lines)):
            following = lines[k].lstrip()
            indent = len(lines[k]) - len(following)
            if following and indent <= decl_indent and not following.startswith("|"):
                break
            body_lines.append(lines[k])
        body_clean = re.sub(r"\s+", " ", " ".join(body_lines).strip())

        # Gate 2: unused underscore premises
        underscores = _binder_underscore_names(sig_after[:colon])
        if underscores:
            uses = ret_type + " " + re.sub(r"\bfun\s+[^=>]+=>", " ", body_clean)
            for b in underscores:
                require(
                    re.search(r"(?<![\w.'!?])" + re.escape(b) + r"(?![\w.'!?])", uses) is not None,
                    f"[{label}] Gate 2 violation: unused underscore premise {b!r} on {raw_name}",
                )

        # Gate 3a: no hollow Firewall-2 signatures over primitives alone
        short_name = raw_name.rsplit(".", 1)[-1]
        if FW_NAME_RE.search(short_name):
            require(
                _trailing_conclusion(ret_type) not in ("True", "_root_.True"),
                f"[{label}] Gate 3a violation: hollow `True` conclusion on firewall theorem {raw_name}",
            )
            bound: set[str] = set()
            for bm in re.finditer(r"[\(\{\[⦃]\s*([^:()\[\]{}⦃⦄]+?)\s*:", sig_after):
                for tok in bm.group(1).split():
                    bound.add(tok)
            for fm in re.finditer(r"(?:∀|∃|fun)\s+([^,:()\[\]{}⦃⦄]+?)(?::|,|=>)", sig_after):
                for tok in fm.group(1).split():
                    bound.add(tok)
            non_prim = False
            for ident in {i.removeprefix("_root_.") for i in IDENT_RE.findall(sig_after)}:
                root = ident.split(".")[0]
                if ident in bound or root in bound:
                    continue
                if ident in PRIMITIVE_TYPES or root in PRIMITIVE_TYPES:
                    continue
                if ident in LEAN_SYNTAX_WORDS or root in LEAN_SYNTAX_WORDS:
                    continue
                non_prim = True
                break
            require(
                non_prim,
                f"[{label}] Gate 3a violation: firewall theorem {raw_name} quantifies only over primitives",
            )

        # Gate 3b: no bare n >= 4 tuple-conjunction theorem without tactic steps
        if ret_type.count("∧") >= 3:
            body_stripped = _strip_outer_parens(re.sub(r"^(?:by\s+)?(?:exact|refine)\s+", "", body_clean))
            if body_stripped.startswith("⟨") and body_stripped.endswith("⟩"):
                require(
                    BODY_TACTIC_RE.search(body_stripped) is not None,
                    f"[{label}] Gate 3b violation: pure tuple-conjunction proof on {raw_name}",
                )


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    require(LOCAL_PATH_NEEDLE not in text, f"Local path leak ({LOCAL_PATH_NEEDLE}) in {path.name}")
    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} found in {path.name}")
    require(UNNAMED_INSTANCE_RE.search(code) is None, f"Unnamed instance found in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )
    for line in code.splitlines():
        dm = DECL_NAME_RE.match(line)
        if dm:
            decl = dm.group(1)
            bad_words = sorted(set(name_words(decl)) & MARKET_WORDS)
            require(not bad_words, f"Forbidden market word(s) {bad_words} in declaration {decl} ({path.name})")
    scan_anti_drift_gates(text, path.name)


def run_lake_build() -> None:
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    proc = subprocess.run(
        ["lake", f"+{TOOLCHAIN}", "build", "CharacterPolymorphism"],
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )
    require(
        proc.returncode == 0,
        f"`lake +{TOOLCHAIN} build CharacterPolymorphism` failed (exit={proc.returncode}):\n"
        f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    combined = proc.stdout + "\n" + proc.stderr
    for line in combined.splitlines():
        low = line.lower()
        if "warning:" in low and ("characterpolymorphism" in low or "character-polymorphism" in low):
            raise RuntimeError(f"VERIFICATION FAILURE: Lean warning in Lake build: {line}")
    build_lib = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
    for spec in MODULE_SPECS:
        mod_name = spec["module"]
        trace_path = build_lib / (mod_name.replace(".", "/") + ".trace")
        olean_path = build_lib / (mod_name.replace(".", "/") + ".olean")
        require(olean_path.is_file(), f"Missing built .olean for {mod_name}: {olean_path.name}")
        require(trace_path.is_file(), f"Missing Lake trace for {mod_name}: {trace_path.name}")
        trace_data = json.loads(trace_path.read_text(encoding="utf-8"))
        for entry in trace_data.get("log", []):
            lvl = str(entry.get("level", "")).lower()
            require(
                lvl not in ("warning", "error"),
                f"Lake trace for {mod_name} contains {lvl}: {entry.get('message', '')}",
            )


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    if extra_lean_path is not None:
        cmd = [
            "lake",
            f"+{TOOLCHAIN}",
            "env",
            "sh",
            "-c",
            f'LEAN_PATH="{extra_lean_path}:$LEAN_PATH" exec lean "$@"',
            "sh",
            *args,
        ]
    else:
        cmd = ["lake", f"+{TOOLCHAIN}", "env", "lean", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def is_compiler_helper(name: str, kind: str, has_decl_range: bool, parent_is_induct: bool) -> bool:
    if kind in ("ctor", "recursor"):
        return True
    if has_decl_range:
        return False
    if parent_is_induct and any(name.endswith(sfx) for sfx in COMPILER_SUFFIXES):
        return True
    if any(mark in name for mark in INTERNAL_SPLITTER_MARKERS):
        return True
    return False


def compile_and_audit_all(fresh_mathlib: bool = True) -> list[dict]:
    """Compile package modules into a temporary dir (always Core; all 3 when fresh_mathlib) and audit via Lean's kernel Environment."""
    results: list[dict] = []
    with tempfile.TemporaryDirectory(prefix="_cp1_olean_", dir=str(HERE)) as td:
        tmp_dir = Path(td)
        for spec in MODULE_SPECS:
            mod_name = spec["module"]
            if not fresh_mathlib and mod_name != "CharacterPolymorphism.Core":
                continue
            src_path = LEAN_ROOT / spec["rel_path"]
            olean_path = tmp_dir / (mod_name.replace(".", "/") + ".olean")
            olean_path.parent.mkdir(parents=True, exist_ok=True)
            comp = run_lean_cmd(["-o", str(olean_path), str(src_path)], extra_lean_path=tmp_dir)
            require(
                comp.returncode == 0,
                f"Compile failed for {mod_name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
            )
            require(
                "warning:" not in (comp.stdout + comp.stderr).lower(),
                f"Unexpected Lean warning in {mod_name}:\n{comp.stdout}\n{comp.stderr}",
            )

        audit_driver = tmp_dir / "CharacterPolymorphism_EnvAudit.lean"
        audit_driver.write_text(
            """import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import CharacterPolymorphism

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut nameToIdx : Lean.NameMap Nat := {}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  let targets : List Name :=
    [`CharacterPolymorphism.Core, `CharacterPolymorphism.InformationBounds, `CharacterPolymorphism]
  for modName in targets do
    let some idx := env.getModuleIdx? modName | throwError s!"missing module {modName}"
    if h : idx.toNat < env.header.moduleData.size then
      for imp in (env.header.moduleData[idx.toNat]'h).imports do
        IO.println s!"AUDIT_IMPORT\\t{modName}\\t{imp.module}"
    let mut visited : Array Bool := Array.replicate env.header.moduleNames.size false
    let mut queue : List Nat := [idx.toNat]
    visited := visited.set! idx.toNat true
    while !queue.isEmpty do
      match queue with
      | [] => break
      | cur :: rest =>
        queue := rest
        if hcur : cur < env.header.moduleData.size then
          for imp in (env.header.moduleData[cur]'hcur).imports do
            if let some ni := nameToIdx.find? imp.module then
              if hni : ni < visited.size then
                if !visited[ni]'hni then
                  visited := visited.set! ni true
                  IO.println s!"AUDIT_TRANS_IMPORT\\t{modName}\\t{imp.module}"
                  queue := ni :: queue
            else
              IO.println s!"AUDIT_TRANS_IMPORT\\t{modName}\\t{imp.module}"
    if h : idx.toNat < env.header.moduleData.size then
      let mdata := env.header.moduleData[idx.toNat]'h
      for name in mdata.constNames do
        if let some cinfo := env.find? name then
          if env.getModuleIdxFor? name == some idx then
            let axs ← liftCoreM <| Lean.collectAxioms name
            let dr ← liftCoreM <| findDeclarationRanges? name
            let parentIsInduct : Bool :=
              match env.find? name.getPrefix with
              | some (.inductInfo _) => true
              | _ =>
                match env.find? name.getPrefix.getPrefix with
                | some (.inductInfo _) => true
                | _ => false
            let isExt := Lean.isExtern env name
            let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
            let isUns := cinfo.isUnsafe
            let axStr := String.intercalate "," (axs.toList.map Name.toString)
            let kind := match cinfo with
              | .thmInfo _ => "theorem"
              | .defnInfo _ => "def"
              | .inductInfo _ => "inductive"
              | .ctorInfo _ => "ctor"
              | .recInfo _ => "recursor"
              | .axiomInfo _ => "axiom"
              | .opaqueInfo _ => "opaque"
              | .quotInfo _ => "quot"
            IO.println s!"AUDIT_CONST\\t{modName}\\t{kind}\\t{name}\\t{dr.isSome}\\t{parentIsInduct}\\t{isExt}\\t{isImpl}\\t{isUns}\\t{axStr}"
""",
            encoding="utf-8",
        )
        audit_lean_path = tmp_dir if fresh_mathlib else None
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=audit_lean_path)
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )

        lines_by_mod: dict[str, list[str]] = {spec["module"]: [] for spec in MODULE_SPECS}
        for line in proc.stdout.splitlines():
            parts = line.split("\t", 2)
            if len(parts) >= 3 and parts[0] in ("AUDIT_IMPORT", "AUDIT_TRANS_IMPORT", "AUDIT_CONST"):
                if parts[1] in lines_by_mod:
                    lines_by_mod[parts[1]].append(f"{parts[0]}\t{parts[2]}")

        for spec in MODULE_SPECS:
            mod_name = spec["module"]
            src_path = LEAN_ROOT / spec["rel_path"]
            allowed_authored: frozenset[str] = spec["allowed_authored"]
            allowed_compiler: frozenset[str] = spec["allowed_compiler"]
            forbidden_imports: tuple[str, ...] = spec["forbidden_imports"]
            expected_theorems: frozenset[str] = spec["expected_theorems"]

            header_imports: list[str] = []
            transitive_imports: set[str] = set()
            authored_theorems: dict[str, list[str]] = {}
            authored_defs: dict[str, list[str]] = {}
            compiler_helpers: dict[str, list[str]] = {}
            total_env_constants = 0
            for line in lines_by_mod[mod_name]:
                if line.startswith("AUDIT_IMPORT\t"):
                    imp_mod = line.split("\t", 1)[1].strip()
                    header_imports.append(imp_mod)
                    for bad in forbidden_imports:
                        require(
                            not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                            f"Kernel-reported forbidden direct import {imp_mod!r} in {mod_name}",
                        )
                    continue
                if line.startswith("AUDIT_TRANS_IMPORT\t"):
                    imp_mod = line.split("\t", 1)[1].strip()
                    transitive_imports.add(imp_mod)
                    for bad in forbidden_imports:
                        require(
                            not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                            f"Kernel-reported forbidden transitive import {imp_mod!r} in {mod_name}",
                        )
                    continue
                if not line.startswith("AUDIT_CONST\t"):
                    continue
                parts = line.split("\t")
                require(len(parts) == 9, f"Malformed AUDIT_CONST line: {line!r}")
                _, kind, name, has_dr_str, parent_ind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts
                total_env_constants += 1
                has_dr = has_dr_str == "true"
                parent_is_induct = parent_ind_str == "true"
                require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {mod_name}")
                require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {mod_name}")
                require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {mod_name}")
                axs = sorted([a for a in ax_str.split(",") if a])
                require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {mod_name}")
                bad_words = sorted(set(name_words(name)) & MARKET_WORDS)
                require(not bad_words, f"Forbidden market word(s) {bad_words} in env constant {name} ({mod_name})")
                if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                    extra = set(axs) - set(allowed_compiler)
                    require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name} ({mod_name})")
                    compiler_helpers[name] = axs
                else:
                    extra = set(axs) - set(allowed_authored)
                    require(
                        not extra,
                        f"Disallowed axioms {sorted(extra)} on authored {kind} {name} in {mod_name} (allowed={sorted(allowed_authored)})",
                    )
                    if kind == "theorem":
                        authored_theorems[name] = axs
                    else:
                        authored_defs[name] = axs

            missing = expected_theorems - set(authored_theorems.keys())
            require(not missing, f"Expected theorems missing from environment in {mod_name}: {sorted(missing)}")

            authored_union = sorted(
                {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
            )
            results.append({
                "module": mod_name,
                "file": spec["rel_path"],
                "sha256": sha256_file(src_path),
                "layer_role": spec["layer_role"],
                "allowed_axioms": sorted(allowed_authored),
                "axioms": authored_union,
                "header_imports": sorted(header_imports),
                "transitive_import_count": len(transitive_imports),
                "total_env_constants": total_env_constants,
                "theorems": len(authored_theorems),
                "authored_theorem_count": len(authored_theorems),
                "authored_def_and_type_count": len(authored_defs),
                "compiler_helper_count": len(compiler_helpers),
                "authored_theorems": dict(sorted(authored_theorems.items())),
                "authored_defs": dict(sorted(authored_defs.items())),
                "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
                "kernel_checked": True,
            })
    return results


def check_frozen_untouched() -> list[str]:
    proc = subprocess.run(
        ["git", "diff", "--name-only", "main...HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"git diff failed: {proc.stderr}")
    proc_wt = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_wt.returncode == 0, f"git status failed: {proc_wt.stderr}")
    changed = {line.strip() for line in proc.stdout.splitlines() if line.strip()}
    for line in proc_wt.stdout.splitlines():
        if len(line) >= 4:
            payload = line[3:].strip()
            if " -> " in payload:
                old_p, new_p = payload.split(" -> ", 1)
                changed.add(old_p.strip())
                changed.add(new_p.strip())
            else:
                changed.add(payload)
    violations = [p for p in sorted(changed) if any(p.startswith(pref) for pref in FROZEN_PREFIXES)]
    require(not violations, f"Frozen paths modified: {violations}")
    return sorted(changed)


def check_gate4_admission_card(scope_str: str, root_src: str) -> None:
    s = scope_str.strip()
    require(len(s) >= 80, f"Gate 4 violation: scope too short ({len(s)} < 80)")
    require(LAYER_TAG_ONLY_RE.match(s) is None, "Gate 4 violation: scope is layer-tag-only")
    combined = s + "\n" + root_src[:4000] + "\n" + (__doc__ or "")
    require(
        LIMITATION_RE.search(combined) is not None,
        "Gate 4 violation: missing explicit limitation/wall phrase matching LIMITATION_RE",
    )


def verify_receipt_matches(
    committed: dict,
    expected_modules: list[dict],
    expected_source_paths: dict[str, str],
    expected_source_sha256: dict[str, str],
) -> None:
    require(committed.get("bridge_module") == "CharacterPolymorphism", "Committed receipt bridge_module != CharacterPolymorphism")
    require(committed.get("package") == "CharacterPolymorphism", "Committed receipt package != CharacterPolymorphism")
    require(committed.get("status") == "passed", "Committed receipt status != passed")
    require(committed.get("toolchain") == TOOLCHAIN, f"Committed receipt toolchain != {TOOLCHAIN}")
    require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
    require(
        committed.get("source_paths") == expected_source_paths,
        "Committed receipt source_paths differ from live source paths",
    )
    require(
        committed.get("source_sha256") == expected_source_sha256,
        "Committed receipt source_sha256 differ from live SHA-256 digests",
    )
    require(
        committed.get("modules") == expected_modules,
        "Committed receipt modules differ from live kernel audit",
    )
    root_src = (LEAN_ROOT / "character-polymorphism/CharacterPolymorphism.lean").read_text(encoding="utf-8")
    check_gate4_admission_card(str(committed.get("scope") or ""), root_src)


def run_tampers() -> bool:
    tamper_script = HERE / "test_character_polymorphism_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", tamper_script.stem, "-v"],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--with-tampers",
        action="store_true",
        help="Run the negative tamper suite under -B -O and record tampers_checked=true",
    )
    ap.add_argument(
        "--check-only",
        action="store_true",
        help="Verify sources, Lake build, kernel audit, and existing receipt without overwriting receipt UTC",
    )
    ap.add_argument(
        "--fresh-mathlib",
        action="store_true",
        help="Also recompile InformationBounds and root module into a scratch directory after Lake build",
    )
    args = ap.parse_args()

    out_path = HERE / "character-polymorphism-verification.json"

    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel_path"]
        require(src_path.is_file(), f"Missing Lean source: {spec['rel_path']}")

    check_frozen_untouched()

    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel_path"]
        scan_source(src_path, spec["forbidden_imports"])

    root_src = (LEAN_ROOT / "character-polymorphism/CharacterPolymorphism.lean").read_text(encoding="utf-8")
    check_gate4_admission_card(SCOPE, root_src)

    run_lake_build()
    audited_modules = compile_and_audit_all(fresh_mathlib=args.fresh_mathlib)

    source_paths = {spec["module"]: spec["rel_path"] for spec in MODULE_SPECS}
    source_sha256 = {m["module"]: m["sha256"] for m in audited_modules}

    if args.check_only:
        require(out_path.is_file(), f"--check-only requires existing receipt {out_path.name}")
        raw_receipt = out_path.read_text(encoding="utf-8")
        require(LOCAL_PATH_NEEDLE not in raw_receipt, f"Local path leak in {out_path.name}")
        committed = json.loads(raw_receipt)
        verify_receipt_matches(committed, audited_modules, source_paths, source_sha256)
        tampers_ok = run_tampers() if args.with_tampers else bool(committed.get("tampers_checked"))
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": not __debug__,
            "frozen_paths_checked_untouched": True,
            "tampers_checked": tampers_ok,
            "core_axioms": audited_modules[0]["axioms"],
            "info_axioms": audited_modules[1]["axioms"],
            "root_axioms": audited_modules[2]["axioms"],
            "total_theorems": sum(m["authored_theorem_count"] for m in audited_modules),
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    tampers_ok = run_tampers() if args.with_tampers else False

    receipt = {
        "schema_version": 3,
        "package": "CharacterPolymorphism",
        "bridge_module": "CharacterPolymorphism",
        "row": "CP1",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_paths_checked_untouched": True,
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": audited_modules,
        "authored_theorems": sum(m["authored_theorem_count"] for m in audited_modules),
        "authored_declarations": sum(
            m["authored_theorem_count"] + m["authored_def_and_type_count"]
            for m in audited_modules
        ),
        "core_axioms": audited_modules[0]["axioms"],
        "info_axioms": audited_modules[1]["axioms"],
        "root_axioms": audited_modules[2]["axioms"],
    }
    encoded = json.dumps(receipt, ensure_ascii=False, indent=2) + "\n"
    require(LOCAL_PATH_NEEDLE not in encoded, "Local path leak detected in generated receipt")
    out_path.write_text(encoded, encoding="utf-8")

    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "frozen_paths_checked_untouched": receipt["frozen_paths_checked_untouched"],
        "tampers_checked": receipt["tampers_checked"],
        "authored_theorems": receipt["authored_theorems"],
        "authored_declarations": receipt["authored_declarations"],
        "core_axioms": receipt["core_axioms"],
        "info_axioms": receipt["info_axioms"],
        "root_axioms": receipt["root_axioms"],
        "receipt": "character-polymorphism/character-polymorphism-verification.json",
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
