#!/usr/bin/env python3
"""Static architecture, import-rank, naming, core-purity, and THEWAY.md firewall checker for formal/.

Pure Python 3 standard library only, safe under `python3 -B -O` (zero bare `assert` statements).
Exits 0 on a clean tree, 1 with `file:line: <diagnostic>` lines on any violation.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import os
import re
import subprocess
import sys
import tomllib
from itertools import zip_longest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from lean_source import DAO_TARGET_PREFIXES, import_lines, scrub_lean_comments_and_strings  # noqa: E402

WAVE_SEGMENT_RE = re.compile(
    r"(Frontier|Deep|Grand|Unification|Tier|Item\d|CFP\d|Closure|Remaining|V2)"
)
README_BANNED_WAVE_RE = re.compile(
    r"\b(?:TRG1|AF[1-5]|V1P[1-3]|RTP[1-8]|DAO[1-3]|K(?:1[0-2]|[1-9]))\b|619/139"
)
SESSION_PREFIX_RE = re.compile(r"^[a-z]{2,5}\d*_")
CORE_BASE_FORBIDDEN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
)
CORE_EXTENDED_FORBIDDEN_TOKENS = (
    "implemented_by",
    "extern",
    "partial",
    "opaque",
    "ofReduceBool",
    "trustCompiler",
)
CORE_FORBIDDEN_TOKENS = CORE_BASE_FORBIDDEN_TOKENS + CORE_EXTENDED_FORBIDDEN_TOKENS
CORE_BASE_FORBIDDEN_RE = re.compile(r"\b(" + "|".join(CORE_BASE_FORBIDDEN_TOKENS) + r")\b")
CORE_FORBIDDEN_RE = re.compile(r"\b(" + "|".join(CORE_FORBIDDEN_TOKENS) + r")\b")
CORE_REPR_RE = re.compile(r"\bderiving\b[^\n]*\bRepr\b")

THEWAY_LEAN_LINK_RE = re.compile(r"\.lean\b", re.IGNORECASE)
THEWAY_IDENT_RE = re.compile(r"\b(?:Becoming|Dao)\.")
THEWAY_FENCE_RE = re.compile(r"```\s*lean\b", re.IGNORECASE)
THEWAY_AXIOM_RE = re.compile(r"#print\s+axioms|\bcollectAxioms\b")
STATUS_HEADER_RE = re.compile(r"STATUS\s+\d{4}-\d{2}-\d{2}:\s*(RETRACTED|NARROWED)\b")


def scan_status_header(raw_text: str) -> str | None:
    """Return 'retracted' or 'narrowed' if the first 30 lines carry a STATUS header."""
    head = "\n".join(raw_text.splitlines()[:30])
    match = STATUS_HEADER_RE.search(head)
    return match.group(1).lower() if match else None

DECL_KEYWORDS = frozenset({
    "def",
    "theorem",
    "lemma",
    "abbrev",
    "structure",
    "inductive",
    "class",
    "opaque",
    "axiom",
    "constant",
})
ALLOWED_TOP_PREFIXES = frozenset({"Init", "Lean", "Dao", "Mathlib"})

ANALYSIS_FORBIDDEN_DOMAIN_TERMS = frozenset({
    "ml",
    "nn",
    "llm",
    "sgd",
    "adam",
    "adamw",
    "lora",
    "rlhf",
    "rlvr",
    "dpo",
    "transformer",
    "attention",
    "neural",
    "cognitive",
    "grokking",
    "deception",
    "bribery",
    "agent",
    "alignment",
    "safety",
    "harm",
    "welfare",
    "care",
    "cliff",
    "trust",
})
ANALYSIS_ALLOWED_EXACT_IDENTS = frozenset({
    "memSelfGenIffPpe",
    "winningBeliefIffSafePolicy",
    "NNReal",
    "toNNReal",
    "ofNNReal",
})
WORD_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
CAMEL_SUBTOKEN_RE = re.compile(r"[A-Z]+(?=[A-Z][a-z]|\d|$)|[A-Z]?[a-z]+|\d+")
_UNDERSCORE_PRIME_SPLIT_RE = re.compile(r"[_']+")
_DECL_SCAN_RE = re.compile(
    r"«[^»\n]*»"
    r"|def(?![A-Za-z0-9_'])"
    r"|theorem(?![A-Za-z0-9_'])"
    r"|lemma(?![A-Za-z0-9_'])"
    r"|abbrev(?![A-Za-z0-9_'])"
    r"|structure(?![A-Za-z0-9_'])"
    r"|inductive(?![A-Za-z0-9_'])"
    r"|class(?![A-Za-z0-9_'])"
    r"|opaque(?![A-Za-z0-9_'])"
    r"|axiom(?![A-Za-z0-9_'])"
    r"|constant(?![A-Za-z0-9_'])"
    r"|instance(?![A-Za-z0-9_'])"
)


def _fast_import_lines(scrubbed: str) -> dict[int, list[str]]:
    """Exact equivalent to `import_lines(scrubbed)` that avoids scanning past the last `import`."""
    last = scrubbed.rfind("import")
    if last == -1:
        return {}
    if "«" in scrubbed:
        return import_lines(scrubbed)
    n = len(scrubbed)
    pos = last + 6
    while pos < n and scrubbed[pos].isspace():
        pos += 1
    if scrubbed[pos:pos + 3] == "all" and (
        pos + 3 == n or scrubbed[pos + 3].isspace()
    ):
        pos += 3
        while pos < n and scrubbed[pos].isspace():
            pos += 1
    # Consume one dotted module name (no guillemets present).
    while pos < n and not scrubbed[pos].isspace():
        pos += 1
    return import_lines(scrubbed[:pos])


def split_ident_subtokens(ident: str) -> list[str]:
    """Split a Lean identifier on underscores/primes and camelCase boundaries."""
    if ident in ANALYSIS_ALLOWED_EXACT_IDENTS:
        return []
    subtokens: list[str] = []
    for part in _UNDERSCORE_PRIME_SPLIT_RE.split(ident):
        if not part:
            continue
        for seg in CAMEL_SUBTOKEN_RE.findall(part):
            subtokens.append(seg.lower())
    return subtokens


@lru_cache(maxsize=None)
def _first_forbidden_analysis_term(ident: str) -> str | None:
    for subtok in split_ident_subtokens(ident):
        if subtok in ANALYSIS_FORBIDDEN_DOMAIN_TERMS:
            return subtok
    return None


def strip_lean_attributes(scrubbed: str) -> str:
    """Replace `@[...]` attribute blocks (with nested brackets) by spaces, preserving newlines."""
    start = scrubbed.find("@[")
    if start == -1:
        return scrubbed
    out: list[str] = []
    n = len(scrubbed)
    pos = 0
    while start != -1:
        out.append(scrubbed[pos:start])
        i = start + 2
        attr_depth = 1
        while i < n and attr_depth > 0:
            ch = scrubbed[i]
            if ch == "[":
                attr_depth += 1
            elif ch == "]":
                attr_depth -= 1
            i += 1
        block = scrubbed[start:i]
        if "\n" in block:
            out.append("\n".join(" " * len(part) for part in block.split("\n")))
        else:
            out.append(" " * len(block))
        pos = i
        start = scrubbed.find("@[", pos)
    if pos < n:
        out.append(scrubbed[pos:])
    return "".join(out)


def _read_next_word_token(text: str, pos: int, n: int) -> tuple[str, int, int] | None:
    """Skip whitespace from `pos`; if next token is WORD, return `(val, start, end)`."""
    while pos < n and text[pos].isspace():
        pos += 1
    if pos >= n:
        return None
    ch = text[pos]
    if ch == "«":
        end = text.find("»", pos + 1)
        if end != -1 and "\n" not in text[pos + 1:end]:
            return text[pos + 1:end], pos, end + 1
        return None
    if ch.isalpha() or ch == "_":
        j = pos + 1
        while j < n and (text[j].isalnum() or text[j] in ("_", "'")):
            j += 1
        return text[pos:j], pos, j
    return None


def scan_declarations(scrubbed: str) -> list[tuple[int, str]]:
    """Return `(line_no, decl_name)` for declarations in comment/string-scrubbed Lean source."""
    text = strip_lean_attributes(scrubbed)
    n = len(text)
    decls: list[tuple[int, str]] = []
    search_pos = 0
    line_pos = 0
    line_no = 1

    def line_at(idx: int) -> int:
        nonlocal line_pos, line_no
        if idx > line_pos:
            line_no += text.count("\n", line_pos, idx)
            line_pos = idx
        return line_no

    while search_pos < n:
        m = _DECL_SCAN_RE.search(text, search_pos)
        if m is None:
            break
        start, end = m.start(), m.end()
        raw = m.group(0)
        if raw.startswith("«"):
            val = raw[1:-1]
            if val not in DECL_KEYWORDS and val != "instance":
                search_pos = end
                continue
        else:
            val = raw
            # Check right boundary for non-ASCII alphanumeric continuations (ASCII checked by regex)
            if end < n and (text[end].isalnum() or text[end] in ("_", "'")):
                search_pos = end
                continue
            # Check left boundary: start begins a fresh WORD iff no preceding contiguous
            # word-continuation run contains an alpha or '_' character.
            if start > 0 and (text[start - 1].isalnum() or text[start - 1] in ("_", "'")):
                k = start - 1
                in_word = False
                while k >= 0 and (text[k].isalnum() or text[k] in ("_", "'")):
                    if text[k].isalpha() or text[k] == "_":
                        in_word = True
                        break
                    k -= 1
                if in_word:
                    search_pos = end
                    continue

        # Previous non-whitespace token must not be DOT
        p = start - 1
        while p >= 0 and text[p].isspace():
            p -= 1
        if p >= 0 and text[p] == ".":
            search_pos = end
            continue

        nxt = _read_next_word_token(text, end, n)
        if nxt is None:
            search_pos = end
            continue
        nxt_val, nxt_start, cur = nxt
        if val == "instance" and nxt_val in ("where", "by"):
            search_pos = end
            continue

        parts = [nxt_val]
        while True:
            dot_pos = cur
            while dot_pos < n and text[dot_pos].isspace():
                dot_pos += 1
            if dot_pos >= n or text[dot_pos] != ".":
                break
            after_dot = _read_next_word_token(text, dot_pos + 1, n)
            if after_dot is None:
                break
            parts.append(after_dot[0])
            cur = after_dot[2]

        decls.append((line_at(nxt_start), ".".join(parts)))
        search_pos = cur

    return decls


def module_name_from_path(formal_dir: Path, lean_file: Path) -> str:
    rel = lean_file.relative_to(formal_dir).with_suffix("")
    return ".".join(rel.parts)


def match_prefix(mod_name: str, prefixes: list[str]) -> str | None:
    best: str | None = None
    for p in prefixes:
        if mod_name == p or mod_name.startswith(p + "."):
            if best is None or len(p) > len(best):
                best = p
    return best


def check_theway(repo_root: Path, errors: list[str]) -> None:
    theway = repo_root / "THEWAY.md"
    if not theway.exists():
        errors.append("THEWAY.md:1: missing repository THEWAY.md")
        return

    lines = theway.read_text(encoding="utf-8", errors="replace").splitlines()
    for lineno, line in enumerate(lines, start=1):
        if THEWAY_LEAN_LINK_RE.search(line):
            errors.append(f"THEWAY.md:{lineno}: forbidden '.lean' reference in THEWAY.md")
        if THEWAY_IDENT_RE.search(line):
            errors.append(f"THEWAY.md:{lineno}: forbidden 'Becoming.'/'Dao.' identifier in THEWAY.md")
        if THEWAY_FENCE_RE.search(line):
            errors.append(f"THEWAY.md:{lineno}: forbidden '```lean' code block in THEWAY.md")
        if THEWAY_AXIOM_RE.search(line):
            errors.append(f"THEWAY.md:{lineno}: forbidden axiom command reference in THEWAY.md")


def check_readme(formal_dir: Path, phase: int, errors: list[str]) -> None:
    if phase < 3:
        return
    readme = formal_dir / "README.md"
    if not readme.exists():
        errors.append("formal/README.md:1: missing formal/README.md required when phase >= 3")
        return

    lines = readme.read_text(encoding="utf-8", errors="replace").splitlines()
    for lineno, line in enumerate(lines, start=1):
        for match in README_BANNED_WAVE_RE.finditer(line):
            errors.append(
                f"formal/README.md:{lineno}: banned wave code '{match.group(0)}' in README"
            )


def find_module_cycle(adj: dict[str, list[tuple[str, str, int]]]) -> tuple[list[str], str, int] | None:
    state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done
    stack: list[str] = []

    def dfs(node: str) -> tuple[list[str], str, int] | None:
        state[node] = 1
        stack.append(node)
        for nxt, rel_path, lineno in sorted(adj.get(node, ()), key=lambda item: item[0]):
            nxt_state = state.get(nxt, 0)
            if nxt_state == 1:
                idx = stack.index(nxt)
                return stack[idx:] + [nxt], rel_path, lineno
            if nxt_state == 0 and nxt in adj:
                found = dfs(nxt)
                if found is not None:
                    return found
        stack.pop()
        state[node] = 2
        return None

    for mod in sorted(adj):
        if state.get(mod, 0) == 0:
            found = dfs(mod)
            if found is not None:
                return found
    return None


def find_core_cycle(core_adj: dict[str, list[tuple[str, str, int]]]) -> tuple[list[str], str, int] | None:
    return find_module_cycle(core_adj)


BARREL_BY_RANK = dict(enumerate(DAO_TARGET_PREFIXES))


def render_policy_spec(layers: dict) -> str:
    """Render the body between the POLICY_SPEC markers, in layers.toml order."""
    def names(values: list[str], field: str) -> list[str]:
        # Only interpolate plain dotted names into Lean strings and name literals.
        if not isinstance(values, list) or any(
            not isinstance(v, str) or not re.fullmatch(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*", v)
            for v in values
        ):
            raise ValueError(f"expected a list of Lean names in {field}")
        if len(set(values)) != len(values):
            raise ValueError(f"duplicate name in {field}")
        return values

    def array(field: str, rows: list[str]) -> str:
        body = ",\n".join("    " + row for row in rows)
        return f"  {field} := #[\n{body}\n  ]" if rows else f"  {field} := #[]"

    if "policy" not in layers:
        raise ValueError("missing [policy] table")
    policy = layers["policy"]
    if not isinstance(policy, dict):
        raise ValueError("expected a [policy] table")
    if not isinstance(policy.get("prefix_tiers", {}), dict):
        raise ValueError("expected a [policy.prefix_tiers] table")
    if not isinstance(policy.get("require_explicit_spine", False), bool):
        raise ValueError("expected a boolean require_explicit_spine in [policy]")
    lines = ["private def policy : PolicySpec := {"]
    for lean_key, toml_key in (
        ("zeroAxiomPrefixes", "zero_axiom_prefixes"),
        ("excludeZeroAxiom", "exclude_zero_axiom"),
        ("quarantinedModules", "quarantined_modules"),
    ):
        values = names(policy.get(toml_key, []), toml_key)
        lines.append(array(lean_key, [f'"{v}"' for v in values]))

    contracts = layers.get("declaration_contracts", [])
    if not isinstance(contracts, list) or not all(isinstance(c, dict) for c in contracts):
        raise ValueError("expected [[declaration_contracts]] tables")
    if any("name" not in c for c in contracts):
        raise ValueError("missing name in [[declaration_contracts]]")
    names([c["name"] for c in contracts], "declaration_contracts")
    rows = []
    for contract in contracts:
        name = contract["name"]
        axioms = names(contract.get("max_axioms", []), f"{name}.max_axioms")
        quoted = ", ".join("``" + ax for ax in axioms)
        rows.append(f"{{ name := `{name}, maxAxioms := #[{quoted}] }}")
    lines.append(array("declarationContracts", rows))
    return "\n".join([*lines, "}", "", "run_cmd Dao.Test.Audit.audit policy"]) + "\n"


def invokes_audit(code: str) -> bool:
    """Check the driver after scrubbing comments and strings."""
    return re.search(r"^run_cmd\s+Dao\.Test\.Audit\.audit\s+policy\s*$", code, re.M) is not None


def check_policy_spec(
    axioms_path: Path,
    expected: str,
    errors: list[str],
    *,
    preloaded: tuple[str, str] | None = None,
) -> None:
    path = "formal/Dao/Test/Axioms.lean"
    if preloaded is not None:
        text, active = preloaded
    else:
        if not axioms_path.is_file():
            errors.append(f"{path}:1: missing Axioms.lean")
            return
        text = axioms_path.read_text(encoding="utf-8", errors="replace")
        active = scrub_lean_comments_and_strings(text)
    lines = text.split("\n")
    begin = [i for i, line in enumerate(lines) if re.match(r"\s*-- BEGIN POLICY_SPEC\b", line)]
    end = [i for i, line in enumerate(lines) if re.match(r"\s*-- END POLICY_SPEC\b", line)]
    if len(begin) != 1 or len(end) != 1 or begin[0] >= end[0]:
        errors.append(f"{path}:1: missing or ambiguous BEGIN/END POLICY_SPEC block")
        return

    start = begin[0] + 1
    # An exact copy inside an enclosing block comment or string is still inert.
    if active.split("\n")[start] != expected.split("\n", 1)[0]:
        errors.append(f"{path}:{start + 1}: expected active PolicySpec definition")
        return
    if not invokes_audit(active):
        errors.append(f"{path}:{end[0] + 1}: missing audit invocation on policy")
    field = "PolicySpec"
    pairs = zip_longest(expected.splitlines(), lines[start:end[0]])
    for lineno, (want, got) in enumerate(pairs, start=start + 1):
        if want and want.endswith((" := #[", " := #[]")):
            field = "PolicySpec." + want.split()[0]
        if want != got:
            errors.append(
                f"{path}:{lineno}: {field} drifts from layers.toml "
                "(run check_architecture.py --print-policy for the expected block)"
            )
            return


def _glob_matches_mod(glob: str, mod_name: str) -> bool:
    if glob.endswith(".+"):
        pref = glob[:-2]
        return mod_name.startswith(pref + ".")
    return glob == mod_name


def check_parity_and_barrels(
    formal_dir: Path,
    layers: dict,
    all_adj: dict[str, list[tuple[str, str, int]]],
    disk_rank_mods: dict[str, str],
    rank_zero: set[str],
    errors: list[str],
) -> None:
    policy = layers.get("policy", {})
    zero_prefixes = set(policy.get("zero_axiom_prefixes", []))
    exclude_zero = set(policy.get("exclude_zero_axiom", []))
    quarantined = set(policy.get("quarantined_modules", []))
    if policy.get("zero_axiom_modules"):
        errors.append(
            "formal/layers.toml:1: transitional 'zero_axiom_modules' must be empty/removed "
            "(all zero-axiom modules live under zero_axiom_prefixes)"
        )
    if policy.get("legacy_inj_eq_exempt"):
        errors.append(
            "formal/layers.toml:1: 'legacy_inj_eq_exempt' must be empty/removed "
            "(zero-exemption .injEq closure complete)"
        )
    zero_modules = set(policy.get("zero_axiom_modules", []))
    optional_targets = set(policy.get("optional_targets", []))

    # Quarantine namespace isolation guards (anti-regression):
    # 1) Every module in quarantined_modules must live under Dao.Alignment.Quarantined.*
    # 2) Every .lean file under formal/Dao/Alignment/Quarantined/ must be in quarantined_modules
    quar_prefix = "Dao.Alignment.Quarantined."
    for q in sorted(quarantined):
        if not q.startswith(quar_prefix):
            errors.append(
                f"formal/layers.toml:1: quarantined_modules entry '{q}' must start with "
                f"'{quar_prefix}' (flat quarantine outside Quarantined/ is forbidden)"
            )
    for m, rel_path in sorted(disk_rank_mods.items()):
        if m.startswith(quar_prefix) and m not in quarantined:
            errors.append(
                f"{rel_path}:1: module '{m}' under formal/Dao/Alignment/Quarantined/ "
                "must be listed in formal/layers.toml [policy].quarantined_modules"
            )

    # Parity check 2: formal/layers.toml <-> formal/core-isolated/lakefile.toml
    core_iso_path = formal_dir / "core-isolated" / "lakefile.toml"
    if not core_iso_path.is_file():
        errors.append("formal/core-isolated/lakefile.toml:1: missing core-isolated lakefile.toml")
    else:
        with core_iso_path.open("rb") as f:
            core_iso = tomllib.load(f)
        libs = {lib["name"]: lib for lib in core_iso.get("lean_lib", [])}
        zero_lib = libs.get("DaoZeroAxiomDomains")
        if zero_lib is None:
            errors.append(
                "formal/core-isolated/lakefile.toml:1: missing lean_lib 'DaoZeroAxiomDomains'"
            )
        else:
            iso_roots = set(zero_lib.get("roots", []))
            iso_globs = list(zero_lib.get("globs", []))
            iso_theory_manual = [
                x for x in (*iso_globs, *iso_roots)
                if x.startswith("Dao.Alignment.Theory.") and x != "Dao.Alignment.Theory.+"
            ]
            if len(iso_theory_manual) > 5:
                errors.append(
                    f"formal/core-isolated/lakefile.toml:1: manual enumeration of {len(iso_theory_manual)} "
                    "Dao.Alignment.Theory.<Module> entries is forbidden (use 'Dao.Alignment.Theory.+' glob)"
                )
            if "Dao.Alignment.Theory" in zero_prefixes and "Dao.Alignment.Theory.+" not in iso_globs:
                errors.append(
                    "formal/core-isolated/lakefile.toml:1: DaoZeroAxiomDomains.globs must include "
                    "'Dao.Alignment.Theory.+' glob"
                )
            expected_zero_domain_mods = {
                m for m in disk_rank_mods
                if not (m == "Dao.Core" or m.startswith("Dao.Core."))
                and m not in exclude_zero
                and m not in quarantined
                and match_prefix(m, list(zero_prefixes)) is not None
            }
            expected_zero_domain_mods |= zero_modules
            published = sorted(
                q for q in quarantined
                if q in iso_roots or any(_glob_matches_mod(g, q) for g in iso_globs)
            )
            if published:
                errors.append(
                    f"formal/core-isolated/lakefile.toml:1: DaoZeroAxiomDomains publishes "
                    f"quarantined modules: {published}"
                )
            if iso_globs:
                uncovered = sorted(
                    m for m in expected_zero_domain_mods
                    if not any(_glob_matches_mod(g, m) for g in iso_globs)
                )
                if uncovered:
                    errors.append(
                        f"formal/core-isolated/lakefile.toml:1: DaoZeroAxiomDomains globs miss "
                        f"zero-axiom modules: {uncovered}"
                    )
            elif iso_roots != expected_zero_domain_mods:
                only_iso = sorted(iso_roots - expected_zero_domain_mods)
                only_toml = sorted(expected_zero_domain_mods - iso_roots)
                errors.append(
                    "formal/core-isolated/lakefile.toml:1: DaoZeroAxiomDomains.roots drifts from "
                    f"layers.toml (only_in_core_isolated={only_iso}, only_in_layers={only_toml})"
                )

    # Parity check 2b: formal/lean-toolchain <-> formal/core-isolated/lean-toolchain
    main_tc_path = formal_dir / "lean-toolchain"
    iso_tc_path = formal_dir / "core-isolated" / "lean-toolchain"
    if not main_tc_path.is_file():
        errors.append("formal/lean-toolchain:1: missing formal/lean-toolchain")
    if not iso_tc_path.is_file():
        errors.append(
            "formal/core-isolated/lean-toolchain:1: missing formal/core-isolated/lean-toolchain "
            "(must match formal/lean-toolchain)"
        )
    if main_tc_path.is_file() and iso_tc_path.is_file():
        main_tc = main_tc_path.read_text(encoding="utf-8").strip()
        iso_tc = iso_tc_path.read_text(encoding="utf-8").strip()
        if not main_tc:
            errors.append("formal/lean-toolchain:1: empty formal/lean-toolchain")
        elif main_tc != iso_tc:
            errors.append(
                f"formal/core-isolated/lean-toolchain:1: toolchain mismatch "
                f"({iso_tc!r} != formal/lean-toolchain {main_tc!r})"
            )

    # Parity check 3: formal/layers.toml <-> formal/lakefile.toml quarantine isolation & glob guards
    lakefile_path = formal_dir / "lakefile.toml"
    if not lakefile_path.is_file():
        errors.append("formal/lakefile.toml:1: missing lakefile.toml")
    else:
        with lakefile_path.open("rb") as f:
            lake = tomllib.load(f)
        libs = {lib["name"]: lib for lib in lake.get("lean_lib", [])}
        quar_lib = libs.get("DaoQuarantined")
        quar_roots = set(quar_lib.get("roots", [])) if quar_lib else set()
        quar_globs = list(quar_lib.get("globs", [])) if quar_lib else []
        if quarantined:
            if quar_lib is None:
                errors.append("formal/lakefile.toml:1: missing lean_lib 'DaoQuarantined'")
            else:
                if "Dao.Alignment.Quarantined.+" not in quar_globs:
                    errors.append(
                        "formal/lakefile.toml:1: DaoQuarantined.globs must include "
                        "'Dao.Alignment.Quarantined.+' glob"
                    )
                quar_matched = {
                    m for m in disk_rank_mods
                    if m in quar_roots or any(_glob_matches_mod(g, m) for g in quar_globs)
                }
                if quar_matched != quarantined:
                    errors.append(
                        f"formal/lakefile.toml:1: DaoQuarantined matches {sorted(quar_matched)} "
                        f"!= layers.toml quarantined_modules={sorted(quarantined)}"
                    )
        if "DaoQuarantined" in lake.get("defaultTargets", []):
            errors.append("formal/lakefile.toml:1: DaoQuarantined must be excluded from defaultTargets")
        align_lib = libs.get("DaoAlignment")
        if align_lib is not None:
            align_globs = list(align_lib.get("globs", []))
            align_roots = list(align_lib.get("roots", []))
            align_theory_manual = [
                x for x in (*align_globs, *align_roots)
                if x.startswith("Dao.Alignment.Theory.") and x != "Dao.Alignment.Theory.+"
            ]
            if len(align_theory_manual) > 5:
                errors.append(
                    f"formal/lakefile.toml:1: manual enumeration of {len(align_theory_manual)} "
                    "Dao.Alignment.Theory.<Module> entries is forbidden (use 'Dao.Alignment.Theory.+' glob)"
                )
            has_theory_mods = any(m.startswith("Dao.Alignment.Theory.") for m in disk_rank_mods)
            if has_theory_mods and "Dao.Alignment.Theory.+" not in align_globs:
                errors.append(
                    "formal/lakefile.toml:1: DaoAlignment.globs must include "
                    "'Dao.Alignment.Theory.+' glob"
                )
            for q in sorted(quarantined):
                if any(_glob_matches_mod(g, q) for g in align_globs):
                    errors.append(
                        f"formal/lakefile.toml:1: DaoAlignment.globs captures quarantined module '{q}'"
                    )

    # Disk-to-barrel lock & Axioms.lean coverage check
    def reachable_from(start: str) -> set[str]:
        seen: set[str] = set()
        stack = [start]
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            for nxt, _, _ in all_adj.get(cur, ()):
                if nxt not in seen:
                    stack.append(nxt)
        return seen

    barrel_reach: dict[str, set[str]] = {
        b: reachable_from(b) for b in BARREL_BY_RANK.values()
    }

    # Both smaller Core entry points have exact Dao import closures. The full
    # rank barrel remains subject to the disk-to-barrel check below.
    kernel, spine, meta = "Dao.Core.Kernel", "Dao.Core.Spine", "Dao.Core.Meta"
    tiers = policy.get("prefix_tiers", {})
    tier_prefixes = list(tiers)
    if policy.get("require_explicit_spine", False):
        for mod, rel_path in sorted(disk_rank_mods.items()):
            matched = match_prefix(mod, tier_prefixes)
            tier = tiers.get(matched) if matched is not None else None
            if tier not in ("spine", "extension", "quarantined"):
                errors.append(
                    f"{rel_path}:1: module '{mod}' has unclassified or invalid prefix_tiers entry "
                    f"{tier!r} in formal/layers.toml"
                )
            elif tier == "spine" and tiers.get(mod) != "spine":
                errors.append(
                    f"{rel_path}:1: module '{mod}' inherited 'spine' from prefix '{matched}'; "
                    "add an explicit exact-module 'spine' entry or classify it as 'extension' "
                    "in formal/layers.toml [policy.prefix_tiers]"
                )
        for key, val in sorted(tiers.items()):
            if val == "spine" and key not in disk_rank_mods:
                errors.append(
                    f"formal/layers.toml:1: exact 'spine' entry '{key}' in [policy.prefix_tiers] "
                    "does not match an existing rank module on disk"
                )
    kernel_modules = {mod for mod in disk_rank_mods if mod.startswith(kernel + ".")} | {kernel}
    spine_modules = {meta}
    for mod in sorted(rank_zero - {BARREL_BY_RANK[0]}):
        tier = tiers.get(match_prefix(mod, tier_prefixes))
        if tier == "spine":
            spine_modules.add(mod)
        elif mod == spine or mod in kernel_modules:
            errors.append(f"formal/layers.toml:1: prefix_tiers must classify '{mod}' as 'spine'")
        elif tier not in ("extension", "quarantined"):
            errors.append(f"formal/layers.toml:1: invalid prefix_tiers classification {tier!r} for '{mod}'")

    for required in (kernel, spine, meta):
        if required not in rank_zero:
            errors.append(f"formal/layers.toml:1: missing required Core module '{required}' in rank 0")
    for barrel, expected in ((kernel, kernel_modules | {meta}), (spine, spine_modules)):
        if barrel not in rank_zero:
            continue
        actual = reachable_from(barrel)
        for missing in sorted(expected - actual):
            errors.append(f"{disk_rank_mods[barrel]}:1: barrel '{barrel}' does not reach '{missing}'")
        # Point to the edge that crosses the boundary, even deep in the DAG.
        for src in sorted(actual & expected):
            for dep, path, line in all_adj.get(src, ()):
                if dep not in expected:
                    errors.append(f"{path}:{line}: '{src}' imports '{dep}' outside barrel '{barrel}'")

    axioms_imports = {imp for imp, _, _ in all_adj.get("Dao.Test.Axioms", ())}
    all_barrel_reach: set[str] = set().union(*barrel_reach.values())

    for q in sorted(quarantined):
        if q in all_barrel_reach:
            errors.append(
                f"formal/layers.toml:1: quarantined module '{q}' must not be reachable from any rank barrel"
            )
        if q not in axioms_imports:
            errors.append(
                f"formal/Dao/Test/Axioms.lean:1: quarantined module '{q}' must be imported by Axioms.lean"
            )

    for b in sorted(BARREL_BY_RANK.values()):
        if b not in axioms_imports:
            errors.append(
                f"formal/Dao/Test/Axioms.lean:1: rank barrel '{b}' must be imported by Axioms.lean"
            )

    for mod_name, rel_path in sorted(disk_rank_mods.items()):
        if mod_name in BARREL_BY_RANK.values():
            continue
        if mod_name in quarantined:
            continue
        if mod_name in optional_targets:
            if mod_name not in axioms_imports:
                errors.append(
                    f"{rel_path}:1: optional_target '{mod_name}' must be imported by Axioms.lean"
                )
            continue
        rank_prefix = ".".join(mod_name.split(".")[:2])
        if rank_prefix in barrel_reach and mod_name not in barrel_reach[rank_prefix]:
            errors.append(
                f"{rel_path}:1: disk-to-barrel lock failed: '{mod_name}' is not transitively "
                f"imported by barrel '{rank_prefix}'"
            )


def check_analysis_connectivity(
    layers: dict,
    all_adj: dict[str, list[tuple[str, str, int]]],
    disk_rank_mods: dict[str, str],
    errors: list[str],
) -> None:
    """Enforce that every Dao.Analysis.* module either transitively imports Dao.Core.*
    or is explicitly registered under [policy].standalone_analysis_modules (no stale entries)."""
    policy = layers.get("policy", {})
    raw_list = policy.get("standalone_analysis_modules")
    if raw_list is None:
        return
    if not isinstance(raw_list, list) or not all(isinstance(v, str) for v in raw_list):
        errors.append("formal/layers.toml:1: standalone_analysis_modules must be a list of strings")
        return
    seen_list: set[str] = set()
    for mod in raw_list:
        if mod in seen_list:
            errors.append(f"formal/layers.toml:1: duplicate entry '{mod}' in standalone_analysis_modules")
        seen_list.add(mod)

    standalone = seen_list

    def reaches_core(start: str) -> bool:
        visited: set[str] = set()
        stack = [start]
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            if cur == "Dao.Core" or cur.startswith("Dao.Core."):
                return True
            for nxt, _, _ in all_adj.get(cur, ()):
                if nxt not in visited:
                    stack.append(nxt)
        return False

    analysis_mods = sorted(m for m in disk_rank_mods if m.startswith("Dao.Analysis."))
    for mod in analysis_mods:
        connected = reaches_core(mod)
        if not connected and mod not in standalone:
            errors.append(
                f"{disk_rank_mods[mod]}:1: disconnected Dao.Analysis island '{mod}' does not "
                "transitively import Dao.Core.* and is missing from [policy].standalone_analysis_modules"
            )
        elif connected and mod in standalone:
            errors.append(
                f"formal/layers.toml:1: stale standalone_analysis_modules entry '{mod}' "
                "(module now transitively imports Dao.Core.*)"
            )

    for mod in sorted(standalone):
        if mod not in disk_rank_mods:
            errors.append(
                f"formal/layers.toml:1: stale standalone_analysis_modules entry '{mod}' "
                "(module does not exist on disk)"
            )
        elif not mod.startswith("Dao.Analysis."):
            errors.append(
                f"formal/layers.toml:1: invalid standalone_analysis_modules entry '{mod}' "
                "(must start with 'Dao.Analysis.')"
            )


PRELUDE_HEADER_RE = re.compile(r"\s*(?:module\s+)?prelude\b")
RETAINED_MODULE_NAME_RE = re.compile(r"Dao\.[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def check_retained_audited_modules(
    formal_dir: Path,
    layers: dict,
    disk_rank_mods: dict[str, str],
    errors: list[str],
) -> None:
    """Enforce that every [policy].retained_audited_modules entry exists on disk,
    stays in active ranks, is not quarantined, and uses a valid unique Dao.* name."""
    policy = layers.get("policy", {})
    raw_list = policy.get("retained_audited_modules")
    if raw_list is None:
        return
    if not isinstance(raw_list, list):
        errors.append("formal/layers.toml:1: retained_audited_modules must be a list of strings")
        return
    raw_q = policy.get("quarantined_modules", [])
    quarantined = (
        set(raw_q)
        if isinstance(raw_q, list) and all(isinstance(v, str) for v in raw_q)
        else set()
    )
    seen: set[str] = set()
    for mod in raw_list:
        if not isinstance(mod, str) or not RETAINED_MODULE_NAME_RE.fullmatch(mod):
            errors.append(
                f"formal/layers.toml:1: invalid retained_audited_modules entry {mod!r} "
                "(must be a dotted 'Dao.*' module name)"
            )
            continue
        if mod in seen:
            errors.append(
                f"formal/layers.toml:1: duplicate entry '{mod}' in retained_audited_modules"
            )
            continue
        seen.add(mod)
        if mod in quarantined:
            errors.append(
                f"formal/layers.toml:1: retained_audited_modules entry '{mod}' "
                "must not be listed in quarantined_modules"
            )
        lean_rel = Path(*mod.split(".")).with_suffix(".lean")
        if not (formal_dir / lean_rel).is_file():
            errors.append(
                f"formal/layers.toml:1: retained audited module '{mod}' is missing on disk "
                f"(expected formal/{lean_rel.as_posix()})"
            )
        if mod not in disk_rank_mods:
            errors.append(
                f"formal/layers.toml:1: retained audited module '{mod}' is not an active "
                "rank module on disk"
            )


def check_minimal_prelude_core(
    repo_root: Path,
    layers: dict,
    disk_rank_mods: dict[str, str],
    errors: list[str],
    *,
    preloaded_scrubbed: dict[str, str] | None = None,
    preloaded_imports: dict[str, dict[int, list[str]]] | None = None,
) -> None:
    """Enforce that every module in [policy].minimal_prelude_modules starts with `prelude`
    and imports only [policy].minimal_prelude_allowed_init and modules in the same set."""
    policy = layers.get("policy", {})
    raw_mods = policy.get("minimal_prelude_modules")
    if raw_mods is None:
        return
    raw_init = policy.get("minimal_prelude_allowed_init", [])
    if not isinstance(raw_mods, list) or not all(isinstance(v, str) for v in raw_mods):
        errors.append("formal/layers.toml:1: minimal_prelude_modules must be a list of strings")
        return
    if not isinstance(raw_init, list) or not all(isinstance(v, str) for v in raw_init):
        errors.append("formal/layers.toml:1: minimal_prelude_allowed_init must be a list of strings")
        return
    allowed_mods: set[str] = set()
    for mod in raw_mods:
        if mod in allowed_mods:
            errors.append(f"formal/layers.toml:1: duplicate entry '{mod}' in minimal_prelude_modules")
        allowed_mods.add(mod)
    allowed_init: set[str] = set()
    for mod in raw_init:
        if mod in allowed_init:
            errors.append(f"formal/layers.toml:1: duplicate entry '{mod}' in minimal_prelude_allowed_init")
        allowed_init.add(mod)

    for mod in sorted(allowed_mods):
        if mod not in disk_rank_mods:
            errors.append(
                f"formal/layers.toml:1: stale minimal_prelude_modules entry '{mod}' "
                "(module does not exist on disk)"
            )
            continue
        rel_path = disk_rank_mods[mod]
        scrubbed = preloaded_scrubbed.get(mod) if preloaded_scrubbed is not None else None
        if scrubbed is None:
            src_path = repo_root / rel_path
            scrubbed = scrub_lean_comments_and_strings(src_path.read_text(encoding="utf-8"))
        if not PRELUDE_HEADER_RE.match(scrubbed):
            errors.append(
                f"{rel_path}:1: minimal-prelude module '{mod}' must begin with `prelude`"
            )
        mod_imports = (
            preloaded_imports.get(mod)
            if preloaded_imports is not None and mod in preloaded_imports
            else import_lines(scrubbed)
        )
        for lineno, imps in sorted(mod_imports.items()):
            for imp in imps:
                if imp.startswith("Dao."):
                    if imp not in allowed_mods:
                        errors.append(
                            f"{rel_path}:{lineno}: minimal-prelude module '{mod}' imports "
                            f"'{imp}' outside [policy].minimal_prelude_modules"
                        )
                elif imp not in allowed_init:
                    errors.append(
                        f"{rel_path}:{lineno}: minimal-prelude module '{mod}' imports "
                        f"'{imp}' outside [policy].minimal_prelude_allowed_init"
                    )


def check_repo(repo_root: Path, *, check_index: bool = True) -> list[str]:
    formal_dir = repo_root / "formal"
    layers_path = formal_dir / "layers.toml"
    errors: list[str] = []

    if not layers_path.exists():
        return ["formal/layers.toml:1: missing layers.toml"]

    # Legacy fixtures have neither Axioms.lean nor declaration contracts.
    # Validate before ranks or the index consume these same TOML fields.
    axioms_path = formal_dir / "Dao/Test/Axioms.lean"
    expected_policy = None
    try:
        with layers_path.open("rb") as f:
            layers = tomllib.load(f)
        if "policy" in layers or "declaration_contracts" in layers or axioms_path.exists():
            expected_policy = render_policy_spec(layers)
    except (OSError, ValueError) as exc:
        return [f"formal/layers.toml:1: {exc}"]

    meta = layers.get("meta", {})
    phase = int(meta.get("phase", 1))
    bridge_suffixes = list(meta.get("one_way_bridge_suffixes", ["Mechanistic", "Substrate"]))
    policy = layers.get("policy", {})
    zero_axiom_prefixes = list(policy.get("zero_axiom_prefixes", []))
    exclude_zero_axiom = list(policy.get("exclude_zero_axiom", []))
    quarantined_modules = set(policy.get("quarantined_modules", []))
    # Back-compat fallback for older minimal fixtures using [meta].zero_axiom_modules
    zero_axiom_modules = set(policy.get("zero_axiom_modules", meta.get("zero_axiom_modules", [])))
    ranks_cfg = layers.get("ranks", [])
    test_prefixes = list(layers.get("test", {}).get("prefixes", ["Dao.Test"]))
    tools_cfg = layers.get("tools", {})
    tools_prefixes = list(tools_cfg.get("prefixes", ["Dao.Tools"]))
    tools_allow_lean = bool(tools_cfg.get("allow_lean_import", True))
    tools_forbid_from_ranks = bool(tools_cfg.get("forbid_import_from_ranks", True))

    def is_zero_axiom_module(mod: str) -> bool:
        if mod in quarantined_modules:
            return True
        if mod in exclude_zero_axiom:
            return False
        return (
            mod in zero_axiom_modules
            or match_prefix(mod, zero_axiom_prefixes) is not None
        )

    prefix_to_rank: dict[str, int] = {}
    rank_cfg_by_num: dict[int, dict] = {}
    rank_init_only: dict[int, bool] = {}
    allow_lean_in: set[str] = set()
    for entry in ranks_cfg:
        r = int(entry["rank"])
        rank_cfg_by_num[r] = entry
        rank_init_only[r] = bool(entry.get("init_only", True))
        for p in entry.get("prefixes", []):
            prefix_to_rank[p] = r
        for m in entry.get("allow_lean_import_in", []):
            allow_lean_in.add(m)

    all_rank_prefixes = list(prefix_to_rank.keys())

    # Start independent read-only index + count-marker check in a separate process (no GIL contention).
    run_headers = bool(layers.get("headers", {}).get("check", False))
    run_index = bool(check_index and expected_policy is not None)
    check_headers = None
    if run_headers:
        import check_headers as _ch  # noqa: E402
        check_headers = _ch

    index_proc: subprocess.Popen[str] | None = None
    sync_script = SCRIPTS_DIR / "sync_formal_docs.py"
    if run_index and sync_script.is_file():
        index_proc = subprocess.Popen(
            [sys.executable, "-B", "-O", str(sync_script), "--check", "--root", str(repo_root)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )

    try:
        # 1. THEWAY.md 0-anchor firewall check & Phase >= 3 formal/README.md wave-code ban
        check_theway(repo_root, errors)
        check_readme(formal_dir, phase, errors)

        dao_dir = formal_dir / "Dao"

        # 2. Phase 1 zero-stub check (Rank >= 1 directories must not exist or contain .lean files)
        if phase == 1 and dao_dir.exists():
            for entry in ranks_cfg:
                if int(entry["rank"]) >= 1:
                    for p in entry.get("prefixes", []):
                        stub_path = formal_dir / Path(*p.split("."))
                        if stub_path.exists():
                            rel = stub_path.relative_to(repo_root)
                            errors.append(
                                f"{rel}:1: Phase 1 zero-stub violation: non-Core directory '{rel}' must not exist yet"
                            )

        # 3. Walk all .lean files under formal/Dao/ (skipping .lake)
        lean_files: list[Path] = []
        if dao_dir.exists():
            for dirpath, dirnames, filenames in os.walk(dao_dir):
                dirnames[:] = sorted(d for d in dirnames if d != ".lake")
                for fname in sorted(filenames):
                    if fname.endswith(".lean"):
                        lean_files.append(Path(dirpath) / fname)

        all_adj: dict[str, list[tuple[str, str, int]]] = {}
        disk_rank_mods: dict[str, str] = {}
        rank_zero: set[str] = set()
        preloaded_files: dict[Path, tuple[str, str]] = {}
        scrubbed_by_mod: dict[str, str] = {}
        imports_by_mod: dict[str, dict[int, list[str]]] = {}
        raw_tiers = policy.get("prefix_tiers", {})
        raw_tier_keys = list(raw_tiers.keys()) if isinstance(raw_tiers, dict) else []

        for lean_file in lean_files:
            rel_path = lean_file.relative_to(repo_root).as_posix()
            mod_name = module_name_from_path(formal_dir, lean_file)
            is_zero_axiom_mod = is_zero_axiom_module(mod_name)
            is_quarantined_mod = mod_name in quarantined_modules

            # Banned wave module path segments
            for seg in mod_name.split("."):
                if WAVE_SEGMENT_RE.search(seg):
                    errors.append(
                        f"{rel_path}:1: banned wave module segment '{seg}' in module '{mod_name}'"
                    )

            # Classify importer module
            is_test = match_prefix(mod_name, test_prefixes) is not None
            is_tool = match_prefix(mod_name, tools_prefixes) is not None
            matched_rank_prefix = match_prefix(mod_name, all_rank_prefixes)
            importer_rank: int | None = (
                prefix_to_rank[matched_rank_prefix] if matched_rank_prefix is not None else None
            )

            if not is_test and not is_tool and importer_rank is None:
                errors.append(
                    f"{rel_path}:1: module '{mod_name}' is outside configured rank, test, and tools prefixes in formal/layers.toml"
                )
            if importer_rank is not None and not is_test and not is_tool:
                disk_rank_mods[mod_name] = rel_path
                if importer_rank == 0:
                    rank_zero.add(mod_name)

            all_adj.setdefault(mod_name, [])

            raw_text = lean_file.read_text(encoding="utf-8", errors="replace")
            scrubbed = scrub_lean_comments_and_strings(raw_text)
            preloaded_files[lean_file] = (raw_text, scrubbed)
            scrubbed_by_mod[mod_name] = scrubbed

            # Retracted modules must never be classified as 'spine' in formal/layers.toml.
            if isinstance(raw_tiers, dict) and importer_rank is not None and not is_test and not is_tool:
                status_tag = scan_status_header(raw_text)
                if status_tag == "retracted":
                    tier_key = match_prefix(mod_name, raw_tier_keys)
                    tier_val = raw_tiers.get(tier_key) if tier_key is not None else None
                    if tier_val == "spine":
                        errors.append(
                            f"{rel_path}:1: module '{mod_name}' has STATUS RETRACTED header and "
                            "must not be classified as 'spine' in formal/layers.toml"
                        )

            # Parse and validate imports
            imports_by_line = _fast_import_lines(scrubbed)
            imports_by_mod[mod_name] = imports_by_line
            for lineno, imports in imports_by_line.items():
                for imp in imports:
                    top = imp.split(".")[0]

                    if top not in ALLOWED_TOP_PREFIXES:
                        errors.append(
                            f"{rel_path}:{lineno}: forbidden non-Dao import '{imp}' "
                            "(only Init, Dao, Mathlib [in non-init_only ranks/Test/Tools], and strictly scoped Lean are allowed)"
                        )
                        continue

                    if top == "Mathlib":
                        if is_test or is_tool:
                            continue
                        if importer_rank is None:
                            continue
                        if rank_init_only.get(importer_rank, True):
                            errors.append(
                                f"{rel_path}:{lineno}: forbidden Mathlib import '{imp}' in init_only rank {importer_rank} "
                                f"module '{mod_name}' (only Init, Dao.Core.*, and strictly scoped Lean are allowed)"
                            )
                        elif is_zero_axiom_mod:
                            errors.append(
                                f"{rel_path}:{lineno}: forbidden Mathlib import '{imp}' in zero-axiom module '{mod_name}' "
                                "(only Init, Dao.Core.*, and <= rank zero-axiom modules are allowed)"
                            )
                        continue

                    if top == "Lean":
                        if is_zero_axiom_mod or not (
                            is_test or (is_tool and tools_allow_lean) or mod_name in allow_lean_in
                        ):
                            errors.append(
                                f"{rel_path}:{lineno}: forbidden 'Lean' import '{imp}' in '{mod_name}' "
                                f"(allowed only in {sorted(allow_lean_in)}, Dao.Test.*, and Dao.Tools.*)"
                            )
                        continue

                    if top == "Init":
                        continue

                    # top == "Dao"
                    imp_is_test = match_prefix(imp, test_prefixes) is not None
                    imp_is_tool = match_prefix(imp, tools_prefixes) is not None
                    imp_prefix = match_prefix(imp, all_rank_prefixes)
                    imp_rank = prefix_to_rank[imp_prefix] if imp_prefix is not None else None

                    all_adj.setdefault(mod_name, []).append((imp, rel_path, lineno))

                    if is_test or is_tool:
                        continue

                    if imp_is_test:
                        errors.append(
                            f"{rel_path}:{lineno}: non-test module '{mod_name}' cannot import test module '{imp}'"
                        )
                        continue

                    if imp_is_tool and tools_forbid_from_ranks:
                        errors.append(
                            f"{rel_path}:{lineno}: rank module '{mod_name}' cannot import tool module '{imp}'"
                        )
                        continue

                    if imp in quarantined_modules and not is_quarantined_mod:
                        errors.append(
                            f"{rel_path}:{lineno}: Tier 1/2 module '{mod_name}' cannot import "
                            f"Tier 3 quarantined module '{imp}'"
                        )
                        continue

                    if imp_rank is None:
                        errors.append(
                            f"{rel_path}:{lineno}: module '{mod_name}' imports unclassified Dao module '{imp}'"
                        )
                        continue

                    if importer_rank == 0:
                        if imp_rank != 0:
                            errors.append(
                                f"{rel_path}:{lineno}: Rank 0 Core module '{mod_name}' cannot import '{imp}' "
                                f"(rank {imp_rank}); only Init, Dao.Core.*, and Lean in Dao.Core.Meta are allowed"
                            )
                    elif importer_rank is not None:
                        if imp_rank > importer_rank:
                            errors.append(
                                f"{rel_path}:{lineno}: rank violation: '{mod_name}' (rank {importer_rank}) "
                                f"cannot import '{imp}' (rank {imp_rank})"
                            )
                        else:
                            if is_zero_axiom_mod:
                                if not (imp_rank == 0 or (is_zero_axiom_module(imp) and imp_rank <= importer_rank)):
                                    errors.append(
                                        f"{rel_path}:{lineno}: zero-axiom module '{mod_name}' cannot import '{imp}' "
                                        "(only Init, Dao.Core.*, and <= rank zero-axiom modules are allowed)"
                                    )
                            if importer_rank == 2 and imp_rank == 2:
                                rank2_cfg = rank_cfg_by_num.get(2, {})
                                if rank2_cfg.get("forbid_cross_import_unless_bridge", False):
                                    if imp_prefix != matched_rank_prefix:
                                        has_bridge = any(
                                            imp.endswith("." + suf) for suf in bridge_suffixes
                                        )
                                        if not has_bridge:
                                            errors.append(
                                                f"{rel_path}:{lineno}: cross-domain Rank 2 import '{imp}' from "
                                                f"'{mod_name}' requires one-way bridge suffix {bridge_suffixes}"
                                            )
                            if importer_rank == 3 and imp_rank == 2:
                                is_importer_bridge = any(
                                    mod_name.endswith("." + suf) for suf in bridge_suffixes
                                )
                                if not (is_importer_bridge or mod_name == matched_rank_prefix):
                                    errors.append(
                                        f"{rel_path}:{lineno}: Rank 3 module '{mod_name}' cannot import Rank 2 module '{imp}' "
                                        f"(only barrel '{matched_rank_prefix}' or bridge suffixes {bridge_suffixes} may import Rank 2)"
                                    )
                            if importer_rank == 3 and imp_rank == 3:
                                is_imp_bridge = any(
                                    imp.endswith("." + suf) for suf in bridge_suffixes
                                )
                                if is_imp_bridge:
                                    is_importer_bridge = any(
                                        mod_name.endswith("." + suf) for suf in bridge_suffixes
                                    )
                                    if not (mod_name == matched_rank_prefix or is_importer_bridge):
                                        errors.append(
                                            f"{rel_path}:{lineno}: non-bridge Rank 3 module '{mod_name}' cannot import Rank 3 "
                                            f"bridge module '{imp}' (prevents transitive Rank 2 leakage)"
                                        )

            # Banned session declaration prefixes
            for decl_line, decl_name in scan_declarations(scrubbed):
                for seg in decl_name.split("."):
                    if SESSION_PREFIX_RE.match(seg):
                        errors.append(
                            f"{rel_path}:{decl_line}: banned session-style declaration prefix in '{decl_name}' "
                            "(use camelCase/PascalCase without short snake_case prefixes)"
                        )
                        break

            # Purity check across ALL Dao.* modules + Repr check on Core and zero_axiom_modules.
            # Dao.Test.* and Dao.Tools.* stay checked against CORE_BASE_FORBIDDEN_RE, while
            # compiler-escape/partial/opaque tokens apply to all non-test/non-tool modules.
            is_core_file = (
                lean_file == (dao_dir / "Core.lean")
                or (dao_dir / "Core") in lean_file.parents
            )
            is_analysis_file = (
                lean_file == (dao_dir / "Analysis.lean")
                or (dao_dir / "Analysis") in lean_file.parents
            )
            label = "Core" if is_core_file else ("Analysis" if is_analysis_file else "Dao")
            check_repr = is_core_file or is_zero_axiom_mod
            forbidden_tokens = CORE_BASE_FORBIDDEN_TOKENS if (is_test or is_tool) else CORE_FORBIDDEN_TOKENS
            forbidden_re = CORE_BASE_FORBIDDEN_RE if (is_test or is_tool) else CORE_FORBIDDEN_RE
            maybe_forbidden = any(tok in scrubbed for tok in forbidden_tokens)
            maybe_repr = check_repr and ("Repr" in scrubbed) and ("deriving" in scrubbed)
            if (maybe_forbidden and forbidden_re.search(scrubbed)) or (
                maybe_repr and CORE_REPR_RE.search(scrubbed)
            ):
                for lineno, line in enumerate(scrubbed.splitlines(), start=1):
                    if maybe_forbidden:
                        for match in forbidden_re.finditer(line):
                            errors.append(
                                f"{rel_path}:{lineno}: forbidden {label} token '{match.group(1)}'"
                            )
                    if maybe_repr and CORE_REPR_RE.search(line):
                        scope = "Core" if is_core_file else f"zero-axiom module '{mod_name}'"
                        errors.append(
                            f"{rel_path}:{lineno}: forbidden 'deriving Repr' in {scope} "
                            "(leaks propext; use BEq/DecidableEq)"
                        )

            # Domain-free hygiene check for Dao.Analysis* (identifiers, types, fields, comments/docstrings)
            if is_analysis_file:
                raw_lines = raw_text.splitlines()
                for lineno, raw_line in enumerate(raw_lines, start=1):
                    if lineno in imports_by_line:
                        continue
                    for tok_match in WORD_TOKEN_RE.finditer(raw_line):
                        ident = tok_match.group(0)
                        bad_subtok = _first_forbidden_analysis_term(ident)
                        if bad_subtok is not None:
                            errors.append(
                                f"{rel_path}:{lineno}: forbidden domain-noun term '{bad_subtok}' in '{ident}' "
                                "(Dao.Analysis must remain domain-free)"
                            )

        # 4. Acyclic Dao.* DAG check
        cycle_info = find_module_cycle(all_adj)
        if cycle_info is not None:
            cycle_path, rel_path, lineno = cycle_info
            errors.append(
                f"{rel_path}:{lineno}: cyclic import in Dao: {' -> '.join(cycle_path)}"
            )

        # 5. 3-way config parity (layers.toml <-> core-isolated <-> Axioms.lean <-> lakefile.toml)
        #    + disk-to-barrel lock
        if expected_policy is not None:
            # Parity check 1: formal/layers.toml <-> formal/Dao/Test/Axioms.lean PolicySpec
            check_policy_spec(axioms_path, expected_policy, errors, preloaded=preloaded_files.get(axioms_path))
            check_parity_and_barrels(formal_dir, layers, all_adj, disk_rank_mods, rank_zero, errors)
            check_analysis_connectivity(layers, all_adj, disk_rank_mods, errors)
            check_retained_audited_modules(formal_dir, layers, disk_rank_mods, errors)
            check_minimal_prelude_core(
                repo_root,
                layers,
                disk_rank_mods,
                errors,
                preloaded_scrubbed=scrubbed_by_mod,
                preloaded_imports=imports_by_mod,
            )

        # Module headers: a title in words, a main theorem that exists, a namespace that fits the path
        if check_headers is not None:
            errors.extend(
                check_headers.check(
                    repo_root,
                    preloaded=preloaded_files,
                    preloaded_imports=imports_by_mod,
                )
            )

        # 6. Auto-generated formal/INDEX.md freshness lock
        if index_proc is not None:
            _out, idx_stderr = index_proc.communicate()
            if index_proc.returncode != 0:
                idx_lines = [ln for ln in idx_stderr.splitlines() if ln.strip()]
                if idx_lines:
                    errors.extend(idx_lines)
                else:
                    errors.append(
                        f"formal/INDEX.md:1: sync_formal_docs.py --check failed with rc={index_proc.returncode}"
                    )
        elif run_index:
            import sync_formal_docs  # noqa: E402

            index_path = repo_root / sync_formal_docs.INDEX_REL
            expected_index = sync_formal_docs.generate_index(repo_root)
            if not index_path.is_file():
                errors.append(
                    f"{sync_formal_docs.INDEX_REL}:1: missing auto-generated index "
                    "(run sync_formal_docs.py --write)"
                )
            elif index_path.read_text(encoding="utf-8") != expected_index:
                errors.append(
                    f"{sync_formal_docs.INDEX_REL}:1: stale auto-generated index "
                    "(run sync_formal_docs.py --write)"
                )
            errors.extend(sync_formal_docs.check_count_markers(repo_root))
    finally:
        if index_proc is not None and index_proc.poll() is None:
            index_proc.kill()
            index_proc.wait()

    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--skip-index", action="store_true", help="skip formal/INDEX.md freshness check")
    parser.add_argument(
        "--print-policy", action="store_true",
        help="print the Lean body between POLICY_SPEC markers and exit",
    )
    args = parser.parse_args(argv)
    if args.print_policy:
        try:
            with (args.root / "formal/layers.toml").open("rb") as f:
                print(render_policy_spec(tomllib.load(f)), end="")
        except (OSError, ValueError) as exc:
            print(f"formal/layers.toml:1: {exc}", file=sys.stderr)
            return 1
        return 0
    errors = check_repo(args.root.resolve(), check_index=not args.skip_index)
    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
