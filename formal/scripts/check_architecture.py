#!/usr/bin/env python3
"""Static architecture, import-rank, naming, core-purity, and THEWAY.md firewall checker for formal/.

Pure Python 3 standard library only, safe under `python3 -B -O` (zero bare `assert` statements).
Exits 0 on a clean tree, 1 with `file:line: <diagnostic>` lines on any violation.
"""
from __future__ import annotations

import os
import re
import sys
import tomllib
from pathlib import Path

WAVE_SEGMENT_RE = re.compile(
    r"(Frontier|Deep|Grand|Unification|Tier|Item\d|CFP\d|Closure|Remaining|V2)"
)
README_BANNED_WAVE_RE = re.compile(
    r"\b(?:TRG1|AF[1-5]|V1P[1-3]|RTP[1-8]|DAO[1-3]|K(?:1[0-2]|[1-9]))\b|619/139"
)
SESSION_PREFIX_RE = re.compile(r"^[a-z]{2,5}\d*_")
CORE_FORBIDDEN_RE = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b")
CORE_REPR_RE = re.compile(r"\bderiving\b[^\n]*\bRepr\b")
IMPORT_LINE_RE = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)$")

THEWAY_LEAN_LINK_RE = re.compile(r"\.lean\b", re.IGNORECASE)
THEWAY_IDENT_RE = re.compile(r"\b(?:Becoming|Dao)\.")
THEWAY_FENCE_RE = re.compile(r"```\s*lean\b", re.IGNORECASE)
THEWAY_AXIOM_RE = re.compile(r"#print\s+axioms|\bcollectAxioms\b")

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


def split_ident_subtokens(ident: str) -> list[str]:
    """Split a Lean identifier on underscores/primes and camelCase boundaries."""
    if ident in ANALYSIS_ALLOWED_EXACT_IDENTS:
        return []
    subtokens: list[str] = []
    for part in re.split(r"[_']+", ident):
        if not part:
            continue
        for seg in CAMEL_SUBTOKEN_RE.findall(part):
            subtokens.append(seg.lower())
    return subtokens


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def scrub_lean_comments_and_strings(text: str) -> str:
    """Strip Lean line `-- ...`, nested `/- ... -/`, and `"..."` strings while preserving line numbers."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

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
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append(" \n")
                else:
                    out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        # Normal state
        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        # Handle char literals `'...'` when `'` is not a prime on an identifier
        if ch == "'" and (i == 0 or not _is_ident_char(text[i - 1])):
            # Check escaped char literal like `'\n'`, `'\"'`, `'\''`, `'\\'`
            if nxt == "\\" and i + 3 < n and text[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            # Check single char literal like `'a'`, `'"'`
            if i + 2 < n and nxt not in ("'", "\\", "\n") and text[i + 2] == "'":
                out.append("   ")
                i += 3
                continue

        out.append(ch)
        i += 1

    return "".join(out)


def strip_lean_attributes(scrubbed: str) -> str:
    """Replace `@[...]` attribute blocks (with nested brackets) by spaces, preserving newlines."""
    out: list[str] = []
    n = len(scrubbed)
    i = 0
    attr_depth = 0

    while i < n:
        ch = scrubbed[i]
        nxt = scrubbed[i + 1] if i + 1 < n else ""

        if attr_depth > 0:
            if ch == "[":
                attr_depth += 1
                out.append(" ")
            elif ch == "]":
                attr_depth -= 1
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if ch == "@" and nxt == "[":
            attr_depth = 1
            out.append("  ")
            i += 2
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def scan_declarations(scrubbed: str) -> list[tuple[int, str]]:
    """Return `(line_no, decl_name)` for declarations in comment/string-scrubbed Lean source."""
    text = strip_lean_attributes(scrubbed)
    tokens: list[tuple[str, str, int]] = []
    n = len(text)
    i = 0
    line = 1

    while i < n:
        ch = text[i]
        if ch == "\n":
            line += 1
            i += 1
            continue
        if ch.isspace():
            i += 1
            continue
        if ch == ".":
            tokens.append(("DOT", ".", line))
            i += 1
            continue
        if ch == "«":
            end = text.find("»", i + 1)
            if end != -1 and "\n" not in text[i + 1:end]:
                tokens.append(("WORD", text[i + 1:end], line))
                i = end + 1
                continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] in ("_", "'")):
                j += 1
            tokens.append(("WORD", text[i:j], line))
            i = j
            continue
        tokens.append(("PUNCT", ch, line))
        i += 1

    decls: list[tuple[int, str]] = []
    idx = 0
    m = len(tokens)
    while idx < m:
        kind, val, tok_line = tokens[idx]
        prev_kind = tokens[idx - 1][0] if idx > 0 else ""

        if kind == "WORD" and prev_kind != "DOT":
            if val in DECL_KEYWORDS:
                if idx + 1 < m and tokens[idx + 1][0] == "WORD":
                    parts = [tokens[idx + 1][1]]
                    k = idx + 2
                    while k + 1 < m and tokens[k][0] == "DOT" and tokens[k + 1][0] == "WORD":
                        parts.append(tokens[k + 1][1])
                        k += 2
                    decls.append((tokens[idx + 1][2], ".".join(parts)))
                    idx = k
                    continue
            elif val == "instance":
                if idx + 1 < m and tokens[idx + 1][0] == "WORD":
                    nxt_val = tokens[idx + 1][1]
                    if nxt_val not in ("where", "by"):
                        parts = [nxt_val]
                        k = idx + 2
                        while k + 1 < m and tokens[k][0] == "DOT" and tokens[k + 1][0] == "WORD":
                            parts.append(tokens[k + 1][1])
                            k += 2
                        decls.append((tokens[idx + 1][2], ".".join(parts)))
                        idx = k
                        continue
        idx += 1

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


def main() -> int:
    formal_dir = Path(__file__).resolve().parents[1]
    repo_root = formal_dir.parent
    layers_path = formal_dir / "layers.toml"
    errors: list[str] = []

    if not layers_path.exists():
        print(f"formal/layers.toml:1: missing layers.toml", file=sys.stderr)
        return 1

    with layers_path.open("rb") as f:
        layers = tomllib.load(f)

    meta = layers.get("meta", {})
    phase = int(meta.get("phase", 1))
    bridge_suffixes = list(meta.get("one_way_bridge_suffixes", ["Mechanistic", "Substrate"]))
    zero_axiom_modules = set(meta.get("zero_axiom_modules", []))
    ranks_cfg = layers.get("ranks", [])
    test_prefixes = list(layers.get("test", {}).get("prefixes", ["Dao.Test"]))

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

    for lean_file in lean_files:
        rel_path = lean_file.relative_to(repo_root).as_posix()
        mod_name = module_name_from_path(formal_dir, lean_file)
        is_zero_axiom_mod = mod_name in zero_axiom_modules

        # Banned wave module path segments
        for seg in mod_name.split("."):
            if WAVE_SEGMENT_RE.search(seg):
                errors.append(
                    f"{rel_path}:1: banned wave module segment '{seg}' in module '{mod_name}'"
                )

        # Classify importer module
        is_test = match_prefix(mod_name, test_prefixes) is not None
        matched_rank_prefix = match_prefix(mod_name, all_rank_prefixes)
        importer_rank: int | None = (
            prefix_to_rank[matched_rank_prefix] if matched_rank_prefix is not None else None
        )

        if not is_test and importer_rank is None:
            errors.append(
                f"{rel_path}:1: module '{mod_name}' is outside configured rank and test prefixes in formal/layers.toml"
            )

        all_adj.setdefault(mod_name, [])

        raw_text = lean_file.read_text(encoding="utf-8", errors="replace")
        scrubbed = scrub_lean_comments_and_strings(raw_text)

        # Parse and validate imports
        for lineno, line in enumerate(scrubbed.splitlines(), start=1):
            stripped = line.strip()
            if not stripped:
                continue
            m = IMPORT_LINE_RE.match(stripped)
            if not m:
                continue
            rest = m.group(1)
            for token in rest.split():
                if token == "all":
                    continue
                imp = token
                top = imp.split(".")[0]

                if top not in ALLOWED_TOP_PREFIXES:
                    errors.append(
                        f"{rel_path}:{lineno}: forbidden non-Dao import '{imp}' "
                        "(only Init, Dao, Mathlib [in non-init_only ranks/Test], and strictly scoped Lean are allowed)"
                    )
                    continue

                if top == "Mathlib":
                    if is_test:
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
                    if is_zero_axiom_mod or not (is_test or mod_name in allow_lean_in):
                        errors.append(
                            f"{rel_path}:{lineno}: forbidden 'Lean' import '{imp}' in '{mod_name}' "
                            f"(allowed only in {sorted(allow_lean_in)} and Dao.Test.*)"
                        )
                    continue

                if top == "Init":
                    continue

                # top == "Dao"
                imp_is_test = match_prefix(imp, test_prefixes) is not None
                imp_prefix = match_prefix(imp, all_rank_prefixes)
                imp_rank = prefix_to_rank[imp_prefix] if imp_prefix is not None else None

                all_adj.setdefault(mod_name, []).append((imp, rel_path, lineno))

                if is_test:
                    continue

                if imp_is_test:
                    errors.append(
                        f"{rel_path}:{lineno}: non-test module '{mod_name}' cannot import test module '{imp}'"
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
                            if not (imp_rank == 0 or (imp in zero_axiom_modules and imp_rank <= importer_rank)):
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

        # Purity check across ALL Dao.* modules + Repr check on Core and zero_axiom_modules
        is_core_file = (
            lean_file == (dao_dir / "Core.lean")
            or (dao_dir / "Core") in lean_file.parents
        )
        is_analysis_file = (
            lean_file == (dao_dir / "Analysis.lean")
            or (dao_dir / "Analysis") in lean_file.parents
        )
        label = "Core" if is_core_file else ("Analysis" if is_analysis_file else "Dao")
        for lineno, line in enumerate(scrubbed.splitlines(), start=1):
            for match in CORE_FORBIDDEN_RE.finditer(line):
                errors.append(
                    f"{rel_path}:{lineno}: forbidden {label} token '{match.group(1)}'"
                )
            if (is_core_file or is_zero_axiom_mod) and CORE_REPR_RE.search(line):
                scope = "Core" if is_core_file else f"zero-axiom module '{mod_name}'"
                errors.append(
                    f"{rel_path}:{lineno}: forbidden 'deriving Repr' in {scope} "
                    "(leaks propext; use BEq/DecidableEq)"
                )

        # Domain-free hygiene check for Dao.Analysis* (identifiers, types, fields, comments/docstrings)
        if is_analysis_file:
            scrubbed_lines = scrubbed.splitlines()
            raw_lines = raw_text.splitlines()
            for lineno, raw_line in enumerate(raw_lines, start=1):
                scrub_line = scrubbed_lines[lineno - 1] if lineno - 1 < len(scrubbed_lines) else ""
                if IMPORT_LINE_RE.match(scrub_line.strip()):
                    continue
                for tok_match in WORD_TOKEN_RE.finditer(raw_line):
                    ident = tok_match.group(0)
                    for subtok in split_ident_subtokens(ident):
                        if subtok in ANALYSIS_FORBIDDEN_DOMAIN_TERMS:
                            errors.append(
                                f"{rel_path}:{lineno}: forbidden domain-noun term '{subtok}' in '{ident}' "
                                "(Dao.Analysis must remain domain-free)"
                            )
                            break

    # 4. Acyclic Dao.* DAG check
    cycle_info = find_module_cycle(all_adj)
    if cycle_info is not None:
        cycle_path, rel_path, lineno = cycle_info
        errors.append(
            f"{rel_path}:{lineno}: cyclic import in Dao: {' -> '.join(cycle_path)}"
        )

    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
