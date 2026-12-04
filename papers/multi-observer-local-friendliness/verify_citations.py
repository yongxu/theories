#!/usr/bin/env python3
"""Paper 16 (`CFP4`): source-bound receipt, complete theorem headers, and §6.2 citations.

Stdlib only; optimization-safe; never launches Lean or Lake or rewrites evidence.
Strict lines are the default. Gate mode permits line shifts and axiom reductions,
but still requires current source hashes, a current receipt digest, and unchanged
complete normalized headers.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
LEAN_DIR = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo"
RECEIPT_PATH = LEAN_DIR / "multi-observer-nogo-verification.json"
CITATIONS_PATH = HERE / "citations.json"
PAPER_PATH = HERE / "paper-en.md"
PACKAGE = "MultiObserverNoGo"
EXPECTED_MODULES = {PACKAGE} | {f"{PACKAGE}.{name}" for name in (
    "LocalFriendliness", "WignerDecoherencePhase", "FrauchigerRenner")}

EXPECTED_ANCHORS: dict[str, tuple[str, str]] = {
    'M1.1': ('MultiObserverNoGo.LocalFriendliness', 'MultiObserverNoGo.oneFriend_implies_noSignaling'),
    'M1.2': ('MultiObserverNoGo.LocalFriendliness', 'MultiObserverNoGo.oneFriend_lf_chsh_le_two'),
    'M1.3': ('MultiObserverNoGo.LocalFriendliness', 'MultiObserverNoGo.twoFriend_lf_chsh_le_two'),
    'M1.4': ('MultiObserverNoGo.LocalFriendliness', 'MultiObserverNoGo.lf_strictly_weaker_than_bell'),
    'M2.1': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.oneFriend_quantum_chsh_exact'),
    'M2.2': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.oneFriend_quantum_chsh_le_visibility'),
    'M2.3': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.oneFriend_isolated_violates_lf'),
    'M2.4': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.oneFriend_quantum_refutes_lf'),
    'M2.5': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.oneFriend_lf_violation_threshold'),
    'M2.6': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.oneFriend_englert_broadcastability_restores_lf'),
    'M2.7': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.twoFriend_quantum_chsh_exact'),
    'M2.8': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.twoFriend_quantum_chsh_real'),
    'M2.9': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.twoFriend_isolated_violates_lf'),
    'M2.10': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.twoFriend_quantum_refutes_lf'),
    'M2.11': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.twoFriend_symmetric_threshold'),
    'M2.12': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.twoFriend_one_sided_full_decoherence_kills_lf'),
    'M2.13': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.biased_bath_separates_oneFriend_and_twoFriend'),
    'M2.14': ('MultiObserverNoGo.WignerDecoherencePhase', 'MultiObserverNoGo.wigner_reversal_entropy_accounting_bridge'),
    'M3.1': ('MultiObserverNoGo.FrauchigerRenner', 'MultiObserverNoGo.fr_four_qubit_eq_hardy_embed'),
    'M3.2': ('MultiObserverNoGo.FrauchigerRenner', 'MultiObserverNoGo.fr_ok_ok_prob_eq_one_twelfth'),
    'M3.3': ('MultiObserverNoGo.FrauchigerRenner', 'MultiObserverNoGo.fr_three_zero_transitions'),
    'M3.4': ('MultiObserverNoGo.FrauchigerRenner', 'MultiObserverNoGo.frauchiger_renner_nogo'),
    'M3.5': ('MultiObserverNoGo.FrauchigerRenner', 'MultiObserverNoGo.fr_perspectival_model_satisfies_Q_and_S'),
    'M3.6': ('MultiObserverNoGo.FrauchigerRenner', 'MultiObserverNoGo.fr_superobserver_basis_disturbs_friend'),
    'M4.1': ('MultiObserverNoGo', 'MultiObserverNoGo.multiObserverLaw_inhabited'),
    'M4.2': ('MultiObserverNoGo', 'MultiObserverNoGo.single_observer_underdetermination_vs_multi_observer_nogo'),
    'M4.3': ('MultiObserverNoGo', 'MultiObserverNoGo.interpretation_cost_quadrilemma'),
    'M4.4': ('MultiObserverNoGo', 'MultiObserverNoGo.multi_observer_firewall1_macroscopic_wall'),
    'M4.5': ('MultiObserverNoGo', 'MultiObserverNoGo.multi_observer_firewall2_not_entails'),
    'M4.6': ('MultiObserverNoGo', 'MultiObserverNoGo.multi_observer_cannot_entail_target'),
}
REQUIRED_CHECKER_FILES = (
    "check_multi_observer_nogo.py", "test_multi_observer_nogo_tampers.py",
    "HeadlineContracts.lean",
)
MANDATORY_TAMPERS = frozenset("""lexical_injection forbidden_imports source_hygiene unused_variable_warning unreferenced_axiom_leak
    unused_kernel_premise environment_attribute environment_extern environment_implemented_by
    environment_unsafe char_literal_positive_control headline_type_drift
    missing_or_renamed_tamper_receipt check_only_receipt_mismatch positive_control
    lf_strictly_weaker_than_bell_wall one_sided_decoherence_wall biased_bath_1f_2f_split_wall
    fr_consistency_escape_wall macroscopic_collapse_firewall1_wall evaluative_independence_wall""".split())

STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b")
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[\dA-Fa-f]{2}|u[\dA-Fa-f]{4}|[^\n]))'")
TOKEN = re.compile(r":=|[()[\]{}⟨⟩]|\b[\w']+(?:\.[\w']+)*\b", re.UNICODE)
DECL = re.compile(r"(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*theorem\s+([^\s:([{]+)")


def require(condition: object, message: str) -> None:
    if not condition:
        raise RuntimeError(f"PAPER16 VERIFICATION FAILURE: {message}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path: Path) -> dict:
    require(path.is_file(), f"Missing file: {path}")
    value = json.loads(path.read_text(encoding="utf-8"))
    require(isinstance(value, dict), f"Expected JSON object: {path}")
    return value


def mask_lean(source: str, literals: bool = True) -> str:
    """Blank nested comments and optionally literals, preserving offsets/newlines."""
    out = list(source)
    i, n = 0, len(source)
    while i < n:
        start = i
        if source.startswith("/-", i):
            i, depth = i + 2, 1
            while i < n and depth:
                pair = source[i:i + 2]
                if pair in ("/-", "-/"):
                    depth += 1 if pair == "/-" else -1
                    i += 2
                else:
                    i += 1
            require(depth == 0, "Unclosed Lean block comment")
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = n if end < 0 else end
        elif source[i] == '"' or CHAR_LITERAL.match(source, i):
            char = CHAR_LITERAL.match(source, i)
            if char:
                i = char.end()
            else:
                i += 1
                while i < n and source[i] != '"':
                    i += 2 if source[i] == "\\" else 1
                require(i < n, "Unclosed Lean string")
                i += 1
            if not literals:
                continue
        else:
            i += 1
            continue
        out[start:i] = ["\n" if c == "\n" else " " for c in source[start:i]]
    return "".join(out)


def extract_complete_header_signature(raw: str, line: int) -> str:
    """Stop at the declaration assignment/where, not a binder or nested let."""
    require(1 <= line <= len(raw.splitlines()), f"Invalid declaration line: {line}")
    start = sum(len(s) for s in raw.splitlines(keepends=True)[:line - 1])
    code = mask_lean(raw)[start:]
    clean = mask_lean(raw, literals=False)[start:]
    stack: list[str] = []
    lets: dict[int, int] = {}
    pairs = {")": "(", "]": "[", "}": "{", "⟩": "⟨"}
    for token in TOKEN.finditer(code):
        word, depth = token.group(), len(stack)
        if word in ("(", "[", "{", "⟨"):
            stack.append(word)
        elif word in pairs:
            require(stack and stack[-1] == pairs[word], f"Unbalanced header at L{line}")
            lets.pop(depth, None)
            stack.pop()
        elif word == "let":
            lets[depth] = lets.get(depth, 0) + 1
        elif word == ":=" and lets.get(depth, 0):
            lets[depth] -= 1
        elif depth == 0 and (word == ":=" or (word == "where" and not lets.get(0))):
            header = re.sub(r"\s+", " ", clean[:token.start()]).strip()
            require(header.startswith("theorem ") and not header.endswith(":"),
                    f"Truncated or unsupported header at L{line}: {header!r}")
            return header
        elif depth == 0 and word in {"theorem", "def", "end", "structure"}:
            require(word == "theorem" and not code[:token.start()].strip(),
                    f"No complete header terminator at L{line}")
    require(False, f"No declaration assignment or where at L{line}")
    return ""


def axiom_set(value: object, label: str) -> set[str]:
    require(isinstance(value, list) and all(isinstance(a, str) for a in value),
            f"Invalid axioms: {label}")
    require(len(value) == len(set(value)), f"Duplicate axioms: {label}")
    require(set(value) <= STANDARD_AXIOMS, f"Nonstandard axioms: {label}")
    return set(value)


def verify_receipt(receipt: dict) -> dict[str, str]:
    require(receipt.get("status") == "passed", "Receipt status is not passed")
    require(bool(receipt.get("python_optimize")), "Receipt was not generated under -O")
    for flag in ("headline_contracts_verified", "frozen_paths_checked_untouched", "tampers_checked"):
        require(receipt.get(flag) is True, f"Receipt flag is not true: {flag}")
    modules = receipt.get("modules")
    require(isinstance(modules, dict) and set(modules) == EXPECTED_MODULES,
            "Receipt must cover exactly the three subject modules and root")
    checker_files = receipt.get("checker_files")
    require(isinstance(checker_files, dict) and set(checker_files) == set(REQUIRED_CHECKER_FILES),
            "Receipt must cover exactly the three required checker files")
    for name in REQUIRED_CHECKER_FILES:
        path = LEAN_DIR / name
        require(path.is_file(), f"Missing required checker file: {name}")
        require(sha256_file(path) == checker_files[name], f"Checker SHA-256 drift: {name}")
    tests = receipt.get("tests")
    require(isinstance(tests, dict) and set(tests) == MANDATORY_TAMPERS,
            "Receipt must cover exactly the 21 mandatory tamper controls")
    require(all(status == "passed" for status in tests.values()), "Failed tamper control")
    counts = receipt.get("counts")
    require(isinstance(counts, dict), "Missing receipt counts")
    for kind in ("theorem", "def", "type"):
        values = [m.get(f"authored_{kind}_count") for m in modules.values()]
        require(all(type(n) is int and n >= 0 for n in values),
                f"Invalid authored {kind} counts")
        require(type(counts.get(kind)) is int and counts[kind] == sum(values),
                f"Receipt {kind} count mismatch")
    require(counts["theorem"] >= 30, "Receipt must contain at least 30 authored theorems")
    for key in ("source_paths", "source_sha256"):
        require(isinstance(receipt.get(key), dict) and set(receipt[key]) == EXPECTED_MODULES,
                f"Receipt {key} must cover exactly the expected modules")
    sources, checked_paths = {}, set()
    for name, info in modules.items():
        axiom_set(info["union_axioms"], name)
        relative = Path(*name.split(".")).with_suffix(".lean")
        require(Path(info["file"]) == relative, f"Module path mismatch: {name}")
        path = LEAN_DIR / relative
        require(path.is_file(), f"Missing Lean module: {relative}")
        require(sha256_file(path) == info["sha256"], f"Source SHA-256 drift: {name}")
        require(receipt["source_paths"][name] == (Path(LEAN_DIR.name) / relative).as_posix(),
                f"Receipt source path mismatch: {name}")
        require(receipt["source_sha256"][name] == sha256_file(path),
                f"Receipt source SHA-256 drift: {name}")
        raw = path.read_text(encoding="utf-8")
        require(FORBIDDEN.search(mask_lean(raw)) is None, f"Forbidden Lean token: {name}")
        require(isinstance(info.get("authored"), dict), f"Missing authored declarations: {name}")
        sources[name] = raw
        checked_paths.add(path.resolve())
    live = set(LEAN_DIR.glob("*.lean")) | set((LEAN_DIR / PACKAGE).rglob("*.lean"))
    for path in live:
        if path.resolve() in checked_paths:
            continue
        require(path.name == "HeadlineContracts.lean" and path.parent == LEAN_DIR,
                f"Unreceipted Lean source: {path}")
        require(receipt.get("checker_files", {}).get(path.name) == sha256_file(path),
                f"Contract source SHA-256 drift: {path.name}")
        require(FORBIDDEN.search(mask_lean(path.read_text(encoding="utf-8"))) is None,
                f"Forbidden Lean token: {path.name}")
    return sources


def parse_paper_table(text: str) -> dict[str, list[str]]:
    heads = list(re.finditer(r"(?m)^###\s+6\.2\b[^\n]*", text))
    require(len(heads) == 1 and "Theorem-to-Lean" in heads[0].group(), "Missing/duplicate §6.2")
    section = text[heads[0].end():]
    end = re.search(r"(?m)^#{1,3}\s+", section)
    section = section[:end.start()] if end else section
    rows = {}
    for line in section.splitlines():
        if not line.lstrip().startswith("|"):
            continue
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", line.strip())[1:-1]]
        if not cells or cells[0].strip('`') in {"ID", "---"}:
            continue
        require(len(cells) == 7, f"Malformed §6.2 row: {line}")
        cid = cells[0].strip('`')
        require(re.fullmatch(r"M[1-4]\.[1-9]\d*", cid), f"Invalid table ID: {cid}")
        require(cid not in rows, f"Duplicate table ID: {cid}")
        require(all(c and "—" not in c for c in cells[3:]), f"Unfilled verification columns: {cid}")
        rows[cid] = cells
    require(rows, "Empty §6.2 table")
    return rows


def table_axioms(label: str) -> set[str]:
    label = label.strip('`').strip()
    if label == "Std 3":
        return STANDARD_AXIOMS.copy()
    names = re.findall(r"Classical\.choice|Quot\.sound|propext", label)
    residue = re.sub(r"Classical\.choice|Quot\.sound|propext", "", label)
    require(not re.sub(r"""[\s,\[\]{}'"]""", "", residue), f"Invalid table axiom label: {label}")
    require(names or label in {"[]", "{}"}, f"Empty axiom label: {label}")
    return axiom_set(names, "§6.2")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--strict-lines",
        action="store_true",
        help="Require exact line numbers and exact axiom sets (default when --gate is omitted).",
    )
    parser.add_argument(
        "--gate",
        action="store_true",
        help="Run the citation gate (allows harmless line shifts unless --strict-lines is also passed).",
    )
    args = parser.parse_args(argv)
    strict = args.strict_lines or not args.gate
    receipt = read_json(RECEIPT_PATH)
    sources = verify_receipt(receipt)
    citations = read_json(CITATIONS_PATH)
    digest = sha256_file(RECEIPT_PATH)
    require(citations.get("receipt_sha256") == digest, "Citation receipt SHA-256 drift")
    require(citations.get("counts") == receipt.get("counts"), "Citation counts mismatch")
    entries = citations.get("anchors")
    require(isinstance(entries, list) and entries, "Missing/empty citation anchors")
    for path in (PAPER_PATH, HERE / "README.md", HERE / "companion/REFEREE-AUDIT-LOG.md"):
        require(path.is_file(), f"Missing companion or manuscript: {path}")
    rows = parse_paper_table(PAPER_PATH.read_text(encoding="utf-8"))
    by_id, seen_names, line_shifts = {}, set(), 0
    fields = {"id", "full_name", "module", "file", "line", "axioms", "header_signature"}
    for entry in entries:
        require(isinstance(entry, dict) and fields <= entry.keys(), "Incomplete citation entry")
        cid, full, mod = entry["id"], entry["full_name"], entry["module"]
        require(isinstance(cid, str) and re.fullmatch(r"M[1-4]\.[1-9]\d*", cid), f"Invalid ID: {cid}")
        require(cid not in by_id, f"Duplicate citation ID: {cid}")
        require(cid in EXPECTED_ANCHORS, f"Unexpected citation ID: {cid}")
        require((mod, full) == EXPECTED_ANCHORS[cid], f"Reviewed anchor assignment mismatch: {cid}")
        require(full not in seen_names, f"Duplicate citation full_name: {full}")
        seen_names.add(full)
        by_id[cid] = entry
        require(isinstance(full, str) and full.startswith(PACKAGE + "."), f"Invalid name: {cid}")
        require(mod in sources, f"Unknown module: {cid}")
        info = receipt["modules"][mod]
        require(entry["file"] == info["file"], f"Citation file mismatch: {cid}")
        authored = info["authored"].get(full)
        require(isinstance(authored, dict) and authored.get("kind") == "theorem",
                f"Missing authored theorem: {full}")
        exp, got = axiom_set(entry["axioms"], cid), axiom_set(authored["axioms"], full)
        require(got == exp if strict else not (got - exp), f"Axiom mismatch/regression: {cid}")
        raw, line = sources[mod], entry["line"]
        require(type(line) is int and line > 0, f"Invalid citation line: {cid}")
        matches = [m for m in DECL.finditer(mask_lean(raw))
                   if full == m[1] or full.endswith("." + m[1])]
        require(len(matches) == 1, f"Missing/ambiguous theorem declaration: {full}")
        live_line = raw.count("\n", 0, matches[0].start()) + 1
        require(live_line == line or not strict, f"Source line drift: {cid}: {line} -> {live_line}")
        line_shifts += live_line != line
        require(extract_complete_header_signature(raw, live_line) == entry["header_signature"],
                f"Complete header signature mismatch: {cid}")
        require(cid in rows, f"Missing §6.2 row: {cid}")
        row = rows[cid]
        require(row[3].strip('`') in {full, full.rsplit(".", 1)[-1]}, f"Table name mismatch: {cid}")
        link = re.fullmatch(r"\[([^\]]+)\]\(([^)]+)\)", row[4])
        require(link is not None, f"Invalid source link: {cid}")
        label, href = link.groups()
        url = urlsplit(href)
        require(not url.scheme and not url.netloc and not url.query, f"Nonlocal source link: {cid}")
        target = (HERE / unquote(url.path)).resolve()
        require(target == (LEAN_DIR / entry["file"]).resolve(), f"Table target mismatch: {cid}")
        anchor = re.fullmatch(r"L([1-9]\d*)", url.fragment)
        shown = re.fullmatch(r"([^/#]+\.lean)#L([1-9]\d*)", label)
        require(anchor and shown, f"Missing filename/line in source link: {cid}")
        require(shown[1] == Path(entry["file"]).name and shown[2] == anchor[1],
                f"Source link label mismatch: {cid}")
        require(int(anchor[1]) == line, f"Table/manifest line mismatch: {cid}")
        require(table_axioms(row[5]) == exp, f"Table axiom mismatch: {cid}")
        prefix = row[6].strip('`')
        require(re.fullmatch(r"[0-9a-f]{8,64}", prefix) and digest.startswith(prefix),
                f"Table receipt SHA-256 prefix mismatch: {cid}")
    require(set(by_id) == set(EXPECTED_ANCHORS),
            f"Reviewed anchor ID coverage mismatch: {set(EXPECTED_ANCHORS) ^ set(by_id)}")
    require(set(rows) == set(by_id), f"Table/citation ID coverage mismatch: {set(rows) ^ set(by_id)}")
    print(json.dumps({"status": "passed", "citations_verified": len(entries),
                      "python_optimize": sys.flags.optimize, "line_shifts": line_shifts,
                      "mode": "strict-lines+gate" if (args.strict_lines and args.gate) else ("strict-lines" if strict else "gate"),
                      "receipt_sha256": digest}, indent=2))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (RuntimeError, OSError, ValueError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)
