#!/usr/bin/env python3
"""Paper 11: source-bound receipt, complete theorem headers, and §6.2 citations.

Stdlib only; optimization-safe; never launches Lean or Lake or rewrites evidence.
Strict lines are the default. Gate mode permits line shifts and axiom reductions,
but still requires current source hashes, a current receipt digest, and unchanged
complete normalized headers. This checks citation integrity, not prose semantics
or external physics references; the Lean checker supplies kernel evidence.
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
LEAN_DIR = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection"
RECEIPT_PATH = LEAN_DIR / "causal-space-projection-verification.json"
CITATIONS_PATH = HERE / "citations.json"
PAPER_PATH = HERE / "paper11-complex-spaces-situations-and-projections.md"
PACKAGE = "CausalSpaceProjection"
EXPECTED_MODULES = {PACKAGE} | {f"{PACKAGE}.{name}" for name in (
    "ComplexNecessity", "RenouNetwork", "SpaceHierarchy",
    "ProjectionTaxonomy", "SituationalDiscrimination")}

# Reviewed Paper 11 §6.2 assignments; independent of the mutable manifest.
EXPECTED_ANCHORS: dict[str, tuple[str, str]] = {
    'P1.1': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.realRotGen_no_real_eigenvalue'),
    'P1.2': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.complex_generator_observable_bijection'),
    'P1.3': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.single_system_real_reproduces_complex'),
    'P1.4': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.single_system_real_probability_bounds'),
    'P1.5': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.finrank_realSymMat'),
    'P1.6': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.finrank_complexHermMat'),
    'P1.7': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.complex_unique_local_tomography_dim'),
    'P1.8': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.complex_local_tomography_holds'),
    'P1.9': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.complex_local_tomography_holds_effects'),
    'P1.10': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.real_local_tomography_fails_sigmaY_witness'),
    'P1.11': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.realBlindStates_povm_and_baseDist_one'),
    'P1.12': ('CausalSpaceProjection.ComplexNecessity', 'CausalSpaceProjection.single_source_chsh_real_attains_tsirelson'),
    'P2.1': ('CausalSpaceProjection.RenouNetwork', 'CausalSpaceProjection.postBobState_sum'),
    'P2.2': ('CausalSpaceProjection.RenouNetwork', 'CausalSpaceProjection.postBobState_posSemidef'),
    'P2.3': ('CausalSpaceProjection.RenouNetwork', 'CausalSpaceProjection.renou_network_le_six_sqrt_two'),
    'P2.4': ('CausalSpaceProjection.RenouNetwork', 'CausalSpaceProjection.renou_real_network_lt_six_sqrt_two'),
    'P2.5': ('CausalSpaceProjection.RenouNetwork', 'CausalSpaceProjection.renou_real_network_strictly_below_six_sqrt_two'),
    'P2.6': ('CausalSpaceProjection.RenouNetwork', 'CausalSpaceProjection.renou_complex_network_attains_six_sqrt_two'),
    'P2.7': ('CausalSpaceProjection.RenouNetwork', 'CausalSpaceProjection.renou_complex_strictly_beats_every_real_network'),
    'P3.1': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.causality_implies_no_signaling_effects'),
    'P3.2': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.classical_local_channel_no_signaling'),
    'P3.3': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.quantum_marginal_compatible_left'),
    'P3.4': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.quantum_local_channel_no_signaling'),
    'P3.5': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.quantum_purification_exists'),
    'P3.6': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.quantum_purification_unique_unitary'),
    'P3.7': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.classical_extreme_iff_dirac'),
    'P3.8': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.classical_mixed_no_purification'),
    'P3.9': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.purification_dichotomy_fair_coin'),
    'P3.10': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.wavefunction_basis_preserves_inner'),
    'P3.11': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.wavefunction_basis_lossless_traceDist'),
    'P3.12': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.hadamard_position_momentum_equiv'),
    'P3.13': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.isolated_no_privileged_basis'),
    'P3.14': ('CausalSpaceProjection.SpaceHierarchy', 'CausalSpaceProjection.coupling_breaks_basis_symmetry'),
    'P4.1': ('CausalSpaceProjection.SituationalDiscrimination', 'CausalSpaceProjection.operationalSplit_refutes_coarse_and_widening_separates'),
    'P4.2': ('CausalSpaceProjection.SituationalDiscrimination', 'CausalSpaceProjection.rung1_passive_prefix_vs_causal_intervention'),
    'P4.3': ('CausalSpaceProjection.SituationalDiscrimination', 'CausalSpaceProjection.rung2_classical_vs_quantum_four_criteria'),
    'P4.4': ('CausalSpaceProjection.SituationalDiscrimination', 'CausalSpaceProjection.rung3_real_vs_complex_quantum'),
    'P4.5': ('CausalSpaceProjection.SituationalDiscrimination', 'CausalSpaceProjection.rung4_quantum_vs_postquantum_gpt'),
    'P4.6': ('CausalSpaceProjection.SituationalDiscrimination', 'CausalSpaceProjection.rung5_pure_wavefunction_vs_open_mixed'),
    'P4.7': ('CausalSpaceProjection.SituationalDiscrimination', 'CausalSpaceProjection.rung6_isolated_basis_symmetry_vs_einselection'),
    'P5.1': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage1_unitary_projection_zero_loss'),
    'P5.2': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage2_partial_trace_collapses_distinguishability'),
    'P5.3': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage2_partial_trace_lossy_and_entropy_accounting'),
    'P5.4': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage3_pinching_idempotent_and_classical'),
    'P5.5': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage3_orthogonal_phase_collision'),
    'P5.6': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage3_biased_records_not_idempotent'),
    'P5.7': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage3_orthogonal_records_classical_interface'),
    'P5.8': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage4_luders_distance_and_coincidence'),
    'P5.9': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage4_strictly_separated_from_stage3_decoherence'),
    'P5.10': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage4_measurement_interpretation_firewall'),
    'P5.11': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage5_macro_mean_projection_hides_bimodal_peaks'),
    'P5.12': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage5_unified_two_projection_bridge'),
    'P5.13': ('CausalSpaceProjection.ProjectionTaxonomy', 'CausalSpaceProjection.stage5_bell_release_verbal_ceiling'),
    'P6.1': ('CausalSpaceProjection', 'CausalSpaceProjection.causalSpaceProjectionLaw_inhabited'),
    'P6.2': ('CausalSpaceProjection', 'CausalSpaceProjection.causal_space_projection_firewall1_prefix_wall'),
    'P6.3': ('CausalSpaceProjection', 'CausalSpaceProjection.causal_space_projection_firewall2_not_entails'),
    'P6.4': ('CausalSpaceProjection', 'CausalSpaceProjection.causal_space_projection_cannot_entail_target'),
}
REQUIRED_CHECKER_FILES = (
    "check_causal_space_projection.py", "test_causal_space_projection_tampers.py",
    "HeadlineContracts.lean",
)
MANDATORY_TAMPERS = frozenset("""lexical_injection forbidden_imports source_hygiene unused_variable_warning unreferenced_axiom_leak
    unused_kernel_premise environment_attribute environment_extern environment_implemented_by
    environment_unsafe char_literal_positive_control headline_type_drift
    missing_or_renamed_tamper_receipt check_only_receipt_mismatch positive_control
    real_local_tomography_wall renou_real_ceiling_wall classical_purification_wall
    partial_decoherence_idempotence_wall measurement_interpretation_firewall_wall
    evaluative_independence_wall""".split())

STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b")
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[\dA-Fa-f]{2}|u[\dA-Fa-f]{4}|[^\n]))'")
TOKEN = re.compile(r":=|[()[\]{}⟨⟩]|\b[\w']+(?:\.[\w']+)*\b", re.UNICODE)
DECL = re.compile(r"(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*theorem\s+([^\s:([{]+)")


def require(condition: object, message: str) -> None:
    if not condition:
        raise RuntimeError(f"PAPER11 VERIFICATION FAILURE: {message}")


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
    return ""  # Unreachable; keeps the return type explicit.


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
            "Receipt must cover exactly the five subject modules and root")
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
    require(counts["theorem"] >= 150, "Receipt must contain at least 150 authored theorems")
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
    # HeadlineContracts is a verification input, not a seventh authored module.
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
    require("Appendix B: Co-Evolution Formalization Feedback" not in text,
            "Working Appendix B remains")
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
        require(re.fullmatch(r"P[1-6]\.[1-9]\d*", cid), f"Invalid table ID: {cid}")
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
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--strict-lines", action="store_true", help="Exact lines (default).")
    mode.add_argument("--gate", action="store_true", help="Allow unchanged headers to shift lines.")
    args = parser.parse_args(argv)
    receipt = read_json(RECEIPT_PATH)
    sources = verify_receipt(receipt)
    citations = read_json(CITATIONS_PATH)
    digest = sha256_file(RECEIPT_PATH)
    require(citations.get("receipt_sha256") == digest, "Citation receipt SHA-256 drift")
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
        require(isinstance(cid, str) and re.fullmatch(r"P[1-6]\.[1-9]\d*", cid), f"Invalid ID: {cid}")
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
        require(not (got - exp) if args.gate else got == exp, f"Axiom mismatch/regression: {cid}")
        raw, line = sources[mod], entry["line"]
        require(type(line) is int and line > 0, f"Invalid citation line: {cid}")
        matches = [m for m in DECL.finditer(mask_lean(raw))
                   if full == m[1] or full.endswith("." + m[1])]
        require(len(matches) == 1, f"Missing/ambiguous theorem declaration: {full}")
        live_line = raw.count("\n", 0, matches[0].start()) + 1
        require(args.gate or live_line == line, f"Source line drift: {cid}: {line} -> {live_line}")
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
                      "mode": "gate" if args.gate else "strict-lines",
                      "receipt_sha256": digest}, indent=2))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (RuntimeError, OSError, ValueError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)
