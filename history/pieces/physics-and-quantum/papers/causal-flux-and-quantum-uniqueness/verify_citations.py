#!/usr/bin/env python3
"""Paper 17: source-bound receipt, complete theorem headers, claim terms, and §6.2 citations.

Stdlib only; optimization-safe (-B -O, zero assert gates); never launches Lean or
Lake or rewrites evidence. Supports --strict-lines, --gate, or both together
(when both are given, enforces strict line/axiom checks plus full gate checks).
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
LEAN_DIR = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness"
RECEIPT_PATH = LEAN_DIR / "quantum-uniqueness-verification.json"
CITATIONS_PATH = HERE / "citations.json"
PAPER_PATH = HERE / "paper-en.md"
PACKAGE = "QuantumUniqueness"
EXPECTED_MODULES = {PACKAGE} | {f"{PACKAGE}.{name}" for name in (
    "InformationCausality", "LocalOrthogonality", "BoxworldDynamicalTriviality",
    "EntropicObstruction", "BlochBallUniqueness")}

# Reviewed Paper 17 §6.2 assignments and claim terms; independent of the mutable manifest.
EXPECTED_ANCHORS: dict[str, tuple[str, str, tuple[str, ...]]] = {
    "P1.1": ("QuantumUniqueness.InformationCausality", "QuantumUniqueness.prBoxState_matches_prBoxTable", ("prBoxState", "prBoxTable.p")),
    "P1.2": ("QuantumUniqueness.InformationCausality", "QuantumUniqueness.depolarize_nsBox_isotropic", ("local", "shared-randomness", "isotropic")),
    "P1.3": ("QuantumUniqueness.InformationCausality", "QuantumUniqueness.vanDam_tree_bias_eq", ("i.i.d.", "bias-product", "(1 + E^n)/2")),
    "P1.4": ("QuantumUniqueness.InformationCausality", "QuantumUniqueness.log2_sub_binEnt_ge_half_sq", ("quadratic", "u^2/2", "binEnt")),
    "P1.5": ("QuantumUniqueness.InformationCausality", "QuantumUniqueness.depolarized_vanDam_ic_iff_tsirelson", ("depolarized", "SatisfiesDepolarizedVanDamIC", "2√2")),
    "P1.6": ("QuantumUniqueness.InformationCausality", "QuantumUniqueness.prBox_violates_depolarized_ic_at_depth_one", ("depolarized", "n = 1")),
    "P1.7": ("QuantumUniqueness.InformationCausality", "QuantumUniqueness.allcock_biased_box_passes_depolarized_ic_exceeds_uffink", ("Allcock-family", "allcockBiasedBox", "uniform marginals", "221/200")),
    "P2.1": ("QuantumUniqueness.LocalOrthogonality", "QuantumUniqueness.prBox_satisfies_lo1", ("LO₁", "≤ 1")),
    "P2.2": ("QuantumUniqueness.LocalOrthogonality", "QuantumUniqueness.prBox_two_copies_violates_lo2", ("LO₂", "lo2Clique", "5/4")),
    "P2.3": ("QuantumUniqueness.LocalOrthogonality", "QuantumUniqueness.isotropic_lo2_threshold", ("lo2Clique", "4/√5 - 1")),
    "P2.4": ("QuantumUniqueness.LocalOrthogonality", "QuantumUniqueness.tsirelson_satisfies_lo2_clique", ("Tsirelson", "lo2Clique", "≤ 1")),
    "P2.5": ("QuantumUniqueness.LocalOrthogonality", "QuantumUniqueness.quantum_projective_satisfies_lo", ("binary inputs", "binary outcomes", "LO")),
    "P2.6": ("QuantumUniqueness.LocalOrthogonality", "QuantumUniqueness.almost_quantum_lo_boundary_firewall", ("ParamIndep", "Std 3", "StaticLOAndTsirelson", "uniformBox")),
    "P2.7": ("QuantumUniqueness.LocalOrthogonality", "QuantumUniqueness.almost_quantum_static_law_cannot_separate", ("0-axiom", "ParamIndep", "hSat", "tag = false")),
    "P3.1": ("QuantumUniqueness.BoxworldDynamicalTriviality", "QuantumUniqueness.gbit_revAuto_is_d4", ("RevAuto", "D₄")),
    "P3.2": ("QuantumUniqueness.BoxworldDynamicalTriviality", "QuantumUniqueness.gbit_no_continuous_revAuto_path", ("continuous", "RevAuto", "constant")),
    "P3.3": ("QuantumUniqueness.BoxworldDynamicalTriviality", "QuantumUniqueness.gbitBip_every_effect_separable", ("16", "product rays")),
    "P3.4": ("QuantumUniqueness.BoxworldDynamicalTriviality", "QuantumUniqueness.gbitBip_revAuto_preserves_zeroRayCount", ("RevAuto", "zeroRayCount")),
    "P3.5": ("QuantumUniqueness.BoxworldDynamicalTriviality", "QuantumUniqueness.gbitBip_no_reversible_entangling_gate", ("product vertex", "prBoxState")),
    "P3.6": ("QuantumUniqueness.BoxworldDynamicalTriviality", "QuantumUniqueness.gbitBip_no_product_to_nonlocal_chsh", ("separability", "≤ 2")),
    "P3.7": ("QuantumUniqueness.BoxworldDynamicalTriviality", "QuantumUniqueness.quantum_has_reversible_entangling_gate", ("(I ⊗ H) * CZ", "bellPhiPlus")),
    "P4.1": ("QuantumUniqueness.EntropicObstruction", "QuantumUniqueness.prBox_pure_state_nonzero_measEnt", ("CHSH", "product settings", "log 2")),
    "P4.2": ("QuantumUniqueness.EntropicObstruction", "QuantumUniqueness.no_consistent_causal_entropy_on_prBox", ("Short–Wehner", "Al-Safi–Short", "ConsistentCausalEntropyOnPRBox")),
    "P4.3": ("QuantumUniqueness.EntropicObstruction", "QuantumUniqueness.prBox_joint_dist_contradiction", ("counterfactual", "ClassicalJointPRDist")),
    "P4.4": ("QuantumUniqueness.EntropicObstruction", "QuantumUniqueness.quantum_satisfies_causal_entropy_balance", ("QuantumL3", "Reeb–Wolf", "einselection")),
    "P5.1": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.ballGPT_self_dual", ("Lorentz cone", "self-dual")),
    "P5.2": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.ballGPT_orthogonal_pure_transitive", ("Householder", "transitivity")),
    "P5.3": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.ballGPT_continuous_reversible_ge_two", ("SO(2)", "(1, 2)")),
    "P5.4": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.ballGPT_one_iso_classicalBit", ("D = 1", "classicalBaseNormSpace")),
    "P5.5": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.ballGPT_two_iso_realRebit", ("D = 2", "realQuantumBaseNormSpace")),
    "P5.6": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.ballGPT_three_iso_complexQubit", ("D = 3", "quantumBaseNormSpace")),
    "P5.7": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.ballBip_pairing_unique", ("1 ≤ D", "ballBipInner D")),
    "P5.8": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.selfDual_ballBip_epr_forces_D_eq_three", ("local-tomography", "self-dual", "D = 3")),
    "P5.9": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.selfDual_ansatz_epr_candidate_forces_D_eq_three", ("IsSelfDualAnsatzEPRCandidate", "D = 3")),
    "P5.10": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.selfDual_bilinear_epr_forces_D_eq_three", ("1 ≤ D", "bilinear", "D = 3")),
    "P5.11": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.ballBip_D3_bell_basis_orthonormal", ("4-vector Gram", "BallBip 3")),
    "P5.12": ("QuantumUniqueness.BlochBallUniqueness", "QuantumUniqueness.ballBip_D3_chiral_exclusion", ("+I", "-I", "-1/2")),
    "P6.1": ("QuantumUniqueness", "QuantumUniqueness.quantumUniquenessLaw_inhabited", ("unpadded", "QuantumUniquenessLaw", "inhabited")),
    "P6.2": ("QuantumUniqueness", "QuantumUniqueness.quantumUniquenessLaw_forces_tsirelson_and_dim", ("QuantumUniquenessLaw", "2√2", "ballDim = 3")),
    "P6.3": ("QuantumUniqueness", "QuantumUniqueness.quantumUniquenessLaw_iso_lo2_clique", ("QuantumUniquenessLaw", "lo2Clique", "≤ 1")),
    "P6.4": ("QuantumUniqueness", "QuantumUniqueness.quantumUniquenessLaw_preserves_gbit_separability", ("QuantumUniquenessLaw", "separability")),
    "P6.5": ("QuantumUniqueness", "QuantumUniqueness.quantumUniquenessLaw_forbids_dim_four", ("QuantumUniquenessLaw", "ballDim = 4")),
    "P6.6": ("QuantumUniqueness", "QuantumUniqueness.quantumUniquenessLaw_forbids_prBox_state", ("QuantumUniquenessLaw", "prBoxState")),
    "P6.7": ("QuantumUniqueness", "QuantumUniqueness.prBox_inadmissible_under_uniqueness_law", ("prBoxTable", "prBoxState")),
    "P6.8": ("QuantumUniqueness", "QuantumUniqueness.prBox_joint_ic_and_entropy_refutation", ("depolarized", "Short–Wehner")),
    "P6.9": ("QuantumUniqueness", "QuantumUniqueness.empirical_prefix_monitor_sound_never_certifies", ("EmpiricalPrefixMonitor", "exact-table", "some true")),
    "P6.10": ("QuantumUniqueness", "QuantumUniqueness.quantum_uniqueness_firewall1_prefix_wall", ("T + 1", "uniformBoxTrace", "prReleaseTrace", "AlwaysDepolarizedIC")),
    "P6.11": ("QuantumUniqueness", "QuantumUniqueness.quantum_uniqueness_open_frontier_wall", ("0-axiom", "ParamIndep", "`d`-blind")),
    "P6.12": ("QuantumUniqueness", "QuantumUniqueness.quantum_uniqueness_firewall_not_entails", ("QuantumUniquenessLaw", "Becoming.Unrestricted")),
    "P6.13": ("QuantumUniqueness", "QuantumUniqueness.quantum_uniqueness_param_indep_firewall", ("QuantumUniquenessLaw", "ParamIndep", "counter-value")),
}

REQUIRED_CHECKER_FILES = (
    "check_quantum_uniqueness.py",
    "test_quantum_uniqueness_tampers.py",
    "HeadlineContracts.lean",
)
MANDATORY_TAMPERS = frozenset("""almost_quantum_static_separation_wall bloch_ball_dim4_epr_wall
    boxworld_reversible_entangling_wall bundle_field_drop char_literal_positive_control
    check_only_receipt_mismatch def_mutation_ballepr_zero def_mutation_prbox_uniform
    environment_attribute environment_extern environment_implemented_by environment_unsafe
    evaluative_independence_wall forbidden_imports frozen_paper_catalog_guard
    gate3a_empty_firewall2_rejected gate3b_law_trivial_field_rejected
    gate3b_prop_bundle_without_param_rejected gate3b_tuple_conjunction_rejected
    headline_type_drift lexical_injection missing_or_renamed_tamper_receipt
    positive_control pr_box_entropy_wall pr_box_ic_wall pr_box_lo2_wall source_hygiene
    uniqueness_law_dim4_wall unreferenced_axiom_leak unused_kernel_premise
    unused_variable_warning""".split())
EXPECTED_ZERO_AXIOM_THEOREMS = frozenset({
    "QuantumUniqueness.almost_quantum_static_law_cannot_separate",
    "QuantumUniqueness.quantum_uniqueness_open_frontier_wall",
})
FORBIDDEN_CLAIM_PATTERNS: tuple[str, ...] = (
    r"permits.*ballDim\s*=\s*4",
    r"allows.*dim\s*=\s*4",
    r"fixes every state",
    r"constructs.*\\tilde\{Q\}",
    r"derives.*Bloch",
    r"permits\s+prBox",
)
FORBIDDEN_MANUSCRIPT_TOKENS: tuple[str, ...] = (
    "[" + "TBD",
    "TBD" + "_",
    "paper" + "16",
    "Paper " + "16",
    "Masanes–" + "Galley–Müller 2014",
    "Causal" + "InfoFlux",
    "FiveRegime" + "FunnelWitness",
    "QuantumQubit" + "Realization",
)

STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b")
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[\dA-Fa-f]{2}|u[\dA-Fa-f]{4}|[^\n]))'")
TOKEN = re.compile(r":=|[()[\]{}⟨⟩]|\b[\w']+(?:\.[\w']+)*\b", re.UNICODE)
DECL = re.compile(r"(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*theorem\s+([^\s:([{]+)")


def require(condition: object, message: str) -> None:
    if not condition:
        raise RuntimeError(f"PAPER17 VERIFICATION FAILURE: {message}")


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
    require(receipt.get("headline_contract_count") == 78, "Expected 78 direct headline contracts")
    require(receipt.get("projection_contract_count") == 1, "Expected 1 bundle projection contract")
    gates = receipt.get("anti_drift_gates")
    require(isinstance(gates, dict), "Missing anti_drift_gates")
    require(gates.get("gate2_underscore_premises") == 0, "Anti-drift gate2 nonzero")
    require(gates.get("gate3a_empty_firewall2") == 0, "Anti-drift gate3a nonzero")
    require(gates.get("gate3b_law_trivial_field_violations") == 0, "Anti-drift gate3b_law_trivial_field nonzero")
    require(gates.get("gate3b_prop_bundle_violations") == 0, "Anti-drift gate3b_prop_bundle nonzero")
    require(gates.get("gate3b_tuple_conjunctions") == 0, "Anti-drift gate3b nonzero")
    require(gates.get("gate4_scope_valid") is True, "Anti-drift gate4 not valid")
    zax = receipt.get("zero_axiom_theorems")
    require(isinstance(zax, list) and set(zax) == EXPECTED_ZERO_AXIOM_THEOREMS,
            "Unexpected zero_axiom_theorems set in receipt")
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
            "Receipt must cover exactly the 31 mandatory tamper/mutation controls")
    require(all(status == "passed" for status in tests.values()), "Failed tamper control")
    counts = receipt.get("counts")
    require(isinstance(counts, dict), "Missing receipt counts")
    for kind in ("theorem", "def", "type"):
        values = [m.get(f"authored_{kind}_count") for m in modules.values()]
        require(all(type(n) is int and n >= 0 for n in values),
                f"Invalid authored {kind} counts")
        require(type(counts.get(kind)) is int and counts[kind] == sum(values),
                f"Receipt {kind} count mismatch")
    require(counts["theorem"] == 227 and counts["def"] == 114 and counts["type"] == 7,
            f"Unexpected declaration totals: {counts}")
    require(gates.get("scanned_theorems") == counts["theorem"],
            "scanned_theorems does not match authored theorem total")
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
    for token in FORBIDDEN_MANUSCRIPT_TOKENS:
        require(token not in text, f"Forbidden manuscript token in paper-en.md: {token!r}")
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
        if not cells or cells[0].strip("`") in {"ID", "---"}:
            continue
        require(len(cells) == 7, f"Malformed §6.2 row: {line}")
        cid = cells[0].strip("`")
        require(re.fullmatch(r"P[1-6]\.[1-9]\d*", cid), f"Invalid table ID: {cid}")
        require(cid not in rows, f"Duplicate table ID: {cid}")
        require(all(c and "—" not in c for c in cells[3:]), f"Unfilled verification columns: {cid}")
        rows[cid] = cells
    require(rows, "Empty §6.2 table")
    return rows


def table_axioms(label: str) -> set[str]:
    label = label.strip("`").strip()
    if label == "Std 3":
        return STANDARD_AXIOMS.copy()
    names = re.findall(r"Classical\.choice|Quot\.sound|propext", label)
    residue = re.sub(r"Classical\.choice|Quot\.sound|propext", "", label)
    require(not re.sub(r"""[\s,\[\]{}'"]""", "", residue), f"Invalid table axiom label: {label}")
    require(names or label in {"[]", "{}"}, f"Empty axiom label: {label}")
    return axiom_set(names, "§6.2")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strict-lines", action="store_true", help="Enforce exact source lines and axioms.")
    parser.add_argument("--gate", action="store_true", help="Run collection gate checks (permits line shifts unless --strict-lines is also passed).")
    args = parser.parse_args(argv)
    strict_mode = args.strict_lines or not args.gate
    receipt = read_json(RECEIPT_PATH)
    sources = verify_receipt(receipt)
    citations = read_json(CITATIONS_PATH)
    require(citations.get("paper") == "paper17", f"Expected citations paper=paper17, got {citations.get('paper')!r}")
    digest = sha256_file(RECEIPT_PATH)
    require(citations.get("receipt_sha256") == digest, "Citation receipt SHA-256 drift")
    require(citations.get("forbidden_claim_patterns") == list(FORBIDDEN_CLAIM_PATTERNS),
            "Citation manifest forbidden_claim_patterns drift")
    forbidden_res = [re.compile(pat, re.IGNORECASE) for pat in FORBIDDEN_CLAIM_PATTERNS]
    entries = citations.get("anchors")
    require(isinstance(entries, list) and entries, "Missing/empty citation anchors")
    for path in (PAPER_PATH, HERE / "README.md", HERE / "companion/REFEREE-AUDIT-LOG.md"):
        require(path.is_file(), f"Missing companion or manuscript: {path}")
    rows = parse_paper_table(PAPER_PATH.read_text(encoding="utf-8"))
    by_id, seen_names, line_shifts = {}, set(), 0
    fields = {"id", "full_name", "module", "file", "line", "axioms", "header_signature", "required_claim_terms"}
    for entry in entries:
        require(isinstance(entry, dict) and fields <= entry.keys(), "Incomplete citation entry")
        cid, full, mod = entry["id"], entry["full_name"], entry["module"]
        require(isinstance(cid, str) and re.fullmatch(r"P[1-6]\.[1-9]\d*", cid), f"Invalid ID: {cid}")
        require(cid not in by_id, f"Duplicate citation ID: {cid}")
        require(cid in EXPECTED_ANCHORS, f"Unexpected citation ID: {cid}")
        exp_mod, exp_full, exp_terms = EXPECTED_ANCHORS[cid]
        require((mod, full) == (exp_mod, exp_full), f"Reviewed anchor assignment mismatch: {cid}")
        terms = entry["required_claim_terms"]
        require(isinstance(terms, list) and terms and all(isinstance(t, str) and t for t in terms),
                f"Invalid required_claim_terms: {cid}")
        require(set(exp_terms) <= set(terms), f"Missing frozen claim terms in citations.json: {cid}")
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
        require(got == exp if strict_mode else not (got - exp), f"Axiom mismatch/regression: {cid}")
        require((exp == set()) == (full in EXPECTED_ZERO_AXIOM_THEOREMS),
                f"Zero-axiom pin mismatch in citations.json for {cid}: {full}")
        require((got == set()) == (full in EXPECTED_ZERO_AXIOM_THEOREMS),
                f"Zero-axiom pin mismatch in receipt for {cid}: {full}")
        raw, line = sources[mod], entry["line"]
        require(type(line) is int and line > 0, f"Invalid citation line: {cid}")
        matches = [m for m in DECL.finditer(mask_lean(raw))
                   if full == m[1] or full.endswith("." + m[1])]
        require(len(matches) == 1, f"Missing/ambiguous theorem declaration: {full}")
        live_line = raw.count("\n", 0, matches[0].start()) + 1
        require((not strict_mode) or live_line == line, f"Source line drift: {cid}: {line} -> {live_line}")
        line_shifts += live_line != line
        require(extract_complete_header_signature(raw, live_line) == entry["header_signature"],
                f"Complete header signature mismatch: {cid}")
        require(cid in rows, f"Missing §6.2 row: {cid}")
        row = rows[cid]
        prop_text = row[1].replace("\\|", "|")
        for rx in forbidden_res:
            require(rx.search(prop_text) is None,
                    f"Forbidden claim pattern {rx.pattern!r} matched §6.2 proposition {cid}: {prop_text!r}")
        for term in set(exp_terms) | set(terms):
            require(term in prop_text, f"Claim term {term!r} missing from §6.2 proposition {cid}: {prop_text!r}")
        require(row[3].strip("`") in {full, full.rsplit(".", 1)[-1]}, f"Table name mismatch: {cid}")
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
        prefix = row[6].strip("`")
        require(re.fullmatch(r"[0-9a-f]{8,64}", prefix) and digest.startswith(prefix),
                f"Table receipt SHA-256 prefix mismatch: {cid}")
    require(set(by_id) == set(EXPECTED_ANCHORS),
            f"Reviewed anchor ID coverage mismatch: {set(EXPECTED_ANCHORS) ^ set(by_id)}")
    require(set(rows) == set(by_id), f"Table/citation ID coverage mismatch: {set(rows) ^ set(by_id)}")
    mode_label = "strict-lines+gate" if (args.strict_lines and args.gate) else (
        "gate" if args.gate else "strict-lines")
    print(json.dumps({"status": "passed", "citations_verified": len(entries),
                      "python_optimize": sys.flags.optimize, "line_shifts": line_shifts,
                      "mode": mode_label, "receipt_sha256": digest}, indent=2))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (RuntimeError, OSError, ValueError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)
