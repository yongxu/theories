#!/usr/bin/env python3
"""-O-safe cross-trilogy citation & receipt verifier for Paper 14 (`EA4`: `EA1 + EA2 + EA3`).

Delegates CommonMark+GFM parsing, link verification, and Lean header/mask parsing
to `papers/paperkit/` while preserving all Paper 14 invariants and test exports.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from papers.paperkit import lean as paperkit_lean  # noqa: E402
from papers.paperkit import markdown as paperkit_md  # noqa: E402

LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
PAPER_PATH = HERE / "paper-zh.md"
CITATIONS_PATH = HERE / "citations.json"
AUDIT_LOG_PATH = HERE / "companion/REFEREE-AUDIT-LOG.md"
OVERVIEW_ZH = REPO_ROOT / "theories/becoming/topics/FROM-AFFECT-TO-LIVING-DANCE.zh.md"
OVERVIEW_EN = REPO_ROOT / "theories/becoming/topics/FROM-AFFECT-TO-LIVING-DANCE.md"

EXPECTED_TOOLCHAIN = paperkit_lean.EXPECTED_TOOLCHAIN
EXPECTED_ROW = "EA4"
STANDARD_AXIOMS = paperkit_lean.STANDARD_AXIOMS

PACKAGE_SPECS: dict[str, dict[str, object]] = {
    "EA1": {
        "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/affective-attractors-verification.json",
        "core": "AffectiveAttractorsCore",
        "phase": "AffectiveAttractorsPhaseTransitions",
        "subdir": "affective-attractors",
        "expected_core_theorems": 27,
        "expected_phase_theorems": 10,
        "expected_total_theorems": 37,
    },
    "EA2": {
        "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/cognitive-attractors-verification.json",
        "core": "CognitiveAttractorsCore",
        "phase": "CognitiveAttractorsPhaseTransitions",
        "subdir": "cognitive-attractors",
        "expected_core_theorems": 26,
        "expected_phase_theorems": 12,
        "expected_total_theorems": 38,
    },
    "EA3": {
        "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/interconnected-becoming-verification.json",
        "core": "InterconnectedBecomingCore",
        "phase": "InterconnectedBecomingPhaseTransitions",
        "subdir": "interconnected-becoming",
        "expected_core_theorems": 28,
        "expected_phase_theorems": 10,
        "expected_total_theorems": 38,
    },
}

EXPECTED_ANCHOR_BINDING: dict[str, tuple[str, str, str]] = {
    "S1.1": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.scalar_valence_insufficient_for_crossed_regimes"),
    "S1.2": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.affective_mode_bank_sweet_spot"),
    "S1.3": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.inhibitory_affect_pause_rescues_where_reflex_crashes"),
    "S1.4": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.guilt_vs_toxic_shame_exact_separation"),
    "S1.5": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.affective_proxy_addiction_locks_outliving_loss"),
    "S1.6": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.affective_conflict_three_way_zhige_separation"),
    "S1.7": ("EA1", "AffectiveAttractorsCore", "AffectiveAttractors.empathy_widening_via_standpoint_invariant"),
    "S1.8": ("EA1", "AffectiveAttractorsPhaseTransitions", "AffectiveAttractorsDynamics.affective_bistable_trust_hysteresis"),
    "S1.9": ("EA1", "AffectiveAttractorsPhaseTransitions", "AffectiveAttractorsDynamics.affective_escalation_vs_damped_zhige_dichotomy"),
    "S1.10": ("EA1", "AffectiveAttractorsPhaseTransitions", "AffectiveAttractorsDynamics.play_curiosity_probing_vs_passive_blindness"),
    "S2.1": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.joy_vs_craving_ratchet_three_way_separation"),
    "S2.2": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.positional_score_prefers_sabotage_over_mutual_growth"),
    "S2.3": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.emulation_vs_malicious_envy_three_way_separation"),
    "S2.4": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.egocentric_tom0_blinds_false_belief_coordination"),
    "S2.5": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.tom_nesting_depth_sweet_spot"),
    "S2.6": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.paranoia_vs_open_inquiry_three_way_separation"),
    "S2.7": ("EA2", "CognitiveAttractorsCore", "CognitiveAttractors.machiavellian_tom_accuracy_never_entails_care"),
    "S2.8": ("EA2", "CognitiveAttractorsPhaseTransitions", "CognitiveAttractorsDynamics.hedonic_ratchet_vs_bounded_sufficiency_dichotomy"),
    "S2.9": ("EA2", "CognitiveAttractorsPhaseTransitions", "CognitiveAttractorsDynamics.red_queen_positional_arms_race_dichotomy"),
    "S2.10": ("EA2", "CognitiveAttractorsPhaseTransitions", "CognitiveAttractorsDynamics.tom_paranoia_spiral_vs_damped_mentalizing_dichotomy"),
    "S3.1": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.non_self_boundary_relativity_and_whole_collapse"),
    "S3.2": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.cognitive_boundary_covers_feeders_and_refutes_blindspot"),
    "S3.3": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.local_tom_vs_causal_interdependence_duality"),
    "S3.4": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.collapse_stasis_dance_three_way_separation"),
    "S3.5": ("EA3", "InterconnectedBecomingPhaseTransitions", "InterconnectedBecomingDynamics.coupled_extraction_vs_cooperation_dichotomy"),
    "S3.6": ("EA3", "InterconnectedBecomingPhaseTransitions", "InterconnectedBecomingDynamics.monoculture_vs_diverse_dance_phase_transition"),
    "S4.1": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.reexam_joy_static_sufficiency_vs_generative_dance"),
    "S4.2": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.reexam_costless_envy_sabotage_backfires_under_interdependence"),
    "S4.3": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.reexam_closed_channel_severs_dance_synchronization"),
    "S4.4": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.reexam_nonself_preserves_dancer_vs_unbounded_transfer_collapse"),
    "S5.1": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.causal_dependence_three_way_exhaustive_partition"),
    "S5.2": ("EA3", "InterconnectedBecomingPhaseTransitions", "InterconnectedBecomingDynamics.horizon_discount_phase_boundary_iff"),
    "S5.3": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.regime3_uncoupled_and_retired_feeder_limit"),
    "S5.4": ("EA3", "InterconnectedBecomingPhaseTransitions", "InterconnectedBecomingDynamics.continuous_downstream_firewall_not_entails"),
    "S5.5": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.regime4_finite_uncoupling_never_certifies_irrelevance"),
    "S5.6": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.exact_seat_of_shengsheng_boundary_invariance"),
    "S5.7": ("EA3", "InterconnectedBecomingCore", "InterconnectedBecoming.interconnected_becoming_complete_picture_master_theorem"),
    "S5.8": ("EA3", "InterconnectedBecomingPhaseTransitions", "InterconnectedBecomingDynamics.interconnected_becoming_phase_transitions_master_synthesis"),
}

EXPECTED_IDS: tuple[str, ...] = tuple(EXPECTED_ANCHOR_BINDING.keys())

_parse_blocks = paperkit_md._parse_blocks
_strip_bq_prefix = paperkit_md._strip_bq_prefix
_parse_lean_file_decls = paperkit_lean.parse_lean_file_decls
_split_source_lines = paperkit_lean.split_source_lines
sha256_file = paperkit_lean.sha256_file


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PAPER14 VERIFICATION FAILURE: {msg}")


def strip_lean_comments(src: str, *, strip_strings: bool = True) -> str:
    return paperkit_lean.mask(src, mask_strings=strip_strings, strict=True, error_cls=RuntimeError)


def extract_complete_header_signature(raw_src: str, start_line_1based: int) -> str:
    return paperkit_lean.header_signature(
        raw_src,
        start_line_1based,
        allow_where=False,
        allow_equation=False,
        strict_delims=False,
        error_cls=RuntimeError,
    )


def build_lean_decl_index(
    sources: dict[tuple[str, str], str],
    receipts_data: dict[str, dict],
    lean_root: Path,
) -> dict[str, set[tuple[Path, int]]]:
    decl_index: dict[str, set[tuple[Path, int]]] = defaultdict(set)
    for (pkg, mod_key), raw in sources.items():
        fpath = (lean_root / receipts_data[pkg]["modules"][mod_key]["file"]).resolve()
        for ln, (short_name, full_name) in _parse_lean_file_decls(raw).items():
            decl_index[short_name].add((fpath, ln))
            parts = full_name.split(".")
            for k in range(len(parts) - 1):
                decl_index[".".join(parts[k:])].add((fpath, ln))
    return dict(decl_index)


def parse_markdown_document(
    md_text: str,
    *,
    strict_canonical: bool = True,
    doc_name: str = "<markdown>",
) -> dict:
    orig_strip = paperkit_md._strip_bq_prefix
    if _strip_bq_prefix is not orig_strip:
        return paperkit_md.parse_markdown_document(
            md_text,
            strict_canonical=strict_canonical,
            doc_name=doc_name,
            require_fn=require,
            parse_blocks_fn=_parse_blocks,
            strip_bq_prefix_fn=_strip_bq_prefix,
        )
    return paperkit_md.parse_markdown_document(
        md_text,
        strict_canonical=strict_canonical,
        doc_name=doc_name,
        require_fn=require,
        parse_blocks_fn=_parse_blocks,
    )


def parse_paper_audit_table(
    paper_text: str,
    *,
    parsed_doc: dict | None = None,
    strict_canonical: bool = True,
) -> dict[str, dict]:
    doc = (
        parsed_doc
        if parsed_doc is not None
        else parse_markdown_document(paper_text, strict_canonical=strict_canonical, doc_name="paper-zh.md")
    )
    sec8_exists = any(
        lvl == 2 and re.match(r"^8\.[ \t]+.*Audit Table", htext) is not None
        for lvl, htext in doc["headings"]
    )
    require(sec8_exists, "Missing visible paper section 8 Audit Table")
    tables = [
        tbl
        for tbl in doc["section_tables"]
        if tbl["section_h2"] is not None and re.match(r"^8\.[ \t]+.*Audit Table", tbl["section_h2"]) is not None
    ]
    require(bool(tables), "Missing rendered GFM table in section 8 Audit Table")

    rows: dict[str, dict] = {}
    for tbl in tables:
        for parsed_row in tbl["rows"]:
            if len(parsed_row) != 6:
                continue
            cid = paperkit_md._rendered_label(parsed_row[0][0])
            if not re.fullmatch(r"S[0-9]+\.[0-9]+", cid):
                continue
            pkg = paperkit_md._rendered_label(parsed_row[1][0])
            require(
                re.fullmatch(r"EA[123]", pkg) is not None,
                f"Malformed citation row in section 8 (package {pkg!r}): {parsed_row[1][0]!r}",
            )
            full_name = paperkit_md._rendered_label(parsed_row[2][0])
            require(bool(full_name), f"Malformed citation row in section 8 (empty name) for {cid}")
            ax_label = paperkit_md._rendered_label(parsed_row[3][0])
            require(bool(ax_label), f"Malformed citation row in section 8 (empty axioms) for {cid}")
            src_links = parsed_row[4][1]
            require(
                len(src_links) == 1,
                f"Expected exactly 1 rendered hyperlink in §8 row {cid} source cell, got {len(src_links)}: {parsed_row[4][0]!r}",
            )
            raw_link_label, link_href = src_links[0]
            link_text = paperkit_md._rendered_label(raw_link_label)
            summary = paperkit_md._rendered_label(parsed_row[5][0])
            require(cid not in rows, f"Duplicate ID {cid} in paper §8 Audit Table")
            require(bool(summary.strip()), f"Empty summary cell in §8 row {cid}")
            require("#" in link_href, f"Missing #L<line> anchor in §8 row {cid}: {link_href}")
            _rel_part, frag_part = link_href.split("#", 1)
            line_m = re.fullmatch(r"L([1-9][0-9]*)", frag_part)
            require(line_m is not None, f"Malformed #L<line> anchor in §8 row {cid}: {link_href}")
            rows[cid] = {
                "package": pkg,
                "full_name": full_name,
                "ax_label": ax_label,
                "link_text": link_text,
                "link_href": link_href,
                "frag": frag_part,
                "line": int(line_m.group(1)),
                "summary": summary.strip(),
            }
    return rows


def verify_markdown_links(
    md_path: Path,
    by_id: dict[str, dict] | None = None,
    lean_root: Path | None = None,
    *,
    decl_index: dict[str, set[tuple[Path, int]]] | None = None,
    min_lean_links: int = 0,
    parsed_doc: dict | None = None,
    strict_canonical: bool = True,
    repo_root: Path | None = None,
) -> int:
    return paperkit_md.verify_markdown_links(
        md_path,
        by_id=by_id,
        lean_root=lean_root,
        decl_index=decl_index,
        min_lean_links=min_lean_links,
        parsed_doc=parsed_doc,
        strict_canonical=strict_canonical,
        repo_root=repo_root,
        require_fn=require,
    )


def axiom_tag_for(axs: list[str]) -> str:
    if axs == []:
        return "[]"
    require(
        set(axs) == STANDARD_AXIOMS,
        f"Unexpected non-empty axiom subset for Std 3 label (expected exact 3 standard axioms): {axs}",
    )
    return "Std 3"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--strict-lines", action="store_true", default=True)
    ap.add_argument("--gate", action="store_true", default=False)
    _args = ap.parse_args(argv)

    require(CITATIONS_PATH.exists(), f"Missing citations {CITATIONS_PATH}")
    require(PAPER_PATH.exists(), f"Missing paper {PAPER_PATH}")
    require((HERE / "README.md").exists(), "Missing README.md")
    require(AUDIT_LOG_PATH.exists(), "Missing companion/REFEREE-AUDIT-LOG.md")
    require(OVERVIEW_ZH.exists(), f"Missing bilingual overview {OVERVIEW_ZH}")
    require(OVERVIEW_EN.exists(), f"Missing bilingual overview {OVERVIEW_EN}")

    citations = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(
        citations.get("toolchain") == EXPECTED_TOOLCHAIN,
        f"citations.json toolchain mismatch: {citations.get('toolchain')!r} != {EXPECTED_TOOLCHAIN!r}",
    )
    require(
        citations.get("row") == EXPECTED_ROW,
        f"citations.json row mismatch: {citations.get('row')!r} != {EXPECTED_ROW!r}",
    )
    require(
        set(citations.get("receipts", {}).keys()) == set(PACKAGE_SPECS.keys()),
        "citations.json must bind exactly EA1, EA2, EA3 receipts",
    )

    receipts_data: dict[str, dict] = {}
    sources: dict[tuple[str, str], str] = {}
    receipt_shas: dict[str, str] = {}

    for pkg, spec in PACKAGE_SPECS.items():
        rrel = str(spec["receipt"])
        rpath = REPO_ROOT / rrel
        require(rpath.exists(), f"Missing receipt for {pkg}: {rpath}")
        live_rsha = sha256_file(rpath)
        receipt_shas[pkg] = live_rsha

        cit_rec = citations["receipts"][pkg]
        require(cit_rec.get("receipt_file") == rrel, f"citations.json receipt_file mismatch for {pkg}")
        require(cit_rec.get("receipt_sha256") == live_rsha, f"citations.json receipt_sha256 drift for {pkg}")

        rec = json.loads(rpath.read_text(encoding="utf-8"))
        require(rec.get("status") == "passed", f"{pkg} receipt status != passed")
        require(
            rec.get("toolchain") == EXPECTED_TOOLCHAIN,
            f"{pkg} receipt toolchain mismatch: {rec.get('toolchain')!r}",
        )
        require(rec.get("python_optimize") is True, f"{pkg} receipt not generated under -O")
        require(rec.get("frozen_paths_checked_untouched") is True, f"{pkg} receipt missing frozen_paths_checked_untouched")
        require(rec.get("tampers_checked") is True, f"{pkg} receipt missing tampers_checked")

        core_key = str(spec["core"])
        phase_key = str(spec["phase"])
        subdir = str(spec["subdir"])
        require(set(rec["modules"]) == {core_key, phase_key}, f"{pkg} receipt module set mismatch")

        core_mod = rec["modules"][core_key]
        phase_mod = rec["modules"][phase_key]
        require(
            core_mod.get("authored_theorem_count") == len(core_mod.get("authored_theorems", {}))
            and core_mod["authored_theorem_count"] == spec["expected_core_theorems"],
            f"{pkg} Core theorem count mismatch",
        )
        require(
            phase_mod.get("authored_theorem_count") == len(phase_mod.get("authored_theorems", {}))
            and phase_mod["authored_theorem_count"] == spec["expected_phase_theorems"],
            f"{pkg} PhaseTransitions theorem count mismatch",
        )
        require(
            rec.get("total_authored_theorems") == core_mod["authored_theorem_count"] + phase_mod["authored_theorem_count"]
            and rec.get("total_authored_theorems") == spec["expected_total_theorems"],
            f"{pkg} total theorem count mismatch",
        )
        require(
            cit_rec.get("total_authored_theorems") == spec["expected_total_theorems"],
            f"citations.json theorem count mismatch for {pkg}",
        )

        require(
            core_mod["authored_union_axioms"] == [],
            f"{pkg} Core authored axioms non-empty: {core_mod['authored_union_axioms']}",
        )
        require(
            set(phase_mod["authored_union_axioms"]).issubset(STANDARD_AXIOMS),
            f"{pkg} PhaseTransitions non-standard axioms: {phase_mod['authored_union_axioms']}",
        )

        for mod_key in (core_key, phase_key):
            mod_info = rec["modules"][mod_key]
            require(mod_info["file"] == f"{subdir}/{mod_key}.lean", f"Unexpected source path for {pkg}/{mod_key}")
            fpath = LEAN_ROOT / mod_info["file"]
            require(fpath.exists(), f"Missing Lean file {fpath}")
            live_sha = sha256_file(fpath)
            require(live_sha == mod_info["sha256"], f"SHA-256 drift in {pkg}/{mod_key}")
            raw = fpath.read_text(encoding="utf-8")
            cleaned = strip_lean_comments(raw, strip_strings=True)
            require(paperkit_lean.FORBIDDEN_TOKENS_RE.search(cleaned) is None, f"Forbidden token in {fpath.name}")
            sources[(pkg, mod_key)] = raw

        receipts_data[pkg] = rec

    entries = citations["anchors"]
    require(len(entries) == len(EXPECTED_IDS), f"Expected {len(EXPECTED_IDS)} anchors, got {len(entries)}")

    seen_ids: set[str] = set()
    seen_names: set[str] = set()
    by_id: dict[str, dict] = {}
    for entry in entries:
        cid = entry["id"]
        pkg = entry["package"]
        mod_key = entry["module"]
        full_name = entry["full_name"]
        require(cid in EXPECTED_ANCHOR_BINDING, f"Unexpected citation id {cid}")
        require(
            (pkg, mod_key, full_name) == EXPECTED_ANCHOR_BINDING[cid],
            f"ID binding drift for {cid}: got {(pkg, mod_key, full_name)}, expected {EXPECTED_ANCHOR_BINDING[cid]}",
        )
        require(type(entry["line"]) is int, f"Non-integer line for {cid}")
        line_no = entry["line"]
        require(entry.get("kind") == "theorem", f"Declaration kind mismatch for {cid}")
        require((pkg, mod_key) in sources, f"Unknown package/module for {cid}: {pkg}/{mod_key}")
        require(cid not in seen_ids, f"Duplicate citation id {cid}")
        require(full_name not in seen_names, f"Duplicate theorem name {full_name}")
        seen_ids.add(cid)
        seen_names.add(full_name)
        by_id[cid] = entry

        mod_info = receipts_data[pkg]["modules"][mod_key]
        require(entry["file"] == mod_info["file"], f"Citation file mismatch for {cid}")
        require(full_name in mod_info["authored_theorems"], f"{full_name} missing from receipt {pkg}/{mod_key}")
        receipt_axs = mod_info["authored_theorems"][full_name]
        require(entry["axioms"] == receipt_axs, f"Axiom mismatch for {cid} ({full_name})")

        raw = sources[(pkg, mod_key)]
        raw_lines = _split_source_lines(strip_lean_comments(raw, strip_strings=True))
        short = full_name.split(".")[-1]
        require(1 <= line_no <= len(raw_lines), f"Line out of bounds for {cid}")
        require(
            re.match(rf"^theorem\s+{re.escape(short)}(?=$|\s|[:({{])", raw_lines[line_no - 1]) is not None,
            f"Line {line_no} does not declare theorem {short}: {raw_lines[line_no - 1]!r}",
        )
        declarations = re.findall(rf"^theorem\s+{re.escape(short)}(?=$|\s|[:({{])", strip_lean_comments(raw, strip_strings=True), re.M)
        require(len(declarations) == 1, f"Expected one declaration of {full_name}")
        live_sig = extract_complete_header_signature(raw, line_no)
        require(
            live_sig == entry["header_signature"],
            f"Header signature mismatch for {cid}:\n  expected: {entry['header_signature']}\n  live:     {live_sig}",
        )

    require(seen_ids == set(EXPECTED_IDS), f"Citation ID set mismatch: {sorted(seen_ids ^ set(EXPECTED_IDS))}")

    paper_text = PAPER_PATH.read_text(encoding="utf-8")
    paper_doc = parse_markdown_document(paper_text, strict_canonical=True, doc_name=PAPER_PATH.name)
    table_rows = parse_paper_audit_table(paper_text, parsed_doc=paper_doc)
    require(
        set(table_rows.keys()) == set(EXPECTED_IDS),
        f"Paper §8 Audit Table ID mismatch: {sorted(set(table_rows.keys()) ^ set(EXPECTED_IDS))}",
    )
    for cid, entry in by_id.items():
        row = table_rows[cid]
        mod_info = receipts_data[entry["package"]]["modules"][entry["module"]]
        require(row["package"] == entry["package"], f"§8 package mismatch for {cid}")
        require(row["full_name"] == entry["full_name"], f"§8 name mismatch for {cid}")
        require(
            row["frag"] == f"L{entry['line']}" and row["line"] == int(entry["line"]),
            f"§8 line mismatch for {cid}: #{row['frag']} != #L{entry['line']}",
        )
        expected_ax_tag = axiom_tag_for(entry["axioms"])
        require(row["ax_label"] == expected_ax_tag, f"§8 axiom label mismatch for {cid}: {row['ax_label']} != {expected_ax_tag}")
        require(
            row["link_text"] == f"{Path(entry['file']).name}#L{entry['line']}",
            f"§8 source label mismatch for {cid}",
        )
        rel_target = row["link_href"].split("#", 1)[0]
        resolved_target = paperkit_md._resolve_repo_relative_path(
            HERE, rel_target, REPO_ROOT, f"§8 {cid} ({row['link_href']})", require_fn=require
        )
        expected_target = (LEAN_ROOT / mod_info["file"]).resolve()
        require(resolved_target.exists(), f"§8 link target does not exist for {cid}: {resolved_target}")
        require(
            resolved_target == expected_target,
            f"§8 target file mismatch for {cid}: {resolved_target} != {expected_target}",
        )

    decl_index = build_lean_decl_index(sources, receipts_data, LEAN_ROOT)
    links_checked = {
        "paper_zh": verify_markdown_links(PAPER_PATH, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, min_lean_links=38, parsed_doc=paper_doc, repo_root=REPO_ROOT),
        "readme": verify_markdown_links(HERE / "README.md", by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, repo_root=REPO_ROOT),
        "audit_log": verify_markdown_links(AUDIT_LOG_PATH, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, repo_root=REPO_ROOT),
        "overview_zh": verify_markdown_links(OVERVIEW_ZH, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, min_lean_links=20, repo_root=REPO_ROOT),
        "overview_en": verify_markdown_links(OVERVIEW_EN, by_id=by_id, lean_root=LEAN_ROOT, decl_index=decl_index, min_lean_links=20, repo_root=REPO_ROOT),
    }

    print(json.dumps({
        "status": "passed",
        "python_optimize": not __debug__,
        "citations_verified": len(entries),
        "verified_anchors": len(entries),
        "zero_axiom_anchors": sum(1 for e in entries if e["axioms"] == []),
        "mathlib_std3_anchors": sum(1 for e in entries if e["axioms"] != []),
        "trilogy_total_theorems": sum(int(spec["expected_total_theorems"]) for spec in PACKAGE_SPECS.values()),
        "receipt_sha256": receipt_shas,
        "relative_links_verified": links_checked,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
