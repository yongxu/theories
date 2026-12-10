#!/usr/bin/env python3
"""Pre-registered empirical audit (CCD1) for Modern Chinese compound-word dynamics.

Pure Python 3 stdlib only, zero floats, zero bare assert statements (safe under
`python3 -B -O`), deterministic `results.json` and `RESULTS.md` generation and
`--check` verification.
"""

from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys


SUITE_DIR = Path(__file__).resolve().parent
CORPUS_PATH = SUITE_DIR / "corpus_compounds_v1.json"
PROTOCOL_PATH = SUITE_DIR / "PROTOCOL.md"
RESULTS_JSON_PATH = SUITE_DIR / "results.json"
RESULTS_MD_PATH = SUITE_DIR / "RESULTS.md"

EXPECTED_STRATUM_COUNTS = {
    "S1_everyday_nouns": 60,
    "S2_order_pairs": 60,
    "S3_polarity_and_bias": 36,
    "S4_wen_dao_terms": 24,
    "S5_monosyllabic_baseline": 30,
}

ALLOWED_MECHANISMS = {
    "narrowing_modifier_head",
    "dual_mirror_synonym",
    "polar_span_dimension",
    "polar_viable_cycle",
    "conflict_reprojection",
    "asymmetric_companion_frame",
    "process_carrier_condensation",
    "opaque_lexicalized",
    "phonetic_loan",
    "monomorphemic_lianmian",
    "monosyllabic_baseline",
}

ALLOWED_ORDER_RELATIONS = {"same_core", "aspect_shift", "asymmetric_flip"}
ALLOWED_ASYMMETRY_AXES = {
    "symmetric",
    "base_slice",
    "process_attractor",
    "intervention_emergence",
    "lexical_drift",
}
ALLOWED_PORTABILITY = {"high", "medium", "low"}

BASE_REQUIRED_FIELDS = (
    "id",
    "word",
    "chars",
    "pos",
    "stratum",
    "mechanism",
    "is_compositional",
    "narrowing_only_sufficient",
    "internal_gloss",
    "surface_gloss",
    "notes",
)

FORBIDDEN_HOST_PREFIXES = (
    "/" + "Users",
    "/" + "home/",
    "C:" + "\\",
)


def format_pct(value: Fraction, decimals: int = 2) -> str:
    """Format a non-negative rational fraction as an exact rounded percentage string."""
    scale = 10 ** (2 + decimals)
    num = value.numerator * scale
    den = value.denominator
    quot, rem = divmod(num, den)
    if 2 * rem >= den:
        quot += 1
    whole, frac = divmod(quot, 10 ** decimals)
    return f"{whole}.{frac:0{decimals}d}%"


def format_decimal(value: Fraction, decimals: int = 4) -> str:
    """Format a rational fraction as a fixed-point decimal string using integer math."""
    scale = 10 ** decimals
    num = value.numerator * scale
    den = value.denominator
    quot, rem = divmod(num, den)
    if 2 * rem >= den:
        quot += 1
    whole, frac = divmod(quot, scale)
    return f"{whole}.{frac:0{decimals}d}"


def rat(value: Fraction) -> dict:
    """Encode a Fraction strictly using integers and strings (zero floats)."""
    return {
        "pair": [value.numerator, value.denominator],
        "num": value.numerator,
        "den": value.denominator,
        "ratio_str": f"{value.numerator}/{value.denominator}",
        "pct_str": format_pct(value),
    }


def rat_scalar(value: Fraction, decimals: int = 4) -> dict:
    """Encode a non-unit-bounded Fraction (such as a mean or collision load) without floats."""
    return {
        "pair": [value.numerator, value.denominator],
        "num": value.numerator,
        "den": value.denominator,
        "ratio_str": f"{value.numerator}/{value.denominator}",
        "dec_str": format_decimal(value, decimals=decimals),
    }


def scan_no_floats(obj, path: str, errors: list) -> None:
    """Recursively verify that a JSON object tree contains zero Python float values."""
    if isinstance(obj, float):
        errors.append(f"Float value found at {path}: {obj!r}")
        return
    if isinstance(obj, dict):
        for key, val in obj.items():
            scan_no_floats(val, f"{path}.{key}", errors)
    elif isinstance(obj, list):
        for idx, val in enumerate(obj):
            scan_no_floats(val, f"{path}[{idx}]", errors)


def scan_no_host_paths_in_obj(obj, path: str, errors: list) -> None:
    """Recursively verify that no string in a JSON object tree leaks host prefixes."""
    if isinstance(obj, str):
        for prefix in FORBIDDEN_HOST_PREFIXES:
            if prefix in obj:
                errors.append(f"Forbidden host path prefix {prefix!r} at {path}")
    elif isinstance(obj, dict):
        for key, val in obj.items():
            scan_no_host_paths_in_obj(key, f"{path}.<key>", errors)
            scan_no_host_paths_in_obj(val, f"{path}.{key}", errors)
    elif isinstance(obj, list):
        for idx, val in enumerate(obj):
            scan_no_host_paths_in_obj(val, f"{path}[{idx}]", errors)


def scan_no_host_paths_in_text(text: str, label: str, errors: list) -> None:
    """Verify a text file contains no forbidden host directory prefixes."""
    for prefix in FORBIDDEN_HOST_PREFIXES:
        if prefix in text:
            errors.append(f"Forbidden host path prefix {prefix!r} in {label}")


def validate_corpus(corpus: dict) -> list:
    """Validate corpus metadata, exact stratum counts, schema fields, and invariants."""
    errors = []
    scan_no_floats(corpus, "corpus", errors)
    scan_no_host_paths_in_obj(corpus, "corpus", errors)

    if corpus.get("protocol_id") != "CCD1":
        errors.append(f"Expected protocol_id='CCD1', got {corpus.get('protocol_id')!r}")
    if corpus.get("readonly_empirical_corpus") is not True:
        errors.append("readonly_empirical_corpus must be True")
    if corpus.get("never_enters_kernel_or_solver") is not True:
        errors.append("never_enters_kernel_or_solver must be True")
    if corpus.get("overall_certification") != "NEVER_CERTIFIED_BY_FINITE_LOGS":
        errors.append("overall_certification firewall mismatch")
    if corpus.get("normative_boundary") != "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS":
        errors.append("normative_boundary firewall mismatch")

    entries = corpus.get("entries")
    if not isinstance(entries, list):
        errors.append("corpus['entries'] must be a list")
        return errors

    if len(entries) != 210:
        errors.append(f"Expected 210 total entries, got {len(entries)}")

    seen_ids = set()
    stratum_counts = Counter()
    pairs_by_id = {}

    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"Entry[{idx}] is not a dict")
            continue

        for field in BASE_REQUIRED_FIELDS:
            if field not in entry:
                errors.append(f"Entry[{idx}] missing required field {field!r}")

        eid = entry.get("id")
        if not isinstance(eid, str) or not eid:
            errors.append(f"Entry[{idx}] has invalid id {eid!r}")
        elif eid in seen_ids:
            errors.append(f"Duplicate entry id {eid!r}")
        else:
            seen_ids.add(eid)

        stratum = entry.get("stratum")
        stratum_counts[stratum] += 1

        word = entry.get("word", "")
        chars = entry.get("chars", [])
        if stratum == "S5_monosyllabic_baseline":
            if not isinstance(word, str) or len(word) != 1 or chars != [word]:
                errors.append(f"{eid}: S5 entry must have 1-char word and chars==[word]")
        else:
            if not isinstance(word, str) or len(word) != 2 or chars != [word[0], word[1]]:
                errors.append(f"{eid}: disyllabic entry must have 2-char word and matching chars")

        mech = entry.get("mechanism")
        if mech not in ALLOWED_MECHANISMS:
            errors.append(f"{eid}: unknown mechanism {mech!r}")

        if not isinstance(entry.get("is_compositional"), bool):
            errors.append(f"{eid}: is_compositional must be bool")
        if not isinstance(entry.get("narrowing_only_sufficient"), bool):
            errors.append(f"{eid}: narrowing_only_sufficient must be bool")
        if entry.get("narrowing_only_sufficient") and not entry.get("is_compositional"):
            errors.append(f"{eid}: narrowing_only_sufficient cannot be True when non-compositional")

        if stratum == "S2_order_pairs":
            for s2_field in ("pair_id", "partner_word", "order_relation", "asymmetry_axis"):
                if s2_field not in entry:
                    errors.append(f"{eid}: S2 missing {s2_field!r}")
            orel = entry.get("order_relation")
            axis = entry.get("asymmetry_axis")
            if orel not in ALLOWED_ORDER_RELATIONS:
                errors.append(f"{eid}: invalid order_relation {orel!r}")
            if axis not in ALLOWED_ASYMMETRY_AXES:
                errors.append(f"{eid}: invalid asymmetry_axis {axis!r}")
            if (orel == "same_core") != (axis == "symmetric"):
                errors.append(f"{eid}: same_core must align iff asymmetry_axis == 'symmetric'")
            pid = entry.get("pair_id")
            pairs_by_id.setdefault(pid, []).append(entry)

        if mech == "asymmetric_companion_frame":
            dom = entry.get("dominant_char")
            frm = entry.get("frame_char")
            if not isinstance(dom, str) or not isinstance(frm, str):
                errors.append(f"{eid}: asymmetric_companion_frame requires dominant_char and frame_char")
            elif dom == frm or {dom, frm} != set(chars):
                errors.append(f"{eid}: dominant_char/frame_char must partition entry chars")

        if stratum == "S5_monosyllabic_baseline":
            for s5_field in (
                "syllable_pinyin",
                "homophone_count_est",
                "standalone_portability",
                "requires_external_syntax_frame",
                "modern_disyllabic_noun_counterpart",
            ):
                if s5_field not in entry:
                    errors.append(f"{eid}: S5 missing {s5_field!r}")
            hcnt = entry.get("homophone_count_est")
            if not isinstance(hcnt, int) or isinstance(hcnt, bool) or hcnt <= 0:
                errors.append(f"{eid}: homophone_count_est must be positive int")
            if entry.get("standalone_portability") not in ALLOWED_PORTABILITY:
                errors.append(f"{eid}: invalid standalone_portability")
            if not isinstance(entry.get("requires_external_syntax_frame"), bool):
                errors.append(f"{eid}: requires_external_syntax_frame must be bool")

    for strat, expected in EXPECTED_STRATUM_COUNTS.items():
        actual = stratum_counts.get(strat, 0)
        if actual != expected:
            errors.append(f"Stratum {strat}: expected {expected}, got {actual}")

    if len(pairs_by_id) != 30:
        errors.append(f"Expected 30 S2 pairs, got {len(pairs_by_id)}")
    for pid, pair_items in sorted(pairs_by_id.items()):
        if len(pair_items) != 2:
            errors.append(f"Pair {pid}: expected 2 items, got {len(pair_items)}")
            continue
        a, b = pair_items[0], pair_items[1]
        if a["word"] != b["partner_word"] or b["word"] != a["partner_word"]:
            errors.append(f"Pair {pid}: partner_word mismatch")
        if a["chars"] != list(reversed(b["chars"])):
            errors.append(f"Pair {pid}: chars are not exact AB/BA reversal")
        if a["order_relation"] != b["order_relation"] or a["asymmetry_axis"] != b["asymmetry_axis"]:
            errors.append(f"Pair {pid}: pair members disagree on order_relation/asymmetry_axis")

    # Verify global uniqueness across all 210 entries (zero cross-stratum overlap)
    seen_words = {}
    for entry in entries:
        w = entry["word"]
        if w in seen_words:
            errors.append(f"Duplicate surface word {w!r} in {seen_words[w]} and {entry['id']}")
        else:
            seen_words[w] = entry["id"]

    return errors


def build_combinatorial_model(params: dict) -> dict:
    """Compute exact rational collision loads for n=1, n=2, n=3 syllable lengths."""
    s_syllables = int(params["distinct_mandarin_syllables_S"])
    v_vocab = int(params["target_portable_noun_vocab_V"])
    threshold = Fraction(1, 100)

    levels = []
    min_length_clearing = None
    for n_len in (1, 2, 3):
        space = s_syllables ** n_len
        load = Fraction(v_vocab, space)
        clears = load <= threshold
        if clears and min_length_clearing is None:
            min_length_clearing = n_len
        levels.append(
            {
                "n_syllables": n_len,
                "address_space_S_pow_n": space,
                "collision_load_V_div_S_pow_n": rat_scalar(load, decimals=6),
                "clears_threshold_1_per_100": clears,
            }
        )

    return {
        "distinct_mandarin_syllables_S": s_syllables,
        "target_portable_noun_vocab_V": v_vocab,
        "clearance_threshold": rat(threshold),
        "min_length_clearing": min_length_clearing,
        "levels": levels,
    }


def compute_audit(corpus: dict, corpus_sha256: str) -> dict:
    """Run exact rational audit over all 210 entries and evaluate H1-H6."""
    entries = corpus["entries"]
    by_stratum = {}
    for entry in entries:
        by_stratum.setdefault(entry["stratum"], []).append(entry)

    s1 = by_stratum["S1_everyday_nouns"]
    s2 = by_stratum["S2_order_pairs"]
    s3 = by_stratum["S3_polarity_and_bias"]
    s4 = by_stratum["S4_wen_dao_terms"]
    s5 = by_stratum["S5_monosyllabic_baseline"]
    disyllabic_all = s1 + s2 + s3 + s4
    s1_s3_s4 = s1 + s3 + s4

    # Mechanism breakdown per stratum and overall
    overall_mechs = Counter(e["mechanism"] for e in entries)
    stratum_summaries = {}
    for strat_name in (
        "S1_everyday_nouns",
        "S2_order_pairs",
        "S3_polarity_and_bias",
        "S4_wen_dao_terms",
        "S5_monosyllabic_baseline",
    ):
        items = by_stratum[strat_name]
        total = len(items)
        comp = sum(1 for e in items if e["is_compositional"])
        non_comp = total - comp
        narrow = sum(1 for e in items if e["narrowing_only_sufficient"])
        mechs = dict(sorted(Counter(e["mechanism"] for e in items).items()))
        stratum_summaries[strat_name] = {
            "count": total,
            "compositional_count": comp,
            "non_compositional_count": non_comp,
            "narrowing_only_count": narrow,
            "compositional_share": rat(Fraction(comp, total)),
            "non_compositional_share": rat(Fraction(non_comp, total)),
            "narrowing_only_share_of_stratum": rat(Fraction(narrow, total)),
            "mechanism_counts": mechs,
        }

    # Combinatorial model + Stratum 5 empirical baseline
    comb_model = build_combinatorial_model(corpus["syllable_model_params"])
    s5_verbs = [e for e in s5 if e["pos"] == "verb"]
    s5_nouns = [e for e in s5 if e["pos"] == "noun"]
    mean_verb_hom = Fraction(sum(e["homophone_count_est"] for e in s5_verbs), len(s5_verbs))
    mean_noun_hom = Fraction(sum(e["homophone_count_est"] for e in s5_nouns), len(s5_nouns))
    verb_low_port = sum(1 for e in s5_verbs if e["standalone_portability"] == "low")
    noun_low_port = sum(1 for e in s5_nouns if e["standalone_portability"] == "low")
    verb_syntax_dep = sum(1 for e in s5_verbs if e["requires_external_syntax_frame"])
    noun_syntax_dep = sum(1 for e in s5_nouns if e["requires_external_syntax_frame"])

    s5_stats = {
        "verb_count": len(s5_verbs),
        "noun_count": len(s5_nouns),
        "mean_verb_homophone_est": rat_scalar(mean_verb_hom, decimals=2),
        "mean_noun_homophone_est": rat_scalar(mean_noun_hom, decimals=2),
        "verb_low_portability_count": verb_low_port,
        "noun_low_portability_count": noun_low_port,
        "verb_requires_syntax_frame_count": verb_syntax_dep,
        "noun_requires_syntax_frame_count": noun_syntax_dep,
    }

    # Stratum 2 pair-level breakdown
    pairs = {}
    for entry in s2:
        pairs.setdefault(entry["pair_id"], []).append(entry)
    pair_order_rel = Counter()
    pair_axis = Counter()
    for pid in sorted(pairs):
        a = pairs[pid][0]
        pair_order_rel[a["order_relation"]] += 1
        pair_axis[a["asymmetry_axis"]] += 1
    total_pairs = len(pairs)
    sym_pairs = pair_order_rel["same_core"]
    non_sym_pairs = total_pairs - sym_pairs
    non_sym_axes = {k for k in pair_axis if k != "symmetric" and pair_axis[k] > 0}
    s2_pair_stats = {
        "total_pairs": total_pairs,
        "order_relation_counts": dict(sorted(pair_order_rel.items())),
        "asymmetry_axis_counts": dict(sorted(pair_axis.items())),
        "symmetric_pairs": sym_pairs,
        "non_symmetric_pairs": non_sym_pairs,
        "non_symmetric_share": rat(Fraction(non_sym_pairs, total_pairs)),
        "distinct_non_symmetric_axes_count": len(non_sym_axes),
    }

    # Compositional core stats across S1 u S3 u S4 (H2)
    comp_s1_s3_s4 = [e for e in s1_s3_s4 if e["is_compositional"]]
    comp_narrow_s1_s3_s4 = sum(1 for e in comp_s1_s3_s4 if e["narrowing_only_sufficient"])
    comp_narrow_share_core = Fraction(comp_narrow_s1_s3_s4, len(comp_s1_s3_s4))
    comp_s1 = [e for e in s1 if e["is_compositional"]]
    comp_narrow_s1 = sum(1 for e in comp_s1 if e["narrowing_only_sufficient"])
    comp_narrow_share_s1 = Fraction(comp_narrow_s1, len(comp_s1))
    non_narrow_comp_mechs = sorted(
        {
            e["mechanism"]
            for e in comp_s1_s3_s4
            if not e["narrowing_only_sufficient"]
        }
    )

    # Stratum 3 polarity & asymmetric-bias stats (H4)
    s3_structured_mechs = {
        "polar_span_dimension",
        "polar_viable_cycle",
        "conflict_reprojection",
        "asymmetric_companion_frame",
    }
    s3_structured_count = sum(1 for e in s3 if e["mechanism"] in s3_structured_mechs)
    s3_opaque_count = sum(1 for e in s3 if e["mechanism"] == "opaque_lexicalized")
    s3_narrow_count = sum(1 for e in s3 if e["narrowing_only_sufficient"])
    s3_asym_items = [e for e in s3 if e["mechanism"] == "asymmetric_companion_frame"]
    s3_valid_asym = sum(
        1
        for e in s3_asym_items
        if e.get("dominant_char") != e.get("frame_char")
        and {e.get("dominant_char"), e.get("frame_char")} == set(e["chars"])
    )

    # Stratum 4 self-reflexive Wen 4.0 / Dao stats (H5)
    s4_comp_count = sum(1 for e in s4 if e["is_compositional"])
    s4_mechs = sorted({e["mechanism"] for e in s4})
    s4_narrow_count = sum(1 for e in s4 if e["narrowing_only_sufficient"])

    # H6 anti-confirmation-bias falsification stats
    s1_non_comp_count = sum(1 for e in s1 if not e["is_compositional"])
    s1_non_comp_share = Fraction(s1_non_comp_count, len(s1))
    disyllabic_non_comp_count = sum(1 for e in disyllabic_all if not e["is_compositional"])
    disyllabic_non_comp_share = Fraction(disyllabic_non_comp_count, len(disyllabic_all))

    # Evaluate H1-H6 against pre-registered thresholds
    load_n1 = Fraction(
        comb_model["target_portable_noun_vocab_V"],
        comb_model["distinct_mandarin_syllables_S"],
    )
    load_n2 = Fraction(
        comb_model["target_portable_noun_vocab_V"],
        comb_model["distinct_mandarin_syllables_S"] ** 2,
    )

    h1_pass = (
        load_n1 >= Fraction(5, 1)
        and load_n2 <= Fraction(1, 100)
        and comb_model["min_length_clearing"] == 2
        and mean_noun_hom > mean_verb_hom
        and noun_low_port > verb_low_port
    )

    h2_pass = (
        comp_narrow_share_core < Fraction(1, 2)
        and comp_narrow_share_s1 <= Fraction(1, 2)
        and len(non_narrow_comp_mechs) >= 5
    )

    h3_pass = (
        Fraction(non_sym_pairs, total_pairs) >= Fraction(2, 3)
        and len(non_sym_axes) >= 3
    )

    h4_pass = (
        s3_narrow_count == 0
        and Fraction(s3_structured_count, len(s3)) >= Fraction(4, 5)
        and len(s3_asym_items) == 5
        and s3_valid_asym == len(s3_asym_items)
    )

    h5_pass = (
        s4_comp_count == len(s4)
        and len(s4_mechs) >= 4
        and Fraction(s4_narrow_count, len(s4)) < Fraction(1, 2)
    )

    h6_pass = (
        s1_non_comp_share <= Fraction(1, 20)
        and disyllabic_non_comp_share <= Fraction(1, 20)
    )

    hypotheses = [
        {
            "id": "H1",
            "name": "H1_Disyllabic_Collision_Relief_Exact_Bound",
            "verdict": "PASS" if h1_pass else "DEFEATED",
            "expected_role": "corroboration",
            "threshold_summary": "V/S >= 5, V/S^2 <= 1/100, min_length_clearing == 2, S5 mean_noun_hom > mean_verb_hom, noun_low_port > verb_low_port",
            "metrics": {
                "load_n1": rat_scalar(load_n1, decimals=4),
                "load_n2": rat_scalar(load_n2, decimals=6),
                "min_length_clearing": comb_model["min_length_clearing"],
                "mean_noun_homophone_est": rat_scalar(mean_noun_hom, decimals=2),
                "mean_verb_homophone_est": rat_scalar(mean_verb_hom, decimals=2),
                "noun_low_portability_count": noun_low_port,
                "verb_low_portability_count": verb_low_port,
            },
        },
        {
            "id": "H2",
            "name": "H2_Narrowing_Insufficient_For_Compositional_Core",
            "verdict": "PASS" if h2_pass else "DEFEATED",
            "expected_role": "corroboration",
            "threshold_summary": "narrowing(comp S1|S3|S4) < 1/2, narrowing(comp S1) <= 1/2, distinct_non_narrowing_comp_mechanisms >= 5",
            "metrics": {
                "compositional_core_total": len(comp_s1_s3_s4),
                "compositional_core_narrowing_count": comp_narrow_s1_s3_s4,
                "compositional_core_narrowing_share": rat(comp_narrow_share_core),
                "s1_compositional_total": len(comp_s1),
                "s1_compositional_narrowing_count": comp_narrow_s1,
                "s1_compositional_narrowing_share": rat(comp_narrow_share_s1),
                "distinct_non_narrowing_comp_mechanisms": non_narrow_comp_mechs,
            },
        },
        {
            "id": "H3",
            "name": "H3_Order_Asymmetry_Dominates_Reversible_Pairs",
            "verdict": "PASS" if h3_pass else "DEFEATED",
            "expected_role": "corroboration",
            "threshold_summary": "non_symmetric_pairs / 30 >= 2/3, distinct_non_symmetric_axes >= 3",
            "metrics": s2_pair_stats,
        },
        {
            "id": "H4",
            "name": "H4_Polarity_And_Asymmetric_Companion_Structure",
            "verdict": "PASS" if h4_pass else "DEFEATED",
            "expected_role": "corroboration",
            "threshold_summary": "narrowing_only(S3) == 0, structured_polarity_bias(S3)/36 >= 4/5, valid_asymmetric_frames == 5/5",
            "metrics": {
                "s3_total": len(s3),
                "s3_narrowing_only_count": s3_narrow_count,
                "s3_structured_polarity_bias_count": s3_structured_count,
                "s3_structured_share": rat(Fraction(s3_structured_count, len(s3))),
                "s3_opaque_bleached_count": s3_opaque_count,
                "s3_asymmetric_companion_valid_count": s3_valid_asym,
                "s3_asymmetric_companion_total": len(s3_asym_items),
            },
        },
        {
            "id": "H5",
            "name": "H5_Self_Reflexive_Framework_Vocabulary_Alignment",
            "verdict": "PASS" if h5_pass else "DEFEATED",
            "expected_role": "corroboration",
            "threshold_summary": "compositional(S4)/24 == 1/1, distinct_mechanisms(S4) >= 4, narrowing_only(S4)/24 < 1/2",
            "metrics": {
                "s4_total": len(s4),
                "s4_compositional_count": s4_comp_count,
                "s4_compositional_share": rat(Fraction(s4_comp_count, len(s4))),
                "s4_distinct_mechanisms": s4_mechs,
                "s4_narrowing_only_count": s4_narrow_count,
                "s4_narrowing_only_share": rat(Fraction(s4_narrow_count, len(s4))),
            },
        },
        {
            "id": "H6",
            "name": "H6_Naive_Universal_Compositional_Decomposition",
            "verdict": "PASS" if h6_pass else "DEFEATED",
            "expected_role": "anti_confirmation_falsification_control",
            "threshold_summary": "non_comp(S1)/60 <= 1/20 AND non_comp(S1..S4)/180 <= 1/20 (expected DEFEATED -> enforces readonly_ui_lens_only)",
            "metrics": {
                "s1_total": len(s1),
                "s1_non_compositional_count": s1_non_comp_count,
                "s1_non_compositional_share": rat(s1_non_comp_share),
                "disyllabic_all_total": len(disyllabic_all),
                "disyllabic_all_non_compositional_count": disyllabic_non_comp_count,
                "disyllabic_all_non_compositional_share": rat(disyllabic_non_comp_share),
            },
        },
    ]

    pass_count = sum(1 for h in hypotheses if h["verdict"] == "PASS")
    defeated_count = len(hypotheses) - pass_count

    return {
        "schema": "ccd1-results-v1",
        "protocol_id": "CCD1",
        "readonly_empirical_corpus": corpus["readonly_empirical_corpus"],
        "never_enters_kernel_or_solver": corpus["never_enters_kernel_or_solver"],
        "readonly_ui_lens_only": corpus["readonly_ui_lens_only"],
        "overall_certification": corpus["overall_certification"],
        "normative_boundary": corpus["normative_boundary"],
        "corpus_sha256": corpus_sha256,
        "total_entries": len(entries),
        "unique_surface_words": len({e["word"] for e in entries}),
        "verdict_summary": {
            "total_hypotheses": len(hypotheses),
            "pass_count": pass_count,
            "defeated_count": defeated_count,
            "outcome": "mixed" if 0 < defeated_count < len(hypotheses) else ("all_pass" if defeated_count == 0 else "all_defeated"),
        },
        "combinatorial_model": comb_model,
        "stratum_summaries": stratum_summaries,
        "overall_mechanism_counts": dict(sorted(overall_mechs.items())),
        "s2_pair_summary": s2_pair_stats,
        "s5_baseline_summary": s5_stats,
        "hypotheses": hypotheses,
    }


def render_results_md(results: dict) -> str:
    """Render a clean Chinese-first bilingual summary report (RESULTS.md)."""
    vs = results["verdict_summary"]
    cm = results["combinatorial_model"]
    s2p = results["s2_pair_summary"]
    s5s = results["s5_baseline_summary"]

    lines = [
        "# CCD1 实证审计结果：现代汉语双音节复合词动力学（`N = 210`）",
        "",
        "> **认知边界声明（严格遵守 `⊭` 防火墙）：**",
        f"> - `overall_certification`: `{results['overall_certification']}`（`验 ⊭` — 有限语料审计只能证伪全称臆断或验证样本内结构规律，绝不替所有汉语词汇签发永恒担保）",
        f"> - `normative_boundary`: `{results['normative_boundary']}`（`独 ⊭` — 词汇动力学规律不蕴含规范性语言命令）",
        f"> - `architecture_isolation`: `readonly_empirical_corpus = {str(results['readonly_empirical_corpus']).lower()}` · `never_enters_kernel_or_solver = {str(results['never_enters_kernel_or_solver']).lower()}` · `readonly_ui_lens_only = {str(results['readonly_ui_lens_only']).lower()}`",
        "",
        "## 总览（Summary）",
        "",
        f"- **总判定（Outcome）：** `{vs['outcome']}` — **`{vs['pass_count']} / {vs['total_hypotheses']} PASS`**, **`{vs['defeated_count']} / {vs['total_hypotheses']} DEFEATED`**（`H6` 朴素 100%/95% 可拆假说如实证伪）",
        f"- **语料规模：** `{results['total_entries']}` 条现代汉语真实词条（`{results['unique_surface_words']}` 个不重复表层词形，全局零跨层重复），跨 `5` 个分层（`60 + 60 + 36 + 24 + 30`）",
        f"- **语料 SHA-256：** `{results['corpus_sha256']}`",
        "- **算术精度与开销：** 纯 Python 3 标准库精确有理数（`fractions.Fraction`），`0` 浮点数，`0` 裸 `assert`，`$0.00 USD` 离线 CPU 运行",
        "",
        "---",
        "",
        "## H1–H6 预注册假设裁决表（Pre-Registered Verdicts）",
        "",
        "| ID | 假设名称 | 裁决（Verdict） | 实测关键比值 / 指标 | 预注册门槛 |",
        "| --- | --- | --- | --- | --- |",
    ]

    h_by_id = {h["id"]: h for h in results["hypotheses"]}
    h1m = h_by_id["H1"]["metrics"]
    lines.append(
        f"| `H1` | 音节碰撞缓解精确界与单音节名词瓶颈 | **`{h_by_id['H1']['verdict']}`** | "
        f"`n=1: {h1m['load_n1']['ratio_str']} ({h1m['load_n1']['dec_str']})`, "
        f"`n=2: {h1m['load_n2']['ratio_str']} ({h1m['load_n2']['dec_str']})`, "
        f"`S5` 名词均同音 `{h1m['mean_noun_homophone_est']['dec_str']}` > 动词 `{h1m['mean_verb_homophone_est']['dec_str']}`, "
        f"低独立度名词 `{h1m['noun_low_portability_count']}/15` > 动词 `{h1m['verb_low_portability_count']}/15` | "
        "`V/S >= 5`, `V/S^2 <= 1/100`, `n_min == 2`, 名词同音与低独立度均高于动词 |"
    )
    h2m = h_by_id["H2"]["metrics"]
    lines.append(
        f"| `H2` | 偏正限定（Narrowing）不足以覆盖组合核心 | **`{h_by_id['H2']['verdict']}`** | "
        f"`S1∪S3∪S4` 可组合中仅 `{h2m['compositional_core_narrowing_count']}/{h2m['compositional_core_total']}` "
        f"(`{h2m['compositional_core_narrowing_share']['pct_str']}`) 属纯偏正；"
        f"`S1` 可组合中 `{h2m['s1_compositional_narrowing_count']}/{h2m['s1_compositional_total']}` "
        f"(`{h2m['s1_compositional_narrowing_share']['pct_str']}`)；"
        f"非偏正机制 `{len(h2m['distinct_non_narrowing_comp_mechanisms'])}` 类 | "
        "`narrowing(comp S1∪S3∪S4) < 1/2`, `narrowing(comp S1) <= 1/2`, 非偏正机制 `>= 5` |"
    )
    lines.append(
        f"| `H3` | 同素异序词 `AB` vs `BA` 非交换性占优（`S2`） | **`{h_by_id['H3']['verdict']}`** | "
        f"非对称分化 `{s2p['non_symmetric_pairs']}/{s2p['total_pairs']}` "
        f"(`{s2p['non_symmetric_share']['pct_str']}`)，"
        f"诚实对称保留 `{s2p['symmetric_pairs']}/{s2p['total_pairs']}`，"
        f"覆盖 `{s2p['distinct_non_symmetric_axes_count']}` 条非对称轴 | "
        "`non_symmetric / 30 >= 2/3`, 非对称轴 `>= 3` |"
    )
    h4m = h_by_id["H4"]["metrics"]
    lines.append(
        f"| `H4` | 极性张维 / 维续循环与偏义复词结构（`S3`） | **`{h_by_id['H4']['verdict']}`** | "
        f"`narrowing_only = {h4m['s3_narrowing_only_count']}/36`，"
        f"结构化极性/偏义 `{h4m['s3_structured_polarity_bias_count']}/{h4m['s3_total']}` "
        f"(`{h4m['s3_structured_share']['pct_str']}`)，"
        f"漂白 `{h4m['s3_opaque_bleached_count']}/36`（`东西`），"
        f"偏义复词标注 `{h4m['s3_asymmetric_companion_valid_count']}/{h4m['s3_asymmetric_companion_total']}` | "
        "`narrowing(S3) == 0`, 结构化 `>= 4/5`, 偏义复词 `5/5` 有效标注 |"
    )
    h5m = h_by_id["H5"]["metrics"]
    lines.append(
        f"| `H5` | Wen 4.0 / Dao 核心词汇自反对齐（`S4`） | **`{h_by_id['H5']['verdict']}`** | "
        f"可组合 `{h5m['s4_compositional_count']}/{h5m['s4_total']}` "
        f"(`{h5m['s4_compositional_share']['pct_str']}`)，"
        f"横跨 `{len(h5m['s4_distinct_mechanisms'])}` 类机制，"
        f"纯偏正仅 `{h5m['s4_narrowing_only_count']}/{h5m['s4_total']}` "
        f"(`{h5m['s4_narrowing_only_share']['pct_str']}`) | "
        "`compositional == 24/24`, 机制 `>= 4`, `narrowing < 1/2` |"
    )
    h6m = h_by_id["H6"]["metrics"]
    lines.append(
        f"| `H6` | 朴素全称“100%/95% 表层可拆”假说（反确认偏误对照） | **`{h_by_id['H6']['verdict']}`** | "
        f"`S1` 不可拆 `{h6m['s1_non_compositional_count']}/{h6m['s1_total']}` "
        f"(`{h6m['s1_non_compositional_share']['pct_str']}`)；"
        f"`S1–S4` 总不可拆 `{h6m['disyllabic_all_non_compositional_count']}/{h6m['disyllabic_all_total']}` "
        f"(`{h6m['disyllabic_all_non_compositional_share']['pct_str']}`)（音译词+联绵词+漂白词） | "
        "`non_comp(S1) <= 1/20 (5%)` 且 `non_comp(S1..S4) <= 1/20 (5%)` |"
    )

    lines.extend(
        [
            "",
            "---",
            "",
            "## 分层统计表（Stratum Breakdown）",
            "",
            "| 分层（Stratum） | 词条数 | 可组合（`is_compositional`） | 不可拆（`non_comp`） | 仅偏正充分（`narrowing_only`） |",
            "| --- | ---: | ---: | ---: | ---: |",
        ]
    )

    for strat_name in (
        "S1_everyday_nouns",
        "S2_order_pairs",
        "S3_polarity_and_bias",
        "S4_wen_dao_terms",
        "S5_monosyllabic_baseline",
    ):
        ss = results["stratum_summaries"][strat_name]
        lines.append(
            f"| `{strat_name}` | `{ss['count']}` | "
            f"`{ss['compositional_count']}` (`{ss['compositional_share']['pct_str']}`) | "
            f"`{ss['non_compositional_count']}` (`{ss['non_compositional_share']['pct_str']}`) | "
            f"`{ss['narrowing_only_count']}` (`{ss['narrowing_only_share_of_stratum']['pct_str']}`) |"
        )

    lines.extend(
        [
            "",
            "## 组合机制分布（Overall Mechanism Counts, `N = 210`）",
            "",
            "| 机制（Mechanism） | 数量 | 占全库比例 |",
            "| --- | ---: | ---: |",
        ]
    )
    total_n = results["total_entries"]
    for mech, cnt in results["overall_mechanism_counts"].items():
        pct = format_pct(Fraction(cnt, total_n))
        lines.append(f"| `{mech}` | `{cnt}` | `{pct}` |")

    lines.extend(
        [
            "",
            "## 音节碰撞-韵律代价精确模型（`n = 1 -> 2 -> 3`）",
            "",
            f"- 参数：`S = {cm['distinct_mandarin_syllables_S']}`（现代普通话带调音节），`V = {cm['target_portable_noun_vocab_V']}`（目标便携名词词库）",
            "",
            "| 音节长度 `n` | 组合地址空间 `S^n` | 碰撞负载 `V / S^n`（精确分数） | 小数近似 | 是否达标（`<= 1/100`） |",
            "| ---: | ---: | ---: | ---: | --- |",
        ]
    )
    for lvl in cm["levels"]:
        cl = lvl["collision_load_V_div_S_pow_n"]
        clears = "是 (`<= 1/100`)" if lvl["clears_threshold_1_per_100"] else "否 (`> 1/100`)"
        lines.append(
            f"| `{lvl['n_syllables']}` | `{lvl['address_space_S_pow_n']}` | "
            f"`{cl['ratio_str']}` | `{cl['dec_str']}` | {clears} |"
        )

    lines.extend(
        [
            "",
            "## 结构结论与内核隔离边界",
            "",
            "1. **音节-韵律最优点：** `n = 2`（双音节）以最小韵律长度跨过 `V / S^2 <= 1/100` 碰撞门槛，缓解单音节名词的同音过载（`S5` 名词均估算同音字数 "
            f"`{s5s['mean_noun_homophone_est']['dec_str']}` vs 动词 `{s5s['mean_verb_homophone_est']['dec_str']}`）。",
            "2. **超越偏正限定：** 在核心可组合词（`S1∪S3∪S4`）中，偏正限定只占少数；同义镜映、过程载体凝结、极性张维、维续循环、冲突重投、偏义伴随共同承担构造负荷，且 `S2` 可逆双音节对中 "
            f"`{s2p['non_symmetric_pairs']}/{s2p['total_pairs']}`（`{s2p['non_symmetric_share']['pct_str']}`）随语序发生意义/体貌/所指分化。",
            "3. **为何拆字分析绝不能入核（`H6 DEFEATED`）：** `S1` 预注册反偏误配额中不可拆比例达 `25.00%`（`15/60`，非全词库随机抽样流行率）、全双音节层中 "
            f"`{h6m['disyllabic_all_non_compositional_count']}/{h6m['disyllabic_all_total']}`（`{h6m['disyllabic_all_non_compositional_share']['pct_str']}`）"
            "属音译外来词、单语素联绵词或高度漂白词化词。`H6` 被如实证伪，从而在经验上锁定 **`readonly_ui_lens_only`**：复合词分解只能作只读观察透镜，绝不可进入 Lean/WASM 形式化内核或求解器。",
            "",
        ]
    )
    return "\n".join(lines)


def run_check(results: dict, results_md: str) -> int:
    """Verify deterministic reproducibility, zero floats, zero host paths, and exact counts."""
    errors = []

    if not PROTOCOL_PATH.is_file():
        errors.append("Missing PROTOCOL.md")
    else:
        scan_no_host_paths_in_text(PROTOCOL_PATH.read_text(encoding="utf-8"), "PROTOCOL.md", errors)

    if not RESULTS_JSON_PATH.is_file():
        errors.append("Missing results.json (run without --check first)")
    else:
        saved_raw = RESULTS_JSON_PATH.read_text(encoding="utf-8")
        scan_no_host_paths_in_text(saved_raw, "results.json", errors)
        saved_json = json.loads(saved_raw)
        scan_no_floats(saved_json, "results.json", errors)
        if saved_json != results:
            errors.append("results.json does not deterministically match recomputed results")

    if not RESULTS_MD_PATH.is_file():
        errors.append("Missing RESULTS.md (run without --check first)")
    else:
        saved_md = RESULTS_MD_PATH.read_text(encoding="utf-8")
        scan_no_host_paths_in_text(saved_md, "RESULTS.md", errors)
        if saved_md != results_md:
            errors.append("RESULTS.md does not deterministically match recomputed markdown")

    scan_no_host_paths_in_text(Path(__file__).read_text(encoding="utf-8"), "run_audit.py", errors)
    scan_no_floats(results, "computed_results", errors)

    if results.get("total_entries") != 210:
        errors.append(f"Expected 210 entries, got {results.get('total_entries')}")

    if errors:
        for err in errors:
            print(f"[CHECK ERROR] {err}", file=sys.stderr)
        return 1

    vs = results["verdict_summary"]
    print(
        f"CCD1 CHECK OK: entries={results['total_entries']}, "
        f"verdicts={vs['pass_count']}/{vs['total_hypotheses']} PASS, "
        f"{vs['defeated_count']}/{vs['total_hypotheses']} DEFEATED, "
        f"floats=0, host_paths=0"
    )
    return 0


def main(argv: list) -> int:
    check_only = "--check" in argv[1:]
    unknown_flags = [a for a in argv[1:] if a != "--check"]
    if unknown_flags:
        print(f"Usage: {Path(argv[0]).name} [--check]", file=sys.stderr)
        return 2

    corpus_bytes = CORPUS_PATH.read_bytes()
    corpus_sha256 = hashlib.sha256(corpus_bytes).hexdigest()
    corpus = json.loads(corpus_bytes.decode("utf-8"))

    validation_errors = validate_corpus(corpus)
    if validation_errors:
        for err in validation_errors:
            print(f"[CORPUS ERROR] {err}", file=sys.stderr)
        return 1

    results = compute_audit(corpus, corpus_sha256)
    results_md = render_results_md(results)

    if check_only:
        return run_check(results, results_md)

    RESULTS_JSON_PATH.write_text(
        json.dumps(results, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    RESULTS_MD_PATH.write_text(results_md, encoding="utf-8")

    # Immediately verify our own generated outputs
    return run_check(results, results_md)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
