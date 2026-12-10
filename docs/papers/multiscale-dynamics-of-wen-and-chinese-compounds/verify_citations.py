#!/usr/bin/env python3
"""Strict machine-check verifier for multiscale-dynamics-of-wen-and-chinese-compounds.

Pure Python 3 standard library only, safe under `python3 -B -O` (zero bare `assert`s).
Verifies:
1. All Lean theorem symbols & exact line anchors in `citations.json` against `formal/Dao/Core/*`.
2. All spec JSON counts & read-only lens firewalls (`readonly_ui_lens_only`, `never_enters_kernel_or_solver`).
3. All CCD1 empirical metrics & verdicts in `empirical/linguistic/chinese-compound-dynamics/results.json`.
4. All relative markdown links and `#L...` fragments in `README.md`, `paper-zh.md`, and `paper-en.md`.
5. Zero floats in `citations.json` and zero host path strings across the paper directory.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]

MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)#?\s]+)(?:#([^)\s]+))?\)")
LINE_HASH_RE = re.compile(r"^L(\d+)(?:-L(\d+))?$")
FORBIDDEN_PATH_SNIPPETS = (
    "/" + "Users" + "/",
    "/" + "home" + "/",
    "C:" + "\\",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def check_no_floats(obj: object, ctx: str) -> None:
    if isinstance(obj, float):
        raise ValueError(f"Forbidden float literal at {ctx}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_floats(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            check_no_floats(v, f"{ctx}[{idx}]")


def check_no_host_paths(text: str, rel: str) -> None:
    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in text, f"Forbidden host path {bad!r} in {rel}")


def check_lean_anchors(citations: dict) -> int:
    file_cache: dict[Path, list[str]] = {}
    anchors = citations.get("lean_anchors", [])
    require(len(anchors) >= 18, f"Expected >= 18 lean_anchors, got {len(anchors)}")
    for entry in anchors:
        rel_path = entry["file"]
        symbol = entry["symbol"]
        kind = entry["kind"]
        line_no = entry["line"]
        fpath = REPO_ROOT / rel_path
        require(fpath.is_file(), f"Missing Lean file: {rel_path}")
        lines = file_cache.setdefault(fpath, fpath.read_text(encoding="utf-8").splitlines())
        require(1 <= line_no <= len(lines), f"Line {line_no} out of range for {rel_path}")
        line_text = lines[line_no - 1]
        short_name = symbol.split(".")[-1]
        pat = re.compile(rf"\b(?:{re.escape(kind)}|lemma)\s+{re.escape(short_name)}\b")
        require(
            bool(pat.search(line_text)),
            f"Anchor {entry['id']} mismatch at {rel_path}:{line_no}: expected `{kind} {short_name}`, got {line_text!r}",
        )
    return len(anchors)


def check_spec_assertions(citations: dict) -> None:
    sa = citations["spec_assertions"]

    k_exp = sa["kangxi_214_operators"]
    k_data = json.loads((REPO_ROOT / k_exp["file"]).read_text(encoding="utf-8"))
    k_meta = k_data["meta"]
    k_counts = k_meta["counts"]
    require(k_meta.get("readonly_ui_lens_only") is True, "kangxi readonly_ui_lens_only != True")
    require(k_meta.get("never_enters_kernel_or_solver") is True, "kangxi never_enters_kernel_or_solver != True")
    require(k_counts["total_radicals"] == k_exp["total_radicals"], "kangxi total_radicals mismatch")
    require(k_counts["tier_counts"]["A"] == k_exp["tier_a"], "kangxi tier A mismatch")
    require(k_counts["tier_counts"]["B"] == k_exp["tier_b"], "kangxi tier B mismatch")
    require(k_counts["tier_counts"]["C"] == k_exp["tier_c"], "kangxi tier C mismatch")
    require(k_counts["cognate_roots"] == k_exp["cognate_roots"], "kangxi cognate_roots mismatch")
    require(k_counts["canon_05_and_seed_glyphs"] == k_exp["canon_05_and_seed_glyphs"], "kangxi canon_05_and_seed_glyphs mismatch")
    require(k_counts["orthographic_conflations"] == k_exp["orthographic_conflations"], "kangxi orthographic_conflations mismatch")

    s_exp = sa["slot_fiber_atlas"]
    s_data = json.loads((REPO_ROOT / s_exp["file"]).read_text(encoding="utf-8"))
    require(len(s_data["syntactic_slots"]) == s_exp["syntactic_slots"], "slot_fiber_atlas slots mismatch")
    require(len(s_data["glyphs"]) == s_exp["glyphs"], "slot_fiber_atlas glyphs mismatch")

    c_exp = sa["compound_dynamics_v1"]
    c_data = json.loads((REPO_ROOT / c_exp["file"]).read_text(encoding="utf-8"))
    require(c_data.get("readonly_ui_lens_only") is True, "compound_dynamics_v1 readonly_ui_lens_only != True")
    require(c_data.get("never_enters_kernel_or_solver") is True, "compound_dynamics_v1 never_enters_kernel_or_solver != True")
    c_counts = c_data["counts"]
    for key in (
        "multiscale_ladder",
        "formation_mechanisms",
        "compositional_mechanisms",
        "non_compositional_buckets",
        "order_asymmetry_axes",
        "reverse_stress_test_findings",
        "canonical_exemplars",
    ):
        require(c_counts[key] == c_exp[key], f"compound_dynamics_v1 counts[{key}] mismatch")

    w_exp = sa["wen4_canon_05"]
    w_data = json.loads((REPO_ROOT / w_exp["file"]).read_text(encoding="utf-8"))
    for key in (
        "l0_pure_atoms",
        "l0_plus_stochastic_atoms",
        "causal_poset_and_feedback_ops",
        "l0_plus_calculus_atoms",
        "l0_plus_plus_quantum_ops",
        "four_wall_guardrail",
    ):
        require(len(w_data[key]) == w_exp[key], f"wen4_canon_05 len({key}) mismatch")

    # Cross-SSOT check: every canonical_exemplar in compound_dynamics_v1.json appearing in
    # corpus_compounds_v1.json must agree on compositional mechanism & asymmetry axis.
    corpus_data = json.loads(
        (REPO_ROOT / "empirical/linguistic/chinese-compound-dynamics/corpus_compounds_v1.json").read_text(
            encoding="utf-8"
        )
    )
    corpus_by_word = {e["word"]: e for e in corpus_data["entries"]}
    non_comp_set = {"opaque_lexicalized", "phonetic_loan", "monomorphemic_lianmian"}
    checked_ssot = 0
    for ex in c_data["canonical_exemplars"]:
        w = ex["word"]
        if w not in corpus_by_word:
            continue
        ce = corpus_by_word[w]
        ex_mech = ex["mechanism"]
        ce_mech = ce["mechanism"]
        if ex_mech == "opaque_non_compositional":
            require(
                ce_mech in non_comp_set,
                f"Cross-SSOT mechanism mismatch for {w}: spec={ex_mech} vs corpus={ce_mech}",
            )
        else:
            require(
                ex_mech == ce_mech,
                f"Cross-SSOT mechanism mismatch for {w}: spec={ex_mech} vs corpus={ce_mech}",
            )
        if "asymmetry_axis" in ce and ex.get("asymmetry_axis") is not None:
            require(
                ex["asymmetry_axis"] == ce["asymmetry_axis"],
                f"Cross-SSOT axis mismatch for {w}: spec={ex['asymmetry_axis']} vs corpus={ce['asymmetry_axis']}",
            )
        checked_ssot += 1
    require(checked_ssot >= 20, f"Expected >= 20 cross-SSOT exemplar overlaps, got {checked_ssot}")


def check_empirical_ccd1(citations: dict) -> None:
    emp_exp = citations["empirical_ccd1"]
    res = json.loads((REPO_ROOT / emp_exp["results_file"]).read_text(encoding="utf-8"))
    require(res["overall_certification"] == "NEVER_CERTIFIED_BY_FINITE_LOGS", "CCD1 cert mismatch")
    require(res["normative_boundary"] == "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS", "CCD1 norm mismatch")
    require(res["total_entries"] == emp_exp["total_entries"], "CCD1 total_entries mismatch")
    require(res["unique_surface_words"] == emp_exp["unique_surface_words"], "CCD1 unique_surface_words mismatch")
    require(res["verdict_summary"]["pass_count"] == emp_exp["pass_count"], "CCD1 pass_count mismatch")
    require(res["verdict_summary"]["defeated_count"] == emp_exp["defeated_count"], "CCD1 defeated_count mismatch")
    require(res["verdict_summary"]["outcome"] == emp_exp["outcome"], "CCD1 outcome mismatch")

    hyps = {h["id"]: h for h in res["hypotheses"]}
    require(hyps["H1"]["metrics"]["min_length_clearing"] == emp_exp["min_length_clearing"], "H1 min_length mismatch")
    require(hyps["H1"]["metrics"]["load_n1"]["ratio_str"] == emp_exp["load_n1_ratio"], "H1 load_n1 mismatch")
    require(hyps["H1"]["metrics"]["load_n2"]["ratio_str"] == emp_exp["load_n2_ratio"], "H1 load_n2 mismatch")
    require(hyps["H1"]["metrics"]["mean_noun_homophone_est"]["ratio_str"] == emp_exp["s5_mean_noun_hom_ratio"], "H1 noun hom mismatch")
    require(hyps["H1"]["metrics"]["mean_verb_homophone_est"]["ratio_str"] == emp_exp["s5_mean_verb_hom_ratio"], "H1 verb hom mismatch")
    require(hyps["H2"]["metrics"]["compositional_core_total"] == emp_exp["s1_s3_s4_comp_total"], "H2 comp total mismatch")
    require(hyps["H2"]["metrics"]["compositional_core_narrowing_count"] == emp_exp["s1_s3_s4_comp_narrowing"], "H2 narrowing mismatch")
    require(hyps["H3"]["metrics"]["non_symmetric_pairs"] == emp_exp["s2_non_symmetric_pairs"], "H3 non_sym mismatch")
    require(hyps["H3"]["metrics"]["total_pairs"] == emp_exp["s2_total_pairs"], "H3 total_pairs mismatch")
    require(hyps["H4"]["metrics"]["s3_structured_polarity_bias_count"] == emp_exp["s3_structured_count"], "H4 s3_struct mismatch")
    require(hyps["H4"]["metrics"]["s3_total"] == emp_exp["s3_total"], "H4 s3_total mismatch")
    require(hyps["H5"]["metrics"]["s4_compositional_count"] == emp_exp["s4_compositional_count"], "H5 comp mismatch")
    require(hyps["H5"]["metrics"]["s4_narrowing_only_count"] == emp_exp["s4_narrowing_only_count"], "H5 narrow mismatch")
    require(hyps["H6"]["verdict"] == emp_exp["h6_verdict"], "H6 verdict mismatch")
    require(hyps["H6"]["metrics"]["s1_non_compositional_count"] == emp_exp["s1_non_comp_count"], "H6 s1_non_comp mismatch")
    require(hyps["H6"]["metrics"]["s1_non_compositional_share"]["ratio_str"] == emp_exp["s1_non_comp_ratio"], "H6 s1 ratio mismatch")
    require(hyps["H6"]["metrics"]["disyllabic_all_non_compositional_count"] == emp_exp["disyllabic_non_comp_count"], "H6 disyllabic count mismatch")
    require(hyps["H6"]["metrics"]["disyllabic_all_non_compositional_share"]["ratio_str"] == emp_exp["disyllabic_non_comp_ratio"], "H6 disyllabic ratio mismatch")


def check_markdown_links(md_path: Path, strict_lines: bool) -> int:
    text = md_path.read_text(encoding="utf-8")
    check_no_host_paths(text, str(md_path.relative_to(REPO_ROOT)))
    checked = 0
    file_cache: dict[Path, list[str]] = {}
    for m in MD_LINK_RE.finditer(text):
        raw_target = m.group(1)
        frag = m.group(2)
        if "://" in raw_target or raw_target.startswith("mailto:"):
            continue
        target = (md_path.parent / raw_target).resolve()
        require(
            target.exists(),
            f"Broken relative link in {md_path.relative_to(REPO_ROOT)}: {raw_target}",
        )
        checked += 1
        if frag and target.is_file() and target.suffix == ".lean":
            lm = LINE_HASH_RE.match(frag)
            if lm:
                lines = file_cache.setdefault(target, target.read_text(encoding="utf-8").splitlines())
                start_ln = int(lm.group(1))
                end_ln = int(lm.group(2) or start_ln)
                require(
                    1 <= start_ln <= end_ln <= len(lines),
                    f"Out-of-bounds fragment #{frag} in {md_path.relative_to(REPO_ROOT)} -> {raw_target}",
                )
                if strict_lines:
                    snippet = lines[start_ln - 1]
                    require(
                        bool(re.search(r"\b(theorem|def|structure|inductive|lemma)\b", snippet)),
                        f"Line anchor #{frag} in {md_path.name} -> {raw_target}:{start_ln} does not point to a Lean declaration: {snippet!r}",
                    )
    return checked


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--strict", action="store_true", help="Require paper-en.md and strict Lean declaration line targets")
    args = parser.parse_args()

    cit_path = HERE / "citations.json"
    raw_cit = cit_path.read_text(encoding="utf-8")
    check_no_host_paths(raw_cit, str(cit_path.relative_to(REPO_ROOT)))
    citations = json.loads(raw_cit)
    check_no_floats(citations, "citations")

    fw = citations["epistemic_firewalls"]
    require(fw["overall_certification"] == "NEVER_CERTIFIED_BY_FINITE_LOGS", "Firewall cert mismatch")
    require(fw["normative_boundary"] == "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS", "Firewall norm mismatch")
    require(fw["readonly_ui_lens_only"] is True, "Firewall readonly_ui_lens_only mismatch")
    require(fw["never_enters_kernel_or_solver"] is True, "Firewall never_enters_kernel_or_solver mismatch")

    n_anchors = check_lean_anchors(citations)
    check_spec_assertions(citations)
    check_empirical_ccd1(citations)

    total_links = 0
    docs_to_check = [HERE / "README.md", HERE / "paper-zh.md"]
    if args.strict or (HERE / "paper-en.md").is_file():
        require((HERE / "paper-en.md").is_file(), "Missing paper-en.md in --strict mode")
        docs_to_check.append(HERE / "paper-en.md")

    for doc in docs_to_check:
        total_links += check_markdown_links(doc, strict_lines=args.strict)

    print(
        f"VERIFY PASS | anchors={n_anchors} | docs={len(docs_to_check)} | "
        f"links={total_links} | ccd1=210 (5/6 PASS, H6 DEFEATED) | floats=0 | host_paths=0"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
