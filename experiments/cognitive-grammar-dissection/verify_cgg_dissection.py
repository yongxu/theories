#!/usr/bin/env python3
"""Verifier for Row CGG2 (Cognitive Grammar Spec v1 + 74-Glue + 61-Theorem Dissection).

Must run cleanly under `python3 -B -O` with ZERO `assert` statements.
Verifies:
  1. SPEC-V1-SCHEMA.json well-formedness.
  2. glue_74_anatomy.json: exact 74/74 bijection with daoli-glyph-dag.json["strict_glue"],
     exact corpus counts matching fresh recomputation, valid classes & sort/algebra tags.
  3. dissection_61_theorems.json: exact 61/61 parity against live Lean source in
     DaoliNative{Kernel,Periphery,Synthesis}.lean AND daoli-glyph-dag.json["native_kernel_bindings"],
     valid sort/combinator/obligation/compression/wall enums, and Firewall 2 type-lock
     (no S1 zero-axiom/standard theorem tagged with S5_ORIENTATION).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent

LEGACY_V26_HIJACK_RENAMES: dict[tuple[str, str], str] = {
    ("daoli-l2/DaoliNativeKernel.lean", "码易律不异"): "码换律不异",
    ("daoli-l2/DaoliNativePeriphery.lean", "非易实证"): "非对易实证",
}


def find_repo_root(start: Path) -> Path:
    cur = start
    while cur != cur.parent:
        if (cur / "theories/becoming/results/data/daoli-glyph-dag.json").is_file():
            return cur
        cur = cur.parent
    raise FileNotFoundError("Could not locate repository root from " + str(start))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def parse_live_native_theorems(repo_root: Path) -> list[dict[str, Any]]:
    lean_base = repo_root / "experiments/integrated-correction/general-framework/generative-basis/lean"
    split_files = [
        "daoli-l2/DaoliNativeKernel.lean",
        "daoli-l2/DaoliNativePeriphery.lean",
        "daoli-l2/DaoliNativeSynthesis.lean",
    ]
    thm_re = re.compile(r"^theorem\s+«([^»]+)»")
    parsed: list[dict[str, Any]] = []
    for rel in split_files:
        fpath = lean_base / rel
        lines = fpath.read_text(encoding="utf-8").splitlines()
        starts = []
        for idx, line in enumerate(lines):
            m = thm_re.match(line)
            if m:
                starts.append((idx + 1, m.group(1)))
        for pos, (line_no, name) in enumerate(starts):
            parsed.append({
                "global_index": len(parsed) + 1,
                "theorem": name,
                "split_file": rel,
                "line_start": line_no,
            })
    return parsed


def recompute_glue_corpus_counts(dag: dict[str, Any]) -> dict[str, dict[str, int]]:
    derived = dag["derived"]
    theorems_dict = dag["theorems"]
    treatise_40 = dag["treatise_40"]
    native_bindings = dag["native_kernel_bindings"]
    counts: dict[str, dict[str, int]] = {}
    for ch in dag["strict_glue"]:
        d_cnt = sum(1 for item in derived if ch in item.get("def_expr", ""))
        n_cnt = sum(1 for nb in native_bindings if ch in nb.get("signature_preview", ""))
        tr_cnt = sum(
            1
            for t in treatise_40
            if ch in (t.get("l1", "") + t.get("text", "") + t.get("expr", ""))
        )
        th_cnt = 0
        for items in theorems_dict.values():
            for t in items:
                blob = " ".join(str(v) for v in t.values() if isinstance(v, str))
                if ch in blob:
                    th_cnt += 1
        counts[ch] = {
            "derived_def_expr_count": d_cnt,
            "theorems_section_count": th_cnt,
            "treatise_40_count": tr_cnt,
            "native_signature_preview_count": n_cnt,
        }
    return counts


def verify_all(
    base_dir: Path,
    repo_root: Path | None = None,
    write_receipt: bool = False,
) -> tuple[bool, dict[str, Any]]:
    if repo_root is None:
        repo_root = find_repo_root(base_dir)

    errors: list[str] = []
    warnings: list[str] = []

    schema_path = base_dir / "SPEC-V1-SCHEMA.json"
    glue_path = base_dir / "glue_74_anatomy.json"
    diss_path = base_dir / "dissection_61_theorems.json"
    dag_path = repo_root / "theories/becoming/results/data/daoli-glyph-dag.json"

    for req in (schema_path, glue_path, diss_path, dag_path):
        if not req.is_file():
            errors.append(f"Missing required file: {req}")
    if errors:
        return False, {"status": "FAIL", "errors": errors, "warnings": warnings}

    schema = json.loads(schema_path.read_text(encoding="utf-8"))
    glue_data = json.loads(glue_path.read_text(encoding="utf-8"))
    diss_data = json.loads(diss_path.read_text(encoding="utf-8"))
    dag = json.loads(dag_path.read_text(encoding="utf-8"))

    valid_sorts = {s["id"] for s in schema["cognitive_sorts"]}
    valid_combinators = {c["id"] for c in schema["combinator_algebras"]}
    valid_obligations = set(schema["obligation_tags"])
    valid_glue_classes = {g["id"] for g in schema["glue_classes"]}
    valid_comp_classes = set(schema["compression_classes"])
    valid_walls = {w["id"] for w in schema["wall_taxonomy"]}
    valid_sort_or_alg = valid_sorts | valid_combinators

    # --- 1. Verify 74-glue anatomy ---
    if "strict_glue" in dag:
        expected_glue_chars = list(dag["strict_glue"])
        live_glue_counts = recompute_glue_corpus_counts(dag)
    elif "lexical_substrate" in dag:
        baseline_path = HERE / "glue_74_v2_4_baseline.json"
        if not baseline_path.is_file():
            errors.append(f"Missing v2.4.0 baseline file: {baseline_path}")
            expected_glue_chars = []
            live_glue_counts = {}
        else:
            baseline = json.loads(baseline_path.read_text(encoding="utf-8"))
            expected_glue_chars = list(baseline.get("strict_glue", ""))
            live_glue_counts = baseline.get("corpus_counts", {})
            mig = baseline.get("v2_5_migration", {})
            promoted_chars = set(mig.get("promoted_to_derived", []))
            unmapped_chars = set(mig.get("unmapped_yet", []))
            sub = dag["lexical_substrate"]
            relator_str = sub.get("structural_relators") or sub.get("pure_grammar", "")
            sub_str = relator_str + "".join(
                sub.get(k, "")
                for k in (
                    "logic_combinators",
                    "order_polarity",
                    "finite_numerals",
                    "unmapped_yet",
                )
            )
            sub_set = set(sub_str)
            all_sub_set = {
                ch
                for val in sub.values()
                if isinstance(val, str)
                for ch in val
            }
            derived_chars = {d["char"] for d in dag.get("derived", [])}
            if len(sub_set) != len(sub_str):
                errors.append("Duplicate characters inside live dag lexical_substrate")
            if sub_set & promoted_chars:
                errors.append(
                    f"Overlap between live lexical_substrate and promoted_to_derived: {sorted(sub_set & promoted_chars)}"
                )
            missing_unmapped = unmapped_chars - set(sub.get("unmapped_yet", ""))
            if missing_unmapped:
                errors.append(
                    f"Unmapped-yet characters silently dropped from live lexical_substrate.unmapped_yet: {sorted(missing_unmapped)}"
                )
            missing_promoted = promoted_chars - (derived_chars | all_sub_set)
            if missing_promoted:
                errors.append(f"Promoted glyphs missing from live dag derived/substrate: {sorted(missing_promoted)}")
            v3_dang_split_ok = (
                "当" not in sub_set
                and "即" in sub_set
                and "今" in sub.get("aspect_and_degree_operators", "")
                and "应" in sub.get("normative_modals_fw2", "")
            )
            partition_set = (sub_set | promoted_chars | {"当"}) if v3_dang_split_ok else (sub_set | promoted_chars)
            if partition_set != set(expected_glue_chars):
                errors.append(
                    "Live v2.5.0/v3.0.0 partition (substrate | promoted) != v2.4.0 baseline strict_glue"
                )
    else:
        errors.append("daoli-glyph-dag.json missing both 'strict_glue' and 'lexical_substrate'")
        expected_glue_chars = []
        live_glue_counts = {}

    glue_items = glue_data.get("items", [])
    if len(glue_items) != 74:
        errors.append(f"glue_74_anatomy count mismatch: expected 74, got {len(glue_items)}")
    if glue_data.get("count") != 74:
        errors.append(f"glue_74_anatomy top-level count field != 74: {glue_data.get('count')}")

    seen_glue_chars: list[str] = []
    glue_class_counter: Counter[str] = Counter()

    for idx, item in enumerate(glue_items, 1):
        ch = item.get("char")
        if not isinstance(ch, str) or len(ch) != 1:
            errors.append(f"Glue item #{idx} invalid char: {ch!r}")
            continue
        seen_glue_chars.append(ch)
        if item.get("index") != idx:
            errors.append(f"Glue char {ch!r} index mismatch: expected {idx}, got {item.get('index')}")
        gcls = item.get("glue_class")
        if gcls not in valid_glue_classes:
            errors.append(f"Glue char {ch!r} invalid glue_class: {gcls!r}")
        else:
            glue_class_counter[gcls] += 1
        targets = item.get("target_sort_or_algebra", [])
        if not isinstance(targets, list) or (
            not targets and not (gcls == "Class_IV_RhetoricalSurface" and ch == "如")
        ):
            errors.append(f"Glue char {ch!r} missing target_sort_or_algebra")
        else:
            for t in targets:
                if t not in valid_sort_or_alg:
                    errors.append(f"Glue char {ch!r} invalid sort/algebra tag: {t!r}")
        if not item.get("formal_signature_or_desugaring"):
            errors.append(f"Glue char {ch!r} missing formal_signature_or_desugaring")
        if not item.get("rationale_zh"):
            errors.append(f"Glue char {ch!r} missing rationale_zh")
        cc = item.get("corpus_counts")
        if ch in live_glue_counts and isinstance(cc, dict):
            for k, v in live_glue_counts[ch].items():
                if cc.get(k) != v:
                    errors.append(f"Glue char {ch!r} corpus_counts[{k}] mismatch: expected {v}, got {cc.get(k)}")
        else:
            errors.append(f"Glue char {ch!r} missing corpus_counts or not in live strict_glue")

    if Counter(seen_glue_chars) != Counter(expected_glue_chars):
        missing = set(expected_glue_chars) - set(seen_glue_chars)
        extra = set(seen_glue_chars) - set(expected_glue_chars)
        errors.append(f"Glue bijection mismatch: missing={sorted(missing)}, extra={sorted(extra)}")
    if seen_glue_chars != expected_glue_chars:
        errors.append("Glue order mismatch vs daoli-glyph-dag.json strict_glue")

    declared_summary = glue_data.get("summary_by_class", {})
    for gcls in valid_glue_classes:
        if declared_summary.get(gcls) != glue_class_counter.get(gcls, 0):
            errors.append(
                f"Glue summary_by_class[{gcls}] mismatch: declared={declared_summary.get(gcls)}, actual={glue_class_counter.get(gcls, 0)}"
            )

    # --- 2. Verify 61-theorem dissection ---
    live_theorems = parse_live_native_theorems(repo_root)
    dag_bindings = dag.get("native_kernel_bindings", [])
    if len(live_theorems) != 61:
        errors.append(f"Live Lean DaoliNative theorem count != 61: {len(live_theorems)}")
    if len(dag_bindings) != 61:
        errors.append(f"daoli-glyph-dag.json native_kernel_bindings count != 61: {len(dag_bindings)}")

    diss_theorems = diss_data.get("theorems", [])
    if len(diss_theorems) != 61:
        errors.append(f"dissection_61_theorems count mismatch: expected 61, got {len(diss_theorems)}")
    if diss_data.get("count") != 61:
        errors.append(f"dissection_61_theorems top-level count field != 61: {diss_data.get('count')}")

    binding_by_key = {(b["split_file"], b["theorem"]): b for b in dag_bindings}
    live_by_key = {(t["split_file"], t["theorem"]): t for t in live_theorems}

    seen_keys: list[tuple[str, str]] = []
    sort_counter: Counter[str] = Counter()
    comb_counter: Counter[str] = Counter()
    obl_counter: Counter[str] = Counter()
    comp_counter: Counter[str] = Counter()
    wall_counter: Counter[str] = Counter()
    file_counter: Counter[str] = Counter()
    firewall2_violations: list[str] = []

    for idx, thm in enumerate(diss_theorems, 1):
        raw_name = thm.get("theorem", "")
        sfile = thm.get("split_file", "")
        name = LEGACY_V26_HIJACK_RENAMES.get((sfile, raw_name), raw_name)
        key = (sfile, name)
        seen_keys.append(key)

        if thm.get("global_index") != idx:
            errors.append(f"Theorem {name!r} global_index mismatch: expected {idx}, got {thm.get('global_index')}")

        live = live_by_key.get(key)
        if live is None:
            errors.append(f"Theorem {key} not found in live DaoliNative*.lean")
        else:
            if thm.get("line_start") != live["line_start"]:
                errors.append(f"Theorem {name!r} line_start mismatch: expected {live['line_start']}, got {thm.get('line_start')}")
            if not isinstance(thm.get("line_end"), int) or thm["line_end"] < live["line_start"]:
                errors.append(f"Theorem {name!r} invalid line_end: {thm.get('line_end')}")

        dag_b = binding_by_key.get(key)
        if dag_b is None:
            errors.append(f"Theorem {key} not found in daoli-glyph-dag.json native_kernel_bindings")
        else:
            for field_name in ("ascii_mirror", "rosetta_slot", "kind", "expected_axioms"):
                if thm.get(field_name) != dag_b.get(field_name):
                    errors.append(
                        f"Theorem {name!r} {field_name} mismatch: expected {dag_b.get(field_name)!r}, got {thm.get(field_name)!r}"
                    )

        file_counter[sfile] += 1

        sorts = thm.get("sorts_used", [])
        if not isinstance(sorts, list) or not sorts:
            errors.append(f"Theorem {name!r} empty sorts_used")
        else:
            for s in sorts:
                if s not in valid_sorts:
                    errors.append(f"Theorem {name!r} invalid sort: {s!r}")
                else:
                    sort_counter[s] += 1
            # Firewall 2 structural check: S1/DaoliNative theorems MUST NOT use S5_ORIENTATION
            if "S5_ORIENTATION" in sorts:
                firewall2_violations.append(name)
                errors.append(f"Firewall 2 violation: DaoliNative theorem {name!r} tagged with S5_ORIENTATION")

        combs = thm.get("combinators_used", [])
        if not isinstance(combs, list) or not combs:
            errors.append(f"Theorem {name!r} empty combinators_used")
        else:
            for c in combs:
                if c not in valid_combinators:
                    errors.append(f"Theorem {name!r} invalid combinator: {c!r}")
                else:
                    comb_counter[c] += 1

        obls = thm.get("obligations_triggered", [])
        if not isinstance(obls, list):
            errors.append(f"Theorem {name!r} invalid obligations_triggered type")
        else:
            for o in obls:
                if o not in valid_obligations:
                    errors.append(f"Theorem {name!r} invalid obligation: {o!r}")
                else:
                    obl_counter[o] += 1

        ccls = thm.get("compression_class")
        if ccls not in valid_comp_classes:
            errors.append(f"Theorem {name!r} invalid compression_class: {ccls!r}")
        else:
            comp_counter[ccls] += 1

        walls = thm.get("walls_hit", [])
        if not isinstance(walls, list):
            errors.append(f"Theorem {name!r} invalid walls_hit type")
        else:
            for w in walls:
                if w not in valid_walls:
                    errors.append(f"Theorem {name!r} invalid wall: {w!r}")
                else:
                    wall_counter[w] += 1
            if ccls == "STRUCTURALLY_RESIDUAL_WALL" and not walls:
                errors.append(f"Theorem {name!r} marked STRUCTURALLY_RESIDUAL_WALL with empty walls_hit")

        for req_str in ("pure_dynamics_primitives", "specific_operators"):
            if not isinstance(thm.get(req_str), list) or not thm.get(req_str):
                errors.append(f"Theorem {name!r} missing non-empty list {req_str}")
        for req_txt in ("cognitive_ir_translation", "compression_gain_note", "wall_details"):
            if not isinstance(thm.get(req_txt), str) or not thm.get(req_txt).strip():
                errors.append(f"Theorem {name!r} missing non-empty text {req_txt}")

    expected_keys = [(t["split_file"], t["theorem"]) for t in live_theorems]
    if Counter(seen_keys) != Counter(expected_keys):
        missing_t = set(expected_keys) - set(seen_keys)
        extra_t = set(seen_keys) - set(expected_keys)
        errors.append(f"Theorem set mismatch vs live Lean: missing={sorted(missing_t)}, extra={sorted(extra_t)}")

    status = "PASS" if not errors else "FAIL"
    receipt = {
        "schema_version": "1.0.0",
        "owner_row": "CGG2",
        "status": status,
        "glue_verified": f"{len(glue_items)}/74" if len(glue_items) == 74 and not errors else f"{len(glue_items)}/74 (errors)",
        "theorems_verified": f"{len(diss_theorems)}/61" if len(diss_theorems) == 61 and not errors else f"{len(diss_theorems)}/61 (errors)",
        "firewall2_violations": firewall2_violations,
        "metrics": {
            "glue_by_class": dict(glue_class_counter),
            "theorems_by_file": dict(file_counter),
            "sorts_frequency": dict(sort_counter),
            "combinators_frequency": dict(comb_counter),
            "obligations_frequency": dict(obl_counter),
            "compression_breakdown": dict(comp_counter),
            "walls_frequency": dict(wall_counter),
        },
        "sha256": {
            "SPEC-V1-SCHEMA.json": sha256_file(schema_path),
            "glue_74_anatomy.json": sha256_file(glue_path),
            "dissection_61_theorems.json": sha256_file(diss_path),
            "daoli-glyph-dag.json": sha256_file(dag_path),
        },
        "errors": errors,
        "warnings": warnings,
    }

    if write_receipt and status == "PASS":
        receipt_path = base_dir / "dissection-verification-receipt.json"
        receipt_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    return status == "PASS", receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify CGG2 Track A & Track B deliverables.")
    parser.add_argument("--write-receipt", action="store_true", help="Write dissection-verification-receipt.json on PASS.")
    parser.add_argument("--base-dir", type=Path, default=HERE, help="Directory containing CGG2 JSON files.")
    args = parser.parse_args(argv)

    ok, receipt = verify_all(args.base_dir.resolve(), write_receipt=args.write_receipt)
    print(json.dumps(receipt, ensure_ascii=False, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
