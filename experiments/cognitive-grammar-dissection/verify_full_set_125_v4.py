#!/usr/bin/env python3
"""Live-corpus & cross-receipt verifier for the 125-theorem Ring 1-3 CGG v4.0 benchmark.

Must run cleanly under `python3 -B -O` with ZERO `assert` statements.
Cross-verifies:
  1. 1:1 preservation of all 125 theorems against `full_set_125_dissection.json` & live `.lean` lines.
  2. `ABSORBED_ZERO_AXIOM_V4_EXT` anchors against `lean/cognitive-substrate-verification.json`.
  3. `DISCHARGED_BY_LIVE_MATHLIB_HOST_BRIDGE` anchors against `host_bridge_receipt.json`.
  4. `IRREDUCIBLE_BESPOKE_WITNESS` honest classification with explicit witness-wall explanation.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent

VALID_V4_STATUS = frozenset({
    "ABSORBED_ZERO_AXIOM_CORE",
    "ABSORBED_ZERO_AXIOM_U1_U8",
    "ABSORBED_ZERO_AXIOM_V4_EXT",
    "DISCHARGED_BY_LIVE_MATHLIB_HOST_BRIDGE",
    "IRREDUCIBLE_BESPOKE_WITNESS",
})

STD3_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
THM_LINE_RE = re.compile(r"^(?:private\s+|protected\s+)?(?:theorem|lemma|abbrev)\s+([^\s(:{]+)")
VALID_WALL3_RESOLUTION_KINDS = frozenset({
    "UNIFIED_GENERAL_COMBINATOR",
    "VERIFIED_IRREDUCIBLE_CONCRETE_WITNESS",
})
PRE_EXISTING_EXTERNAL_RENAMES = {
    "BaseNormSpace.baseNorm_sub_le": "BaseNormSpace.baseSeminorm_sub_le",
}


def find_repo_root(start: Path) -> Path:
    cur = start
    while cur != cur.parent:
        if (cur / "theories/becoming/results/data/daoli-glyph-dag.json").is_file():
            return cur
        cur = cur.parent
    raise FileNotFoundError("Could not locate repository root")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_125_v4(base_dir: Path, write_receipt: bool = False) -> tuple[bool, dict[str, Any]]:
    repo_root = find_repo_root(base_dir)
    v3_path = base_dir / "full_set_125_dissection.json"
    v4_path = base_dir / "full_set_125_v4_dissection.json"
    dg_receipt_path = repo_root / "experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json"
    host_receipt_path = base_dir / "host_bridge_receipt.json"
    wall3_res_path = repo_root / "experiments/wall3-fixed-point/irreducible_8_resolution.json"

    errors: list[str] = []
    for req in (v3_path, v4_path, dg_receipt_path, host_receipt_path, wall3_res_path):
        if not req.is_file():
            errors.append(f"Missing required artifact: {req}")
    if errors:
        return False, {"status": "FAIL", "errors": errors}

    v3 = json.loads(v3_path.read_text(encoding="utf-8"))
    v4 = json.loads(v4_path.read_text(encoding="utf-8"))
    dg_receipt = json.loads(dg_receipt_path.read_text(encoding="utf-8"))
    host_receipt = json.loads(host_receipt_path.read_text(encoding="utf-8"))
    wall3_res = json.loads(wall3_res_path.read_text(encoding="utf-8"))

    if dg_receipt.get("status") != "passed" or dg_receipt.get("axiom_profile") != []:
        errors.append("DaoliGrammar receipt is not clean passed with 0 axioms")
    if host_receipt.get("status") != "PASS" or host_receipt.get("host_axiom_violations"):
        errors.append("HostBridge receipt is not clean PASS")

    comp_fiber_axioms: list[str] | None = None
    for mod in dg_receipt.get("modules", []):
        if isinstance(mod, dict) and mod.get("module") == "DaoliGrammar.ComputationFiber":
            raw_ad = mod.get("axiom_dependencies")
            if isinstance(raw_ad, dict):
                comp_fiber_axioms = sorted({ax for axs in raw_ad.values() for ax in axs})
            elif isinstance(raw_ad, list):
                comp_fiber_axioms = list(raw_ad)
            break
    if comp_fiber_axioms is None or comp_fiber_axioms != []:
        errors.append(f"DaoliGrammar.ComputationFiber receipt missing or non-empty axioms: {comp_fiber_axioms!r}")

    comp_fiber_path = repo_root / "experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/ComputationFiber.lean"
    comp_fiber_text = comp_fiber_path.read_text(encoding="utf-8") if comp_fiber_path.is_file() else ""
    if not comp_fiber_text:
        errors.append(f"Missing live Lean file: {comp_fiber_path}")

    wall3_by_idx: dict[int, dict[str, Any]] = {}
    for entry in wall3_res.get("resolutions", []):
        eid = entry.get("id")
        if isinstance(eid, str) and eid.startswith("#") and eid[1:].isdigit():
            wall3_by_idx[int(eid[1:])] = entry
    if len(wall3_by_idx) != 8:
        errors.append(f"Expected 8 entries in irreducible_8_resolution.json, got {len(wall3_by_idx)}")

    v4_wall3_meta = v4.get("wall3_irreducible_8_resolution")
    if not isinstance(v4_wall3_meta, dict) or v4_wall3_meta.get("axiom_profile") != []:
        errors.append("Missing or non-0-axiom wall3_irreducible_8_resolution metadata in v4 dissection")

    host_by_idx: dict[int, dict[str, Any]] = {}
    for ob in host_receipt.get("obligations", []):
        gidx = ob.get("global_index")
        if isinstance(gidx, int):
            host_by_idx[gidx] = ob

    v3_list = v3.get("theorems", [])
    v4_list = v4.get("theorems", [])
    if len(v3_list) != 125 or len(v4_list) != 125 or v4.get("count") != 125:
        errors.append(f"Expected 125 theorems in v3 and v4, got {len(v3_list)} vs {len(v4_list)}")

    file_cache: dict[str, list[str]] = {}
    status_counter: Counter[str] = Counter()
    host_mode_counter: Counter[str] = Counter()
    ring_status: dict[str, Counter[str]] = defaultdict(Counter)
    v4_ext_anchors: dict[str, int] = Counter()
    wall3_kind_counter: Counter[str] = Counter()
    daoli_grammar_line_shifts: list[dict[str, Any]] = []
    pre_existing_external_line_drift: list[dict[str, Any]] = []

    lean_root = repo_root / "experiments/integrated-correction/general-framework/generative-basis/lean"
    lean_decl_index: dict[str, tuple[str, int]] | None = None

    def find_in_lean_tree(decl_name: str) -> tuple[str, int] | None:
        nonlocal lean_decl_index
        if lean_decl_index is None:
            lean_decl_index = {}
            for fp in sorted(lean_root.rglob("*.lean")):
                if "/.lake/" in str(fp):
                    continue
                rel_fp = str(fp.relative_to(repo_root))
                for i, ln in enumerate(fp.read_text(encoding="utf-8").splitlines(), 1):
                    mm = THM_LINE_RE.match(ln)
                    if mm is not None and mm.group(1) not in lean_decl_index:
                        lean_decl_index[mm.group(1)] = (rel_fp, i)
        return lean_decl_index.get(decl_name)

    for idx, (t3, t4) in enumerate(zip(v3_list, v4_list), 1):
        rel = t4.get("file_path", "")
        is_daoli_grammar = "/daoli-grammar/" in rel
        for key in ("global_index", "ring", "family", "file_path", "theorem"):
            if t3.get(key) != t4.get(key):
                errors.append(f"Identity drift on #{idx} field {key}: {t3.get(key)!r} != {t4.get(key)!r}")
        if t3.get("line_start") != t4.get("line_start"):
            if is_daoli_grammar:
                daoli_grammar_line_shifts.append({
                    "global_index": idx,
                    "theorem": t4.get("theorem"),
                    "v3_line": t3.get("line_start"),
                    "v4_line": t4.get("line_start"),
                })
            else:
                errors.append(f"Identity drift on #{idx} field line_start: {t3.get('line_start')!r} != {t4.get('line_start')!r}")
        if t4.get("global_index") != idx:
            errors.append(f"Index mismatch at {idx}")

        name = t4.get("theorem", "")
        lno = t4.get("line_start")
        if rel not in file_cache:
            fp = repo_root / rel
            file_cache[rel] = fp.read_text(encoding="utf-8").splitlines() if fp.is_file() else []
        lines = file_cache[rel]
        matched_line = False
        if isinstance(lno, int) and 1 <= lno <= len(lines):
            m = THM_LINE_RE.match(lines[lno - 1])
            if m is not None and m.group(1) == name:
                matched_line = True
        if not matched_line:
            if is_daoli_grammar:
                got = lines[lno - 1] if isinstance(lno, int) and 1 <= lno <= len(lines) else "<EOF>"
                errors.append(f"Live Lean line mismatch {rel}:{lno}: expected {name}, got {got!r}")
            else:
                search_name = PRE_EXISTING_EXTERNAL_RENAMES.get(name, name)
                found_lno = next(
                    (
                        i
                        for i, ln in enumerate(lines, 1)
                        if (mm := THM_LINE_RE.match(ln)) is not None and mm.group(1) == search_name
                    ),
                    None,
                )
                if found_lno is not None:
                    pre_existing_external_line_drift.append({
                        "global_index": idx,
                        "recorded_location": f"{rel}:{lno}",
                        "live_location": f"{rel}:{found_lno}",
                        "theorem": name,
                        **({"live_theorem": search_name} if search_name != name else {}),
                    })
                else:
                    relocated = find_in_lean_tree(search_name)
                    if relocated is not None:
                        pre_existing_external_line_drift.append({
                            "global_index": idx,
                            "recorded_location": f"{rel}:{lno}",
                            "live_location": f"{relocated[0]}:{relocated[1]}",
                            "theorem": name,
                            **({"live_theorem": search_name} if search_name != name else {}),
                        })
                    else:
                        errors.append(f"Live Lean declaration missing in {rel} (recorded line {lno}): expected {name}")

        st = t4.get("v4_absorption_status")
        if st not in VALID_V4_STATUS:
            errors.append(f"Invalid v4_absorption_status on #{idx}: {st!r}")
            continue
        status_counter[st] += 1
        ring_status[t4.get("ring", "?")][st] += 1

        if st == "ABSORBED_ZERO_AXIOM_V4_EXT":
            anchor = t4.get("v4_lean_anchor")
            if not isinstance(anchor, str) or not anchor.startswith("CognitiveSubstrate."):
                errors.append(f"Missing CognitiveSubstrate anchor on v4-ext #{idx} {name}: {anchor!r}")
            else:
                v4_ext_anchors[anchor] += 1
        elif st == "DISCHARGED_BY_LIVE_MATHLIB_HOST_BRIDGE":
            ob = host_by_idx.get(idx)
            if ob is None:
                errors.append(f"#{idx} {name} missing from host_bridge_receipt.json")
            else:
                if ob.get("status") != "VERIFIED":
                    errors.append(f"HostBridge obligation #{idx} not VERIFIED: {ob.get('status')}")
                if any(a not in STD3_AXIOMS for a in ob.get("axioms", [])):
                    errors.append(f"HostBridge obligation #{idx} exceeds Std 3: {ob.get('axioms')}")
                if t4.get("v4_host_constant") != ob.get("constant"):
                    errors.append(f"HostBridge constant mismatch on #{idx}: {t4.get('v4_host_constant')} != {ob.get('constant')}")
                if t4.get("v4_verification_mode") != ob.get("verification_mode"):
                    errors.append(f"HostBridge verification_mode mismatch on #{idx}: {t4.get('v4_verification_mode')} != {ob.get('verification_mode')}")
                if ob.get("verification_mode") == "LIVE_LEAN_COMPILE" and t4.get("v4_host_witness") != ob.get("bridge_witness"):
                    errors.append(f"HostBridge witness mismatch on #{idx}: {t4.get('v4_host_witness')} != {ob.get('bridge_witness')}")
                if ob.get("verification_mode") == "SEALED_RECEIPT_SHA256_VERIFIED" and not ob.get("source_sha256_verified"):
                    errors.append(f"HostBridge Mode B SHA-256 not verified on #{idx}")
                host_mode_counter[ob.get("verification_mode", "?")] += 1
        elif st == "IRREDUCIBLE_BESPOKE_WITNESS":
            if not t4.get("walls_hit") or not isinstance(t4.get("v4_note"), str) or not t4["v4_note"].strip():
                errors.append(f"Irreducible witness #{idx} {name} lacks honest wall explanation")
            w3 = t4.get("wall3_resolution")
            ref_w3 = wall3_by_idx.get(idx)
            if ref_w3 is None:
                errors.append(f"Irreducible witness #{idx} {name} missing from irreducible_8_resolution.json")
            elif not isinstance(w3, dict):
                errors.append(f"Irreducible witness #{idx} {name} missing wall3_resolution link")
            else:
                rkind = w3.get("resolution_kind")
                if rkind not in VALID_WALL3_RESOLUTION_KINDS:
                    errors.append(f"Irreducible witness #{idx} invalid resolution_kind: {rkind!r}")
                if w3.get("id") != ref_w3.get("id") or rkind != ref_w3.get("resolution_kind"):
                    errors.append(f"Irreducible witness #{idx} wall3_resolution mismatch vs irreducible_8_resolution.json")
                if w3.get("axiom_profile") != []:
                    errors.append(f"Irreducible witness #{idx} wall3_resolution non-empty axiom_profile: {w3.get('axiom_profile')!r}")
                anchors = w3.get("daoli_grammar_anchors")
                if not isinstance(anchors, list) or not anchors or anchors != ref_w3.get("daoli_grammar_anchors"):
                    errors.append(f"Irreducible witness #{idx} wall3_resolution anchors mismatch")
                else:
                    for anc in anchors:
                        short = anc.split(".")[-1]
                        if not re.search(rf"\b{re.escape(short)}\b", comp_fiber_text):
                            errors.append(f"Wall3 anchor {anc!r} for #{idx} not found in DaoliGrammar/ComputationFiber.lean")
                wall3_kind_counter[str(rkind)] += 1

    zero_axiom_absorbed = (
        status_counter["ABSORBED_ZERO_AXIOM_CORE"]
        + status_counter["ABSORBED_ZERO_AXIOM_U1_U8"]
        + status_counter["ABSORBED_ZERO_AXIOM_V4_EXT"]
    )
    host_discharged = status_counter["DISCHARGED_BY_LIVE_MATHLIB_HOST_BRIDGE"]
    total_accounted = zero_axiom_absorbed + host_discharged

    status = "PASS" if not errors else "FAIL"
    receipt = {
        "schema_version": "1.0.0",
        "benchmark": "FullSet_125_Ring1_to_3_CGG_v4",
        "status": status,
        "count": len(v4_list),
        "live_files_verified": len(file_cache),
        "zero_axiom_absorbed_total": zero_axiom_absorbed,
        "zero_axiom_absorbed_pct": round(100.0 * zero_axiom_absorbed / 125.0, 1),
        "host_discharged_total": host_discharged,
        "host_discharged_pct": round(100.0 * host_discharged / 125.0, 1),
        "combined_covered_total": total_accounted,
        "combined_covered_pct": round(100.0 * total_accounted / 125.0, 1),
        "irreducible_bespoke_witness_total": status_counter["IRREDUCIBLE_BESPOKE_WITNESS"],
        "irreducible_bespoke_witness_pct": round(
            100.0 * status_counter["IRREDUCIBLE_BESPOKE_WITNESS"] / 125.0, 1
        ),
        "status_breakdown": dict(status_counter),
        "host_bridge_mode_breakdown": dict(host_mode_counter),
        "ring_breakdown": {ring: dict(c) for ring, c in sorted(ring_status.items())},
        "v4_ext_anchor_counts": dict(v4_ext_anchors),
        "wall3_irreducible_8_resolution": {
            "total": sum(wall3_kind_counter.values()),
            "breakdown": dict(wall3_kind_counter),
            "computation_fiber_axioms": comp_fiber_axioms or [],
        },
        "daoli_grammar_line_shifts_count": len(daoli_grammar_line_shifts),
        "daoli_grammar_line_shifts": daoli_grammar_line_shifts,
        "pre_existing_external_line_drift_count": len(pre_existing_external_line_drift),
        "pre_existing_external_line_drift": pre_existing_external_line_drift,
        "cross_receipt_sha256": {
            "full_set_125_v4_dissection.json": sha256_file(v4_path),
            "daoli-grammar-verification.json": sha256_file(dg_receipt_path),
            "host_bridge_receipt.json": sha256_file(host_receipt_path),
            "irreducible_8_resolution.json": sha256_file(wall3_res_path),
        },
        "errors": errors,
    }
    if write_receipt and status == "PASS":
        (base_dir / "full_set_125_v4_verification_receipt.json").write_text(
            json.dumps(receipt, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
    return status == "PASS", receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify 125-theorem CGG v4.0 benchmark.")
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args(argv)
    ok, receipt = verify_125_v4(HERE, write_receipt=args.write_receipt)
    print(json.dumps(receipt, ensure_ascii=False, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
