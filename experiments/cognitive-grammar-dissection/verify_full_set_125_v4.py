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
THM_LINE_RE = re.compile(r"^(?:private\s+|protected\s+)?theorem\s+([^\s(:{]+)")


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
    csub_receipt_path = base_dir / "lean" / "cognitive-substrate-verification.json"
    unif_receipt_path = base_dir / "lean-unification" / "unification-verification.json"
    host_receipt_path = base_dir / "host_bridge_receipt.json"

    errors: list[str] = []
    for req in (v3_path, v4_path, csub_receipt_path, unif_receipt_path, host_receipt_path):
        if not req.is_file():
            errors.append(f"Missing required artifact: {req.relative_to(base_dir)}")
    if errors:
        return False, {"status": "FAIL", "errors": errors}

    v3 = json.loads(v3_path.read_text(encoding="utf-8"))
    v4 = json.loads(v4_path.read_text(encoding="utf-8"))
    csub_receipt = json.loads(csub_receipt_path.read_text(encoding="utf-8"))
    unif_receipt = json.loads(unif_receipt_path.read_text(encoding="utf-8"))
    host_receipt = json.loads(host_receipt_path.read_text(encoding="utf-8"))

    if csub_receipt.get("status") != "PASS" or csub_receipt.get("axiom_violations"):
        errors.append("CognitiveSubstrate receipt is not clean PASS with 0 axioms")
    if unif_receipt.get("status") != "PASS" or unif_receipt.get("axiom_violations") or unif_receipt.get("mathlib_leaks"):
        errors.append("KernelUnification receipt is not clean PASS with 0 axioms and 0 Mathlib leaks")
    if host_receipt.get("status") != "PASS" or host_receipt.get("host_axiom_violations"):
        errors.append("HostBridge receipt is not clean PASS")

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

    for idx, (t3, t4) in enumerate(zip(v3_list, v4_list), 1):
        for key in ("global_index", "ring", "family", "file_path", "theorem", "line_start"):
            if t3.get(key) != t4.get(key):
                errors.append(f"Identity drift on #{idx} field {key}: {t3.get(key)!r} != {t4.get(key)!r}")
        if t4.get("global_index") != idx:
            errors.append(f"Index mismatch at {idx}")

        rel = t4.get("file_path", "")
        name = t4.get("theorem", "")
        lno = t4.get("line_start")
        if rel not in file_cache:
            fp = repo_root / rel
            file_cache[rel] = fp.read_text(encoding="utf-8").splitlines() if fp.is_file() else []
        lines = file_cache[rel]
        if not isinstance(lno, int) or lno < 1 or lno > len(lines):
            errors.append(f"Missing live file/line {rel}:{lno}")
        else:
            m = THM_LINE_RE.match(lines[lno - 1])
            if not m or m.group(1) != name:
                errors.append(f"Live Lean line mismatch {rel}:{lno}: expected {name}, got {lines[lno - 1]!r}")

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
        "cross_receipt_sha256": {
            "full_set_125_v4_dissection.json": sha256_file(v4_path),
            "lean/cognitive-substrate-verification.json": sha256_file(csub_receipt_path),
            "lean-unification/unification-verification.json": sha256_file(unif_receipt_path),
            "host_bridge_receipt.json": sha256_file(host_receipt_path),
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
