#!/usr/bin/env python3
"""Live-corpus verifier for the 125-theorem Ring 1-3 CGG v3.0 benchmark (`-B -O`-safe, 0 asserts)."""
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

VALID_STATUS = frozenset({
    "ABSORBED_BY_CGG_V3_CORE",
    "ABSORBED_WITH_U1_U8_EXT",
    "REQUIRES_MATHLIB_HOST_BRIDGE",
    "UNCAPTURED_WALL",
})
VALID_FIBERS = frozenset({
    "boolAndBase",
    "natAddBase",
    "natEqBase",
    "natMaxBase",
    "mat2Base",
    "prodBase",
    "Continuum_Real_Measure",
    "Quantum_Operator",
    "Pure_Type_Witness",
})
VALID_FLAGS = frozenset({
    "Idempotent",
    "RightCancellative",
    "Interchange",
    "TotalOrder",
    "NonCommutative",
    "DependentTelescope",
    "EpistemicFirewallNucleus",
})
VALID_MODULES = frozenset({
    "ValueBase",
    "PhaseSplits",
    "UniversalCombinators",
    "LiveCognition",
    "Pragmatics",
    "SpecV1_1_U1_U8",
})
VALID_WALLS = frozenset({
    "W1_DEPENDENT_TELESCOPE",
    "W2_ANALYTIC_CONTINUUM",
    "W3_OPERATOR_NONCOMMUTATIVE",
    "W4_GAME_EQUILIBRIUM",
    "W5_STOCHASTIC_MEASURE",
    "W6_MULTISTEP_CATALYTIC",
    "W7_WITNESS_CONSTRUCTION",
    "W8_META_CONJUNCTION_OR_BRIDGE",
    "W_OTHER",
})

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


def verify_125(base_dir: Path, write_receipt: bool = False) -> tuple[bool, dict[str, Any]]:
    repo_root = find_repo_root(base_dir)
    data_path = base_dir / "full_set_125_dissection.json"
    errors: list[str] = []
    if not data_path.is_file():
        return False, {"status": "FAIL", "errors": ["Missing full_set_125_dissection.json"]}

    data = json.loads(data_path.read_text(encoding="utf-8"))
    theorems = data.get("theorems", [])
    if len(theorems) != 125 or data.get("count") != 125:
        errors.append(f"Expected 125 theorems, got count={data.get('count')}, len={len(theorems)}")

    file_cache: dict[str, list[str]] = {}
    seen_keys: set[tuple[str, str]] = set()
    status_counter: Counter[str] = Counter()
    ring_status: dict[str, Counter[str]] = defaultdict(Counter)
    fiber_counter: Counter[str] = Counter()
    module_counter: Counter[str] = Counter()
    wall_counter: Counter[str] = Counter()

    for idx, t in enumerate(theorems, 1):
        if t.get("global_index") != idx:
            errors.append(f"Index mismatch at {idx}: {t.get('global_index')}")
        rel = t.get("file_path", "")
        name = t.get("theorem", "")
        lno = t.get("line_start")
        key = (rel, name)
        if key in seen_keys:
            errors.append(f"Duplicate theorem key: {key}")
        seen_keys.add(key)

        if rel not in file_cache:
            fp = repo_root / rel
            if not fp.is_file():
                errors.append(f"Missing live Lean file: {rel}")
                file_cache[rel] = []
            else:
                file_cache[rel] = fp.read_text(encoding="utf-8").splitlines()
        lines = file_cache[rel]
        if not isinstance(lno, int) or lno < 1 or lno > len(lines):
            errors.append(f"Invalid line_start {lno} for {name} in {rel}")
        else:
            m = THM_LINE_RE.match(lines[lno - 1])
            if not m or m.group(1) != name:
                errors.append(f"Live Lean line {rel}:{lno} mismatch: expected theorem {name}, got {lines[lno - 1]!r}")

        st = t.get("absorption_status")
        if st not in VALID_STATUS:
            errors.append(f"Invalid absorption_status on #{idx} {name}: {st!r}")
        else:
            status_counter[st] += 1
            ring_status[t.get("ring", "?")][st] += 1

        fb = t.get("value_base_fiber")
        if fb not in VALID_FIBERS:
            errors.append(f"Invalid value_base_fiber on #{idx} {name}: {fb!r}")
        else:
            fiber_counter[fb] += 1

        for fl in t.get("phase_flags", []):
            if fl not in VALID_FLAGS:
                errors.append(f"Invalid phase_flag on #{idx} {name}: {fl!r}")

        for mod in t.get("cgg_v3_modules_used", []):
            if mod not in VALID_MODULES:
                errors.append(f"Invalid module tag on #{idx} {name}: {mod!r}")
            else:
                module_counter[mod] += 1

        for w in t.get("walls_hit", []):
            if w not in VALID_WALLS:
                errors.append(f"Invalid wall on #{idx} {name}: {w!r}")
            else:
                wall_counter[w] += 1

        if not isinstance(t.get("wall_or_absorption_note"), str) or not t["wall_or_absorption_note"].strip():
            errors.append(f"Empty wall_or_absorption_note on #{idx} {name}")

    status = "PASS" if not errors else "FAIL"
    receipt = {
        "schema_version": "1.0.0",
        "status": status,
        "theorems_verified": f"{len(theorems)}/125" if not errors else f"{len(theorems)}/125 (errors)",
        "distinct_files_sampled": len(file_cache),
        "absorption_status_counts": dict(status_counter),
        "ring_breakdown": {k: dict(v) for k, v in sorted(ring_status.items())},
        "fiber_counts": dict(fiber_counter),
        "cgg_v3_module_counts": dict(module_counter),
        "walls_frequency": dict(wall_counter),
        "sha256_dissection": sha256_file(data_path),
        "errors": errors,
    }
    if write_receipt and status == "PASS":
        (base_dir / "full_set_125_verification_receipt.json").write_text(
            json.dumps(receipt, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
    return status == "PASS", receipt


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify 125-theorem Ring 1-3 dissection.")
    parser.add_argument("--write-receipt", action="store_true", help="Write full_set_125_verification_receipt.json.")
    args = parser.parse_args()
    ok, receipt = verify_125(HERE, write_receipt=args.write_receipt)
    print(json.dumps(receipt, ensure_ascii=False, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
