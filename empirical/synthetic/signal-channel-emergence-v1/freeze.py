#!/usr/bin/env python3
"""SHA-256 freeze manifest writer and verifier for `signal-channel-emergence-v1`.

Pure Python 3 stdlib only. Zero bare `assert` statements (safe under `python3 -B -O`).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Dict, List

HERE = Path(__file__).resolve().parent
FREEZE_FILE = HERE / "FREEZE-SPEC.json"

LOCKED_FILES: List[str] = [
    "PROTOCOL.md",
    "freeze.py",
    "run_all.py",
    "sim_emergence.py",
    "sim_noc_routing.py",
    "test_signal_emergence.py",
]


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def build_manifest() -> Dict[str, object]:
    entries: Dict[str, Dict[str, object]] = {}
    for rel in LOCKED_FILES:
        p = HERE / rel
        if not p.is_file():
            raise FileNotFoundError(f"missing locked file: {p}")
        entries[rel] = {
            "sha256": sha256_file(p),
            "bytes": p.stat().st_size,
        }
    return {
        "schema_version": 1,
        "suite": "signal-channel-emergence-v1",
        "provenance": "author-built-synthetic",
        "epistemic_boundaries": [
            "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        ],
        "locked_files": entries,
    }


def write_manifest() -> int:
    manifest = build_manifest()
    FREEZE_FILE.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    spec_hash = sha256_file(FREEZE_FILE)
    print(f"WROTE {FREEZE_FILE.name} sha256={spec_hash} files={len(LOCKED_FILES)}")
    return 0


def verify_manifest() -> int:
    if not FREEZE_FILE.is_file():
        print(f"FAIL: missing {FREEZE_FILE}", file=sys.stderr)
        return 2
    saved = json.loads(FREEZE_FILE.read_text(encoding="utf-8"))
    locked = saved.get("locked_files")
    if not isinstance(locked, dict):
        print("FAIL: invalid locked_files schema", file=sys.stderr)
        return 2
    if sorted(locked.keys()) != sorted(LOCKED_FILES):
        print(
            f"FAIL: locked file set mismatch: got={sorted(locked.keys())} expected={sorted(LOCKED_FILES)}",
            file=sys.stderr,
        )
        return 1
    mismatches: List[str] = []
    for rel in LOCKED_FILES:
        p = HERE / rel
        if not p.is_file():
            mismatches.append(f"{rel}: MISSING")
            continue
        actual = sha256_file(p)
        expected = locked[rel].get("sha256")
        if actual != expected:
            mismatches.append(f"{rel}: expected={expected} actual={actual}")
    if mismatches:
        print("FAIL: freeze verification failed:", file=sys.stderr)
        for line in mismatches:
            print(f"  {line}", file=sys.stderr)
        return 1
    spec_hash = sha256_file(FREEZE_FILE)
    print(f"OK {FREEZE_FILE.name} sha256={spec_hash} files={len(LOCKED_FILES)}")
    return 0


def main(argv: List[str]) -> int:
    if len(argv) != 2 or argv[1] not in ("write", "verify"):
        print("usage: freeze.py <write|verify>", file=sys.stderr)
        return 2
    if argv[1] == "write":
        return write_manifest()
    return verify_manifest()


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
