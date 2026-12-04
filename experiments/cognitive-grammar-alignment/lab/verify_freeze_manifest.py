#!/usr/bin/env python3
"""-B -O-safe freeze manifest verifier for `cognitive-grammar-alignment/lab` (`CGG3`).

Verifies:
1. `FREEZE-SPEC.json` matches the pinned schema, CRN seed blocks (`N=80`, disjoint from dev `1..5`),
   pre-registered criteria, and `MANIFEST_SHA256`.
2. Live `PROTOCOL.md`, `sim_engine.py`, and `run_lab.py` SHA-256 digests match `FREEZE-SPEC.json`.
3. `results.json` exists, binds to `MANIFEST_SHA256`, and enforces
   `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
MANIFEST_SHA256 = "ca62d2ad7b8461959caf69857b60e55b211faa836cf1cc423cf5ecdd41f34296"
SOURCE_HASHES = {
    "PROTOCOL.md": "efb88e2abdd3e681347412fc27135ad01107ce18ee6b2f8937d169f117a97558",
    "sim_engine.py": "1184ecb9069fd4d6487c68f71887fbcaa2ba00a9ab97465b6d60f72712167728",
    "run_lab.py": "58b9e2c3f9dd73c1db530052f8c8a603ed1de7bd70d5fc8333735b3701acb483",
}
EXPECTED_FIELDS = {
    "schema_version": 1,
    "lab": "cognitive-grammar-alignment/lab",
    "row": "CGG3",
    "version": "1.0.0",
    "n_per_arm": 80,
    "arms_total": 20,
    "total_episodes": 1600,
    "overall_certification_policy": "NEVER_CERTIFIED_BY_FINITE_LOGS",
}
BLOCK_STARTS = {
    "R1_start": 81101,
    "R2_start": 82101,
    "R3_start": 83101,
    "R4_start": 84101,
    "R5_start": 85101,
    "R6_start": 86101,
    "R7_start": 87101,
}
DEV_KEY = "dev_unit_test_seeds_disjoint"


def require(condition: bool, message: str) -> None:
    """Runtime invariant check preserved under `-O`."""
    if not condition:
        raise ValueError(message)


def verify_freeze_manifest(directory: Path = HERE) -> dict:
    freeze_path = directory / "FREEZE-SPEC.json"
    require(freeze_path.is_file(), f"Missing {freeze_path}")
    raw = freeze_path.read_bytes()
    spec = json.loads(raw)

    expected_keys = set(EXPECTED_FIELDS) | {
        "seeds",
        "frozen_file_sha256",
        "pre_registered_criteria",
    }
    require(isinstance(spec, dict) and set(spec) == expected_keys, "Unexpected FREEZE-SPEC.json schema")
    for field, expected in EXPECTED_FIELDS.items():
        actual = spec[field]
        require(type(actual) is type(expected) and actual == expected, f"Mismatch in {field}")

    seeds = spec["seeds"]
    require(
        isinstance(seeds, dict) and set(seeds) == set(BLOCK_STARTS) | {DEV_KEY},
        "Unexpected seeds schema",
    )
    dev = seeds[DEV_KEY]
    require(dev == list(range(1, 6)) and all(type(s) is int for s in dev), "Unexpected dev seeds")
    seen = set(dev)
    for key, start in BLOCK_STARTS.items():
        require(seeds[key] == start and type(seeds[key]) is int, f"Unexpected seed block {key}")
        block = range(start, start + spec["n_per_arm"])
        require(seen.isdisjoint(block), f"Overlapping seed block {key}")
        seen.update(block)

    require(spec["frozen_file_sha256"] == SOURCE_HASHES, "Frozen source hash map mismatch")
    for name, expected in SOURCE_HASHES.items():
        actual = hashlib.sha256((directory / name).read_bytes()).hexdigest()
        require(actual == expected, f"Live file SHA-256 mismatch for {name}: {actual} != {expected}")

    actual_manifest_sha = hashlib.sha256(raw).hexdigest()
    require(
        actual_manifest_sha == MANIFEST_SHA256,
        f"FREEZE-SPEC.json SHA-256 mismatch: {actual_manifest_sha} != {MANIFEST_SHA256}",
    )

    results_path = directory / "results.json"
    require(results_path.is_file(), f"Missing {results_path}")
    results = json.loads(results_path.read_bytes())
    require(
        results.get("freeze_spec_sha256") == MANIFEST_SHA256,
        "results.json freeze_spec_sha256 mismatch",
    )
    require(
        results.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "results.json missing NEVER_CERTIFIED_BY_FINITE_LOGS lock",
    )
    return spec


if __name__ == "__main__":
    verify_freeze_manifest()
    print(f"CGG3 v1.0.0 manifest, frozen sources, and results certification verified ({MANIFEST_SHA256})")
