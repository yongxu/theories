"""Write or verify FREEZE-SPEC.json for dep-cut-resilience-v1."""

from __future__ import annotations

import hashlib
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SPEC = HERE / "FREEZE-SPEC.json"
FROZEN = [
    "empirical/external/dep-cut-resilience-v1/PROTOCOL.md",
    "empirical/external/dep-cut-resilience-v1/cargo_semver.py",
    "empirical/external/dep-cut-resilience-v1/fetch.py",
    "empirical/external/dep-cut-resilience-v1/resolver.py",
    "empirical/external/dep-cut-resilience-v1/pipeline.py",
    "empirical/external/dep-cut-resilience-v1/analyze.py",
    "empirical/external/dep-cut-resilience-v1/freeze.py",
    "mirror/hypergraph_cut.py",
]


def digests() -> dict:
    return {rel: hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() for rel in FROZEN}


def write(note: str) -> None:
    if SPEC.exists():
        raise SystemExit("FREEZE-SPEC.json already exists; record a deviation instead of refreezing.")
    spec = {
        "experiment": "dep-cut-resilience-v1",
        "status": "FROZEN_BEFORE_OUTCOME_COLLECTION",
        "frozen_utc": datetime.now(timezone.utc).isoformat(),
        "base_commit": "f2273b62de",
        "registration_kind": "pre-analysis registration on retrospective public data (not prospective)",
        "note": note,
        "file_sha256": digests(),
    }
    SPEC.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(spec, indent=2))


def verify() -> dict:
    if not SPEC.exists():
        raise SystemExit("FREEZE-SPEC.json is missing; refusing to collect or score outcomes.")
    spec = json.loads(SPEC.read_text(encoding="utf-8"))
    now = digests()
    bad = {k: (v, now.get(k)) for k, v in spec["file_sha256"].items() if now.get(k) != v}
    if bad:
        raise SystemExit(f"Frozen files changed after freeze: {sorted(bad)}")
    return spec


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--write":
        write(" ".join(sys.argv[2:]) or "")
    else:
        verify()
        print("freeze verified")
