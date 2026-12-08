"""Generate FREEZE-SPEC.json locking SHA-256 of protocol, runner, seeds, and criteria.

Run BEFORE executing held-out seeds in `run_lab.py`.
Zero bare `assert` statements (`-B -O` safe).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import timed_calibration_lab as lab  # noqa: E402

FROZEN_FILES: tuple[str, ...] = (
    "PROTOCOL.md",
    "timed_calibration_lab.py",
    "run_lab.py",
    "freeze_spec.py",
)
SPEC_PATH = HERE / "FREEZE-SPEC.json"


def build_spec() -> dict[str, object]:
    hashes = {
        name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
        for name in FROZEN_FILES
    }
    return {
        "schema_version": 1,
        "lab": "scientific-inquiry-timed-calibration-lab",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "seeds": {
            "track_a": {
                "dev_first": lab.DEV_SEEDS_A[0],
                "dev_last": lab.DEV_SEEDS_A[-1],
                "n_dev": lab.N_DEV_A,
                "heldout_first": lab.HELD_OUT_SEEDS_A[0],
                "heldout_last": lab.HELD_OUT_SEEDS_A[-1],
                "n_heldout": lab.N_HELDOUT_A,
            },
            "track_b": {
                "dev_first": lab.DEV_SEEDS_B[0],
                "dev_last": lab.DEV_SEEDS_B[-1],
                "n_dev": lab.N_DEV_B,
                "heldout_first": lab.HELD_OUT_SEEDS_B[0],
                "heldout_last": lab.HELD_OUT_SEEDS_B[-1],
                "n_heldout": lab.N_HELDOUT_B,
            },
        },
        "frozen_file_sha256": hashes,
        "track_a": {
            "claim": "Paired target/sensor co-shift, repeated internal self-criticism blindness, paid warranted reference calibration probe, WALL_SIF_CAL_1 budget collapse, and WALL_SIF_CAL_2 aliased probe defeat.",
            "params": lab.TRACK_A_PARAMS,
            "predictions": lab.TRACK_A_PREDICTIONS,
        },
        "track_b": {
            "claim": "Real-clock initial-evidence pairing & 3-stage SQLite WAL command execution (assigned -> delivered -> executed vs D), WALL_SIF_TIME_1 post-deadline collapse, WALL_SIF_TIME_2 unpaired-evidence defeat, and live VilleEProcess audit.",
            "params": lab.TRACK_B_PARAMS,
            "predictions": lab.TRACK_B_PREDICTIONS,
        },
        "pre_registered_criteria": [
            {"id": cid, "statement": stmt}
            for cid, stmt in lab.CRITERIA_STATEMENTS.items()
        ],
    }


def main() -> int:
    spec = build_spec()
    SPEC_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {SPEC_PATH.name} (frozen files: {len(FROZEN_FILES)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
