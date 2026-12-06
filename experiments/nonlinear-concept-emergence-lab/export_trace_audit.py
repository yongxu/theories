#!/usr/bin/env python3
"""Post-freeze audit adapter normalizing `bet_fraction` for `tools/daoli.py audit-trajectory`.

Pure Python 3 stdlib, `-B -O` safe (zero bare `assert`s), zero absolute home-path literals.
Does NOT alter any SHA-256 frozen file (`PROTOCOL.md`, `lab.py`, `run_lab.py`, `FREEZE-SPEC.json`, `RESULTS.json`).
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
AUDIT_FILE = HERE / "trace_ville_audit.json"


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"TRACE ADAPTER ERROR: {msg}")


def main() -> int:
    require(AUDIT_FILE.is_file(), f"Missing {AUDIT_FILE}")
    data = json.loads(AUDIT_FILE.read_text(encoding="utf-8"))
    for st in data.get("streams", []):
        mu0 = float(st["mu0"])
        bf_raw = float(st["bet_fraction"])
        # If raw lambda_eff > 1.0 was emitted before normalization, convert to trajectory_audit's
        # normalized bet_fraction = lambda_eff * mu0 so lam_q = bf_q / mu0_norm_q == lambda_eff.
        if bf_raw > 1.0:
            st["bet_fraction"] = str(round(bf_raw * mu0, 8))
    data["audit_adapter_note"] = (
        "Post-freeze adapter normalized bet_fraction = round(lambda_eff * mu0, 8) to match "
        "trajectory_audit.run_bounded_mean_bet (lam_q = bf_q / mu0_norm_q) without altering any "
        "observation, headroom, collapse flag, or SHA-256 frozen simulation/protocol artifact."
    )
    AUDIT_FILE.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(f"Normalized {AUDIT_FILE}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
