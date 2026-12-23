#!/usr/bin/env python3
"""Post-hoc, exploratory. Not pre-registered; written after RESULTS.json was seen.

Question: the frozen Stage A sweep found more emergence at N_e=180 than at N_e=16, with 5 runs a
cell. N_e also multiplies the number of mutations tried. Does the difference stay when the whole
population tries as many mutations per generation as the small one does?

Third arm: N_e=180 with p_dup, p_del and p_mut all scaled by 16/180. A single lineage then mutates
that much more rarely, so this arm removes the extra tries; it does not isolate drift.

"ever" counts runs in which at least half the population had emerged at the start of some
generation; "final" is the frozen criterion, read on the last generation only.
Imports the frozen simulator unchanged. Seeds 910000.. are used nowhere else in the suite.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import sim_emergence as em  # noqa: E402

RUNS = 40
SEED = 910000
SCALE = 16 / 180
ARMS = {
    "N16": {"n_e": 16},
    "N180": {"n_e": 180},
    "N180_supply_of_N16": {"n_e": 180, "p_dup": 0.03 * SCALE, "p_del": 0.03 * SCALE, "p_mut": 0.35 * SCALE},
}


def wilson(k: int, n: int, z: float = 1.96) -> list:
    p, d = k / n, 1 + z * z / n
    c, h = (p + z * z / (2 * n)) / d, z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return [round(max(0.0, c - h), 3), round(min(1.0, c + h), 3)]


def main() -> int:
    rows = []
    for c0 in (0.005, 0.03, 0.08):
        for arm, kw in ARMS.items():
            trials = [em.run_stage_a_trial(em.StageAConfig(c0=c0, seed=SEED + s, **kw)) for s in range(RUNS)]
            final = sum(bool(t["emerged"]) for t in trials)
            ever = sum(t["first_emerged_gen"] is not None or bool(t["emerged"]) for t in trials)
            row = {"c0": c0, "arm": arm, "runs": RUNS, "final": final, "final_ci95": wilson(final, RUNS),
                   "ever": ever, "ever_ci95": wilson(ever, RUNS)}
            rows.append(row)
            print(row, flush=True)
    out = {"status": "POST_HOC_EXPLORATORY", "provenance": "author-built-synthetic", "rows": rows}
    (HERE / "POSTHOC-SUPPLY-PROBE.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
