#!/usr/bin/env python3
"""AI-written (27 November 2026) -O-safe verification suite for `scale-irreducibility-lab`.

Pure Python stdlib, safe under `python3 -B -O` (uses explicit `RuntimeError` checks, never `assert`).
"""
from __future__ import annotations

import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import run_stress_lab as runner  # noqa: E402
import sim  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def main() -> int:
    # 1. Verify SHA-256 freeze manifest integrity
    spec = runner.verify_freeze()
    require(len(spec["heldout_seeds"]) == 40, f"Expected 40 heldout seeds, got {len(spec['heldout_seeds'])}")
    require(set(spec["hypotheses"].keys()) == {"H1", "H2", "H3", "H4"}, f"Unexpected hypotheses: {list(spec['hypotheses'])}")

    # 2. Determinism check on single regime episodes
    cfg1 = sim.RegimeConfig(**spec["regimes"]["regime_1_greedy_lift_block"])
    ep_a = sim.simulate_lift_episode(cfg1, "Hierarchical-Headroom", 6001)
    ep_b = sim.simulate_lift_episode(cfg1, "Hierarchical-Headroom", 6001)
    require(ep_a == ep_b, f"Non-deterministic simulation output: {ep_a} != {ep_b}")

    # 3. Verify saved results.json & RESULTS.md match live deterministic execution if present
    require(runner.RESULTS_JSON.is_file(), f"Missing {runner.RESULTS_JSON}")
    require(runner.RESULTS_MD.is_file(), f"Missing {runner.RESULTS_MD}")
    saved = json.loads(runner.RESULTS_JSON.read_text(encoding="utf-8"))
    live = runner.execute_lab()
    require(saved["freeze_payload_sha256"] == live["freeze_payload_sha256"], "Freeze hash mismatch in saved results.json")
    require(saved["hypotheses"] == live["hypotheses"], "Hypothesis verdicts drifted from deterministic replay")
    require(saved["regimes"] == live["regimes"], "Regime summary metrics drifted from deterministic replay")

    # 4. Negative check: mutated payload must fail canonical digest
    bad_spec = dict(spec)
    bad_spec["protocol_version"] = "9.9.9"
    require(
        runner.canonical_payload_sha256(bad_spec) != spec["freeze_payload_sha256"],
        "Canonical payload SHA failed to reject mutation",
    )

    # 5. Check clean numeric ranges across all regime summaries
    for rid, rdata in saved["regimes"].items():
        for pol, metrics in rdata["summary"].items():
            for key in ("survival_rate", "lift_completion_rate"):
                val = metrics[key]
                require(0.0 <= val <= 1.0, f"Out-of-range metric {rid}.{pol}.{key}={val}")

    # 6. Verify no hardcoded user home paths exist in lab files
    for fname in ("sim.py", "run_stress_lab.py", "test_scale_irreducibility_lab.py", "FREEZE-SPEC.json", "RESULTS.md"):
        txt = (ROOT / fname).read_text(encoding="utf-8")
        bad_prefixes = ("/" + "Users/", "/" + "home/")
        require(all(bp not in txt for bp in bad_prefixes), f"Hardcoded machine path found in {fname}")

    with tempfile.TemporaryDirectory() as _:
        pass

    print(json.dumps({
        "status": "passed",
        "freeze_payload_sha256": saved["freeze_payload_sha256"],
        "verdicts": {k: v["verdict"] for k, v in saved["hypotheses"].items()},
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
