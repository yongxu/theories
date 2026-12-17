#!/usr/bin/env python3
"""Deterministic verifier for EBS-SNOW-CRAB-V1 closed-bay balance premise rejection.

Computes exact Fraction / Decimal ratios from published NOAA EBS 2018-2021 snow crab
aggregates, compares against MultiSeasonRegen.BayTraj.balance (`S_{t+1} >= S_t - H_t`),
and verifies `FREEZE-SPEC.json` + `results/balance_rejection_report.json`.

Pure stdlib; zero bare `assert` statements; zero float literals.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Sequence

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPORT_PATH = HERE / "results" / "balance_rejection_report.json"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"

QUANT_4DP = Decimal(1) / Decimal(10000)

# Published NOAA 2018-2021 EBS snow crab survey biomass drop (~1.4 billion lbs = 1,400M lbs)
# vs. NOAA Crab Economic SAFE Table 1.1 calendar-year commercial landings (million lbs, hundredths exact).
SEASON_HARVEST_MILLION_LBS_X100: tuple[tuple[str, int], ...] = (
    ("2018", 1884),
    ("2019", 2726),
    ("2020", 3361),
    ("2021", 4414),
)
TOTAL_STOCK_DROP_MILLION_LBS = 1400


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _fmt_frac(val: Fraction, quant: Decimal = QUANT_4DP) -> str:
    dec = Decimal(val.numerator) / Decimal(val.denominator)
    return str(dec.quantize(quant, rounding=ROUND_HALF_UP))


def build_report() -> dict[str, Any]:
    harvest_terms = {season: Fraction(cents, 100) for season, cents in SEASON_HARVEST_MILLION_LBS_X100}
    cumulative_harvest = sum(harvest_terms.values(), Fraction(0, 1))
    observed_drop = Fraction(TOTAL_STOCK_DROP_MILLION_LBS, 1)
    unexplained_drop = observed_drop - cumulative_harvest
    ratio = observed_drop / cumulative_harvest
    non_harvest_share = unexplained_drop / observed_drop
    closed_bay_rejected = observed_drop > cumulative_harvest

    return {
        "schema": "EBS-SNOW-CRAB-V1-BALANCE-REJECTION",
        "substrate": "external-world",
        "phase1_status": "PREMISE_REJECTED_VERIFIED",
        "phase2_status": "FROZEN_NOT_RUN",
        "formal_premise_tested": "MultiSeasonRegen.BayTraj.balance (S_{t+1} >= S_t - H_t)",
        "season_harvest_million_lbs": {
            s: _fmt_frac(v, Decimal(1) / Decimal(100)) for s, v in harvest_terms.items()
        },
        "cumulative_harvest_million_lbs": _fmt_frac(cumulative_harvest, Decimal(1) / Decimal(100)),
        "cumulative_harvest_exact": f"{cumulative_harvest.numerator}/{cumulative_harvest.denominator}",
        "observed_drop_million_lbs": TOTAL_STOCK_DROP_MILLION_LBS,
        "non_harvest_drop_million_lbs": _fmt_frac(unexplained_drop, Decimal(1) / Decimal(100)),
        "non_harvest_drop_exact": f"{unexplained_drop.numerator}/{unexplained_drop.denominator}",
        "loss_to_harvest_ratio_exact": f"{ratio.numerator}/{ratio.denominator}",
        "loss_to_harvest_ratio": _fmt_frac(ratio),
        "non_harvest_share_exact": f"{non_harvest_share.numerator}/{non_harvest_share.denominator}",
        "non_harvest_share": _fmt_frac(non_harvest_share),
        "closed_bay_balance_rejected": closed_bay_rejected,
        "generated_utc": "frozen-phase1-2026-12-17",
    }


def build_freeze_spec(report: dict[str, Any]) -> dict[str, Any]:
    doc_files = (
        "DATA-INVENTORY.md",
        "PREMISE-REJECTION.md",
        "PROTOCOL.md",
        "verify_balance_rejection.py",
    )
    return {
        "schema": "EBS-SNOW-CRAB-V1-FREEZE-SPEC",
        "substrate": "external-world",
        "phase2_status": "FROZEN_NOT_RUN",
        "loss_to_harvest_ratio_exact": report["loss_to_harvest_ratio_exact"],
        "closed_bay_balance_rejected": report["closed_bay_balance_rejected"],
        "locked_files_sha256": {f: _sha256_file(HERE / f) for f in doc_files},
        "report_sha256": _sha256_file(REPORT_PATH),
    }


def check_all() -> dict[str, Any]:
    expected_report = build_report()
    if not REPORT_PATH.is_file():
        return {"status": "FAIL", "reason": "missing balance_rejection_report.json"}
    on_disk_report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
    if on_disk_report != expected_report:
        return {"status": "FAIL", "reason": "balance_rejection_report.json mismatch"}

    if not FREEZE_PATH.is_file():
        return {"status": "FAIL", "reason": "missing FREEZE-SPEC.json"}
    on_disk_freeze = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    expected_freeze = build_freeze_spec(expected_report)
    if on_disk_freeze != expected_freeze:
        return {"status": "FAIL", "reason": "FREEZE-SPEC.json hash or field mismatch"}

    return {
        "status": "PASS",
        "loss_to_harvest_ratio_exact": expected_report["loss_to_harvest_ratio_exact"],
        "loss_to_harvest_ratio": expected_report["loss_to_harvest_ratio"],
        "closed_bay_balance_rejected": expected_report["closed_bay_balance_rejected"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify EBS-SNOW-CRAB-V1 balance premise rejection.")
    parser.add_argument("--write", action="store_true", help="Write report and FREEZE-SPEC.json.")
    parser.add_argument("--check", action="store_true", help="Check committed report & FREEZE-SPEC.json (default).")
    args = parser.parse_args(argv)

    if args.write:
        rep = build_report()
        REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
        REPORT_PATH.write_text(json.dumps(rep, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        spec = build_freeze_spec(rep)
        FREEZE_PATH.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(json.dumps({"status": "WROTE", "ratio": rep["loss_to_harvest_ratio_exact"]}))
        return 0

    res = check_all()
    print(json.dumps(res))
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
