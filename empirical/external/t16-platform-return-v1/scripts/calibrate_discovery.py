#!/usr/bin/env python3
"""Layer 1 Discovery calibration & schema audit (weight = 0/1, zero parameters exported).

Reads ONLY `data/discovery_calibration/` (4 archived cases). NEVER touches Layer 2.
Pure Python 3.11+ stdlib, zero floats, zero bare `assert` statements.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
from typing import Any, Sequence

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from t16_engine.return_adjudicator import (  # noqa: E402
    classify_crucibles,
    classify_regime,
    predict_m_rp,
    predict_r1,
    predict_r2,
)
from t16_engine.schemas import (  # noqa: E402
    DISCOVERY_CASE_SCHEMA,
    DISCOVERY_MANIFEST_SCHEMA,
    SchemaError,
    canonical_json_dumps,
    compute_s_recourse,
    extract_block_b_bits,
    format_fraction,
    is_sha256_hex,
    load_strict_json_file,
    parse_strict_bit,
)

EXP_DIR = SCRIPT_DIR.parent
DEFAULT_DISCOVERY_DIR = EXP_DIR / "data" / "discovery_calibration"
DEFAULT_OUTPUT_PATH = EXP_DIR / "results" / "discovery_calibration_report.json"


def run_discovery_calibration(discovery_dir: Path = DEFAULT_DISCOVERY_DIR) -> dict[str, Any]:
    manifest_path = discovery_dir / "manifest.json"
    manifest = load_strict_json_file(manifest_path)
    if manifest.get("schema") != DISCOVERY_MANIFEST_SCHEMA:
        raise SchemaError(f"unexpected discovery manifest schema: {manifest.get('schema')!r}")
    if manifest.get("role") != "DISCOVERY_CALIBRATION_ONLY":
        raise SchemaError("manifest role must be DISCOVERY_CALIBRATION_ONLY")
    if manifest.get("scoring_weight") != "0/1":
        raise SchemaError("manifest scoring_weight must be '0/1'")

    case_files = list(manifest.get("cases", []))
    if not case_files:
        raise SchemaError("manifest.cases must be non-empty")

    quarantine = manifest.get("quarantine", {})
    q_hashes = list(quarantine.get("source_sha256s", []))
    for h in q_hashes:
        if not is_sha256_hex(h):
            raise SchemaError(f"invalid quarantine sha256 in manifest: {h!r}")

    case_summaries: list[dict[str, Any]] = []
    for fname in case_files:
        cpath = discovery_dir / str(fname)
        doc = load_strict_json_file(cpath)
        if doc.get("schema") != DISCOVERY_CASE_SCHEMA:
            raise SchemaError(f"{fname}: unexpected schema {doc.get('schema')!r}")
        if doc.get("role") != "DISCOVERY_CALIBRATION_ONLY" or doc.get("scoring_weight") != "0/1":
            raise SchemaError(f"{fname}: must carry DISCOVERY_CALIBRATION_ONLY and weight 0/1")

        bits = extract_block_b_bits(doc["exante_block_b"])
        s_rec = compute_s_recourse(bits)
        reg = classify_regime(bits)
        riv = doc["exante_rivals"]
        r1a = parse_strict_bit(riv["R1a_high_conc"], f"{fname}.R1a")
        r1b = parse_strict_bit(riv["R1b_fin_pressure"], f"{fname}.R1b")
        r2a = parse_strict_bit(riv["R2a_subsidy_unwind"], f"{fname}.R2a")
        r2b = parse_strict_bit(riv["R2b_infra_cost_shock"], f"{fname}.R2b")
        r2c = parse_strict_bit(riv["R2c_lifecycle_mature"], f"{fname}.R2c")

        obs = doc["observed_outcomes"]
        r_e = obs.get("R_e")
        if r_e not in (-1, 0, 1):
            raise SchemaError(f"{fname}: invalid R_e {r_e!r}")

        for src in doc.get("archive_sources", []):
            h = src.get("sha256")
            if h is not None and not is_sha256_hex(h):
                raise SchemaError(f"{fname}: invalid archive_source sha256 {h!r}")

        case_summaries.append(
            {
                "case_id": str(doc["case_id"]),
                "entity_slug": str(doc["entity_slug"]),
                "role": "DISCOVERY_CALIBRATION_ONLY",
                "scoring_weight": "0/1",
                "S_recourse": format_fraction(s_rec),
                "regime": reg,
                "pred_M_RP": predict_m_rp(bits),
                "pred_R1": predict_r1(r1a, r1b),
                "pred_R2": predict_r2(r2a, r2b, r2c),
                "observed_R_e": r_e,
                "observed_C2": obs.get("C2_recourse_delta"),
                "crucibles": classify_crucibles(bits, r1a, r1b, r2a, r2b, r2c),
                "archive_source_count": len(doc.get("archive_sources", [])),
            }
        )

    return {
        "schema": "t16-discovery-calibration-report/v1",
        "role": "DISCOVERY_CALIBRATION_ONLY",
        "scoring_weight": "0/1",
        "parameters_exported_to_layer2": {},
        "quarantine_counts": {
            "entity_slugs": len(quarantine.get("entity_slugs", [])),
            "parent_ciks_or_ids": len(quarantine.get("parent_ciks_or_ids", [])),
            "domains": len(quarantine.get("domains", [])),
            "source_sha256s": len(q_hashes),
        },
        "cases": case_summaries,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="T16 Layer 1 Discovery Calibration Smoke Audit")
    parser.add_argument("--discovery-dir", type=Path, default=DEFAULT_DISCOVERY_DIR)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT_PATH)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)

    report = run_discovery_calibration(args.discovery_dir)
    rendered = canonical_json_dumps(report)

    if args.check:
        if not args.output.is_file():
            sys.stderr.write(f"CHECK FAILED: missing {args.output}\n")
            return 1
        if args.output.read_text(encoding="utf-8") != rendered:
            sys.stderr.write(f"CHECK FAILED: byte mismatch vs {args.output}\n")
            return 1
        sys.stdout.write(
            f"CHECK PASS: discovery cases={len(report['cases'])} weight=0/1 exported_params=0\n"
        )
        return 0

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(rendered, encoding="utf-8")
    sys.stdout.write(
        f"WROTE {args.output}: discovery cases={len(report['cases'])} weight=0/1\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
