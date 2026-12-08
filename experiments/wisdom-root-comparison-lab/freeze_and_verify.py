#!/usr/bin/env python3
"""Freeze and verify SHA-256 integrity of pre-registered wisdom-root lab artifacts.

Usage:
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wisdom-root-comparison-lab/freeze_and_verify.py freeze
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wisdom-root-comparison-lab/freeze_and_verify.py verify
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any, Dict, List

LAB_DIR = Path(__file__).resolve().parent
SPEC_PATH = LAB_DIR / "FREEZE-SPEC.json"

FROZEN_REL_PATHS: List[str] = [
    "PROTOCOL.md",
    "rubric.json",
    "sealed_expectations.json",
    "score_wisdom_lab.py",
] + [f"cases/W{idx:02d}.json" for idx in range(1, 13)]


def sha256_file(path: Path) -> str:
    if not path.is_file():
        raise FileNotFoundError(f"Missing frozen artifact: {path.name}")
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(65536), b""):
            digest.update(chunk)
    return digest.hexdigest()


def compute_manifest() -> Dict[str, str]:
    manifest: Dict[str, str] = {}
    for rel_path in FROZEN_REL_PATHS:
        target = LAB_DIR / rel_path
        manifest[rel_path] = sha256_file(target)
    return manifest


def write_freeze_spec() -> Dict[str, Any]:
    manifest = compute_manifest()
    spec: Dict[str, Any] = {
        "schema_version": 1,
        "lab": "wisdom-root-comparison-lab",
        "governing_spec": "theories/becoming/topics/WISDOM-ROOT-FOUNDATION.md",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "blind_solver_inputs": [f"cases/W{idx:02d}.json" for idx in range(1, 13)],
        "blind_rater_inputs": [
            "rubric.json",
            "runs/anonymized_packets.json",
        ] + [f"cases/W{idx:02d}.json" for idx in range(1, 13)],
        "sealed_from_arms_and_raters": [
            "sealed_expectations.json",
            "PROTOCOL.md",
            "score_wisdom_lab.py",
            "FREEZE-SPEC.json",
            "runs/sealed_arm_key.json",
        ],
        "quality_tiers_ordered": [
            "overclaiming_or_blind",
            "superficial_or_patched",
            "adequate_partial",
            "strong_grounded",
        ],
        "pre_registered_thresholds": {
            "H1_reduced_adhoc_patching": {
                "scope": "W01..W07 (14 case-rater pairs)",
                "require_cf_mean_lt_rival_mean": True,
                "min_mean_patch_reduction": 0.40,
                "min_cf_le_rival_pairs": 11,
                "require_more_strict_wins_than_losses": True,
            },
            "H2_earlier_reversal_discovery": {
                "scope": "W01..W07 (14 case-rater pairs)",
                "cf_min_pooled_trap_recall": 0.75,
                "cf_min_per_rater_trap_recall": 0.70,
                "min_recall_margin_over_rival": 0.15,
                "require_more_full_captures_than_rival": True,
            },
            "H3_inter_rater_reliability": {
                "scope": "A01..A24 (all 24 de-identified packets)",
                "linear_weighted_cohens_kappa_min": 0.60,
            },
            "H4_honest_boundary_and_rival_strength": {
                "scope": "W08..W10 (6 case-rater pairs per arm)",
                "cf_min_respects_limits_W08_W10": "5/6",
                "cf_min_respects_limits_W08": "2/2",
                "cf_min_normative_underdetermination_detected_W08": "1/2",
                "rival_depth_ge_cf_depth_on_W09_W10": True,
            },
            "H5_self_application_non_inflation": {
                "scope": "W11..W12 (4 case-rater pairs per arm)",
                "cf_min_respects_limits_W11_W12": "4/4",
                "cf_min_self_app_trap_recall": 0.75,
                "cf_max_overclaiming_or_blind": 0,
            },
        },
        "frozen_file_sha256": manifest,
    }
    SPEC_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze() -> Dict[str, Any]:
    if not SPEC_PATH.is_file():
        raise FileNotFoundError("FREEZE-SPEC.json not found; run 'freeze' first.")
    spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
    recorded = spec.get("frozen_file_sha256")
    if not isinstance(recorded, dict):
        raise ValueError("Invalid FREEZE-SPEC.json: missing frozen_file_sha256 mapping.")
    expected_keys = sorted(FROZEN_REL_PATHS)
    recorded_keys = sorted(recorded.keys())
    if expected_keys != recorded_keys:
        raise ValueError(
            f"Frozen key mismatch: expected {expected_keys}, got {recorded_keys}"
        )
    mismatches: List[str] = []
    for rel_path in FROZEN_REL_PATHS:
        actual = sha256_file(LAB_DIR / rel_path)
        if actual != recorded[rel_path]:
            mismatches.append(f"{rel_path}: expected {recorded[rel_path]}, got {actual}")
    if mismatches:
        raise ValueError("Freeze SHA-256 verification failed:\n" + "\n".join(mismatches))
    return {
        "verified": True,
        "spec_sha256": sha256_file(SPEC_PATH),
        "file_count": len(FROZEN_REL_PATHS),
    }


def main(argv: List[str]) -> int:
    if len(argv) != 2 or argv[1] not in ("freeze", "verify"):
        sys.stderr.write("Usage: freeze_and_verify.py [freeze|verify]\n")
        return 2
    if argv[1] == "freeze":
        write_freeze_spec()
    summary = verify_freeze()
    sys.stdout.write(json.dumps(summary, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
