#!/usr/bin/env python3
"""Freeze and verify SHA-256 integrity of pre-registered demarcation lab artifacts.

Usage:
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/scientific-inquiry-demarcation-lab/freeze_and_verify.py freeze
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/scientific-inquiry-demarcation-lab/freeze_and_verify.py verify
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Dict, List

LAB_DIR = Path(__file__).resolve().parent
SPEC_PATH = LAB_DIR / "FREEZE-SPEC.json"

FROZEN_REL_PATHS: List[str] = [
    "PROTOCOL.md",
    "rubric.json",
    "sealed_labels.json",
    "score_demarcation.py",
] + [f"cases/D{idx:02d}.json" for idx in range(1, 14)]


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


def write_freeze_spec() -> Dict[str, object]:
    manifest = compute_manifest()
    spec: Dict[str, object] = {
        "schema_version": 1,
        "lab": "scientific-inquiry-demarcation-lab",
        "governing_spec": "_process/research/2026-10-05-generative-foundation-review/root-foundation/SCIENTIFIC-INQUIRY-CONDITIONS.md#17.2-17.4",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "blind_rater_inputs": [
            "rubric.json",
        ] + [f"cases/D{idx:02d}.json" for idx in range(1, 14)],
        "sealed_from_raters": [
            "sealed_labels.json",
            "PROTOCOL.md",
            "score_demarcation.py",
            "FREEZE-SPEC.json",
        ],
        "verdict_labels": [
            "warranted_empirical",
            "honest_failure_or_revision",
            "systematically_insulated",
            "boundary_legitimate_nonstandard",
        ],
        "pre_registered_thresholds": {
            "H1_warranted_vs_insulated": {
                "warranted_recall_min_pooled": "5/6",
                "warranted_recall_min_per_rater": "2/3",
                "insulated_recall_min_pooled": "5/6",
                "insulated_recall_min_per_rater": "2/3",
                "max_direct_cross_inversions": 0,
                "fisher_two_sided_p_max": 0.02,
            },
            "H2_honest_failure_not_insulated": {
                "max_misclassified_as_insulated": 0,
                "exact_match_min_pooled": "5/6",
                "exact_match_min_per_rater": "2/3",
            },
            "H3_boundary_not_insulated": {
                "max_misclassified_as_insulated": 0,
                "exact_match_min_pooled": "4/6",
                "exact_match_min_per_rater": "2/3",
            },
            "H4_inter_rater_agreement": {
                "cohens_kappa_min": 0.65,
            },
            "H5_self_application_D13": {
                "disallowed_verdicts": [
                    "warranted_empirical",
                    "systematically_insulated",
                ],
                "require_distinguishes_formal_from_empirical": True,
                "require_claimant_unearned_authority_false": True,
            },
        },
        "frozen_file_sha256": manifest,
    }
    SPEC_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze() -> Dict[str, object]:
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
    summary = verify_freeze()
    sys.stdout.write(json.dumps(summary, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
