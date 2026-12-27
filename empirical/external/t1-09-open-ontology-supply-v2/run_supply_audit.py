"""Deterministic Gate-0 external supply audit for T1-09 Open Ontology Boundary (v2).

Pure Python 3.11+ standard library only; safe under `python3 -B -O`:
- ZERO floating-point literals, parsing, or arithmetic (exact `int` and `Fraction`).
- ZERO bare `assert` statements.
- Supports `--check` to deterministically recompute and verify
  `results/supply_audit_summary.json`, validate zero overlap with v1
  (`CAND-01..CAND-10`), reject duplicates/floats, and verify `FREEZE-SPEC.json`.
- Strictly obeys `docs/LOOP.md` `L11` stop-line (never closes positive Q14).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

DIR = Path(__file__).resolve().parent
REPO_ROOT = DIR.parent.parent.parent
MATRIX_PATH = DIR / "audit_matrix.json"
V1_MATRIX_PATH = REPO_ROOT / "empirical" / "external" / "t1-09-open-ontology-supply-v1" / "audit_matrix.json"
FREEZE_PATH = DIR / "FREEZE-SPEC.json"
RESULTS_DIR = DIR / "results"
SUMMARY_PATH = RESULTS_DIR / "supply_audit_summary.json"

TRACK_A_GATES: tuple[str, ...] = (
    "G1_no_pre_fed_menu",
    "G2_verifiable_pre_distinction_history",
    "G3_non_author_generator",
    "G4_separation_from_fixed_feature_selection",
)
TRACK_B_GATES: tuple[str, ...] = (
    "C1_non_author_real_data",
    "C2_asymmetric_drift_export_structure",
    "C3_verifiable_counterfactual_reference_auditability",
    "C4_zero_cost_local_reproducibility",
)
VALID_STATUSES: frozenset[str] = frozenset({"PASS", "FAIL", "UNKNOWN"})
EXPECTED_IDS: tuple[str, ...] = tuple(f"CAND-{i}" for i in range(11, 21))
EXPECTED_TRACK_A_IDS: frozenset[str] = frozenset(f"CAND-{i}" for i in range(11, 17))
EXPECTED_TRACK_B_IDS: frozenset[str] = frozenset(f"CAND-{i}" for i in range(17, 21))
EXPERIMENT_REL_PREFIX = "empirical/external/t1-09-open-ontology-supply-v2/"
FORBIDDEN_LOCK_PREFIXES: tuple[str, ...] = ("formal/", "mirror/", "wen/", "docs/", "history/")
REQUIRED_LOCKED_FILES: tuple[str, ...] = (
    f"{EXPERIMENT_REL_PREFIX}PROTOCOL.md",
    f"{EXPERIMENT_REL_PREFIX}audit_matrix.json",
    f"{EXPERIMENT_REL_PREFIX}run_supply_audit.py",
)


def _reject_float(raw: str) -> Any:
    raise ValueError(f"Floating-point or non-finite JSON literal forbidden: {raw!r}")


def ensure_no_floats(obj: Any, path: str = "$") -> None:
    """Recursively reject any Python float value anywhere in a JSON structure."""
    if isinstance(obj, float):
        raise ValueError(f"Floating-point value forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            ensure_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            ensure_no_floats(item, f"{path}[{idx}]")


def load_json_no_floats(path: Path) -> dict[str, Any]:
    raw = path.read_text(encoding="utf-8")
    data = json.loads(raw, parse_float=_reject_float, parse_constant=_reject_float)
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {path.name}")
    ensure_no_floats(data, path.name)
    return data


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def _fraction_str(num: int, den: int) -> str:
    if den <= 0:
        return "0/1"
    frac = Fraction(num, den)
    return f"{frac.numerator}/{frac.denominator}"


def _norm_name(name: str) -> str:
    return " ".join(name.lower().split())


def load_v1_identifiers(v1_path: Path = V1_MATRIX_PATH) -> tuple[set[str], set[str]]:
    if not v1_path.is_file():
        raise FileNotFoundError(f"v1 audit_matrix.json not found for overlap check: {v1_path}")
    v1_data = load_json_no_floats(v1_path)
    v1_cands = v1_data.get("candidates")
    if not isinstance(v1_cands, list) or not v1_cands:
        raise ValueError("v1 audit_matrix.json candidates must be a non-empty list")
    ids: set[str] = set()
    names: set[str] = set()
    for item in v1_cands:
        if not isinstance(item, dict):
            raise ValueError("v1 candidate entry must be a dict")
        cid = item.get("id")
        cname = item.get("name")
        if isinstance(cid, str):
            ids.add(cid)
        if isinstance(cname, str):
            names.add(_norm_name(cname))
    return ids, names


def validate_freeze_spec(freeze_data: dict[str, Any], base_dir: Path = DIR) -> list[str]:
    locked = freeze_data.get("locked_sha256")
    if not isinstance(locked, dict) or not locked:
        raise ValueError("FREEZE-SPEC.json must contain a non-empty locked_sha256 dict")
    if set(locked.keys()) != set(REQUIRED_LOCKED_FILES):
        raise ValueError(
            f"FREEZE-SPEC.json locked_sha256 keys must equal {list(REQUIRED_LOCKED_FILES)}, "
            f"got {sorted(locked.keys())}"
        )
    verified: list[str] = []
    for rel_key, expected_sha in sorted(locked.items()):
        if not isinstance(rel_key, str) or not isinstance(expected_sha, str):
            raise ValueError("locked_sha256 entries must map str -> str")
        if rel_key.startswith("/") or ".." in Path(rel_key).parts:
            raise ValueError(f"Unsafe path in locked_sha256: {rel_key!r}")
        for forbidden in FORBIDDEN_LOCK_PREFIXES:
            if rel_key.startswith(forbidden):
                raise ValueError(f"Non-local path forbidden in locked_sha256: {rel_key!r}")
        if not rel_key.startswith(EXPERIMENT_REL_PREFIX):
            raise ValueError(f"Path outside experiment dir forbidden in locked_sha256: {rel_key!r}")
        if len(expected_sha) != 64 or any(ch not in "0123456789abcdef" for ch in expected_sha):
            raise ValueError(f"Invalid lowercase 64-hex SHA-256 for {rel_key}: {expected_sha!r}")
        local_name = rel_key[len(EXPERIMENT_REL_PREFIX):]
        target = base_dir / local_name
        if not target.is_file():
            raise ValueError(f"Locked file missing on disk: {rel_key}")
        actual_sha = sha256_file(target)
        if actual_sha != expected_sha:
            raise ValueError(f"SHA-256 mismatch for {rel_key}: expected {expected_sha}, got {actual_sha}")
        verified.append(rel_key)
    return verified


def evaluate_matrix(
    matrix: dict[str, Any],
    v1_ids: set[str],
    v1_names: set[str],
) -> dict[str, Any]:
    if matrix.get("schema") != "t1-09-open-ontology-supply-matrix/v2":
        raise ValueError(f"Unexpected matrix schema: {matrix.get('schema')!r}")
    if matrix.get("standing") != "external-world":
        raise ValueError(f"Unexpected standing: {matrix.get('standing')!r}")
    if matrix.get("track_a_gates") != list(TRACK_A_GATES):
        raise ValueError(f"track_a_gates must equal {list(TRACK_A_GATES)}")
    if matrix.get("track_b_gates") != list(TRACK_B_GATES):
        raise ValueError(f"track_b_gates must equal {list(TRACK_B_GATES)}")
    if matrix.get("valid_statuses") != ["PASS", "FAIL", "UNKNOWN"]:
        raise ValueError("valid_statuses must equal ['PASS', 'FAIL', 'UNKNOWN']")
    if matrix.get("bulk_downloads_performed") is not False:
        raise ValueError("bulk_downloads_performed must be False for Gate-0 metadata audit")
    if matrix.get("paid_apis_used") is not False:
        raise ValueError("paid_apis_used must be False for Gate-0 metadata audit")
    if matrix.get("osf_publishing_performed") is not False:
        raise ValueError("osf_publishing_performed must be False without explicit authorization")

    candidates = matrix.get("candidates")
    if not isinstance(candidates, list) or len(candidates) != 10:
        raise ValueError("Matrix must contain exactly 10 candidates (CAND-11..CAND-20)")

    track_a_totals: dict[str, dict[str, int]] = {
        g: {"PASS": 0, "FAIL": 0, "UNKNOWN": 0} for g in TRACK_A_GATES
    }
    track_b_totals: dict[str, dict[str, int]] = {
        g: {"PASS": 0, "FAIL": 0, "UNKNOWN": 0} for g in TRACK_B_GATES
    }
    category_counts: dict[str, int] = {}
    scored_candidates: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    track_a_pass_all_ids: list[str] = []
    track_b_ready_all_ids: list[str] = []
    track_a_closest_count = 0
    track_a_count = 0
    track_b_count = 0

    for cand in candidates:
        if not isinstance(cand, dict):
            raise ValueError("Each candidate must be a dict")
        cid = cand.get("id")
        if not isinstance(cid, str) or not cid:
            raise ValueError(f"Invalid candidate id: {cid!r}")
        if cid in seen_ids:
            raise ValueError(f"Duplicate candidate id: {cid!r}")
        if cid in v1_ids:
            raise ValueError(f"Candidate id overlaps v1 matrix: {cid!r}")
        seen_ids.add(cid)

        cname = cand.get("name")
        if not isinstance(cname, str) or not cname.strip():
            raise ValueError(f"Candidate {cid} must have a non-empty name")
        if _norm_name(cname) in v1_names:
            raise ValueError(f"Candidate {cid} name overlaps v1 matrix: {cname!r}")

        track = cand.get("track")
        if track == "A":
            if cid not in EXPECTED_TRACK_A_IDS:
                raise ValueError(f"Track A candidate {cid} outside expected {sorted(EXPECTED_TRACK_A_IDS)}")
            expected_gates = TRACK_A_GATES
            totals = track_a_totals
            track_a_count += 1
        elif track == "B":
            if cid not in EXPECTED_TRACK_B_IDS:
                raise ValueError(f"Track B candidate {cid} outside expected {sorted(EXPECTED_TRACK_B_IDS)}")
            expected_gates = TRACK_B_GATES
            totals = track_b_totals
            track_b_count += 1
        else:
            raise ValueError(f"Candidate {cid} has invalid track: {track!r}")

        refs = cand.get("references")
        if (
            not isinstance(refs, list)
            or not refs
            or not all(isinstance(u, str) and u.startswith("https://") for u in refs)
        ):
            raise ValueError(f"Candidate {cid} must list non-empty https:// references")

        for meta_field in ("license", "granularity", "data_access_mode", "cost_tier", "verification_method"):
            val = cand.get(meta_field)
            if not isinstance(val, str) or not val.strip():
                raise ValueError(f"Candidate {cid} missing non-empty field {meta_field!r}")

        gstatus = cand.get("gate_status")
        if not isinstance(gstatus, dict) or tuple(gstatus.keys()) != expected_gates:
            raise ValueError(f"Candidate {cid} gate_status keys must equal {expected_gates}")
        gnotes = cand.get("gate_notes")
        if not isinstance(gnotes, dict) or tuple(gnotes.keys()) != expected_gates:
            raise ValueError(f"Candidate {cid} gate_notes keys must equal {expected_gates}")

        pass_count = 0
        fail_count = 0
        unknown_count = 0
        for g in expected_gates:
            val = gstatus[g]
            if val not in VALID_STATUSES:
                raise ValueError(f"Invalid gate status {val!r} for {cid}.{g}")
            note = gnotes[g]
            if not isinstance(note, str) or not note.strip():
                raise ValueError(f"Missing gate_notes evidence for {cid}.{g}")
            totals[g][val] += 1
            if val == "PASS":
                pass_count += 1
            elif val == "FAIL":
                fail_count += 1
            else:
                unknown_count += 1

        cat = str(cand.get("category", "uncategorized"))
        category_counts[cat] = category_counts.get(cat, 0) + 1
        all_four_pass = pass_count == 4
        if track == "A":
            if all_four_pass:
                track_a_pass_all_ids.append(cid)
            if pass_count > track_a_closest_count:
                track_a_closest_count = pass_count
        else:
            if all_four_pass:
                track_b_ready_all_ids.append(cid)

        scored_candidates.append(
            {
                "id": cid,
                "track": track,
                "category": cat,
                "name": cname,
                "references": list(refs),
                "license": cand["license"],
                "granularity": cand["granularity"],
                "data_access_mode": cand["data_access_mode"],
                "cost_tier": cand["cost_tier"],
                "gate_status": dict(gstatus),
                "pass_count": pass_count,
                "fail_count": fail_count,
                "unknown_count": unknown_count,
                "pass_fraction": _fraction_str(pass_count, 4),
                "all_four_gates_pass": all_four_pass,
                "missing_observable": str(cand.get("missing_observable", "")),
            }
        )

    if seen_ids != set(EXPECTED_IDS):
        raise ValueError(f"Candidate ids must equal {list(EXPECTED_IDS)}, got {sorted(seen_ids)}")
    if track_a_count != 6 or track_b_count != 4:
        raise ValueError(f"Expected 6 Track A and 4 Track B candidates, got {track_a_count} and {track_b_count}")

    track_a_verdict = "SUPPLY_LIMITED" if len(track_a_pass_all_ids) == 0 else "CANDIDATE_FOUND_GATE0_ONLY"
    overall_manifest_verdict = "INCONCLUSIVE" if len(track_a_pass_all_ids) == 0 else "PARTIAL"
    track_a_closest_ids = [
        c["id"] for c in scored_candidates if c["track"] == "A" and c["pass_count"] == track_a_closest_count
    ]

    summary: dict[str, Any] = {
        "schema": "t1-09-open-ontology-supply-summary/v2",
        "experiment_id": str(matrix["experiment_id"]),
        "extends_experiment_id": str(matrix["extends_experiment_id"]),
        "standing": "external-world",
        "audit_mode": str(matrix["audit_mode"]),
        "bulk_downloads_performed": False,
        "paid_apis_used": False,
        "osf_publishing_performed": False,
        "l11_stop_line_preserved": True,
        "q14_positive_half_closed": False,
        "supply_verdict_track_a": track_a_verdict,
        "overall_manifest_verdict": overall_manifest_verdict,
        "total_candidates": len(scored_candidates),
        "v1_overlap_ids_count": 0,
        "v1_overlap_names_count": 0,
        "track_a": {
            "candidate_count": track_a_count,
            "passing_all_four_count": len(track_a_pass_all_ids),
            "passing_all_four_fraction": _fraction_str(len(track_a_pass_all_ids), track_a_count),
            "passing_all_four_ids": track_a_pass_all_ids,
            "closest_pass_count": track_a_closest_count,
            "closest_candidate_ids": track_a_closest_ids,
            "gate_totals": track_a_totals,
            "gate_pass_fractions": {
                g: _fraction_str(track_a_totals[g]["PASS"], track_a_count) for g in TRACK_A_GATES
            },
        },
        "track_b": {
            "candidate_count": track_b_count,
            "ready_all_four_count": len(track_b_ready_all_ids),
            "ready_all_four_fraction": _fraction_str(len(track_b_ready_all_ids), track_b_count),
            "ready_all_four_ids": track_b_ready_all_ids,
            "gate_totals": track_b_totals,
            "gate_pass_fractions": {
                g: _fraction_str(track_b_totals[g]["PASS"], track_b_count) for g in TRACK_B_GATES
            },
        },
        "category_counts": category_counts,
        "missing_observable_to_reopen_q14": matrix.get("missing_observable_to_reopen_q14", {}),
        "candidates": scored_candidates,
    }
    ensure_no_floats(summary, "summary")
    return summary


def render_summary_json(summary: dict[str, Any]) -> str:
    return json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Deterministic Gate-0 supply audit v2")
    parser.add_argument(
        "--check",
        action="store_true",
        help="Validate matrix, v1 non-overlap, summary determinism, no floats, and FREEZE-SPEC.json locks.",
    )
    args = parser.parse_args(argv)

    v1_ids, v1_names = load_v1_identifiers()
    matrix = load_json_no_floats(MATRIX_PATH)
    summary = evaluate_matrix(matrix, v1_ids, v1_names)
    rendered = render_summary_json(summary)

    if args.check:
        if not SUMMARY_PATH.is_file():
            sys.stderr.write(f"ERROR: Missing summary file: {SUMMARY_PATH}\n")
            return 1
        existing = SUMMARY_PATH.read_text(encoding="utf-8")
        if existing != rendered:
            sys.stderr.write("ERROR: results/supply_audit_summary.json does not match deterministic recomputation.\n")
            return 1
        # Verify on-disk summary has zero floats when parsed strictly.
        load_json_no_floats(SUMMARY_PATH)
        freeze_data = load_json_no_floats(FREEZE_PATH)
        verified_files = validate_freeze_spec(freeze_data, DIR)
        out = {
            "ok": True,
            "mode": "check",
            "experiment_id": summary["experiment_id"],
            "track_a_passing_all_four": f"{summary['track_a']['passing_all_four_count']}/{summary['track_a']['candidate_count']}",
            "track_b_ready_all_four": f"{summary['track_b']['ready_all_four_count']}/{summary['track_b']['candidate_count']}",
            "supply_verdict_track_a": summary["supply_verdict_track_a"],
            "overall_manifest_verdict": summary["overall_manifest_verdict"],
            "q14_positive_half_closed": summary["q14_positive_half_closed"],
            "freeze_files_verified": len(verified_files),
            "summary_sha256": sha256_file(SUMMARY_PATH),
        }
        print(json.dumps(out, indent=2, sort_keys=True))
        return 0

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    SUMMARY_PATH.write_text(rendered, encoding="utf-8")
    out = {
        "ok": True,
        "mode": "generate",
        "summary_path": f"{EXPERIMENT_REL_PREFIX}results/supply_audit_summary.json",
        "summary_sha256": sha256_file(SUMMARY_PATH),
        "track_a_passing_all_four": f"{summary['track_a']['passing_all_four_count']}/{summary['track_a']['candidate_count']}",
        "track_b_ready_all_four": f"{summary['track_b']['ready_all_four_count']}/{summary['track_b']['candidate_count']}",
        "q14_positive_half_closed": summary["q14_positive_half_closed"],
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
