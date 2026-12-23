"""Deterministic Gate-0 external supply audit for T1-09 Open Ontology Boundary.

Pure Python 3.11+ standard library only; safe under `python3 -B -O`:
- ZERO floating-point literals, parsing, or arithmetic (exact `int` and `Fraction`).
- ZERO bare `assert` statements.
- Verifies `FREEZE-SPEC.json` locks ONLY experiment-local files.
- Strictly obeys `docs/LOOP.md` `L11` stop-line (never closes positive Q14).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Any

DIR = Path(__file__).resolve().parent
REPO_ROOT = DIR.parent.parent.parent
MATRIX_PATH = DIR / "audit_matrix.json"
FREEZE_PATH = DIR / "FREEZE-SPEC.json"
RESULTS_DIR = DIR / "results"
SUMMARY_PATH = RESULTS_DIR / "supply_audit_summary.json"
RESULTS_MD_PATH = DIR / "RESULTS.md"
STATUS_PATH = DIR / "status.json"

REQUIRED_GATES: tuple[str, ...] = (
    "G1_no_pre_fed_menu",
    "G2_verifiable_pre_distinction_history",
    "G3_non_author_generator",
    "G4_separation_from_fixed_feature_selection",
)
VALID_GATE_STATUSES: frozenset[str] = frozenset({"PASS", "FAIL", "UNVERIFIABLE_YET"})
EXPERIMENT_REL_PREFIX = "empirical/external/t1-09-open-ontology-supply-v1/"
FORBIDDEN_LOCK_PREFIXES: tuple[str, ...] = ("formal/", "mirror/", "wen/", "docs/", "history/")


def _reject_float(raw: str) -> Any:
    raise ValueError(f"Floating-point or non-finite JSON literal forbidden: {raw!r}")


def load_json_no_floats(path: Path) -> dict[str, Any]:
    raw = path.read_text(encoding="utf-8")
    data = json.loads(raw, parse_float=_reject_float, parse_constant=_reject_float)
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {path.name}")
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


def validate_freeze_spec(freeze_data: dict[str, Any], base_dir: Path = DIR) -> list[str]:
    """Validate that `locked_sha256` contains ONLY experiment-local files and matches disk."""
    locked = freeze_data.get("locked_sha256")
    if not isinstance(locked, dict) or not locked:
        raise ValueError("FREEZE-SPEC.json must contain a non-empty locked_sha256 dict")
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
        local_name = rel_key[len(EXPERIMENT_REL_PREFIX):]
        target = base_dir / local_name
        if not target.is_file():
            raise ValueError(f"Locked file missing on disk: {rel_key}")
        actual_sha = sha256_file(target)
        if actual_sha != expected_sha:
            raise ValueError(f"SHA-256 mismatch for {rel_key}: expected {expected_sha}, got {actual_sha}")
        verified.append(rel_key)
    return verified


def evaluate_matrix(matrix: dict[str, Any]) -> dict[str, Any]:
    """Deterministically score every candidate against the 4 admissibility gates."""
    gates = matrix.get("gates")
    if gates != list(REQUIRED_GATES):
        raise ValueError(f"Matrix gates must equal {list(REQUIRED_GATES)}")
    candidates = matrix.get("candidates")
    if not isinstance(candidates, list) or not candidates:
        raise ValueError("Matrix must contain a non-empty candidates list")

    gate_totals: dict[str, dict[str, int]] = {
        g: {"PASS": 0, "FAIL": 0, "UNVERIFIABLE_YET": 0} for g in REQUIRED_GATES
    }
    category_counts: dict[str, int] = {}
    scored_candidates: list[dict[str, Any]] = []
    passing_all_ids: list[str] = []
    closest_pass_count = 0
    seen_ids: set[str] = set()

    for cand in candidates:
        if not isinstance(cand, dict):
            raise ValueError("Each candidate must be a dict")
        cid = cand.get("id")
        if not isinstance(cid, str) or not cid or cid in seen_ids:
            raise ValueError(f"Invalid or duplicate candidate id: {cid!r}")
        seen_ids.add(cid)

        refs = cand.get("references")
        if not isinstance(refs, list) or not refs or not all(isinstance(u, str) and u.startswith("https://") for u in refs):
            raise ValueError(f"Candidate {cid} must list non-empty https:// references")

        gstatus = cand.get("gate_status")
        if not isinstance(gstatus, dict) or tuple(gstatus.keys()) != REQUIRED_GATES:
            raise ValueError(f"Candidate {cid} must specify exact keys {REQUIRED_GATES}")

        pass_count = 0
        fail_count = 0
        unver_count = 0
        for g in REQUIRED_GATES:
            val = gstatus[g]
            if val not in VALID_GATE_STATUSES:
                raise ValueError(f"Invalid gate status {val!r} for {cid}.{g}")
            gate_totals[g][val] += 1
            if val == "PASS":
                pass_count += 1
            elif val == "FAIL":
                fail_count += 1
            else:
                unver_count += 1

        cat = str(cand.get("category", "uncategorized"))
        category_counts[cat] = category_counts.get(cat, 0) + 1
        all_four_pass = pass_count == 4
        if all_four_pass:
            passing_all_ids.append(cid)
        if pass_count > closest_pass_count:
            closest_pass_count = pass_count

        scored_candidates.append(
            {
                "id": cid,
                "category": cat,
                "name": str(cand.get("name", "")),
                "references": list(refs),
                "gate_status": dict(gstatus),
                "pass_count": pass_count,
                "fail_count": fail_count,
                "unverifiable_yet_count": unver_count,
                "pass_fraction": _fraction_str(pass_count, 4),
                "all_four_gates_pass": all_four_pass,
                "missing_observable": str(cand.get("missing_observable", "")),
            }
        )

    total_candidates = len(scored_candidates)
    passing_all_count = len(passing_all_ids)
    verdict = "SUPPLY_LIMITED" if passing_all_count == 0 else "CANDIDATE_FOUND_GATE0_ONLY"
    closest_ids = [c["id"] for c in scored_candidates if c["pass_count"] == closest_pass_count]

    gate_pass_fractions = {
        g: _fraction_str(gate_totals[g]["PASS"], total_candidates) for g in REQUIRED_GATES
    }

    return {
        "schema": "t1-09-open-ontology-supply-summary/v1",
        "experiment_id": str(matrix.get("experiment_id", "T1-09-OPEN-ONTOLOGY-SUPPLY-V1")),
        "standing": "external-world",
        "l11_stop_line_preserved": True,
        "q14_positive_half_closed": False,
        "supply_verdict": verdict,
        "total_candidates": total_candidates,
        "passing_all_four_count": passing_all_count,
        "passing_all_four_fraction": _fraction_str(passing_all_count, total_candidates),
        "passing_all_four_ids": passing_all_ids,
        "closest_pass_count": closest_pass_count,
        "closest_candidate_ids": closest_ids,
        "category_counts": category_counts,
        "gate_totals": gate_totals,
        "gate_pass_fractions": gate_pass_fractions,
        "missing_observable_to_reopen_q14": matrix.get("missing_observable_to_reopen_q14", {}),
        "candidates": scored_candidates,
    }


def render_results_md(summary: dict[str, Any], freeze_verified_files: list[str]) -> str:
    lines: list[str] = [
        "# T1-09 Open Ontology Gate-0 External Supply Audit Results",
        "",
        f"- **Experiment ID**: `{summary['experiment_id']}`",
        f"- **Standing**: `{summary['standing']}` (read-only Gate-0 supply audit of documented external systems; zero synthetic toys, zero fabricated metrics)",
        f"- **Supply Verdict**: **`{summary['supply_verdict']}`** (`{summary['passing_all_four_count']}/{summary['total_candidates']}` = `{summary['passing_all_four_fraction']}` passing all 4 admissibility gates)",
        f"- **L11 Stop-Line Preserved**: `{summary['l11_stop_line_preserved']}` (`q14_positive_half_closed = {summary['q14_positive_half_closed']}`)",
        f"- **Closest Candidate(s)**: {', '.join(f'`{cid}`' for cid in summary['closest_candidate_ids'])} (`{summary['closest_pass_count']}/4` gates passed)",
        f"- **Freeze Verification**: `{len(freeze_verified_files)}` experiment-local files SHA-256 verified",
        "",
        "## 1. Per-Gate Summary (Exact Fractions)",
        "",
        "| Gate | PASS | FAIL | UNVERIFIABLE_YET | Pass Fraction |",
        "|---|---:|---:|---:|---:|",
    ]
    for g in REQUIRED_GATES:
        gt = summary["gate_totals"][g]
        lines.append(
            f"| `{g}` | {gt['PASS']} | {gt['FAIL']} | {gt['UNVERIFIABLE_YET']} | `{summary['gate_pass_fractions'][g]}` |"
        )

    lines.extend([
        "",
        "## 2. Candidate Scoring Matrix",
        "",
        "| ID | Category | System | G1 | G2 | G3 | G4 | Score | Missing Observable |",
        "|---|---|---|---|---|---|---|---|---|",
    ])
    for c in summary["candidates"]:
        gs = c["gate_status"]
        lines.append(
            f"| `{c['id']}` | `{c['category']}` | {c['name']} | `{gs['G1_no_pre_fed_menu']}` | "
            f"`{gs['G2_verifiable_pre_distinction_history']}` | `{gs['G3_non_author_generator']}` | "
            f"`{gs['G4_separation_from_fixed_feature_selection']}` | `{c['pass_fraction']}` | {c['missing_observable']} |"
        )

    missing = summary.get("missing_observable_to_reopen_q14", {})
    lines.extend([
        "",
        "## 3. Exact Missing Empirical Observable Required to Reopen `Q14` Positively",
        "",
        missing.get("summary", ""),
        "",
    ])
    for item in missing.get("required_components", []):
        lines.append(f"- {item}")

    lines.extend([
        "",
        "## 4. Honest Limits",
        "",
        "- **Zero fabricated metrics**: This Gate-0 audit evaluates documented structural properties and public artifact availability only; it does not claim performance scores on any candidate system.",
        "- **`Q14` positive half remains `open`**: Under `docs/LOOP.md` `L11`, no synthetic discrete toy module may substitute for a real-world witness passing all four gates.",
        "- **Formal anchor**: `formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean` (`AdmissibleGenesisWitness`, `#[]` axioms, pure `Init`-only).",
    ])
    return "\n".join(lines) + "\n"


def run_audit() -> dict[str, Any]:
    freeze_data = load_json_no_floats(FREEZE_PATH)
    verified_files = validate_freeze_spec(freeze_data, DIR)
    matrix = load_json_no_floats(MATRIX_PATH)
    summary = evaluate_matrix(matrix)

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    SUMMARY_PATH.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    summary_sha = sha256_file(SUMMARY_PATH)

    RESULTS_MD_PATH.write_text(render_results_md(summary, verified_files), encoding="utf-8")

    status_obj: dict[str, Any] = {
        "schema": "empirical-audit-status/v1",
        "experiment_id": summary["experiment_id"],
        "standing": "external-world",
        "supply_verdict": summary["supply_verdict"],
        "overall_verdict": summary["supply_verdict"],
        "total_candidates": summary["total_candidates"],
        "passing_all_four_count": summary["passing_all_four_count"],
        "passing_all_four_fraction": summary["passing_all_four_fraction"],
        "closest_candidate_ids": summary["closest_candidate_ids"],
        "closest_pass_count": summary["closest_pass_count"],
        "l11_stop_line_preserved": True,
        "q14_positive_half_closed": False,
        "freeze_spec_path": f"{EXPERIMENT_REL_PREFIX}FREEZE-SPEC.json",
        "freeze_files_verified": len(verified_files),
        "summary_path": f"{EXPERIMENT_REL_PREFIX}results/supply_audit_summary.json",
        "summary_sha256": summary_sha,
        "results_path": f"{EXPERIMENT_REL_PREFIX}RESULTS.md",
        "quarantined": False,
    }
    STATUS_PATH.write_text(json.dumps(status_obj, indent=2) + "\n", encoding="utf-8")
    return status_obj


if __name__ == "__main__":
    out = run_audit()
    print(json.dumps(out, indent=2))
