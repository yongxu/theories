#!/usr/bin/env python3
"""Generate and self-verify FREEZE-SPEC-STAGE1.json for T16-PLATFORM-RETURN-V1.

Compatible with `mirror/freeze_locks.py` (`locked_files_sha256`):
- NEVER self-references `FREEZE-SPEC-STAGE1.json` or `FREEZE-SPEC.json`
- NEVER locks mutable live `mirror/` production files
- Excludes `__pycache__` and any Stage 2 outcome directories
- Pure Python 3.11+ stdlib, zero floats, zero bare `assert` statements.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from pathlib import Path
import sys
from typing import Any, Sequence

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from t16_engine.schemas import SchemaError, canonical_json_dumps, sha256_file  # noqa: E402

EXP_DIR = SCRIPT_DIR.parent
REPO_ROOT = EXP_DIR.parent.parent.parent
DEFAULT_OUT = EXP_DIR / "FREEZE-SPEC-STAGE1.json"

EXCLUDED_BASENAMES: frozenset[str] = frozenset(
    {"FREEZE-SPEC-STAGE1.json", "FREEZE-SPEC.json", "status.json", ".DS_Store"}
)


def collect_stage1_locked_files(exp_dir: Path, repo_root: Path) -> dict[str, str]:
    """Collect deterministic repo-relative SHA-256 map for all Stage 1 files & scoring scripts."""
    locked: dict[str, str] = {}
    targets: list[Path] = []

    proto = exp_dir / "PROTOCOL.md"
    if proto.is_file():
        targets.append(proto)

    for rel_sub in (
        "scripts",
        "data/discovery_calibration",
        "data/heldout_validation/stage1_exante",
    ):
        sub_dir = exp_dir / rel_sub
        if not sub_dir.is_dir():
            continue
        for p in sorted(sub_dir.rglob("*")):
            if not p.is_file():
                continue
            if "__pycache__" in p.parts or p.suffix == ".pyc":
                continue
            if p.name in EXCLUDED_BASENAMES:
                continue
            targets.append(p)

    for res_name in ("gate0_supply_audit.json", "discovery_calibration_report.json"):
        rp = exp_dir / "results" / res_name
        if rp.is_file():
            targets.append(rp)

    for p in sorted(set(targets)):
        rel = p.resolve().relative_to(repo_root.resolve()).as_posix()
        if rel.startswith("mirror/") or rel.startswith("formal/"):
            raise SchemaError(f"refusing to lock mutable live code path: {rel}")
        if "stage2_outcomes" in p.parts:
            raise SchemaError(f"Stage 1 freeze MUST NOT include Stage 2 files: {rel}")
        locked[rel] = sha256_file(p)

    if not locked:
        raise SchemaError("zero files found to lock in FREEZE-SPEC-STAGE1.json")
    return locked


def build_stage1_freeze_spec(
    exp_dir: Path = EXP_DIR,
    repo_root: Path = REPO_ROOT,
    frozen_utc: str | None = None,
) -> dict[str, Any]:
    locked = collect_stage1_locked_files(exp_dir, repo_root)
    ts = frozen_utc or datetime.now(timezone.utc).replace(microsecond=0).isoformat()
    return {
        "schema": "t16-freeze-spec-stage1/v1",
        "experiment_id": "T16-PLATFORM-RETURN-V1",
        "registration_kind": "pre-analysis registration on retrospective public data (not prospective)",
        "stage": "STAGE1_EXANTE_AND_SCORING_CODE_FROZEN",
        "frozen_utc": ts,
        "locked_files_sha256": locked,
        "note": (
            "Locks PROTOCOL.md, all Stage 1 ex-ante snapshots/codings, Layer 1 Discovery "
            "quarantine pack, Gate 0 audit, and all Stage 1/2 scoring scripts BEFORE any "
            "Stage 2 outcome fetch. SHA-256 of this file seeds T2 stratified Monte Carlo."
        ),
    }


def verify_with_mirror(spec_path: Path, repo_root: Path) -> tuple[bool, bool, dict[str, int]]:
    """Self-verify generated spec using active `mirror.freeze_locks.verify_freeze_spec`."""
    root_str = str(repo_root.resolve())
    if root_str not in sys.path:
        sys.path.insert(0, root_str)
    from mirror.freeze_locks import verify_freeze_spec  # noqa: E402

    report = verify_freeze_spec(spec_path, repo_root=repo_root)
    return (report.ok, report.fully_verified, report.counts)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate & verify FREEZE-SPEC-STAGE1.json")
    parser.add_argument("--exp-dir", type=Path, default=EXP_DIR)
    parser.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--frozen-utc", type=str, default=None)
    parser.add_argument("--skip-mirror-verify", action="store_true")
    args = parser.parse_args(argv)

    spec = build_stage1_freeze_spec(args.exp_dir, args.repo_root, args.frozen_utc)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(canonical_json_dumps(spec), encoding="utf-8")

    if not args.skip_mirror_verify:
        ok, fully_verified, counts = verify_with_mirror(args.output, args.repo_root)
        sys.stdout.write(
            f"WROTE & VERIFIED {args.output}: ok={ok} fully_verified={fully_verified} counts={counts}\n"
        )
        return 0 if fully_verified else 1

    sys.stdout.write(
        f"WROTE {args.output}: locked_files={len(spec['locked_files_sha256'])}\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
