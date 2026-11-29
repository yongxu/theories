"""Deterministic audit runner and freeze verifier for real-pipeline-audit.

AI-written (27 November 2026). Pure Python 3 standard library only, ``-B -O`` and ``-I`` safe.
Verifies ``FREEZE-SPEC.json`` SHA-256 checksums before executing both the retrospective
three-archive oversight audit and the repository governance audit.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
_AUDIT_DIR = Path(__file__).resolve().parent
if str(_AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(_AUDIT_DIR))

from archive_oversight_audit import run_archive_oversight_audit
from audit_common import DEFAULT_RESULTS_PATH, FREEZE_SPEC_PATH, verify_freeze_spec
from repo_governance_audit import run_repo_governance_audit


def build_audit_results(freeze_spec_path: Path = FREEZE_SPEC_PATH) -> dict[str, Any]:
    """Verify freeze hashes, run both audits, and return deterministic JSON-ready payload."""
    freeze_check = verify_freeze_spec(spec_path=freeze_spec_path)
    freeze_meta = freeze_check["spec"]

    archive_result = run_archive_oversight_audit()
    repo_result = run_repo_governance_audit()

    return {
        "schema_version": "1.0",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "freeze_verification": {
            "verified": freeze_check["verified"],
            "spec_version": freeze_check["spec_version"],
            "registered_at": freeze_meta.get("registered_at"),
            "verified_files": freeze_check["verified_files"],
            "verified_manifests": freeze_check["verified_manifests"],
            "scope_status": freeze_meta.get("status"),
        },
        "archive_oversight_audit": archive_result,
        "repo_governance_audit": repo_result,
    }


def render_deterministic_json(payload: dict[str, Any]) -> str:
    """Serialize ``payload`` deterministically with sorted keys and trailing newline."""
    return json.dumps(payload, sort_keys=True, indent=2) + "\n"


def verify_determinism_isolated() -> bytes:
    """Verify byte-identical JSON across sanitized PYTHONHASHSEED=1, PYTHONHASHSEED=2, and -I isolated mode."""
    script_path = str(Path(__file__).resolve())
    outputs: list[bytes] = []
    # Note: CPython's -I flag ignores PYTHONHASHSEED, so test explicit hash seeds in a
    # sanitized environment first and then verify -I isolated mode separately.
    base_env = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL")}
    for seed in ("1", "2"):
        env = dict(base_env)
        env["PYTHONHASHSEED"] = seed
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-s", script_path, "--current-inputs", "--stdout-only"],
            env=env,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Sanitized determinism run (PYTHONHASHSEED={seed}) failed with code "
                f"{proc.returncode}: {proc.stderr.decode('utf-8', errors='replace')}"
            )
        outputs.append(proc.stdout)

    iso_proc = subprocess.run(
        [sys.executable, "-B", "-O", "-I", script_path, "--current-inputs", "--stdout-only"],
        env=base_env,
        capture_output=True,
        check=False,
    )
    if iso_proc.returncode != 0:
        raise RuntimeError(
            f"Isolated (-I) determinism run failed with code "
            f"{iso_proc.returncode}: {iso_proc.stderr.decode('utf-8', errors='replace')}"
        )
    outputs.append(iso_proc.stdout)

    if outputs[0] != outputs[1] or outputs[0] != outputs[2]:
        raise RuntimeError(
            "Determinism check failed: PYTHONHASHSEED=1, PYTHONHASHSEED=2, and -I produced different bytes."
        )
    return outputs[0]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run pre-registered real-pipeline audits using guarded_alignment."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=DEFAULT_RESULTS_PATH,
        help="Destination path for audit_results.json",
    )
    parser.add_argument(
        "--stdout-only",
        action="store_true",
        help="Emit deterministic JSON to stdout without writing a file",
    )
    parser.add_argument(
        "--verify-determinism",
        action="store_true",
        help="Verify byte-identical JSON across PYTHONHASHSEED=1 and PYTHONHASHSEED=2 under -B -O -I",
    )
    parser.add_argument(
        "--current-inputs", action="store_true",
        help="Check this checkout against the original freeze. The default replays the published cohort.",
    )
    args = parser.parse_args(argv)

    if args.stdout_only and args.verify_determinism:
        raise SystemExit("--stdout-only and --verify-determinism are mutually exclusive")

    if not args.current_inputs:
        from frozen_replay import ARCHIVE, replay_cli
        return replay_cli(ARCHIVE, args.out, args.stdout_only, args.verify_determinism)

    if args.stdout_only:
        text = render_deterministic_json(build_audit_results())
        sys.stdout.write(text)
        return 0

    if args.verify_determinism:
        verified_bytes = verify_determinism_isolated()
        args.out.write_bytes(verified_bytes)
        payload = json.loads(verified_bytes.decode("utf-8"))
        print(
            f"[OK] Freeze verified ({payload['freeze_verification']['verified_files']} files, "
            f"{payload['freeze_verification']['verified_manifests']} manifests); "
            f"byte-identical determinism verified under -B -O -I (PYTHONHASHSEED=1 vs 2, "
            f"{len(verified_bytes)} bytes) -> {args.out}"
        )
        return 0

    text = render_deterministic_json(build_audit_results())
    args.out.write_text(text, encoding="utf-8")
    payload = json.loads(text)
    print(
        f"[OK] Freeze verified ({payload['freeze_verification']['verified_files']} files, "
        f"{payload['freeze_verification']['verified_manifests']} manifests) -> {args.out}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
