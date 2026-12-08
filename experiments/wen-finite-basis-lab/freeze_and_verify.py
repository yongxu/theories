"""Pre-registered SHA-256 frozen manifest generator and verifier (`WFB1` Phase 0).

Usage:
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wen-finite-basis-lab/freeze_and_verify.py freeze
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/wen-finite-basis-lab/freeze_and_verify.py verify

Zero bare `assert`, zero `float` literals, pure Python 3 stdlib only.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import refinement_engine as re_eng  # noqa: E402
import scenarios as sc  # noqa: E402

MANIFEST_PATH = HERE / "FROZEN_MANIFEST.json"

FROZEN_CODE_FILES: tuple[str, ...] = (
    "refinement_engine.py",
    "scenarios.py",
    "test_wen_finite_basis_lab.py",
    "freeze_and_verify.py",
)

EXPECTED_PRE_REGISTERED_IDS: tuple[str, ...] = (
    "S01",
    "S02",
    "S03",
    "S04",
    "S05",
    "S06",
    "S07",
    "S08",
    "S09",
    "S10",
    "S11",
    "S12",
)


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 digest of ``path``."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_manifest() -> dict[str, Any]:
    """Build deterministic frozen manifest over code files, blind-trial input, and scenarios."""
    code_hashes = {name: sha256_file(HERE / name) for name in FROZEN_CODE_FILES}
    receipt_hash = sha256_file(sc.BLIND_TRIAL_RECEIPT_PATH)
    outcomes = sc.run_all_scenarios()

    return {
        "schema_version": 1,
        "track": "WFB1-Phase0",
        "lab": "wen-finite-basis-lab",
        "overall_certification": re_eng.OVERALL_CERTIFICATION,
        "frozen_file_sha256": code_hashes,
        "readonly_upstream_sha256": {
            "experiments/strong-character-blind-trial/results/blind_trial_receipt.json": receipt_hash,
        },
        "pre_registered_scenarios": [
            {
                "scenario_id": o.scenario_id,
                "category": o.category,
                "title": o.title,
                "passed": o.passed,
                "certification": o.certification,
            }
            for o in outcomes
        ],
    }


def freeze_manifest() -> int:
    """Write ``FROZEN_MANIFEST.json`` after confirming all scenarios pass."""
    manifest = build_manifest()
    failed = [s["scenario_id"] for s in manifest["pre_registered_scenarios"] if not s["passed"]]
    if failed:
        sys.stderr.write(f"Refusing to freeze: failing scenarios {failed!r}\n")
        return 2
    MANIFEST_PATH.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Froze {MANIFEST_PATH.name} ({len(FROZEN_CODE_FILES)} files, {len(EXPECTED_PRE_REGISTERED_IDS)} scenarios)")
    return 0


def verify_manifest() -> tuple[bool, list[str]]:
    """Verify frozen SHA-256 digests, certification firewall, and all pre-registered scenarios."""
    errors: list[str] = []
    if not MANIFEST_PATH.exists():
        return False, [f"Missing {MANIFEST_PATH}"]

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    if manifest.get("overall_certification") != re_eng.OVERALL_CERTIFICATION:
        errors.append("overall_certification mismatch")

    recorded_hashes = manifest.get("frozen_file_sha256", {})
    for name in FROZEN_CODE_FILES:
        actual = sha256_file(HERE / name)
        expected = recorded_hashes.get(name)
        if actual != expected:
            errors.append(f"SHA-256 mismatch for {name}: expected {expected}, got {actual}")

    upstream = manifest.get("readonly_upstream_sha256", {})
    rel_receipt = "experiments/strong-character-blind-trial/results/blind_trial_receipt.json"
    actual_receipt = sha256_file(sc.BLIND_TRIAL_RECEIPT_PATH)
    if upstream.get(rel_receipt) != actual_receipt:
        errors.append(f"Upstream read-only SHA-256 mismatch for {rel_receipt}")

    outcomes = sc.run_all_scenarios()
    got_ids = tuple(o.scenario_id for o in outcomes)
    if got_ids != EXPECTED_PRE_REGISTERED_IDS:
        errors.append(f"Scenario ID mismatch: expected {EXPECTED_PRE_REGISTERED_IDS}, got {got_ids}")

    for o in outcomes:
        if not o.passed:
            errors.append(f"Scenario {o.scenario_id} failed: {o.summary}")
        if o.certification != re_eng.OVERALL_CERTIFICATION:
            errors.append(f"Scenario {o.scenario_id} violated 验 ⊭ certification")

    return len(errors) == 0, errors


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint supporting ``freeze`` and ``verify``."""
    args = sys.argv[1:] if argv is None else argv
    cmd = args[0] if args else "verify"
    if cmd == "freeze":
        return freeze_manifest()
    if cmd == "verify":
        ok, errs = verify_manifest()
        if not ok:
            for err in errs:
                sys.stderr.write(f"VERIFY_FAIL: {err}\n")
            return 1
        print(
            f"VERIFY_OK: {len(FROZEN_CODE_FILES)} frozen SHA-256 files verified, "
            f"{len(EXPECTED_PRE_REGISTERED_IDS)}/{len(EXPECTED_PRE_REGISTERED_IDS)} pre-registered scenarios PASS, "
            f"certification={re_eng.OVERALL_CERTIFICATION}"
        )
        return 0
    sys.stderr.write(f"Unknown command {cmd!r}; expected 'freeze' or 'verify'\n")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
