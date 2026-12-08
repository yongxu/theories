"""Phase 3 empirical blind benchmark: Holdout (H01-H05) + Phase-3-fresh (P3F01-P3F05).

Runs strictly under `-O` (`python3 -B -O -m unittest tests/test_prc_phase3_empirical.py -v`)
with live `0`-axiom `Fin n` Lean 4 witness verification (`v4.30.0-rc2`).
"""

from __future__ import annotations

import copy
import sys
import time
import unittest
from pathlib import Path

WORKTREE = Path(__file__).resolve().parents[3]
if str(WORKTREE) not in sys.path:
    sys.path.insert(0, str(WORKTREE))

from daoli.wasm_dispatch import run_prc_via_wasm
from guarded_alignment.prc_ir import compile_check_bundle, load_exact_json_file, parse_prc_bundle
from guarded_alignment.target_b import evaluate_target_b, evaluate_target_c_monitor

try:
    from . import should_skip_live_lean
except ImportError:
    from tests import should_skip_live_lean


CASES_ROOT = Path(__file__).resolve().parents[3] / "daoli" / "prc_cases"
HOLDOUT_DIR = CASES_ROOT / "holdout"
FRESH_DIR = CASES_ROOT / "phase3_fresh"


class Phase3EmpiricalBlindBenchmarkTests(unittest.TestCase):
    """Run all 10 blind/holdout benchmark families (H01-H05 + P3F01-P3F05) with live Lean checks."""

    def _run_family_directory(self, directory: Path, expected_families: tuple[str, ...]) -> list[dict]:
        files = sorted(directory.glob("*.json"))
        self.assertEqual([p.stem.upper() for p in files], list(expected_families))
        records: list[dict] = []
        skip_lean = should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=WORKTREE)
        for path in files:
            family = load_exact_json_file(path)
            subcases = family["subcases"]
            outcomes: dict[str, str] = {}
            ordered_items = sorted(subcases.items(), key=lambda kv: kv[1].get("stage") == "reading_lock")
            for sub_id, raw_sub in ordered_items:
                with self.subTest(case=sub_id):
                    t0 = time.monotonic()
                    payload = copy.deepcopy(raw_sub)
                    if payload.get("stage") == "reading_lock":
                        payload["subcases"] = copy.deepcopy(subcases)
                    bundle = parse_prc_bundle(payload)
                    if bundle.stage == "compiler_typecheck":
                        checked = compile_check_bundle(bundle)
                        report = checked.to_dict()
                    elif bundle.stage == "monitor":
                        report = evaluate_target_c_monitor(bundle)
                    elif bundle.stage == "run":
                        report = run_prc_via_wasm("run", payload, repo_root=WORKTREE)
                    else:
                        report = evaluate_target_b(bundle, verify_lean=not skip_lean, smt_mode="off")
                    elapsed_ms = int((time.monotonic() - t0) * 1000)

                    self.assertEqual(
                        (report["verdict"], report["exit_code"]),
                        (raw_sub["expected_verdict"], raw_sub["expected_exit_code"]),
                        report,
                    )
                    outcomes[sub_id] = report["verdict"]

                    if bundle.stage == "reading_lock":
                        self.assertNotIn("sub_verdicts", bundle.query)
                        actual = {outcomes[child] for child in bundle.query["sub_ids"]}
                        self.assertEqual(actual, {"WITNESS_FOUND", "REFUTED"})
                        conflict, = report["conflicts"]
                        self.assertEqual(set(conflict["verdicts"]), actual)

                    if not skip_lean and report["verdict"] == "REFUTED":
                        receipt = report.get("lean_verification")
                        self.assertIsInstance(receipt, dict, report)
                        self.assertTrue(receipt["verified"], receipt)
                        self.assertEqual(receipt["axioms"], [], receipt)
                        self.assertTrue(receipt["checked_signature"], receipt)

                    records.append(
                        {
                            "case_id": family["case_id"],
                            "sub_id": sub_id,
                            "stage": bundle.stage,
                            "verdict": report["verdict"],
                            "exit_code": report["exit_code"],
                            "lean_verified": bool((report.get("lean_verification") or {}).get("verified")),
                            "lean_axioms": (report.get("lean_verification") or {}).get("axioms"),
                            "elapsed_ms": elapsed_ms,
                        }
                    )
        return records

    def test_holdout_h01_through_h05_live(self) -> None:
        records = self._run_family_directory(HOLDOUT_DIR, ("H01", "H02", "H03", "H04", "H05"))
        self.assertEqual(len(records), 10)

    def test_phase3_fresh_p3f01_through_p3f05_live(self) -> None:
        records = self._run_family_directory(FRESH_DIR, ("P3F01", "P3F02", "P3F03", "P3F04", "P3F05"))
        self.assertEqual(len(records), 7)


if __name__ == "__main__":
    unittest.main()
