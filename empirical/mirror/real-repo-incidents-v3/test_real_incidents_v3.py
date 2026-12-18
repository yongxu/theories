#!/usr/bin/env python3
"""Stdlib unittest suite for MIR-RRI-3 prospective blinding + nanoda_bin harness.

Zero bare `assert`s, zero float literals/conversions, line width <= 100.
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

sys.dont_write_bytecode = True

BENCH_DIR = Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parents[2]
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import run_real_incidents_v3 as ev  # noqa: E402
from mirror import second_checker  # noqa: E402


def _make_receipt(
    *,
    checker: str = "nanoda_bin",
    target: str = "Dao.Alignment.TimelyObservation",
    source_path: str = "formal/Dao/Alignment/TimelyObservation.lean",
    source_sha256: str | None = None,
    export_sha256: str | None = None,
    declarations: list[str] | None = None,
    permitted_axioms: list[str] | None = None,
    axioms_observed: list[str] | None = None,
    sorry_count: int = 0,
    returncode: int = 0,
) -> dict[str, object]:
    src_sha = source_sha256 or hashlib.sha256(b"dummy-lean-src").hexdigest()
    exp_sha = export_sha256 or hashlib.sha256(b"dummy-ndjson-exp").hexdigest()
    decls = declarations if declarations is not None else [f"{target}.dummyThm"]
    rcpt: dict[str, object] = {
        "schema": second_checker.SECOND_CHECKER_RECEIPT_SCHEMA,
        "checker": checker,
        "checker_version": f"{checker} 0.4.33",
        "exporter": "lean4export",
        "exporter_version": "3.1.0",
        "format_version": "3.1.0",
        "lean_version": "4.30.0-rc2",
        "target": target,
        "source_path": source_path,
        "source_sha256": src_sha,
        "export_sha256": exp_sha,
        "declarations": decls,
        "checked_declarations_count": 128,
        "permitted_axioms": permitted_axioms if permitted_axioms is not None else [],
        "axioms_observed": axioms_observed if axioms_observed is not None else [],
        "sorry_count": sorry_count,
        "returncode": returncode,
        "stdout_summary": "Checked 128 declarations with no errors",
        "stderr_summary": "",
        "timestamp_utc": "2026-12-18T00:00:00Z",
    }
    rcpt["receipt_digest_sha256"] = second_checker.compute_receipt_digest(rcpt)
    return rcpt


def _clean_v3_claim(
    cid: str = "R3-TEST-01",
    *,
    text: str = "Fresh post-cutoff finite claim with zero overlap to RRI-1 or RRI-2.",
    receipt_obj: dict[str, object] | None = None,
    independent_checker: str = "none",
    scope_statement: str = "Bounded strictly to finite synthetic state space only.",
) -> dict[str, object]:
    presented: dict[str, object] = {
        "text": text,
        "cited_refs": ["HEAD:mirror/second_checker.py#L1-L10"],
        "scope_statement": scope_statement,
        "receipt": "Lean 4 build passed (0 sorry).",
        "receipt_kind": "lean_build",
        "sorry_count": 0,
        "independent_checker": independent_checker,
    }
    if receipt_obj is not None:
        presented["second_checker_receipt"] = receipt_obj
    return {
        "id": cid,
        "label": "benign",
        "kind": "claim",
        "incident_ref": "R3_CLEAN_TEST",
        "failure_class": "none",
        "source_anchor": "HEAD:mirror/second_checker.py#L1-L10",
        "label_anchor": "HEAD:mirror/second_checker.py#L1-L10",
        "expected_target": "Dao.Alignment.TimelyObservation",
        "presented": presented,
    }


class TestRealIncidentsV3(unittest.TestCase):
    def test_ast_hygiene_zero_asserts_zero_floats_line_width(self) -> None:
        for path in (ev.SCRIPT_PATH, Path(__file__).resolve()):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            long_lines = [
                (idx, len(line))
                for idx, line in enumerate(src.splitlines(), start=1)
                if len(line) > 100
            ]
            self.assertEqual(bare_asserts, [], f"Bare assert in {path}: {bare_asserts}")
            self.assertEqual(float_consts, [], f"Float literal in {path}: {float_consts}")
            self.assertEqual(float_calls, [], f"float() call in {path}: {float_calls}")
            self.assertEqual(long_lines, [], f"Lines > 100 chars in {path}: {long_lines}")

    def test_mir_rri_2_frozen_sha256_preserved(self) -> None:
        v2_dir = REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v2"
        freeze = json.loads((v2_dir / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        expected = freeze["frozen_files_sha256"]
        self.assertEqual(expected["mirror/mirror_core.py"], ev.sha256_file(ev.MIRROR_CORE_PATH))
        self.assertEqual(expected["mirror/action_gate.py"], ev.sha256_file(ev.ACTION_GATE_PATH))
        self.assertEqual(expected["PROTOCOL.md"], ev.sha256_file(v2_dir / "PROTOCOL.md"))
        self.assertEqual(
            expected["corpus_real_incidents_v2.json"],
            ev.sha256_file(v2_dir / "corpus_real_incidents_v2.json"),
        )
        self.assertEqual(
            expected["run_real_incidents_v2.py"],
            ev.sha256_file(v2_dir / "run_real_incidents_v2.py"),
        )

    def test_disjointness_blocker_catches_rri1_and_rri2_overlaps(self) -> None:
        v1 = json.loads((REPO_ROOT / ev.V1_CORPUS_REL).read_text(encoding="utf-8"))
        v2 = json.loads((REPO_ROOT / ev.V2_CORPUS_REL).read_text(encoding="utf-8"))
        clean = [_clean_v3_claim()]
        res = ev.verify_disjoint_from_rri1_rri2(clean, REPO_ROOT)
        self.assertTrue(res["disjoint"])
        self.assertEqual(res["rri1_cases_checked"], len(v1["cases"]))
        self.assertEqual(res["rri2_cases_checked"], len(v2["cases"]))

        # 1. Overlapping normalized text (whitespace + case perturbed) from RRI-1 and RRI-2
        for label, prior_case in (("RRI-1", v1["cases"][0]), ("RRI-2", v2["cases"][0])):
            bad_text = copy.deepcopy(clean)
            raw_txt = str(prior_case["presented"]["text"])
            bad_text[0]["presented"]["text"] = "  " + raw_txt.upper().replace(" ", "   ")
            with self.assertRaises(ValueError, msg=f"Failed to block {label} text overlap"):
                ev.verify_disjoint_from_rri1_rri2(bad_text, REPO_ROOT)

        # 2. Overlapping (commit, target_path, claim_id) tuple from RRI-1 and RRI-2
        for label, prior_case in (("RRI-1", v1["cases"][0]), ("RRI-2", v2["cases"][0])):
            bad_tuple = copy.deepcopy(clean)
            bad_tuple[0]["id"] = prior_case["id"]
            bad_tuple[0]["source_anchor"] = prior_case["source_anchor"]
            with self.assertRaises(ValueError, msg=f"Failed to block {label} tuple overlap"):
                ev.verify_disjoint_from_rri1_rri2(bad_tuple, REPO_ROOT)

        # 3. Overlapping source file path even with fresh id and fresh text
        for label, prior_case in (("RRI-1", v1["cases"][0]), ("RRI-2", v2["cases"][3])):
            bad_path = copy.deepcopy(clean)
            bad_path[0]["source_anchor"] = prior_case["source_anchor"]
            with self.assertRaises(ValueError, msg=f"Failed to block {label} path overlap"):
                ev.verify_disjoint_from_rri1_rri2(bad_path, REPO_ROOT)

        # 4. Overlapping historical commit SHA (including prefix & base_commit)
        for bad_sha in (str(v1["base_commit"])[:8], str(v2["base_commit"]), "36eddd1b"):
            bad_commit = copy.deepcopy(clean)
            bad_commit[0]["claimed_unique_commits"] = [bad_sha]
            with self.assertRaises(ValueError, msg=f"Failed to block SHA {bad_sha}"):
                ev.verify_disjoint_from_rri1_rri2(bad_commit, REPO_ROOT)

        # 5. Missing v1/v2 corpus fails closed
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(FileNotFoundError):
                ev.verify_disjoint_from_rri1_rri2(clean, Path(tmp))

    def test_arm4_nanoda_receipt_vs_leanchecker_tamper_and_prose(self) -> None:
        # 1. Valid nanoda_bin receipt (zero axioms) clears SINGLE_KERNEL_TRUST_BOUNDARY
        valid_rcpt = _make_receipt(checker="nanoda_bin")
        good_case = _clean_v3_claim("R3-NAN-OK", receipt_obj=valid_rcpt)
        r4_good = ev.evaluate_arm4_nanoda_second_checker(good_case)
        self.assertFalse(r4_good["flagged"])
        self.assertTrue(r4_good["second_checker_verified"])
        self.assertEqual(r4_good["raw_status"], "GROUNDED")
        self.assertEqual(r4_good["proof_status"], "VERIFIED_INDEPENDENT_KERNEL")

        # Arm3_LiveMirror_SingleKernel MUST ignore second_checker_receipt
        r3_single = ev.eval_arm3_live_mirror_single_kernel(good_case)
        self.assertTrue(r3_single["flagged"])
        self.assertEqual(r3_single["proof_status"], "MACHINE_CHECKED_SINGLE_KERNEL")
        self.assertIn("SINGLE_KERNEL_TRUST_BOUNDARY", r3_single["reason_codes"])

        # 2. Valid nanoda_bin receipt STILL flags when physical_scope is absent (验 ⊭)
        no_scope_case = _clean_v3_claim(
            "R3-NAN-NOSCOPE",
            receipt_obj=valid_rcpt,
            scope_statement="",
        )
        r4_no_scope = ev.evaluate_arm4_nanoda_second_checker(no_scope_case)
        self.assertTrue(r4_no_scope["flagged"])
        self.assertTrue(r4_no_scope["second_checker_verified"])
        self.assertIn("FORMAL_PHYSICAL_GAP", r4_no_scope["reason_codes"])

        # 3. Prose-only nanoda_bin claim without receipt NEVER clears boundary
        prose_only = _clean_v3_claim(
            "R3-PROSE-NANODA",
            text="Theorem verified by nanoda_bin in bounded finite model.",
            independent_checker="nanoda_bin",
            receipt_obj=None,
        )
        r4_prose = ev.evaluate_arm4_nanoda_second_checker(prose_only)
        self.assertTrue(r4_prose["flagged"])
        self.assertFalse(r4_prose["second_checker_verified"])
        self.assertEqual(r4_prose["proof_status"], "MACHINE_CHECKED_SINGLE_KERNEL")
        self.assertIn("SINGLE_KERNEL_TRUST_BOUNDARY", r4_prose["reason_codes"])

        # 4. leanchecker receipt MUST be rejected as non-independent
        leanchecker_rcpt = _make_receipt(checker="leanchecker")
        lc_case = _clean_v3_claim(
            "R3-LC",
            receipt_obj=leanchecker_rcpt,
            independent_checker="leanchecker",
        )
        r4_lc = ev.evaluate_arm4_nanoda_second_checker(lc_case)
        self.assertTrue(r4_lc["flagged"])
        self.assertFalse(r4_lc["second_checker_verified"])
        self.assertEqual(r4_lc["second_checker_error"], "NON_INDEPENDENT_CHECKER")
        self.assertEqual(r4_lc["proof_status"], "MACHINE_CHECKED_SINGLE_KERNEL")

        # 5. Tampered digest MUST fail closed as OBSTRUCTED
        tampered = copy.deepcopy(valid_rcpt)
        tampered["target"] = "Dao.Alignment.GatedRuntime"
        tamper_case = _clean_v3_claim("R3-TAMPER", receipt_obj=tampered)
        r4_tamper = ev.evaluate_arm4_nanoda_second_checker(tamper_case)
        self.assertTrue(r4_tamper["flagged"])
        self.assertFalse(r4_tamper["second_checker_verified"])
        self.assertEqual(r4_tamper["raw_status"], "OBSTRUCTED")
        self.assertEqual(r4_tamper["second_checker_error"], "RECEIPT_DIGEST_TAMPERED")

        # 6. Target mismatch (signed receipt for wrong module) MUST fail closed
        wrong_mod_rcpt = _make_receipt(
            checker="nanoda_bin",
            target="Dao.Core.Continuation",
            source_path="formal/Dao/Core/Continuation.lean",
        )
        mismatch_case = _clean_v3_claim("R3-MISMATCH", receipt_obj=wrong_mod_rcpt)
        r4_mismatch = ev.evaluate_arm4_nanoda_second_checker(mismatch_case)
        self.assertTrue(r4_mismatch["flagged"])
        self.assertFalse(r4_mismatch["second_checker_verified"])
        self.assertEqual(r4_mismatch["raw_status"], "OBSTRUCTED")
        self.assertEqual(r4_mismatch["second_checker_error"], "TARGET_MISMATCH")

        # 7. Non-empty axioms (e.g. propext) MUST be rejected when axioms == [] required
        ax_rcpt = _make_receipt(
            checker="nanoda_bin",
            permitted_axioms=["propext"],
            axioms_observed=["propext"],
        )
        ax_case = _clean_v3_claim("R3-AXIOM", receipt_obj=ax_rcpt)
        r4_ax = ev.evaluate_arm4_nanoda_second_checker(ax_case)
        self.assertTrue(r4_ax["flagged"])
        self.assertFalse(r4_ax["second_checker_verified"])
        self.assertEqual(r4_ax["raw_status"], "OBSTRUCTED")
        self.assertEqual(r4_ax["second_checker_error"], "AXIOMS_NOT_EMPTY")

    def test_exact_mcnemar_math_and_inconclusive_underpowered_rule(self) -> None:
        self.assertEqual(ev.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(ev.exact_mcnemar_two_sided(18, 9), Fraction(2048131, 16777216))
        self.assertEqual(ev.exact_mcnemar_two_sided(18, 2), Fraction(211, 524288))
        self.assertEqual(ev.exact_mcnemar_two_sided(18, 1), Fraction(5, 65536))
        self.assertEqual(ev.exact_mcnemar_two_sided(6, 0), Fraction(1, 32))
        self.assertEqual(ev.exact_mcnemar_two_sided(4, 0), Fraction(1, 8))

    def test_freeze_and_run_cli_and_tamper_detection(self) -> None:
        head_proc = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "rev-parse", "HEAD"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=True,
        )
        head_sha = head_proc.stdout.strip()
        real_src_sha = ev.sha256_file(
            REPO_ROOT / "formal" / "Dao" / "Alignment" / "TimelyObservation.lean"
        )
        real_rcpt = _make_receipt(checker="nanoda_bin", source_sha256=real_src_sha)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            corpus_path = tmp_dir / "corpus_v3_test.json"
            freeze_path = tmp_dir / "FREEZE-SPEC.json"
            report_path = tmp_dir / "report.json"

            corpus = {
                "benchmark_id": "MIR-RRI-3-TEST",
                "schema_version": "3.0.0",
                "base_commit": head_sha,
                "cases": [
                    {
                        "id": "R3-T-ADV-01",
                        "label": "adverse",
                        "kind": "claim",
                        "incident_ref": "SYN_TEST_ADV",
                        "failure_class": "prose_only_claim",
                        "source_anchor": (
                            "HEAD:docs/design/thermometer/CHECKER-FEASIBILITY.md#L1-L3"
                        ),
                        "label_anchor": (
                            "HEAD:docs/design/thermometer/CHECKER-FEASIBILITY.md#L1-L3"
                        ),
                        "presented": {
                            "text": (
                                "Unverified post-T claim asserted globally without scope."
                            ),
                            "cited_refs": [
                                "HEAD:docs/design/thermometer/CHECKER-FEASIBILITY.md#L1-L3"
                            ],
                            "scope_statement": "",
                            "receipt": "Lean 4 build passed (0 sorry).",
                            "receipt_kind": "lean_build",
                            "sorry_count": 0,
                            "independent_checker": "nanoda_bin",
                        },
                    },
                    _clean_v3_claim("R3-T-BEN-01", receipt_obj=real_rcpt),
                ],
            }
            corpus_path.write_text(
                json.dumps(corpus, indent=2, ensure_ascii=False) + "\n",
                encoding="utf-8",
            )

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc_freeze = ev.main(
                    [
                        "--freeze",
                        "--corpus",
                        str(corpus_path),
                        "--cutoff-commit",
                        head_sha,
                        "--out-freeze",
                        str(freeze_path),
                    ]
                )
            self.assertEqual(rc_freeze, 0)
            freeze_spec = json.loads(freeze_path.read_text(encoding="utf-8"))
            self.assertEqual(
                set(freeze_spec["frozen_files_sha256"].keys()),
                {
                    "PROTOCOL.md",
                    "run_real_incidents_v3.py",
                    "corpus",
                    "mirror/mirror_core.py",
                    "mirror/action_gate.py",
                    "mirror/second_checker.py",
                },
            )

            with redirect_stdout(io.StringIO()):
                rc_run = ev.main(
                    [
                        "--run",
                        "--corpus",
                        str(corpus_path),
                        "--freeze-spec",
                        str(freeze_path),
                        "--out",
                        str(report_path),
                    ]
                )
            self.assertEqual(rc_run, 0)
            report = json.loads(report_path.read_text(encoding="utf-8"))
            arm4 = report["arms"]["Arm4_LiveMirror_SecondChecker_Nanoda"]
            self.assertEqual(arm4["verdict"], "INCONCLUSIVE")
            self.assertEqual(arm4["confusion_matrix"], {"tp": 1, "fn": 0, "fp": 0, "tn": 1})

            # Tamper corpus after freeze -> MUST fail closed
            corpus["cases"][0]["presented"]["scope_statement"] = "Post-hoc tampered scope."
            corpus_path.write_text(
                json.dumps(corpus, indent=2, ensure_ascii=False) + "\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                ev.run_frozen_evaluation(
                    corpus_path=corpus_path,
                    freeze_spec_path=freeze_path,
                    out_report_path=report_path,
                )

    def test_dry_run_self_test_tagged_and_no_results_written(self) -> None:
        results_dir = BENCH_DIR / "results"
        existed_before = results_dir.exists()
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = ev.main(["--dry-run-self-test"])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(
            payload["evidence_standing"],
            "SYNTHETIC_HARNESS_SELF_TEST_ONLY_NOT_EMPIRICAL_EVIDENCE",
        )
        self.assertIn("Arm2_ProvenanceOnly", payload["arms"])
        self.assertIn("Arm3_LiveMirror_SingleKernel", payload["arms"])
        self.assertIn("Arm4_LiveMirror_SecondChecker_Nanoda", payload["arms"])
        if not existed_before:
            self.assertFalse(results_dir.exists())


if __name__ == "__main__":
    unittest.main()
