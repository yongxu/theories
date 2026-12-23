"""Offline deterministic verification of nanoda-receipts-v2 alignment boundary bundle.

Pure Python 3.11+ standard library only.
Zero floating-point math; zero bare `assert` statements (safe under `python3 -B -O`).
"""

from __future__ import annotations

import ast
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.second_checker import (  # noqa: E402
    PROOF_OBJECT_DUAL_KERNEL_VERIFIED,
    STATEMENT_FIDELITY_UNREVIEWED,
    compute_receipt_digest,
    verify_second_checker_receipt,
)

BUNDLE_DIR = REPO_ROOT / "empirical" / "mirror" / "nanoda-receipts-v2"
BUNDLE_PATH = BUNDLE_DIR / "alignment_boundary_receipts.json"
GENERATOR_PATH = BUNDLE_DIR / "generate_receipts.py"
README_PATH = BUNDLE_DIR / "README.md"
THIS_TEST_PATH = Path(__file__).resolve()

EXPECTED_MODULES: tuple[str, ...] = (
    "Dao.Core.Kernel.FiniteLog",
    "Dao.Core.Kernel.Boundaries",
    "Dao.Core.Kernel.BeliefFilter",
    "Dao.Alignment.Theory.CompatCore",
    "Dao.Alignment.Theory.VortexAndRepair",
    "Dao.Alignment.Theory.CompatBoundary",
    "Dao.Alignment.Theory.DecentralizedCompat",
    "Dao.Alignment.Theory.BrakeReview",
    "Dao.Alignment.Theory.CompoundingLockIn",
    "Dao.Alignment.Theory.EndogenousLockIn",
    "Dao.Alignment.Theory.TimelyObservation",
    "Dao.Alignment.Theory.CostlyGenerativity",
    "Dao.Alignment.Theory.OpenProbeWall",
    "Dao.Alignment.Governance.GovState",
    "Dao.Alignment.Governance.GovExec",
)


def _reject_json_float(token: str) -> None:
    raise ValueError(f"Floating-point literal forbidden in receipt bundle: {token!r}")


def _reject_json_constant(token: str) -> None:
    raise ValueError(f"Non-standard JSON constant forbidden in receipt bundle: {token!r}")


def _load_bundle_strict() -> dict[str, object]:
    raw = BUNDLE_PATH.read_text(encoding="utf-8")
    data = json.loads(
        raw,
        parse_float=_reject_json_float,
        parse_constant=_reject_json_constant,
    )
    if not isinstance(data, dict):
        raise ValueError("Receipt bundle root must be a JSON object")
    return data


def _source_at(commit: str, rel: str) -> bytes:
    return subprocess.run(
        ["git", "show", f"{commit}:{rel}"], cwd=REPO_ROOT, check=True, capture_output=True
    ).stdout


def _is_strict_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


class AlignmentBoundaryReceiptsTest(unittest.TestCase):
    """Verify all 15 flagship alignment boundary receipts offline."""

    @classmethod
    def setUpClass(cls) -> None:
        if not BUNDLE_PATH.is_file():
            raise FileNotFoundError(f"Missing receipts bundle: {BUNDLE_PATH}")
        cls.raw_text = BUNDLE_PATH.read_text(encoding="utf-8")
        cls.bundle = _load_bundle_strict()

    def test_bundle_schema_and_settings(self) -> None:
        self.assertEqual(self.bundle.get("schema"), "open-mirror-nanoda-receipts-bundle/v1")
        self.assertNotIn("/Users/", self.raw_text)
        self.assertNotIn("/home/", self.raw_text)

        settings = self.bundle.get("runner_settings")
        self.assertIsInstance(settings, dict)
        self.assertEqual(settings["num_threads"], 2)
        self.assertEqual(settings["timeout_s"], 300)
        self.assertIs(settings["sequential"], True)
        self.assertEqual(settings["nanoda_bin"], "nanoda_bin")
        self.assertEqual(settings["lean4export_bin"], "lean4export")
        self.assertEqual(settings["formal_dir"], "formal")

    def test_exact_fifteen_modules_and_summary(self) -> None:
        modules = self.bundle.get("modules")
        self.assertIsInstance(modules, list)
        self.assertEqual(len(modules), 15)

        seen_names = tuple(entry["module"] for entry in modules)
        self.assertEqual(seen_names, EXPECTED_MODULES)
        self.assertEqual(len(set(seen_names)), 15)

        summary = self.bundle.get("summary")
        self.assertIsInstance(summary, dict)
        self.assertEqual(summary["total_modules"], 15)
        self.assertEqual(summary["strict_default_verified_count"], 15)
        self.assertEqual(summary["strict_zero_axiom_full_module_verified_count"], 15)
        self.assertEqual(summary["inj_eq_propext_disclosures_count"], 0)
        self.assertEqual(summary["failed_modules"], [])
        self.assertEqual(summary["statement_fidelity_default"], STATEMENT_FIDELITY_UNREVIEWED)
        self.assertIn("StatementReviewReceipt", str(summary["statement_fidelity_note"]))

        decl_sum = sum(entry["receipt"]["checked_declarations_count"] for entry in modules)
        elapsed_sum = sum(entry["elapsed_ms"] for entry in modules)
        self.assertEqual(summary["total_checked_declarations"], decl_sum)
        self.assertEqual(summary["total_elapsed_ms"], elapsed_sum)

    def test_all_fifteen_receipts_strict_zero_axiom_and_digest_valid(self) -> None:
        # An archived run: each receipt is checked against the source it was made from, at the
        # bundle's base_commit. Whether it still covers today's source is a separate question,
        # which sync_formal_docs.py answers in formal/INDEX.md.
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        source_root = Path(tmp.name)
        modules = self.bundle["modules"]
        for entry in modules:
            mod_name = entry["module"]
            expected_source_rel = "formal/" + "/".join(mod_name.split(".")) + ".lean"
            with self.subTest(module=mod_name):
                source = _source_at(self.bundle["base_commit"], expected_source_rel)
                (source_root / expected_source_rel).parent.mkdir(parents=True, exist_ok=True)
                (source_root / expected_source_rel).write_bytes(source)
                source_sha = hashlib.sha256(source).hexdigest()

                self.assertEqual(entry["status"], PROOF_OBJECT_DUAL_KERNEL_VERIFIED)
                self.assertIs(entry["verification_valid"], True)
                self.assertEqual(entry["verification_error_code"], "OK")
                self.assertEqual(entry["source_path"], expected_source_rel)
                self.assertEqual(entry["source_sha256"], source_sha)
                self.assertIsNone(entry["target_declaration"])
                self.assertIsNone(entry["target_statement_info"])
                self.assertTrue(_is_strict_int(entry["elapsed_ms"]))
                self.assertGreaterEqual(entry["elapsed_ms"], 0)

                receipt = entry["receipt"]
                self.assertIsInstance(receipt, dict)
                self.assertEqual(receipt["schema"], "open-mirror-second-checker-receipt/v1")
                self.assertEqual(receipt["checker"], "nanoda_bin")
                self.assertEqual(receipt["exporter"], "lean4export")
                self.assertEqual(receipt["target"], mod_name)
                self.assertEqual(receipt["source_path"], expected_source_rel)
                self.assertEqual(receipt["source_sha256"], source_sha)
                self.assertEqual(receipt["permitted_axioms"], [])
                self.assertEqual(receipt["axioms_observed"], [])
                self.assertEqual(receipt["sorry_count"], 0)
                self.assertEqual(receipt["returncode"], 0)
                self.assertTrue(_is_strict_int(receipt["checked_declarations_count"]))
                self.assertGreater(receipt["checked_declarations_count"], 0)
                self.assertEqual(
                    receipt["receipt_digest_sha256"],
                    compute_receipt_digest(receipt),
                )

                decls = receipt["declarations"]
                self.assertIsInstance(decls, list)
                self.assertGreater(len(decls), 0)
                self.assertFalse(any("sorryAx" in str(d) for d in decls))

                ver = verify_second_checker_receipt(
                    receipt,
                    repo_root=source_root,
                    expected_target=mod_name,
                    expected_source_sha256=source_sha,
                    require_zero_axioms=True,
                )
                self.assertTrue(ver.valid, ver.note)
                self.assertFalse(ver.tampered)
                self.assertFalse(ver.stale)
                self.assertFalse(ver.mismatched)
                self.assertTrue(ver.independent)
                self.assertEqual(ver.error_code, "OK")
                self.assertEqual(ver.axioms_observed, ())
                self.assertEqual(ver.permitted_axioms, ())
                self.assertEqual(ver.sorry_count, 0)

    def test_tampered_receipt_fails_closed(self) -> None:
        sample = copy.deepcopy(self.bundle["modules"][0]["receipt"])
        tampered_count = copy.deepcopy(sample)
        tampered_count["checked_declarations_count"] = sample["checked_declarations_count"] + 1
        res_count = verify_second_checker_receipt(
            tampered_count,
            repo_root=REPO_ROOT,
            expected_target=sample["target"],
            require_zero_axioms=True,
        )
        self.assertFalse(res_count.valid)
        self.assertTrue(res_count.tampered)
        self.assertEqual(res_count.error_code, "RECEIPT_DIGEST_TAMPERED")

        tampered_sorry = copy.deepcopy(sample)
        tampered_sorry["axioms_observed"] = ["sorryAx"]
        tampered_sorry["receipt_digest_sha256"] = compute_receipt_digest(tampered_sorry)
        res_sorry = verify_second_checker_receipt(
            tampered_sorry,
            repo_root=REPO_ROOT,
            expected_target=sample["target"],
            require_zero_axioms=True,
        )
        self.assertFalse(res_sorry.valid)
        self.assertEqual(res_sorry.error_code, "FORBIDDEN_SORRY_AXIOM")

    def test_scripts_have_no_bare_asserts_or_floats(self) -> None:
        for path in (GENERATOR_PATH, THIS_TEST_PATH):
            with self.subTest(path=path.name):
                tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
                for node in ast.walk(tree):
                    self.assertNotIsInstance(
                        node,
                        ast.Assert,
                        f"Bare assert forbidden in {path}",
                    )
                    if isinstance(node, ast.Constant):
                        self.assertNotIsInstance(
                            node.value,
                            float,
                            f"Float literal forbidden in {path}: {node.value!r}",
                        )

    def test_readme_states_honest_scope(self) -> None:
        self.assertTrue(README_PATH.is_file(), f"Missing {README_PATH}")
        text = README_PATH.read_text(encoding="utf-8")
        self.assertNotIn("/Users/", text)
        self.assertNotIn("/home/", text)
        self.assertIn("StatementReviewReceipt", text)
        self.assertIn("proof-object soundness ONLY", text)
        for mod_name in EXPECTED_MODULES:
            self.assertIn(mod_name, text)


if __name__ == "__main__":
    unittest.main()
