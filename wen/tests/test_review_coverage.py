"""Compile the coverage and partial-information arguments against the actual Boolean replay in isolation."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PROOFS = ROOT / "wen" / "proofs"


class ReviewCoverage(unittest.TestCase):
    def test_coverage(self):
        with tempfile.TemporaryDirectory() as work:
            for module, names in [
                ("ClaimReplay", ("counterexamples", "support")),
                ("InquiryLimits", ("refutedIff", "holdsIff", "vacuousIff")),
                ("ReviewCoverage", ("allIff", "holdsIff", "twoRowsNeeded", "sameSupport")),
            ]:
                result = subprocess.run(
                    [os.environ.get("WEN_LEAN", "lean"), "-j1", "-DwarningAsError=true",
                     "-R", PROOFS, "-o", Path(work, module + ".olean"), PROOFS / (module + ".lean")],
                    cwd=ROOT / "formal", env={**os.environ, "LEAN_PATH": work},
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                )
                self.assertEqual(result.returncode, 0, result.stdout)
                for name in names:
                    self.assertIn(f"'{module}.{name}' does not depend on any axioms", result.stdout)
