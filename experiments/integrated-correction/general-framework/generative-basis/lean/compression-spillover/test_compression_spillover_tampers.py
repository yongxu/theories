#!/usr/bin/env python3
"""Adversarial tamper & hygiene test suite for `CompressionSpillover` (`Row CS1`, `-B -O`-safe)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_compression_spillover as checker  # noqa: E402


class CompressionSpilloverTamperTests(unittest.TestCase):
    def setUp(self) -> None:
        self.pco_src = (HERE / "CompressionSpillover" / "PrefixAndCapacityObstruction.lean").read_text(encoding="utf-8")
        self.fsg_src = (HERE / "CompressionSpillover" / "FiberSpilloverGenesis.lean").read_text(encoding="utf-8")
        self.fpr_src = (HERE / "CompressionSpillover" / "FourPhaseRegimes.lean").read_text(encoding="utf-8")
        self.ebs_src = (HERE / "CompressionSpillover" / "EvaluativeBoundaryAndSynthesis.lean").read_text(encoding="utf-8")

    def test_01_rejects_injected_axiom(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(self.pco_src + "\naxiom bad_ax : False\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "CompressionSpillover.PrefixAndCapacityObstruction")

    def test_02_rejects_sorry(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(self.fsg_src + "\ntheorem t_sorry : True := sorry\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "CompressionSpillover.FiberSpilloverGenesis")

    @unittest.skipIf(os.environ.get("EXACT_LEAN") == "0", "EXACT_LEAN=0 static-only mode")
    def test_03_rejects_propext_or_classical_choice_in_kernel_audit(self) -> None:
        stdlib_dir = checker._lean_stdlib_dir()
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp_dir = Path(td)
            tamper_file = tmp_dir / "PropextTamper.lean"
            tamper_file.write_text(
                "theorem uses_classical : ∀ P : Prop, P ∨ ¬ P := fun P => Classical.em P\n",
                encoding="utf-8",
            )
            audit_file = tmp_dir / "PropextAudit.lean"
            audit_file.write_text(
                """import Lean.Elab.Command
import Lean.Util.CollectAxioms
import PropextTamper

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let axs ← liftCoreM <| Lean.collectAxioms `uses_classical
  IO.println (String.intercalate "," (axs.toList.map Name.toString))
""",
                encoding="utf-8",
            )
            c1 = checker.run_lean_direct(
                ["-o", str(tmp_dir / "PropextTamper.olean"), str(tamper_file)],
                [tmp_dir],
                stdlib_dir,
            )
            self.assertEqual(c1.returncode, 0, c1.stdout + c1.stderr)
            c2 = checker.run_lean_direct([str(audit_file)], [tmp_dir], stdlib_dir)
            self.assertEqual(c2.returncode, 0, c2.stdout + c2.stderr)
            axs = [a for a in c2.stdout.strip().split(",") if a]
            self.assertTrue("Classical.choice" in axs or "propext" in axs, axs)
            with self.assertRaises(RuntimeError):
                checker.require(len(axs) == 0, f"Unexpected axioms {axs}")

    def test_04_rejects_forbidden_mathlib_import(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text("import Mathlib.Data.Nat.Basic\n" + self.pco_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "CompressionSpillover.PrefixAndCapacityObstruction")

    def test_05_rejects_unsafe(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(self.fpr_src + "\nunsafe def t_uns : Nat := 0\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "CompressionSpillover.FourPhaseRegimes")

    def test_06_rejects_private(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(self.ebs_src + "\nprivate theorem t_priv : True := trivial\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "CompressionSpillover.EvaluativeBoundaryAndSynthesis")

    def test_07_rejects_stale_receipt_hash(self) -> None:
        fake_receipt = {
            "status": "passed",
            "tampers_checked": True,
            "scope": checker.SCOPE,
            "source_sha256": {m: "0" * 64 for m, _ in checker.MODULES},
        }
        live_sha = {m: checker.sha256_file(HERE / rel) for m, rel in checker.MODULES}
        with self.assertRaises(RuntimeError):
            checker.require(
                fake_receipt["source_sha256"] == live_sha,
                "Stale receipt source_sha256 mismatch",
            )

    def test_08_rejects_gate3c_firewall_identifier_and_gate2_underscore_binder(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "TamperFW.lean"
            p1.write_text(self.ebs_src + "\ntheorem my_firewall_bad : True := trivial\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p1, "CompressionSpillover.EvaluativeBoundaryAndSynthesis")
            p2 = Path(td) / "TamperGate2.lean"
            p2.write_text(self.pco_src + "\ntheorem my_unused (_h : True) : True := trivial\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p2, "CompressionSpillover.PrefixAndCapacityObstruction")

    def test_09_clean_sources_and_no_standalone_lakefile(self) -> None:
        self.assertFalse((HERE / "lakefile.toml").exists())
        for mod_name, rel_src in checker.MODULES:
            checker.scan_source(HERE / rel_src, mod_name)


if __name__ == "__main__":
    unittest.main()
