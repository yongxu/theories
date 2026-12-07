#!/usr/bin/env python3
"""Negative tamper & receipt integrity suite for `EndogenousDiscovery` (Row FPC5).

Strictly `-O`-safe (zero `assert` statements; uses `unittest` assertions & `mc.require`).
Tests:
1. L1 zero-axiom audit rejects `propext`, `Classical.choice`, `Quot.sound`, `funext`, `sorryAx`.
2. L2 Std-3 audit rejects `sorryAx` and custom axioms.
3. Disallowed source tokens (`sorry`, `axiom`, `private`, `unsafe`, `partial`, `macro`, `lemma`)
   are rejected.
4. L1 import allowlist rejects `Mathlib`, `ObservationalFidelity`, `Lean`, and L3 imports;
   L2 import allowlist rejects L3 `QuantumOperatorLayer` imports;
   root module rejects any non-import declaration.
5. Unaccounted hidden kernel environment constant is rejected by `audit_environment`.
6. Verified receipt `endogenous-discovery-verification.json` carries all 5 standard fields,
   strictly `[]` axioms across ALL 3 L1 modules (every kernel constant!), Std 3 max on L2,
   and every required declaration checked.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import module_checker as mc  # noqa: E402
import check_endogenous_discovery as checker  # noqa: E402


class EndogenousDiscoveryTamperTests(unittest.TestCase):
    def test_l1_zero_axiom_env_rejects_any_axiom(self) -> None:
        reg = [{"kind": "theorem", "name": "EndogenousDiscovery.SemanticGrounding.demo"}]
        for bad_ax in ("propext", "Classical.choice", "Quot.sound", "funext", "sorryAx"):
            env_out = (
                f"ENV_CONST\tEndogenousDiscovery.SemanticGrounding.demo\t[{bad_ax}]\tfalse\ttrue\tfalse\n"
                "ENV_AUDIT_DONE COUNT=1\n"
            )
            with self.assertRaises(ValueError):
                mc.audit_environment(
                    env_out,
                    reg,
                    target="EndogenousDiscovery.SemanticGrounding",
                    allowed_axioms=mc.ZERO_AXIOMS,
                )

    def test_l2_std3_env_rejects_sorry_and_custom_axioms(self) -> None:
        reg = [{"kind": "theorem", "name": "EndogenousDiscovery.DistributionalWall.demo"}]
        for bad_ax in ("sorryAx", "CustomAxiom.cheat"):
            env_out = (
                f"ENV_CONST\tEndogenousDiscovery.DistributionalWall.demo\t[{bad_ax}]\tfalse\ttrue\tfalse\n"
                "ENV_AUDIT_DONE COUNT=1\n"
            )
            with self.assertRaises(ValueError):
                mc.audit_environment(
                    env_out,
                    reg,
                    target="EndogenousDiscovery.DistributionalWall",
                    allowed_axioms=mc.STANDARD_AXIOMS,
                )

    def test_disallowed_tokens_rejected(self) -> None:
        for snippet in (
            "namespace EndogenousDiscovery\ntheorem bad : True := by sorry\nend EndogenousDiscovery\n",
            "namespace EndogenousDiscovery\naxiom bad : False\nend EndogenousDiscovery\n",
            "namespace EndogenousDiscovery\nprivate theorem bad : True := trivial\nend EndogenousDiscovery\n",
            "namespace EndogenousDiscovery\nunsafe def bad : Nat := 0\nend EndogenousDiscovery\n",
        ):
            with self.assertRaises(ValueError):
                mc.strict_scan(snippet, target="EndogenousDiscovery")

    def test_import_isolation_and_meta_tokens_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cases = (
                ("EndogenousDiscovery.MeasurementAndHandoff", "import Mathlib.Data.Real.Basic\n"),
                ("EndogenousDiscovery.SemanticGrounding", "import ObservationalFidelity\n"),
                ("EndogenousDiscovery.CrossTrackBridges", "import Lean\n"),
                ("EndogenousDiscovery.HistorySplitting", "import Mathlib.Data.Real.Basic\n"),
                ("EndogenousDiscovery.DynamicStageHandoff", "import Lean\n"),
                ("EndogenousDiscovery.DistributionalWall", "import QuantumOperatorLayer\n"),
                ("EndogenousDiscovery.DiscoveryPhaseBoundary", "import QuantumOperatorLayer\n"),
                ("EndogenousDiscovery.MeasurementAndHandoff", "import Becoming.Kernel.Modal\npartial def loop : Nat := loop\n"),
                ("EndogenousDiscovery.SemanticGrounding", "import Becoming.Kernel.Modal\nmacro \"evil\" : term => `(0)\n"),
                ("EndogenousDiscovery.SemanticGrounding", "import Becoming.Kernel.Modal\nlemma bad : True := trivial\n"),
                ("EndogenousDiscovery.CrossTrackBridges", "import Becoming.Kernel.Modal\nclass Bad (α : Type) where\n"),
                (
                    "EndogenousDiscovery",
                    "\n".join(f"import {m}" for m in checker.ROOT_ALLOWED_IMPORTS)
                    + "\ntheorem sneaky : True := trivial\n",
                ),
            )
            for idx, (mod, snippet) in enumerate(cases):
                p = Path(tmp) / f"bad_{idx}.lean"
                p.write_text(snippet, encoding="utf-8")
                with self.assertRaises(ValueError, msg=f"Should reject {mod} case {idx}"):
                    checker.audit_source_hygiene(mod, p)

    def test_unaccounted_env_constant_rejected(self) -> None:
        reg = [{"kind": "theorem", "name": "EndogenousDiscovery.SemanticGrounding.ok"}]
        bad_env = (
            "ENV_CONST\tEndogenousDiscovery.SemanticGrounding.ok\t[]\tfalse\ttrue\tfalse\n"
            "ENV_CONST\tEndogenousDiscovery.SemanticGrounding.hidden\t[]\tfalse\tfalse\tfalse\n"
            "ENV_AUDIT_DONE COUNT=2\n"
        )
        with self.assertRaises(ValueError):
            mc.audit_environment(
                bad_env,
                reg,
                target="EndogenousDiscovery.SemanticGrounding",
                allowed_axioms=mc.ZERO_AXIOMS,
            )

    def test_receipt_standard_fields_axioms_and_hashes(self) -> None:
        if os.environ.get("BECOMING_SKIP_RECEIPT_TEST") == "1":
            return
        receipt_path = HERE / "endogenous-discovery-verification.json"
        self.assertTrue(receipt_path.is_file(), f"Missing receipt: {receipt_path}")
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        for key in ("status", "toolchain", "utc", "source_paths", "source_sha256"):
            self.assertIn(key, receipt, f"Missing standard receipt key: {key}")
        self.assertEqual(receipt["status"], "passed")
        self.assertEqual(receipt["toolchain"], mc.TOOLCHAIN)
        self.assertEqual(receipt["l1_axioms"], [])
        self.assertTrue(all(a in mc.STANDARD_AXIOMS for a in receipt["l2_axioms"]))

        for mod, expected_hash in receipt["source_sha256"].items():
            actual_hash = checker.sha256_file(checker.SOURCE_MAP[mod])
            self.assertEqual(actual_hash, expected_hash, f"SHA-256 mismatch on {mod}")

        audits = receipt["per_module_environment_audit"]
        self.assertEqual(set(audits), set(checker.PACKAGE_MODULES))
        for mod in checker.L1_MODULES:
            audit = audits[mod]
            self.assertGreater(audit["module_constants"], 0, mod)
            self.assertEqual(audit["axioms"], [], mod)
            self.assertEqual(len(audit["constant_axioms"]), audit["module_constants"], mod)
            for cname, axs in audit["constant_axioms"].items():
                self.assertEqual(axs, [], f"Non-zero axioms on L1 constant {cname}: {axs}")

        for mod in checker.L2_MODULES:
            audit = audits[mod]
            self.assertGreater(audit["module_constants"], 0, mod)
            for cname, axs in audit["constant_axioms"].items():
                self.assertTrue(
                    all(a in mc.STANDARD_AXIOMS for a in axs),
                    f"Disallowed axioms on L2 constant {cname}: {axs}",
                )

        self.assertEqual(audits["EndogenousDiscovery"]["module_constants"], 0)
        all_decls = {
            decl
            for entry in receipt["modules"]
            for decl in entry["axiom_dependencies"].keys()
        }
        for req in checker.REQUIRED_DECLARATIONS:
            self.assertIn(req, all_decls, f"Missing required declaration in receipt: {req}")

    def test_check_only_rejects_tampered_receipt_hash(self) -> None:
        if os.environ.get("BECOMING_SKIP_RECEIPT_TEST") == "1":
            return
        receipt_path = HERE / "endogenous-discovery-verification.json"
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        registries = {
            mod: checker.audit_source_hygiene(mod, checker.SOURCE_MAP[mod])
            for mod in checker.PACKAGE_MODULES
        }
        # Valid receipt passes cleanly.
        checked = checker.verify_existing_receipt(receipt_path, registries)
        self.assertEqual(checked["status"], "passed")
        # Tampering with any source SHA-256 hash is rejected.
        with tempfile.TemporaryDirectory() as tmp:
            bad_receipt = json.loads(json.dumps(receipt))
            bad_receipt["source_sha256"]["EndogenousDiscovery.SemanticGrounding"] = "0" * 64
            bad_path = Path(tmp) / "bad-receipt.json"
            bad_path.write_text(json.dumps(bad_receipt), encoding="utf-8")
            with self.assertRaises(ValueError):
                checker.verify_existing_receipt(bad_path, registries)

    def test_live_lean_semantic_grounding_tamper_rejected(self) -> None:
        olean_root = os.environ.get("BECOMING_OLEAN_ROOT")
        if not olean_root:
            lake_olean = (
                checker.LEAN_ROOT / ".lake" / "build" / "lib" / "lean" / "EndogenousDiscovery" / "SemanticGrounding.olean"
            )
            if not lake_olean.is_file():
                self.skipTest("No compiled EndogenousDiscovery.SemanticGrounding.olean available without BECOMING_OLEAN_ROOT")
            work_dir = checker.LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
        else:
            work_dir = Path(olean_root)
        lean_bin = os.environ.get("LEAN") or (str(mc.DEFAULT_LEAN) if mc.DEFAULT_LEAN.is_file() else shutil.which("lean"))
        mc.require(bool(lean_bin), "Lean binary not found")
        env = checker._lake_lean_env(work_dir)
        snippet = (
            "import EndogenousDiscovery.SemanticGrounding\n"
            "open EndogenousDiscovery.SemanticGrounding\n"
            "#check @active_probe_refutes_ungrounded\n"
            "example : InterventionallyGrounded passiveMimicWorld := by\n"
            "  intro _ _\n"
            "  rfl\n"
        )
        with tempfile.TemporaryDirectory(prefix="ed-live-tamper-") as tmp:
            p = Path(tmp) / "NegMimic.lean"
            p.write_text(snippet, encoding="utf-8")
            proc = subprocess.run(
                [str(lean_bin), "-DwarningAsError=true", str(p)],
                cwd=work_dir,
                env=env,
                text=True,
                capture_output=True,
                check=False,
            )
        combined = proc.stdout + "\n" + proc.stderr
        self.assertNotEqual(proc.returncode, 0, "passiveMimicWorld unexpectedly satisfied InterventionallyGrounded!")
        self.assertIn("active_probe_refutes_ungrounded", combined)
        for bad_err in ("unknown identifier", "unknown constant", "bad import", "object file"):
            self.assertNotIn(bad_err, combined)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Tamper test suite for EndogenousDiscovery.")
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Run only static/mock tamper tests without requiring a compiled receipt (EXACT_LEAN=0).",
    )
    args, remaining = parser.parse_known_args()
    if args.static_only:
        suite = unittest.TestSuite()
        for name in (
            "test_l1_zero_axiom_env_rejects_any_axiom",
            "test_l2_std3_env_rejects_sorry_and_custom_axioms",
            "test_disallowed_tokens_rejected",
            "test_import_isolation_and_meta_tokens_rejected",
            "test_unaccounted_env_constant_rejected",
        ):
            suite.addTest(EndogenousDiscoveryTamperTests(name))
        runner = unittest.TextTestRunner(verbosity=2)
        result = runner.run(suite)
        sys.exit(0 if result.wasSuccessful() else 1)
    unittest.main(argv=[sys.argv[0]] + remaining)
