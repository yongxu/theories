#!/usr/bin/env python3
"""`HumanAICoLearning` receipt sanity, import isolation, scanner hygiene, and semantic tamper tests.

AI-written (`HumanAICoLearning` tamper suite, 3 December 2026) under `-O`-safe `unittest`.
"""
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
LEAN_ROOT = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
BECOMING_DIR = LEAN_ROOT / "becoming"
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))

import check_becoming as core  # noqa: E402
import check_human_ai_colearning as chc  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = (
    Path(os.environ["BECOMING_OLEAN_ROOT"])
    if os.environ.get("BECOMING_OLEAN_ROOT")
    else (LEAN_ROOT / ".lake" / "build" / "lib" / "lean")
)
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise AssertionError(str(msg))


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    command, _, _ = core.resolve_lean(HERE, chc.TOOLCHAIN, chc.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(chc.MATHLIB_REVISION, chc.TOOLCHAIN)
    return command, mpaths


def run_lean(command: list[str], mpaths: list[Path], args: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(OLEAN_ROOT)] + [str(p) for p in mpaths])
    return subprocess.run([*command, *args], capture_output=True, text=True, env=env, timeout=TIMEOUT)


class TestHumanAICoLearningReceiptAndHygiene(unittest.TestCase):
    """Receipt checks, import isolation, and source-scanner tamper rejection."""

    def test_receipt_passed_and_zero_axiom_core(self) -> None:
        if os.environ.get("BECOMING_SKIP_RECEIPT_TEST") == "1":
            return
        require(chc.RECEIPT.is_file(), f"Missing verification receipt: {chc.RECEIPT}")
        data = json.loads(chc.RECEIPT.read_text(encoding="utf-8"))
        self.assertEqual(data.get("status"), "passed")
        mods = {m["module"]: m for m in data.get("modules", [])}
        self.assertIn("HumanAICoLearning.Core", mods)
        self.assertGreater(mods["HumanAICoLearning.Core"]["theorems"], 0)
        for dname, axs in mods["HumanAICoLearning.Core"]["axiom_dependencies"].items():
            self.assertEqual(axs, [], f"Non-empty axioms on Core decl {dname}: {axs}")

    def test_import_isolation_and_scanner_tampers(self) -> None:
        index = chc.module_index(require_all=True)
        chc.check_zero_axiom_isolation(index)
        core_closure = chc.closure(index, "Becoming")
        for mod in chc.ED_MODULES:
            self.assertNotIn(mod, core_closure)

        base = "import Becoming.Kernel.Modal\nnamespace T\ndef ok : Nat := 0\nend T\n"
        self.assertRaises(RuntimeError, chc.scan_ed_module, "HumanAICoLearning.Tmp", (base + "theorem bad : False := by sorry\n").encode())
        self.assertRaises(RuntimeError, chc.scan_ed_module, "HumanAICoLearning.Tmp", (base + "axiom badAx : False\n").encode())
        self.assertRaises(RuntimeError, chc.scan_ed_module, "HumanAICoLearning.Tmp", (base + "def priceCheck : Nat := 1\n").encode())
        self.assertRaises(RuntimeError, chc.scan_ed_module, "HumanAICoLearning.Tmp", (base + "private def hidden : Nat := 1\n").encode())


class TestHumanAICoLearningSemanticTampers(unittest.TestCase):
    """Verify positive baseline compiles and dropped-premise / false tampers are rejected."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_snippet(self, body: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="ed1-tamper-") as tmp:
            path = Path(tmp) / "Tamper.lean"
            path.write_text(body, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(path)])

    def test_positive_baseline_and_semantic_tampers(self) -> None:
        ok = self._run_snippet(
            "import HumanAICoLearning\n"
            "open HumanAICoLearning.Core\n"
            "#check @teacher_blindness_propagates_across_generations\n"
            "#check @probe_matching_sycophant_fails_novel_task\n"
            "#check @protocol_bifurcation_concrete_witness\n"
            "#check @self_feeding_atrophy_and_headroom_wall\n"
            "#check @revocable_scaffold_preserves_autonomy_and_open_future\n"
            "#check @scaffold_dichotomy_witness\n"
            "#check @bidirectional_colearning_escapes_alienation\n"
            "#check @colearning_mechanics_never_entail_normative_ends\n"
        )
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        # Tamper 1: claim irreversible dependency trap preserves OpenFuture
        tamper_irrev = self._run_snippet(
            "import HumanAICoLearning\n"
            "open HumanAICoLearning.Core ConstructiveSynthesis\n"
            "example : ReflectiveCapture.OpenFuture ReflectiveCapture.irrevCoupledProcess "
            "ReflectiveCapture.coupledBoolTargets (false, false) := by\n"
            "  exact False.elim (scaffold_dichotomy_witness.2.1 ?_)\n"
        )
        self.assertNotEqual(tamper_irrev.returncode, 0)

        # Tamper 2: claim coarse pub-closed monitor is exact for modeLive
        tamper_pub = self._run_snippet(
            "import HumanAICoLearning\n"
            "open HumanAICoLearning.Core Becoming.Kernel.Modal\n"
            "example : ∃ cert : OversightMode → Prop, Closed (AgreePub modeOversight) cert ∧ "
            "((∀ x, modeLive x → cert x) ∧ (∀ x, cert x → modeLive x)) := by\n"
            "  rintro ⟨cert, hC, hSound⟩\n"
            "  exact protocol_bifurcation_concrete_witness.1 cert hC hSound\n"
        )
        self.assertNotEqual(tamper_pub.returncode, 0)

        # Tamper 3: claim stock = 7 executes novel expression
        tamper_stock = self._run_snippet(
            "import HumanAICoLearning\n"
            "open Becoming\n"
            "example : ∃ res, CodeAcquisition.execute (CodeAcquisition.train CodeAcquisition.usual (CodeAcquisition.initial 7)) "
            "CodeAcquisition.novel = some res := by\n"
            "  rintro ⟨res, h⟩\n"
            "  rw [HumanAICoLearning.Core.self_feeding_atrophy_and_headroom_wall.2.1.2] at h\n"
            "  cases h\n"
        )
        self.assertNotEqual(tamper_stock.returncode, 0)


if __name__ == "__main__":
    unittest.main()
