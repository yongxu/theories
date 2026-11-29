#!/usr/bin/env python3
"""Negative semantic tamper suite for Becoming.OpenEndedComposition (Pillar A, F6 check)."""

from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
CLEAN_SRC = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "becoming"
    / "Becoming"
    / "OpenEndedComposition.lean"
)
SCRATCH_BUILD = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "becoming"
    / "scratch_build.py"
)


def run_tampered_source(
    mutated_text: str, extra_python_flags: tuple[str, ...] = ()
) -> tuple[int, str, dict | None]:
    """Compile a mutated copy of OpenEndedComposition.lean in an isolated temp tree."""
    with tempfile.TemporaryDirectory(prefix="pillar_a_tamper_") as tmp:
        tree = Path(tmp)
        mod_path = tree / "Becoming" / "OpenEndedComposition.lean"
        mod_path.parent.mkdir(parents=True, exist_ok=True)
        mod_path.write_text(mutated_text, encoding="utf-8")
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                *extra_python_flags,
                str(SCRATCH_BUILD),
                str(tree),
                "Becoming.OpenEndedComposition",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=120,
        )
        parsed = None
        stdout = proc.stdout.strip()
        if stdout:
            try:
                parsed = json.loads(stdout)
            except json.JSONDecodeError:
                idx = stdout.find("{")
                if idx != -1:
                    try:
                        parsed = json.loads(stdout[idx:])
                    except json.JSONDecodeError:
                        parsed = None
        return proc.returncode, proc.stdout + "\n" + proc.stderr, parsed


class TestPillarATampers(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not CLEAN_SRC.is_file():
            raise AssertionError(f"Missing Lean source: {CLEAN_SRC}")
        if not SCRATCH_BUILD.is_file():
            raise AssertionError(f"Missing scratch_build.py: {SCRATCH_BUILD}")
        cls.base_text = CLEAN_SRC.read_text(encoding="utf-8")

    def test_tamper_1_weaken_pullback_anchor(self) -> None:
        target = "  scope_pullback : ∀ s, F.scope e s = true → F.scope e' s = true ∧ F.x_crit e s ≤ F.x_crit e' s"
        replacement = "  scope_pullback : ∀ s, F.scope e s = true → True"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self.assertNotEqual(rc, 0, f"Weakening AnchorStep.scope_pullback unexpectedly passed:\n{out}")
        self.assertIsNotNone(parsed, f"Expected JSON failure report:\n{out}")
        self.assertIn(
            parsed.get("failed"),
            ("Becoming.OpenEndedComposition", "Becoming.OpenEndedComposition.PreludeOnly"),
        )

    def test_tamper_2_drop_upgrade_live_headroom(self) -> None:
        target = "  headroom : F.Headroom e' p' x"
        replacement = "  headroom : True"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self.assertNotEqual(rc, 0, f"Dropping EpochHandoffGate.headroom unexpectedly passed:\n{out}")
        self.assertIsNotNone(parsed, f"Expected JSON failure report:\n{out}")
        self.assertIn(
            parsed.get("failed"),
            ("Becoming.OpenEndedComposition", "Becoming.OpenEndedComposition.PreludeOnly"),
        )

    def test_tamper_3_flip_concurrent_collapse_claim(self) -> None:
        target = "    ¬ Viability.Kernel (pairProcess 4 4 wA wB) (pairGuard 4 4) (pairStart 8) :="
        replacement = "    Viability.Kernel (pairProcess 4 4 wA wB) (pairGuard 4 4) (pairStart 8) :="
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self.assertNotEqual(rc, 0, f"Flipping concurrent_evolve_collapses unexpectedly passed:\n{out}")
        self.assertIsNotNone(parsed, f"Expected JSON failure report:\n{out}")
        self.assertIn(
            parsed.get("failed"),
            ("Becoming.OpenEndedComposition", "Becoming.OpenEndedComposition.PreludeOnly"),
        )

    def test_tamper_4_inject_sorry_flagged_in_audit(self) -> None:
        target = (
            "theorem concurrent_evolve_collapses (wA wB : Nat) :\n"
            "    ¬ Viability.Kernel (pairProcess 4 4 wA wB) (pairGuard 4 4) (pairStart 8) :=\n"
            "  fun kern =>\n"
            "    have step : (pairProcess 4 4 wA wB).step (pairStart 8) ((), ⟨((), ()), ((), ())⟩) _ :=\n"
            "      ⟨rfl, trivial, fun _ => ⟨trivial, trivial⟩, rfl⟩\n"
            "    Nat.not_succ_le_zero 2 ((kern _ (Reach.of_step step)).1 ())"
        )
        replacement = (
            "theorem concurrent_evolve_collapses (wA wB : Nat) :\n"
            "    ¬ Viability.Kernel (pairProcess 4 4 wA wB) (pairGuard 4 4) (pairStart 8) := by\n"
            "  sorry"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)

        # Default scratch_build.py rejects `sorry` at scan time before invoking Lean.
        rc_scan, out_scan, _ = run_tampered_source(mutated)
        self.assertNotEqual(rc_scan, 0, f"Pre-compile scanner failed to reject sorry:\n{out_scan}")
        self.assertIn("Proof escape in source", out_scan)

        # Exercise the independent kernel check with the constant behind Lean's placeholder.
        audit_fixture = replacement.replace("  sorry", "  exact sorryAx _ true")
        audit_source = self.base_text.replace(target, audit_fixture, 1)
        rc_audit, out_audit, parsed = run_tampered_source(audit_source, extra_python_flags=("-O",))
        if parsed is None:
            self.fail(f"Expected JSON report from scratch_build.py -O:\n{out_audit}")
        self.assertEqual(rc_audit, 1, f"Expected failure on an unclean audited build:\n{out_audit}")
        unclean = parsed.get("unclean", [])
        with_axioms = (
            parsed.get("audits", {})
            .get("Becoming.OpenEndedComposition", {})
            .get("with_axioms", {})
        )
        decl = "Becoming.OpenEndedComposition.SimultaneousUpgradeObstruction.concurrent_evolve_collapses"
        self.assertIn(
            "Becoming.OpenEndedComposition",
            unclean,
            f"Injected sorry was not flagged in unclean steps:\n{out_audit}",
        )
        self.assertIn(
            "sorryAx",
            with_axioms.get(decl, []),
            f"Injected sorry did not flag sorryAx on {decl}:\n{out_audit}",
        )


if __name__ == "__main__":
    unittest.main()
