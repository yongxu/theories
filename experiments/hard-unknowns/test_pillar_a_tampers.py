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
CLEAN_SRC = HERE / "lean-pillar-a" / "Becoming" / "OpenEndedComposition.lean"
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


def run_tampered_source(mutated_text: str) -> tuple[int, str, dict | None]:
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
        idx = stdout.rfind("{")
        if idx != -1:
            try:
                parsed = json.loads(stdout[idx:])
            except json.JSONDecodeError:
                parsed = None
        return proc.returncode, proc.stdout + "\n" + proc.stderr, parsed


class TestPillarATampers(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        assert CLEAN_SRC.is_file(), f"Missing Lean source: {CLEAN_SRC}"
        assert SCRATCH_BUILD.is_file(), f"Missing scratch_build.py: {SCRATCH_BUILD}"
        cls.base_text = CLEAN_SRC.read_text(encoding="utf-8")

    def test_tamper_1_weaken_pullback_anchor(self) -> None:
        target = "  scope_pullback : ∀ s, scope₁ s = true → scope₂ s = true ∧ xc₁ s ≤ xc₂ s"
        replacement = "  scope_pullback : ∀ s, scope₁ s = true → True"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, _ = run_tampered_source(mutated)
        self.assertNotEqual(rc, 0, f"Weakening PullbackMono unexpectedly passed:\n{out}")

    def test_tamper_2_drop_upgrade_live_headroom(self) -> None:
        target = (
            "      (∀ site, F.scope e' site = true →\n"
            "        F.x_crit e' site + (F.c e').eta p' * (F.sitePreCap e' site + F.envCap e' site) ≤ st.1 site) ∧"
        )
        replacement = "      True ∧"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, _ = run_tampered_source(mutated)
        self.assertNotEqual(rc, 0, f"Dropping upgrade live headroom unexpectedly passed:\n{out}")

    def test_tamper_3_flip_concurrent_collapse_claim(self) -> None:
        target = "    ¬ Viability.Kernel (pairProcess 4 4 wA wB) (pairGuard 4 4) (fun _ => 8, pairInit) := by"
        replacement = "    Viability.Kernel (pairProcess 4 4 wA wB) (pairGuard 4 4) (fun _ => 8, pairInit) := by"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, _ = run_tampered_source(mutated)
        self.assertNotEqual(rc, 0, f"Flipping concurrent_evolve_collapses unexpectedly passed:\n{out}")

    def test_tamper_4_inject_sorry_flagged_in_audit(self) -> None:
        target = (
            "theorem concurrent_evolve_collapses (wA wB : Nat) :\n"
            "    ¬ Viability.Kernel (pairProcess 4 4 wA wB) (pairGuard 4 4) (fun _ => 8, pairInit) := by\n"
            "  intro hKern\n"
            "  let st₁ := PolyComposition.polyClosedStep (pairComp 4 4) pairRoute (pairObs wA wB) pairChannel\n"
            "    G_shared (fun _ _ => 0) (fun _ => 8, pairInit) ((), ((), ()))\n"
            "  have hStep : (pairProcess 4 4 wA wB).step (fun _ => 8, pairInit)\n"
            "      ((), ⟨((), ()), ((), ())⟩) st₁ :=\n"
            "    ⟨rfl, trivial, fun _ => ⟨trivial, trivial⟩, rfl⟩\n"
            "  have hBad := hKern st₁ (Reach.of_step hStep)\n"
            "  have hZero : st₁.1 () = 0 := rfl\n"
            "  have hGe3 : 3 ≤ st₁.1 () := hBad.1 ()\n"
            "  rw [hZero] at hGe3\n"
            "  exact Nat.not_le_of_gt (by decide : 0 < 3) hGe3"
        )
        replacement = (
            "theorem concurrent_evolve_collapses (wA wB : Nat) :\n"
            "    ¬ Viability.Kernel (pairProcess 4 4 wA wB) (pairGuard 4 4) (fun _ => 8, pairInit) := by\n"
            "  sorry"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        rejected = (
            rc != 0
            or (parsed is not None and bool(parsed.get("unclean")))
            or (
                parsed is not None
                and bool(parsed.get("audits", {}).get("Becoming.OpenEndedComposition", {}).get("with_axioms"))
            )
        )
        self.assertTrue(rejected, f"Injected sorry was not rejected/flagged:\n{out}")


if __name__ == "__main__":
    unittest.main()
