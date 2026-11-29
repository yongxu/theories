#!/usr/bin/env python3
"""Negative semantic tamper suite for Becoming.SeamLoop (AI-written, Wave II Core Convergence)."""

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
    / "SeamLoop.lean"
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
MOD_NAME = "Becoming.SeamLoop"


def _parse_scratch_json(stdout: str) -> dict | None:
    """Parse JSON report from scratch_build stdout, tolerating brace-bearing log prefixes."""
    stripped = stdout.strip()
    if not stripped:
        return None
    try:
        obj = json.loads(stripped)
        return obj if isinstance(obj, dict) else None
    except json.JSONDecodeError:
        pass
    decoder = json.JSONDecoder()
    lines = stripped.splitlines(keepends=True)
    for idx, line in enumerate(lines):
        if line.lstrip().startswith("{"):
            offset = sum(len(l) for l in lines[:idx])
            brace_pos = stripped.find("{", offset)
            if brace_pos != -1:
                try:
                    obj, end = decoder.raw_decode(stripped, brace_pos)
                    if isinstance(obj, dict) and not stripped[end:].strip():
                        return obj
                except json.JSONDecodeError:
                    continue
    return None


def run_tampered_source(
    mutated_text: str, *, optimize: bool = False
) -> tuple[int, str, dict | None]:
    """Compile a source copy of SeamLoop.lean in an isolated temp tree."""
    with tempfile.TemporaryDirectory(prefix="seam_loop_tamper_") as tmp:
        tree = Path(tmp)
        mod_path = tree / "Becoming" / "SeamLoop.lean"
        mod_path.parent.mkdir(parents=True, exist_ok=True)
        mod_path.write_text(mutated_text, encoding="utf-8")
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env.setdefault("BECOMING_JOBS", "2")
        cmd = [sys.executable, "-B"]
        if optimize:
            cmd.append("-O")
        else:
            env.pop("PYTHONOPTIMIZE", None)
        cmd.extend([str(SCRATCH_BUILD), str(tree), MOD_NAME])
        proc = subprocess.run(
            cmd,
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        parsed = _parse_scratch_json(proc.stdout)
        return proc.returncode, proc.stdout + "\n" + proc.stderr, parsed


class TestSeamLoopTampers(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not CLEAN_SRC.is_file():
            raise AssertionError(f"Missing Lean source: {CLEAN_SRC}")
        if not SCRATCH_BUILD.is_file():
            raise AssertionError(f"Missing scratch_build.py: {SCRATCH_BUILD}")
        cls.base_text = CLEAN_SRC.read_text(encoding="utf-8")

    def _assert_lean_compile_failed(
        self, rc: int, out: str, parsed: dict | None, label: str
    ) -> None:
        self.assertNotEqual(rc, 0, f"{label} unexpectedly passed:\n{out}")
        self.assertIsNotNone(parsed, f"{label} did not emit JSON failure report:\n{out}")
        self.assertIn(
            parsed.get("failed"),
            (MOD_NAME, f"{MOD_NAME}.PreludeOnly"),
            f"{label} failed unexpectedly outside {MOD_NAME}:\n{out}",
        )
        out_low = out.lower()
        self.assertNotIn(
            "unknown identifier",
            out_low,
            f"{label} failed on unknown identifier instead of a semantic/type error:\n{out}",
        )
        self.assertNotIn(
            "unknownidentifier",
            out_low,
            f"{label} failed on unknownIdentifier diagnostic instead of a semantic/type error:\n{out}",
        )

    def test_0_clean_baseline_zero_axioms(self) -> None:
        """Unmodified Becoming.SeamLoop must compile cleanly with zero axioms."""
        rc, out, parsed = run_tampered_source(self.base_text, optimize=False)
        self.assertEqual(rc, 0, f"Clean baseline failed to compile:\n{out}")
        self.assertIsNotNone(parsed, f"Clean baseline did not emit JSON report:\n{out}")
        self.assertEqual(parsed.get("unclean"), [], f"Clean baseline had unclean steps:\n{out}")
        with_axioms = parsed.get("audits", {}).get(MOD_NAME, {}).get("with_axioms")
        self.assertEqual(with_axioms, {}, f"Clean baseline reported axioms:\n{out}")

    def test_tamper_1_flip_causal_cone_verdict_to_true(self) -> None:
        """Seam 5 -> Seam 6: claiming sound upstream monitor certifies `.t` instead of `.u` fails."""
        target = "      m.refutes pref = false ∧ monitorVerdict m pref = .u ∧ monitorVerdict m pref ≠ .t) ∧"
        replacement = "      m.refutes pref = false ∧ monitorVerdict m pref = .t ∧ monitorVerdict m pref ≠ .t) ∧"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Flipping monitorVerdict to .t in causalCone_blocks_upstream_monitor"
        )

    def test_tamper_2_strengthen_same_run_post_floor(self) -> None:
        """Seam 2 -> Seam 3: claiming post-upgrade reserve stays `≥ 8` (above true `7`) fails."""
        target = "    (∀ t, 3 ≤ t → 3 ≤ (residualDetectRun.state t).2.1 .sOld ∧ 3 ≤ (residualDetectRun.state t).2.1 .sNew) ∧"
        replacement = "    (∀ t, 3 ≤ t → 8 ≤ (residualDetectRun.state t).2.1 .sOld ∧ 8 ≤ (residualDetectRun.state t).2.1 .sNew) ∧"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Strengthening post-upgrade floor to 8 in detected_upgrade_execution_witness"
        )

    def test_tamper_3_weaken_slack_strict_bound(self) -> None:
        """Seam 3 <-> Seam 4b: weakening `σ < B / M` to `σ ≤ B / M` breaks `epochSummary_slack_or_fiberSplit`."""
        target = "theorem epochSummary_slack_or_fiberSplit (B σ M : Nat) (hM : 0 < M) (hStrict : σ < B / M)"
        replacement = "theorem epochSummary_slack_or_fiberSplit (B σ M : Nat) (hM : 0 < M) (hStrict : σ ≤ B / M)"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Weakening σ < B / M in epochSummary_slack_or_fiberSplit"
        )

    def test_tamper_4_claim_blind_facade_survives_closed_loop(self) -> None:
        """Seam 6 -> Seam 1/2: claiming blind `obs`-only closed-loop plant holds `sub = 1` at `t = 3` fails."""
        target = "      (monitorControlledOrbit sharedFacadePlant (fun s => s.obs) m₂ s₀ 3).1.sub = 0) ∧"
        replacement = "      (monitorControlledOrbit sharedFacadePlant (fun s => s.obs) m₂ s₀ 3).1.sub = 1) ∧"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc, out, parsed, "Claiming blind facade retains sub = 1 at t = 3 in recognition_backedge_witness"
        )

    def test_tamper_5_inject_sorry_caught_by_scanner_and_audit(self) -> None:
        """Injecting `sorry` into `seamLoop_metaethical_firewall` is caught by scanner and `-O` audit."""
        target = (
            "  have hMaster : ¬ (∀ d' (sig' : Pos → Nat → F → Prop), SeamLaw d' → Unrestricted sig') :=\n"
            "    fun entails => dynamicsLaw_cannot_entail_unrestricted holds p f (fun d' h sig' => entails d' sig' h)\n"
            "  have hCone := CausalConeDownstream.causal_cone_metaethical_firewall p f SeamLaw holds\n"
            "  have hPerf := PerformativeRecognition.performative_recognition_metaethical_firewall\n"
            "    p f SeamLaw holds sig outside\n"
            "  exact ⟨hMaster, hCone.1, hPerf.2.2.2.2.1, hPerf.2.2.1,\n"
            "    ⟨hCone.2.1.1, hCone.2.1.2, hPerf.2.2.2.2.2.2.2.2.1, hPerf.2.2.2.2.2.2.2.2.2.1⟩⟩"
        )
        replacement = "  sorry"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)

        # Default (non--O) run must catch sorry at scan time before invoking Lean.
        rc_scan, out_scan, _ = run_tampered_source(mutated, optimize=False)
        self.assertNotEqual(rc_scan, 0, f"Pre-compile scanner failed to reject sorry:\n{out_scan}")
        self.assertIn("Proof escape in source", out_scan)

        # Exercise the independent kernel check with the constant behind Lean's placeholder.
        audit_fixture = "  exact sorryAx _ true"
        audit_source = self.base_text.replace(target, audit_fixture, 1)
        rc_audit, out_audit, parsed = run_tampered_source(audit_source, optimize=True)
        if parsed is None:
            self.fail(f"Expected JSON report from scratch_build.py -O:\n{out_audit}")
        self.assertEqual(rc_audit, 1, f"Expected failure on an unclean audited build:\n{out_audit}")
        unclean = parsed.get("unclean")
        self.assertIsInstance(unclean, list, f"Expected list for unclean:\n{out_audit}")
        self.assertIn(MOD_NAME, unclean, f"Injected sorry not flagged in unclean:\n{out_audit}")
        with_axioms = parsed.get("audits", {}).get(MOD_NAME, {}).get("with_axioms", {})
        decl = f"{MOD_NAME}.seamLoop_metaethical_firewall"
        decl_axioms = with_axioms.get(decl)
        self.assertIsInstance(
            decl_axioms, list, f"Expected list of axioms for {decl}:\n{out_audit}"
        )
        self.assertIn("sorryAx", decl_axioms, f"Injected sorry did not flag sorryAx on {decl}:\n{out_audit}")


if __name__ == "__main__":
    unittest.main()
