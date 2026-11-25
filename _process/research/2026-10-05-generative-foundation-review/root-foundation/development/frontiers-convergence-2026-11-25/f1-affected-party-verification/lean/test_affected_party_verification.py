#!/usr/bin/env python3
"""Negative semantic tamper suite for Becoming.AffectedPartyVerification.

AI-written (M5, branch `fc-m5-frontier1`, 25 November 2026). `-O`-safe (`unittest` assertions
only, zero bare `assert` statements). Verifies:
- Clean baseline compilation of `Becoming.AffectedPartyVerification` under both `-B` and `-B -O`
  with `0` axioms (`with_axioms == {}`) and `unclean == []`;
- Static hygiene: zero `MARKET_WORDS`, zero `import Std`/`Lean`/`Mathlib`, zero forbidden Lean
  constructs (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`,
  `debug.skipKernelTC`, `private`, `lemma`, `class`, unnamed `instance`), zero local path leaks;
- Negative semantic tampers:
  1. Relaxing `readyStep cfg < cfg.tCaptureLock` to `≤` breaks `affected_party_wins_pre_capture_race`;
  2. Claiming `periodicAuditLoop` holds `xCrit ≤ stock` when `tCaptureLock ≤ P` fails;
  3. Dropping truth witness (`VaryingObs` only) and claiming simultaneous `0` intact FAs and drift
     detection fails;
  4. Claiming silenced reporter (`silenceTruthPort`) triggers `alarm = true` fails;
  5. Injecting `sorry` and `propext` is caught by pre-compile scanner and `-O` axiom audit.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_SRC = HERE / "Becoming" / "AffectedPartyVerification.lean.txt"


def _find_repo_root(start: Path) -> Path:
    cur = start
    for _ in range(12):
        candidate = (
            cur
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / "becoming"
            / "scratch_build.py"
        )
        if candidate.is_file():
            return cur
        if cur.parent == cur:
            break
        cur = cur.parent
    raise FileNotFoundError("Could not locate repository root containing scratch_build.py")


REPO_ROOT = _find_repo_root(HERE)
BECOMING_DIR = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "becoming"
)
SCRATCH_BUILD = BECOMING_DIR / "scratch_build.py"
MOD_NAME = "Becoming.AffectedPartyVerification"


def _parse_scratch_json(stdout: str) -> dict | None:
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


def run_module_source(mutated_text: str, *, optimize: bool = False) -> tuple[int, str, dict | None]:
    """Compile a source copy of AffectedPartyVerification in an isolated temp TREE cleaned in finally."""
    tmp = Path(tempfile.mkdtemp(prefix="fc_m5_lean_"))
    try:
        mod_path = tmp / "Becoming" / "AffectedPartyVerification.lean"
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
        cmd.extend([str(SCRATCH_BUILD), str(tmp), MOD_NAME])
        proc = subprocess.run(
            cmd,
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=240,
        )
        parsed = _parse_scratch_json(proc.stdout)
        return proc.returncode, proc.stdout + "\n" + proc.stderr, parsed
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


class TestAffectedPartyVerification(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not LEAN_SRC.is_file():
            raise FileNotFoundError(f"Missing Lean prototype: {LEAN_SRC}")
        if not SCRATCH_BUILD.is_file():
            raise FileNotFoundError(f"Missing scratch_build.py: {SCRATCH_BUILD}")
        cls.base_text = LEAN_SRC.read_text(encoding="utf-8")

    def _assert_lean_compile_failed(
        self,
        rc: int,
        out: str,
        parsed: dict | None,
        label: str,
        expected_substrings: tuple[str, ...],
    ) -> None:
        self.assertNotEqual(rc, 0, f"{label} unexpectedly passed:\n{out}")
        self.assertIsNotNone(parsed, f"{label} did not emit JSON failure report:\n{out}")
        self.assertIn(
            parsed.get("failed"),
            (MOD_NAME, f"{MOD_NAME}.PreludeOnly"),
            f"{label} failed outside {MOD_NAME}:\n{out}",
        )
        diag_part = re.sub(r'\{\s*"tree":[\s\S]*?\n\}\s*', "", out)
        diag_clean = re.sub(r"^[^\n:]+:\d+:\d+:\s*", "", diag_part, flags=re.M)
        diag_low = diag_clean.lower()
        for bad in (
            "unknown identifier",
            "unknownidentifier",
            "unexpected token",
            "expected command",
            "unexpected end of input",
        ):
            self.assertNotIn(
                bad,
                diag_low,
                f"{label} failed on syntax/identifier error ({bad!r}) instead of semantic error:\n{diag_clean}",
            )
        semantic_kinds = (
            "Type mismatch",
            "Application type mismatch",
            "Tactic `rfl` failed",
            "Tactic `decide` failed",
            "unsolved goals",
        )
        self.assertTrue(
            any(k in diag_clean for k in semantic_kinds),
            f"{label} missing semantic error kind in:\n{diag_clean}",
        )
        self.assertTrue(
            any(s in diag_clean for s in expected_substrings),
            f"{label} missing expected tokens {expected_substrings!r} in:\n{diag_clean}",
        )

    def test_0_clean_baseline_zero_axioms_and_optimize(self) -> None:
        """Unmodified AffectedPartyVerification compiles under -B and -B -O with 0 axioms."""
        for opt in (False, True):
            rc, out, parsed = run_module_source(self.base_text, optimize=opt)
            self.assertEqual(rc, 0, f"Baseline failed (optimize={opt}):\n{out}")
            self.assertIsNotNone(parsed, f"Missing JSON report (optimize={opt}):\n{out}")
            self.assertEqual(parsed.get("unclean"), [], f"Unclean steps (optimize={opt}):\n{out}")
            audit = parsed.get("audits", {}).get(MOD_NAME, {})
            self.assertGreaterEqual(audit.get("theorems", 0), 15)
            self.assertGreaterEqual(audit.get("declarations", 0), 25)
            self.assertEqual(audit.get("with_axioms"), {}, f"Non-empty axioms (optimize={opt}):\n{out}")

    def test_0b_static_hygiene_and_market_words(self) -> None:
        """Verify PreludeOnly import discipline, zero MARKET_WORDS, zero forbidden tokens/paths."""
        if str(BECOMING_DIR) not in sys.path:
            sys.path.insert(0, str(BECOMING_DIR))
        import check_becoming as cb  # noqa: E402

        imports = [ln.strip() for ln in self.base_text.splitlines() if ln.strip().startswith("import ")]
        self.assertEqual(imports, ["import Becoming.EndogenousDetectionRace"])

        scan = cb.scanned(self.base_text.encode("utf-8"))
        self.assertEqual(scan["private"], [])
        self.assertEqual(scan["unnamed_instances"], [])
        for item in scan["declarations"]:
            words = set(cb.name_words(item["name"]))
            bad_words = sorted(words & cb.MARKET_WORDS)
            self.assertEqual(bad_words, [], f"Market word in declaration {item['name']}: {bad_words}")

        code = cb.audit_support.code_only(self.base_text)
        self.assertIsNone(re.search(r"\b(?:lemma|class)\b", code), "Forbidden lemma/class keyword in code")
        self.assertIsNone(
            re.search(r"\b(?:propext|Classical\.choice|Quot\.sound)\b", code),
            "Forbidden axiom reference in code",
        )
        path_leak_pattern = "|".join(
            [
                "/" + "Users/",
                "/" + "home/",
                "/" + "Volumes/",
                "/" + "private/tmp",
                "/" + "var/folders/",
                "file:" + "///",
            ]
        )
        self.assertIsNone(
            re.search(path_leak_pattern, self.base_text),
            "Absolute local path leak in Lean source",
        )

    def test_tamper_1_relax_ready_lt_to_le_breaks_race(self) -> None:
        """Relaxing `readyStep cfg < cfg.tCaptureLock` to `≤` breaks `affected_party_wins_pre_capture_race`."""
        target = "    (hReadyLtLock : readyStep cfg < cfg.tCaptureLock)"
        replacement = "    (hReadyLtLock : readyStep cfg ≤ cfg.tCaptureLock)"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_module_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Relaxing readyStep < tCaptureLock to ≤",
            ("readyStep cfg <", "readyStep cfg ≤", "hReadyLtLock"),
        )

    def test_tamper_2_periodic_audit_saves_stock_when_locked_fails(self) -> None:
        """Claiming `periodicAuditLoop` saves stock (`xCrit ≤ stock`) when `tCaptureLock ≤ P` fails."""
        target = (
            "      (preventiveGatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault) 3 12 cfg.tBreach).stock <\n"
            "        wThinStrain.xCrit ∧"
        )
        replacement = (
            "      wThinStrain.xCrit ≤\n"
            "        (preventiveGatedOrbit wThinStrain (periodicAuditLoop cfg.auditPeriod oracleFault) 3 12 cfg.tBreach).stock ∧"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_module_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Claiming periodicAuditLoop keeps xCrit ≤ stock when locked out",
            ("wThinStrain.xCrit ≤", "periodicAuditLoop", "Type mismatch"),
        )

    def test_tamper_3_obs_only_simultaneous_zero_fa_and_drift_detection_fails(self) -> None:
        """Claiming `VaryingObs` detector simultaneously avoids intact FA and detects drift fails."""
        target = "end AffectedPartyVerification\n\nend Becoming"
        replacement = (
            "theorem tamper_obs_only_both_sound_and_detects\n"
            "    {K S' Act : Type} (k₀ : K)\n"
            "    (L_base : UnguidedLoop Unit (VaryingObs K) Act)\n"
            "    (L' : UnguidedLoop S' (VaryingObs K) Act)\n"
            "    (D : S' → Bool)\n"
            "    (hRep : Reproduces (intactVaryingTaskLaw k₀ (fun n => Nat.beq n 1)) 0 L' L_base) :\n"
            "    D (loopOrbit (intactVaryingTaskLaw (Act := Act) k₀ (fun n => Nat.beq n 1)) L' 0 2).2 = false ∧\n"
            "    D (loopOrbit (silentSlotDriftLaw (Act := Act) k₀ (fun n => Nat.beq n 1)) L' 0 2).2 = true := by\n"
            "  have h := obs_only_varying_task_vs_drift_dichotomy k₀ L_base L' D hRep\n"
            "  exact h\n\n"
            "end AffectedPartyVerification\n\nend Becoming"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_module_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "VaryingObs-only simultaneous 0 FA and drift detection",
            ("obs_only_varying_task_vs_drift_dichotomy", "Type mismatch"),
        )

    def test_tamper_4_silenced_reporter_still_detects_drift_fails(self) -> None:
        """Claiming silenced reporter (`silenceTruthPort`) triggers `alarm = true` fails."""
        target = (
            "    (∀ t, (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.alarm = false ∧\n"
            "      (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.flagged () = false) ∧"
        )
        replacement = (
            "    (∀ t, (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.alarm = true ∧\n"
            "      (truthCoupledOrbit wThinStrain truthStrainWatch silencedStream 3 12 t).learner.flagged () = false) ∧"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_module_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Claiming silenced reporter alarms",
            ("false", "true", "Type mismatch"),
        )

    def test_tamper_5_sorry_and_propext_caught(self) -> None:
        """Injecting `sorry` is caught by scanner and `-O` `sorryAx`; `propext` is caught by `-O` audit."""
        target = "  exact ⟨rfl, rfl⟩"
        self.assertIn(target, self.base_text)
        mutated_sorry = self.base_text.replace(target, "  sorry", 1)

        rc_scan, out_scan, _ = run_module_source(mutated_sorry, optimize=False)
        self.assertNotEqual(rc_scan, 0, f"Pre-compile scanner failed to reject sorry:\n{out_scan}")
        self.assertIn("Proof escape in source", out_scan)

        rc_audit, out_audit, parsed_audit = run_module_source(mutated_sorry, optimize=True)
        self.assertEqual(rc_audit, 0, f"Expected JSON report under -O:\n{out_audit}")
        self.assertIsNotNone(parsed_audit)
        self.assertIn(MOD_NAME, parsed_audit.get("unclean", []))
        decl_sorry = f"{MOD_NAME}.watch_first_return_false_alarms_on_varying_task"
        axioms_sorry = parsed_audit.get("audits", {}).get(MOD_NAME, {}).get("with_axioms", {}).get(decl_sorry)
        self.assertIsInstance(axioms_sorry, list)
        self.assertIn("sorryAx", axioms_sorry)

        end_marker = "end AffectedPartyVerification\n\nend Becoming"
        mutated_propext = self.base_text.replace(
            end_marker,
            "theorem tamper_propext_escape (P Q : Prop) (h : P ↔ Q) : P = Q := propext h\n\n" + end_marker,
            1,
        )
        rc_px, out_px, parsed_px = run_module_source(mutated_propext, optimize=True)
        self.assertEqual(rc_px, 0, f"Expected JSON report for propext under -O:\n{out_px}")
        self.assertIsNotNone(parsed_px)
        decl_px = f"{MOD_NAME}.tamper_propext_escape"
        axioms_px = parsed_px.get("audits", {}).get(MOD_NAME, {}).get("with_axioms", {}).get(decl_px)
        self.assertIsInstance(axioms_px, list)
        self.assertIn("propext", axioms_px)


    def test_tamper_6_healthy_site_nonzero_verify_count_fails(self) -> None:
        """Claiming healthy site `s + 1` has `verifyCount (s + 1) = 3` (or `periodicMultiSiteLoop` has `0`) fails."""
        target = (
            "      (gatedMultiSiteOrbit siteWorldFn multiSiteWatch watchSiteQueryDelta (fun _ => true) (fun _ => 14) t).verifyCount (s + 1) = 0 ∧"
        )
        replacement = (
            "      (gatedMultiSiteOrbit siteWorldFn multiSiteWatch watchSiteQueryDelta (fun _ => true) (fun _ => 14) t).verifyCount (s + 1) = 3 ∧"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_module_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Claiming healthy site has verifyCount = 3",
            ("verifyCount", "Type mismatch"),
        )

    def test_tamper_7_slow_fallback_lt_to_le_breaks_timing_window(self) -> None:
        """Relaxing `readyStep cfg < cfg.tCaptureLock` to `≤` breaks `multi_reporter_fallback_timing_window`."""
        target = (
            "    (hDelayPos : 1 ≤ cfg.tVerify + cfg.tAct) (hReadyLtLock : readyStep cfg < cfg.tCaptureLock)"
        )
        replacement = (
            "    (hDelayPos : 1 ≤ cfg.tVerify + cfg.tAct) (hReadyLtLock : readyStep cfg ≤ cfg.tCaptureLock)"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_module_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Relaxing fallback readyStep < tCaptureLock to ≤",
            ("readyStep cfg", "hReadyLtLock", "Type mismatch"),
        )


if __name__ == "__main__":
    unittest.main()
