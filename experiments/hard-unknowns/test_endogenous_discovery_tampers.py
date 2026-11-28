#!/usr/bin/env python3
"""Negative semantic tamper suite for Becoming.EndogenousDetectionRace Part C.

AI-written (t4-endogenous-disc, Track 4, 25 November 2026). `-O`-safe (`unittest` assertions only,
zero bare `assert` statements). Verifies:
- Clean baseline compilation of `Becoming.EndogenousDetectionRace` AND downstream `Becoming.SeamLoop`
  with `0` axioms and `unclean == []`;
- Non-vacuity of comparator `LawfulEq` (weakening to reflexivity breaks `watch_quiet_iff_fits`, and
  `fun _ _ => true` misses the `wEndo` `t = 2` alarm), zero-slack race boundaries (`wThinStrain`
  from `12` vs `13`), universal healthy-twin projection (`S, L, D, t`), universal joint-survival
  remedy impossibility (mutating `remedyStep` `.left` keeps both individual rescues valid and breaks
  inside the universal non-existence proof), capture-gate lockout, and multi-site locality at
  `t > 3` and `s > 1`;
- Proof-escape detection for both `sorry` (`Proof escape in source` scanner + `-O` `sorryAx` audit)
  and `propext` (`-O` axiom audit).
"""

from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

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
    / "EndogenousDetectionRace.lean"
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
MOD_NAME = "Becoming.EndogenousDetectionRace"
SEAM_MOD = "Becoming.SeamLoop"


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
    mutated_text: str,
    *,
    targets: tuple[str, ...] = (MOD_NAME,),
    optimize: bool = False,
) -> tuple[int, str, dict | None]:
    """Compile a source copy of EndogenousDetectionRace.lean in an isolated temp tree."""
    with tempfile.TemporaryDirectory(prefix="endogenous_disc_tamper_") as tmp:
        tree = Path(tmp)
        mod_path = tree / "Becoming" / "EndogenousDetectionRace.lean"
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
        cmd.extend([str(SCRATCH_BUILD), str(tree), *targets])
        proc = subprocess.run(
            cmd,
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
        )
        parsed = _parse_scratch_json(proc.stdout)
        return proc.returncode, proc.stdout + "\n" + proc.stderr, parsed


class TestEndogenousDiscoveryTampers(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not CLEAN_SRC.is_file():
            raise AssertionError(f"Missing Lean source: {CLEAN_SRC}")
        if not SCRATCH_BUILD.is_file():
            raise AssertionError(f"Missing scratch_build.py: {SCRATCH_BUILD}")
        cls.base_text = CLEAN_SRC.read_text(encoding="utf-8")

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
            f"{label} failed unexpectedly outside {MOD_NAME}:\n{out}",
        )
        # Strip JSON tail and file:line:col location prefixes so line numbers cannot match expression strings.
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
                f"{label} failed on syntax/identifier error ({bad!r}) instead of semantic/type error:\n{diag_clean}",
            )
        semantic_kinds = ("Type mismatch", "Application type mismatch", "Tactic `rfl` failed")
        self.assertTrue(
            any(k in diag_clean for k in semantic_kinds),
            f"{label} missing semantic error kind {semantic_kinds!r} in:\n{diag_clean}",
        )
        self.assertTrue(
            any(s in diag_clean for s in expected_substrings),
            f"{label} did not fail with any expected expression {expected_substrings!r} in:\n{diag_clean}",
        )

    def test_0_clean_baseline_and_seam_loop_zero_axioms(self) -> None:
        """Unmodified EndogenousDetectionRace and downstream SeamLoop compile with zero axioms."""
        rc, out, parsed = run_tampered_source(
            self.base_text, targets=(MOD_NAME, SEAM_MOD), optimize=False
        )
        self.assertEqual(rc, 0, f"Clean baseline failed to compile:\n{out}")
        self.assertIsNotNone(parsed, f"Clean baseline did not emit JSON report:\n{out}")
        self.assertEqual(parsed.get("unclean"), [], f"Clean baseline had unclean steps:\n{out}")
        for mod in (MOD_NAME, SEAM_MOD):
            with_axioms = parsed.get("audits", {}).get(mod, {}).get("with_axioms")
            self.assertEqual(with_axioms, {}, f"Clean baseline reported axioms in {mod}:\n{out}")

    def test_0b_positive_universal_projections(self) -> None:
        """Universal twin, multi-site, remedy impossibility, and concrete always-true `sameO` control hold with 0 axioms."""
        target = "end PartC\n\nend EndogenousDetectionRace"
        replacement = (
            "theorem verify_multi_site_positive_universal (t s : Nat) :\n"
            "    (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).1 (s + 1) = 14 :=\n"
            "  (multi_site_local.2.2.2.2.2.1 t s).2\n\n"
            "theorem verify_twin_positive_universal {S : Type} (L : UnguidedLoop S Nat EmergenceAct)\n"
            "    (D : S → Bool) (t : Nat) :\n"
            "    D (loopOrbit (upstreamOfStrain wEndo) L 14 t).2 =\n"
            "      D (loopOrbit (healthyTwin wEndo) L (14, 14) t).2 :=\n"
            "  healthy_twin_same_course.1 S L D t\n\n"
            "theorem verify_remedy_positive_universal {S : Type} (L : UnguidedLoop S Nat TriAct) :\n"
            "    ¬ ((∀ t, 2 ≤ (loopOrbit (remedyWorld true) L 4 t).1) ∧\n"
            "       (∀ t, 2 ≤ (loopOrbit (remedyWorld false) L 4 t).1)) :=\n"
            "  remedy_not_identified.2.2.2.2.2.2.2.2 S L\n\n"
            "theorem verify_always_true_sameO_alarm_false :\n"
            "    (loopOrbit (upstreamOfStrain wEndo)\n"
            "      (watch alwaysExtract id sameEmergenceAct (fun _ _ => true) id) 14 2).2.alarm = false :=\n"
            "  rfl\n\n"
            "end PartC\n\nend EndogenousDetectionRace"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated, optimize=False)
        self.assertEqual(rc, 0, f"Positive universal projection test failed:\n{out}")
        self.assertIsNotNone(parsed, f"Missing JSON report:\n{out}")
        self.assertEqual(parsed.get("unclean"), [], f"Unclean steps in positive projections:\n{out}")
        with_axioms = parsed.get("audits", {}).get(MOD_NAME, {}).get("with_axioms")
        self.assertEqual(with_axioms, {}, f"Unexpected axioms in positive projections:\n{out}")

    def test_tamper_1_weaken_lawful_sameO_in_watch_quiet_iff_fits(self) -> None:
        """Weakening `LawfulEq sameO` to mere reflexivity breaks `watch_quiet_iff_fits`."""
        target = "theorem watch_quiet_iff_fits (hK : LawfulEq sameK) (hO : LawfulEq sameO) (T : Nat) :"
        replacement = "theorem watch_quiet_iff_fits (hK : LawfulEq sameK) (hO : ∀ o, sameO o o = true) (T : Nat) :"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Weakening LawfulEq sameO to reflexivity in watch_quiet_iff_fits",
            ("watch_quiet_iff_fits", "LawfulEq sameO", "sameO o o = true"),
        )

    def test_tamper_1b_reflexive_always_true_sameO_misses_alarm(self) -> None:
        """Concrete counterexample: reflexive `fun _ _ => true` misses `wEndo` contradiction at `t = 2`."""
        target = "end PartC\n\nend EndogenousDetectionRace"
        replacement = (
            "theorem tamper_always_true_sameO_misses :\n"
            "    (loopOrbit (upstreamOfStrain wEndo)\n"
            "      (watch alwaysExtract id sameEmergenceAct (fun _ _ => true) id) 14 2).2.alarm = true :=\n"
            "  rfl\n\n"
            "end PartC\n\nend EndogenousDetectionRace"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Concrete reflexive always-true sameO failing to alarm at t = 2",
            ("fun x x_1 => true", "sameEmergenceAct"),
        )

    def test_tamper_2_claim_early_alarm_in_watch_thin_in_time(self) -> None:
        """R1 zero-slack boundary: claiming alarm already fires at `t = 2` on `wThinStrain` (12) fails."""
        target = "    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 2).2.alarm = false ∧"
        replacement = "    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 12 2).2.alarm = true ∧"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Claiming alarm at t = 2 in watch_thin_in_time",
            ("false = true", "strainWatch"),
        )

    def test_tamper_3_claim_safe_stock_in_watch_thin_too_late(self) -> None:
        """R2 one-step-late boundary: claiming stock stays 6 at `t = 4` on `wThinStrain` (13) fails."""
        target = "    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 13 4).1 = 4 ∧"
        replacement = "    (loopOrbit (upstreamOfStrain wThinStrain) strainWatch 13 4).1 = 6 ∧"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Claiming stock = 6 at t = 4 in watch_thin_too_late",
            ("4 = 6", "wThinStrain"),
        )

    def test_tamper_4_healthy_twin_universal_projection_tamper(self) -> None:
        """R4 healthy-twin wall: falsifying the universal `(S, L, D, t)` equality or physical invariant fails."""
        target = (
            "    (∀ (S : Type) (L : UnguidedLoop S Nat EmergenceAct) (D : S → Bool) (t : Nat),\n"
            "      D (loopOrbit (upstreamOfStrain wEndo) L 14 t).2 =\n"
            "        D (loopOrbit (healthyTwin wEndo) L (14, 14) t).2) ∧"
        )
        replacement = (
            "    (∀ (S : Type) (L : UnguidedLoop S Nat EmergenceAct) (D : S → Bool) (t : Nat),\n"
            "      D (loopOrbit (upstreamOfStrain wEndo) L 14 t).2 =\n"
            "        !(D (loopOrbit (healthyTwin wEndo) L (14, 14) t).2)) ∧"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Flipping universal detector equality in healthy_twin_same_course",
            ("!D", "healthyTwin"),
        )

    def test_tamper_4b_healthy_twin_arbitrary_controller_projection(self) -> None:
        """Typed projection of `healthy_twin_same_course.1` on an arbitrary `(L, D, t)` fails if flipped."""
        target = "end PartC\n\nend EndogenousDetectionRace"
        replacement = (
            "theorem tamper_twin_clock_separates :\n"
            "    (fun t : Nat => Nat.ble 3 t) (loopOrbit (upstreamOfStrain wEndo) (clockLoop 1) 14 5).2 =\n"
            "      !((fun t : Nat => Nat.ble 3 t) (loopOrbit (healthyTwin wEndo) (clockLoop 1) (14, 14) 5).2) :=\n"
            "  healthy_twin_same_course.1 Nat (clockLoop 1) (fun t => Nat.ble 3 t) 5\n\n"
            "end PartC\n\nend EndogenousDetectionRace"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Flipping typed projection of healthy_twin_same_course.1 on clockLoop",
            ("Nat.ble 3 t", "healthyTwin"),
        )

    def test_tamper_5_remedy_underdetermination_universal_proof_exercised(self) -> None:
        """R6 joint-survival wall: making `.left` safe in both worlds keeps both individual rescues and fails inside the universal proof."""
        target = "    | .left => cond goodLeft x 0"
        replacement = "    | .left => x"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Making .left preserve stock in both worlds inside remedyStep",
            ("remedyStep false", "TriAct.left"),
        )

    def test_tamper_6_claim_locked_watch_saves_stock(self) -> None:
        """R8 capture-gate join: claiming locked `gatedOrbit` holds stock 6 at `t = 4` fails."""
        target = "    (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 4).1 = 3 ∧"
        replacement = "    (gatedOrbit wThinStrain strainWatch (fun t => Nat.blt t 3) 12 4).1 = 6 ∧"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Claiming locked gatedOrbit holds stock 6 at t = 4 in capture_locks_registration",
            ("3 = 6", "gatedOrbit"),
        )

    def test_tamper_7_multi_site_local_inductive_stock_and_site_tamper(self) -> None:
        """R9 multi-site locality: falsifying site-0 post-flag stock at `3 ≤ t` fails inductive preservation."""
        target = "      (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).1 0 = 10) ∧"
        replacement = "      (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) t).1 0 = 14) ∧"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Claiming site 0 holds stock 14 for 3 ≤ t in multi_site_local",
            ("multiSiteWatch", "loopOrbit"),
        )

    def test_tamper_7b_multi_site_projection_past_t3_and_s1(self) -> None:
        """Typed projection of `multi_site_local` at `t = 5, s = 2` (s + 1 = 3 > 1) fails if claiming collapse."""
        target = "end PartC\n\nend EndogenousDetectionRace"
        replacement = (
            "theorem tamper_site3_step5_drains :\n"
            "    (loopOrbit (multiSiteWorld siteWorldFn) multiSiteWatch (fun _ => 14) 5).1 3 = 10 :=\n"
            "  (multi_site_local.2.2.2.2.2.1 5 2).2\n\n"
            "end PartC\n\nend EndogenousDetectionRace"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)
        rc, out, parsed = run_tampered_source(mutated)
        self._assert_lean_compile_failed(
            rc,
            out,
            parsed,
            "Projecting multi_site_local at t = 5, s = 2 with wrong stock 10",
            ("multiSiteWatch", "14 = 10", "= 14", "= 10"),
        )

    def test_tamper_8_inject_sorry_caught_by_scanner_and_audit(self) -> None:
        """Injecting `sorry` into `watch_registration_metaethical_firewall` is caught by scanner and `-O` audit."""
        target = (
            "  have hHolds : WatchRegisteredViable 12 :=\n"
            "    ⟨watch_thin_in_time.2.2.2.2.1, watch_thin_in_time.2.2.2.2.2.2.2.2.1⟩\n"
            "  have hFire := CausalConeDownstream.causal_cone_metaethical_firewall p f WatchRegisteredViable hHolds\n"
            "  exact ⟨hHolds, hFire.1, hFire.2.1, hFire.2.2⟩"
        )
        replacement = "  sorry"
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)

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
        decl = f"{MOD_NAME}.watch_registration_metaethical_firewall"
        decl_axioms = with_axioms.get(decl)
        self.assertIsInstance(
            decl_axioms, list, f"Expected list of axioms for {decl}:\n{out_audit}"
        )
        self.assertIn(
            "sorryAx", decl_axioms, f"Injected sorry did not flag sorryAx on {decl}:\n{out_audit}"
        )

    def test_tamper_9_inject_propext_caught_by_axiom_audit(self) -> None:
        """Injecting a `propext`-using theorem is caught by the `-O` axiom audit."""
        target = "end PartC\n\nend EndogenousDetectionRace"
        replacement = (
            "theorem tamper_propext_escape (P Q : Prop) (h : P ↔ Q) : P = Q := propext h\n\n"
            "end PartC\n\nend EndogenousDetectionRace"
        )
        self.assertIn(target, self.base_text)
        mutated = self.base_text.replace(target, replacement, 1)

        rc_audit, out_audit, parsed = run_tampered_source(mutated, optimize=True)
        if parsed is None:
            self.fail(f"Expected JSON report from scratch_build.py -O:\n{out_audit}")
        self.assertEqual(rc_audit, 0, f"Expected audit JSON report on propext under -O:\n{out_audit}")
        with_axioms = parsed.get("audits", {}).get(MOD_NAME, {}).get("with_axioms", {})
        decl = f"{MOD_NAME}.tamper_propext_escape"
        decl_axioms = with_axioms.get(decl)
        self.assertIsInstance(
            decl_axioms, list, f"Expected list of axioms for {decl}:\n{out_audit}"
        )
        self.assertIn(
            "propext", decl_axioms, f"Injected propext did not flag propext on {decl}:\n{out_audit}"
        )


if __name__ == "__main__":
    unittest.main()
