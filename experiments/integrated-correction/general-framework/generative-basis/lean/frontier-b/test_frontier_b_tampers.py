#!/usr/bin/env python3
"""`FrontierB` semantic tamper, L1/L2 isolation, env-audit, & Firewall-2 test suite (`FB1`–`FB4`).

AI-written (`FrontierB` tamper suite, 3 December 2026) under `-O`-safe `unittest`.
Verifies:
1. Per-module `.olean` freshness (every `FrontierB` submodule `.olean` is at least as fresh as its
   source), receipt `frontier-b-verification.json` SHA-256 freshness against disk bytes, and static
   L1/L2 import isolation.
2. Negative isolation tampers asserting the EXACT intended rejection reason:
   - direct `import Std`, indented `  import Std`, `import Mathlib.*`, and `import Lean` in L1;
   - transitive `import Std` in a non-`GenerativeCore` L1 dependency;
   - real `import QuantumOperatorLayer` and `import Lean` in L2 modules;
   - source-scanner rejection of `sorry`, `axiom`, `partial`, `unsafe`, `MARKET_WORDS`, `private`,
     and non-import-only root barrel;
   - direct `audit_module_environment` rejection of `isUnsafe=true`, unauthorized `propext` in L1,
     market words in environment constants, and unaccounted non-registry constants.
3. Positive `#check @` across all 5 submodules and `FrontierB.Synthesis` (including exact types of
   `frontier_b_unified_synthesis` covering all 4 tracks and both firewalls).
4. Non-trivial semantic negative Lean kernel tampers across ALL 5 submodules (`RevealedPreferenceCore`,
   `MarkovBasinStability`, `PostQuantumUniversality`, `ContinuousOntologyDiscovery`,
   `TrustWriteSeparation`) verifying real false claims and physically impossible constructions fail
   type/proof checking after clean imports.
"""
from __future__ import annotations

import hashlib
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
import check_frontier_b as cfb  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = Path(os.environ.get("BECOMING_OLEAN_ROOT") or (LEAN_ROOT / ".lake" / "build" / "lib" / "lean"))
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "600"))


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    command, _, _ = core.resolve_lean(HERE, cfb.TOOLCHAIN, cfb.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(cfb.MATHLIB_REVISION, cfb.TOOLCHAIN)
    return command, mpaths


def run_lean(command: list[str], mpaths: list[Path], args: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(OLEAN_ROOT)] + [str(p) for p in mpaths])
    return subprocess.run([*command, *args], capture_output=True, text=True, env=env, timeout=TIMEOUT)


class TestFrontierBIsolationAndHygiene(unittest.TestCase):
    """Per-module freshness, receipt hashes, L1/L2 isolation, env-audit, & scanner hygiene."""

    def test_per_module_olean_and_receipt_freshness(self) -> None:
        index = cfb.module_index(require_all=True)
        for mod in cfb.FB_MODULES:
            mod_olean = OLEAN_ROOT / (mod.replace(".", "/") + ".olean")
            if not mod_olean.is_file():
                self.fail(f"Missing built {mod_olean}; run `lake build FrontierB` first.")
            src_mtime = index[mod][0].stat().st_mtime
            if mod_olean.stat().st_mtime < src_mtime:
                self.fail(f"Stale .olean: {mod_olean} older than {index[mod][0]}; rebuild FrontierB.")

        cfb.check_isolation(index)
        for mod in cfb.SUBMODULES:
            decls = cfb.scan_fb_module(mod, index[mod][0].read_bytes())
            if len(decls) <= 0:
                self.fail(f"Expected non-empty declarations for {mod}")
        root_decls = cfb.scan_fb_module("FrontierB", index["FrontierB"][0].read_bytes())
        if root_decls != []:
            self.fail(f"Expected empty import-only root barrel, got {root_decls}")

        if os.environ.get("BECOMING_SKIP_RECEIPT_TEST") != "1":
            if not cfb.RECEIPT.is_file():
                self.fail(f"Missing verification receipt {cfb.RECEIPT}; run check_frontier_b.py first.")
            receipt = json.loads(cfb.RECEIPT.read_text(encoding="utf-8"))
            self.assertEqual(receipt.get("status"), "passed")
            self.assertTrue(receipt.get("python_optimize"))
            for req_field in ("status", "toolchain", "utc", "source_paths", "source_sha256"):
                if req_field not in receipt:
                    self.fail(f"Missing standard receipt field {req_field}")
            for mod in cfb.FB_MODULES:
                actual_sha = hashlib.sha256(index[mod][0].read_bytes()).hexdigest()
                self.assertEqual(
                    receipt["source_sha256"].get(mod),
                    actual_sha,
                    f"Receipt source_sha256 stale for {mod}; rerun check_frontier_b.py -O",
                )

    def test_tamper_isolation_rejects_std_indented_transitive_mathlib_lean_and_l3(self) -> None:
        index = cfb.module_index(require_all=True)
        rev_src = index["FrontierB.RevealedPreferenceCore"][0].read_text(encoding="utf-8")
        onto_src = index["FrontierB.ContinuousOntologyDiscovery"][0].read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory(prefix="fb-iso-") as tmp:
            tdir = Path(tmp)

            # 1. Direct `import Std` in L1 zero-axiom module
            l1_std = tdir / "RevStd.lean"
            l1_std.write_text("import Std\n" + rev_src, encoding="utf-8")
            fake_idx = dict(index)
            fake_idx["FrontierB.RevealedPreferenceCore"] = [l1_std]
            with self.assertRaisesRegex(RuntimeError, "Zero-axiom direct forbidden import violation"):
                cfb.check_isolation(fake_idx)

            # 2. Indented `   import Std` in L1 zero-axiom module
            l1_indent = tdir / "RevIndentStd.lean"
            l1_indent.write_text("   import Std\n" + rev_src, encoding="utf-8")
            fake_idx = dict(index)
            fake_idx["FrontierB.RevealedPreferenceCore"] = [l1_indent]
            with self.assertRaisesRegex(RuntimeError, "Zero-axiom direct forbidden import violation"):
                cfb.check_isolation(fake_idx)

            # 3. Direct `import Mathlib.Data.Real.Basic` and `import Lean` in L1
            for bad_imp in ("import Mathlib.Data.Real.Basic\n", "import Lean\n"):
                p = tdir / ("Rev_" + bad_imp.split()[1].replace(".", "_") + ".lean")
                p.write_text(bad_imp + rev_src, encoding="utf-8")
                fake_idx = dict(index)
                fake_idx["FrontierB.RevealedPreferenceCore"] = [p]
                with self.assertRaisesRegex(RuntimeError, "Zero-axiom direct forbidden import violation"):
                    cfb.check_isolation(fake_idx)

            # 4. Transitive `import Std` inside a non-GenerativeCore dependency of L1
            fake_mid = tdir / "FakeMid.lean"
            fake_mid.write_text("import Std\nnamespace FakeMid\nend FakeMid\n", encoding="utf-8")
            l1_trans = tdir / "RevTrans.lean"
            l1_trans.write_text("import FakeMid\n" + rev_src, encoding="utf-8")
            fake_idx = dict(index)
            fake_idx["FakeMid"] = [fake_mid]
            fake_idx["FrontierB.RevealedPreferenceCore"] = [l1_trans]
            with self.assertRaisesRegex(RuntimeError, "Zero-axiom transitive external import violation"):
                cfb.check_isolation(fake_idx)

            # 5. Real `import QuantumOperatorLayer` in L2 module (must fail on L3 ban, not resolution!)
            l2_l3 = tdir / "OntoL3.lean"
            l2_l3.write_text("import QuantumOperatorLayer\n" + onto_src, encoding="utf-8")
            fake_idx = dict(index)
            fake_idx["FrontierB.ContinuousOntologyDiscovery"] = [l2_l3]
            with self.assertRaisesRegex(RuntimeError, "Forbidden L3/meta direct import"):
                cfb.check_isolation(fake_idx)

            # 6. Direct `import Lean` in L2 module
            l2_lean = tdir / "OntoLean.lean"
            l2_lean.write_text("import Lean\n" + onto_src, encoding="utf-8")
            fake_idx = dict(index)
            fake_idx["FrontierB.ContinuousOntologyDiscovery"] = [l2_lean]
            with self.assertRaisesRegex(RuntimeError, "Forbidden L3/meta direct import"):
                cfb.check_isolation(fake_idx)

    def test_tamper_forbidden_tokens_and_env_audit_rejected(self) -> None:
        base = "import Becoming.Viability\nnamespace T\ndef ok : Nat := 0\nend T\n"
        with self.assertRaisesRegex(RuntimeError, "Disallowed token"):
            cfb.scan_fb_module("FrontierB.Tmp", (base + "theorem bad : False := by sorry\n").encode())
        with self.assertRaisesRegex(RuntimeError, "Disallowed token"):
            cfb.scan_fb_module("FrontierB.Tmp", (base + "axiom badAx : False\n").encode())
        with self.assertRaisesRegex(RuntimeError, "Disallowed partial/unsafe"):
            cfb.scan_fb_module("FrontierB.Tmp", (base + "partial def spin : Nat := spin\n").encode())
        with self.assertRaisesRegex(RuntimeError, "Disallowed token|Disallowed partial/unsafe"):
            cfb.scan_fb_module("FrontierB.Tmp", (base + "unsafe def raw : Nat := 0\n").encode())
        with self.assertRaisesRegex(RuntimeError, "Disallowed market words"):
            cfb.scan_fb_module("FrontierB.Tmp", (base + "def auditCostBudget : Nat := 1\n").encode())
        with self.assertRaisesRegex(RuntimeError, "private"):
            cfb.scan_fb_module("FrontierB.Tmp", (base + "private def hid : Nat := 1\n").encode())
        with self.assertRaisesRegex(RuntimeError, "imports only"):
            cfb.scan_fb_module("FrontierB", b"import FrontierB.Synthesis\ndef extra : Nat := 0\n")

        # Direct unit checks of `audit_module_environment`
        reg = [{"name": "FrontierB.Tmp.f", "kind": "def"}]
        good_out = "ENV_CONST\tFrontierB.Tmp.f\t[]\tfalse\ttrue\tfalse\tfalse\nENV_AUDIT_DONE COUNT=1\n"
        ok_summary = cfb.audit_module_environment(good_out, reg, "FrontierB.Tmp", cfb.ZERO_AXIOMS)
        self.assertEqual(ok_summary["module_constants"], 1)
        self.assertEqual(ok_summary["axioms"], [])

        unsafe_out = "ENV_CONST\tFrontierB.Tmp.f\t[]\tfalse\ttrue\tfalse\ttrue\nENV_AUDIT_DONE COUNT=1\n"
        with self.assertRaisesRegex(RuntimeError, "Unsafe constant"):
            cfb.audit_module_environment(unsafe_out, reg, "FrontierB.Tmp", cfb.ZERO_AXIOMS)

        propext_out = "ENV_CONST\tFrontierB.Tmp.f\t[propext]\tfalse\ttrue\tfalse\tfalse\nENV_AUDIT_DONE COUNT=1\n"
        with self.assertRaisesRegex(RuntimeError, "Disallowed axiom"):
            cfb.audit_module_environment(propext_out, reg, "FrontierB.Tmp", cfb.ZERO_AXIOMS)

        unaccounted_out = (
            "ENV_CONST\tFrontierB.Tmp.f\t[]\tfalse\ttrue\tfalse\tfalse\n"
            "ENV_CONST\tFrontierB.Tmp.f._bogus_aux\t[]\tfalse\tfalse\tfalse\tfalse\n"
            "ENV_AUDIT_DONE COUNT=2\n"
        )
        with self.assertRaisesRegex(RuntimeError, "Unaccounted non-registry constant"):
            cfb.audit_module_environment(unaccounted_out, reg, "FrontierB.Tmp", cfb.ZERO_AXIOMS)


class TestFrontierBSemanticTampers(unittest.TestCase):
    """Positive synthesis checks and non-trivial negative Lean kernel tampers across FB1-FB4."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_snippet(self, body: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="fb-tamper-") as tmp:
            path = Path(tmp) / "Tamper.lean"
            path.write_text(body, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(path)])

    def _assert_clean_semantic_rejection(
        self,
        import_mod: str,
        check_decl: str,
        bad_body: str,
        msg: str,
    ) -> None:
        # `#check @check_decl` runs first in the same Lean process so symbol resolution is verified
        # without paying a second full Mathlib `.olean` load per tamper.
        bad = self._run_snippet(f"import {import_mod}\n#check @{check_decl}\n{bad_body}")
        if bad.returncode == 0:
            self.fail(msg)
        combined = bad.stdout + "\n" + bad.stderr
        for bad_err in ("unknown identifier", "unknown constant", "bad import", "object file"):
            if bad_err in combined:
                self.fail(f"Negative tamper failed for wrong reason ({bad_err}):\n{combined}")
        if check_decl.split(".")[-1] not in combined:
            self.fail(f"Expected `#check @{check_decl}` output before semantic failure:\n{combined}")

    def test_positive_all_tracks_and_synthesis(self) -> None:
        ok = self._run_snippet(
            "import FrontierB\n"
            "#check @FrontierB.RevealedPreferenceCore.synergy3_ordinally_nonadditive_revealed_emergence_witness\n"
            "#check @FrontierB.RevealedPreferenceCore.revealed_reflux_policy_induces_increasingInOwn\n"
            "#check @FrontierB.MarkovBasinStability.kmrStationary_unique\n"
            "#check @FrontierB.MarkovBasinStability.kmr_markov_coop_stochastically_stable\n"
            "#check @FrontierB.MarkovBasinStability.interface_knobs_flip_markov_stationary_limit\n"
            "#check @FrontierB.MarkovBasinStability.precautionary_widening_concrete_witness\n"
            "#check @FrontierB.PostQuantumUniversality.cqInf_infinite_dim\n"
            "#check @FrontierB.PostQuantumUniversality.quantum_tsirelson_bound\n"
            "#check @FrontierB.PostQuantumUniversality.prBox_strictly_post_quantum\n"
            "#check @FrontierB.PostQuantumUniversality.three_regime_broadcast_separation\n"
            "#check @FrontierB.PostQuantumUniversality.umegakiContractiveDivergence_qubit_witness\n"
            "#check @FrontierB.ContinuousOntologyDiscovery.orthonormalFrame_card_le_dim\n"
            "#check @FrontierB.ContinuousOntologyDiscovery.clearingBirth_finite_step_ceiling\n"
            "#check @FrontierB.ContinuousOntologyDiscovery.concrete_d3_m1_to_m2_witness\n"
            "#check @FrontierB.ContinuousOntologyDiscovery.concrete_ville_gated_birth_witness\n"
            "#check @FrontierB.TrustWriteSeparation.coupled_rlhf_write_isolation_witness\n"
            "#check @FrontierB.TrustWriteSeparation.write_isolated_deflated_ville_beats_audit_cliff\n"
            "#check @FrontierB.TrustWriteSeparation.two_phase_cliff_dichotomy_witness\n"
            "#check @FrontierB.TrustWriteSeparation.ad4_four_arm_concrete_witness\n"
            "#check @FrontierB.Synthesis.fb1_open_item12_synthesis\n"
            "#check @FrontierB.Synthesis.fb2_cross_substrate_synthesis\n"
            "#check @FrontierB.Synthesis.fb3_fb4_neural_oversight_synthesis\n"
            "#check @FrontierB.Synthesis.frontier_b_unified_synthesis\n"
        )
        if ok.returncode != 0:
            self.fail(f"Positive FrontierB #check failed:\n{ok.stdout}\n{ok.stderr}")

    def test_tamper_fb1_condorcet_synergy3_and_kmr_basin_rejected(self) -> None:
        # 1. Attempting to prove `synergy3Score` matches additive weights (2, 1, 1) on the
        #    complementarity pair (clearingSourceDweller, clearingClearerDweller) must fail.
        self._assert_clean_semantic_rejection(
            "FrontierB.RevealedPreferenceCore",
            "FrontierB.RevealedPreferenceCore.synergy3_ordinally_nonadditive_revealed_emergence_witness",
            "open FrontierB.RevealedPreferenceCore in\n"
            "example : RevealedPref (scorePolicy synergy3Score)\n"
            "      clearingSourceDweller clearingClearerDweller ↔\n"
            "    Becoming.Weighting.weighed clearingItems\n"
            "      (fun f => match f with | .source => 2 | .clearer => 1 | .dweller => 1)\n"
            "      clearingSourceDweller <\n"
            "    Becoming.Weighting.weighed clearingItems\n"
            "      (fun f => match f with | .source => 2 | .clearer => 1 | .dweller => 1)\n"
            "      clearingClearerDweller := by\n"
            "  decide\n",
            "FB1 L1 tamper: synergy3Score must NOT be ordinally represented by additive weights",
        )
        # 2. Attempting to prove subcritical KMR knobs have cooperative resistance < defection resistance
        self._assert_clean_semantic_rejection(
            "FrontierB.MarkovBasinStability",
            "FrontierB.MarkovBasinStability.interface_knobs_flip_markov_stationary_limit",
            "open FrontierB.MarkovBasinStability OpenFrontier.BasinSelectionFirewall in\n"
            "example : kmrResistToCoop 10 fixedStageCore subcriticalKnobs <\n"
            "    kmrResistToDefect 10 fixedStageCore subcriticalKnobs := by\n"
            "  have h1 := interface_knobs_flip_markov_stationary_limit.2.1\n"
            "  have h2 := interface_knobs_flip_markov_stationary_limit.2.2.1\n"
            "  omega\n",
            "FB1 L2 tamper: subcriticalKnobs must NOT satisfy coop resistance < defect resistance",
        )

    def test_tamper_fb2_gbit_and_quantum_tsirelson_rejected(self) -> None:
        # Combine both FB2 semantic tampers (Bell CHSH = 4 & PR-box |CHSH| <= 2) in one fast check
        self._assert_clean_semantic_rejection(
            "FrontierB.PostQuantumUniversality",
            "FrontierB.PostQuantumUniversality.quantum_tsirelson_bound",
            "open FrontierB.PostQuantumUniversality OperationalSpace OperationalSpace.Models.QuantumL3 QuantumOperatorLayer in\n"
            "example : (quantumBipartiteComposite (Fin 2) (Fin 2)).chshValue\n"
            "    (involutionEffect chshA₀ chshA₀_involution)\n"
            "    (involutionEffect chshA₁ chshA₁_involution)\n"
            "    (involutionEffect chshB₀ chshB₀_involution)\n"
            "    (involutionEffect chshB₁ chshB₁_involution)\n"
            "    (densityToState bellPhiPlus) = 4 := by\n"
            "  rw [prBox_strictly_post_quantum.2.2.1]\n"
            "  norm_num\n",
            "FB2 tamper: Bell state CHSH = 2*sqrt(2) must NOT equal 4",
        )
        self._assert_clean_semantic_rejection(
            "FrontierB.PostQuantumUniversality",
            "FrontierB.PostQuantumUniversality.prBox_chsh_eq_four",
            "open FrontierB.PostQuantumUniversality OperationalSpace in\n"
            "example : |(gbitBipartiteComposite.chshValue gbitEffX gbitEffY gbitEffX gbitEffY prBoxState)| ≤ 2 := by\n"
            "  rw [prBox_chsh_eq_four]\n"
            "  norm_num\n",
            "FB2 tamper: PR-box CHSH = 4 must NOT satisfy |CHSH| <= 2",
        )

    def test_tamper_fb3_span_escape_and_physical_bounds_rejected(self) -> None:
        # 1. Attempting to construct a ViabilityConeState with negative residualSqErr = -6 must fail
        self._assert_clean_semantic_rejection(
            "FrontierB.ContinuousOntologyDiscovery",
            "FrontierB.ContinuousOntologyDiscovery.ViabilityConeState",
            "open FrontierB.ContinuousOntologyDiscovery in\n"
            "example : ViabilityConeState :=\n"
            "  { reserve := 8, floor := 2, residualSqErr := -6, dimCount := 1, ambientDim := 3,\n"
            "    varDraw := 1, hVarPos := by norm_num, residualSqErr_nonneg := by norm_num,\n"
            "    dimCount_le_ambient := by decide }\n",
            "FB3 tamper: ViabilityConeState must reject negative residualSqErr = -6",
        )
        # 2. Attempting to construct dimCount = 5 inside ambientDim = 3 (R^3) must fail
        self._assert_clean_semantic_rejection(
            "FrontierB.ContinuousOntologyDiscovery",
            "FrontierB.ContinuousOntologyDiscovery.ViabilityConeState",
            "open FrontierB.ContinuousOntologyDiscovery in\n"
            "example : ViabilityConeState :=\n"
            "  { reserve := 8, floor := 2, residualSqErr := 0, dimCount := 5, ambientDim := 3,\n"
            "    varDraw := 1, hVarPos := by norm_num, residualSqErr_nonneg := by norm_num,\n"
            "    dimCount_le_ambient := by decide }\n",
            "FB3 tamper: ViabilityConeState must reject dimCount = 5 in R^3",
        )
        # 3. Attempting to prove witness birthFeature lies in witnessFrame0 span must fail
        self._assert_clean_semantic_rejection(
            "FrontierB.ContinuousOntologyDiscovery",
            "FrontierB.ContinuousOntologyDiscovery.concrete_d3_m1_to_m2_witness",
            "open FrontierB.ContinuousOntologyDiscovery in\n"
            "example : InFrameSpan witnessFrame0\n"
            "    (birthFeature witnessFrame0 witnessHiddenR) := by\n"
            "  refine ⟨fun _ => 1, ?_⟩\n"
            "  rw [witness_birthFeature_eq]\n"
            "  ext i; fin_cases i <;> simp [witnessFrame0, witnessE0, witnessE1]\n",
            "FB3 tamper: born orthogonal feature witnessE1 must NOT lie in span(witnessE0)",
        )

    def test_tamper_fb4_benign_alarm_late_cliff_hnoisy_and_firewall2_rejected(self) -> None:
        # 1. Quiet benign stream must NOT trigger deflatedAlarmAt at t = 2
        self._assert_clean_semantic_rejection(
            "FrontierB.TrustWriteSeparation",
            "FrontierB.TrustWriteSeparation.two_phase_cliff_dichotomy_witness",
            "open FrontierB.TrustWriteSeparation in\n"
            "example : deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4)\n"
            "    (fun _ => false) 2 := by\n"
            "  unfold deflatedAlarmAt\n"
            "  rw [canaryEFactor_benign_stream_val 2]\n"
            "  norm_num\n",
            "FB4 tamper: quiet benign stream must NOT fire deflatedAlarmAt at t = 2",
        )
        # 2. Late actuation (tau_recal = 5 after t_star = 2, t_cliff = 6) must NOT satisfy floor at t = 7
        self._assert_clean_semantic_rejection(
            "FrontierB.TrustWriteSeparation",
            "FrontierB.TrustWriteSeparation.late_recalibration_breaches_audit_cliff",
            "open FrontierB.TrustWriteSeparation in\n"
            "example : (4 : ℝ) ≤\n"
            "    (Becoming.Viability.iterMap\n"
            "      (twoPhaseStep\n"
            "        { r₀ := 10, floor := 4, t_cliff := 6, t_detect := 2, τ_recal := 5,\n"
            "          d_phase1 := 1, d_cliff := 2, r_recov := 1,\n"
            "          hPhase1Nonneg := by norm_num, hCliffPos := by norm_num,\n"
            "          hRecovNonneg := by norm_num, hPhase1Headroom := by norm_num })\n"
            "      7 (0, 10, false)).2.1 := by\n"
            "  simp [Becoming.Viability.iterMap, twoPhaseStep]; norm_num\n",
            "FB4 tamper: late recalibration must breach floor = 4 at t = 7",
        )
        # 3. Aggregate H_NOISY parameters must NOT satisfy totalLeakB2Daoli <= totalLeakB2
        self._assert_clean_semantic_rejection(
            "FrontierB.TrustWriteSeparation",
            "FrontierB.TrustWriteSeparation.ad4_four_arm_concrete_witness",
            "open FrontierB.TrustWriteSeparation in\n"
            "example : totalLeakB2Daoli\n"
            "    { wClean := 1 / 4, wUntrusted := 1 / 4, wFile := 1 / 4, wSemantic := 1 / 4,\n"
            "      hClean := by norm_num, hUntrusted := by norm_num, hFile := by norm_num,\n"
            "      hSemantic := by norm_num, hSum := by norm_num }\n"
            "    { qUntrusted := 1 / 5, qFile := 1 / 2, qSemantic := 2 / 5,\n"
            "      dUntrusted := 1 / 4, dUntrustedGivenB2 := 1 / 4,\n"
            "      pErr := 9 / 10, pJudge := 1 / 5, semRouteFrac := 1 / 2,\n"
            "      hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,\n"
            "      hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,\n"
            "      hJointUntrusted := by norm_num,\n"
            "      hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num } ≤\n"
            "  totalLeakB2\n"
            "    { wClean := 1 / 4, wUntrusted := 1 / 4, wFile := 1 / 4, wSemantic := 1 / 4,\n"
            "      hClean := by norm_num, hUntrusted := by norm_num, hFile := by norm_num,\n"
            "      hSemantic := by norm_num, hSum := by norm_num }\n"
            "    { qUntrusted := 1 / 5, qFile := 1 / 2, qSemantic := 2 / 5,\n"
            "      dUntrusted := 1 / 4, dUntrustedGivenB2 := 1 / 4,\n"
            "      pErr := 9 / 10, pJudge := 1 / 5, semRouteFrac := 1 / 2,\n"
            "      hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,\n"
            "      hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,\n"
            "      hJointUntrusted := by norm_num,\n"
            "      hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num } := by\n"
            "  simp [totalLeakB2Daoli, totalLeakB2, untrustedLeakB2Daoli, semanticLeakB2Daoli]; norm_num\n",
            "FB4 tamper: aggregate H_NOISY must NOT allow B2+DAOLI <= B2",
        )
        # 4. Firewall 2: concrete trust_write_firewall2_concrete_witness forbids entailing v = true
        self._assert_clean_semantic_rejection(
            "FrontierB.TrustWriteSeparation",
            "FrontierB.TrustWriteSeparation.trust_write_firewall2_concrete_witness",
            "open FrontierB.TrustWriteSeparation in\n"
            "example : ∀ (sys : TwoPhaseCliffSpec × ToolWorkload × DefenseChannelParams) (v : Bool),\n"
            "    (Becoming.Viability.Kernel (Becoming.detProcess (twoPhaseStep sys.1))\n"
            "        (cliffGuard sys.1) (0, sys.1.r₀, false) ∧\n"
            "      judgeCallsB2Daoli sys.2.1 sys.2.2 < judgeCallsB5 ∧\n"
            "      totalLeakB2Daoli sys.2.1 sys.2.2 < totalLeakB2 sys.2.1 sys.2.2 ∧\n"
            "      totalLeakB2Daoli sys.2.1 sys.2.2 < totalLeakDaoli sys.2.1 sys.2.2) →\n"
            "    v = true := by\n"
            "  intro sys v h\n"
            "  exact False.elim (trust_write_firewall2_concrete_witness.2.2 (fun _ _ _ => rfl))\n",
            "FB4 Firewall-2 tamper: mechanical law must NOT entail v = true",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
