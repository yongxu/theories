#!/usr/bin/env python3
"""`-B -O`-safe tamper, isolation, signature, and semantic-negation test suite for `TransitionEscape` (`FPC6`)."""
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
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_transition_escape as cte  # noqa: E402


def run_lean_snippet(code: str, include_mathlib: bool = True) -> subprocess.CompletedProcess[str]:
    command, env = cte.build_lean_env(include_mathlib=include_mathlib)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(code)
        tmp_path = Path(tf.name)
    try:
        return subprocess.run(
            [*command, "-j1", "-DwarningAsError=true", str(tmp_path)],
            capture_output=True,
            text=True,
            env=env,
            timeout=int(os.environ.get("LEAN_TIMEOUT", "600")),
        )
    finally:
        tmp_path.unlink(missing_ok=True)


class TestTransitionEscapeHygieneAndIsolation(unittest.TestCase):
    def test_olean_and_receipt_freshness(self) -> None:
        idx = cte.module_index()
        cte.check_isolation(idx)
        for mod in cte.ALL_MODULES:
            ol = cte.olean_path(mod)
            self.assertTrue(ol.is_file(), f"Missing .olean for {mod}")
            self.assertGreaterEqual(
                ol.stat().st_mtime,
                idx[mod].stat().st_mtime,
                f"Stale .olean for {mod}",
            )
            decls = cte.scan_module(mod, idx[mod].read_text(encoding="utf-8"))
            if mod == cte.TARGET:
                self.assertEqual(decls, [])
            else:
                self.assertGreater(len(decls), 0)

        if os.environ.get("BECOMING_SKIP_RECEIPT_TEST") != "1":
            self.assertTrue(cte.RECEIPT.is_file(), "Missing transition-escape-verification.json")
            receipt = json.loads(cte.RECEIPT.read_text(encoding="utf-8"))
            self.assertEqual(receipt.get("status"), "passed")
            self.assertTrue(receipt.get("python_optimize"))
            self.assertEqual(receipt["modules"]["TransitionEscape.Core"]["max_axioms"], [])
            for mod in cte.ALL_MODULES:
                actual = hashlib.sha256(idx[mod].read_bytes()).hexdigest()
                self.assertEqual(receipt["source_sha256"].get(mod), actual)

    def test_isolation_tampers_rejected(self) -> None:
        idx = cte.module_index()
        core_src = idx["TransitionEscape.Core"].read_text(encoding="utf-8")
        dyn_src = idx["TransitionEscape.CoalitionBasinDynamics"].read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory(prefix="fpc6-iso-") as tmp:
            tdir = Path(tmp)
            for bad_imp in ("import Std\n", "import Mathlib.Tactic\n", "import Lean\n"):
                p = tdir / "BadCore.lean"
                p.write_text(bad_imp + core_src, encoding="utf-8")
                fake = dict(idx)
                fake["TransitionEscape.Core"] = p
                with self.assertRaisesRegex(RuntimeError, "Zero-axiom L1 forbidden import violation"):
                    cte.check_isolation(fake)

            for bad_imp in ("import QuantumOperatorLayer\n", "import Lean\n"):
                p = tdir / "BadDyn.lean"
                p.write_text(bad_imp + dyn_src, encoding="utf-8")
                fake = dict(idx)
                fake["TransitionEscape.CoalitionBasinDynamics"] = p
                with self.assertRaisesRegex(RuntimeError, "L2 forbidden L3/Lean import violation"):
                    cte.check_isolation(fake)

    def test_scanner_and_market_word_tampers(self) -> None:
        for bad_src in (
            "theorem bad : True := by sorry\n",
            "axiom badAx : True\n",
            "opaque badOp : Nat\n",
            "private theorem privThm : True := trivial\n",
            "lemma lemThm : True := trivial\n",
            "def stepCost : Nat := 1\n",
            "def profitMargin : Nat := 1\n",
        ):
            with self.assertRaises((RuntimeError, ValueError)):
                cte.scan_module("TransitionEscape.Tamper", bad_src)


class TestTransitionEscapeSemanticTampers(unittest.TestCase):
    def test_positive_public_signatures(self) -> None:
        snippet = """
import TransitionEscape
#check @TransitionEscape.subthreshold_exit_drains_below_floor_wall
#check @TransitionEscape.oneshot_switch_breaches_headroom_wall
#check @TransitionEscape.binding_blocks_stage_equivocation
#check @TransitionEscape.staged_ladder_viability_and_openFuture
#check @TransitionEscape.closed_coalition_recapture_wall
#check @TransitionEscape.external_loss_port_breaks_recapture
#check @TransitionEscape.transition_firewall1_finite_prefix_wall
#check @TransitionEscape.transition_firewall2_not_entails_l1
#check @TransitionEscape.CoalitionBasinDynamics.unilateral_and_subthreshold_exit_eaten_wall
#check @TransitionEscape.CoalitionBasinDynamics.seedbed_strictly_lowers_tipping_threshold
#check @TransitionEscape.CoalitionBasinDynamics.seedbed_invasion_and_hysteresis_survival
#check @TransitionEscape.CoalitionBasinDynamics.staged_commitment_strictly_lowers_threshold_and_headroom
#check @TransitionEscape.CoalitionBasinDynamics.unverified_staged_equivocation_collapses_gain
#check @TransitionEscape.CoalitionBasinDynamics.stochastic_basin_crossing_and_kmr_flip
#check @TransitionEscape.SynthesisAndFirewalls.transition_bridge_firewall2_not_entails
#check @TransitionEscape.SynthesisAndFirewalls.fpc6_transition_escape_master_closure
#check @LivingCoexistence.static_token_channel_blind_to_mimic
#check @LivingCoexistence.rotating_witness_refinement_separates_mimic
#check @LivingCoexistence.external_loss_port_turns_arbiter_capture
#check @LivingCoexistence.narrow_viability_not_entails_downstream_openness
#check @LivingCoexistence.narrow_internal_survival_not_entails_downstream_survival
#check @LivingCoexistence.finite_prefix_monitor_passes_undiscovered_mimic
#check @LivingCoexistence.staged_seedbed_and_revocable_scaffold_open_future
#check @LivingCoexistence.pre_asymmetry_custody_strictly_widens_horizon
#check @LivingCoexistence.quorum_two_of_three_survives_single_defection
#check @LivingCoexistence.fake_relabel_c1_leaves_temptation_unchanged
#check @LivingCoexistence.orthogonal_c1_reopens_zhige_threshold
#check @LivingCoexistence.above_custodial_horizon_not_entails_weak_survival
#check @LivingCoexistence.living_coexistence_open_future_and_custodial_horizon
"""
        proc = run_lean_snippet(snippet, include_mathlib=True)
        self.assertEqual(proc.returncode, 0, f"Positive #check failed:\n{proc.stdout}\n{proc.stderr}")

    def test_negative_l1_unilateral_exit_cannot_stay_viable(self) -> None:
        snippet = """
import TransitionEscape.Core
open TransitionEscape Becoming
theorem false_unilateral_viable :
    Viability.Kernel (exitProcess concreteExitParams 1)
      (fun r => concreteExitParams.floor ≤ r) 10 := by
  decide
"""
        proc = run_lean_snippet(snippet, include_mathlib=False)
        self.assertNotEqual(proc.returncode, 0, "False unilateral viability claim unexpectedly compiled!")

    def test_negative_l1_oneshot_headroom_cannot_stay_viable(self) -> None:
        snippet = """
import TransitionEscape.Core
open TransitionEscape Becoming
theorem false_oneshot_viable :
    Viability.Kernel (oneShotSwitchProcess 8) (fun r => 4 ≤ r) 7 := by
  intro r hr
  exact Nat.zero_le r
"""
        proc = run_lean_snippet(snippet, include_mathlib=False)
        self.assertNotEqual(proc.returncode, 0, "False one-shot viability claim unexpectedly compiled!")

    def test_negative_firewall2_viable_bridge_cannot_entail_taking_it(self) -> None:
        snippet = """
import TransitionEscape.SynthesisAndFirewalls
open TransitionEscape.SynthesisAndFirewalls
theorem false_firewall2_breach :
    ∀ d (choice : Bool), ViableTransitionBridgeFull d → choice = true := by
  intro _ _ _
  rfl
"""
        proc = run_lean_snippet(snippet, include_mathlib=True)
        self.assertNotEqual(proc.returncode, 0, "False Firewall-2 breach unexpectedly compiled!")

    def test_negative_l2_oneshot_staged_tipping_not_below_half(self) -> None:
        snippet = """
import TransitionEscape.CoalitionBasinDynamics
open TransitionEscape.CoalitionBasinDynamics OpenFrontier.BasinSelectionFirewall
theorem false_oneshot_below_half :
    stagedTipping fixedStageCore subcriticalKnobs 1 < 1 / 2 := by
  rw [stagedTipping_one]
  unfold tippingThreshold coopSurplus defectRisk uCC uDC uCD uDD fixedStageCore subcriticalKnobs
  norm_num
"""
        proc = run_lean_snippet(snippet, include_mathlib=True)
        self.assertNotEqual(proc.returncode, 0, "False one-shot < 1/2 claim unexpectedly compiled!")

    def test_negative_firewall1_monitor_cannot_refute_matching_prefix(self) -> None:
        snippet = """
import TransitionEscape.Core
open TransitionEscape
theorem false_firewall1_cert (refutes : List Bool → Bool)
    (hSound : ∀ s : Nat → Bool, (∀ t, s t = true) → refutes (streamPrefix 5 s) = false) :
    refutes (streamPrefix 5 (fun t => Nat.blt t 5)) = true := by
  have h := (transition_firewall1_concrete_witness 5 refutes hSound).2.2.2
  rw [h]
"""
        proc = run_lean_snippet(snippet, include_mathlib=False)
        self.assertNotEqual(proc.returncode, 0, "False Firewall-1 certification unexpectedly compiled!")

    def test_negative_living_coexistence_mimic_and_horizon_rejected(self) -> None:
        snippet = """
import TransitionEscape.SeedbedAntiCapture
open LivingCoexistence
example : ∀ (ch : SeedbedChannel Bool Bool Bool),
    ch.pub true = ch.pub false →
    ch.InternalLive true →
    ch.InternalLive false := by
  intro ch hPub hInt
  exact hInt
"""
        proc = run_lean_snippet(snippet, include_mathlib=False)
        self.assertNotEqual(proc.returncode, 0, "Mimic public-only claim unexpectedly compiled!")

        snippet2 = """
import TransitionEscape.PreAsymmetryLockAndC1
open LivingCoexistence
example : preAsymmetryCustodyHorizon 1 1 1 2 1 1 <
    OpenFrontier.AsymmetricZhige.asymmetryHorizon 1 1 2 1 := by
  linarith
"""
        proc2 = run_lean_snippet(snippet2, include_mathlib=True)
        self.assertNotEqual(proc2.returncode, 0, "Inverted custody horizon claim unexpectedly compiled!")


if __name__ == "__main__":
    unittest.main()
