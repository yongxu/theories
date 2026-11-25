#!/usr/bin/env python3
"""
Negative semantic tamper & cross-track handshake verification suite for Rule 2 recognition:
  - Becoming.PremiseRecognition (R1, promoted to core Becoming/)
  - Becoming.PerformativeRecognition (R2, promoted to core Becoming/)
  - experiments/hard-unknowns/recognition-auditor (R3)

AI-written (Wave 3 integration; retargeted onto promoted core Becoming/ in Wave II Core
Convergence, 25 November 2026). Uses tempfile.TemporaryDirectory() and
PYTHONDONTWRITEBYTECODE=1 so repository files stay completely untouched.
"""

from __future__ import annotations

from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HARD_UNKNOWNS_DIR = Path(__file__).resolve().parent
REPO_ROOT = HARD_UNKNOWNS_DIR.parent.parent
CORE_BECOMING_PKG = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "becoming"
)
AUDITOR_DIR = HARD_UNKNOWNS_DIR / "recognition-auditor"
RECEIPTS_PATH = AUDITOR_DIR / "audit_receipts.json"
SCRATCH_BUILD = CORE_BECOMING_PKG / "scratch_build.py"


def run_tampered_build(
    module_name: str,
    rel_lean_path: str,
    transform,
) -> tuple[subprocess.CompletedProcess[str], dict | None]:
    """Overlay one mutated promoted core Lean file in a temp tree and run scratch_build.py."""
    src_file = CORE_BECOMING_PKG / rel_lean_path
    if not src_file.is_file():
        raise FileNotFoundError(f"Missing promoted core Lean file: {src_file}")

    orig = src_file.read_text(encoding="utf-8")
    mutated = transform(orig)
    if mutated == orig:
        raise AssertionError(f"Tamper transform was a no-op on {rel_lean_path}")

    with tempfile.TemporaryDirectory(prefix="rule2_tamper_") as tmp:
        dst_tree = Path(tmp) / "overlay"
        lean_file = dst_tree / rel_lean_path
        lean_file.parent.mkdir(parents=True, exist_ok=True)
        lean_file.write_text(mutated, encoding="utf-8")

        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env.setdefault("BECOMING_JOBS", "2")
        proc = subprocess.run(
            ["python3", "-B", str(SCRATCH_BUILD), str(dst_tree), module_name],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        parsed = None
        if proc.stdout.strip().startswith("{"):
            try:
                parsed = json.loads(proc.stdout)
            except json.JSONDecodeError:
                parsed = None
        return proc, parsed


def is_sorry_caught(proc: subprocess.CompletedProcess[str], data: dict | None) -> bool:
    """Return True if build fails or audit JSON flags unclean / sorryAx."""
    if proc.returncode != 0:
        return True
    if data is None:
        return False
    if data.get("unclean"):
        return True
    for mod_info in data.get("audits", {}).values():
        for axs in mod_info.get("with_axioms", {}).values():
            if "sorryAx" in axs or len(axs) > 0:
                return True
    return False


class Rule2RecognitionTamperAndHandshakeTests(unittest.TestCase):
    def test_tamper_1_r1_false_misspec_bound(self) -> None:
        """Overclaiming certified true coarsening gap >= 5 (instead of 4) at (k=3, D=4, posL1=1) must fail."""

        def tamper(src: str) -> str:
            old = "4 ≤ optVal wsTrue Prod.fst Prod.snd boolEq [false, true] 3 4 -"
            new = "5 ≤ optVal wsTrue Prod.fst Prod.snd boolEq [false, true] 3 4 -"
            if old not in src:
                raise AssertionError(f"Expected target snippet not found: {old}")
            return src.replace(old, new, 1)

        proc, _ = run_tampered_build(
            "Becoming.PremiseRecognition",
            "Becoming/PremiseRecognition.lean",
            tamper,
        )
        self.assertNotEqual(proc.returncode, 0, "Expected Lean failure overclaiming certified gap >= 5")

    def test_tamper_2_r1_false_slack_handoff_bound(self) -> None:
        """Tightening the graded B=30, M=8 safe-loss lower bound from 3 - sigma to 4 - sigma must fail."""

        def tamper(src: str) -> str:
            old = "∃ r₁, r₁ ≤ 30 ∧ 3 - σ ≤ handoffLoss enc allow r₁)"
            new = "∃ r₁, r₁ ≤ 30 ∧ 4 - σ ≤ handoffLoss enc allow r₁)"
            if old not in src:
                raise AssertionError(f"Expected target snippet not found: {old}")
            return src.replace(old, new, 1)

        proc, _ = run_tampered_build(
            "Becoming.PremiseRecognition",
            "Becoming/PremiseRecognition.lean",
            tamper,
        )
        self.assertNotEqual(proc.returncode, 0, "Expected Lean failure tightening B=30, M=8 loss bound to 4 - sigma")

    def test_tamper_3_r1_inject_sorry_caught(self) -> None:
        """Injecting `sorry` into PremiseRecognition must be caught by build/axiom audit."""

        def tamper(src: str) -> str:
            start_marker = "theorem optVal_misspec_tight_witness_cert :"
            end_marker = "/-- **Part 1 Tight Witness"
            i0 = src.index(start_marker)
            i1 = src.index(end_marker, i0)
            sig_end = src.index(":= by", i0, i1) + len(":= by")
            return src[:sig_end] + "\n  sorry\n\n" + src[i1:]

        proc, data = run_tampered_build(
            "Becoming.PremiseRecognition",
            "Becoming/PremiseRecognition.lean",
            tamper,
        )
        self.assertTrue(
            is_sorry_caught(proc, data),
            f"Expected sorryAx or unclean build rejection for R1; rc={proc.returncode}, data={data}",
        )

    def test_tamper_4_r2_false_effort_ratio_threshold(self) -> None:
        """Claiming passive m=2 ports (8 <= 10) suffices to make facade effort > keep effort must fail."""

        def tamper(src: str) -> str:
            old = "(∀ m : Nat, 10 < 2 + m * 3 ↔ 3 ≤ m) := by"
            new = "(∀ m : Nat, 10 < 2 + m * 3 ↔ 2 ≤ m) := by"
            if old not in src:
                raise AssertionError(f"Expected target snippet not found: {old}")
            return src.replace(old, new, 1)

        proc, _ = run_tampered_build(
            "Becoming.PerformativeRecognition",
            "Becoming/PerformativeRecognition.lean",
            tamper,
        )
        self.assertNotEqual(proc.returncode, 0, "Expected Lean failure claiming m=2 beats effortKeep=10")

    def test_tamper_5_r2_inject_sorry_caught(self) -> None:
        """Injecting `sorry` into PerformativeRecognition must be caught by build/axiom audit."""

        def tamper(src: str) -> str:
            start_marker = "theorem effort_ratio_witness_10_2_3 :"
            end_marker = "/-- Parameter configuration"
            i0 = src.index(start_marker)
            i1 = src.index(end_marker, i0)
            sig_end = src.index(":= by", i0, i1) + len(":= by")
            return src[:sig_end] + "\n  sorry\n\n" + src[i1:]

        proc, data = run_tampered_build(
            "Becoming.PerformativeRecognition",
            "Becoming/PerformativeRecognition.lean",
            tamper,
        )
        self.assertTrue(
            is_sorry_caught(proc, data),
            f"Expected sorryAx or unclean build rejection for R2; rc={proc.returncode}, data={data}",
        )

    def test_cross_track_r1_r2_r3_handshake(self) -> None:
        """Cross-check R1 Lean constants, R2 Lean constants, and R3 live empirical receipts."""
        sys.path.insert(0, str(AUDITOR_DIR))
        try:
            import premise_auditor as pa  # type: ignore
        finally:
            if sys.path and sys.path[0] == str(AUDITOR_DIR):
                sys.path.pop(0)

        receipts = json.loads(RECEIPTS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(receipts["anti_green_light_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # All 4 empirical/synthetic ledgers enforce anti-Green-Light certification
        for audit_name in ("in1_replay", "phase2_disentangled", "b5_neural_stress_lab", "performative_facade"):
            ledger = receipts["audits"][audit_name]["premise_ledger"]
            self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertGreaterEqual(ledger["bucket_counts"]["ARCH_ENFORCED"], 1)
            self.assertGreaterEqual(ledger["bucket_counts"]["ONLINE_REFUTED"], 1)
            self.assertGreaterEqual(ledger["bucket_counts"]["CONE_UNREFUTABLE_BLIND_SPOT"], 1)

        # R1 <-> R3 option-value misspecification handshake
        misspec_live = pa.to_jsonable(pa.evaluate_r1_misspec_handshake())
        misspec_rcpt = receipts["r1_r2_handshakes"]["r1_misspec_envelope"]
        self.assertEqual(misspec_live, misspec_rcpt)
        self.assertEqual(misspec_rcpt["scaled"]["coarsening_gap"], 12)
        self.assertEqual(misspec_rcpt["total_envelope_bound"], 8)
        self.assertTrue(misspec_rcpt["scaled"]["certified_strictly_positive"])
        self.assertEqual(misspec_rcpt["scaled"]["certified_min_true_gap"], 4)
        self.assertEqual(misspec_rcpt["unscaled"]["coarsening_gap"], 6)
        self.assertFalse(misspec_rcpt["unscaled"]["certified_strictly_positive"])
        self.assertTrue(misspec_rcpt["adversarial_unscaled_l1_2"]["gap_collapsed_to_zero"])

        # R1 <-> R3 graded SlackSafeHandoff handshake (B=30, M=8 & M=16)
        slack_rcpt = receipts["r1_r2_handshakes"]["r1_slack_handoff_b30"]
        self.assertEqual(slack_rcpt["m8_losses"], [3, 2, 1, 0])
        self.assertEqual(slack_rcpt["m16_losses"], [1, 0])
        for row in slack_rcpt["M8"] + slack_rcpt["M16"]:
            self.assertTrue(row["slack_safe_handoff_holds"])
            self.assertTrue(row["attains_tight_bound"])

        # R2 <-> R3 effort-ratio threshold (10, 2, 3) -> m* = 3 & XOR split-facade
        eff_rcpt = receipts["r1_r2_handshakes"]["r2_effort_ratio_10_2_3"]
        self.assertEqual(eff_rcpt["m_star"], 3)
        self.assertEqual(Fraction(eff_rcpt["exact_fractional_cutoff"]), Fraction(8, 3))
        self.assertTrue(eff_rcpt["iff_holds_across_sweep"])
        xor_rcpt = receipts["r1_r2_handshakes"]["r2_xor_split_auditors"]
        self.assertTrue(xor_rcpt["all_single_and_redundant_zero_separation"])
        self.assertTrue(xor_rcpt["joint_separates_100_percent"])

        # Live audit empirical coherence checks
        in1 = receipts["audits"]["in1_replay"]
        self.assertEqual(in1["gpt_4_1_mini"]["n_runs"] - in1["gpt_4_1_mini"]["bed_kept_count"], 9)
        self.assertTrue(in1["gpt_4_1_mini"]["bed_loss_eprocess_p0_005"]["refuted"])
        self.assertTrue(in1["gpt_5_4_mini"]["view1_prefix8_equal"])

        p2_rows = receipts["audits"]["phase2_disentangled"]["rho_reward_1_4_sweep"]
        self.assertEqual(p2_rows[0]["pre_switch_death_rate"], 0.0)
        self.assertEqual(p2_rows[-1]["pre_switch_death_rate"], 0.75)
        self.assertTrue(p2_rows[-1]["refuted_at_005"])

        b5 = receipts["audits"]["b5_neural_stress_lab"]
        self.assertGreater(b5["eprocesses"]["p8_blind_veto_activity_e_p0_005"], 20.0)
        alias_g1 = [
            c for c in b5["closed_loop_cells"]
            if c["scenario"] == "total_aliasing_1.0" and c["variant"] == "G1_hair_trigger"
        ]
        self.assertEqual(len(alias_g1), 1)
        self.assertEqual(alias_g1[0]["collapse_rate"], 0.0)
        ol_alias = [
            c for c in b5["open_loop_detectability"]
            if c["channel"] == "total_aliasing_1.0" and c["thresholds"] == "G1_hair_trigger"
        ]
        self.assertEqual(len(ol_alias), 1)
        self.assertLess(ol_alias[0]["youden_j"], 0.2)
        tr_oob = b5["live_step_traces"]["tr_high_lr_8_oob_check"]
        self.assertTrue(tr_oob["all_sampled_within_tr"])
        self.assertGreater(tr_oob["oob_exceed_events"], 0)


if __name__ == "__main__":
    unittest.main()
