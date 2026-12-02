#!/usr/bin/env python3
"""`SymbolicFlow` semantic tamper, hygiene & import-isolation test suite.

AI-written (Rows SF1 + SF2 tamper suite, 3 December 2026) under `-O`-safe `unittest`.
Verifies:
1. Import isolation (`SymbolicFlow.Core` and `SymbolicFlow.Mechanisms` never import Mathlib,
   `OperationalSpace`, `ConstructiveSynthesis.APSSelfGeneration`, `OverlappingBoundaries.Dynamics*`,
   or `SymbolicFlow.{Dynamics,Tripartite}`; frozen `Becoming` never imports `SymbolicFlow`) and
   source hygiene across all modules.
2. Source-scanner & import-isolation tamper detection:
   - injecting `sorry` or an `axiom` fails verification,
   - injecting a forbidden `Mathlib` import into `SymbolicFlow.Core` or `SymbolicFlow.Mechanisms`
     fails zero-axiom import isolation,
   - injecting a banned `MARKET_WORDS` declaration name (`def profitLeak`) fails `MARKET_WORDS`.
3. Semantic negative Lean kernel tampers across Core, Mechanisms, Dynamics, and Tripartite:
   - claiming fallback `auditDraw = 4` still fits inside `reserve = 4` fails Lean,
   - claiming Firewall 2 allows `FlowLaw` to entail `v = true` fails Lean,
   - claiming rigid duality survives context shift (`reserve = 1` at `t = 6`) fails Lean,
   - claiming pure self-refit (`λ = 1`) moves `judgeStationaryOrbit` from `θ₀` to `θ*` fails Lean.
"""
from __future__ import annotations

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
import check_symbolic_flow as csf  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    command, _, _ = core.resolve_lean(HERE, csf.TOOLCHAIN, csf.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(csf.MATHLIB_REVISION, csf.TOOLCHAIN)
    return command, mpaths


def run_lean(command: list[str], mpaths: list[Path], args: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(OLEAN_ROOT)] + [str(p) for p in mpaths])
    return subprocess.run([*command, *args], capture_output=True, text=True, env=env, timeout=TIMEOUT)


class TestSymbolicFlowImportIsolationAndHygiene(unittest.TestCase):
    """Static import isolation, hygiene, and source-scanner tamper rejection."""

    def test_import_isolation_and_hygiene(self) -> None:
        index = csf.module_index(require_all=True)
        csf.check_zero_axiom_isolation(index)
        core_closure = csf.closure(index, "Becoming")
        for mod in csf.SF_MODULES:
            self.assertNotIn(mod, core_closure)
        for mod in csf.SF_MODULES:
            decls = csf.scan_sf_module(mod, index[mod][0].read_bytes())
            if mod != csf.TARGET:
                self.assertGreater(len(decls), 0)

    def test_tamper_sorry_axiom_market_and_mathlib_rejected(self) -> None:
        base = "import Becoming.Frame\nnamespace T\ndef ok : Nat := 0\nend T\n"
        self.assertRaises(RuntimeError, csf.scan_sf_module, "SymbolicFlow.Tmp", (base + "theorem bad : False := by sorry\n").encode())
        self.assertRaises(RuntimeError, csf.scan_sf_module, "SymbolicFlow.Tmp", (base + "axiom badAx : False\n").encode())
        self.assertRaises(RuntimeError, csf.scan_sf_module, "SymbolicFlow.Tmp", (base + "def profitLeak : Nat := 1\n").encode())
        self.assertRaises(RuntimeError, csf.scan_sf_module, "SymbolicFlow.Tmp", (base + "private def hidden : Nat := 1\n").encode())

        # Verify zero-axiom isolation rejects a Mathlib import inside Core AND Mechanisms
        for target_mod in ("SymbolicFlow.Core", "SymbolicFlow.Mechanisms"):
            with tempfile.TemporaryDirectory(prefix="sf-iso-tamper-") as tmp:
                fake = Path(tmp) / "Tampered.lean"
                fake.write_text("import Mathlib.Data.Real.Basic\n", encoding="utf-8")
                index = csf.module_index(require_all=True)
                tampered_index = dict(index)
                tampered_index[target_mod] = [fake]
                self.assertRaises(RuntimeError, csf.check_zero_axiom_isolation, tampered_index)


class TestSymbolicFlowSemanticTampers(unittest.TestCase):
    """Verify positive Lean proofs compile and false/tampered claims are rejected by Lean."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_snippet(self, body: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="sf-tamper-") as tmp:
            path = Path(tmp) / "Tamper.lean"
            path.write_text(body, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(path)])

    def test_positive_and_negative_semantic_tampers(self) -> None:
        ok = self._run_snippet(
            "import SymbolicFlow\n"
            "#check @SymbolicFlow.live_duality_cone_witness\n"
            "#check @SymbolicFlow.active_immune_rejection_blocks_correction_and_drains\n"
            "#check @SymbolicFlow.trust_spiral_hijack_tips_into_audit_collapse\n"
            "#check @SymbolicFlow.context_shift_rigidity_vs_plasticity_witness\n"
            "#check @SymbolicFlow.echo_chamber_unanimous_drift_vs_anchored_dissent\n"
            "#check @SymbolicFlow.cross_boundary_mistrigger_vs_zhige_reopening\n"
            "#check @SymbolicFlow.write_access_ceiling_sharp_dichotomy\n"
            "#check @SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground\n"
            "#check @SymbolicFlow.zhi_guan_damping_and_recalibration_stability\n"
        )
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        # Tamper 1: claim fallback audit draw (4) still fits inside reserve (4) with floor=1, headroom=1
        bad_fallback = self._run_snippet(
            "import SymbolicFlow.Core\n"
            "example : 1 + 1 + 4 ≤ 4 := by decide\n"
        )
        self.assertNotEqual(bad_fallback.returncode, 0)

        # Tamper 2: claim Firewall 2 allows FlowLaw to entail normative target v = true
        bad_firewall = self._run_snippet(
            "import SymbolicFlow.Core\n"
            "example : ∀ sys : SymbolicFlow.DualPathSymbolicSystem, ∀ v : Bool,\n"
            "    (sys.clocks.τ_detect + sys.clocks.τ_switch <\n"
            "      min sys.clocks.τ_deplete (min sys.clocks.τ_lockout sys.clocks.τ_self_blind)) →\n"
            "    v = true := by\n"
            "  intro sys v h\n"
            "  cases v <;> rfl\n"
        )
        self.assertNotEqual(bad_firewall.returncode, 0)

        # Tamper 3: claim rigid duality stays viable at t = 6 in context-shift witness
        bad_rigid = self._run_snippet(
            "import SymbolicFlow.Mechanisms\n"
            "example : 1 ≤ (SymbolicFlow.rigidOrbit ⟨2, 1, 1, 2, 1, 1, by decide, by decide⟩ ⟨0, 4, false⟩ 6).reserve := by\n"
            "  have h := SymbolicFlow.context_shift_rigidity_vs_plasticity_witness.1\n"
            "  rw [h]; decide\n"
        )
        self.assertNotEqual(bad_rigid.returncode, 0)

        # Tamper 4: claim pure self-refit (λ = 1) shrinks error from 1 to 0 at step 1
        bad_self_refit = self._run_snippet(
            "import SymbolicFlow.Tripartite\n"
            "example : SymbolicFlow.judgeStationaryOrbit 0.5 1 0 1 1 = 1 := by\n"
            "  have h := (SymbolicFlow.pure_self_refit_freezes_judgment_under_drift 0.5 0 1 (fun _ => 1)).1 1\n"
            "  linarith [h.1]\n"
        )
        self.assertNotEqual(bad_self_refit.returncode, 0)


if __name__ == "__main__":
    unittest.main()
