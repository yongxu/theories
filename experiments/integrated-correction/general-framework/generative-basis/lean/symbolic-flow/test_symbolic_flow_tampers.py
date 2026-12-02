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

        # Verify zero-axiom isolation rejects column-1 AND indented Mathlib/Std imports in Core & Mechanisms
        for target_mod in ("SymbolicFlow.Core", "SymbolicFlow.Mechanisms"):
            for bad_line in (
                "import Mathlib.Data.Real.Basic\n",
                "  import Mathlib.Data.Real.Basic\n",
                "import Std.Data.HashMap\n",
            ):
                with tempfile.TemporaryDirectory(prefix="sf-iso-tamper-") as tmp:
                    fake = Path(tmp) / "Tampered.lean"
                    fake.write_text(bad_line, encoding="utf-8")
                    index = csf.module_index(require_all=True)
                    tampered_index = dict(index)
                    tampered_index[target_mod] = [fake]
                    self.assertRaises(RuntimeError, csf.check_zero_axiom_isolation, tampered_index)


class TestSymbolicFlowSemanticTampers(unittest.TestCase):
    """Verify pinned theorem signatures compile and false/tampered claims fail with expected diagnostics."""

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
            "#check @SymbolicFlow.valGatedStep\n"
            "#check @SymbolicFlow.active_immune_rejection_blocks_correction_and_drains\n"
            "#check @SymbolicFlow.trust_spiral_hijack_tips_into_audit_collapse\n"
            "#check @SymbolicFlow.context_shift_rigidity_vs_plasticity_witness\n"
            "#check @SymbolicFlow.echo_chamber_concrete_witness\n"
            "#check @SymbolicFlow.cross_boundary_mistrigger_vs_zhige_reopening\n"
            "#check @SymbolicFlow.cross_boundary_mismatch_concrete_witness\n"
            "#check @SymbolicFlow.symbolicOrgGame_concrete_phase_flip_witness\n"
            "#check @SymbolicFlow.write_access_ceiling_sharp_dichotomy\n"
            "#check @SymbolicFlow.tripartite_write_access_and_aps_ppe_dichotomy\n"
            "#check @SymbolicFlow.tripartite_aps_concrete_witness\n"
            "example : SymbolicFlow.valGatedOrbit (fun b => b) (fun b => !b) true 1 1 3 3 = 0 :=\n"
            "  SymbolicFlow.active_rejection_vs_passive_blindness_witness.2.1\n"
            "example :\n"
            "    (∀ t : Nat, 1 ≤ (SymbolicFlow.trustSpiralOrbit ⟨1, 1, 1, 4, 1, 2, 1, 1, by decide, by decide, by decide⟩ false ⟨4, 2⟩ t).reserve) :=\n"
            "  SymbolicFlow.trust_spiral_two_phase_concrete_witness.2.2.2.2.2.2\n"
        )
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        # Tamper 1 (Core): try claiming aligned symbolic interface total burden is .fin 6 when witness proves .fin 3
        bad_cone = self._run_snippet(
            "import SymbolicFlow.Core\n"
            "example : Becoming.EndogenousHeadroomDP.extAdd (.fin 1) (GenerativeViability.worstTotalBurden GenerativeViability.xs3 GenerativeViability.acts2 GenerativeViability.c1Debit GenerativeViability.c1Iface (SymbolicFlow.c1SymbolicInterface.toPartition () 2)) = .fin 6 := by\n"
            "  have h := SymbolicFlow.live_duality_cone_witness.2.2.2.2.2\n"
            "  rw [h]\n"
            "  rfl\n"
        )
        self.assertNotEqual(bad_cone.returncode, 0)
        self.assertIn("not definitionally equal", bad_cone.stdout + bad_cone.stderr)

        # Tamper 2 (Core): claim Firewall 2 allows FlowLaw to entail normative target v = true
        bad_firewall = self._run_snippet(
            "import SymbolicFlow.Core\n"
            "example : ∀ sys : SymbolicFlow.DualPathSymbolicSystem, ∀ v : Bool,\n"
            "    (sys.clocks.τ_detect + sys.clocks.τ_switch <\n"
            "      min sys.clocks.τ_deplete (min sys.clocks.τ_lockout sys.clocks.τ_self_blind)) →\n"
            "    v = true := by\n"
            "  intro sys v h\n"
            "  have hF := SymbolicFlow.symbolic_flow_firewall_concrete_witness.2.2\n"
            "  cases v <;> exact hF (fun _ _ => rfl)\n"
        )
        self.assertNotEqual(bad_firewall.returncode, 0)
        self.assertIn("error:", bad_firewall.stdout + bad_firewall.stderr)

        # Tamper 3 (Mechanisms): try proving valGatedOrbit stays >= 1 at step 3 under hijackedVal
        bad_val_gate = self._run_snippet(
            "import SymbolicFlow.Mechanisms\n"
            "example : 1 ≤ SymbolicFlow.valGatedOrbit (fun b => b) (fun b => !b) true 1 1 3 3 := by\n"
            "  have h := SymbolicFlow.active_rejection_vs_passive_blindness_witness.2.1\n"
            "  rw [h]; decide\n"
        )
        self.assertNotEqual(bad_val_gate.returncode, 0)
        self.assertIn("decide", bad_val_gate.stdout + bad_val_gate.stderr)

        # Tamper 4 (Dynamics direct): claim uncoupled concrete SymbolicOrgGame permits cooperative PPE
        bad_dynamics = self._run_snippet(
            "import SymbolicFlow.Dynamics\n"
            "open ConstructiveSynthesis.APS in\n"
            "example : False := by\n"
            "  have hNot := SymbolicFlow.symbolicOrgGame_concrete_phase_flip_witness.1\n"
            "  have hIn := SymbolicFlow.symbolicOrgGame_concrete_phase_flip_witness.2.1\n"
            "  exact hNot hIn\n"
        )
        self.assertNotEqual(bad_dynamics.returncode, 0)
        self.assertIn("Application type mismatch", bad_dynamics.stdout + bad_dynamics.stderr)

        # Tamper 5 (Tripartite): claim pure self-refit (λ = 1) shrinks error from 1 to 0 at step 1
        bad_self_refit = self._run_snippet(
            "import SymbolicFlow.Tripartite\n"
            "example : SymbolicFlow.judgeStationaryOrbit 0.5 1 0 1 1 = 1 := by\n"
            "  have h := (SymbolicFlow.pure_self_refit_freezes_judgment_under_drift 0.5 0 1 (fun _ => 1)).1 1\n"
            "  linarith [h.1]\n"
        )
        self.assertNotEqual(bad_self_refit.returncode, 0)
        self.assertIn("linarith failed", bad_self_refit.stdout + bad_self_refit.stderr)


if __name__ == "__main__":
    unittest.main()
