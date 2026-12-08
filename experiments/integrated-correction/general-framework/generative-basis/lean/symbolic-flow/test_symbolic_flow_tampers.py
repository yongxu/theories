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
3. Semantic positive typed `example` assertions & 6 negative Lean kernel tampers across Core, Mechanisms, Dynamics, and Tripartite:
   - Tamper 1 (`Core`): claiming aligned symbolic interface total burden is `.fin 6` when witness proves `.fin 3`,
   - Tamper 2 (`Core`): claiming Firewall 2 allows `FlowLaw` to entail normative target `v = true`,
   - Tamper 3 (`Mechanisms`): claiming `valGatedOrbit` under `hijackedVal` stays `>= 1` at step `3`,
   - Tamper 4 (`Dynamics`): claiming uncoupled `SymbolicOrgGame` lies in cooperative `SelfGenSet`,
   - Tamper 5 (`Tripartite`): claiming pure self-refit (`λ = 1`) moves `judgeStationaryOrbit` from `0` to `1`,
   - Tamper 6 (`Tripartite`): claiming `S_bad` (`writeWeight = 1`) matches `S_good` cooperative `SelfGenSet`.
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

OLEAN_ROOT = Path(os.environ.get("BECOMING_OLEAN_ROOT") or (LEAN_ROOT / ".lake" / "build" / "lib" / "lean"))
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

        # Verify zero-axiom isolation rejects column-1, indented, modifier-prefixed, single-line multi-import, AND guillemet-quoted Mathlib/Std imports
        for target_mod in ("SymbolicFlow.Core", "SymbolicFlow.Mechanisms"):
            for bad_line in (
                "import Mathlib.Data.Real.Basic\n",
                "  import Mathlib.Data.Real.Basic\n",
                "public import Mathlib.Data.Real.Basic\n",
                "import Init.Prelude import Std\n",
                "import «Std»\n",
                "import«Std»\n",
                "import all«Std»\n",
                "import «Std».Data.HashMap\n",
                "import Std.Data.HashMap\n",
            ):
                with tempfile.TemporaryDirectory(prefix="sf-iso-tamper-") as tmp:
                    fake = Path(tmp) / "Tampered.lean"
                    fake.write_text(bad_line, encoding="utf-8")
                    index = csf.module_index(require_all=True)
                    tampered_index = dict(index)
                    tampered_index[target_mod] = [fake]
                    self.assertRaises(RuntimeError, csf.check_zero_axiom_isolation, tampered_index)

        # Verify cache keys (sf_module_keys) invalidate when Becoming.Frame changes under indented, public, OR guillemet-quoted import
        for import_stmt in ("  import Becoming.Frame\n", "public import Becoming.Frame\n", "import «Becoming».Frame\n", "import«Becoming».Frame\n"):
            srcs_a = {"Becoming.Frame": b"def x := 1\n", "Child": (import_stmt + "def y := x\n").encode("utf-8")}
            srcs_b = {"Becoming.Frame": b"def x := 2\n", "Child": srcs_a["Child"]}
            keys_a = csf.sf_module_keys(["t"], srcs_a, ["Becoming.Frame", "Child"])
            keys_b = csf.sf_module_keys(["t"], srcs_b, ["Becoming.Frame", "Child"])
            self.assertNotEqual(keys_a["Becoming.Frame"], keys_b["Becoming.Frame"])
            self.assertNotEqual(keys_a["Child"], keys_b["Child"])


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
            "open Becoming ConstructiveSynthesis.APS OverlappingBoundaries in\n"
            "example : ∀ (useZhige : Bool),\n"
            "    Viability.Kernel (SymbolicFlow.valenceReactionProcess true useZhige) (fun m => m = .peace) .peace :=\n"
            "  SymbolicFlow.valenceReactionProcess_clean_stays_peace\n"
            "example : SymbolicFlow.valGatedOrbit (fun b => b) (fun b => !b) true 1 1 3 3 = 0 :=\n"
            "  SymbolicFlow.active_rejection_vs_passive_blindness_witness.2.1\n"
            "example :\n"
            "    (∀ t : Nat, 1 ≤ (SymbolicFlow.trustSpiralOrbit ⟨1, 1, 1, 4, 1, 2, 1, 1, by decide, by decide, by decide⟩ false ⟨4, 2⟩ t).reserve) :=\n"
            "  SymbolicFlow.trust_spiral_two_phase_concrete_witness.2.2.2.2.2.2\n"
            "open OverlappingBoundaries ConstructiveSynthesis.ReflectiveCapture in\n"
            "example :\n"
            "    ∀ {SymA : Type} (M : SymbolicFlow.CrossBoundaryMismatch SymA),\n"
            "      M.valA M.benignSym ≠ M.valB M.benignSym ∧\n"
            "      (Becoming.Viability.Kernel (SymbolicFlow.mismatchReactionProcess M false) grimWarStaticGuard .peace ∧\n"
            "       ¬ OpenFuture (SymbolicFlow.mismatchReactionProcess M false) peaceTarget .peace) ∧\n"
            "      (Becoming.Viability.Kernel (SymbolicFlow.mismatchReactionProcess M true) (fun m => m = .peace ∨ m = .deterrenceHold) .peace ∧\n"
            "       OpenFuture (SymbolicFlow.mismatchReactionProcess M true) peaceTarget .peace) :=\n"
            "  fun M => SymbolicFlow.cross_boundary_mistrigger_vs_zhige_reopening M\n"
            "open OverlappingBoundaries ConstructiveSynthesis.ReflectiveCapture in\n"
            "example :\n"
            "    let M : SymbolicFlow.CrossBoundaryMismatch Bool := ⟨true, fun b => b, fun b => !b, rfl, rfl⟩\n"
            "    ¬ OpenFuture (SymbolicFlow.mismatchReactionProcess M false) peaceTarget .peace ∧\n"
            "    OpenFuture (SymbolicFlow.mismatchReactionProcess M true) peaceTarget .peace :=\n"
            "  SymbolicFlow.cross_boundary_mismatch_concrete_witness\n"
            "open ConstructiveSynthesis.APS in\n"
            "example :\n"
            "    let G : SymbolicFlow.SymbolicOrgGame :=\n"
            "      ⟨1 / 2, by norm_num, by norm_num, 1 / 4, by norm_num, by norm_num,\n"
            "       1, by norm_num, 1, by norm_num, 1, by norm_num⟩\n"
            "    let specU := G.toGameSpec 0 (by unfold SymbolicFlow.effectiveHijackTemptation; norm_num) le_rfl\n"
            "    gc2CoopVec specU ∉ SelfGenSet (gc2Game specU) 1 := by\n"
            "  dsimp only\n"
            "  exact (SymbolicFlow.trust_flow_phase_flip_under_separation\n"
            "    ⟨1 / 2, by norm_num, by norm_num, 1 / 4, by norm_num, by norm_num,\n"
            "     1, by norm_num, 1, by norm_num, 1, by norm_num⟩ (1 / 2)\n"
            "    (by norm_num) (by unfold SymbolicFlow.effectiveHijackTemptation; norm_num)\n"
            "    (by norm_num) (by unfold SymbolicFlow.effectiveHijackTemptation; norm_num)).2.1\n"
            "open ConstructiveSynthesis.APS in\n"
            "example :\n"
            "    ∀ (S : SymbolicFlow.TripartiteSpec) (T₀ δ γ l : ℝ)\n"
            "      (hInit : S.trustGate ≤ T₀)\n"
            "      (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hgl : S.extractGain ≤ l)\n"
            "      (hEffPos : 0 < SymbolicFlow.effectiveHijackTemptation S.extractGain S.trustPenalty (SymbolicFlow.tripartitePassthrough S)),\n"
            "      let G : SymbolicFlow.SymbolicOrgGame :=\n"
            "        ⟨δ, hδ0, hδ1, γ, hγ0, hγ1, S.extractGain, S.hGain, S.trustPenalty, S.hPen, l, hgl⟩\n"
            "      let specS := G.toGameSpec (SymbolicFlow.tripartitePassthrough S) hEffPos (SymbolicFlow.tripartitePassthrough_nonneg S)\n"
            "      (SymbolicFlow.writeAccessCap S.trustRenew S.distortionRate < S.writeWeight →\n"
            "        δ * (1 - γ) < (1 - δ) * SymbolicFlow.effectiveHijackTemptation S.extractGain S.trustPenalty (SymbolicFlow.tripartitePassthrough S) →\n"
            "        (∃ n : Nat, SymbolicFlow.trustLevelLinear T₀ S.writeWeight S.distortionRate S.trustRenew n < S.trustGate) ∧\n"
            "        gc2CoopVec specS ∉ SelfGenSet (gc2Game specS) 1) ∧\n"
            "      (S.writeWeight ≤ SymbolicFlow.writeAccessCap S.trustRenew S.distortionRate →\n"
            "        (1 - δ) * SymbolicFlow.effectiveHijackTemptation S.extractGain S.trustPenalty (SymbolicFlow.tripartitePassthrough S) ≤ δ * (1 - γ) →\n"
            "        (∀ t : Nat, S.trustGate ≤ SymbolicFlow.trustLevelLinear T₀ S.writeWeight S.distortionRate S.trustRenew t) ∧\n"
            "        gc2CoopVec specS ∈ SelfGenSet (gc2Game specS) 1 ∧\n"
            "        (∃ σC VC, VC [] = gc2CoopVec specS ∧ IsPublicPerfectEq (gc2Game specS) σC VC) ∧\n"
            "        gc2DefectVec specS ∈ SelfGenSet (gc2Game specS) 1) :=\n"
            "  SymbolicFlow.tripartite_write_access_and_aps_ppe_dichotomy\n"
            "open ConstructiveSynthesis.APS in\n"
            "example :\n"
            "    let S_bad : SymbolicFlow.TripartiteSpec :=\n"
            "      { trustGate := 2, trustRenew := 1, writeWeight := 1, distortionRate := 2,\n"
            "        extractGain := 1, trustPenalty := 1, accountability := 1,\n"
            "        hGate := by norm_num, hRenew := by norm_num, hW0 := by norm_num, hW1 := by norm_num,\n"
            "        hDist := by norm_num, hGain := by norm_num, hPen := by norm_num,\n"
            "        hAcc0 := by norm_num, hAcc1 := by norm_num }\n"
            "    let S_good : SymbolicFlow.TripartiteSpec :=\n"
            "      { trustGate := 2, trustRenew := 1, writeWeight := 1 / 4, distortionRate := 2,\n"
            "        extractGain := 1, trustPenalty := 1, accountability := 1,\n"
            "        hGate := by norm_num, hRenew := by norm_num, hW0 := by norm_num, hW1 := by norm_num,\n"
            "        hDist := by norm_num, hGain := by norm_num, hPen := by norm_num,\n"
            "        hAcc0 := by norm_num, hAcc1 := by norm_num }\n"
            "    let G : SymbolicFlow.SymbolicOrgGame :=\n"
            "      ⟨1 / 2, by norm_num, by norm_num, 1 / 4, by norm_num, by norm_num,\n"
            "       1, by norm_num, 1, by norm_num, 1, by norm_num⟩\n"
            "    let specBad := G.toGameSpec (SymbolicFlow.tripartitePassthrough S_bad)\n"
            "      (by unfold SymbolicFlow.tripartitePassthrough SymbolicFlow.effectiveHijackTemptation; norm_num)\n"
            "      (SymbolicFlow.tripartitePassthrough_nonneg S_bad)\n"
            "    let specGood := G.toGameSpec (SymbolicFlow.tripartitePassthrough S_good)\n"
            "      (by unfold SymbolicFlow.tripartitePassthrough SymbolicFlow.effectiveHijackTemptation; norm_num)\n"
            "      (SymbolicFlow.tripartitePassthrough_nonneg S_good)\n"
            "    gc2CoopVec specBad ∉ SelfGenSet (gc2Game specBad) 1 ∧\n"
            "    (∃ σC VC, VC [] = gc2CoopVec specGood ∧ IsPublicPerfectEq (gc2Game specGood) σC VC) :=\n"
            "  ⟨SymbolicFlow.tripartite_aps_concrete_witness.2.1, SymbolicFlow.tripartite_aps_concrete_witness.2.2.2⟩\n"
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
            "example : False :=\n"
            "  SymbolicFlow.symbolic_flow_firewall_concrete_witness.2.2 (fun _ _ _ => by rfl)\n"
        )
        self.assertNotEqual(bad_firewall.returncode, 0)
        self.assertIn("Tactic `rfl` failed", bad_firewall.stdout + bad_firewall.stderr)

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
            "  let G : SymbolicFlow.SymbolicOrgGame :=\n"
            "    ⟨1 / 2, by norm_num, by norm_num, 1 / 4, by norm_num, by norm_num,\n"
            "     1, by norm_num, 1, by norm_num, 1, by norm_num⟩\n"
            "  have hFlip := SymbolicFlow.trust_flow_phase_flip_under_separation G (1 / 2)\n"
            "    (by norm_num) (by unfold SymbolicFlow.effectiveHijackTemptation; norm_num)\n"
            "    (by norm_num) (by unfold SymbolicFlow.effectiveHijackTemptation; norm_num)\n"
            "  exact hFlip.2.1 hFlip.2.2.2.1\n"
        )
        self.assertNotEqual(bad_dynamics.returncode, 0)
        self.assertIn("Application type mismatch", bad_dynamics.stdout + bad_dynamics.stderr)

        # Tamper 5 (Tripartite self-refit): claim pure self-refit (λ = 1) moves judge from 0 to 1 at step 1
        bad_self_refit = self._run_snippet(
            "import SymbolicFlow.Tripartite\n"
            "example : SymbolicFlow.judgeStationaryOrbit 0.5 1 0 1 1 = 1 := by\n"
            "  have h := (SymbolicFlow.pure_self_refit_freezes_judgment_under_drift 0.5 0 1 (fun _ => 1)).1 1\n"
            "  linarith [h.1]\n"
        )
        self.assertNotEqual(bad_self_refit.returncode, 0)
        self.assertIn("linarith failed", bad_self_refit.stdout + bad_self_refit.stderr)

        # Tamper 6 (Tripartite coupled write-cap): claim S_bad (writeWeight = 1) permits S_good cooperative PPE
        bad_tripartite_ppe = self._run_snippet(
            "import SymbolicFlow.Tripartite\n"
            "open ConstructiveSynthesis.APS in\n"
            "example : False := by\n"
            "  have hNot := SymbolicFlow.tripartite_aps_concrete_witness.2.1\n"
            "  have hPPE := SymbolicFlow.tripartite_aps_concrete_witness.2.2.2\n"
            "  exact hNot ((mem_selfGenSet_iff_ppe _ _).mpr hPPE)\n"
        )
        self.assertNotEqual(bad_tripartite_ppe.returncode, 0)
        self.assertIn("Application type mismatch", bad_tripartite_ppe.stdout + bad_tripartite_ppe.stderr)


if __name__ == "__main__":
    unittest.main()
