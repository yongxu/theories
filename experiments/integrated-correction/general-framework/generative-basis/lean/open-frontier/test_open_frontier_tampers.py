#!/usr/bin/env python3
"""`OpenFrontier` semantic tamper, L1/project-L3 isolation, & Firewall-2 test suite.

AI-written (`OpenFrontier` tamper suite, 3 December 2026) under `-O`-safe `unittest`.
Verifies:
1. Build freshness (`.lake/build/lib/lean/OpenFrontier.olean` is at least as fresh as sources) and
   static import isolation (`ConcernMorphogenesis` and `EvolvingCertificatesCore` have zero direct
   `Std`, `Mathlib`, or project-L2/L3 imports; `Becoming` never imports `OpenFrontier`;
   `OpenFrontier` has zero project-L3 imports).
2. Negative isolation tampers (direct `import Std`/`Mathlib` in L1 and `QuantumOperatorLayer` in L2
   fail `check_isolation`) and source-scanner tamper rejection (`sorry`, `axiom`, `MARKET_WORDS`,
   `private`, non-import-only root).
3. Positive `#check @` + explicit-type compilation across all six frontier tracks and
   `OpenFrontier.Synthesis`.
4. Semantic negative Lean kernel tampers across `OF1`–`OF6` (verifying strengthened/firewall-breaking
   claims referencing real `OpenFrontier` declarations fail Lean type/proof checking after clean
   imports, never from missing-import errors).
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
import check_open_frontier as cof  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "300"))


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    command, _, _ = core.resolve_lean(HERE, cof.TOOLCHAIN, cof.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(cof.MATHLIB_REVISION, cof.TOOLCHAIN)
    return command, mpaths


def run_lean(command: list[str], mpaths: list[Path], args: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(OLEAN_ROOT)] + [str(p) for p in mpaths])
    return subprocess.run([*command, *args], capture_output=True, text=True, env=env, timeout=TIMEOUT)


class TestOpenFrontierIsolationAndHygiene(unittest.TestCase):
    """Static L1/L2 import isolation, negative isolation tampers, .olean freshness, & scanner hygiene."""

    def test_olean_freshness_and_import_isolation(self) -> None:
        root_olean = OLEAN_ROOT / "OpenFrontier.olean"
        if not root_olean.is_file():
            self.fail(f"Missing built {root_olean}; run `lake build OpenFrontier` first.")
        root_mtime = root_olean.stat().st_mtime
        index = cof.module_index(require_all=True)
        for mod in cof.OF_MODULES:
            src_mtime = index[mod][0].stat().st_mtime
            if root_mtime < src_mtime:
                self.fail(f"Stale .olean tree: {root_olean} older than {index[mod][0]}; rebuild OpenFrontier.")
        cof.check_isolation(index)
        for mod in cof.SUBMODULES:
            decls = cof.scan_of_module(mod, index[mod][0].read_bytes())
            if len(decls) <= 0:
                self.fail(f"Expected non-empty declarations for {mod}")
        root_decls = cof.scan_of_module("OpenFrontier", index["OpenFrontier"][0].read_bytes())
        if root_decls != []:
            self.fail(f"Expected empty import-only root barrel, got {root_decls}")

    def test_tamper_isolation_rejects_direct_std_mathlib_and_l3(self) -> None:
        index = cof.module_index(require_all=True)
        with tempfile.TemporaryDirectory(prefix="of-iso-") as tmp:
            tdir = Path(tmp)
            # 1. Inject direct `import Std` into L1 zero-axiom module
            l1_std = tdir / "ConcernStd.lean"
            l1_std.write_text(
                "import Std\n" + index["OpenFrontier.ConcernMorphogenesis"][0].read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            fake_idx_std = dict(index)
            fake_idx_std["OpenFrontier.ConcernMorphogenesis"] = [l1_std]
            self.assertRaises(RuntimeError, cof.check_isolation, fake_idx_std)

            # 2. Inject `import Mathlib.Data.Real.Basic` into L1 zero-axiom module
            l1_math = tdir / "EvolveMath.lean"
            l1_math.write_text(
                "import Mathlib.Data.Real.Basic\n"
                + index["OpenFrontier.EvolvingCertificatesCore"][0].read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            fake_idx_math = dict(index)
            fake_idx_math["OpenFrontier.EvolvingCertificatesCore"] = [l1_math]
            self.assertRaises(RuntimeError, cof.check_isolation, fake_idx_math)

            # 3. Inject forbidden project-L3 `import QuantumOperatorLayer.Basic` into L2 module
            l2_l3 = tdir / "ZhigeL3.lean"
            l2_l3.write_text(
                "import QuantumOperatorLayer.Basic\n"
                + index["OpenFrontier.AsymmetricZhige"][0].read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            fake_idx_l3 = dict(index)
            fake_idx_l3["OpenFrontier.AsymmetricZhige"] = [l2_l3]
            self.assertRaises(RuntimeError, cof.check_isolation, fake_idx_l3)

    def test_tamper_forbidden_tokens_rejected(self) -> None:
        base = "import Becoming.Viability\nnamespace T\ndef ok : Nat := 0\nend T\n"
        self.assertRaises(RuntimeError, cof.scan_of_module, "OpenFrontier.Tmp", (base + "theorem bad : False := by sorry\n").encode())
        self.assertRaises(RuntimeError, cof.scan_of_module, "OpenFrontier.Tmp", (base + "axiom badAx : False\n").encode())
        self.assertRaises(RuntimeError, cof.scan_of_module, "OpenFrontier.Tmp", (base + "def profitBudget : Nat := 1\n").encode())
        self.assertRaises(RuntimeError, cof.scan_of_module, "OpenFrontier.Tmp", (base + "private def hid : Nat := 1\n").encode())
        self.assertRaises(RuntimeError, cof.scan_of_module, "OpenFrontier", "import OpenFrontier.Synthesis\ndef extra : Nat := 0\n".encode())


class TestOpenFrontierSemanticTampers(unittest.TestCase):
    """Positive synthesis + explicit-type checks and 6 negative Lean semantic tampers (OF1-OF6)."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_snippet(self, body: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="of-tamper-") as tmp:
            path = Path(tmp) / "Tamper.lean"
            path.write_text(body, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(path)])

    def _assert_clean_semantic_rejection(self, import_mod: str, check_decl: str, bad_body: str, msg: str) -> None:
        ctrl = self._run_snippet(f"import {import_mod}\n#check @{check_decl}\n")
        if ctrl.returncode != 0:
            self.fail(f"Tamper control failed for {import_mod} / {check_decl}:\n{ctrl.stdout}\n{ctrl.stderr}")
        bad = self._run_snippet(f"import {import_mod}\n{bad_body}")
        if bad.returncode == 0:
            self.fail(msg)
        combined = bad.stdout + "\n" + bad.stderr
        for bad_err in ("unknown identifier", "unknown constant", "bad import", "object file"):
            if bad_err in combined:
                self.fail(f"Negative tamper failed for wrong reason ({bad_err}):\n{combined}")

    def test_positive_all_six_tracks_and_expected_types(self) -> None:
        ok = self._run_snippet(
            "import OpenFrontier\n"
            "#check @OpenFrontier.ConcernMorphogenesis.reflux_forces_partition_split\n"
            "#check @OpenFrontier.EvolvingCertificatesCore.two_phase_bridge_restores_all_interleavings_safe\n"
            "#check @OpenFrontier.EvolvingCertificates.hysteretic_small_gain_upgrade_theorem\n"
            "#check @OpenFrontier.NonMarkovRobustness.deflated_ville_restores_anytime_validity\n"
            "#check @OpenFrontier.BasinSelectionFirewall.stochastic_stability_cooperative_basin_iff\n"
            "#check @OpenFrontier.InfiniteDimAndRecovery.l1_nat_infinite_dim_operational_dpi\n"
            "#check @OpenFrontier.InfiniteDimAndRecovery.petz_approximate_recovery_bound\n"
            "#check @OpenFrontier.AsymmetricZhige.radical_asymmetry_exhausts_mechanics_hits_firewall2\n"
            "#check @OpenFrontier.Synthesis.open_frontier_six_questions_witness\n"
            "noncomputable example\n"
            "    (layers : List OpenFrontier.Synthesis.L1MarkovResidualSpec) {Λ : ℝ}\n"
            "    (hSum : ((layers.map OpenFrontier.Synthesis.L1MarkovResidualSpec.toResidualLayer).map (fun l => l.lam)).sum ≤ Λ)\n"
            "    (ρ σ : OperationalSpace.State OpenFrontier.InfiniteDimAndRecovery.l1BaseNormSpace) :\n"
            "    let stack := PassThrough.composeResidualStack OpenFrontier.InfiniteDimAndRecovery.l1BaseNormSpace\n"
            "      (layers.map OpenFrontier.Synthesis.L1MarkovResidualSpec.toResidualLayer)\n"
            "    (¬ ∃ (N : ℕ) (T : OpenFrontier.InfiniteDimAndRecovery.L1Seq →ₗ[ℝ] (Fin N → ℝ)),\n"
            "        Function.Injective T) ∧\n"
            "      ((1 - 2 * Λ) * OpenFrontier.InfiniteDimAndRecovery.l1BaseNormSpace.baseDist ρ.val σ.val ≤\n"
            "        OpenFrontier.InfiniteDimAndRecovery.l1BaseNormSpace.baseDist (stack.map ρ.val) (stack.map σ.val)) ∧\n"
            "      (OpenFrontier.InfiniteDimAndRecovery.l1BaseNormSpace.baseDist (stack.map ρ.val) (stack.map σ.val) ≤\n"
            "        OpenFrontier.InfiniteDimAndRecovery.l1BaseNormSpace.baseDist ρ.val σ.val) :=\n"
            "  OpenFrontier.Synthesis.l1_infinite_dim_residual_stack_passthrough layers hSum ρ σ\n"
        )
        if ok.returncode != 0:
            self.fail(f"Positive OpenFrontier #check / expected-type check failed:\n{ok.stdout}\n{ok.stderr}")

    def test_tamper_of1_coarse_reflux_cannot_give_exact_summary(self) -> None:
        self._assert_clean_semantic_rejection(
            "OpenFrontier.ConcernMorphogenesis",
            "OpenFrontier.ConcernMorphogenesis.reflux_forces_partition_split",
            "example : Becoming.Kernel.Modal.ExactSummary "
            "OpenFrontier.ConcernMorphogenesis.refluxLive "
            "OpenFrontier.ConcernMorphogenesis.coarseObs := by\n"
            "  exact OpenFrontier.ConcernMorphogenesis.reflux_forces_partition_split.1.1\n",
            "OF1 tamper: coarseObs must NOT satisfy ExactSummary refluxLive coarseObs",
        )

    def test_tamper_of2_and_of3_violations_rejected(self) -> None:
        self._assert_clean_semantic_rejection(
            "OpenFrontier.EvolvingCertificates",
            "OpenFrontier.EvolvingCertificates.naive_async_cyclic_small_gain_breach_witness",
            "example : Becoming.Viability.Kernel\n"
            "    (OperationalSpace.Willems.crossFeedbackProcess\n"
            "      (OperationalSpace.Willems.gainComp (3 / 2))\n"
            "      (OperationalSpace.Willems.gainComp (3 / 2)))\n"
            "    (fun x => OperationalSpace.Willems.smallGainStorage\n"
            "      (OperationalSpace.Willems.gainComp (3 / 2))\n"
            "      (OperationalSpace.Willems.gainComp (3 / 2)) (3 / 2) (3 / 2) x ≤ 1)\n"
            "    (1, 0) := by\n"
            "  exact OpenFrontier.EvolvingCertificates.hysteretic_small_gain_upgrade_theorem\n",
            "OF2 tamper: unguarded (3/2, 3/2) cross-feedback loop must fail Kernel proof",
        )
        self._assert_clean_semantic_rejection(
            "OpenFrontier.NonMarkovRobustness",
            "OpenFrontier.NonMarkovRobustness.naive_ville_breaks_under_positive_drift_bias",
            "example : ∀ (K : List Bool → ObservationalFidelity.FinDist Bool) (M : List Bool → ℝ),\n"
            "    OpenFrontier.NonMarkovRobustness.IsDriftBiasedSupermartingale K (fun _ => 1 / 2) M →\n"
            "    ConstructiveSynthesis.Ville.IsNonnegSupermartingale K M := by\n"
            "  intro K M hBias\n"
            "  exact OpenFrontier.NonMarkovRobustness.deflatedProcess_isNonnegSupermartingale K M (fun _ => 1 / 2)\n",
            "OF3 tamper: positive drift bias η=1/2 cannot yield nominal IsNonnegSupermartingale K M",
        )

    def test_tamper_of4_firewall2_and_of5_infinite_dim_rejected(self) -> None:
        # OF4: Firewall 2 cannot coerce an uncoupled Target from an Independent law
        self._assert_clean_semantic_rejection(
            "OpenFrontier.BasinSelectionFirewall",
            "OpenFrontier.BasinSelectionFirewall.basin_steering_preserves_evaluative_independence",
            "example {D V : Type} (law Target : D → V → Prop)\n"
            "    (hInd : Becoming.EvaluativeIndependence.Independent law)\n"
            "    {d : D} {v v₀ : V} (h : law d v) (hc : ¬ Target d v₀) :\n"
            "    ∀ d' v', law d' v' → Target d' v' := by\n"
            "  intro d' v' h'\n"
            "  exact False.elim (hc h')\n",
            "OF4 Firewall-2 tamper: coercing Target from Independent law must be rejected",
        )
        # OF5: l1Seq cannot inject into Fin 4 -> R
        self._assert_clean_semantic_rejection(
            "OpenFrontier.InfiniteDimAndRecovery",
            "OpenFrontier.InfiniteDimAndRecovery.l1BaseNormSpace_infinite_dim",
            "example : ∃ (N : ℕ) (T : OpenFrontier.InfiniteDimAndRecovery.L1Seq →ₗ[ℝ] (Fin N → ℝ)),\n"
            "    Function.Injective T := ⟨0, 0, fun a b _ => by ext; simp⟩\n",
            "OF5 tamper: false finite embedding of L1Seq must be rejected",
        )

    def test_tamper_of6_above_horizon_cannot_deter(self) -> None:
        self._assert_clean_semantic_rejection(
            "OpenFrontier.AsymmetricZhige",
            "OpenFrontier.AsymmetricZhige.asymmetric_zhige_concrete_witness",
            "example : OpenFrontier.AsymmetricZhige.netPredationGain 2 1 1 1 4 4 (1 / 4) 3 ≤ 0 := by\n"
            "  have h := OpenFrontier.AsymmetricZhige.asymmetric_zhige_concrete_witness.2.2.2.2.2 3\n"
            "  linarith\n",
            "OF6 tamper: above-horizon net predation gain <= 0 must be rejected by Lean",
        )


if __name__ == "__main__":
    unittest.main()
