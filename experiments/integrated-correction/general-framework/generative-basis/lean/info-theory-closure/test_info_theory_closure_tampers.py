#!/usr/bin/env python3
"""`InfoTheoryClosure` receipt sanity, import isolation, scanner hygiene, and semantic tamper tests.

AI-written (Row FPC1 tamper suite, 5 December 2026) under `-O`-safe `unittest`.
Verifies:
1. Verification receipt sanity (`status == "passed"`, `0` axioms `[]` on `InfoTheoryClosure.ContextSideInfo`,
   standard Mathlib axioms only on `FanoSlepianWolf` & `RateDistortionBridge`, non-zero theorem counts).
2. Import isolation (`ContextSideInfo` isolated from Mathlib/L2/L3; `Becoming` never imports
   `InfoTheoryClosure`) and source-scanner tamper rejection (`sorry`, `axiom`, `private`, `MARKET_WORDS`).
3. Semantic negative Lean kernel tampers (compiling `InfoTheoryClosure` into an isolated temp dir so
   this suite works both before and after `HC1` registers `InfoTheoryClosure` in `lakefile.toml`):
   - Positive baseline (`#check @` on all flagship theorems across all 3 submodules).
   - Tamper 1: dropping `2 ≤ ctxs.length` in `single_polymorphic_op_one_vs_k` fails (`[0]` has length `1`).
   - Tamper 2: merging two distinct same-context messages cannot satisfy `FiberIndep`
     (contradicted by `same_context_polysemy_cannot_collapse`).
   - Tamper 3: compressing `polysemyDist` into `Fin 1` cannot achieve `P_e = 0`
     (contradicted by `chinese_polysemy_sub_boundary_error_pos`).
   - Tamper 4 (Rule 2 wall): under decoupled context `decoupledDist`, 2-symbol polysemic coding
     cannot achieve `P_e = 0` (contradicted by `rule2_context_decoupling_breaks_polysemy_wall`).
   - Tamper 5: claiming `rdLagrangian < ∑ x, PX.w x * rdDualPotential r d β x` fails
     (contradicted by `rdLagrangian_ge_dual`).
   - Tamper 6 (Firewall 2): claiming `FiberIndep` or Rate–Distortion optimality entails a false
     external target fails (contradicted by `sideInfo_compression_not_entails_value` &
     `rd_optimality_not_entails_evaluative_target`).
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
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
import check_info_theory_closure as citc  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = Path(os.environ.get("BECOMING_OLEAN_ROOT") or (mc.resolve_common_lean_root() / ".lake" / "build" / "lib" / "lean"))
LAKE_OLEAN_ROOT = mc.resolve_common_lean_root() / ".lake" / "build" / "lib" / "lean"
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise AssertionError(str(msg))


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    command, _, _ = core.resolve_lean(HERE, citc.TOOLCHAIN, citc.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(citc.MATHLIB_REVISION, citc.TOOLCHAIN)
    return command, mpaths


def run_lean(
    command: list[str],
    mpaths: list[Path],
    extra_olean_dir: Path,
    args: list[str],
    cwd: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = env.get("LEAN_NUM_THREADS", "2")
    olean_dirs = [str(extra_olean_dir), str(OLEAN_ROOT)]
    if str(LAKE_OLEAN_ROOT) not in olean_dirs:
        olean_dirs.append(str(LAKE_OLEAN_ROOT))
    env["LEAN_PATH"] = ":".join(olean_dirs + [str(p) for p in mpaths])
    return subprocess.run(
        [*command, *args],
        cwd=cwd,
        capture_output=True,
        text=True,
        env=env,
        timeout=TIMEOUT,
    )


class TestInfoTheoryClosureReceiptAndHygiene(unittest.TestCase):
    """Receipt checks, import isolation, and source-scanner tamper rejection."""

    def test_receipt_passed_and_zero_axiom_core(self) -> None:
        if os.environ.get("BECOMING_SKIP_RECEIPT_TEST") == "1":
            return
        require(citc.RECEIPT.is_file(), f"Missing verification receipt: {citc.RECEIPT}")
        data = json.loads(citc.RECEIPT.read_text(encoding="utf-8"))
        self.assertEqual(data.get("status"), "passed")
        mods = {m["module"]: m for m in data.get("modules", [])}
        self.assertIn("InfoTheoryClosure.ContextSideInfo", mods)
        self.assertIn("InfoTheoryClosure.FanoSlepianWolf", mods)
        self.assertIn("InfoTheoryClosure.RateDistortionBridge", mods)
        self.assertIn("InfoTheoryClosure", mods)
        self.assertGreater(mods["InfoTheoryClosure.ContextSideInfo"]["theorems"], 0)
        self.assertGreater(mods["InfoTheoryClosure.FanoSlepianWolf"]["theorems"], 0)
        self.assertGreater(mods["InfoTheoryClosure.RateDistortionBridge"]["theorems"], 0)
        for dname, axs in mods["InfoTheoryClosure.ContextSideInfo"]["axiom_dependencies"].items():
            self.assertEqual(axs, [], f"Non-empty axioms on ContextSideInfo decl {dname}: {axs}")
        env_ctx = data.get("environment_audit", {}).get("InfoTheoryClosure.ContextSideInfo", {})
        self.assertEqual(env_ctx.get("axioms", None), [])

    def test_import_isolation_and_scanner_tampers(self) -> None:
        index = citc.module_index(require_all=True)
        citc.check_zero_axiom_isolation(index)
        core_closure = citc.closure(index, "Becoming")
        for mod in citc.ITC_MODULES:
            self.assertNotIn(mod, core_closure)

        base = "import Becoming.Kernel.Modal\nnamespace T\ndef ok : Nat := 0\nend T\n"
        self.assertRaises(RuntimeError, citc.scan_itc_module, "InfoTheoryClosure.Tmp", (base + "theorem bad : False := by sorry\n").encode())
        self.assertRaises(RuntimeError, citc.scan_itc_module, "InfoTheoryClosure.Tmp", (base + "axiom badAx : False\n").encode())
        self.assertRaises(RuntimeError, citc.scan_itc_module, "InfoTheoryClosure.Tmp", (base + "def priceCheck : Nat := 1\n").encode())
        self.assertRaises(RuntimeError, citc.scan_itc_module, "InfoTheoryClosure.Tmp", (base + "private def hidden : Nat := 1\n").encode())


class TestInfoTheoryClosureSemanticTampers(unittest.TestCase):
    """Verify positive Lean baseline compiles and dropped-premise / wall tampers fail."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()
        cls.tmp_root = Path(tempfile.mkdtemp(prefix="itc-tampers-"))
        if not all((OLEAN_ROOT / (mod.replace(".", "/") + ".olean")).is_file() for mod in citc.ITC_MODULES):
            (cls.tmp_root / "InfoTheoryClosure").mkdir(parents=True, exist_ok=True)
            for mod in citc.ITC_MODULES:
                src = HERE / (mod.replace(".", "/") + ".lean")
                rel = mod.replace(".", "/")
                olean = cls.tmp_root / (rel + ".olean")
                proc = run_lean(cls.command, cls.mpaths, cls.tmp_root, ["-o", str(olean), str(src)])
                require(proc.returncode == 0, f"Failed to build {mod} for tamper suite:\n{proc.stdout}\n{proc.stderr}")

    @classmethod
    def tearDownClass(cls) -> None:
        shutil.rmtree(cls.tmp_root, ignore_errors=True)

    def _run_snippet(self, body: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="itc-snip-") as tmp:
            path = Path(tmp) / "Tamper.lean"
            path.write_text(body, encoding="utf-8")
            return run_lean(self.command, self.mpaths, self.tmp_root, [str(path)])

    def test_01_positive_baseline(self) -> None:
        ok = self._run_snippet(
            "import InfoTheoryClosure\n"
            "open InfoTheoryClosure.ContextSideInfo InfoTheoryClosure.FanoSlepianWolf InfoTheoryClosure.RateDistortionBridge\n"
            "#check @sideInfoDecodableRel_iff_fiberIndep\n"
            "#check @sideInfoDecodableFn_iff_fiberIndep_on\n"
            "#check @exactSummary_on_compatState_iff_fiberIndep\n"
            "#check @polymorphic_operator_factorization_saving\n"
            "#check @single_polymorphic_op_one_vs_k\n"
            "#check @same_context_polysemy_cannot_collapse\n"
            "#check @postprocess_cannot_heal_confusable_merge\n"
            "#check @sideInfo_compression_not_entails_value\n"
            "#check @fiberIndep_iff_isColoring\n"
            "#check @fano_inequality\n"
            "#check @slepian_wolf_converse_fano\n"
            "#check @chinese_polysemy_slepian_wolf_witness\n"
            "#check @chinese_polysemy_sub_boundary_error_pos\n"
            "#check @rule2_context_decoupling_breaks_polysemy_wall\n"
            "#check @rateRelPrior_eq_mutualInfo_add_kl\n"
            "#check @wrong_prior_strictly_inflates_rate_wall\n"
            "#check @rdLagrangian_sub_dual_eq_kl\n"
            "#check @rate_distortion_tradeoff_wall\n"
            "#check @discrete_sweet_spot_to_continuous_dv_bridge\n"
            "#check @continuous_rd_sweet_spot_witness\n"
            "#check @rd_optimality_not_entails_evaluative_target\n"
        )
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

    def test_02_tamper_drop_two_contexts_in_polymorphic_saving(self) -> None:
        tamper_k1 = self._run_snippet(
            "import InfoTheoryClosure.ContextSideInfo\n"
            "open InfoTheoryClosure.ContextSideInfo\n"
            "example : ([0] : List Nat).length = 1 ∧ 1 < ([0] : List Nat).length := by\n"
            "  have h := single_polymorphic_op_one_vs_k [0] (0 : Nat) id [(0, 0)] ⟨fun h => (nomatch h), trivial⟩ (by decide) (fun _ h => h) (fun _ _ _ _ h => h)\n"
            "  exact ⟨h.1, h.2.1⟩\n"
        )
        self.assertNotEqual(tamper_k1.returncode, 0)

    def test_03_tamper_same_context_merge_cannot_be_fiber_indep(self) -> None:
        tamper_same_ctx = self._run_snippet(
            "import InfoTheoryClosure.ContextSideInfo\n"
            "open InfoTheoryClosure.ContextSideInfo\n"
            "example : FiberIndep (fun (_ : Bool) (_ : Unit) => True) (fun _ => ()) := by\n"
            "  have h := same_context_polysemy_cannot_collapse (fun (_ : Bool) (_ : Unit) => True) (fun _ => ()) (m₁ := false) (m₂ := true) (c₀ := ()) (by decide) trivial trivial rfl\n"
            "  exact False.elim (h.1 (fun _ _ _ _ => rfl))\n"
        )
        self.assertNotEqual(tamper_same_ctx.returncode, 0)

    def test_04_tamper_slepian_wolf_sub_boundary_zero_error(self) -> None:
        tamper_sw = self._run_snippet(
            "import InfoTheoryClosure.FanoSlepianWolf\n"
            "open InfoTheoryClosure.FanoSlepianWolf\n"
            "example (q : Fin 4 → Fin 1) (dec : Fin 1 × Fin 2 → Fin 4) :\n"
            "    decodeErrorProb (encodeWithSideInfo q polysemyDist) dec = 0 := by\n"
            "  have h := chinese_polysemy_sub_boundary_error_pos q dec\n"
            "  linarith\n"
        )
        self.assertNotEqual(tamper_sw.returncode, 0)

    def test_05_tamper_rule2_decoupled_context_zero_error(self) -> None:
        tamper_decoupled = self._run_snippet(
            "import InfoTheoryClosure.FanoSlepianWolf\n"
            "open InfoTheoryClosure.FanoSlepianWolf\n"
            "example : decodeErrorProb (encodeWithSideInfo polysemyEncode decoupledDist) polysemyDecode = 0 := by\n"
            "  have h := rule2_context_decoupling_breaks_polysemy_wall polysemyEncode polysemyDecode\n"
            "  linarith\n"
        )
        self.assertNotEqual(tamper_decoupled.returncode, 0)

    def test_06_tamper_rd_lagrangian_below_dual(self) -> None:
        tamper_rd = self._run_snippet(
            "import InfoTheoryClosure.RateDistortionBridge\n"
            "open InfoTheoryClosure.RateDistortionBridge ProbabilityCore.DonskerVaradhan FiniteProb\n"
            "example (PX : FinDist Bool) (r : Bool → ℝ) (d : Bool → Bool → ℝ) (W : Bool → Bool → ℝ)\n"
            "    (hR : IsFullSupportPrior Finset.univ r) (hW : IsStochasticKernel W) :\n"
            "    rdLagrangian PX r d 1 W < ∑ x : Bool, PX.w x * rdDualPotential r d 1 x := by\n"
            "  have h := rdLagrangian_ge_dual PX r d hR W hW (by norm_num)\n"
            "  linarith\n"
        )
        self.assertNotEqual(tamper_rd.returncode, 0)

    def test_07_tamper_firewall2_fiber_indep_entails_false_target(self) -> None:
        tamper_fw2 = self._run_snippet(
            "import InfoTheoryClosure.ContextSideInfo\n"
            "open InfoTheoryClosure.ContextSideInfo\n"
            "example : ∀ (q : Bool → Bool) (v : Bool), FiberIndep (fun (m : Bool) (c : Bool) => m = c) q → v = true := by\n"
            "  intro q v hInd\n"
            "  exact False.elim (sideInfo_compression_not_entails_value (M := Bool) (C := Bool) (Sym := Bool) (V := Bool)\n"
            "    (fun m c => m = c) (q₀ := id) (fun _ _ h _ => h) (Target := fun b => b = true) (v₀ := false) (by decide)\n"
            "    (fun _ _ _ => rfl))\n"
        )
        self.assertNotEqual(tamper_fw2.returncode, 0)


if __name__ == "__main__":
    unittest.main()
