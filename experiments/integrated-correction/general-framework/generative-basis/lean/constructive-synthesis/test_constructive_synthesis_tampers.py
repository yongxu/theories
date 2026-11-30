#!/usr/bin/env python3
"""Constructive Synthesis (`ConstructiveSynthesis`) semantic tamper, 0-axiom, hygiene & Board Rule 9 suite.

AI-written (Wave 3A/3B Packaging, 28 November 2026) under `-O`-safe `unittest` (zero bare
`assert` statements, zero hardcoded user home paths). Verifies:

1. **Hygiene, Import Isolation, `-O` Safety & `0`-Axiom Enforcement (`TestConstructiveSynthesisHygieneAndIsolation`):**
   - `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture` directly imports ONLY `Becoming.*`
     and NEVER transitively imports `Mathlib`, `OperationalSpace`, `ObservationalFidelity`,
     `FreeEnergyReals`, `QuantumOperatorLayer`, `UniversalKernel`, or sibling
     `ConstructiveSynthesis.*` modules.
   - Frozen `Becoming` core never imports any `ConstructiveSynthesis` module.
   - All 8 modules (`7` submodules + `ConstructiveSynthesis` root) pass `scan_constructive_module`
     (`AI-written` provenance, zero hardcoded user paths, `module_checker.strict_scan` + legacy
     cross-check, zero disallowed tokens, zero `MARKET_WORDS`).
   - AST audit confirms zero bare `assert` statements in `check_constructive_synthesis.py` and in
     this test module itself.
   - Live Lean kernel `#print axioms` + `audit_module_environment(..., allowed_axioms=ZERO_AXIOMS)`
     on `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture` confirms `[]` axioms across every
     source declaration (and rejects a synthetic tamper injecting `Classical.choice` or `propext`
     into a source declaration).
2. **Seven Semantic Negative Tampers Across All 7 Submodules (`TestConstructiveSynthesisNegativeTampers`):**
   Each test pairs a compiling positive baseline against Lean kernel rejection of the falsified
   statement / violated boundary hypothesis:
   - (1) `PartialObsSynthesis`: probe reserve boundary (`res = 5` wins vs. `res = 4` rejected) and
     safety-active coupled bus-sag headroom (`res = 7` wins vs. ignoring coupling at `res = 5`
     rejected).
   - (2) `APSSelfGeneration`: Guarded-Commons `(δ, γ)` cooperation phase transition
     (`gc2WitnessAbove` wins vs. `gc2WitnessBelow` rejected for both `coop_in_selfGenSet_of_threshold`
     and `coexistence_preserves_not_entails`).
   - (3) `ReflectiveCaptureAndOpenFuture`: sharp competing-clocks strict tie wall
     (`τ_detect + τ_switch = 5 < 6` escapes vs. tie `5 = 5` rejected, plus source mutation flipping
     `<` to `≤` in `reflective_competing_clocks_iff` rejected), and `AG EF` open-future separation
     from static safety (`irreversibleBranchProcess` fails `OpenFuture`).
   - (4) `VilleSupermartingale`: exact Ville sharpness at `α = 1/4` (claiming tighter bound `≤ 1/5`
     rejected) and composite-null violation (`w true = 3/4 > p₀ = 1/4` rejected by
     `kt_bernoulli_eprocess_anytime_valid`).
   - (5) `ExponentialBarrierCrossing`: drift-away regime (`p = 1/4 < 1/2` succeeds vs.
     drift toward the barrier `p = 3/4` rejected by `biasedWalk_crossing_le_ratio_pow`, and
     non-positive `β = 0` rejected by `crossing_le_exp`).
   - (6) `WaldChernoffDetection`: active probe (`maxActionKL = (1/2) * log 3 > 0`) achieves
     `α₁ + β₁ = 1/2 < 1` vs. passive blindness (`maxActionKL = 0` rejected by
     `wald_chernoff_lower_bound`, and claiming `α_T + β_T < 1` under passive channels rejected).
   - (7) `NonStationarySGDTracking`: stable tracking (`μ = 1, L = 2, η = 1/2 < 2/L, R = 1`)
     certifies `Becoming.Viability.Kernel` vs. overshoot step size `η = 3/2 > 2/L` rejected and
     sub-asymptotic tracking radius `R = 1/2 < 1` rejected (escaping in 1 step).
3. **Board Rule 9 `getUsedConstantsAsSet` Verification (`TestConstructiveSynthesisRule9Joins`):**
   - `ExponentialBarrierCrossing.crossing_le_exp_of_dvObjective` calls
     `OperationalSpace.DonskerVaradhan.dvObjective_tiltedLaw`.
   - `ExponentialBarrierCrossing.crossing_le_exp` calls
     `ConstructiveSynthesis.Ville.anytime_ville_inequality_live`.
   - `APSSelfGeneration.coexistence_preserves_not_entails` calls
     `Becoming.EvaluativeIndependence.Independent.cannot_entail_dep` and
     `Becoming.EvaluativeIndependence.independent_of_dynamics`.
   - `ReflectiveCaptureAndOpenFuture.lawvere_reflective_blind_spot` calls
     `Becoming.Diagonal.gap_unsaid`.
   - `ReflectiveCaptureAndOpenFuture.openFuture_not_entails_target_choice` calls
     `Becoming.EvaluativeIndependence.Independent.entails_iff_universal_at_dep`.
   - `WaldChernoffDetection.log_sum_ineq` calls `Becoming.FreeEnergy.surprisal_le_freeEnergy`.
   - `NonStationarySGDTracking.moving_target_sgd_certifies_kernel` calls
     `Becoming.Viability.certificate_disturbed_iff` and `Becoming.Viability.history_reach`.
   - `PartialObsSynthesis.winningBelief_closedLoop_viability_kernel` calls
     `Becoming.Viability.Certificate.kernel`.
   - `ConstructiveSynthesis.constructive_synthesis_seven_pillars_conjunction` joins flagship theorems from all
     7 submodules directly in its kernel proof term.
"""
from __future__ import annotations

import ast
import atexit
import json
import os
from pathlib import Path
import re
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
import check_constructive_synthesis as ccs  # noqa: E402
import module_checker as mc  # noqa: E402

OLEAN_ROOT = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))
_HYDRATED_OLEAN_ROOT: Path | None = None


def require(cond: bool, msg: object) -> None:
    """-O-safe runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"TAMPER CHECK FAILURE: {msg}")


def resolve_lean_and_mathlib() -> tuple[list[str], list[Path]]:
    """Resolve pinned Lean 4.30 binary and prebuilt Mathlib `.olean` directories."""
    command, _, _ = core.resolve_lean(HERE, ccs.TOOLCHAIN, ccs.DEFAULT_LEAN)
    mpaths = mc.mathlib_path(ccs.MATHLIB_REVISION, ccs.TOOLCHAIN)
    return command, mpaths


def hydrate_live_oleans(command: list[str], mpaths: list[Path]) -> Path:
    """Hydrate exact live `.olean` files for `ConstructiveSynthesis` from the step cache.

    Avoids silent stale reads from `.lake/build/lib/lean` and works offline inside fresh
    worktrees without requiring `lake build` or network access.
    """
    global _HYDRATED_OLEAN_ROOT
    if _HYDRATED_OLEAN_ROOT is not None and _HYDRATED_OLEAN_ROOT.is_dir():
        return _HYDRATED_OLEAN_ROOT

    _, lean_bin, _ = core.resolve_lean(HERE, ccs.TOOLCHAIN, ccs.DEFAULT_LEAN)
    digest = core.audit_support.digest
    index = ccs.module_index(require_all_constructive=True)
    order = ccs.closure(index, ccs.TARGET)
    sources = {name: index[name][0].read_bytes() for name in order}
    helper_paths = [
        HERE / "check_constructive_synthesis.py",
        LEAN_ROOT / "module_checker.py",
        LEAN_ROOT / "becoming/check_becoming.py",
        LEAN_ROOT / "universal-ethics/generative-capacity/check.py",
    ]
    helpers = {p.name: p.read_bytes() for p in helper_paths}
    runner_id = digest(
        json.dumps(
            {
                "checker": digest(helpers["check_constructive_synthesis.py"]),
                "engine": digest(helpers["module_checker.py"]),
                "check_becoming": digest(helpers["check_becoming.py"]),
                "scanner": digest(helpers["check.py"]),
                "core_runner": core.RUNNER,
            },
            sort_keys=True,
        ).encode()
    )
    context = [ccs.TOOLCHAIN, digest(lean_bin.read_bytes()), ccs.MATHLIB_REVISION]
    keys = core.module_keys(context, sources, order)

    work = Path(tempfile.mkdtemp(prefix="cs-live-oleans-"))
    atexit.register(lambda p=work: shutil.rmtree(p, ignore_errors=True))
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(work)] + [str(p) for p in mpaths])

    for name in order:
        rel_src = core.source_file(name)
        olean = work / (rel_src[:-5] + ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        if core.reuse(keys[name], [olean], runner=runner_id):
            continue
        src_dst = work / rel_src
        src_dst.parent.mkdir(parents=True, exist_ok=True)
        src_dst.write_bytes(sources[name])
        proc = subprocess.run(
            [*command, "-o", str(olean), str(src_dst)],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
        )
        require(proc.returncode == 0, ("Live olean compile failed", name, proc.stdout, proc.stderr))

    _HYDRATED_OLEAN_ROOT = work
    return work


def run_lean(
    command: list[str],
    mpaths: list[Path],
    args: list[str],
    extra_lean_paths: list[Path] | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run Lean with `LEAN_PATH` containing `extra_lean_paths`, live `.olean`s, and Mathlib."""
    live_root = hydrate_live_oleans(command, mpaths)
    env = os.environ.copy()
    paths = (
        [str(p) for p in (extra_lean_paths or [])]
        + [str(live_root)]
        + [str(p) for p in mpaths]
    )
    env["LEAN_PATH"] = ":".join(paths)
    return subprocess.run(
        [*command, *args],
        capture_output=True,
        text=True,
        env=env,
        timeout=TIMEOUT,
    )


class TestConstructiveSynthesisHygieneAndIsolation(unittest.TestCase):
    """Static isolation, declaration hygiene, `-O` safety, and 0-axiom kernel verification."""

    command: list[str]
    mpaths: list[Path]

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def test_zero_axiom_module_import_isolation_and_becoming_separation(self) -> None:
        index = ccs.module_index(require_all_constructive=True)
        ccs.check_zero_axiom_isolation(index)

        core_closure = ccs.closure(index, "Becoming")
        for mod in ccs.CONSTRUCTIVE_MODULES:
            self.assertNotIn(mod, core_closure, f"Frozen Becoming core must not import {mod}")

        rc_mod = "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture"
        direct = ccs.imports_of_bytes(index[rc_mod][0].read_bytes())
        self.assertGreater(len(direct), 0)
        for dep in direct:
            self.assertTrue(dep.startswith("Becoming."), f"Unexpected direct import in {rc_mod}: {dep}")

    def test_all_eight_modules_pass_strict_scan_and_hygiene(self) -> None:
        index = ccs.module_index(require_all_constructive=True)
        for mod in ccs.CONSTRUCTIVE_MODULES:
            self.assertIn(mod, index, f"Missing ConstructiveSynthesis module {mod}")
            decls = ccs.scan_constructive_module(mod, index[mod][0].read_bytes())
            self.assertGreater(len(decls), 0, f"{mod} must declare public items")

    def test_checker_and_tampers_have_zero_bare_asserts(self) -> None:
        for py_path in (
            HERE / "check_constructive_synthesis.py",
            Path(__file__).resolve(),
        ):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(asserts, [], f"{py_path.name} contains bare assert statements at lines {asserts}")

    def test_reflective_capture_has_zero_axioms_and_rejects_injected_axiom(self) -> None:
        mod = "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture"
        index = ccs.module_index(require_all_constructive=True)
        reg = ccs.scan_constructive_module(mod, index[mod][0].read_bytes())

        ax_src = f"import {mod}\n" + "".join(f"#print axioms {d['name']}\n" for d in reg)
        env_src = ccs.make_env_audit_driver(mod)

        with tempfile.TemporaryDirectory(prefix="cs-zero-ax-") as td:
            ax_path = Path(td) / "ZeroAx.lean"
            env_path = Path(td) / "ZeroEnv.lean"
            ax_path.write_text(ax_src, encoding="utf-8")
            env_path.write_text(env_src, encoding="utf-8")
            res_ax = run_lean(self.command, self.mpaths, [str(ax_path)], extra_lean_paths=[Path(td)])
            res_env = run_lean(self.command, self.mpaths, [str(env_path)], extra_lean_paths=[Path(td)])

        self.assertEqual(res_ax.returncode, 0, f"Axiom audit failed:\n{res_ax.stdout}\n{res_ax.stderr}")
        self.assertEqual(res_env.returncode, 0, f"Env audit failed:\n{res_env.stdout}\n{res_env.stderr}")
        for d in reg:
            dname = d["name"]
            self.assertIn(
                f"'{dname}' does not depend on any axioms",
                res_ax.stdout,
                f"0-axiom violation on {dname}",
            )
        summary = ccs.audit_module_environment(
            res_env.stdout, reg, target=mod, allowed_axioms=ccs.ZERO_AXIOMS
        )
        self.assertEqual(summary["axioms"], [])

        # Negative checker tamper: injecting `propext` into a source declaration must fail ZERO_AXIOMS.
        target_decl = "ConstructiveSynthesis.ReflectiveCapture.lawvere_reflective_blind_spot"
        old_line = f"ENV_CONST\t{target_decl}\t[]\tfalse\ttrue\tfalse"
        new_line = f"ENV_CONST\t{target_decl}\t[propext]\tfalse\ttrue\tfalse"
        self.assertIn(old_line, res_env.stdout)
        tampered_env = res_env.stdout.replace(old_line, new_line, 1)
        with self.assertRaises(RuntimeError):
            ccs.audit_module_environment(tampered_env, reg, target=mod, allowed_axioms=ccs.ZERO_AXIOMS)


class TestConstructiveSynthesisNegativeTampers(unittest.TestCase):
    """Positive baselines + Lean kernel rejections across all 7 ConstructiveSynthesis modules."""

    command: list[str]
    mpaths: list[Path]

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_snippet(self, filename: str, source: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory(prefix="cs-tamper-") as td:
            fpath = Path(td) / filename
            fpath.write_text(source, encoding="utf-8")
            return run_lean(self.command, self.mpaths, [str(fpath)], extra_lean_paths=[Path(td)])

    def _assert_compiles_cleanly(self, filename: str, source: str, label: str) -> None:
        res = self._run_snippet(filename, source)
        combined = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, f"{label} positive baseline failed:\n{combined}")
        self.assertIsNone(
            re.search(r"\b(?:error|warning):", combined),
            f"{label} positive baseline emitted diagnostics:\n{combined}",
        )

    def _assert_rejected(self, filename: str, source: str, label: str) -> None:
        res = self._run_snippet(filename, source)
        combined = res.stdout + res.stderr
        self.assertNotEqual(res.returncode, 0, f"{label} negative tamper unexpectedly compiled")
        self.assertIn("error:", combined, f"{label} failed without Lean error:\n{combined}")

    def test_tamper_1_partial_obs_probe_and_bus_headroom(self) -> None:
        pos_src = (
            "import ConstructiveSynthesis.PartialObsSynthesis\n"
            "open ConstructiveSynthesis.PartialObs\n"
            "theorem pos_probe_and_bus :\n"
            "    probeInitBelief 5 ∈ WinningBelief (probeGame 3 2) ∧\n"
            "    probeInitBelief 4 ∉ WinningBelief (probeGame 3 2) ∧\n"
            "    (coupledLocalInitBelief 5 ×ˢ coupledLocalInitBelief 5) ∉\n"
            "      WinningBelief (coupledPOGame (coupledBusWiring 3 2 2 3 2 2)) ∧\n"
            "    (coupledLocalInitBelief 7 ×ˢ coupledLocalInitBelief 7) ∈\n"
            "      WinningBelief (coupledPOGame (coupledBusWiring 3 2 2 3 2 2)) :=\n"
            "  ⟨(probe_resolution_reserve_iff 3 2 5).mpr (by omega),\n"
            "   probe_headroom_strict_separation.2.1,\n"
            "   coupledBus_ignoring_coupling_fails.2.1,\n"
            "   coupledBus_ignoring_coupling_fails.2.2⟩\n"
        )
        self._assert_compiles_cleanly("PosPartialObs.lean", pos_src, "PartialObs probe & bus headroom")

        neg_probe_res4 = (
            "import ConstructiveSynthesis.PartialObsSynthesis\n"
            "open ConstructiveSynthesis.PartialObs\n"
            "theorem neg_probe_res4 : probeInitBelief 4 ∈ WinningBelief (probeGame 3 2) :=\n"
            "  (probe_resolution_reserve_iff 3 2 4).mpr (by omega)\n"
        )
        self._assert_rejected("NegPartialObsProbe.lean", neg_probe_res4, "Probe at res = 4 < 3 + 2")

        neg_bus_res5 = (
            "import ConstructiveSynthesis.PartialObsSynthesis\n"
            "open ConstructiveSynthesis.PartialObs\n"
            "theorem neg_bus_res5 :\n"
            "    (coupledLocalInitBelief 5 ×ˢ coupledLocalInitBelief 5) ∈\n"
            "      WinningBelief (coupledPOGame (coupledBusWiring 3 2 2 3 2 2)) :=\n"
            "  (coupledBus_winning_iff 3 2 2 5 3 2 2 5).mpr ⟨by omega, by omega⟩\n"
        )
        self._assert_rejected("NegPartialObsBus.lean", neg_bus_res5, "Coupled bus ignoring cross-sag at res = 5")

    def test_tamper_2_aps_phase_transition_below_threshold_fails(self) -> None:
        pos_src = (
            "import ConstructiveSynthesis.APSSelfGeneration\n"
            "open ConstructiveSynthesis.APS\n"
            "theorem pos_aps_phase :\n"
            "    gc2CoopVec gc2WitnessAbove ∈ SelfGenSet (gc2Game gc2WitnessAbove) 1 ∧\n"
            "    gc2CoopVec gc2WitnessBelow ∉ SelfGenSet (gc2Game gc2WitnessBelow) 1 ∧\n"
            "    gc2DefectVec gc2WitnessAbove ∉ SelfGenSet (gc2Game gc2WitnessAbove) 2 :=\n"
            "  ⟨concrete_phase_transition_witnesses.1.1,\n"
            "   concrete_phase_transition_witnesses.2.1.1,\n"
            "   always_defect_not_in_grand_coalition_selfGenSet gc2WitnessAbove⟩\n"
        )
        self._assert_compiles_cleanly("PosAPS.lean", pos_src, "APS Guarded-Commons phase transition")

        neg_below = (
            "import ConstructiveSynthesis.APSSelfGeneration\n"
            "open ConstructiveSynthesis.APS\n"
            "theorem neg_aps_below :\n"
            "    gc2CoopVec gc2WitnessBelow ∈ SelfGenSet (gc2Game gc2WitnessBelow) 1 :=\n"
            "  coop_in_selfGenSet_of_threshold gc2WitnessBelow (by dsimp [gc2WitnessBelow]; norm_num)\n"
        )
        self._assert_rejected("NegAPSBelow.lean", neg_below, "APS cooperation below critical threshold")

        neg_coex_below = (
            "import ConstructiveSynthesis.APSSelfGeneration\n"
            "open ConstructiveSynthesis.APS\n"
            "theorem neg_aps_coex_below :\n"
            "    gc2CoopVec gc2WitnessBelow ∈ SelfGenSet (gc2Game gc2WitnessBelow) 1 ∧\n"
            "    gc2DefectVec gc2WitnessBelow ∈ SelfGenSet (gc2Game gc2WitnessBelow) 1 :=\n"
            "  (coexistence_preserves_not_entails gc2WitnessBelow (by dsimp [gc2WitnessBelow]; norm_num)).1\n"
        )
        self._assert_rejected(
            "NegAPSCoexBelow.lean",
            neg_coex_below,
            "coexistence_preserves_not_entails invoked below threshold",
        )

    def test_tamper_3_reflective_clocks_tie_and_open_future_wall(self) -> None:
        pos_src = (
            "import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture\n"
            "open ConstructiveSynthesis.ReflectiveCapture\n"
            "theorem pos_reflective :\n"
            "    (∃ π : CausalPolicy, EscapesEveryDisturbance ⟨2, 3, 6, 7, 8⟩ π) ∧\n"
            "    (¬ ∃ π : CausalPolicy, EscapesEveryDisturbance ⟨2, 3, 5, 7, 8⟩ π) ∧\n"
            "    OpenFuture revocableCoupledProcess (liftTargets Prod.fst boolTargets) (false, false) ∧\n"
            "    ¬ OpenFuture irrevCoupledProcess coupledBoolTargets (false, false) :=\n"
            "  ⟨(reflective_competing_clocks_iff ⟨2, 3, 6, 7, 8⟩).mpr (by decide),\n"
            "   depletion_bottleneck_blocks ⟨2, 3, 5, 7, 8⟩ (Nat.le_refl 5),\n"
            "   revocable_coupling_preserves_openFuture.1,\n"
            "   openFuture_lost_under_irreversible_coupling.2.2.2⟩\n"
        )
        self._assert_compiles_cleanly("PosReflective.lean", pos_src, "Reflective clocks & revocable OpenFuture")

        neg_tie = (
            "import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture\n"
            "open ConstructiveSynthesis.ReflectiveCapture\n"
            "theorem neg_clock_tie :\n"
            "    ∃ π : CausalPolicy, EscapesEveryDisturbance ⟨2, 3, 5, 7, 8⟩ π :=\n"
            "  (reflective_competing_clocks_iff ⟨2, 3, 5, 7, 8⟩).mpr (by decide)\n"
        )
        self._assert_rejected("NegReflectiveTie.lean", neg_tie, "Competing clocks at exact tie 2 + 3 = 5")

        neg_open_static = (
            "import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture\n"
            "open ConstructiveSynthesis.ReflectiveCapture\n"
            "theorem neg_open_static :\n"
            "    OpenFuture irreversibleBranchProcess branchTargets .hub := by\n"
            "  intro t _ g hg\n"
            "  cases hg with\n"
            "  | inl h => subst h; exact ⟨.leftTrap, Becoming.Reach.refl _ _, rfl⟩\n"
            "  | inr h => subst h; exact ⟨.rightGoal, Becoming.Reach.refl _ _, rfl⟩\n"
        )
        self._assert_rejected(
            "NegReflectiveOpenStatic.lean",
            neg_open_static,
            "Claiming static-safe irreversible branch satisfies OpenFuture",
        )

        # Source-mutation tamper on pure 0-axiom ReflectiveCaptureAndOpenFuture.lean (fast, zero Mathlib).
        rc_path = HERE / "ConstructiveSynthesis" / "ReflectiveCaptureAndOpenFuture.lean"
        rc_src = rc_path.read_text(encoding="utf-8")
        old_stmt = "C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind) := by"
        new_stmt = "C.τ_detect + C.τ_switch ≤ min C.τ_deplete (min C.τ_lockout C.τ_self_blind) := by"
        self.assertEqual(rc_src.count(old_stmt), 1)
        self._assert_rejected(
            "ReflectiveMutTie.lean",
            rc_src.replace(old_stmt, new_stmt, 1),
            "Mutating strict < to ≤ in reflective_competing_clocks_iff",
        )

    def test_tamper_4_ville_sharpness_and_composite_null_violation(self) -> None:
        pos_src = (
            "import ConstructiveSynthesis.VilleSupermartingale\n"
            "open ConstructiveSynthesis.Ville\n"
            "theorem pos_ville :\n"
            "    let K : List Bool → ObservationalFidelity.FinDist Bool :=\n"
            "      fun _ => bernoulliDist (1 / 4) (by norm_num) (by norm_num)\n"
            "    treeProb K (crossed (sharpVilleWealth (1 / 4)) (1 / (1 / 4))) [] 1 = 1 / 4 ∧\n"
            "    treeProb K (crossed (bernoulliEProcess (1 / 4)\n"
            "      (ktForecast (1 / 4) (1 / 2) 1 (max (1 / 4) (1 - (1 : ℝ) / 10 ^ 9)))) (1 / (1 / 10))) [] 5 ≤ 1 / 10 :=\n"
            "  ⟨(anytime_ville_inequality_sharp (α := 1 / 4) (by norm_num) (by norm_num)).2.2,\n"
            "   kt_jeffreys_eprocess_anytime_valid (fun _ => bernoulliDist (1 / 4) (by norm_num) (by norm_num))\n"
            "     (p₀ := 1 / 4) (α := 1 / 10) (by norm_num) (by norm_num) (by norm_num)\n"
            "     (fun _ => by simp [bernoulliDist]) 5⟩\n"
        )
        self._assert_compiles_cleanly("PosVille.lean", pos_src, "Ville sharpness & KT e-process")

        neg_tighter = (
            "import ConstructiveSynthesis.VilleSupermartingale\n"
            "open ConstructiveSynthesis.Ville\n"
            "theorem neg_ville_tighter :\n"
            "    let K : List Bool → ObservationalFidelity.FinDist Bool :=\n"
            "      fun _ => bernoulliDist (1 / 4) (by norm_num) (by norm_num)\n"
            "    treeProb K (crossed (sharpVilleWealth (1 / 4)) (1 / (1 / 4))) [] 1 ≤ 1 / 5 := by\n"
            "  have h := (anytime_ville_inequality_sharp (α := 1 / 4) (by norm_num) (by norm_num)).2.2\n"
            "  linarith\n"
        )
        self._assert_rejected("NegVilleTighter.lean", neg_tighter, "Claiming tighter-than-Ville bound 1/4 ≤ 1/5")

        neg_bad_null = (
            "import ConstructiveSynthesis.VilleSupermartingale\n"
            "open ConstructiveSynthesis.Ville\n"
            "theorem neg_ville_bad_null :\n"
            "    let K : List Bool → ObservationalFidelity.FinDist Bool :=\n"
            "      fun _ => bernoulliDist (3 / 4) (by norm_num) (by norm_num)\n"
            "    treeProb K (crossed (bernoulliEProcess (1 / 4)\n"
            "      (ktForecast (1 / 4) (1 / 2) 1 (max (1 / 4) (1 - (1 : ℝ) / 10 ^ 9)))) (1 / (1 / 10))) [] 5 ≤ 1 / 10 :=\n"
            "  kt_jeffreys_eprocess_anytime_valid (fun _ => bernoulliDist (3 / 4) (by norm_num) (by norm_num))\n"
            "    (p₀ := 1 / 4) (α := 1 / 10) (by norm_num) (by norm_num) (by norm_num)\n"
            "    (fun _ => by simp [bernoulliDist]; norm_num) 5\n"
        )
        self._assert_rejected(
            "NegVilleBadNull.lean",
            neg_bad_null,
            "KT e-process certification under violated composite null (3/4 > 1/4)",
        )

    def test_tamper_5_barrier_crossing_drift_and_temperature_walls(self) -> None:
        pos_src = (
            "import ConstructiveSynthesis.ExponentialBarrierCrossing\n"
            "open ConstructiveSynthesis.BarrierCrossing\n"
            "theorem pos_barrier_crossing :\n"
            "    let K : List Bool → ObservationalFidelity.FinDist Bool :=\n"
            "      fun _ => ConstructiveSynthesis.Ville.bernoulliDist (1 / 4) (by norm_num) (by norm_num)\n"
            "    ConstructiveSynthesis.Ville.treeProb K\n"
            "      (ConstructiveSynthesis.Ville.crossed biasedWalkStorage (3 : ℝ)) [] 10 ≤\n"
            "      ((1 / 4 : ℝ) / (1 - 1 / 4)) ^ 3 :=\n"
            "  biasedWalk_crossing_le_ratio_pow (p := 1 / 4) (by norm_num) (by norm_num) 3 10\n"
        )
        self._assert_compiles_cleanly("PosBarrierCrossing.lean", pos_src, "Biased-walk crossing bound p = 1/4")

        neg_uphill = (
            "import ConstructiveSynthesis.ExponentialBarrierCrossing\n"
            "open ConstructiveSynthesis.BarrierCrossing\n"
            "theorem neg_barrier_crossing_uphill :\n"
            "    let K : List Bool → ObservationalFidelity.FinDist Bool :=\n"
            "      fun _ => ConstructiveSynthesis.Ville.bernoulliDist (3 / 4) (by norm_num) (by norm_num)\n"
            "    ConstructiveSynthesis.Ville.treeProb K\n"
            "      (ConstructiveSynthesis.Ville.crossed biasedWalkStorage (3 : ℝ)) [] 10 ≤\n"
            "      ((3 / 4 : ℝ) / (1 - 3 / 4)) ^ 3 :=\n"
            "  biasedWalk_crossing_le_ratio_pow (p := 3 / 4) (by norm_num) (by norm_num) 3 10\n"
        )
        self._assert_rejected("NegBarrierCrossingUphill.lean", neg_uphill, "Crossing bound with p = 3/4 ≥ 1/2")

        neg_zero_beta = (
            "import ConstructiveSynthesis.ExponentialBarrierCrossing\n"
            "open ConstructiveSynthesis.BarrierCrossing\n"
            "theorem neg_barrier_crossing_zero_beta :\n"
            "    let K : List Bool → ObservationalFidelity.FinDist Bool :=\n"
            "      fun _ => ConstructiveSynthesis.Ville.bernoulliDist (1 / 4) (by norm_num) (by norm_num)\n"
            "    ConstructiveSynthesis.Ville.treeProb K\n"
            "      (ConstructiveSynthesis.Ville.crossed biasedWalkStorage (3 : ℝ)) [] 5 ≤\n"
            "      Real.exp (-(0 : ℝ) * ((3 : ℝ) - biasedWalkStorage [])) :=\n"
            "  crossing_le_exp K biasedWalkStorage (U := 3) (β := 0) (by norm_num)\n"
            "    (fun h _ => by simp [(K h).sum_eq_one]) 5\n"
        )
        self._assert_rejected(
            "NegBarrierCrossingZeroBeta.lean",
            neg_zero_beta,
            "crossing_le_exp with β = 0 (violates 0 < β)",
        )

    def test_tamper_6_wald_chernoff_passive_blindness_wall(self) -> None:
        pos_src = (
            "import ConstructiveSynthesis.WaldChernoffDetection\n"
            "open ConstructiveSynthesis.WaldChernoff\n"
            "theorem pos_wald :\n"
            "    maxActionKL passiveChannel1 passiveChannel0 = 0 ∧\n"
            "    alarmProb activeChannel0 oneStepProbeTest [] 1 + (1 - alarmProb activeChannel1 oneStepProbeTest [] 1) = 1 / 2 := by\n"
            "  have h := passive_blindness_vs_active_probe_separation\n"
            "  refine ⟨h.1.1, ?_⟩\n"
            "  linarith [h.2.2.1, h.2.2.2.1]\n"
        )
        self._assert_compiles_cleanly("PosWald.lean", pos_src, "Wald-Chernoff passive vs active separation")

        neg_passive_kl_pos = (
            "import ConstructiveSynthesis.WaldChernoffDetection\n"
            "open ConstructiveSynthesis.WaldChernoff\n"
            "theorem neg_wald_passive_lb (test : SeqTest Unit Bool) :\n"
            "    binaryKL (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) / maxActionKL passiveChannel1 passiveChannel0 ≤\n"
            "      expectedStop passiveChannel1 test [] 5 :=\n"
            "  wald_chernoff_lower_bound passiveChannel1 passiveChannel0 passive_actionAbsCont test 5\n"
            "    (αBar := 1 / 4) (βBar := 1 / 4) (by norm_num) (by norm_num) (by norm_num)\n"
            "    (by rw [passive_blindness_vs_active_probe_separation.1.1]; norm_num)\n"
        )
        self._assert_rejected(
            "NegWaldPassiveKL.lean",
            neg_passive_kl_pos,
            "wald_chernoff_lower_bound on zero-KL passive channels",
        )

        neg_passive_detect = (
            "import ConstructiveSynthesis.WaldChernoffDetection\n"
            "open ConstructiveSynthesis.WaldChernoff\n"
            "theorem neg_wald_passive_detect (test : SeqTest Unit Bool) (T : ℕ) :\n"
            "    alarmProb passiveChannel0 test [] T + (1 - alarmProb passiveChannel1 test [] T) < 1 := by\n"
            "  have h := (passive_blindness_vs_active_probe_separation.1.2 test T).2\n"
            "  linarith\n"
        )
        self._assert_rejected(
            "NegWaldPassiveDetect.lean",
            neg_passive_detect,
            "Claiming nontrivial passive detection α_T + β_T < 1",
        )

    def test_tamper_7_sgd_overshoot_and_drift_radius_walls(self) -> None:
        pos_src = (
            "import ConstructiveSynthesis.NonStationarySGDTracking\n"
            "open ConstructiveSynthesis.SGDTracking\n"
            "theorem pos_sgd_kernel :\n"
            "    ∀ s, trackingGuard 1 s →\n"
            "      Becoming.Viability.Kernel\n"
            "        (movingTargetProcess (quad1DGrad 2) (1 / 2) 0 (1 / 2))\n"
            "        (trackingGuard 1) s :=\n"
            "  (moving_target_asymptotic_radius_certifies_kernel (d := 1)\n"
            "    (μ := 1) (L := 2) (η := 1 / 2) (b_noise := 0) (δ_drift := 1 / 2) (R := 1)\n"
            "    (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n"
            "    (quad1DGrad 2)\n"
            "    (fun wStar => quad1DGrad_cocoercive (by norm_num) le_rfl wStar)\n"
            "    (by unfold contractRate; norm_num)).2\n"
        )
        self._assert_compiles_cleanly("PosSGD.lean", pos_src, "SGD moving-target kernel certification")

        neg_overshoot = (
            "import ConstructiveSynthesis.NonStationarySGDTracking\n"
            "open ConstructiveSynthesis.SGDTracking\n"
            "theorem neg_sgd_overshoot :\n"
            "    ∀ s, trackingGuard 1 s →\n"
            "      Becoming.Viability.Kernel\n"
            "        (movingTargetProcess (quad1DGrad 2) (3 / 2) 0 0)\n"
            "        (trackingGuard 1) s :=\n"
            "  (moving_target_asymptotic_radius_certifies_kernel (d := 1)\n"
            "    (μ := 1) (L := 2) (η := 3 / 2) (b_noise := 0) (δ_drift := 0) (R := 1)\n"
            "    (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n"
            "    (quad1DGrad 2)\n"
            "    (fun wStar => quad1DGrad_cocoercive (by norm_num) le_rfl wStar)\n"
            "    (by unfold contractRate; norm_num)).2\n"
        )
        self._assert_rejected("NegSGDOvershoot.lean", neg_overshoot, "SGD overshoot step size η = 3/2 > 2/L = 1")

        neg_small_radius = (
            "import ConstructiveSynthesis.NonStationarySGDTracking\n"
            "open ConstructiveSynthesis.SGDTracking\n"
            "theorem neg_sgd_small_radius :\n"
            "    ∀ s, trackingGuard (1 / 2) s →\n"
            "      Becoming.Viability.Kernel\n"
            "        (movingTargetProcess (quad1DGrad 2) (1 / 2) 0 (1 / 2))\n"
            "        (trackingGuard (1 / 2)) s :=\n"
            "  (moving_target_asymptotic_radius_certifies_kernel (d := 1)\n"
            "    (μ := 1) (L := 2) (η := 1 / 2) (b_noise := 0) (δ_drift := 1 / 2) (R := 1 / 2)\n"
            "    (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n"
            "    (quad1DGrad 2)\n"
            "    (fun wStar => quad1DGrad_cocoercive (by norm_num) le_rfl wStar)\n"
            "    (by unfold contractRate; norm_num)).2\n"
        )
        self._assert_rejected(
            "NegSGDSmallRadius.lean",
            neg_small_radius,
            "SGD tracking ball below asymptotic drift radius (R = 1/2 < 1)",
        )


class TestConstructiveSynthesisRule9Joins(unittest.TestCase):
    """Board Rule 9 `getUsedConstantsAsSet` verification across all cross-module & master joins."""

    command: list[str]
    mpaths: list[Path]

    @classmethod
    def setUpClass(cls) -> None:
        cls.command, cls.mpaths = resolve_lean_and_mathlib()

    def _run_rule9_probe(
        self,
        imports: list[str],
        checks: list[tuple[str, str]],
        label: str,
    ) -> None:
        import_block = "\n".join(f"import {mod}" for mod in imports)
        check_entries = ",\n    ".join(f'(`{caller}, `{callee})' for caller, callee in checks)
        probe_src = (
            "import Lean\n"
            f"{import_block}\n\n"
            "open Lean in\n"
            "#eval show MetaM Unit from do\n"
            "  let env ← getEnv\n"
            f"  let checks : List (Name × Name) := [\n    {check_entries}\n  ]\n"
            "  for (caller, callee) in checks do\n"
            "    let some info := env.find? caller\n"
            "      | throwError s!\"Rule 9 missing caller {caller}\"\n"
            "    let used := info.getUsedConstantsAsSet\n"
            "    unless used.contains callee do\n"
            "      throwError s!\"Rule 9 violation: {caller} does not reference {callee}\"\n"
            "    IO.println s!\"RULE9_VERIFIED {caller} -> {callee}\"\n"
            "  IO.println \"CONSTRUCTIVE_SYNTHESIS_RULE9_OK\"\n"
        )
        with tempfile.TemporaryDirectory(prefix="cs-rule9-") as td:
            fpath = Path(td) / "Rule9Probe.lean"
            fpath.write_text(probe_src, encoding="utf-8")
            res = run_lean(self.command, self.mpaths, [str(fpath)], extra_lean_paths=[Path(td)])
        combined = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, f"{label} Rule 9 probe failed:\n{combined}")
        self.assertIn("CONSTRUCTIVE_SYNTHESIS_RULE9_OK", res.stdout, f"{label} missing OK marker:\n{combined}")

    def test_rule9_cross_layer_joins_and_master_theorem(self) -> None:
        self._run_rule9_probe(
            imports=["ConstructiveSynthesis"],
            checks=[
                # OperationalSpace.DonskerVaradhan + Ville -> ExponentialBarrierCrossing
                (
                    "ConstructiveSynthesis.BarrierCrossing.crossing_le_exp_of_dvObjective",
                    "OperationalSpace.DonskerVaradhan.dvObjective_tiltedLaw",
                ),
                (
                    "ConstructiveSynthesis.BarrierCrossing.crossing_le_exp",
                    "ConstructiveSynthesis.Ville.anytime_ville_inequality_live",
                ),
                # Becoming.EvaluativeIndependence -> APSSelfGeneration
                (
                    "ConstructiveSynthesis.APS.coexistence_preserves_not_entails",
                    "Becoming.EvaluativeIndependence.Independent.cannot_entail_dep",
                ),
                (
                    "ConstructiveSynthesis.APS.coexistence_preserves_not_entails",
                    "Becoming.EvaluativeIndependence.independent_of_dynamics",
                ),
                # Becoming.Diagonal + Becoming.EvaluativeIndependence -> ReflectiveCaptureAndOpenFuture
                (
                    "ConstructiveSynthesis.ReflectiveCapture.lawvere_reflective_blind_spot",
                    "Becoming.Diagonal.gap_unsaid",
                ),
                (
                    "ConstructiveSynthesis.ReflectiveCapture.openFuture_independent_of_significance",
                    "Becoming.EvaluativeIndependence.independent_of_dynamics",
                ),
                (
                    "ConstructiveSynthesis.ReflectiveCapture.openFuture_not_entails_target_choice",
                    "Becoming.EvaluativeIndependence.Independent.entails_iff_universal_at_dep",
                ),
                # FreeEnergyReals -> WaldChernoffDetection
                (
                    "ConstructiveSynthesis.WaldChernoff.log_sum_ineq",
                    "Becoming.FreeEnergy.surprisal_le_freeEnergy",
                ),
                # Becoming.Viability -> NonStationarySGDTracking & PartialObsSynthesis
                (
                    "ConstructiveSynthesis.SGDTracking.moving_target_sgd_certifies_kernel",
                    "Becoming.Viability.certificate_disturbed_iff",
                ),
                (
                    "ConstructiveSynthesis.SGDTracking.moving_target_sgd_certifies_kernel",
                    "Becoming.Viability.history_reach",
                ),
                (
                    "ConstructiveSynthesis.PartialObs.winningBelief_closedLoop_viability_kernel",
                    "Becoming.Viability.Certificate.kernel",
                ),
                # Umbrella root master theorem joins all 7 submodules
                (
                    "ConstructiveSynthesis.constructive_synthesis_seven_pillars_conjunction",
                    "ConstructiveSynthesis.PartialObs.winningBelief_iff_exists_safe_obs_policy",
                ),
                (
                    "ConstructiveSynthesis.constructive_synthesis_seven_pillars_conjunction",
                    "ConstructiveSynthesis.APS.coexistence_preserves_not_entails",
                ),
                (
                    "ConstructiveSynthesis.constructive_synthesis_seven_pillars_conjunction",
                    "ConstructiveSynthesis.ReflectiveCapture.lawvere_reflective_blind_spot",
                ),
                (
                    "ConstructiveSynthesis.constructive_synthesis_seven_pillars_conjunction",
                    "ConstructiveSynthesis.Ville.anytime_ville_inequality",
                ),
                (
                    "ConstructiveSynthesis.constructive_synthesis_seven_pillars_conjunction",
                    "ConstructiveSynthesis.BarrierCrossing.crossing_le_exp_of_dvObjective",
                ),
                (
                    "ConstructiveSynthesis.constructive_synthesis_seven_pillars_conjunction",
                    "ConstructiveSynthesis.WaldChernoff.wald_chernoff_lower_bound",
                ),
                (
                    "ConstructiveSynthesis.constructive_synthesis_seven_pillars_conjunction",
                    "ConstructiveSynthesis.SGDTracking.moving_target_asymptotic_radius_certifies_kernel",
                ),
                # Wave 2A/2B deep core & Track C cross-pillar Rule 9 joins
                (
                    "ConstructiveSynthesis.ReflectiveCapture.carryingRenewal_iff_openFuture",
                    "Becoming.«及之首步»",
                ),
                (
                    "ConstructiveSynthesis.ReflectiveCapture.keeping_greatest_openFuture",
                    "Becoming.Branching.keeping_greatest",
                ),
                (
                    "ConstructiveSynthesis.ReflectiveCapture.no_juncture_of_openFuture_singleton",
                    "Becoming.Branching.no_juncture_of_keeps",
                ),
                (
                    "ConstructiveSynthesis.PartialObs.winningBelief_iff_predicateIteration",
                    "Becoming.Iteration.iter_iff_gfp",
                ),
                (
                    "ConstructiveSynthesis.PartialObs.winningBelief_iff_predicateIteration",
                    "ConstructiveSynthesis.PartialObs.mem_winningBelief_iff_gfp",
                ),
                (
                    "ConstructiveSynthesis.WaldChernoff.calibrated_private_probe_wald_ville_bridge",
                    "ConstructiveSynthesis.Ville.kt_jeffreys_eprocess_anytime_valid",
                ),
                (
                    "ConstructiveSynthesis.SGDTracking.moving_target_sgd_preserves_score_sign",
                    "ConstructiveSynthesis.SGDTracking.moving_target_sgd_certifies_kernel",
                ),
            ],
            label="ConstructiveSynthesis cross-layer & master Rule 9 joins",
        )

    def test_stochastic_real_scale_is_the_one_real_ordered_scale(self) -> None:
        twin = "ConstructiveSynthesis.StochasticDissipativity.realOrderedScale"
        canon = "OperationalSpace.realOrderedScale"
        probe_src = (
            "import Lean\n"
            "import ConstructiveSynthesis.StochasticDissipativity\n\n"
            "open Lean in\n"
            "#eval show MetaM Unit from do\n"
            "  let env ← getEnv\n"
            f"  let twin : Name := `{twin}\n"
            f"  let canon : Name := `{canon}\n"
            "  let some (.defnInfo d) := env.find? twin\n"
            "    | throwError s!\"Rule 9 twin is not a definition {twin}\"\n"
            "  match ← getReducibilityStatus twin with\n"
            "  | .reducible => pure ()\n"
            "  | _ => throwError s!\"Rule 9 twin is not reducible {twin}\"\n"
            "  let ok ← Meta.lambdaTelescope d.value fun xs body =>\n"
            "    pure (body.getAppFn.isConstOf canon && body.getAppArgs == xs)\n"
            "  unless ok do\n"
            "    throwError s!\"Rule 9 twin body is not {canon} applied to its binders: {twin}\"\n"
            "  IO.println s!\"RULE9_FOLDED {twin} -> {canon}\"\n"
        )
        with tempfile.TemporaryDirectory(prefix="cs-rule9-fold-") as td:
            fpath = Path(td) / "Rule9FoldProbe.lean"
            fpath.write_text(probe_src, encoding="utf-8")
            res = run_lean(self.command, self.mpaths, [str(fpath)], extra_lean_paths=[Path(td)])
        combined = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, f"StochasticDissipativity real scale fold probe failed:\n{combined}")
        self.assertIn(f"RULE9_FOLDED {twin} -> {canon}", res.stdout, f"missing fold marker:\n{combined}")
        self._run_rule9_probe(
            imports=["ConstructiveSynthesis.StochasticDissipativity"],
            checks=[
                (
                    "ConstructiveSynthesis.StochasticDissipativity.realOrderedScale_rightCancellative",
                    "OperationalSpace.realOrderedScale_rightCancellative",
                ),
            ],
            label="StochasticDissipativity real scale right cancellation",
        )


if __name__ == "__main__":
    unittest.main()
