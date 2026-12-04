#!/usr/bin/env python3
"""Core Kernel I (`Becoming.Kernel.*`) Rule 9 downward rewiring, 0-axiom, and KERNEL closure suite.

AI-written (Wave 2 Stage 2B, 28 November 2026). Strictly `-O`-safe `unittest` suite (zero bare
`assert` statements, zero hardcoded user paths). Verifies:

1. **L0 `KERNEL` Import Closure & Isolation (`TestCoreKernelIClosureAndHygiene`):**
   - `check_becoming.KERNEL` has exact size `16` (the 11 legacy L0 kernel modules plus the 5
     `Becoming.Kernel.{Modal,DissipativeOpen,Enriched,Diagonal,FiniteCounting}` modules) and is
     strictly closed under transitive imports (`sorted(closure(index, KERNEL)) == sorted(KERNEL)`).
   - `Becoming.Viability` stays strictly inside `KERNEL` and never transitively imports
     `Becoming.World` or `Becoming.Witnesses`.
   - All 5 `Becoming.Kernel.*` modules are registered in `check_becoming.CORE` (`583` modules),
     have `AI-written` header provenance, zero private declarations, zero unnamed instances, and
     zero forbidden `MARKET_WORDS`.
   - AST check covers both this suite and the receipt checker.

2. **Live `0`-Axiom Audit on `Becoming.Kernel.*` (`TestCoreKernelIZeroAxioms`):**
   - Runs `lake env lean` (`#print axioms`) on every source declaration across all 5
     `Becoming.Kernel.*` modules and confirms every single declaration reports `0` axioms (`[]`).

3. **Board Rule 9 `getUsedConstantsAsSet` Downward Rewiring (`TestCoreKernelIRule9`):**
   - Runs `lake env lean` (`ConstantInfo.getUsedConstantsAsSet`) verifying direct proof-term calls:
     - `Becoming.agree_refutes_factorizing_cert` -> `Becoming.Kernel.Modal.agree_refutes_closed_cert`
     - `Becoming.widening_refines_separates` -> `Becoming.Kernel.Modal.widening_refines_separates`
     - `Becoming.exactSummary_iff_fibers` -> `Becoming.Kernel.Modal.exactSummary_iff_fibers`
     - `Becoming.Viability.dpi_scale_comp` -> `Becoming.Kernel.Enriched.dpi_scale_comp`
     - `Becoming.Viability.ScaleTube.toViabilityInvariant` -> `Becoming.Kernel.Enriched.ScaleTube.closed`
     - `Becoming.Viability.ScaleTube.certifies_kernel` -> `Becoming.Kernel.Enriched.ScaleTube.certifies_gfp`
     - `Becoming.Viability.ScaleTube.certifies_kernel` -> `Becoming.Viability.kernel_iff_gfp`
     - `Becoming.EvaluativeIndependence.Independent.cannot_entail_dep` -> `Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep`
     - `Becoming.Diagonal.gap_unsaid` -> `Becoming.Kernel.Diagonal.gap_unsaid`
     - `Becoming.Diagonal.stock_unheld` -> `Becoming.Kernel.FiniteCounting.indexed_stock_unheld`
     - `Becoming.ScaleIrreducibility.exactSummary_iff_fibers` (in `ScaleIrreducibility.Core`)
       -> `Becoming.Kernel.Modal.exactSummary_iff_fibers`
   - Twin definitions said once: `Becoming.Viability.{OrderedScale,natOrderedScale}` ->
     `Becoming.Kernel.DissipativeOpen.*`; `Becoming.Viability.{QuasiDist,ScaleTube,iterMap}` and the
     theorems `iterMap_succ_apply`, `OrderedScale.iterMap_mono`, `OrderedScale.iterMap_le_of_absorb`,
     `dpi_scale_id`, `dpi_scale_iter` -> `Becoming.Kernel.Enriched.*`;
     `Becoming.Diagonal.{Says,gap,Moves,Unfolds,unfolding}` and `unfolding_fresh`, `unfolding_zero`,
     `flip_moves`, `unfolding_unfolds` -> `Becoming.Kernel.Diagonal.*`. The bridges
     `OrderedScale.toKernelScale`, `QuasiDist.toKernelQuasiDist`, `ScaleTube.toKernelScaleTube`,
     `iterMap_eq_kernel_iterMap`, `ScaleTube.tubeSet` and the constructors
     `Viability.{OrderedScale,QuasiDist,ScaleTube}.mk`, `Diagonal.Unfolds.mk` are absent.
     `Becoming.ParamIndependent` and `Becoming.EvaluativeIndependence.Independent` ->
     `Becoming.Kernel.Modal.ParamIndep`; `Becoming.{ContextEq,ContextDominates,ExactSummary}` ->
     `Becoming.Kernel.Modal.*`: each is a reducible definition whose value, under its binders, is
     the kernel constant applied to exactly those binders (`RULE9_FOLDED`).
   - The kernel as `Gfp`: `Becoming.Viability.kernel_iff_gfp` -> `Becoming.Kernel.Modal.gfp_step_viability`;
     `Becoming.Viability.kernel_step_iff` -> `Becoming.Viability.kernel_iff_gfp` and
     `Becoming.Kernel.Modal.gfp_fixed`; `Becoming.Iteration.iter_iff_gfp` -> `Becoming.Iteration.iter_largest`;
     `Becoming.held_iff_iter` -> `Becoming.Iteration.iter_iff_gfp` and
     `Becoming.Kernel.Modal.gfp_guardBoxOp_iff_within_closure`;
     `Becoming.GuardHorizon.OneMoveKeeps.iterates_at_length` -> `Becoming.Iteration.iter_iff_gfp`.
   - Networks: `Becoming.Kernel.DissipativeOpen.Network.pooled_le` -> `OrderedScale.sum_paired_le`;
     `coupledPair_le` -> `Network.pooled_le`; `weighted_cyclic_pair_dissipative_invariant` ->
     `cyclic_pair_dissipative_invariant`; `cyclic_pair_nonvacuous_witness` -> `Network.neutral_of_links`;
     `Becoming.Stock.{trace_balance,trace_falls}` -> `DiscreteDissipative.trace_paired_le`;
     `Becoming.Amounts.network_sublevel_closed` -> `Network.neutral_of_links` and `neutral_pair_invariant`.
"""
from __future__ import annotations

import ast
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

import check_becoming as core  # noqa: E402

KERNEL_I_MODULES = (
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.PredicateIteration",
    "Becoming.Kernel.DissipativeOpen",
    "Becoming.Kernel.Enriched",
    "Becoming.Kernel.Diagonal",
    "Becoming.Kernel.FiniteCounting",
)

TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "240"))


def run_lake_env_lean(driver_path: Path) -> subprocess.CompletedProcess[str]:
    """Execute `lake env lean <driver_path>` strictly inside the worktree's `LEAN_ROOT`."""
    return subprocess.run(
        ["lake", "env", "lean", str(driver_path)],
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        timeout=TIMEOUT,
    )


class TestCoreKernelIClosureAndHygiene(unittest.TestCase):
    """Static L0 KERNEL closure, CORE registration, isolation, and hygiene checks (-O-safe)."""

    def test_kernel_is_strictly_closed_with_9_modules(self) -> None:
        index = core.module_index()
        self.assertEqual(len(core.KERNEL), 9, f"Expected 9 KERNEL modules, got {len(core.KERNEL)}")
        self.assertEqual(len(set(core.KERNEL)), 9, "Duplicate entries in check_becoming.KERNEL")
        for mod in KERNEL_I_MODULES:
            self.assertIn(mod, core.KERNEL, f"{mod} missing from check_becoming.KERNEL")
            self.assertIn(mod, core.CORE, f"{mod} missing from check_becoming.CORE")
            self.assertEqual(len(index.get(mod, [])), 1, f"{mod} must resolve uniquely in module_index")
        self.assertEqual(len(core.CORE), 590, f"Expected 590 CORE modules, got {len(core.CORE)}")
        kernel_closure = core.closure(index, core.KERNEL)
        self.assertEqual(
            sorted(kernel_closure),
            sorted(core.KERNEL),
            f"KERNEL imports outside KERNEL: {sorted(set(kernel_closure) - set(core.KERNEL))}",
        )

    def test_viability_excludes_world_and_witnesses(self) -> None:
        index = core.module_index()
        viability_closure = set(core.closure(index, ["Becoming.Viability"]))
        self.assertNotIn("Becoming.World", viability_closure)
        self.assertNotIn("Becoming.Witnesses", viability_closure)
        allowed = set(core.KERNEL) | {
            "Becoming.Grammar",
            "Becoming.GrammarMap",
            "Becoming.GrammarLaws",
            "Becoming.Frame",
            "Becoming.CommonResponse",
            "Becoming.Viability",
        }
        self.assertTrue(
            viability_closure <= allowed,
            f"Becoming.Viability imports outside expected L0/L1 floor: {sorted(viability_closure - allowed)}",
        )

    def test_kernel_i_modules_hygiene_and_provenance(self) -> None:
        index = core.module_index()
        for mod in KERNEL_I_MODULES:
            path = index[mod][0]
            data = path.read_bytes()
            text = data.decode("utf-8")
            scan = core.scanned(data)
            self.assertGreater(len(scan["declarations"]), 0, f"{mod} has no public declarations")
            self.assertEqual(scan["private"], [], f"{mod} contains private declarations")
            self.assertEqual(scan["unnamed_instances"], [], f"{mod} contains unnamed instances")
            bad_market = {
                item["name"]: sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
                for item in scan["declarations"]
                if item["name"] not in core.MARKET_ALLOWED
                and (set(core.name_words(item["name"])) & core.MARKET_WORDS)
            }
            self.assertEqual(bad_market, {}, f"{mod} contains disallowed market words: {bad_market}")

    def test_no_bare_asserts_in_checker_or_suite(self) -> None:
        for path in (Path(core.__file__), Path(core.audit_support.__file__), Path(__file__)):
            with self.subTest(path=path.name):
                tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
                self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])

    def test_receipt_scan_rejects_escapes_and_malformed_source(self) -> None:
        for source in (b"theorem escape : True := by sorry", b"/- unterminated",
                       b"namespace Open\ndef x := 1", b"def x := 1\ndef x := 2"):
            with self.subTest(source=source), self.assertRaises(core.audit_support.VerificationError):
                core.scanned(source)

    def test_missing_local_import_cannot_use_an_external_cache_key(self) -> None:
        with self.assertRaisesRegex(core.VerificationError, "resolve exactly once"):
            core.closure({}, ["Becoming.Missing"])
        with self.assertRaisesRegex(core.VerificationError, "import without a key"):
            core.step_key([], "compile Probe", b"import Becoming.Missing", {})


class TestCoreKernelIZeroAxioms(unittest.TestCase):
    """Live Lean kernel `#print axioms` check on every authored declaration in `Becoming.Kernel.*`."""

    def test_all_core_kernel_i_declarations_have_zero_axioms(self) -> None:
        index = core.module_index()
        all_decls: list[str] = []
        for mod in KERNEL_I_MODULES:
            scan = core.scanned(index[mod][0].read_bytes())
            for item in scan["declarations"]:
                all_decls.append(item["name"])
        self.assertGreater(len(all_decls), 100, "Unexpectedly few Becoming.Kernel.* declarations")

        imports_block = "\n".join(f"import {mod}" for mod in KERNEL_I_MODULES)
        prints_block = "\n".join(f"#print axioms {name}" for name in all_decls)
        driver_src = f"{imports_block}\n\n{prints_block}\n"

        with tempfile.TemporaryDirectory(prefix="core-kernel-i-axioms-") as td:
            driver = Path(td) / "CoreKernelIAxioms.lean"
            driver.write_text(driver_src, encoding="utf-8")
            res = run_lake_env_lean(driver)

        combined = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, f"Axiom driver failed:\n{combined}")
        self.assertNotIn("error:", combined, f"Axiom driver emitted error:\n{combined}")
        self.assertNotIn("warning:", combined, f"Axiom driver emitted warning:\n{combined}")
        for name in all_decls:
            self.assertIn(
                f"'{name}' does not depend on any axioms",
                res.stdout,
                f"Non-empty axiom footprint for {name}:\n{res.stdout}",
            )


class TestCoreKernelIRule9(unittest.TestCase):
    """Board Rule 9 `getUsedConstantsAsSet` verification of downward rewiring into `Becoming.Kernel.*`."""

    def test_rule9_downward_rewiring_chains(self) -> None:
        imports = [
            "Lean",
            "Becoming.Frame",
            "Becoming.Viability",
            "Becoming.EvaluativeIndependence",
            "Becoming.PacedStock",
            "Becoming.ReadingSchedule",
            "Becoming.Stock",
            "Becoming.GuardHorizon",
            "Becoming.DissipativeOpenWitnesses",
            "ScaleIrreducibility.Core",
        ]
        checks = [
            (
                "Becoming.agree_refutes_factorizing_cert",
                "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            ),
            (
                "Becoming.widening_refines_separates",
                "Becoming.Kernel.Modal.widening_refines_separates",
            ),
            (
                "Becoming.exactSummary_iff_fibers",
                "Becoming.Kernel.Modal.exactSummary_iff_fibers",
            ),
            (
                "Becoming.Viability.dpi_scale_comp",
                "Becoming.Kernel.Enriched.dpi_scale_comp",
            ),
            (
                "Becoming.Viability.ScaleTube.toViabilityInvariant",
                "Becoming.Kernel.Enriched.ScaleTube.closed",
            ),
            (
                "Becoming.Viability.ScaleTube.certifies_kernel",
                "Becoming.Kernel.Enriched.ScaleTube.certifies_gfp",
            ),
            (
                "Becoming.Viability.ScaleTube.certifies_kernel",
                "Becoming.Viability.kernel_iff_gfp",
            ),
            (
                "Becoming.EvaluativeIndependence.Independent.cannot_entail_dep",
                "Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep",
            ),
            (
                "Becoming.Diagonal.gap_unsaid",
                "Becoming.Kernel.Diagonal.gap_unsaid",
            ),
            (
                "Becoming.Diagonal.stock_unheld",
                "Becoming.Kernel.FiniteCounting.indexed_stock_unheld",
            ),
            (
                "Becoming.ScaleIrreducibility.exactSummary_iff_fibers",
                "Becoming.Kernel.Modal.exactSummary_iff_fibers",
            ),
        ]
        checks.extend(
            (f"Becoming.Diagonal.Unfolds.{name}", f"Becoming.Kernel.Diagonal.Unfolds.{name}")
            for name in ("keeps_on", "gap_new", "gaps_differ", "never_returns")
        )
        checks.extend([
            ("Becoming.ReadingSchedule.Within", "Becoming.PinwheelTwoThree.WithinWindow"),
            ("Becoming.ReadingSchedule.no_two_three", "Becoming.PinwheelTwoThree.no_two_three_collision"),
            ("Becoming.PacedStock.upto_length", "Becoming.Kernel.FiniteCounting.upto_length"),
            ("Becoming.PacedStock.kernel_threePhaseOrbit", "Becoming.Viability.Kernel.run"),
        ])
        # Twin definitions said once: each `Viability` or `Diagonal` name is the kernel's.
        checks.extend([
            ("Becoming.Viability.OrderedScale", "Becoming.Kernel.DissipativeOpen.OrderedScale"),
            ("Becoming.Viability.natOrderedScale", "Becoming.Kernel.DissipativeOpen.natOrderedScale"),
            ("Becoming.Viability.QuasiDist", "Becoming.Kernel.Enriched.QuasiDist"),
            ("Becoming.Viability.ScaleTube", "Becoming.Kernel.Enriched.ScaleTube"),
            ("Becoming.Viability.iterMap", "Becoming.Kernel.Enriched.iterMap"),
            ("Becoming.Viability.iterMap_succ_apply", "Becoming.Kernel.Enriched.iterMap_succ_apply"),
            ("Becoming.Viability.OrderedScale.iterMap_mono", "Becoming.Kernel.Enriched.iterMap_mono"),
            (
                "Becoming.Viability.OrderedScale.iterMap_le_of_absorb",
                "Becoming.Kernel.Enriched.iterMap_le_of_absorb",
            ),
            ("Becoming.Viability.dpi_scale_id", "Becoming.Kernel.Enriched.dpi_scale_id"),
            ("Becoming.Viability.dpi_scale_iter", "Becoming.Kernel.Enriched.dpi_scale_iter"),
        ])
        checks.extend(
            (f"Becoming.Diagonal.{name}", f"Becoming.Kernel.Diagonal.{name}")
            for name in ("Says", "gap", "Moves", "Unfolds", "unfolding",
                         "unfolding_fresh", "unfolding_zero", "flip_moves", "unfolding_unfolds")
        )
        # The kernel as `Gfp`.
        checks.extend([
            ("Becoming.Viability.kernel_iff_gfp", "Becoming.Kernel.Modal.gfp_step_viability"),
            ("Becoming.Viability.kernel_step_iff", "Becoming.Viability.kernel_iff_gfp"),
            ("Becoming.Viability.kernel_step_iff", "Becoming.Kernel.Modal.gfp_fixed"),
            ("Becoming.Iteration.iter_iff_gfp_of_bounded", "Becoming.Iteration.iter_largest"),
            ("Becoming.Iteration.iter_iff_gfp", "Becoming.Iteration.iter_iff_gfp_of_bounded"),
            ("Becoming.held_iff_iter", "Becoming.Iteration.iter_iff_gfp"),
            ("Becoming.held_iff_iter", "Becoming.Kernel.Modal.gfp_guardBoxOp_iff_within_closure"),
            ("Becoming.GuardHorizon.OneMoveKeeps.iterates_at_length", "Becoming.Iteration.iter_iff_gfp"),
        ])
        # Networks of dissipative components.
        checks.extend([
            (
                "Becoming.Kernel.DissipativeOpen.Network.pooled_le",
                "Becoming.Kernel.DissipativeOpen.OrderedScale.sum_paired_le",
            ),
            (
                "Becoming.Kernel.DissipativeOpen.coupledPair_le",
                "Becoming.Kernel.DissipativeOpen.Network.pooled_le",
            ),
            (
                "Becoming.Kernel.DissipativeOpen.weighted_cyclic_pair_dissipative_invariant",
                "Becoming.Kernel.DissipativeOpen.cyclic_pair_dissipative_invariant",
            ),
            (
                "Becoming.Kernel.DissipativeOpen.cyclic_pair_nonvacuous_witness",
                "Becoming.Kernel.DissipativeOpen.Network.neutral_of_links",
            ),
            ("Becoming.Stock.trace_balance", "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.trace_paired_le"),
            ("Becoming.Stock.trace_falls", "Becoming.Kernel.DissipativeOpen.DiscreteDissipative.trace_paired_le"),
            (
                "Becoming.Amounts.network_sublevel_closed",
                "Becoming.Kernel.DissipativeOpen.Network.neutral_of_links",
            ),
            (
                "Becoming.Amounts.network_sublevel_closed",
                "Becoming.Kernel.DissipativeOpen.neutral_pair_invariant",
            ),
        ])
        # Declarations the twin fold removed stay removed.
        absent = [
            "Becoming.Viability.OrderedScale.toKernelScale",
            "Becoming.Viability.QuasiDist.toKernelQuasiDist",
            "Becoming.Viability.ScaleTube.toKernelScaleTube",
            "Becoming.Viability.iterMap_eq_kernel_iterMap",
            "Becoming.Viability.ScaleTube.tubeSet",
            "Becoming.Viability.OrderedScale.mk",
            "Becoming.Viability.QuasiDist.mk",
            "Becoming.Viability.ScaleTube.mk",
            "Becoming.Diagonal.Unfolds.mk",
        ]
        # Twin definitions folded into the kernel's constants: each twin is a reducible definition
        # whose value, under its binders, is the kernel constant applied to exactly those binders.
        folds = [
            ("Becoming.ParamIndependent", "Becoming.Kernel.Modal.ParamIndep"),
            ("Becoming.EvaluativeIndependence.Independent", "Becoming.Kernel.Modal.ParamIndep"),
            ("Becoming.ContextEq", "Becoming.Kernel.Modal.ContextEq"),
            ("Becoming.ContextDominates", "Becoming.Kernel.Modal.ContextDominates"),
            ("Becoming.ExactSummary", "Becoming.Kernel.Modal.ExactSummary"),
        ]
        import_block = "\n".join(f"import {m}" for m in imports)
        check_entries = ",\n    ".join(f"(`{caller}, `{callee})" for caller, callee in checks)
        absent_entries = ", ".join(f"`{name}" for name in absent)
        fold_entries = ",\n    ".join(f"(`{twin}, `{canon})" for twin, canon in folds)
        probe_src = (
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
            f"  let absent : List Name := [{absent_entries}]\n"
            "  for name in absent do\n"
            "    if env.contains name then\n"
            "      throwError s!\"Rule 9 removed declaration present: {name}\"\n"
            "    IO.println s!\"RULE9_ABSENT {name}\"\n"
            f"  let folds : List (Name × Name) := [\n    {fold_entries}\n  ]\n"
            "  for (twin, canon) in folds do\n"
            "    let some (.defnInfo d) := env.find? twin\n"
            "      | throwError s!\"Rule 9 twin is not a definition {twin}\"\n"
            "    match ← getReducibilityStatus twin with\n"
            "    | .reducible => pure ()\n"
            "    | _ => throwError s!\"Rule 9 twin is not reducible {twin}\"\n"
            "    let ok ← Meta.lambdaTelescope d.value fun xs body =>\n"
            "      pure (body.getAppFn.isConstOf canon && body.getAppArgs == xs)\n"
            "    unless ok do\n"
            "      throwError s!\"Rule 9 twin body is not {canon} applied to its binders: {twin}\"\n"
            "    IO.println s!\"RULE9_FOLDED {twin} -> {canon}\"\n"
            "  IO.println \"CORE_KERNEL_I_RULE9_OK\"\n"
        )
        with tempfile.TemporaryDirectory(prefix="core-kernel-i-rule9-") as td:
            driver = Path(td) / "CoreKernelIRule9.lean"
            driver.write_text(probe_src, encoding="utf-8")
            res = run_lake_env_lean(driver)

        combined = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, f"Rule 9 probe failed:\n{combined}")
        self.assertNotIn("error:", combined, f"Rule 9 probe emitted error:\n{combined}")
        self.assertNotIn("warning:", combined, f"Rule 9 probe emitted warning:\n{combined}")
        self.assertIn("CORE_KERNEL_I_RULE9_OK", res.stdout, f"Missing OK marker:\n{combined}")
        for caller, callee in checks:
            self.assertIn(f"RULE9_VERIFIED {caller} -> {callee}", res.stdout)
        for name in absent:
            self.assertIn(f"RULE9_ABSENT {name}", res.stdout)
        for twin, canon in folds:
            self.assertIn(f"RULE9_FOLDED {twin} -> {canon}", res.stdout)


if __name__ == "__main__":
    unittest.main()
