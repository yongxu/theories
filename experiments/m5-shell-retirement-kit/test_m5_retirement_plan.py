#!/usr/bin/env python3
"""Unit and tempdir dry-run tests for the M5 19-Shell Atomic Retirement Kit.

Runs cleanly under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest
experiments/m5-shell-retirement-kit/test_m5_retirement_plan.py -v` with ZERO
Lean/Lake calls (`EXACT_LEAN=0`) and ZERO `.lake` copies.

Designed to remain green BOTH before and after `HC-TRAIN-68` (`SS1
LivingCoexistence #123` moving total modules `122 -> 123`, active `103 -> 104`,
or subsequent clean package landings) AND in both `pre_ufold1` (`11` callers)
and `post_ufold1` (`0` callers) checkout states.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

KIT_DIR = Path(__file__).resolve().parent
REPO_ROOT = KIT_DIR.parents[1]
PLAN_SCRIPT = KIT_DIR / "m5_retirement_plan.py"
MANIFEST_JSON = KIT_DIR / "results/m5_retirement_manifest.json"
RUNBOOK_MD = REPO_ROOT / "drafts/2026-12-06-m5-shell-retirement/M5-ATOMIC-RETIREMENT-RUNBOOK.md"

if str(KIT_DIR) not in sys.path:
    sys.path.insert(0, str(KIT_DIR))
import m5_retirement_plan as m5  # noqa: E402


class M5RetirementKitHygieneTests(unittest.TestCase):
    def test_no_bare_asserts_or_subprocess_in_production_script(self) -> None:
        source = PLAN_SCRIPT.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(PLAN_SCRIPT))
        assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(assert_lines, [], f"Bare assert statements found in {PLAN_SCRIPT.name}: {assert_lines}")

        imported_modules: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    imported_modules.add(alias.name.split(".", 1)[0])
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported_modules.add(node.module.split(".", 1)[0])
        self.assertNotIn("subprocess", imported_modules, "m5_retirement_plan.py must stay EXACT_LEAN=0 with no subprocess calls")

    def test_no_machine_home_paths_or_board_row_links(self) -> None:
        forbidden_home = "/" + "Users/"
        for path in (PLAN_SCRIPT, Path(__file__).resolve(), MANIFEST_JSON, RUNBOOK_MD):
            self.assertTrue(path.is_file(), f"Expected deliverable missing: {path}")
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_home, text, f"Machine-home literal found in {path.name}")

        runbook_text = RUNBOOK_MD.read_text(encoding="utf-8")
        self.assertNotIn("_process/board/rows/", runbook_text, "Runbook must link to _process/BECOMING-WORKBOARD.md, never _process/board/rows/*.md")
        self.assertIn("_process/BECOMING-WORKBOARD.md", runbook_text)
        self.assertIn("executed_m5_shells_retired", runbook_text)


class M5PostRetirementVerificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.repo_root = m5.find_repo_root()
        cls.plan = m5.build_retirement_manifest(cls.repo_root, run_dry_run=True)

    def test_post_m5_mode_and_live_counts(self) -> None:
        plan = self.plan
        self.assertEqual(m5.detect_retirement_mode(self.repo_root), "post_m5_shells_retired")
        self.assertEqual(plan["mode"], "post_m5_shells_retired")
        self.assertEqual(plan["status"], "executed_m5_shells_retired")
        self.assertTrue(plan["all_invariants_passed"])
        self.assertEqual(plan["audit_mode"], "EXACT_LEAN=0_static_stdlib")

        lean_root = self.repo_root / m5.LEAN_REL_ROOT
        live_pm = json.loads((lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))
        live_mods = live_pm["modules"]
        live_total = len(live_mods)
        live_mathlib = sum(1 for m in live_mods if m.get("mathlib") is True)
        live_non_mathlib = live_total - live_mathlib
        live_lake_libs = len(m5._parse_lake_libs((lean_root / "lakefile.toml").read_text(encoding="utf-8")))
        live_record_count = len(list((self.repo_root / "theories/becoming/results/records").glob("*.json")))

        st = plan["live_post_m5_state"]
        self.assertEqual(st["active_periphery_modules"], live_total)
        self.assertEqual(st["active_mathlib_modules"], live_mathlib)
        self.assertEqual(st["active_non_mathlib_modules"], live_non_mathlib)
        self.assertEqual(st["compat_alias_modules_remaining"], 0)
        self.assertEqual(st["lakefile_lean_libs"], live_lake_libs)
        self.assertEqual(st["foundation_freeze_count_mode"], "dynamic")
        self.assertTrue(st["foundation_freeze_floor_ok"])

        ret = plan["retired_shell_summary"]
        self.assertEqual(ret["shell_modules_retired_count"], 19)
        self.assertEqual(len(ret["shell_directories_deleted"]), 4)
        self.assertEqual(ret["deleted_shell_dirs_remaining"], [])

        pv = plan["post_m5_verification"]
        self.assertEqual(pv["mode"], "post_m5_shells_retired")
        self.assertTrue(pv["all_invariants_passed"])
        self.assertEqual(pv["exact_lean_invocations"], 0)
        self.assertFalse(pv["dot_lake_copied"])
        self.assertTrue(pv["repo_working_tree_untouched"])
        self.assertEqual(pv["deleted_shell_dirs_remaining"], [])
        self.assertEqual(pv["canonical_mother_target_errors"], [])
        self.assertEqual(pv["compat_alias_entries_remaining"], [])
        self.assertEqual(pv["arch_compat_alias_remaining"], {})
        self.assertEqual(pv["total_live_records_scanned"], live_record_count)
        self.assertEqual(pv["leftover_record_shell_paths"], [])
        self.assertEqual(pv["record_binding_errors"], [])
        self.assertEqual(pv["leftover_paper_shell_paths"], [])
        self.assertTrue(all(cm["already_canonical"] for cm in pv["citation_manifests_checked"]))
        self.assertEqual(pv["leftover_non_front_doc_shell_paths"], [])
        self.assertEqual(pv["leftover_script_shell_paths"], [])
        self.assertEqual(pv["preserved_negative_fixtures_count"], 13)
        self.assertEqual(pv["preserved_negative_fixtures_missing"], [])
        self.assertTrue(pv["l1_negative_tamper_fixtures_preserved"])

        # Confirm tier1-unified-spine/test_tier1_unified_spine_tampers.py is included and preserved
        fixture_paths = {f["path"] for f in plan["preserved_negative_fixtures"]}
        self.assertIn(
            "experiments/integrated-correction/general-framework/generative-basis/lean/"
            "tier1-unified-spine/test_tier1_unified_spine_tampers.py",
            fixture_paths,
        )

        # Confirm CS4-slimmed KERNEL.md & KERNEL.zh.md are clean and HC1-deferred fronts are tracked
        hc1_audit = {row["path"]: row for row in pv["hc1_deferred_front_audit"]}
        self.assertEqual(hc1_audit["theories/becoming/KERNEL.md"]["status"], "already_clean_post_cs4")
        self.assertEqual(hc1_audit["theories/becoming/KERNEL.zh.md"]["status"], "already_clean_post_cs4")
        self.assertIn("theories/becoming/ALIGNMENT-FOUNDATION.md", hc1_audit)
        self.assertIn("theories/becoming/ALIGNMENT-FOUNDATION.zh.md", hc1_audit)

        sync = pv["manifest_sync"]
        self.assertEqual(sync["lake_libs_count"], live_lake_libs)
        self.assertEqual(sync["manifest_modules_count"], live_total)
        self.assertEqual(sync["orphan_shell_libs_in_lakefile"], [])
        self.assertEqual(sync["orphan_shell_entries_in_architecture"], [])
        self.assertEqual(sync["missing_from_arch"], [])
        self.assertEqual(sync["missing_from_manifest"], [])
        self.assertEqual(sync["unregistered_lake_dirs"], [])
        self.assertEqual(sync["unregistered_manifest_dirs"], [])
        self.assertEqual(sync["manifest_errors"], [])
        self.assertEqual(sync["leftover_lean_shell_imports"], [])
        self.assertEqual(sync["reverse_cross_layer_edges"], [])
        self.assertEqual(sync["package_scc_cycles"], [])

        gate4 = pv["gate4_admission_cards"]
        self.assertTrue(gate4["passed"])
        self.assertEqual(gate4["new_offenders"], [])
        self.assertEqual(gate4["stale_entries"], [])
        self.assertEqual(gate4["invalid_compat_alias_modules"], [])

    def test_committed_manifest_matches_fresh_build_deterministically(self) -> None:
        self.assertTrue(MANIFEST_JSON.is_file(), "Committed results/m5_retirement_manifest.json is missing")
        committed = json.loads(MANIFEST_JSON.read_text(encoding="utf-8"))
        self.assertEqual(committed, self.plan)

    def test_cli_check_only_and_dry_run_tempdir_in_post_m5_mode(self) -> None:
        for flag_args in (["--check-only", "--json"], ["--dry-run-tempdir"]):
            with self.subTest(flag_args=flag_args):
                proc = subprocess.run(
                    [sys.executable, "-B", "-O", "-W", "error", str(PLAN_SCRIPT), *flag_args],
                    cwd=str(self.repo_root),
                    text=True,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, f"stderr={proc.stderr}\nstdout={proc.stdout}")
                report = json.loads(proc.stdout)
                self.assertEqual(report["mode"], "post_m5_shells_retired")
                self.assertTrue(report["all_invariants_passed"])


class M5NegativeAndScannerRegressionTests(unittest.TestCase):
    def test_shell_path_regex_catches_mixed_case_and_quoted_dirs(self) -> None:
        cases = (
            ("Quantum dephasing (`LayerJoins/Dephasing.lean`: `pinch`)", True),
            ('    "PassThrough": LEAN_ROOT / "pass-through",', True),
            ("Verified via `pass-through/pass-through-verification.json`", True),
            ("`PassThrough/OperationalDichotomy.lean`", True),
            ("`QuantumOperatorLayer/Dephasing.lean`", False),
            ("`ObservationalChannels/ObservationalFidelity.lean`", False),
            ("causal pass-through across scales", False),
        )
        for sample, expected_match in cases:
            with self.subTest(sample=sample):
                self.assertEqual(bool(m5.SHELL_DIR_PATH_RE.search(sample)), expected_match)

        rewritten = m5._rewrite_markdown_or_text_shell_paths(
            "Quantum dephasing (`LayerJoins/Dephasing.lean`: `pinch`)",
            m5._build_path_rewrite_table(),
        )
        self.assertEqual(rewritten, "Quantum dephasing (`QuantumOperatorLayer/Dephasing.lean`: `pinch`)")
        self.assertIsNone(m5.SHELL_DIR_PATH_RE.search(rewritten))

    def test_remove_lake_lib_rejects_missing_target(self) -> None:
        sample = 'name = "demo"\n\n[[lean_lib]]\nname = "A"\nsrcDir = "a"\n'
        with self.assertRaises(RuntimeError):
            m5._remove_lake_lib_blocks(sample, {"A", "MissingLib"})

    def test_canonicalize_record_rejects_empty_remaining_proof_bindings(self) -> None:
        bad_record = {
            "id": "demo-record",
            "proof_bindings": [
                {
                    "source": "experiments/integrated-correction/general-framework/generative-basis/lean/observational-fidelity/ObservationalFidelity.lean",
                    "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/observational-fidelity/observational-fidelity-verification.json",
                }
            ],
        }
        with self.assertRaises(RuntimeError):
            m5._canonicalize_record_dict(bad_record, m5._build_path_rewrite_table())

    def test_canonicalize_record_preserves_later_canonical_declarations_and_sha(self) -> None:
        shell_src = "experiments/integrated-correction/general-framework/generative-basis/lean/layer-joins/LayerJoins/Dephasing.lean"
        canon_src = "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/Dephasing.lean"
        canon_rcpt = "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/quantum-operator-layer-verification.json"
        rec = {
            "id": "demo-preserve",
            "references": [
                {"path": shell_src, "sha256": "0" * 64, "declarations": []},
                {"path": canon_src, "sha256": "a" * 64, "declarations": ["LayerJoins.pinch_apply"]},
            ],
            "proof_bindings": [
                {"source": shell_src, "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/layer-joins/dephasing-verification.json"},
                {"source": canon_src, "receipt": canon_rcpt},
            ],
        }
        canon, summary = m5._canonicalize_record_dict(rec, m5._build_path_rewrite_table())
        self.assertEqual(len(canon["references"]), 1)
        self.assertEqual(canon["references"][0]["path"], canon_src)
        self.assertEqual(canon["references"][0]["sha256"], "a" * 64)
        self.assertEqual(canon["references"][0]["declarations"], ["LayerJoins.pinch_apply"])
        self.assertEqual(summary["dropped_shell_references_count"], 1)

    def test_manifest_sync_detects_orphan_shell_entry(self) -> None:
        with tempfile.TemporaryDirectory(prefix="m5_neg_sync_") as tmp:
            root = Path(tmp)
            (root / "lakefile.toml").write_text(
                'name = "demo"\n\n[[lean_lib]]\nname = "PassThrough"\nsrcDir = "pass-through"\n',
                encoding="utf-8",
            )
            (root / "lean-architecture.json").write_text(
                json.dumps({
                    "kernel_modules": [],
                    "layers": {
                        "L1-L3-constructive": {
                            "lake_libs": ["PassThrough"],
                            "modules": ["PassThrough"],
                            "compat_alias_modules": ["PassThrough"],
                        }
                    },
                }),
                encoding="utf-8",
            )
            (root / "periphery-manifest.json").write_text(
                json.dumps({"modules": []}),
                encoding="utf-8",
            )
            report = m5._check_tempdir_manifest_sync_and_dag(root)
            self.assertEqual(report["orphan_shell_libs_in_lakefile"], ["PassThrough (pass-through)"])
            self.assertEqual(len(report["orphan_shell_entries_in_architecture"]), 3)


if __name__ == "__main__":
    unittest.main()
