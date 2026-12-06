#!/usr/bin/env python3
"""Unit and tempdir dry-run tests for the M5 19-Shell Atomic Retirement Kit.

Runs cleanly under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest
experiments/m5-shell-retirement-kit/test_m5_retirement_plan.py -v` with ZERO
Lean/Lake calls (`EXACT_LEAN=0`) and ZERO `.lake` copies.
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
        self.assertIn("ready_after_ufold1_slot7", runbook_text)


class M5RetirementManifestAndDryRunTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.repo_root = m5.find_repo_root()
        cls.plan = m5.build_retirement_manifest(cls.repo_root, run_dry_run=True)

    def test_manifest_inventory_and_deltas(self) -> None:
        plan = self.plan
        self.assertEqual(plan["status"], "ready_after_ufold1_slot7")
        self.assertEqual(plan["audit_mode"], "EXACT_LEAN=0_static_stdlib")

        inv = plan["deleted_shell_inventory"]
        self.assertEqual(inv["shell_modules_count"], 19)
        self.assertEqual(inv["deleted_lean_files_count"], 23)
        self.assertEqual(inv["deleted_files_total"], 65)
        self.assertEqual(len(inv["shell_directories"]), 4)
        self.assertIn(
            "experiments/integrated-correction/general-framework/generative-basis/lean/layer-joins/LayerJoins.lean",
            inv["deleted_lean_files"],
        )

        delta = plan["manifest_delta"]
        self.assertEqual(delta["live_head_periphery_modules"]["before"], 122)
        self.assertEqual(delta["live_head_periphery_modules"]["after"], 103)
        self.assertEqual(delta["live_head_periphery_modules"]["delta"], -19)
        self.assertEqual(delta["historical_subtraction_report_baseline"]["before"], 121)
        self.assertEqual(delta["historical_subtraction_report_baseline"]["after"], 102)
        self.assertEqual(delta["compat_alias_shells"]["before"], 19)
        self.assertEqual(delta["compat_alias_shells"]["after"], 0)
        self.assertEqual(delta["lakefile_lean_libs"]["before"], 104)
        self.assertEqual(delta["lakefile_lean_libs"]["after"], 100)
        self.assertEqual(delta["mathlib_split"]["mathlib_before"], 109)
        self.assertEqual(delta["mathlib_split"]["mathlib_after"], 90)
        self.assertEqual(delta["mathlib_split"]["non_mathlib_before"], 13)
        self.assertEqual(delta["mathlib_split"]["non_mathlib_after"], 13)

        adm = delta["grandfathered_ratchets"]["GRANDFATHERED_ADMISSION_CARD_MODULES"]
        self.assertEqual(adm["historical_subtraction_report_count"], 38)
        self.assertEqual(adm["live_count_before_m5"], 22)
        self.assertEqual(adm["intersection_with_19_shells"], [])
        self.assertEqual(adm["live_count_after_m5"], 22)

        for key in (
            "GRANDFATHERED_UNDERSCORE_PREMISES",
            "GRANDFATHERED_EMPTY_FIREWALL2",
            "GRANDFATHERED_TUPLE_CONJUNCTIONS",
            "GRANDFATHERED_FIREWALL_THEOREMS",
        ):
            self.assertEqual(delta["grandfathered_ratchets"][key]["shell_dir_hits"], [])

        recs = plan["record_canonicalization_targets"]
        self.assertEqual(recs["total_live_records_scanned"], 767)
        self.assertEqual(recs["records_requiring_path_canonicalization_count"], 7)

        papers = plan["paper_migrations"]
        self.assertEqual(papers["paper_files_requiring_path_migration_count"], 6)
        self.assertTrue(all(cm["already_canonical"] for cm in papers["citation_manifests_checked"]))

        docs = plan["authored_doc_and_zh_front_migrations"]
        self.assertEqual(docs["authored_docs_count"], 10)
        self.assertEqual(
            docs["zh_editions_refresh_targets"],
            [
                "theories/becoming/ALIGNMENT-FOUNDATION.zh.md",
                "theories/becoming/KERNEL.zh.md",
            ],
        )

        self.assertEqual(len(plan["ufold1_traps"]), 4)
        self.assertEqual(len(plan["hc1_coupled_gates"]), 6)
        self.assertEqual(len(plan["preserved_negative_fixtures"]), 6)
        self.assertTrue(all(f["verified_present"] for f in plan["preserved_negative_fixtures"]))

    def test_committed_manifest_matches_live_generation(self) -> None:
        self.assertTrue(MANIFEST_JSON.is_file(), "Committed results/m5_retirement_manifest.json is missing")
        committed = json.loads(MANIFEST_JSON.read_text(encoding="utf-8"))
        self.assertEqual(committed, self.plan)

    def test_tempdir_dry_run_invariants_and_cli(self) -> None:
        dry = self.plan["tempdir_dry_run"]
        self.assertIsNotNone(dry)
        self.assertTrue(dry["all_invariants_passed"])
        self.assertEqual(dry["exact_lean_invocations"], 0)
        self.assertFalse(dry["dot_lake_copied"])
        self.assertTrue(dry["repo_working_tree_untouched"])
        self.assertEqual(dry["staged_shell_files_deleted"], 65)
        self.assertEqual(dry["ufold1_rewires_applied"], 11)
        self.assertEqual(dry["deleted_shell_dirs_remaining"], [])
        self.assertEqual(dry["leftover_record_shell_paths"], [])
        self.assertEqual(dry["record_binding_errors"], [])
        self.assertEqual(dry["leftover_paper_shell_paths"], [])
        self.assertEqual(dry["leftover_doc_shell_paths"], [])
        self.assertEqual(dry["leftover_script_shell_paths"], [])
        self.assertTrue(dry["l1_negative_tamper_fixtures_preserved"])

        sync = dry["manifest_sync"]
        self.assertEqual(sync["lake_libs_count"], 100)
        self.assertEqual(sync["manifest_modules_count"], 103)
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

        gate4 = dry["gate4_admission_cards"]
        self.assertTrue(gate4["passed"])
        self.assertEqual(gate4["missing_count"], 22)
        self.assertEqual(gate4["grandfathered_count"], 22)
        self.assertEqual(gate4["new_offenders"], [])
        self.assertEqual(gate4["stale_entries"], [])
        self.assertEqual(gate4["invalid_compat_alias_modules"], [])

        freeze = dry["foundation_freeze_tier_b"]
        self.assertTrue(freeze["floor_ok"])
        self.assertEqual(freeze["active_total"], 103)
        self.assertEqual(freeze["active_mathlib"], 90)
        self.assertEqual(freeze["active_non_mathlib"], 13)

        # Exercise CLI --dry-run-tempdir under -B -O -W error
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-W", "error", str(PLAN_SCRIPT), "--dry-run-tempdir"],
            cwd=str(self.repo_root),
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"stderr={proc.stderr}\nstdout={proc.stdout}")
        cli_report = json.loads(proc.stdout)
        self.assertTrue(cli_report["all_invariants_passed"])


class M5NegativeTamperTests(unittest.TestCase):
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
