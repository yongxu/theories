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
        self.assertIn("ready_after_ufold1_slot7", runbook_text)


class M5RetirementManifestAndDryRunTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.repo_root = m5.find_repo_root()
        cls.plan = m5.build_retirement_manifest(cls.repo_root, run_dry_run=True)

    def test_manifest_inventory_and_dynamic_deltas(self) -> None:
        plan = self.plan
        self.assertEqual(plan["status"], "ready_after_ufold1_slot7")
        self.assertEqual(plan["audit_mode"], "EXACT_LEAN=0_static_stdlib")
        self.assertIn(plan["ufold1_mode_detected"], ("pre_ufold1", "post_ufold1"))

        inv = plan["deleted_shell_inventory"]
        self.assertEqual(inv["shell_modules_count"], 19)
        self.assertEqual(inv["deleted_lean_files_count"], 23)
        self.assertEqual(inv["deleted_files_total"], 65)
        self.assertEqual(len(inv["shell_directories"]), 4)
        self.assertIn(
            "experiments/integrated-correction/general-framework/generative-basis/lean/layer-joins/LayerJoins.lean",
            inv["deleted_lean_files"],
        )

        # Compute live expected baselines directly from checkout so SS1 (#123) or later landings never break tests
        lean_root = self.repo_root / m5.LEAN_REL_ROOT
        live_pm = json.loads((lean_root / "periphery-manifest.json").read_text(encoding="utf-8"))
        live_mods = live_pm["modules"]
        live_total = len(live_mods)
        live_mathlib = sum(1 for m in live_mods if m.get("mathlib") is True)
        live_non_mathlib = live_total - live_mathlib
        live_lake_libs = len(m5._parse_lake_libs((lean_root / "lakefile.toml").read_text(encoding="utf-8")))
        live_record_count = len(list((self.repo_root / "theories/becoming/results/records").glob("*.json")))

        delta = plan["manifest_delta"]
        self.assertEqual(delta["live_head_periphery_modules"]["before"], live_total)
        self.assertEqual(delta["live_head_periphery_modules"]["after"], live_total - 19)
        self.assertEqual(delta["live_head_periphery_modules"]["delta"], -19)
        self.assertEqual(delta["historical_subtraction_report_baseline"]["delta"], -19)
        self.assertEqual(delta["compat_alias_shells"]["before"], 19)
        self.assertEqual(delta["compat_alias_shells"]["after"], 0)
        self.assertEqual(delta["lakefile_lean_libs"]["before"], live_lake_libs)
        self.assertEqual(delta["lakefile_lean_libs"]["after"], live_lake_libs - 4)
        self.assertEqual(delta["lakefile_lean_libs"]["delta"], -4)
        self.assertEqual(delta["mathlib_split"]["mathlib_before"], live_mathlib)
        self.assertEqual(delta["mathlib_split"]["mathlib_after"], live_mathlib - 19)
        self.assertEqual(delta["mathlib_split"]["non_mathlib_before"], live_non_mathlib)
        self.assertEqual(delta["mathlib_split"]["non_mathlib_after"], live_non_mathlib)

        adm = delta["grandfathered_ratchets"]["GRANDFATHERED_ADMISSION_CARD_MODULES"]
        self.assertEqual(adm["historical_subtraction_report_count"], 38)
        self.assertEqual(adm["intersection_with_19_shells"], [])
        self.assertEqual(adm["live_count_after_m5"], adm["live_count_before_m5"])

        for key in (
            "GRANDFATHERED_UNDERSCORE_PREMISES",
            "GRANDFATHERED_EMPTY_FIREWALL2",
            "GRANDFATHERED_TUPLE_CONJUNCTIONS",
            "GRANDFATHERED_FIREWALL_THEOREMS",
        ):
            self.assertEqual(delta["grandfathered_ratchets"][key]["shell_dir_hits"], [])

        recs = plan["record_canonicalization_targets"]
        self.assertEqual(recs["total_live_records_scanned"], live_record_count)
        self.assertEqual(recs["records_requiring_path_canonicalization_count"], 7)

        papers = plan["paper_migrations"]
        self.assertEqual(papers["paper_files_requiring_path_migration_count"], 7)
        paper_paths = {t["path"] for t in papers["targets"]}
        self.assertIn("papers/knowing-from-within/companion/DOSSIER-EMPIRICAL-AND-COMPANIONS.md", paper_paths)
        self.assertTrue(all(cm["already_canonical"] for cm in papers["citation_manifests_checked"]))

        docs = plan["authored_doc_and_zh_front_migrations"]
        self.assertEqual(docs["authored_docs_count"], 12)
        self.assertEqual(docs["prose_and_count_docs_count"], 4)
        doc_paths = {t["path"] for t in docs["targets"]}
        self.assertIn("theories/becoming/daoli/DAOLI-WEN-FULL-MAP.md", doc_paths)
        self.assertIn("theories/becoming/daoli/DAOLI-WEN-FULL-MAP.zh.md", doc_paths)
        prose_paths = {t["path"] for t in docs["prose_and_count_targets"]}
        self.assertEqual(
            prose_paths,
            {
                "theories/becoming/topics/HUMAN-AUDIT-GUIDE.md",
                "theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md",
                "theories/becoming/topics/CANONICAL-MAP.md",
                "theories/becoming/topics/CANONICAL-MAP.zh.md",
            },
        )
        self.assertEqual(
            docs["zh_editions_refresh_targets"],
            [
                "theories/becoming/ALIGNMENT-FOUNDATION.zh.md",
                "theories/becoming/KERNEL.zh.md",
                "theories/becoming/topics/CANONICAL-MAP.zh.md",
                "theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md",
            ],
        )

        tool_paths = {u["path"] for u in plan["tool_checker_and_experiment_updates"]}
        self.assertIn("experiments/continuous-ontology-lab/check_continuous_ontology_lab.py", tool_paths)

        self.assertEqual(len(plan["ufold1_traps"]), 4)
        self.assertEqual(len(plan["hc1_coupled_gates"]), 6)
        self.assertEqual(len(plan["preserved_negative_fixtures"]), 12)
        self.assertTrue(all(f["verified_present"] for f in plan["preserved_negative_fixtures"]))

    def test_committed_manifest_structural_and_snapshot_parity(self) -> None:
        self.assertTrue(MANIFEST_JSON.is_file(), "Committed results/m5_retirement_manifest.json is missing")
        committed = json.loads(MANIFEST_JSON.read_text(encoding="utf-8"))
        # Structural invariants always match regardless of new packages (e.g., SS1 #123) or UFOLD1 landing
        self.assertEqual(set(committed.keys()), set(self.plan.keys()))
        self.assertEqual(committed["shells"], self.plan["shells"])
        self.assertEqual(committed["deleted_shell_inventory"], self.plan["deleted_shell_inventory"])
        self.assertEqual(committed["preserved_negative_fixtures"], self.plan["preserved_negative_fixtures"])
        self.assertEqual(
            [g["gate"] for g in committed["hc1_coupled_gates"]],
            [g["gate"] for g in self.plan["hc1_coupled_gates"]],
        )
        self.assertEqual(committed["ufold1_traps"], self.plan["ufold1_traps"])
        self.assertTrue(committed["tempdir_dry_run"]["all_invariants_passed"])

        # When checkout module/record counts and UFOLD1 mode match the committed snapshot, require exact equality
        same_snapshot = (
            committed["manifest_delta"]["live_head_periphery_modules"]["before"]
            == self.plan["manifest_delta"]["live_head_periphery_modules"]["before"]
            and committed["record_canonicalization_targets"]["total_live_records_scanned"]
            == self.plan["record_canonicalization_targets"]["total_live_records_scanned"]
            and committed["ufold1_mode_detected"] == self.plan["ufold1_mode_detected"]
        )
        if same_snapshot:
            self.assertEqual(committed, self.plan)

    def test_tempdir_dry_run_live_mode_and_cli(self) -> None:
        dry = self.plan["tempdir_dry_run"]
        delta = self.plan["manifest_delta"]
        expected_active = delta["live_head_periphery_modules"]["after"]
        expected_lake = delta["lakefile_lean_libs"]["after"]
        expected_mathlib = delta["mathlib_split"]["mathlib_after"]
        expected_non_mathlib = delta["mathlib_split"]["non_mathlib_after"]

        self.assertIsNotNone(dry)
        self.assertTrue(dry["all_invariants_passed"])
        self.assertEqual(dry["exact_lean_invocations"], 0)
        self.assertFalse(dry["dot_lake_copied"])
        self.assertTrue(dry["repo_working_tree_untouched"])
        self.assertEqual(dry["staged_shell_files_deleted"], 65)
        self.assertEqual(dry["ufold1_mode"], self.plan["ufold1_mode_detected"])
        self.assertEqual(dry["ufold1_rewires_applied"] + dry["ufold1_already_rewired"], 11)
        self.assertEqual(dry["deleted_shell_dirs_remaining"], [])
        self.assertEqual(dry["leftover_record_shell_paths"], [])
        self.assertEqual(dry["record_binding_errors"], [])
        self.assertEqual(dry["leftover_paper_shell_paths"], [])
        self.assertEqual(dry["leftover_doc_shell_paths"], [])
        self.assertEqual(dry["leftover_script_shell_paths"], [])
        self.assertEqual(dry["preserved_negative_fixtures_count"], 12)
        self.assertEqual(dry["preserved_negative_fixtures_missing"], [])
        self.assertTrue(dry["l1_negative_tamper_fixtures_preserved"])

        sync = dry["manifest_sync"]
        self.assertEqual(sync["lake_libs_count"], expected_lake)
        self.assertEqual(sync["manifest_modules_count"], expected_active)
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
        self.assertEqual(gate4["missing_count"], gate4["grandfathered_count"])
        self.assertEqual(gate4["new_offenders"], [])
        self.assertEqual(gate4["stale_entries"], [])
        self.assertEqual(gate4["invalid_compat_alias_modules"], [])

        freeze = dry["foundation_freeze_tier_b"]
        self.assertTrue(freeze["floor_ok"])
        self.assertEqual(freeze["active_total"], expected_active)
        self.assertEqual(freeze["active_mathlib"], expected_mathlib)
        self.assertEqual(freeze["active_non_mathlib"], expected_non_mathlib)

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

    def test_tempdir_dry_run_post_ufold1_mode(self) -> None:
        """Verify M5 dry-run succeeds cleanly when UFOLD1 Slot 7 has already landed (0 callers remaining)."""
        post_dry = m5.run_tempdir_dry_run(self.repo_root, simulate_post_ufold1_input=True)
        self.assertTrue(post_dry["all_invariants_passed"])
        self.assertEqual(post_dry["ufold1_mode"], "post_ufold1")
        self.assertEqual(post_dry["ufold1_rewires_applied"], 0)
        self.assertEqual(post_dry["ufold1_already_rewired"], 11)
        self.assertFalse(post_dry["ed_checker_rewired_in_sim"])
        self.assertEqual(post_dry["deleted_shell_dirs_remaining"], [])
        self.assertEqual(post_dry["manifest_sync"]["leftover_lean_shell_imports"], [])
        self.assertEqual(post_dry["preserved_negative_fixtures_count"], 12)
        self.assertTrue(post_dry["l1_negative_tamper_fixtures_preserved"])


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
