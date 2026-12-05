#!/usr/bin/env python3
"""Unit tests for RS-B1 (`daoli/` package promotion) and RS-B4 (dynamic `check_becoming.py`).

Pure Python stdlib, `-O`-safe (zero bare `assert`), no Lean invocation.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import unittest

REPO = Path(__file__).resolve().parents[3]
if str(REPO) not in sys.path:
    sys.path.insert(0, str(REPO))

from tools.research import live_metrics  # noqa: E402


class TestRSB1DaoliPackage(unittest.TestCase):
    def test_pyproject_and_top_level_daoli_package_exist(self) -> None:
        self.assertTrue((REPO / "pyproject.toml").is_file())
        self.assertTrue((REPO / "daoli/__init__.py").is_file())
        self.assertTrue((REPO / "daoli/__main__.py").is_file())
        self.assertTrue((REPO / "daoli/daoli_cli.py").is_file())
        self.assertTrue((REPO / "daoli/unified_compiler.py").is_file())
        self.assertTrue((REPO / "daoli/cgg_golden_v1.json").is_file())
        self.assertTrue((REPO / "daoli/zh_grammar_golden_v1.json").is_file())

    def test_live_metrics_points_to_promoted_daoli_package(self) -> None:
        self.assertEqual(live_metrics.RUNTIME_DIR, "daoli")
        rt = live_metrics.runtime_metrics(REPO)
        self.assertGreaterEqual(int(rt["checks"]), 8)
        self.assertGreaterEqual(int(rt["examples"]), 16)
        self.assertGreaterEqual(int(rt["tests"]), 100)

    def test_cli_entrypoints_and_compat_shims_agree(self) -> None:
        for cmd in (
            [sys.executable, "-B", "-O", "-m", "daoli", "diagnose", "ecological_fishery_mussel_bed", "--json"],
            [sys.executable, "-B", "-O", str(REPO / "tools/daoli.py"), "diagnose", "ecological_fishery_mussel_bed", "--json"],
            [sys.executable, "-B", "-O", str(REPO / "tools/daoli.py"), "unify", "--help"],
            [sys.executable, "-B", "-O", str(REPO / "tools/daoli.py"), "ir", "--verify"],
        ):
            proc = subprocess.run(cmd, cwd=REPO, text=True, capture_output=True, check=False)
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            if "diagnose" in cmd:
                payload = json.loads(proc.stdout)
                self.assertEqual(payload["case_id"], "ecological_fishery_mussel_bed")

        import daoli
        import daoli.structural_cases as d_sc
        import daoli.unified_compiler as d_uc

        ga_dir = str(REPO / "experiments/guarded-alignment-runtime")
        if ga_dir not in sys.path:
            sys.path.insert(0, ga_dir)
        import guarded_alignment
        import guarded_alignment.structural_cases as ga_sc
        import guarded_alignment.unified_compiler as ga_uc

        self.assertIs(ga_sc.diagnose_case, d_sc.diagnose_case)
        self.assertIs(ga_uc.run_unified_cli, d_uc.run_unified_cli)
        self.assertIs(guarded_alignment.diagnose_case, daoli.diagnose_case)


class TestRSB4DynamicBecomingChecker(unittest.TestCase):
    def test_discover_only_derives_graph_from_lakefile_and_becoming_lean(self) -> None:
        checker = REPO / "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/check_becoming.py"
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(checker), "--discover-only"],
            cwd=REPO,
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        info = json.loads(proc.stdout)
        self.assertEqual(info["discovery"], "dynamic-lakefile-and-becoming-lean")
        self.assertTrue(info["static_core_matches_dynamic"])
        self.assertEqual(len(info["kernel_modules"]), 9)
        self.assertEqual(info["core_count"], 590)
        self.assertEqual(info["closure_count"], 612)
        self.assertIn("becoming/test_core_kernel_i_rule9.py", info["tamper_suites"])

    def test_discover_spine_graph_handles_synthetic_new_module(self) -> None:
        checker_path = REPO / "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/check_becoming.py"
        spec = importlib.util.spec_from_file_location("check_becoming_rsb4_test", checker_path)
        cb = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cb)

        idx = cb.module_index()
        graph = cb.discover_spine_graph(idx)
        self.assertEqual(set(graph["core"]), set(cb.CORE))
        self.assertEqual(set(graph["kernel"]), set(cb.KERNEL))
        self.assertEqual(set(graph["foundation"]), set(cb.FOUNDATION))


if __name__ == "__main__":
    unittest.main()
