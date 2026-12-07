#!/usr/bin/env python3
"""Unit and live-repo ratchet tests for `tools/research/check_duplicate_theorems.py`."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[3]
TOOLS_RESEARCH = REPO_ROOT / "tools" / "research"
if str(TOOLS_RESEARCH) not in sys.path:
    sys.path.insert(0, str(TOOLS_RESEARCH))

import check_duplicate_theorems as cdt  # noqa: E402


class DuplicateTheoremsTests(unittest.TestCase):
    def test_strip_comments_and_strings_ignores_nested_and_quoted_theorems(self) -> None:
        src = (
            '-- theorem in_line_comment : True := trivial\n'
            '/- theorem in_block /- nested theorem inner -/ still_block -/\n'
            'def msg : String := "theorem in_string \\"escaped\\" : True := trivial"\n'
            'theorem real_thm : True := trivial\n'
        )
        occs = cdt.scan_lean_source(src, package="demo", mathlib=False, rel_path="demo/Demo.lean")
        self.assertEqual([o.short_name for o in occs], ["real_thm"])

    def test_scan_lean_source_handles_modifiers_namespaces_and_multiline(self) -> None:
        src = (
            "@[simp] private theorem Demo.helper_a (x : Nat) :\n"
            "    x = x := rfl\n"
            "open Nat in\n"
            "protected lemma helper_b\n"
            "    (y : Nat) : y = y := rfl\n"
        )
        occs = cdt.scan_lean_source(src, package="demo", mathlib=False, rel_path="demo/Demo.lean")
        self.assertEqual([(o.kind, o.short_name) for o in occs], [("theorem", "helper_a"), ("lemma", "helper_b")])

    def test_synthetic_manifest_excludes_becoming_and_lake_and_enforces_ratchet(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lean_root = Path(td)
            (lean_root / "becoming" / "Becoming").mkdir(parents=True)
            (lean_root / "becoming" / "Becoming" / "Core.lean").write_text(
                "theorem dup_helper : True := trivial\n", encoding="utf-8"
            )
            (lean_root / "pkg-a" / ".lake" / "build").mkdir(parents=True)
            (lean_root / "pkg-a" / ".lake" / "build" / "Shadow.lean").write_text(
                "theorem dup_helper : True := trivial\n", encoding="utf-8"
            )
            (lean_root / "pkg-a" / "PkgA.lean").write_text(
                "theorem dup_helper : True := trivial\n", encoding="utf-8"
            )
            (lean_root / "pkg-b").mkdir(parents=True)
            (lean_root / "pkg-b" / "PkgB.lean").write_text(
                "theorem dup_helper : True := trivial\n"
                "theorem unique_b : True := trivial\n",
                encoding="utf-8",
            )
            (lean_root / "pkg-mathlib").mkdir(parents=True)
            (lean_root / "pkg-mathlib" / "PkgM.lean").write_text(
                "theorem dup_helper : True := trivial\n", encoding="utf-8"
            )
            manifest = lean_root / "periphery-manifest.json"
            manifest.write_text(
                json.dumps(
                    {
                        "modules": [
                            {"module": "Becoming", "source": "becoming/Becoming/Core.lean", "mathlib": False},
                            {"module": "PkgA", "source": "pkg-a/PkgA.lean", "mathlib": False},
                            {"module": "PkgB", "source": "pkg-b/PkgB.lean", "mathlib": False},
                            {"module": "PkgM", "source": "pkg-mathlib/PkgM.lean", "mathlib": True},
                        ]
                    }
                ),
                encoding="utf-8",
            )

            report = cdt.analyze_packages(manifest_path=manifest, lean_root=lean_root, include_signatures=True)
            self.assertEqual(report["package_count"], 3)
            self.assertEqual(report["init_only_package_count"], 2)
            self.assertEqual(
                report["metrics"],
                {
                    "duplicate_short_names": 1,
                    "excess_occurrences": 2,
                    "init_only_duplicate_short_names": 1,
                    "init_only_excess_occurrences": 1,
                },
            )
            self.assertEqual(report["all_packages"]["duplicate_signatures"], 1)

            ok, violations = cdt.check_ratchet(
                report,
                {
                    "duplicate_short_names": 1,
                    "excess_occurrences": 2,
                    "init_only_duplicate_short_names": 1,
                    "init_only_excess_occurrences": 1,
                },
            )
            self.assertTrue(ok)
            self.assertEqual(violations, [])

            bad_ok, bad_violations = cdt.check_ratchet(
                report,
                {
                    "duplicate_short_names": 1,
                    "excess_occurrences": 1,
                    "init_only_duplicate_short_names": 1,
                    "init_only_excess_occurrences": 1,
                },
            )
            self.assertFalse(bad_ok)
            self.assertEqual(len(bad_violations), 1)
            self.assertIn("excess_occurrences", bad_violations[0])

    def test_live_repo_ratchet_passes_and_counts_match_or_improve(self) -> None:
        report = cdt.analyze_packages(include_signatures=True)
        passed, violations = cdt.check_ratchet(report)
        self.assertTrue(passed, msg="; ".join(violations))
        self.assertEqual(cdt.main(["--check"]), 0)

    def test_zero_bare_assert_or_user_home_paths(self) -> None:
        forbidden_prefix = "/" + "Users" + "/"
        for py_file in (TOOLS_RESEARCH / "check_duplicate_theorems.py", Path(__file__).resolve()):
            text = py_file.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_prefix, text, str(py_file))
            for idx, line in enumerate(text.splitlines(), start=1):
                stripped = line.lstrip()
                self.assertFalse(
                    stripped.startswith("assert ") or stripped.startswith("assert("),
                    f"Bare assert in {py_file}:{idx}",
                )


if __name__ == "__main__":
    unittest.main()
