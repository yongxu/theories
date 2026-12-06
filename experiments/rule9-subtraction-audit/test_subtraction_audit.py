"""Unit tests for static Rule 4/9 subtraction & cross-frontier audit (`EXACT_LEAN=0`)."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

AUDIT_DIR = Path(__file__).resolve().parent
REPO_ROOT = AUDIT_DIR.parents[1]
if str(AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(AUDIT_DIR))

import audit_subtraction_candidates as asc  # noqa: E402


class SubtractionAuditTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report_path = REPO_ROOT / asc.DEFAULT_OUTPUT_REL
        cls.report_text = cls.report_path.read_text(encoding="utf-8")
        cls.report = json.loads(cls.report_text)

    def test_production_script_has_zero_bare_asserts_and_no_users_path(self) -> None:
        src_path = AUDIT_DIR / "audit_subtraction_candidates.py"
        src_text = src_path.read_text(encoding="utf-8")
        forbidden = "/Us" + "ers/"
        self.assertNotIn(forbidden, src_text)
        tree = ast.parse(src_text)
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(assert_nodes, [], "Production script must have zero bare assert statements")

    def test_report_has_no_users_path_and_required_top_keys(self) -> None:
        forbidden = "/Us" + "ers/"
        self.assertNotIn(forbidden, self.report_text)
        expected_keys = {
            "schema_version",
            "audit_mode",
            "rule2_policy",
            "sources",
            "summary",
            "becoming_core_coupling",
            "top_inbound_hubs",
            "concept_cluster_spread",
            "top_pair_overlaps",
            "subtraction_candidates",
            "irreducible_domain_witnesses",
            "cross_frontier_audit",
            "modules",
        }
        self.assertTrue(expected_keys.issubset(self.report.keys()))
        self.assertEqual(self.report["audit_mode"], "EXACT_LEAN=0_static_stdlib")

    def test_validate_no_users_path_rejects_leak(self) -> None:
        forbidden = "/Us" + "ers/"
        with self.assertRaises(ValueError):
            asc.validate_no_users_path('{"bad": "' + forbidden + 'someone/foo"}')

    def test_manifest_counts_and_shell_accounting(self) -> None:
        s = self.report["summary"]
        mods = self.report["modules"]
        self.assertEqual(s["manifest_module_count"], 121)
        self.assertEqual(len(mods), 121)
        self.assertEqual(s["active_non_shell_count"] + s["compat_alias_shell_count"], 121)
        self.assertEqual(s["compat_alias_shell_count"], 19)
        self.assertEqual(sum(s["classification_counts"].values()), 121)
        self.assertEqual(sum(s["layer_counts"].values()), 121)
        self.assertEqual(
            s["total_authored_declarations"],
            s["total_theorem_lemma"] + s["total_def_struct_ind_class_abbrev"],
        )

    def test_rule2_never_labels_unlinked_modules_as_deadwood(self) -> None:
        mods = self.report["modules"]
        standalone = [m for m in mods if m["classification"] == "standalone_unfolded"]
        self.assertGreater(len(standalone), 0)
        for m in mods:
            self.assertNotIn("deadwood", m["classification"].lower())
            self.assertNotIn("deadwood", m["rule2_status"].lower())
            self.assertNotIn("dead_code", m["classification"].lower())
        for m in standalone:
            self.assertEqual(m["inbound_count"], 0)
            self.assertGreater(m["authored_declarations"], 0)
            self.assertEqual(m["rule2_status"], "unmapped_yet")

    def test_strip_lean_comments_and_strings(self) -> None:
        sample = (
            "-- theorem fake_in_line_comment : True := trivial\n"
            "/- outer /- nested theorem fake_nested : True := trivial -/ -/\n"
            'def strExample : String := "theorem fake_in_str : True"\n'
            "theorem real_thm : True := trivial\n"
        )
        cleaned = asc.strip_lean_comments_and_strings(sample)
        decls = asc.DECL_RE.findall(cleaned)
        self.assertEqual(decls, [("def", "strExample"), ("theorem", "real_thm")])

    def test_cross_frontier_ownership_disjoint(self) -> None:
        cfa = self.report["cross_frontier_audit"]
        self.assertEqual(cfa["declared_ownership_overlaps"], [])
        for row in ("CS2", "AF1", "TC1", "SS1", "FC1", "KRW2", "PRC9", "CC2", "HC1"):
            self.assertTrue(cfa["rows_present"].get(row), f"Missing row {row}")

    def test_markdown_roadmaps_exist_and_no_users_path(self) -> None:
        forbidden = "/Us" + "ers/"
        conv_dir = REPO_ROOT / "drafts/2026-12-06-frontier-convergence"
        for name in ("RULE4-RULE9-SUBTRACTION-ROADMAP.md", "FRONTIER-COORDINATION-DASHBOARD.md"):
            p = conv_dir / name
            self.assertTrue(p.is_file(), f"Missing {name}")
            self.assertNotIn(forbidden, p.read_text(encoding="utf-8"))

    def test_deterministic_execution(self) -> None:
        r1 = asc.run_audit(REPO_ROOT, None)
        r2 = asc.run_audit(REPO_ROOT, None)
        j1 = json.dumps(r1, sort_keys=True)
        j2 = json.dumps(r2, sort_keys=True)
        self.assertEqual(j1, j2)


if __name__ == "__main__":
    unittest.main()
