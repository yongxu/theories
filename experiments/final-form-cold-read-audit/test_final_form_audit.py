#!/usr/bin/env python3
"""Unit tests for audit_final_form.py (-B -O safe; uses unittest assertions only)."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

AUDIT_DIR = Path(__file__).resolve().parent
REPO_ROOT = AUDIT_DIR.parents[1]

if str(AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(AUDIT_DIR))

import audit_final_form  # noqa: E402
import rehearse_human_audit  # noqa: E402


class FinalFormAuditTests(unittest.TestCase):
    """Twelve -O-safe consistency, link, Rule-2 honesty, and DW audit checks."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.receipts = audit_final_form.collect_live_receipts(REPO_ROOT)
        cls.findings = audit_final_form.audit_front_pages(REPO_ROOT, cls.receipts)
        cls.rule2 = audit_final_form.audit_rule2_honesty(REPO_ROOT)
        cls.links = audit_final_form.audit_markdown_links(REPO_ROOT)
        cls.dw_hits = audit_final_form.scan_dw_wording(REPO_ROOT)

    def test_01_becoming_receipt_zero_axioms_and_counts(self) -> None:
        bv = self.receipts["becoming"]
        self.assertEqual(bv["status"], "passed")
        self.assertTrue(bv["core_compiles_from_prelude"])
        self.assertEqual(bv["authored_axioms"], 0)
        self.assertEqual(bv["closure_modules"], 625)
        self.assertEqual(bv["core_modules"], 602)
        self.assertEqual(bv["kernel_modules"], 9)
        self.assertEqual(bv["declarations"], 40793)
        self.assertEqual(bv["theorems"], 28638)
        self.assertEqual(bv["toolchain"], "v4.30.0-rc2")

    def test_02_periphery_manifest_counts_reconcile(self) -> None:
        pm = self.receipts["periphery"]
        self.assertGreaterEqual(pm["total"], 136)
        self.assertEqual(pm["active"], pm["total"])
        self.assertEqual(pm["compat_alias"], 0)
        self.assertGreaterEqual(pm["mathlib"], 94)
        self.assertGreaterEqual(pm["non_mathlib"], 38)
        self.assertEqual(pm["mathlib"] + pm["non_mathlib"], pm["total"])
        self.assertEqual(
            pm["l0_universal"] + pm["l1_l3_constructive"] + pm["l2_continuous"] + pm["l3_operator"] + pm["bridges_domain"],
            pm["total"],
        )
        self.assertEqual(pm["bridges_legacy"], 0)

    def test_03_living_lenses_and_duplicate_ratchet_zero(self) -> None:
        pm = self.receipts["periphery"]
        ll = self.receipts["living_lenses"]
        self.assertEqual(ll["manifest_total_modules"], pm["total"])
        self.assertEqual(sum(ll["role_counts"].values()), pm["total"])
        self.assertGreaterEqual(ll["zero_fan_in_total"], 0)
        self.assertEqual(ll["unmapped_yet_modules"], 0)
        self.assertEqual(
            ll["duplicate_primitives_observed"],
            {"FiberSplit": 0, "ParamIndep": 0, "FinitePrefix": 0},
        )

    def test_04_runtime_ast_counts_490_plus_188_equals_678(self) -> None:
        rt = self.receipts["runtime"]
        self.assertGreaterEqual(rt["checks"], 8)
        self.assertGreaterEqual(rt["examples"], 16)
        self.assertGreaterEqual(rt["proposals"], 9)
        self.assertGreaterEqual(rt["unit_tests"], 490)
        self.assertEqual(rt["e2e_tests"], 188)
        self.assertEqual(rt["total_tests"], rt["unit_tests"] + rt["e2e_tests"])

    def test_05_matrix_p11_oracle_known_quirk(self) -> None:
        mat = self.receipts["matrix"]
        self.assertEqual(mat["cells_count"], 27)
        self.assertEqual(mat["p1_1_status"], "oracle_known_quirk")
        self.assertIn("v4.30.0-rc2", mat["p1_1_honest_boundary"])

    def test_06_rule2_honesty_invariants_pass_live(self) -> None:
        self.assertTrue(self.rule2["passed"])
        self.assertGreaterEqual(self.rule2["trajectory_audit_occurrences"], 1)
        self.assertEqual(self.rule2["unmapped_yet"], "如")
        self.assertEqual(self.rule2["orientation_violations"], [])
        self.assertEqual(self.rule2["normative_wisdom_violations"], [])
        self.assertTrue(self.rule2["theway_non_entailment_phrase"])
        self.assertTrue(self.rule2["theway_history_archive_link"])
        self.assertFalse(self.rule2["theway_lean_smuggling"])
        self.assertTrue(all(self.rule2["front_never_certified"].values()))

    def test_07_rule2_honesty_rejects_tampered_s3_anchor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            troot = Path(tmp)
            # Copy minimal files needed by audit_rule2_honesty
            for rel in (
                audit_final_form.TRAJECTORY_AUDIT_REL,
                audit_final_form.GLYPH_DAG_REL,
                audit_final_form.THEWAY_REL,
                "theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md",
                "theories/becoming/topics/HUMAN-AUDIT-GUIDE.md",
                "theories/becoming/ALIGNMENT-FOUNDATION.zh.md",
                "theories/becoming/ALIGNMENT-FOUNDATION.md",
                "theories/becoming/topics/FLAGSHIP-EMPIRICAL-MAP.zh.md",
                "theories/becoming/topics/FLAGSHIP-EMPIRICAL-MAP.md",
                "theories/becoming/ONE-PAGE.zh.md",
                "theories/becoming/ONE-PAGE.md",
            ):
                dst = troot / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(REPO_ROOT / rel, dst)
            wdir = troot / audit_final_form.WISDOMS_DIR_REL
            wdir.mkdir(parents=True, exist_ok=True)
            for wp in (REPO_ROOT / audit_final_form.WISDOMS_DIR_REL).glob("*.json"):
                shutil.copy2(wp, wdir / wp.name)

            # Tamper: add a Lean anchor onto a normative S3 entry
            s3_file = wdir / "ir-s3-shengsheng-one-way-care.json"
            data = json.loads(s3_file.read_text(encoding="utf-8"))
            data["lean_anchors"] = ["Becoming.Fake.smuggled"]
            s3_file.write_text(json.dumps(data), encoding="utf-8")

            res = audit_final_form.audit_rule2_honesty(troot)
            self.assertFalse(res["passed"])
            self.assertEqual(len(res["normative_wisdom_violations"]), 1)

    def test_08_front_audit_clean_live_and_catches_injected_drift(self) -> None:
        # Unrendered HC1 targets README.md and README.zh.md sync on make research-render during train;
        # all templates and hand-maintained front docs must have zero HIGH/MEDIUM findings.
        high_or_med = [
            f for f in self.findings
            if f.severity in ("HIGH", "MEDIUM") and f.file not in ("README.md", "README.zh.md")
        ]
        self.assertEqual(high_or_med, [], msg=str(high_or_med))

        with tempfile.TemporaryDirectory() as tmp:
            troot = Path(tmp)
            readme_zh = troot / "README.zh.md"
            readme_zh.write_text(
                "保留 `1` 项待修的 Lean 预言机兼容发现\n158 个实验目录\n",
                encoding="utf-8",
            )
            guide = troot / "theories/becoming/topics/HUMAN-AUDIT-GUIDE.md"
            guide.parent.mkdir(parents=True, exist_ok=True)
            guide.write_text("489 core unit + 188 E2E = 677\n", encoding="utf-8")

            synthetic_findings = audit_final_form.audit_front_pages(troot, self.receipts)
            cats = {f.category for f in synthetic_findings}
            self.assertIn("p1_1_oracle_quirk_wording", cats)
            self.assertIn("experiments_dir_count", cats)
            self.assertIn("runtime_test_count", cats)

    def test_09_markdown_links_three_doors_resolve_cleanly(self) -> None:
        self.assertTrue(self.links["passed"], msg=str(self.links["broken_links"]))
        self.assertEqual(self.links["broken_links"], [])
        self.assertGreater(self.links["total_local_links"], 500)

    def test_10_markdown_link_audit_detects_broken_link_and_skips_code(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            troot = Path(tmp)
            doc = troot / "doc.md"
            doc.write_text(
                "Valid [ok](target.md) and [ext](https://example.com) and `fake [code](missing.md)`.\n"
                "```md\n[fenced](also_missing.md)\n```\n"
                "Broken [bad](does_not_exist.md#sec).\n",
                encoding="utf-8",
            )
            (troot / "target.md").write_text("# Target\n", encoding="utf-8")
            res = audit_final_form.audit_markdown_links(troot, ("doc.md",))
            self.assertFalse(res["passed"])
            self.assertEqual(len(res["broken_links"]), 1)
            self.assertEqual(res["broken_links"][0].target, "does_not_exist.md#sec")
            self.assertEqual(res["broken_links"][0].line, 5)

    def test_11_dw_bounded_scan_detects_candidates_without_false_heading_hits(self) -> None:
        self.assertEqual(self.dw_hits, [], msg=str(self.dw_hits))

        with tempfile.TemporaryDirectory() as tmp:
            troot = Path(tmp)
            en = troot / "theories/becoming/topics/START-HERE.md"
            zh = troot / "theories/becoming/topics/USES.zh.md"
            en.parent.mkdir(parents=True, exist_ok=True)
            en.write_text(
                "### Locks in shared life\n"
                "`what the goal cannot see`\n"
                "Optimization drains what the goal cannot see.\n"
                "What lies outside its view is dropped.\n"
                "Under three conditions, a self-resetting rule can stay locked.\n",
                encoding="utf-8",
            )
            zh.write_text(
                "### 共同生活中的锁定\n"
                "`评判者读取什么`\n"
                "什么落在它的视野之外？\n"
                "耦合闭包之外的损失增长。\n"
                "还是在规则已经锁定之后？\n",
                encoding="utf-8",
            )
            hits = audit_final_form.scan_dw_wording(
                troot,
                targets=(
                    "theories/becoming/topics/START-HERE.md",
                    "theories/becoming/topics/USES.zh.md",
                ),
            )
            matched = [h.matched_phrase for h in hits]
            self.assertNotIn("Locks in", matched)
            self.assertEqual(len(hits), 6)
            self.assertEqual(
                {h.category for h in hits},
                {
                    "en_knower_verb_read_see",
                    "en_container_beyond_outside",
                    "en_ruler_contest_metaphor",
                    "zh_knower_verb_read_see",
                    "zh_container_beyond_outside",
                    "zh_ruler_contest_metaphor",
                },
            )

    def test_12_deterministic_report_emission_and_cli_check_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp1, tempfile.TemporaryDirectory() as tmp2:
            d1, d2 = Path(tmp1), Path(tmp2)
            audit_final_form.run_audit(REPO_ROOT, output_dir=d1, write_reports=True)
            audit_final_form.run_audit(REPO_ROOT, output_dir=d2, write_reports=True)
            for fname in (
                "COLD-READ-AUDIT-REPORT.md",
                "HC1-FRONT-SYNC-NOTES.md",
                "DW-BOUNDED-AUDIT-NOTE.md",
            ):
                p1, p2 = d1 / fname, d2 / fname
                self.assertTrue(p1.is_file())
                self.assertEqual(p1.read_bytes(), p2.read_bytes())

        rc = audit_final_form.main(["--check-only"])
        self.assertEqual(rc, 0)

    def test_13_human_audit_rehearsal_passes_and_preserves_zero_external_reviews(self) -> None:
        s1 = rehearse_human_audit.check_step_1_core_receipt(REPO_ROOT)
        s4 = rehearse_human_audit.check_step_4_failed_predictions(REPO_ROOT)
        s5 = rehearse_human_audit.check_step_5_firewalls_and_review_standing(REPO_ROOT)
        self.assertTrue(s1["passed"], msg=str(s1))
        self.assertTrue(s4["passed"], msg=str(s4))
        self.assertTrue(s5["passed"], msg=str(s5))
        self.assertEqual(s5["external_human_reviews_completed"], 0)
        self.assertEqual(s5["status"], "STATUS: AWAITING_EXTERNAL_HUMAN_REVIEW")


if __name__ == "__main__":
    unittest.main()
