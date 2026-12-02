"""Gate tests protecting the Mapping Wisdom Paper Collection against Lean refactors."""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
PAPERS_DIR = REPO_ROOT / "papers"
CATALOG_PATH = PAPERS_DIR / "CATALOG.json"
README_PATH = PAPERS_DIR / "README.md"
COLLECTION_VERIFIER = PAPERS_DIR / "verify_collection.py"
PAPER7_VERIFIER = PAPERS_DIR / "evolutionary-blueprint-maya-liangzhi/verify_citations.py"


class PaperCollectionTests(unittest.TestCase):
    def test_catalog_and_readme_cover_all_papers(self) -> None:
        self.assertTrue(CATALOG_PATH.is_file())
        self.assertTrue(README_PATH.is_file())
        catalog = json.loads(CATALOG_PATH.read_text(encoding="utf-8"))
        papers = catalog.get("papers", [])
        self.assertGreaterEqual(len(papers), 7)
        readme = README_PATH.read_text(encoding="utf-8")
        ids = [p["id"] for p in papers]
        self.assertEqual(len(ids), len(set(ids)))
        for p in papers:
            self.assertIn(f"Paper {p['series_number']}", readme)
            if p["status"] == "on_main":
                self.assertTrue((REPO_ROOT / p["directory"]).is_dir())
                for ms in p["manuscripts"]:
                    self.assertTrue((REPO_ROOT / ms).is_file())

    def test_collection_refactor_guard_gate(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(COLLECTION_VERIFIER), "--gate"],
            cwd=str(REPO_ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        self.assertEqual(
            proc.returncode,
            0,
            msg=f"verify_collection.py --gate failed:\n{proc.stdout}\n{proc.stderr}",
        )
        self.assertIn("Status            : PASS", proc.stdout)

    def test_paper7_citations_strict_and_gate(self) -> None:
        for flag in ("--strict-lines", "--gate"):
            proc = subprocess.run(
                [sys.executable, "-B", "-O", str(PAPER7_VERIFIER), flag],
                cwd=str(REPO_ROOT),
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            self.assertEqual(
                proc.returncode,
                0,
                msg=f"verify_citations.py {flag} failed:\n{proc.stdout}\n{proc.stderr}",
            )
            self.assertIn("Verified decls    : 69", proc.stdout)

    def test_paper7_sync_is_idempotent(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(PAPER7_VERIFIER), "--sync"],
            cwd=str(REPO_ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        self.assertEqual(
            proc.returncode,
            0,
            msg=f"verify_citations.py --sync failed:\n{proc.stdout}\n{proc.stderr}",
        )
        self.assertIn("already match live line numbers", proc.stdout)


if __name__ == "__main__":
    unittest.main()
