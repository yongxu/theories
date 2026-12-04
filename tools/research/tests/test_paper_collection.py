"""Gate tests protecting the Mapping Wisdom Paper Collection against Lean refactors."""

from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
PAPERS_DIR = REPO_ROOT / "papers"
CATALOG_PATH = PAPERS_DIR / "CATALOG.json"
README_PATH = PAPERS_DIR / "README.md"
COLLECTION_VERIFIER = PAPERS_DIR / "verify_collection.py"
CATALOG_RENDERER = PAPERS_DIR / "render_catalog.py"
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
            self.assertIn("Verified decls    : 72", proc.stdout)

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

    def test_collection_only_flag_and_incremental_cache_reuse(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cache_file = Path(tmp) / "paper-cache.json"
            env = dict(os.environ, PAPER_COLLECTION_CACHE=str(cache_file))
            p1 = subprocess.run(
                [sys.executable, "-B", "-O", str(COLLECTION_VERIFIER), "--gate", "--only", "paper15", "--fresh"],
                cwd=str(REPO_ROOT),
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            self.assertEqual(p1.returncode, 0, msg=p1.stdout + p1.stderr)
            self.assertIn("paper15 (Paper 15, PP6): PRESENT (48/48 Lean decls verified)", p1.stdout)
            self.assertNotIn("[REUSED]", p1.stdout)

            p2 = subprocess.run(
                [sys.executable, "-B", "-O", str(COLLECTION_VERIFIER), "--gate", "--only", "paper15"],
                cwd=str(REPO_ROOT),
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            self.assertEqual(p2.returncode, 0, msg=p2.stdout + p2.stderr)
            self.assertIn("[REUSED]", p2.stdout)
            self.assertIn("Status            : PASS", p2.stdout)

    def test_render_catalog_check_passes_and_zero_bare_asserts(self) -> None:
        tree = ast.parse(CATALOG_RENDERER.read_text(encoding="utf-8"), filename=str(CATALOG_RENDERER))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert)

        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(CATALOG_RENDERER), "--check"],
            cwd=str(REPO_ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        self.assertEqual(
            proc.returncode,
            0,
            msg=f"render_catalog.py --check failed:\n{proc.stdout}\n{proc.stderr}",
        )
        summary = json.loads(proc.stdout)
        self.assertTrue(summary["up_to_date"])
        self.assertGreaterEqual(summary["paper_count"], 15)

    def test_render_catalog_auto_assigns_unnumbered_papers_without_collision(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pdir = Path(tmp) / "papers"
            for slug, payload in (
                (
                    "first-pinned",
                    {
                        "id": "paper1",
                        "series_number": 1,
                        "title": "Pinned Foundation",
                        "language": "en",
                        "row": "PP1",
                        "status": "on_main",
                        "manuscripts": ["papers/first-pinned/paper1.md"],
                        "manifest_kind": "citations_json_script",
                        "manifest": "papers/first-pinned/citations.json",
                        "verifier": "papers/first-pinned/verify.py",
                        "notes": "Pinned anchor paper.",
                    },
                ),
                (
                    "multi-observer",
                    {
                        "title": "Multi-Observer Local Friendliness",
                        "language": "en",
                        "row": "CFP4",
                        "status": "on_main",
                        "manuscripts": ["papers/multi-observer/paper.md"],
                        "manifest_kind": "citations_json_script",
                        "manifest": "papers/multi-observer/citations.json",
                        "verifier": "papers/multi-observer/verify.py",
                        "core_topics": "Multi-observer no-go",
                        "notes": "Unnumbered concurrent branch A.",
                    },
                ),
                (
                    "quantum-ontic",
                    {
                        "title": "Beyond Copenhagen Foundations",
                        "language": "en",
                        "row": "CFP6",
                        "status": "on_main",
                        "manuscripts": ["papers/quantum-ontic/paper.md"],
                        "manifest_kind": "citations_json_script",
                        "manifest": "papers/quantum-ontic/citations.json",
                        "verifier": "papers/quantum-ontic/verify.py",
                        "core_topics": "Ontic wavefunctions",
                        "notes": "Unnumbered concurrent branch B.",
                    },
                ),
            ):
                d = pdir / slug
                d.mkdir(parents=True, exist_ok=True)
                (d / "paper.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

            wproc = subprocess.run(
                [sys.executable, "-B", "-O", str(CATALOG_RENDERER), "--write", "--papers-dir", str(pdir)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            self.assertEqual(wproc.returncode, 0, msg=wproc.stdout + wproc.stderr)
            catalog = json.loads((pdir / "CATALOG.json").read_text(encoding="utf-8"))
            self.assertEqual([p["id"] for p in catalog["papers"]], ["paper1", "paper2", "paper3"])
            self.assertEqual([p["row"] for p in catalog["papers"]], ["PP1", "CFP4", "CFP6"])
            readme = (pdir / "README.md").read_text(encoding="utf-8")
            self.assertIn("Paper 2", readme)
            self.assertIn("Paper 3", readme)

            cproc = subprocess.run(
                [sys.executable, "-B", "-O", str(CATALOG_RENDERER), "--check", "--papers-dir", str(pdir)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            self.assertEqual(cproc.returncode, 0, msg=cproc.stdout + cproc.stderr)


if __name__ == "__main__":
    unittest.main()
