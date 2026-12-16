#!/usr/bin/env python3
"""Zero-dependency retrieval regression suite for `history/query.py` and `docs/KEYS.toml`.

Pure Python 3.11+ standard library `unittest` (ZERO bare `assert` statements, ZERO float literals).
Run from repository root:
    PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest history/test_query.py -v
"""
from __future__ import annotations

import ast
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import tomllib
import unittest
from typing import Any

sys.dont_write_bytecode = True

HISTORY_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = HISTORY_DIR.parent
QUERY_PY_PATH: Path = HISTORY_DIR / "query.py"
BUILD_ATLAS_PATH: Path = HISTORY_DIR / "archaeology" / "build_atlas.py"
KEYS_TOML_PATH: Path = REPO_ROOT / "docs" / "KEYS.toml"


def _load_query_module() -> Any:
    spec = importlib.util.spec_from_file_location("history_query_under_test", QUERY_PY_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load module spec from {QUERY_PY_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


QUERY_MOD: Any = _load_query_module()


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = QUERY_MOD.main(argv)
    return rc, out_buf.getvalue(), err_buf.getvalue()


def _run_json(argv: list[str]) -> dict[str, Any]:
    rc, out, err = _run_cli(["--json", *argv])
    if rc != 0:
        raise AssertionError(f"CLI exited with {rc}: stderr={err!r}")
    data = json.loads(out)
    if not isinstance(data, dict):
        raise AssertionError("Expected JSON object output")
    return data


class HistoryQueryRegressionTests(unittest.TestCase):
    """Covers all 9 previously silent-miss queries, 5-view search, backlinks, aliases, and status."""

    def test_ast_zero_bare_asserts_and_zero_floats(self) -> None:
        for path in (QUERY_PY_PATH, Path(__file__).resolve(), BUILD_ATLAS_PATH):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
            float_literals = sum(
                1
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            )
            self.assertEqual(bare_asserts, 0, f"{path} contains bare assert statements")
            self.assertEqual(float_literals, 0, f"{path} contains float literals")

    def test_keys_toml_lightweight_namespace_registry(self) -> None:
        self.assertTrue(KEYS_TOML_PATH.is_file(), "docs/KEYS.toml must exist")
        raw = KEYS_TOML_PATH.read_text(encoding="utf-8")
        line_count = len(raw.splitlines())
        self.assertGreaterEqual(line_count, 15)
        self.assertLessEqual(line_count, 50)
        parsed = tomllib.loads(raw)
        self.assertEqual(parsed.get("schema"), 1)
        self.assertNotIn("edges", parsed)
        harvest = parsed.get("harvest") or {}
        self.assertEqual(harvest.get("lean_root"), "formal/Dao/")

        sample_keys = (
            "L1",
            "L10",
            "DE-01",
            "DE-06",
            "DE-33",
            "EX1",
            "EX9",
            "TR2",
            "LA4",
            "AD1",
            "UE31b",
            "MQ1",
            "MQ7",
            "EV19",
            "MEOS1",
            "T1",
            "T8",
        )
        for sample in sample_keys:
            matches = QUERY_MOD._registry_matches(sample, parsed)
            self.assertGreaterEqual(
                len(matches), 1, f"Expected docs/KEYS.toml namespace match for {sample!r}"
            )

    def test_nine_previously_silent_miss_queries(self) -> None:
        queries = (
            "datong",
            "大同",
            "中华变化论",
            "ZHONGHUA",
            "daoli-wen-kernel-b",
            "organizing-action",
            "UmegakiDPI",
            "meos1",
            "BrakeReview",
        )
        for q in queries:
            with self.subTest(query=q):
                rc, human_out, err = _run_cli([q, "--limit", "5"])
                self.assertEqual(rc, 0, err)
                self.assertIn("History atlas · snapshot_commit ", human_out)
                self.assertIn("generated 2026-12-16", human_out)
                self.assertNotIn("No matches found.", human_out)

                payload = _run_json(["--all", q, "--limit", "5"])
                total_across_views = (
                    int(payload["atlas_total_matched"])
                    + int(payload["piece_files_total_matched"])
                    + int(payload["exploration_files_total_matched"])
                    + int(payload["branch_files_total_matched"])
                    + int(payload["salvage_total_matched"])
                )
                self.assertGreater(total_across_views, 0, f"--all found 0 hits for {q!r}")
                self.assertEqual(payload["other_views_with_matches"], {})

        # Bilingual alias parity: 大同 <-> datong
        p_en = _run_json(["--all", "datong"])
        p_zh = _run_json(["--all", "大同"])
        self.assertEqual(p_en["atlas_total_matched"], p_zh["atlas_total_matched"])
        self.assertEqual(p_en["piece_files_total_matched"], p_zh["piece_files_total_matched"])
        self.assertEqual(p_en["salvage_total_matched"], p_zh["salvage_total_matched"])

        # Zhonghua bilingual parity and card target
        p_zh_book = _run_json(["--all", "中华变化论"])
        p_en_book = _run_json(["--all", "ZHONGHUA"])
        self.assertEqual(p_zh_book["atlas_total_matched"], p_en_book["atlas_total_matched"])
        zh_ids = [it["id"] for it in p_zh_book["items"]]
        self.assertIn("sub-zhonghua-becoming-classics", zh_ids)

        # UmegakiDPI card explicitly points to history/pieces/physics-and-quantum/lean/umegaki-dpi
        rc_u, out_u, _ = _run_cli(["UmegakiDPI", "--limit", "3"])
        self.assertEqual(rc_u, 0)
        self.assertIn("history/pieces/physics-and-quantum/lean/umegaki-dpi", out_u)

    def test_unsearched_view_hint_on_branch_only_term(self) -> None:
        # CLEANROOM-REPORT.md exists only in history/branches/kernel0-20261211/...
        rc, out, err = _run_cli(["CLEANROOM-REPORT.md"])
        self.assertEqual(rc, 0, err)
        self.assertIn("Atlas matches: 0", out)
        self.assertIn("Other views with matches: --branches (1)", out)
        self.assertNotIn("No matches found.", out)

    def test_all_flag_searches_five_views(self) -> None:
        org = _run_json(["--all", "organizing-action", "--limit", "5"])
        self.assertGreater(org["atlas_total_matched"], 0)
        self.assertEqual(org["branch_files_total_matched"], 141)
        self.assertGreater(org["exploration_files_total_matched"], 0)
        self.assertGreater(org["salvage_total_matched"], 0)

    def test_refs_split_passes_bad_and_backlinks_alias(self) -> None:
        rc, out, err = _run_cli(["--refs", "splitPassesBad", "--limit", "5"])
        self.assertEqual(rc, 0, err)
        self.assertIn("History atlas · snapshot_commit ", out)
        self.assertIn("Lean declarations in formal/Dao:", out)
        self.assertIn("formal/Dao/Core/FiniteLog.lean", out)
        self.assertIn("theorem splitPassesBad", out)

        refs_json = _run_json(["--backlinks", "splitPassesBad", "--limit", "5"])
        decls = refs_json["lean_declarations"]
        self.assertGreaterEqual(len(decls), 1)
        self.assertEqual(decls[0]["name"], "splitPassesBad")
        backlinks = refs_json["backlinks"]
        for cat in ("docs", "formal", "empirical", "history"):
            self.assertIn(cat, backlinks, f"Expected backlinks in category {cat!r}")
            self.assertGreater(backlinks[cat]["files"], 0)

        # Paper slug auto-harvest
        slug_json = _run_json(["--refs", "alignment-limits-and-co-alignment", "--limit", "3"])
        self.assertIn("docs/papers/alignment-limits-and-co-alignment", slug_json["harvested_dirs"])

    def test_branches_commit_sha_blob_sha_and_kernel0_alias(self) -> None:
        by_commit = _run_json(["--branches", "29d6783ebd", "--limit", "5"])
        self.assertEqual(by_commit["branch_files_total_matched"], 19)
        self.assertEqual(
            by_commit["branch_files"][0]["branch_snapshot"],
            "meos1-multi-eig-eos-tube-20261210",
        )

        by_blob = _run_json(["--branches", "b0bffdd7c658", "--limit", "5"])
        self.assertGreaterEqual(by_blob["branch_files_total_matched"], 1)

        k_hyphen = _run_json(["--branches", "kernel-0", "--limit", "5"])
        k_upper = _run_json(["--branches", "KERNEL-0", "--limit", "5"])
        k_plain = _run_json(["--branches", "kernel0", "--limit", "5"])
        self.assertEqual(k_hyphen["branch_files_total_matched"], 1139)
        self.assertEqual(k_upper["branch_files_total_matched"], 1139)
        self.assertEqual(k_plain["branch_files_total_matched"], 1139)

        rc, human_k, _ = _run_cli(["--branches", "kernel-0", "--limit", "3"])
        self.assertEqual(rc, 0)
        self.assertIn("diff overlays relative to each branch's merge-base", human_k)
        self.assertIn("Local recovery only", human_k)

    def test_red_cards_numbered_33_and_status_freshness(self) -> None:
        numbered = _run_json(["--red-cards", "--numbered", "--limit", "100"])
        self.assertEqual(numbered["atlas_total_matched"], 33)
        ids = [it["id"] for it in numbered["items"]]
        self.assertEqual(ids[0], "DE-01")
        self.assertEqual(ids[-1], "DE-33")

        all_red = _run_json(["--red-cards", "--limit", "100"])
        self.assertEqual(all_red["atlas_total_matched"], 60)

        rc06, out06, _ = _run_cli(["DE-06", "--limit", "1"])
        self.assertEqual(rc06, 0)
        self.assertIn("[RESOLVED by R1/L1: formal/Dao/Alignment/BrakeReview.lean]", out06)

        rc28, out28, _ = _run_cli(["DE-28", "--limit", "1"])
        self.assertEqual(rc28, 0)
        self.assertIn("[NARROWED: 458→434]", out28)

        rc01, out01, _ = _run_cli(["DE-01", "--limit", "1"])
        self.assertEqual(rc01, 0)
        self.assertIn("[STANDING]", out01)

    def test_revision_note_displayed_when_piece_source_ref_differs(self) -> None:
        for item_query in ("paper-p15", "lean-pre-palomar-facade"):
            rc, out, _ = _run_cli([item_query, "--limit", "1"])
            self.assertEqual(rc, 0)
            self.assertIn("Revision note:", out)
            self.assertIn("refs/salvage/37papers-remediated-20261210", out)

    def test_domain_filter_unification(self) -> None:
        pairs = (
            ("physics-quantum", "physics-and-quantum"),
            ("learning-ml", "learning-and-ml"),
            ("biology-ecology", "life-and-ecology"),
            ("foundation", "foundations-and-logic"),
            ("language-wen", "language-and-codes"),
            ("cognition-affect", "cognition-and-aesthetics"),
            ("alignment", "alignment-and-governance"),
        )
        for atlas_dom, piece_dom in pairs:
            with self.subTest(atlas_dom=atlas_dom, piece_dom=piece_dom):
                r1 = _run_json(["e", "--domain", atlas_dom, "--limit", "5"])
                r2 = _run_json(["e", "--domain", piece_dom, "--limit", "5"])
                self.assertEqual(r1["atlas_total_matched"], r2["atlas_total_matched"])
                self.assertGreater(r1["atlas_total_matched"], 0)
                self.assertEqual(r1["piece_files_total_matched"], r2["piece_files_total_matched"])
                self.assertGreater(r1["piece_files_total_matched"], 0)

    def test_genuinely_absent_term(self) -> None:
        sentinel = "ZXQ_NONEXISTENT_SENTINEL_99417"
        rc, out, err = _run_cli([sentinel])
        self.assertEqual(rc, 0, err)
        self.assertIn("No matches found.", out)
        self.assertNotIn("Other views with matches:", out)
        self.assertIn("rg --no-ignore -F", out)

        all_json = _run_json(["--all", sentinel])
        self.assertEqual(all_json["atlas_total_matched"], 0)
        self.assertEqual(all_json["piece_files_total_matched"], 0)
        self.assertEqual(all_json["exploration_files_total_matched"], 0)
        self.assertEqual(all_json["branch_files_total_matched"], 0)
        self.assertEqual(all_json["salvage_total_matched"], 0)

        rc_ref, out_ref, _ = _run_cli(["--refs", sentinel])
        self.assertEqual(rc_ref, 0)
        self.assertIn("No references found", out_ref)


if __name__ == "__main__":
    unittest.main()
