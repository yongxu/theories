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
import subprocess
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
            "DE-34",
            "DE-40",
            "DE-45",
            "DE-100",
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

    def test_red_cards_numbered_dynamic_and_status_freshness(self) -> None:
        dead_ends_data = json.loads(
            (HISTORY_DIR / "archaeology" / "data" / "dead_ends.json").read_text(encoding="utf-8")
        )
        expected_numbered_ids = [
            str(it["id"])
            for it in dead_ends_data["items"]
            if QUERY_MOD.RED_CARD_ID_RE.fullmatch(str(it.get("id") or ""))
        ]
        atlas_data = json.loads(
            (HISTORY_DIR / "archaeology" / "data" / "atlas.json").read_text(encoding="utf-8")
        )
        expected_all_red = sum(
            1 for it in atlas_data["items"] if it.get("grade") == "D" or it.get("kind") == "dead-end"
        )

        numbered = _run_json(["--red-cards", "--numbered", "--limit", str(len(expected_numbered_ids) + 100)])
        self.assertEqual(numbered["atlas_total_matched"], len(expected_numbered_ids))
        ids = [it["id"] for it in numbered["items"]]
        self.assertEqual(ids, expected_numbered_ids)
        self.assertEqual(ids[0], "DE-01")
        self.assertGreaterEqual(len(ids), 44)

        self.assertIsNotNone(QUERY_MOD.RED_CARD_ID_RE.fullmatch("DE-01"))
        self.assertIsNotNone(QUERY_MOD.RED_CARD_ID_RE.fullmatch("DE-48"))
        self.assertIsNotNone(QUERY_MOD.RED_CARD_ID_RE.fullmatch("DE-100"))
        self.assertIsNotNone(QUERY_MOD.RED_CARD_ID_RE.fullmatch("DE-999"))
        self.assertIsNone(QUERY_MOD.RED_CARD_ID_RE.fullmatch("DE-0"))
        self.assertIsNone(QUERY_MOD.RED_CARD_ID_RE.fullmatch("DE-1"))
        self.assertIsNone(QUERY_MOD.RED_CARD_ID_RE.fullmatch("DE-00"))
        self.assertIsNone(QUERY_MOD.RED_CARD_ID_RE.fullmatch("DE-048"))
        self.assertIsNone(QUERY_MOD.RED_CARD_ID_RE.fullmatch("DE-0100"))
        self.assertNotIn("DE-048", ids)

        all_red = _run_json(["--red-cards", "--limit", "200"])
        self.assertEqual(all_red["atlas_total_matched"], expected_all_red)

        for de_id in expected_numbered_ids[-7:]:
            with self.subTest(de_id=de_id):
                rc_de, out_de, err_de = _run_cli([de_id, "--limit", "1"])
                self.assertEqual(rc_de, 0, err_de)
                self.assertIn(de_id, out_de)
                self.assertNotIn("No matches found.", out_de)
                de_json = _run_json([de_id, "--limit", "1"])
                self.assertGreaterEqual(de_json["atlas_total_matched"], 1)
                self.assertEqual(de_json["items"][0]["id"], de_id)
                refs_de = _run_json(["--refs", de_id, "--limit", "5"])
                self.assertEqual(refs_de["atlas_cards"][0]["id"], de_id)
                self.assertGreaterEqual(len(refs_de["registry"]), 1)

        rc06, out06, _ = _run_cli(["DE-06", "--limit", "1"])
        self.assertEqual(rc06, 0)
        self.assertIn("[RESOLVED by R1/L1: formal/Dao/Alignment/Theory/BrakeReview.lean]", out06)

        rc28, out28, _ = _run_cli(["DE-28", "--limit", "1"])
        self.assertEqual(rc28, 0)
        self.assertIn("[NARROWED: 458→434→368]", out28)

        rc01, out01, _ = _run_cli(["DE-01", "--limit", "1"])
        self.assertEqual(rc01, 0)
        self.assertIn("[STANDING]", out01)

        # Verify query searches log[] and surfaces correction/counterevidence even behind later folds
        q11 = _run_json(["--red-cards", "Q11-REAL-OSS-V1", "--limit", "5"])
        self.assertIn("DE-42", [it["id"] for it in q11["items"]])
        rc42, out42, _ = _run_cli(["DE-42", "--limit", "1"])
        self.assertEqual(rc42, 0)
        self.assertIn("Correction:", out42)
        self.assertIn("HC03", out42)
        self.assertIn("Original verdict (historical):", out42)
        rc26, out26, _ = _run_cli(["DE-26", "--limit", "1"])
        self.assertEqual(rc26, 0)
        self.assertIn("Counterev.:", out26)
        self.assertIn("rank-8", out26)
        self.assertIn("0.094748", out26)
        self.assertIn("rank-4", out26)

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

    def test_palatini_and_all_67_linked_cards_discoverable_in_domain(self) -> None:
        pal = _run_json(
            ["--pieces", "--grade", "A", "--domain", "physics-and-quantum", "PalatiniVariation"]
        )
        self.assertGreaterEqual(pal["atlas_total_matched"], 1)
        pal_ids = [it["id"] for it in pal["items"]]
        self.assertIn("lean-pre-palatini-and-lorentzian-radar", pal_ids)

        atlas = json.loads((HISTORY_DIR / "archaeology" / "data" / "atlas.json").read_text(encoding="utf-8"))
        linked = [
            it
            for it in atlas["items"]
            if str(it.get("history_path") or "").startswith("history/pieces/")
        ]
        self.assertEqual(len(linked), 71)

        by_dir_domain: dict[str, set[str]] = {}
        for it in linked:
            dir_dom = str(it["history_path"]).split("/")[2]
            by_dir_domain.setdefault(dir_dom, set()).add(str(it["id"]))

        for dir_dom, expected_ids in sorted(by_dir_domain.items()):
            with self.subTest(dir_domain=dir_dom):
                res = _run_json(["--pieces", "--domain", dir_dom, "--limit", "200"])
                found_ids = {str(it["id"]) for it in res["items"]}
                missing = sorted(expected_ids - found_ids)
                self.assertEqual(missing, [], f"Linked cards missing from --domain {dir_dom}: {missing}")

    def test_bare_all_json_populates_piece_files(self) -> None:
        atlas_data = json.loads(
            (HISTORY_DIR / "archaeology" / "data" / "atlas.json").read_text(encoding="utf-8")
        )
        res = _run_json(["--all", "--limit", "10"])
        self.assertEqual(res["atlas_total_matched"], len(atlas_data["items"]))
        self.assertEqual(res["piece_files_total_matched"], 642)
        self.assertEqual(len(res["piece_files"]), 10)
        self.assertGreater(res["exploration_files_total_matched"], 0)
        self.assertGreater(res["branch_files_total_matched"], 0)
        self.assertGreater(res["salvage_total_matched"], 0)
        self.assertIn("diff overlays relative to each branch's merge-base", res["branch_overlay_note"])
        self.assertIn("137138470c", res["branch_provenance_warnings"])

    def test_refs_strips_lean_comments_and_resolves_qualified_names(self) -> None:
        at_refs = _run_json(["--refs", "at", "--limit", "5"])
        self.assertEqual(
            at_refs["lean_declarations"],
            [],
            f"Unexpected Lean declaration(s) from comments for 'at': {at_refs['lean_declarations']}",
        )

        # Nested block comments and line comments are stripped while preserving line numbers
        sample = (
            "/- outer /- nested\n"
            "lemma bogus1 : True := trivial\n"
            "-/ still comment\n"
            "theorem bogus2 : True := trivial -/\n"
            "-- lemma bogus3 : True := trivial\n"
            "theorem realDecl : True := trivial\n"
        )
        stripped = QUERY_MOD._strip_lean_comments_preserve_lines(sample)
        lines = stripped.splitlines()
        self.assertEqual(len(lines), 6)
        self.assertNotIn("bogus1", stripped)
        self.assertNotIn("bogus2", stripped)
        self.assertNotIn("bogus3", stripped)
        self.assertIn("theorem realDecl", lines[5])

        fq = _run_json(["--refs", "Dao.Core.Kernel.FiniteLog.splitPassesBad", "--limit", "5"])
        decls = fq["lean_declarations"]
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0]["path"], "formal/Dao/Core/Kernel/FiniteLog.lean")
        # Follow the declaration when imports move. Check the actual source
        # independently of the query's comment stripper and namespace parser.
        source = (REPO_ROOT / decls[0]["path"]).read_text(encoding="utf-8").splitlines()
        line = decls[0]["line"]
        self.assertGreaterEqual(line, 1)
        self.assertLessEqual(line, len(source))
        self.assertRegex(source[line - 1], r"^\s*theorem\s+splitPassesBad\b")
        self.assertEqual(decls[0]["kind"], "theorem")
        self.assertEqual(decls[0]["name"], "splitPassesBad")
        self.assertEqual(decls[0]["full_name"], "Dao.Core.Kernel.FiniteLog.splitPassesBad")

    def test_refs_normalizes_case_and_hyphen_aliases(self) -> None:
        upper = _run_json(["--refs", "DE-06", "--limit", "5"])
        lower = _run_json(["--refs", "de-06", "--limit", "5"])
        self.assertEqual(lower["registry"], upper["registry"])
        self.assertEqual(lower["atlas_cards"], upper["atlas_cards"])
        self.assertEqual(lower["backlinks"], upper["backlinks"])
        self.assertGreaterEqual(len(lower["registry"]), 1)

        meos_hyphen = _run_json(["--refs", "meos-1", "--limit", "5"])
        meos_canon = _run_json(["--refs", "MEOS1", "--limit", "5"])
        self.assertEqual(meos_hyphen["registry"], meos_canon["registry"])
        self.assertEqual(meos_hyphen["backlinks"], meos_canon["backlinks"])
        self.assertEqual(len(meos_hyphen["registry"]), 1)
        self.assertEqual(
            meos_hyphen["registry"][0]["home"],
            "history/branches/meos1-multi-eig-eos-tube-20261210/experiments/multi-eig-eos-tube-lab/RESULTS.md",
        )

    def test_branches_json_preserves_overlay_note_and_provenance_warning(self) -> None:
        by_blob = _run_json(["--branches", "b0bffdd7c658", "--limit", "5"])
        self.assertGreaterEqual(by_blob["branch_files_total_matched"], 1)
        self.assertIn("diff overlays relative to each branch's merge-base", by_blob["branch_overlay_note"])
        self.assertIn("137138470c", by_blob["branch_provenance_warnings"])
        warn_text = by_blob["branch_provenance_warnings"]["137138470c"]
        self.assertIn("Local recovery only", warn_text)
        self.assertIn("unreviewed working files", warn_text)
        self.assertIn("do not publish", warn_text)
        first = by_blob["branch_files"][0]
        self.assertIn("diff overlays relative to each branch's merge-base", first["overlay_note"])
        self.assertIn("Local recovery only", first["provenance_warning"])

    def test_malformed_keys_registry_raises_value_error(self) -> None:
        bad_cases = (
            {"keys": ["not-a-table"]},
            {"keys": [{"name": "x", "pattern": "^X$"}]},
            {"keys": [{"name": "x", "pattern": "[unclosed", "home": "docs/LOOP.md"}]},
            {"keys": [{"name": "x", "pattern": "^X$", "home": "docs/DOES_NOT_EXIST_999.md"}]},
        )
        for bad_reg in bad_cases:
            with self.subTest(bad_reg=bad_reg):
                with self.assertRaises(ValueError):
                    QUERY_MOD._registry_matches("X", bad_reg)

    def test_a_statement_finds_the_earlier_theorem(self) -> None:
        # OneOperator was written after a search of the present library alone. The old one had this.
        found = _run_json(
            [
                "Where someone sees only a reading, the largest set of states from which one "
                "action can always be chosen that keeps the guard"
            ]
        )["text_hits"]
        self.assertIn(
            "formal/Dao/Core/Kernel/OneOperator.lean", [hit["path"] for hit in found["present"]]
        )
        for hit in found["present"]:
            line = (REPO_ROOT / hit["path"]).read_text(encoding="utf-8").split("\n")[hit["line"] - 1]
            self.assertIn(hit["declaration"], line)
        if any("archive commit" in source for source in found["not_read"]):
            self.skipTest(f"this clone cannot read: {found['not_read']}")
        earlier = [hit["path"].rsplit("/", 1)[-1] for hit in found["earlier"]]
        self.assertIn("ObservedControl.lean", earlier)
        told = [hit["path"].rsplit("/", 1)[-1] for hit in found["earlier_in_words"]]
        self.assertIn("control-kernel-and-policy-certificate.md", told)

    def test_the_declaration_shown_is_the_one_whose_words_match(self) -> None:
        # The short declaration above the right one used to be credited with the right one's words.
        path = "formal/Dao/Core/WenSemantics/GradableScaleDrift.lean"
        text = (REPO_ROOT / path).read_text(encoding="utf-8")
        weights = {term: 1 for term in QUERY_MOD._text_terms("Strictly above the upper threshold, BandAbove")}
        self.assertEqual(QUERY_MOD._nearest_declaration(text, weights)[1], "BandAbove")
        # A heading between two declarations belongs to neither, and a file may match in none.
        text = "theorem first : True := trivial\n/-! # Grounded -/\n/-- Late. -/\ntheorem second : True := trivial\n"
        self.assertEqual(QUERY_MOD._nearest_declaration(text, {"grounded": 1}), (0, ""))
        self.assertEqual(QUERY_MOD._nearest_declaration(text, {"late": 1}), (4, "second"))
        self.assertIsNone(QUERY_MOD._nearest_declaration("import Dao.Core\n", {"core": 1}))

    def test_every_tracked_lean_file_is_read_or_named_as_unread(self) -> None:
        # Folders were twice left out in silence while the output spoke of the whole history.
        listed = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "-c", "core.fsmonitor=false", "ls-files", "*.lean"],
            capture_output=True, text=True, check=True,
        ).stdout.split("\n")
        known = (
            *QUERY_MOD.PRESENT_LEAN_ROOTS, *QUERY_MOD.EARLIER_LEAN_ROOTS, *QUERY_MOD.UNREAD_LEAN_ROOTS
        )
        left_out = [
            path for path in listed
            if path and not path.startswith(tuple(f"{root}/" for root in known)) and path != "formal/Dao.lean"
        ]
        self.assertEqual(left_out, [])

    def test_text_search_runs_for_sentences_and_not_for_names_or_filters(self) -> None:
        self.assertIsNone(_run_json(["UmegakiDPI"])["text_hits"])
        self.assertIsNotNone(_run_json(["UmegakiDPI", "--text"])["text_hits"])
        self.assertIsNone(_run_json(["free energy", "--grade", "A"])["text_hits"])
        filtered = _run_cli(["zxqv zxqw", "--pieces"])[1]
        self.assertIn("because of the filter", filtered)
        self.assertNotIn("One word is looked for", filtered)
        self.assertIn("because of the filter", _run_cli(["free energy", "--grade", "A"])[1])
        self.assertIn("add --text and drop the filter", _run_cli(["zxqv", "--pieces"])[1])

    def test_text_search_says_what_it_did_not_do(self) -> None:
        self.assertIsNone(QUERY_MOD._read_archive("no/such/folder", ".lean"))
        shown = _run_cli(["free energy", "--limit", "0"])[1]
        self.assertIn("at most 0 shown", shown)
        self.assertNotIn("shares a word", shown)
        self.assertIn("NOTHING WAS COMPARED", _run_cli(["\u2200 x, P x \u2192 Q x"])[1])
        long_query = " ".join(f"word{chr(97 + i // 26)}{chr(97 + i % 26)}k" for i in range(60))
        self.assertIn("Looked for, the first 40 of 60:", _run_cli([long_query])[1])
        kept = QUERY_MOD.ARCHIVE_COMMIT
        try:
            QUERY_MOD.ARCHIVE_COMMIT = "0" * 40
            found = QUERY_MOD._search_text("free energy", 3)
        finally:
            QUERY_MOD.ARCHIVE_COMMIT = kept
        text = "\n".join(QUERY_MOD._format_text_hits(found))
        self.assertEqual(text.count("in the archive commit"), 2)
        self.assertIn("NOT READ: refs/salvage", text)
        # Modules the old library retired are earlier versions, not drafts.
        self.assertIsNone(QUERY_MOD.OLD_WORKING_COPIES_RE.search("lean/history/becoming/Becoming/CensusWebs.lean"))
        self.assertIn("does not show that a result is new", text)
        self.assertTrue(found["present"])

    def test_singular_and_plural_share_a_stem(self) -> None:
        terms = QUERY_MOD._text_terms
        self.assertEqual(terms("optimal policies"), terms("optimal policy"))
        self.assertEqual(terms("strategies"), terms("strategy"))
        self.assertEqual(terms("rules maps duties"), terms("rule map duty"))
        self.assertEqual(terms("string series class basis"), ["string", "series", "class", "basis"])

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

    def test_salvage_index_1599_and_object_deduplication(self) -> None:
        raw = json.loads((HISTORY_DIR / "SALVAGE-INDEX.json").read_text(encoding="utf-8"))
        summary = raw["summary"]
        refs = raw["refs"]
        self.assertEqual(len(refs), 1599)
        self.assertEqual(summary["total_refs"], 1599)
        all_objs = {str(r["object"]) for r in refs}
        unique_refs = [r for r in refs if r["reachability"] == "unique"]
        unique_objs = {str(r["object"]) for r in unique_refs}
        self.assertEqual(summary["distinct_objects"], len(all_objs))
        self.assertEqual(summary["unique_only_refs"], len(unique_refs))
        self.assertEqual(summary["unique_only_objects"], len(unique_objs))
        self.assertEqual(summary["in_main_or_v1_refs"] + summary["unique_only_refs"], 1599)
        self.assertEqual(summary["duplicate_object_refs"] + summary["distinct_objects"], 1599)

        bc = _run_json(["--salvage", "branch-cleanup-20261222", "--limit", "5"])
        self.assertEqual(bc["salvage_total_matched"], 191)
        fq = _run_json(["--salvage", "formal-pre-retracted-quarantine-20261223", "--limit", "5"])
        self.assertEqual(fq["salvage_total_matched"], 1)

    def test_dynamics_quickref_keywords_and_readonly_dynamics_flag(self) -> None:
        quickref_terms = (
            "dissipation",
            "becoming",
            "capture",
            "lock",
            "mutual",
            "cycle",
            "blanket",
            "closure",
            "renewal",
        )
        for term in quickref_terms:
            with self.subTest(term=term):
                res = _run_json([term, "--limit", "3"])
                self.assertGreater(
                    res["atlas_total_matched"],
                    0,
                    f"Quickref keyword {term!r} must match at least one atlas card",
                )

        dyn_json = _run_json(["--dynamics", "mutual", "--limit", "30"])
        self.assertGreater(dyn_json["dynamics_total_matched"], 0)
        cards = dyn_json["dynamics_cards"]
        self.assertGreater(len(cards), 0)
        required_keys = {"id", "name", "family", "mechanism", "declarations", "base"}
        self.assertTrue(required_keys.issubset(set(cards[0].keys())))
        self.assertIn("E", {c["family"] for c in cards})

        rc_h, out_h, err_h = _run_cli(["--dynamics", "mutual", "--limit", "3"])
        self.assertEqual(rc_h, 0, err_h)
        self.assertIn("Dynamics atlas (", out_h)
        self.assertNotIn("No matches found.", out_h)

        # graceful fallback when ref is missing
        self.assertEqual(
            QUERY_MOD._load_dynamics_entries("refs/nonexistent-ref-99999:missing.json"),
            [],
        )

    def test_build_atlas_rejects_padded_archetype_and_float_summary(self) -> None:
        import tempfile

        spec = importlib.util.spec_from_file_location("build_atlas_under_test", BUILD_ATLAS_PATH)
        if spec is None or spec.loader is None:
            raise RuntimeError(f"Unable to load {BUILD_ATLAS_PATH}")
        ba_mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(ba_mod)

        with tempfile.TemporaryDirectory() as td:
            fake_root = Path(td)
            atlas_dir = fake_root / "history" / "archaeology"
            data_dir = atlas_dir / "data"
            data_dir.mkdir(parents=True)
            (data_dir / "epochs.json").write_text(json.dumps({"section": "epochs", "items": []}), encoding="utf-8")
            bad_item_json = json.dumps(
                {
                    "id": "DE-01",
                    "title": "Sample",
                    "era": "E6",
                    "date": "2026-12-09",
                    "domain": "alignment",
                    "kind": "dead-end",
                    "grade": "D",
                    "action": "freeze_retire",
                    "location": "HEAD:docs/RED-LINES.zh.md",
                    "metrics": "m",
                    "what_it_did": "w",
                    "value_verdict": "v",
                    "lenses": ["truth"],
                    "evidence": ["HEAD:docs/RED-LINES.zh.md"],
                    "status": "standing",
                    "status_as_of": "218a66b2d4",
                    "archetype": " baked_in_premises_and_vacuity ",
                }
            )
            for sec, fname in ba_mod.ASSET_SOURCES:
                if sec == "dead_ends":
                    (data_dir / fname).write_text(
                        '{"section": "dead_ends", '
                        '"summary": {"by_archetype": {"baked_in_premises_and_vacuity": 1.0}}, '
                        f'"items": [{bad_item_json}]}}',
                        encoding="utf-8",
                    )
                else:
                    (data_dir / fname).write_text(json.dumps({"section": sec, "items": []}), encoding="utf-8")
            rep = ba_mod.build_atlas(atlas_dir, fake_root, write_outputs=False)
            self.assertFalse(rep["ok"])
            joined = "\n".join(rep["errors"])
            self.assertIn("invalid archetype ' baked_in_premises_and_vacuity '", joined)
            self.assertIn("strict non-negative ints (no bool/float)", joined)


if __name__ == "__main__":
    unittest.main()
