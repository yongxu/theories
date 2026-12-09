"""Offline self-contained tests for SM1 (`experiments/situation-mirror-adversarial/`)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import unittest

HERE = Path(__file__).resolve().parent


def _find_repo_root() -> Path:
    for parent in [HERE, *HERE.parents]:
        if (
            (parent / "wen" / "spec" / "wenli_sitop_golden_v1.json").is_file()
            or (parent / "wen" / "wen" / "spec" / "wenli_sitop_golden_v1.json").is_file()
        ):
            return parent
    raise FileNotFoundError("Cannot locate repo root")


def _resolve_first(repo_root: Path, rels: tuple[str, ...]) -> Path | None:
    for rel in rels:
        p = repo_root / rel
        if p.exists():
            return p
    return None


def _contains_float(obj: object) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_contains_float(v) for v in obj.values())
    if isinstance(obj, list):
        return any(_contains_float(v) for v in obj)
    return False


class SM1AcceptanceTests(unittest.TestCase):
    def test_freeze_hashes_match_on_disk(self) -> None:
        freeze = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(freeze["trial_id"], "SM1")
        self.assertEqual(freeze["target_bucket"], "mirror")
        self.assertEqual(freeze["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for rel, exp in freeze["file_hashes"].items():
            actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, exp, f"Hash mismatch for {rel}")

    def test_corpus_structure_zero_floats_and_disjoint_from_golden(self) -> None:
        corpus = json.loads((HERE / "sm1_corpus.json").read_text(encoding="utf-8"))
        self.assertEqual(corpus["schema"], "wenli-sitop-golden-v1")
        self.assertFalse(_contains_float(corpus), "sm1_corpus.json must contain zero floats")
        self.assertEqual(len(corpus["vectors"]), 36)

        repo_root = _find_repo_root()
        golden_path = _resolve_first(repo_root, ("spec/wenli_sitop_golden_v1.json", "wen/spec/wenli_sitop_golden_v1.json"))
        assert golden_path is not None
        golden = json.loads(golden_path.read_text(encoding="utf-8"))
        golden_ids = {v["id"] for v in golden["vectors"]}
        golden_prose = {v.get("left_prose", "") for v in golden["vectors"]} | {v.get("right_prose", "") for v in golden["vectors"]}
        for v in corpus["vectors"]:
            self.assertNotIn(v["id"], golden_ids)
            self.assertNotIn(v["left_prose"], golden_prose)
            self.assertNotIn(v["right_prose"], golden_prose)
            self.assertLessEqual(len(v["left_graph"]["carriers"]), 7)
            self.assertLessEqual(len(v["right_graph"]["carriers"]), 6)

    def test_report_results_md_and_tests_entry_verbatim_parity(self) -> None:
        report = json.loads((HERE / "results" / "sm1_report.json").read_text(encoding="utf-8"))
        ledger = json.loads((HERE / "results" / "daoli_trajectory_ledger.json").read_text(encoding="utf-8"))
        entry = json.loads((HERE / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        results_md = (HERE / "RESULTS.md").read_text(encoding="utf-8")

        self.assertEqual(report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(report["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", results_md)
        self.assertIn("PARAM_INDEP_UNDECIDABLE", results_md)
        self.assertEqual(entry["target_bucket"], "mirror")
        for gname, gdata in report["gates"].items():
            self.assertEqual(entry["gates"][gname], gdata["verdict"])
            self.assertIn(f"| `{gname}` |", results_md)
            self.assertIn(f"**{gdata['verdict']}**", results_md)

    def test_all_files_within_500kb_limit(self) -> None:
        for p in HERE.rglob("*"):
            if p.is_file() and "__pycache__" not in p.parts:
                self.assertLessEqual(p.stat().st_size, 500_000, f"File exceeds 500KB: {p}")

    def test_live_sitop_cli_parity_when_available_on_repo(self) -> None:
        repo_root = _find_repo_root()
        cli_path = _resolve_first(repo_root, ("daoli-wasm/scripts/sitop_cli.mjs", "wen/scripts/sitop_cli.mjs"))
        laws_path = _resolve_first(repo_root, ("spec/parent_laws_v1.json", "wen/spec/parent_laws_v1.json"))
        node_bin = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
        node_cmd = str(node_bin) if node_bin.is_file() else (shutil.which("node") or "")
        if not cli_path or not laws_path or not node_cmd:
            return
        report = json.loads((HERE / "results" / "sm1_report.json").read_text(encoding="utf-8"))
        proc = subprocess.run(
            [
                node_cmd,
                "--no-maglev",
                str(cli_path),
                "demo",
                "--golden",
                str(HERE / "sm1_corpus.json"),
                "--parent-laws",
                str(laws_path),
                "--engine",
                "wen-sitop",
                "--json",
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertTrue(proc.stdout.strip(), proc.stderr)
        live = json.loads(proc.stdout)
        self.assertTrue(live["ok"])
        self.assertTrue(live["wen_sitop_loaded"])
        self.assertEqual(live["passed"], 36)
        self.assertEqual(live["total"], 36)

        live_by_id = {r["id"]: r for r in live["rows"]}
        corpus = json.loads((HERE / "sm1_corpus.json").read_text(encoding="utf-8"))
        by_id = {v["id"]: v for v in corpus["vectors"]}
        self.assertEqual(len(live_by_id), len(report["rows"]))

        # Non-regression + core security invariants on production wen-sitop.wasm:
        for rr in report["rows"]:
            lr = live_by_id[rr["id"]]
            vec = by_id[rr["id"]]
            if not vec["trap_group"].startswith(("badge_", "positive_")):
                self.assertNotEqual(lr["verdict"], "OPERATOR_ISOMORPHIC", f"False iso on {rr['id']}")
            if vec.get("must_not_claim_s1"):
                self.assertNotEqual(lr["trust_badge"], "VERIFIED_S1_DUAL_KERNEL", f"Badge inflation on {rr['id']}")
            if rr["ok"]:
                self.assertTrue(lr["ok"], f"Regression on previously passing SM1 pair {rr['id']}: {lr}")

        # Optional `--engine diff` parity check when daoli_cgg_wasm.wasm is built with `--features diff-ref`:
        proc_diff = subprocess.run(
            [
                node_cmd,
                "--no-maglev",
                str(cli_path),
                "demo",
                "--golden",
                str(HERE / "sm1_corpus.json"),
                "--parent-laws",
                str(laws_path),
                "--engine",
                "diff",
                "--json",
            ],
            capture_output=True,
            text=True,
        )
        if proc_diff.returncode == 0 and proc_diff.stdout.strip():
            diff_live = json.loads(proc_diff.stdout)
            self.assertTrue(diff_live["ok"])
            self.assertTrue(all(r["parity_ok"] for r in diff_live["rows"]))
        elif "diff-ref" not in proc_diff.stderr:
            self.fail(f"Unexpected sitop_cli --engine diff failure: {proc_diff.stderr}")


if __name__ == "__main__":
    unittest.main()
