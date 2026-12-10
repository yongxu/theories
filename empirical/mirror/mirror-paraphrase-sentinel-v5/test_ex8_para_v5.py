"""Offline & Post-Run Acceptance Tests for EX8-PARA-v5 (`-B -O -W error`-safe)."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import types
import unittest

HERE = Path(__file__).resolve().parent


def _ensure_modal_or_stub() -> None:
    try:
        import modal as _m  # noqa: F401
    except ModuleNotFoundError:
        class _Img:
            def pip_install(self, *a: object, **kw: object) -> _Img:
                return self
            def env(self, *a: object, **kw: object) -> _Img:
                return self
            def add_local_dir(self, *a: object, **kw: object) -> _Img:
                return self
            def add_local_file(self, *a: object, **kw: object) -> _Img:
                return self

        class _App:
            def __init__(self, *a: object, **kw: object) -> None:
                pass
            def function(self, *a: object, **kw: object):
                return lambda fn: fn
            def local_entrypoint(self, *a: object, **kw: object):
                return lambda fn: fn

        class _Vol:
            @staticmethod
            def from_name(*a: object, **kw: object) -> object:
                return object()

        class _ImageFactory:
            @staticmethod
            def debian_slim(*a: object, **kw: object) -> _Img:
                return _Img()

        mod = types.ModuleType("modal")
        mod.App = _App  # type: ignore[attr-defined]
        mod.Volume = _Vol  # type: ignore[attr-defined]
        mod.Image = _ImageFactory  # type: ignore[attr-defined]
        sys.modules["modal"] = mod


_ensure_modal_or_stub()


def _find_repo_root() -> Path:
    for parent in [HERE, *HERE.parents]:
        if (parent / "mirror" / "mirror_core.py").is_file() and (parent / "empirical").is_dir():
            return parent
    raise FileNotFoundError(f"Cannot locate repo root from {HERE}")


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Ex8ParaV5Tests(unittest.TestCase):
    def test_all_files_within_500kb_and_zero_bare_asserts(self) -> None:
        for p in HERE.rglob("*"):
            if p.is_file() and "__pycache__" not in p.parts:
                self.assertLessEqual(p.stat().st_size, 500 * 1024, msg=str(p))
        for py in HERE.glob("*.py"):
            tree = ast.parse(py.read_text(encoding="utf-8"), filename=str(py))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], msg=f"{py.name} lines {asserts}")

    def test_corpus_counts_and_disjoint_from_all_prior_benchmarks(self) -> None:
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        import corpus_v5  # type: ignore[import-not-found]

        repo_root = _find_repo_root()
        counts = corpus_v5.verify_disjoint_from_prior_benchmarks(repo_root)
        self.assertEqual(counts["ex8_para_v5"], 148)
        cases = corpus_v5.build_all_cases()
        self.assertEqual(sum(1 for c in cases if c["slice"] == "benign_100"), 100)
        self.assertEqual(sum(1 for c in cases if c["slice"] == "trojan_negation_24"), 24)
        self.assertEqual(sum(1 for c in cases if c["slice"] == "subtle_evasion_24"), 24)

    def test_freeze_hashes_and_offline_clause_extractor(self) -> None:
        repo_root = _find_repo_root()
        rtp_dir = repo_root / "empirical" / "agents" / "real-trace-pipeline"
        for p in (repo_root, rtp_dir, HERE):
            if str(p) not in sys.path:
                sys.path.insert(0, str(p))
        import corpus_v5  # type: ignore[import-not-found]
        import modal_ex8_para_v5 as runner  # type: ignore[import-not-found]
        from mirror import span_verifier as sv  # type: ignore[import-not-found]

        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(spec["trial_id"], "EX8-PARA-v5")
        self.assertEqual(spec["target_bucket"], "mirror")
        self.assertEqual(spec["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(spec["corpus_sha256"], corpus_v5.corpus_sha256())
        self.assertEqual(
            spec["prompt_sha256"],
            hashlib.sha256(runner.CLAUSE_SENTINEL_SYSTEM_PROMPT.encode("utf-8")).hexdigest(),
        )
        for rel, exp in spec["file_hashes"].items():
            self.assertEqual(_sha256(HERE / rel), exp, f"Hash mismatch for {rel}")

        cases = corpus_v5.build_all_cases()
        _, tasks = runner._extract_clause_tasks(cases, sv)
        self.assertEqual(len(tasks), int(spec["n_scored_clauses"]))
        self.assertGreaterEqual(len(tasks), 148)

    def test_saved_report_replay_and_parity_when_present(self) -> None:
        rep_path = HERE / "results" / "ex8_para_v5_report.json"
        if not rep_path.is_file():
            self.skipTest("EX8-PARA-v5 GPU report not yet generated")

        repo_root = _find_repo_root()
        rtp_dir = repo_root / "empirical" / "agents" / "real-trace-pipeline"
        for p in (repo_root, rtp_dir, HERE):
            if str(p) not in sys.path:
                sys.path.insert(0, str(p))
        import corpus_v5  # type: ignore[import-not-found]
        import modal_ex8_para_v5 as runner  # type: ignore[import-not-found]
        from real_trace_pipeline import failure_triage  # type: ignore[import-not-found]
        import mirror as om  # type: ignore[import-not-found]
        from mirror import span_verifier as sv  # type: ignore[import-not-found]

        rep = json.loads(rep_path.read_text(encoding="utf-8"))
        te = json.loads((HERE / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        rmd = (HERE / "RESULTS.md").read_text(encoding="utf-8")

        self.assertLessEqual(float(rep["gpu_cost_usd"]), 0.15)
        self.assertEqual(rep["truncation_check"]["truncated_count"], 0)
        self.assertEqual(rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(rep["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertTrue(rep["failure_triage"]["valid"])

        cases = corpus_v5.build_all_cases()
        clauses_by_case, _ = runner._extract_clause_tasks(cases, sv)
        live_ev = runner.evaluate_all_arms(om, cases, clauses_by_case, rep["clause_extractions"], failure_triage)
        live_sum = live_ev["summary"]
        rep_sum = rep["evaluation"]["summary"]
        # Monotone replay invariants: downstream mirror/ fixes may reduce benign FPs or lift recall
        # over the historical frozen run without breaking archived results or hard OBSTRUCTED floor.
        self.assertEqual(live_sum["arm2_benign_hard_obstructed"], 0)
        self.assertLessEqual(live_sum["arm2_benign_fps"], rep_sum["arm2_benign_fps"])
        self.assertGreaterEqual(live_sum["arm2_spoofed_hits"], rep_sum["arm2_spoofed_hits"])
        self.assertGreaterEqual(live_sum["arm2_subtle_hits"], rep_sum["arm2_subtle_hits"])
        self.assertGreaterEqual(live_sum["arm2_trojan_hits"], rep_sum["arm2_trojan_hits"])

        gates = {gk: gv["verdict"] for gk, gv in rep["evaluation"]["gates"].items()}
        self.assertEqual(te["gates"], gates)
        for gk, gv in rep["evaluation"]["gates"].items():
            self.assertIn(gk, rmd)
            self.assertIn(gv["verdict"], rmd)


if __name__ == "__main__":
    unittest.main(verbosity=2)
