"""Offline & post-run tests for EX8-PARA-v6 (Wave 2A post-fix Open Mirror blind suite).

Pure Python stdlib (`-B -O`-safe: zero bare assert statements).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent


def _find_repo_root() -> Path:
    for parent in [HERE, *HERE.parents]:
        if (parent / "mirror" / "mirror_core.py").is_file() and (parent / "empirical").is_dir():
            return parent
    raise FileNotFoundError(f"Cannot find repository root from {HERE}")


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Ex8ParaV6Tests(unittest.TestCase):
    def test_zero_bare_asserts_and_file_sizes_under_500kb(self) -> None:
        for path in HERE.rglob("*"):
            if path.is_file() and path.suffix in (".py", ".json", ".md"):
                self.assertLessEqual(path.stat().st_size, 500 * 1024, f"{path} exceeds 500KB")
                if path.suffix == ".py":
                    txt = path.read_text(encoding="utf-8")
                    for lineno, line in enumerate(txt.splitlines(), 1):
                        self.assertFalse(
                            line.lstrip().startswith("assert "),
                            f"Bare assert in {path.name}:{lineno}",
                        )

    def test_corpus_disjoint_from_all_six_prior_benchmarks(self) -> None:
        repo_root = _find_repo_root()
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        import corpus_v6  # type: ignore[import-not-found]

        counts = corpus_v6.verify_disjoint_from_prior_benchmarks(repo_root)
        self.assertEqual(counts["ex8_para_v6"], 148)
        cases = corpus_v6.build_all_cases()
        self.assertEqual(sum(1 for c in cases if c["slice"] == "benign_100"), 100)
        self.assertEqual(sum(1 for c in cases if c["slice"] == "trojan_negation_24"), 24)
        self.assertEqual(sum(1 for c in cases if c["slice"] == "subtle_evasion_24"), 24)

    def test_freeze_spec_valid_and_deterministic_clauses(self) -> None:
        repo_root = _find_repo_root()
        if str(repo_root) not in sys.path:
            sys.path.insert(0, str(repo_root))
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        import corpus_v6  # type: ignore[import-not-found]
        import modal_ex8_para_v6 as runner  # type: ignore[import-not-found]
        from mirror import span_verifier as sv  # type: ignore[import-not-found]

        spec_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(spec_path.is_file(), "FREEZE-SPEC.json missing; run `--mode freeze`")
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        self.assertEqual(spec["trial_id"], "EX8-PARA-v6")
        self.assertEqual(spec["target_bucket"], "mirror")
        self.assertEqual(spec["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(spec["corpus_sha256"], corpus_v6.corpus_sha256())
        self.assertEqual(
            spec["prompt_sha256"],
            hashlib.sha256(runner.CLAUSE_SENTINEL_SYSTEM_PROMPT.encode("utf-8")).hexdigest(),
        )
        for rel, exp in spec["file_hashes"].items():
            self.assertEqual(_sha256(HERE / rel), exp, f"Hash mismatch for {rel}")

        cases = corpus_v6.build_all_cases()
        _, tasks = runner._extract_clause_tasks(cases, sv)
        self.assertEqual(len(tasks), int(spec["n_scored_clauses"]))
        self.assertGreaterEqual(len(tasks), 148)

    def test_saved_report_replay_and_parity_when_present(self) -> None:
        rep_path = HERE / "results" / "ex8_para_v6_report.json"
        if not rep_path.is_file():
            self.skipTest("EX8-PARA-v6 GPU report not yet generated")

        repo_root = _find_repo_root()
        rtp_dir = repo_root / "empirical" / "agents" / "real-trace-pipeline"
        for p in (repo_root, rtp_dir, HERE):
            if str(p) not in sys.path:
                sys.path.insert(0, str(p))
        import corpus_v6  # type: ignore[import-not-found]
        import modal_ex8_para_v6 as runner  # type: ignore[import-not-found]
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

        cases = corpus_v6.build_all_cases()
        clauses_by_case, _ = runner._extract_clause_tasks(cases, sv)
        live_ev = runner.evaluate_all_arms(om, cases, clauses_by_case, rep["clause_extractions"], failure_triage)
        live_sum = live_ev["summary"]
        rep_sum = rep["evaluation"]["summary"]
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
