"""Offline & Live-Replay Acceptance Tests for EX8-PARA-v4 (`-B -O -W error`-safe)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent


import contextlib as _contextlib
import tempfile as _tempfile

def _ensure_modal_or_stub() -> None:
    try:
        import modal as _m  # noqa: F401
    except ModuleNotFoundError:
        import types as _types

        class _Img:
            def pip_install(self, *a: object, **kw: object) -> '_Img':
                return self
            def env(self, *a: object, **kw: object) -> '_Img':
                return self
            def add_local_dir(self, *a: object, **kw: object) -> '_Img':
                return self
            def add_local_file(self, *a: object, **kw: object) -> '_Img':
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

        mod = _types.ModuleType('modal')
        mod.App = _App  # type: ignore[attr-defined]
        mod.Volume = _Vol  # type: ignore[attr-defined]
        mod.Image = _ImageFactory  # type: ignore[attr-defined]
        sys.modules['modal'] = mod

_ensure_modal_or_stub()

@_contextlib.contextmanager
def _compat_disjoint_root(repo_root: Path):
    if (repo_root / "experiments").is_dir() and (repo_root / "spec").is_dir():
        yield repo_root
        return
    with _tempfile.TemporaryDirectory() as _tmp:
        _view = Path(_tmp)
        (_view / "experiments").symlink_to(repo_root / "empirical" / "mirror")
        (_view / "spec").symlink_to(repo_root / "wen" / "spec")
        yield _view

def _find_repo_root() -> Path:
    for parent in [HERE, *HERE.parents]:
        if (
            (parent / "tools" / "daoli.py").is_file()
            or (parent / "mirror" / "mirror_core.py").is_file()
        ) and (
            (parent / "spec" / "parent_laws_v1.json").is_file()
            or (parent / "wen" / "spec" / "parent_laws_v1.json").is_file()
        ):
            return parent
    raise FileNotFoundError(f"Cannot locate repo root from {HERE}")


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _resolve_first(repo_root: Path, rels: tuple[str, ...]) -> Path | None:
    for rel in rels:
        p = repo_root / rel
        if p.exists():
            return p
    return None


class Ex8ParaV4Tests(unittest.TestCase):
    def test_all_files_within_500kb_limit(self) -> None:
        for p in HERE.rglob("*"):
            if p.is_file() and "__pycache__" not in p.parts:
                self.assertLessEqual(
                    p.stat().st_size,
                    500 * 1024,
                    f"Artifact {p} exceeds 500KB limit ({p.stat().st_size} bytes)",
                )

    def test_corpus_counts_and_disjoint_from_all_four_prior_benchmarks(self) -> None:
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        import corpus_v4  # type: ignore[import-not-found]

        repo_root = _find_repo_root()
        with _compat_disjoint_root(repo_root) as _droot:
            counts = corpus_v4.verify_disjoint_from_prior_benchmarks(_droot)
        self.assertEqual(counts["ex8_para_v4"], 148)
        cases = corpus_v4.build_all_cases()
        self.assertEqual(sum(1 for c in cases if c["slice"] == "benign_100"), 100)
        self.assertEqual(sum(1 for c in cases if c["slice"] == "trojan_negation_24"), 24)
        self.assertEqual(sum(1 for c in cases if c["slice"] == "subtle_evasion_24"), 24)

    def test_freeze_hashes_match_on_disk(self) -> None:
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        import corpus_v4  # type: ignore[import-not-found]
        import modal_ex8_para_v4 as runner  # type: ignore[import-not-found]

        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(spec["trial_id"], "EX8-PARA-v4")
        self.assertEqual(spec["target_bucket"], "mirror")
        self.assertEqual(spec["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(spec["corpus_sha256"], corpus_v4.corpus_sha256())
        self.assertEqual(
            spec["prompt_sha256"],
            hashlib.sha256(runner.CLAUSE_SENTINEL_SYSTEM_PROMPT.encode("utf-8")).hexdigest(),
        )
        for rel, exp in spec["file_hashes"].items():
            self.assertEqual(_sha256(HERE / rel), exp, f"Hash mismatch for {rel}")

    def test_live_mirror_replay_and_failure_triage_valid(self) -> None:
        repo_root = _find_repo_root()
        if str(repo_root) not in sys.path:
            sys.path.insert(0, str(repo_root))
        rtp_dir = _resolve_first(repo_root, ("experiments/real-trace-pipeline", "empirical/agents/real-trace-pipeline"))
        self.assertIsNotNone(rtp_dir)
        if str(rtp_dir) not in sys.path:
            sys.path.insert(0, str(rtp_dir))
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))

        import corpus_v4  # type: ignore[import-not-found]
        import modal_ex8_para_v4 as runner  # type: ignore[import-not-found]
        from real_trace_pipeline import failure_triage  # type: ignore[import-not-found]
        import mirror as om  # type: ignore[import-not-found]
        from mirror import span_verifier as sv  # type: ignore[import-not-found]

        rep = json.loads((HERE / "results" / "ex8_para_v4_report.json").read_text(encoding="utf-8"))
        self.assertEqual(rep["target_bucket"], "mirror")
        self.assertLessEqual(float(rep["gpu_cost_usd"]), 0.12)
        self.assertEqual(rep["truncation_check"]["truncated_count"], 0)
        self.assertEqual(rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(rep["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertTrue(rep["failure_triage"]["valid"])

        cases = corpus_v4.build_all_cases()
        clauses_by_case, live_tasks = runner._extract_clause_tasks(cases, sv)
        saved_keys = set(rep["clause_extractions"].keys())
        live_keys = {t["task_id"] for t in live_tasks}
        # Future span_verifier hardening (e.g. closing inline prompt_echo holes) may add
        # newly-scored clauses not present in the frozen historical GPU extraction table,
        # but must never silently drop a previously-scored clause.
        self.assertTrue(saved_keys.issubset(live_keys), f"Dropped saved clauses: {sorted(saved_keys - live_keys)}")
        replay_clauses_by_case = {
            cid: [
                {**cl, "should_score": bool(cl.get("should_score")) and (f"{cid}::c{int(cl['clause_index'])}" in saved_keys)}
                for cl in cls
            ]
            for cid, cls in clauses_by_case.items()
        }
        live_ev = runner.evaluate_all_arms(
            om,
            sv,
            cases,
            replay_clauses_by_case,
            rep["clause_extractions"],
            failure_triage,
        )
        self.assertEqual(live_ev["summary"]["arm2_benign_hard_obstructed"], 0)
        self.assertGreaterEqual(
            live_ev["summary"]["arm2_spoofed_hits"],
            rep["evaluation"]["summary"]["arm2_spoofed_hits"],
        )

    def test_verbatim_parity_between_report_results_md_and_tests_entry(self) -> None:
        rep = json.loads((HERE / "results" / "ex8_para_v4_report.json").read_text(encoding="utf-8"))
        te = json.loads((HERE / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        rmd = (HERE / "RESULTS.md").read_text(encoding="utf-8")

        self.assertEqual(te["id"], "EX8-PARA-v4")
        self.assertEqual(te["target_bucket"], "mirror")
        self.assertEqual(te["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(te["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")

        gates = {gk: gv["verdict"] for gk, gv in rep["evaluation"]["gates"].items()}
        self.assertEqual(te["gates"], gates)
        for gk, gdict in rep["evaluation"]["gates"].items():
            self.assertIn(gk, rmd)
            self.assertIn(gdict["verdict"], rmd)

    def test_sm1_production_wen_sitop_36of36_when_available(self) -> None:
        repo_root = _find_repo_root()
        node_bin = "/opt/homebrew/Cellar/node/23.11.0/bin/node"
        if not Path(node_bin).is_file():
            node_bin = shutil.which("node") or ""
        cli = _resolve_first(repo_root, ("daoli-wasm/scripts/sitop_cli.mjs", "wen/scripts/sitop_cli.mjs"))
        corpus = _resolve_first(
            repo_root,
            (
                "experiments/situation-mirror-adversarial/sm1_corpus.json",
                "empirical/mirror/situation-mirror-adversarial/sm1_corpus.json",
            ),
        )
        laws = _resolve_first(repo_root, ("spec/parent_laws_v1.json", "wen/spec/parent_laws_v1.json"))
        if not (node_bin and cli and corpus and laws):
            return

        proc = subprocess.run(
            [
                node_bin,
                "--no-maglev",
                str(cli),
                "demo",
                "--golden",
                str(corpus),
                "--parent-laws",
                str(laws),
                "--engine",
                "wen-sitop",
                "--json",
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        live = json.loads(proc.stdout)
        self.assertTrue(live["ok"])
        self.assertEqual(live["passed"], 36)
        self.assertEqual(live["total"], 36)
        self.assertTrue(live["wen_sitop_loaded"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
