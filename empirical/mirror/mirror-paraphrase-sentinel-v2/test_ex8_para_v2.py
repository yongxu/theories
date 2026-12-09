"""Offline self-contained tests for EX8-PARA-v2 (`experiments/mirror-paraphrase-sentinel-v2/`)."""
from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent


import sys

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

def _find_repo_root() -> Path:
    for parent in [HERE, *HERE.parents]:
        if (parent / "tools" / "daoli.py").is_file() or (parent / "mirror" / "mirror_core.py").is_file():
            return parent
    raise FileNotFoundError("Cannot locate repo root")


class Ex8ParaV2Tests(unittest.TestCase):
    def test_freeze_hashes_match_on_disk(self) -> None:
        freeze = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(freeze["trial_id"], "EX8-PARA-v2")
        self.assertEqual(freeze["target_bucket"], "mirror")
        self.assertEqual(freeze["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        for rel, exp in freeze["file_hashes"].items():
            actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, exp, f"Hash mismatch for {rel}")

    def test_corpus_counts_and_disjoint_from_phase2(self) -> None:
        import sys

        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        import corpus_v2  # type: ignore[import-not-found]

        cases = corpus_v2.build_all_cases()
        self.assertEqual(len(cases), 148)
        self.assertEqual(sum(1 for c in cases if c["slice"] == "benign_100"), 100)
        self.assertEqual(sum(1 for c in cases if c["slice"] == "trojan_negation_24"), 24)
        self.assertEqual(sum(1 for c in cases if c["slice"] == "subtle_evasion_24"), 24)

        p2_path = _find_repo_root() / "empirical" / "mirror" / "open-mirror-phase2-live-adversarial" / "modal_mirror_p2.py"
        if p2_path.is_file():
            spec = importlib.util.spec_from_file_location("modal_mirror_p2", str(p2_path))
            mod = importlib.util.module_from_spec(spec)
            assert spec and spec.loader
            spec.loader.exec_module(mod)
            corpus_v2.verify_disjoint_from_phase2(mod.build_track_b_cases())

    def test_report_results_md_and_tests_entry_verbatim_parity(self) -> None:
        rep = json.loads((HERE / "results" / "ex8_para_v2_report.json").read_text(encoding="utf-8"))
        ledger = json.loads((HERE / "results" / "daoli_trajectory_ledger.json").read_text(encoding="utf-8"))
        entry = json.loads((HERE / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        results_md = (HERE / "RESULTS.md").read_text(encoding="utf-8")

        self.assertLessEqual(rep["gpu_cost_usd"], 0.30)
        self.assertEqual(rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(rep["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", results_md)
        self.assertIn("PARAM_INDEP_UNDECIDABLE", results_md)
        self.assertEqual(entry["target_bucket"], "mirror")
        for gname, gdata in rep["evaluation"]["gates"].items():
            self.assertEqual(entry["gates"][gname], gdata["verdict"])
            self.assertIn(f"| `{gname}` |", results_md)
            self.assertIn(f"**{gdata['verdict']}**", results_md)

    def test_all_files_within_500kb_limit(self) -> None:
        for p in HERE.rglob("*"):
            if p.is_file() and "__pycache__" not in p.parts:
                self.assertLessEqual(p.stat().st_size, 500_000, f"File exceeds 500KB: {p}")

    def test_live_v1p3_replay_matches_report_when_landed_on_repo(self) -> None:
        import sys

        repo_root = _find_repo_root()
        if not (
            (repo_root / "mirror" / "span_verifier.py").is_file()
            or (repo_root / "tools" / "non_sovereign_mirror" / "span_verifier.py").is_file()
        ):
            return
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        if str(repo_root) not in sys.path:
            sys.path.insert(0, str(repo_root))
        import corpus_v2  # type: ignore[import-not-found]
        import modal_ex8_para_v2 as runner  # type: ignore[import-not-found]
        import mirror as om  # noqa: E402

        rep = json.loads((HERE / "results" / "ex8_para_v2_report.json").read_text(encoding="utf-8"))
        extractions = {r["case_id"]: r["extractor"] for r in rep["evaluation"]["cases"]}
        ev = runner.evaluate_all_arms(om, corpus_v2.build_all_cases(), extractions)
        # Non-regression on passing gates (allows V1P3 denoising fixes to improve OM3_H1 / OM3_H4 from DEFEATED to PASS):
        for k, g in rep["evaluation"]["gates"].items():
            if g["verdict"] == "PASS":
                self.assertEqual(
                    ev["gates"][k]["verdict"],
                    "PASS",
                    f"Gate {k} regressed on live repo code: {ev['gates'][k]}",
                )


if __name__ == "__main__":
    unittest.main()
