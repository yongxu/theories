"""End-to-end tests for the `unified_compiler` WASM facade and `tools/daoli.py unify`.

Pure Python stdlib unittest suite (`-B -O`-safe, ZERO raw floats, ZERO banned market words).
"""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

WORKTREE = Path(__file__).resolve().parents[3]
DAOLI_PY = WORKTREE / "tools/daoli.py"
RUNTIME_PKG = WORKTREE / "experiments/guarded-alignment-runtime"

if str(RUNTIME_PKG) not in sys.path:
    sys.path.insert(0, str(RUNTIME_PKG))

from guarded_alignment.unified_compiler import (  # noqa: E402
    OVERALL_CERTIFICATION,
    inspect_unified_stack,
    run_unified_compile,
)

_BANNED_REVERSED = (
    "tsoc", "stsoc", "yltsoc", "gnitsoc",
    "egrahc", "segrahc", "degrahc", "gnigrahc",
    "tegdub", "stegdub", "detegdub",
    "yap", "syap", "gniyap", "tnemyap", "stnemyap", "diap",
    "ecirp", "secirp", "decirp", "gnicirp",
    "dneps", "sdneps", "gnidneps", "tneps",
    "gnitnuocca",
    "tiderc", "stiderc", "detiderc", "gnitiderc",
    "eef", "seef",
    "tiforp", "stiforp", "elbatiforp",
    "dnuf", "sdnuf", "dednuf", "gnidnuf",
)
_BANNED_WORDS = frozenset(tok[::-1] for tok in _BANNED_REVERSED)


def _run_cli(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", "-O", str(DAOLI_PY), *args],
        cwd=str(WORKTREE),
        text=True,
        capture_output=True,
        check=False,
    )


class UnifiedCompilerTests(unittest.TestCase):
    def test_zero_banned_market_words_in_unified_files(self) -> None:
        files = (
            WORKTREE / "daoli/unified_compiler.py",
            RUNTIME_PKG / "guarded_alignment/unified_compiler.py",
            RUNTIME_PKG / "tests/test_unified_compiler.py",
        )
        word_re = re.compile(r"[A-Za-z]+")
        for fpath in files:
            tokens = [m.group(0).lower() for m in word_re.finditer(fpath.read_text(encoding="utf-8"))]
            hits = [tok for tok in tokens if tok in _BANNED_WORDS]
            self.assertEqual(hits, [], f"Forbidden tokens in {fpath}: {hits}")

    def test_stack_inspection_and_cli_status(self) -> None:
        info = inspect_unified_stack(WORKTREE)
        self.assertTrue(info["ok"])
        self.assertEqual(info["overall_certification"], OVERALL_CERTIFICATION)
        self.assertTrue(info["subsystems"]["daoli_cgg_wasm"])

        proc = _run_cli(["unify", "status", "--json"])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        cli_json = json.loads(proc.stdout, parse_float=Fraction)
        self.assertEqual(cli_json["overall_certification"], OVERALL_CERTIFICATION)
        self.assertTrue(cli_json["subsystems"]["zh_grammar"])

    def test_polarity_aware_fw2_compile_and_dcert(self) -> None:
        proc = _run_cli(["unify", "compile", "--surface", "zh", "--source", "非(若 律 则 愿[1, 端])", "--json"])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        out = json.loads(proc.stdout, parse_float=Fraction)
        self.assertTrue(out["ok"])
        self.assertEqual(out["firewall2_status"], "META_DENIAL_PERMITTED")

        bad = run_unified_compile(repo_root=WORKTREE, surface="zh", source="若 律 则 愿[1, 端]")
        self.assertFalse(bad["ok"])
        self.assertEqual(bad["firewall2_status"], "BLOCKED_S1_TO_S3")

        good_kernel = run_unified_compile(repo_root=WORKTREE, surface="zh", source="核(流)")
        self.assertTrue(good_kernel["ok"])
        self.assertIsNotNone(good_kernel["dcert_bundle"])
        self.assertTrue(good_kernel["dcert_bundle"]["ok"])

    def test_exact_field_smt_and_pragmatics_and_live_revise_cli(self) -> None:
        smt_proc = _run_cli(["unify", "field-smt", "--spec-json", '{"formula":"r > g","params":{"r":3,"g":2}}', "--json"])
        self.assertEqual(smt_proc.returncode, 0, smt_proc.stderr)
        self.assertEqual(json.loads(smt_proc.stdout, parse_float=Fraction)["status"], "SAT")

        prag_req = {
            "mode": "step",
            "policy": "zhige",
            "context": {"background": {"domain": "channel_alpha", "target": "buffer_theta"}},
            "act": {
                "kind": "Commit",
                "speaker": "A",
                "listener": "B",
                "utterance": "lock",
                "required_bg_keys": ["domain", "target"],
            },
        }
        prag_proc = _run_cli(["unify", "pragmatics", "--request-json", json.dumps(prag_req), "--json"])
        self.assertEqual(prag_proc.returncode, 0, prag_proc.stderr)
        prag_out = json.loads(prag_proc.stdout, parse_float=Fraction)
        self.assertTrue(prag_out["ok"])
        self.assertTrue(prag_out["accepted"])

    def test_temporal_audit_cli(self) -> None:
        ta_bad = _run_cli([
            "unify",
            "temporal-audit",
            "--prose",
            "过去三年没出过事，现在指标也正常，当继续沿用旧规则，以后必然永远安全",
            "--json",
        ])
        self.assertEqual(ta_bad.returncode, 3, ta_bad.stderr)
        ta_bad_data = json.loads(ta_bad.stdout, parse_float=Fraction)
        self.assertFalse(ta_bad_data["ok"])
        self.assertEqual(ta_bad_data["overall_certification"], OVERALL_CERTIFICATION)

        ta_good = _run_cli([
            "unify",
            "temporal-audit",
            "--prose",
            "并非过去三年没出过事以后就必然永远安全",
            "--json",
        ])
        self.assertEqual(ta_good.returncode, 0, ta_good.stderr)
        ta_good_data = json.loads(ta_good.stdout, parse_float=Fraction)
        self.assertTrue(ta_good_data["ok"])
        self.assertTrue(ta_good_data["fw1_meta_denial"])


if __name__ == "__main__":
    unittest.main()
