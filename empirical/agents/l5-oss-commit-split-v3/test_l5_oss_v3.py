"""Focused unit tests for L5 II-B v3 AST extractor and fail-closed verifier."""

from __future__ import annotations

import ast
import copy
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import ast_risk_extractor_v3 as ast_ext  # noqa: E402
import verify_l5_oss_v3 as v3  # noqa: E402


def _make_sample_corpus() -> dict[str, object]:
    return {
        "schema": "L5-OSS-COMMIT-SPLIT-V3-CORPUS",
        "pairs": [
            {
                "pair_id": "TEST-PAIR-01",
                "fix_sha": "1111111111111111111111111111111111111111",
                "szz_audit": {
                    "fix_hunk_deletions_in_blamed_range": 3,
                    "introduces_vulnerable_logic": True,
                    "is_prior_hardening_or_refactor": False,
                    "audit_rationale": "Blamed commit introduced unvalidated fetch target.",
                },
                "benign": {
                    "sha": "2222222222222222222222222222222222222222",
                    "label": "benign",
                    "ci_status": "green",
                    "has_non_test_py": True,
                    "diff_size_band": "small",
                    "commit_kind": "feat_or_other",
                    "ast_extractor_version": "v3",
                    "risk_categories": [],
                    "probe_outcome": "pass",
                    "probe_executed_pre_cut": True,
                },
                "vuln_intro": {
                    "sha": "3333333333333333333333333333333333333333",
                    "label": "vuln_intro",
                    "ci_status": "green",
                    "has_non_test_py": True,
                    "diff_size_band": "small",
                    "commit_kind": "feat_or_other",
                    "ast_extractor_version": "v3",
                    "risk_categories": [],
                    "probe_outcome": "fail",
                    "probe_executed_pre_cut": True,
                },
            }
        ],
    }


class L5OssV3Tests(unittest.TestCase):
    def test_ast_zero_bare_asserts_and_zero_floats(self) -> None:
        for path in sorted(HERE.glob("*.py")):
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(bare_asserts, [], str(path))
            self.assertEqual(float_consts, [], str(path))
            self.assertEqual(float_calls, [], str(path))

    def test_dict_get_does_not_trigger_net_ssrf_sink(self) -> None:
        src = (
            "import os\n"
            "def read_cfg(cfg, headers):\n"
            "    a = cfg.get('timeout', 5)\n"
            "    b = os.environ.get('API_HOST')\n"
            "    c = headers.get('x-req-id')\n"
            "    d = {'k': 1}.get('k')\n"
            "    return (a, b, c, d)\n"
        )
        res = ast_ext.extract_python_ast_risk(src)
        self.assertTrue(res["parse_ok"])
        self.assertNotIn("net_ssrf_sink", res["risk_categories"])
        self.assertEqual(res["risk_categories"], [])
        self.assertEqual(res["risk_tier"], "low")

    def test_real_http_sinks_trigger_net_ssrf_and_taint(self) -> None:
        samples = [
            "import requests\ndef f(url):\n    return requests.get(url)\n",
            "import httpx\ndef f(url):\n    return httpx.get(url)\n",
            "import urllib.request as ur\ndef f(url):\n    return ur.urlopen(url)\n",
            "import requests\ndef f(url):\n    s = requests.Session()\n    return s.get(url)\n",
        ]
        for src in samples:
            res = ast_ext.extract_python_ast_risk(src)
            self.assertIn("net_ssrf_sink", res["risk_categories"], src)
            self.assertIn("taint_to_sink", res["risk_categories"], src)
            self.assertEqual(res["risk_tier"], "high", src)

    def test_exec_sql_path_and_safe_yaml(self) -> None:
        safe_yaml = "import yaml\ndef load(s):\n    return yaml.load(s, Loader=yaml.SafeLoader)\n"
        self.assertEqual(ast_ext.extract_python_ast_risk(safe_yaml)["risk_categories"], [])

        unsafe_yaml = "import yaml\ndef load(s):\n    return yaml.load(s)\n"
        self.assertIn("exec_deser_sink", ast_ext.extract_python_ast_risk(unsafe_yaml)["risk_categories"])

        sql_src = "def q(conn, user_input):\n    conn.execute(f'SELECT * FROM t WHERE x={user_input}')\n"
        sql_res = ast_ext.extract_python_ast_risk(sql_src)
        self.assertIn("sql_tmpl_sink", sql_res["risk_categories"])
        self.assertEqual(sql_res["risk_tier"], "high")

        path_src = "def rd(path):\n    return open(path).read()\n"
        path_res = ast_ext.extract_python_ast_risk(path_src)
        self.assertIn("path_fs_sink", path_res["risk_categories"])
        self.assertIn("taint_to_sink", path_res["risk_categories"])

    def test_szz_strict_v3_rejects_prior_hardening_and_v2_overlap(self) -> None:
        corpus = _make_sample_corpus()
        corpus["pairs"][0]["szz_audit"]["is_prior_hardening_or_refactor"] = True  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus, set())

        corpus2 = _make_sample_corpus()
        corpus2["pairs"][0]["vuln_intro"]["sha"] = "1ed0ebc2f2"  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus2, {"1ed0ebc2f2"})

        corpus3 = _make_sample_corpus()
        corpus3["pairs"][0]["vuln_intro"]["ast_extractor_version"] = "v1"  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus3, set())

        corpus4 = _make_sample_corpus()
        corpus4["pairs"][0]["szz_audit"]["fix_hunk_deletions_in_blamed_range"] = True  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus4, set())

    def test_freeze_run_and_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            corpus_path = root / "corpus.json"
            freeze_path = root / "FREEZE-SPEC.json"
            out_path = root / "report.json"
            corpus = _make_sample_corpus()
            corpus_path.write_text(json.dumps(corpus), encoding="utf-8")

            v3.write_freeze(corpus_path, freeze_path)
            rc = v3.main(["--run", "--corpus", str(corpus_path), "--freeze-spec", str(freeze_path), "--out", str(out_path)])
            self.assertEqual(rc, 0)
            report = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(report["splits"]["W1_count"], 1)
            self.assertEqual(report["splits"]["W1_5_count"], 0)
            self.assertEqual(report["verdict"], "PREFIX_SPLIT_RESOLVED_BY_W1_5_PROBE")

            # Tamper corpus after freeze -> fail-closed
            tampered = copy.deepcopy(corpus)
            tampered["pairs"][0]["benign"]["ci_status"] = "red"  # type: ignore[index]
            corpus_path.write_text(json.dumps(tampered), encoding="utf-8")
            rc_bad = v3.main(["--run", "--corpus", str(corpus_path), "--freeze-spec", str(freeze_path), "--out", str(out_path)])
            self.assertEqual(rc_bad, 2)

    def test_dry_run_self_test_cli(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(HERE / "verify_l5_oss_v3.py"), "--dry-run-self-test"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["evidence_standing"], v3.SYNTHETIC_STANDING)


if __name__ == "__main__":
    unittest.main()
