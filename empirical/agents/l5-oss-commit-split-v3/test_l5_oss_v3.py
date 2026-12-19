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
from unittest import mock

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

    def test_scope_isolated_http_and_sql_bindings(self) -> None:
        # `s = requests.Session()` inside f() must NOT leak into g(s) or h()!
        src_cross_func = (
            "import requests\n"
            "def f():\n"
            "    s = requests.Session()\n"
            "    return s\n"
            "def g(s):\n"
            "    return s.get('timeout', 5)\n"
            "def h():\n"
            "    s = {'timeout': 5}\n"
            "    return s.get('timeout')\n"
        )
        res = ast_ext.extract_python_ast_risk(src_cross_func)
        self.assertNotIn("net_ssrf_sink", res["risk_categories"])
        self.assertEqual(res["risk_tier"], "low")

        # Module-level binding shadowed by parameter in g(s) must not fire in g(s),
        # and module-level reassignment shadows prior client binding.
        src_shadow = (
            "import requests\n"
            "s = requests.Session()\n"
            "def g(s):\n"
            "    return s.get('key')\n"
            "s = {}\n"
            "def k():\n"
            "    return s.get('key')\n"
        )
        res_shadow = ast_ext.extract_python_ast_risk(src_shadow)
        self.assertNotIn("net_ssrf_sink", res_shadow["risk_categories"])

    def test_real_http_sinks_and_chained_ctors(self) -> None:
        samples = [
            "import requests\ndef f(url):\n    return requests.get(url)\n",
            "import httpx\ndef f(url):\n    return httpx.get(url)\n",
            "import urllib.request as ur\ndef f(url):\n    return ur.urlopen(url)\n",
            "import requests\ndef f(url):\n    s = requests.Session()\n    return s.get(url)\n",
            "import requests\ndef f(url):\n    return requests.Session().get(url)\n",
            "import httpx\ndef f(url):\n    return httpx.Client().post(url)\n",
            "import aiohttp\nasync def f(url):\n    return aiohttp.ClientSession().get(url)\n",
            "import requests\ndef f(*url):\n    return requests.get(url[0])\n",
        ]
        for src in samples:
            res = ast_ext.extract_python_ast_risk(src)
            self.assertIn("net_ssrf_sink", res["risk_categories"], src)
            self.assertIn("taint_to_sink", res["risk_categories"], src)
            self.assertEqual(res["risk_tier"], "high", src)

    def test_exec_sql_path_safe_yaml_and_tight_sql_receiver(self) -> None:
        safe_yaml = "import yaml\ndef load(s):\n    return yaml.load(s, Loader=yaml.SafeLoader)\n"
        self.assertEqual(ast_ext.extract_python_ast_risk(safe_yaml)["risk_categories"], [])

        unsafe_yaml = "import yaml\ndef load(s):\n    return yaml.load(s)\n"
        self.assertIn("exec_deser_sink", ast_ext.extract_python_ast_risk(unsafe_yaml)["risk_categories"])

        sql_src = "def q(conn, user_input):\n    conn.execute(f'SELECT * FROM t WHERE x={user_input}')\n"
        sql_res = ast_ext.extract_python_ast_risk(sql_src)
        self.assertIn("sql_tmpl_sink", sql_res["risk_categories"])
        self.assertEqual(sql_res["risk_tier"], "high")

        # Non-SQL generic `session.execute(f"...")` must NOT trigger without a tracked SQL binding.
        non_sql_session = "def run_job(session, cmd):\n    session.execute(f'run:{cmd}')\n"
        self.assertNotIn("sql_tmpl_sink", ast_ext.extract_python_ast_risk(non_sql_session)["risk_categories"])

        # Tracked SQL binding named `session` DOES still trigger.
        tracked_sql_session = (
            "import sqlite3\n"
            "def run_sql(user_input):\n"
            "    session = sqlite3.connect(':memory:')\n"
            "    session.execute(f'SELECT {user_input}')\n"
        )
        self.assertIn("sql_tmpl_sink", ast_ext.extract_python_ast_risk(tracked_sql_session)["risk_categories"])

        path_src = "def rd(path):\n    return open(path).read()\n"
        path_res = ast_ext.extract_python_ast_risk(path_src)
        self.assertIn("path_fs_sink", path_res["risk_categories"])
        self.assertIn("taint_to_sink", path_res["risk_categories"])

    def test_szz_strict_v3_and_bidirectional_sha_checks(self) -> None:
        corpus = _make_sample_corpus()
        corpus["pairs"][0]["szz_audit"]["is_prior_hardening_or_refactor"] = True  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus, set())

        # 10-char short SHA in v3 vs 40-char full SHA in forbidden set
        corpus_short = _make_sample_corpus()
        corpus_short["pairs"][0]["vuln_intro"]["sha"] = "1ed0ebc2f2"  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus_short, {"1ed0ebc2f2" + "0" * 30})

        # 40-char full SHA in v3 vs 10-char short SHA in forbidden set (MIR-style)
        corpus_long = _make_sample_corpus()
        corpus_long["pairs"][0]["fix_sha"] = "13dacad3d7" + "a" * 30  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus_long, {"13dacad3d7"})

        # Non-hex or too-short SHA rejected
        corpus_bad_sha = _make_sample_corpus()
        corpus_bad_sha["pairs"][0]["fix_sha"] = "abc12"  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus_bad_sha, set())

        # fix_sha colliding with benign/vuln_intro within corpus rejected
        corpus_colliding_fix = _make_sample_corpus()
        corpus_colliding_fix["pairs"][0]["fix_sha"] = corpus_colliding_fix["pairs"][0]["benign"]["sha"]  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus_colliding_fix, set())

        # Duplicate fix_sha across pairs (even short vs full prefix) rejected
        corpus_dup_fix = _make_sample_corpus()
        p2 = copy.deepcopy(corpus_dup_fix["pairs"][0])  # type: ignore[index]
        p2["pair_id"] = "TEST-PAIR-02"
        p2["fix_sha"] = "1111111111"
        p2["benign"]["sha"] = "4444444444444444444444444444444444444444"
        p2["vuln_intro"]["sha"] = "5555555555555555555555555555555555555555"
        corpus_dup_fix["pairs"].append(p2)  # type: ignore[attr-defined]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus_dup_fix, set())

        # v1 extractor version rejected
        corpus_v1 = _make_sample_corpus()
        corpus_v1["pairs"][0]["vuln_intro"]["ast_extractor_version"] = "v1"  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus_v1, set())

        # bool rejected for fix_hunk_deletions_in_blamed_range
        corpus_bool_del = _make_sample_corpus()
        corpus_bool_del["pairs"][0]["szz_audit"]["fix_hunk_deletions_in_blamed_range"] = True  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus_bool_del, set())

        # String "false" rejected for has_non_test_py (strict bool check)
        corpus_str_bool = _make_sample_corpus()
        corpus_str_bool["pairs"][0]["benign"]["has_non_test_py"] = "false"  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus_str_bool, set())

        # Missing benign/vuln_intro or non-dict pair raises VerifyError (not KeyError/AttributeError)
        corpus_missing = _make_sample_corpus()
        del corpus_missing["pairs"][0]["vuln_intro"]  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus_missing, set())

        corpus_bad_pair = _make_sample_corpus()
        corpus_bad_pair["pairs"][0] = "not-a-dict"  # type: ignore[index]
        with self.assertRaises(v3.VerifyError):
            v3.validate_corpus(corpus_bad_pair, set())

    def test_missing_reference_corpus_fails_closed(self) -> None:
        with mock.patch.object(v3, "MIR2_PATH", HERE / "does_not_exist_mir2.json"):
            with self.assertRaises(v3.VerifyError):
                v3.load_forbidden_shas()
        with mock.patch.object(v3, "V2_META_PATH", HERE / "does_not_exist_v2.json"):
            with self.assertRaises(v3.VerifyError):
                v3.load_forbidden_shas()

    def test_unprobed_w1_5_does_not_emit_resolved_verdict(self) -> None:
        corpus = _make_sample_corpus()
        corpus["pairs"][0]["benign"]["probe_outcome"] = "not_run"  # type: ignore[index]
        corpus["pairs"][0]["benign"]["probe_executed_pre_cut"] = False  # type: ignore[index]
        report = v3.score_corpus(corpus, forbidden_shas=set())
        self.assertEqual(report["splits"]["W1_count"], 1)
        self.assertEqual(report["splits"]["W1_5_count"], 0)
        self.assertFalse(report["splits"]["W1_witnesses_all_probed"])
        self.assertEqual(report["verdict"], "PREFIX_SPLIT_PARTIAL_UNPROBED_W1_5")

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
            self.assertTrue(report["splits"]["W1_witnesses_all_probed"])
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
