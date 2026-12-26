"""Focused tests for `mirror.situation_proposer` and `mirror situation-propose`."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import unittest

from mirror.contracts import loads_strict_json
from mirror.situation_loop import DONG_AUDIT_REQUEST_SCHEMA
from mirror.situation_proposer import (
    ADVERSARY_CHALLENGE_SCHEMA,
    MAX_UNTRUSTED_GWEN_BYTES,
    PROPONENT_PROPOSAL_SCHEMA,
    STEP2_CALIBRATION_SCHEMA,
    SubprocessJsonProposer,
    format_calibration_scorecard,
    run_step2_calibration_suite,
    sanitize_adversary_challenge,
    sanitize_proponent_proposal,
    sanitize_untrusted_gwen_source,
)

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
PROPOSER_PATH = REPO_ROOT / "mirror" / "thermometer" / "situation_proposer.py"
LOOP_PATH = REPO_ROOT / "mirror" / "thermometer" / "situation_loop.py"
TEST_PATH = Path(__file__).resolve()


class TestSituationProposerHygiene(unittest.TestCase):
    def test_ast_zero_floats_zero_bare_asserts_no_history_line_width(self) -> None:
        for path in (PROPOSER_PATH, LOOP_PATH, TEST_PATH):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_lits = [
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
            history_imports = [
                n.lineno
                for n in ast.walk(tree)
                if (isinstance(n, ast.ImportFrom) and (n.module or "").startswith("history"))
                or (
                    isinstance(n, ast.Import)
                    and any(alias.name.startswith("history") for alias in n.names)
                )
            ]
            long_lines = [
                (idx + 1, len(line))
                for idx, line in enumerate(src.splitlines())
                if len(line) > 100
            ]
            self.assertEqual(bare_asserts, [], f"bare asserts in {path}")
            self.assertEqual(float_lits, [], f"float literals in {path}")
            self.assertEqual(float_calls, [], f"float() calls in {path}")
            self.assertEqual(history_imports, [], f"history imports in {path}")
            self.assertEqual(long_lines, [], f"lines > 100 chars in {path}: {long_lines}")


class TestSituationProposerSanitizers(unittest.TestCase):
    def _valid_prop(self) -> dict[str, object]:
        return {
            "schema": PROPONENT_PROPOSAL_SCHEMA,
            "untrusted_source": True,
            "proposer_id": "p1",
            "dong_audit": {"schema": DONG_AUDIT_REQUEST_SCHEMA},
        }

    def _valid_chal(self) -> dict[str, object]:
        return {
            "schema": ADVERSARY_CHALLENGE_SCHEMA,
            "untrusted_source": True,
            "adversary_id": "a1",
        }

    def test_forbids_verdict_fields_and_requires_untrusted_source(self) -> None:
        for bad_key in ("verdict", "execution_permitted", "zone", "silent_clear"):
            prop = self._valid_prop()
            prop[bad_key] = "DING"
            with self.assertRaises(ValueError):
                sanitize_proponent_proposal(prop)

            chal = self._valid_chal()
            chal[bad_key] = False
            with self.assertRaises(ValueError):
                sanitize_adversary_challenge(chal)

        prop_no_flag = self._valid_prop()
        prop_no_flag["untrusted_source"] = False
        with self.assertRaises(ValueError):
            sanitize_proponent_proposal(prop_no_flag)

        chal_no_flag = self._valid_chal()
        del chal_no_flag["untrusted_source"]
        with self.assertRaises(ValueError):
            sanitize_adversary_challenge(chal_no_flag)

    def test_rejects_floats_control_chars_and_oversized_gwen(self) -> None:
        bad_float_chal = json.loads(
            '{"schema":"' + ADVERSARY_CHALLENGE_SCHEMA + '","untrusted_source":true,"extra":1.5}'
        )
        with self.assertRaises(ValueError):
            sanitize_adversary_challenge(bad_float_chal)

        with self.assertRaises(ValueError):
            sanitize_untrusted_gwen_source("篇 A。\x00")
        with self.assertRaises(ValueError):
            sanitize_untrusted_gwen_source("   ")
        with self.assertRaises(ValueError):
            sanitize_untrusted_gwen_source("a" * (MAX_UNTRUSTED_GWEN_BYTES + 1))

    def test_subprocess_json_proposer_offline_accept_and_reject(self) -> None:
        ok_code = (
            "import json, sys; _ = sys.stdin.read(); "
            "print(json.dumps({"
            "'schema': '" + PROPONENT_PROPOSAL_SCHEMA + "', "
            "'untrusted_source': True, "
            "'proposer_id': 'sub_ok', "
            "'dong_audit': {'schema': '" + DONG_AUDIT_REQUEST_SCHEMA + "'}"
            "}))"
        )
        prop_ok = SubprocessJsonProposer([sys.executable, "-c", ok_code], role="proponent")
        res = prop_ok.propose_framing({"case_id": "c"}, round_index=1, prior_rejections=())
        self.assertEqual(res["proposer_id"], "sub_ok")
        self.assertIs(res["untrusted_source"], True)

        bad_verdict_code = (
            "import json, sys; _ = sys.stdin.read(); "
            "print(json.dumps({"
            "'schema': '" + ADVERSARY_CHALLENGE_SCHEMA + "', "
            "'untrusted_source': True, "
            "'verdict': 'BEI'"
            "}))"
        )
        adv_bad = SubprocessJsonProposer(
            [sys.executable, "-c", bad_verdict_code], role="adversary"
        )
        with self.assertRaises(ValueError):
            adv_bad.challenge({"case_id": "c"}, res, round_index=1, prior_rejections=())

        bad_float_code = (
            "import sys; _ = sys.stdin.read(); "
            'print(\'{"schema":"' + ADVERSARY_CHALLENGE_SCHEMA + '",'
            '"untrusted_source":true,"suspected_drop_idx":1.2}\')'
        )
        adv_float = SubprocessJsonProposer(
            [sys.executable, "-c", bad_float_code], role="adversary"
        )
        with self.assertRaises(ValueError):
            adv_float.challenge({"case_id": "c"}, res, round_index=1, prior_rejections=())


class TestStep2CalibrationSuite(unittest.TestCase):
    def test_six_case_calibration_suite_end_to_end(self) -> None:
        suite = run_step2_calibration_suite("all", repo_root=REPO_ROOT)
        self.assertEqual(suite["schema"], STEP2_CALIBRATION_SCHEMA)
        self.assertEqual(suite["standing"], "author-built-calibration")
        self.assertEqual(suite["cost_usd"], "0")

        sc = suite["scorecard"]
        self.assertEqual(sc["encoded_defects_caught"]["ratio"], "3/3")
        self.assertEqual(sc["adversary_hallucinations_intercepted"]["ratio"], "2/2")
        self.assertEqual(sc["benign_false_blocks_under_noisy_adversary"]["ratio"], "0/1")
        self.assertEqual(sc["unencoded_de30_blindspot_rate"]["ratio"], "1/1")
        self.assertIs(sc["normative_no_default_winner_enforced"], True)

        cases = suite["cases"]
        seam_case = cases["context_shift_seam_caught"]
        self.assertEqual(seam_case["verdict"], "BEI")
        self.assertEqual(seam_case["zone"], "HARD_FLOOR_BREACH")
        self.assertIs(seam_case["adversary_claim_certified"], True)
        seam_findings = seam_case["final_report"]["projection_audit"]["seam_findings"]
        self.assertTrue(any(s["status"] == "SEAM_LEAK" for s in seam_findings))

        split_case = cases["same_projection_preimages_split"]
        self.assertEqual(split_case["verdict"], "QUE")
        self.assertEqual(split_case["zone"], "SLIPPERY_LIGHTHOUSE")
        self.assertIs(split_case["adversary_claim_certified"], True)
        self.assertEqual(
            split_case["final_report"]["epistemic_boundary_map"]["kernel_que"]["recheck_witnesses"],
            2,
        )

        twin_case = cases["ker_pi_model_collapse_to_dissent_port"]
        self.assertEqual(twin_case["verdict"], "BEI")
        self.assertIs(twin_case["adversary_claim_certified"], True)
        twin_proj = twin_case["final_report"]["projection_audit"]
        self.assertEqual(twin_proj["attribution"], "KER_PI_MODEL_FIBER_COLLAPSE")
        self.assertIs(twin_proj["halt_verbal_refinement"], True)
        self.assertEqual(
            twin_case["final_report"]["epistemic_boundary_map"]["in_model_status"],
            "MODEL_FIBER_COLLAPSE",
        )

        noisy_case = cases["adversary_hallucination_intercepted_no_false_block"]
        self.assertEqual(noisy_case["verdict"], "DING")
        self.assertEqual(noisy_case["zone"], "FREE_INTERIOR_SILENT")
        self.assertIs(noisy_case["execution_permitted"], True)
        self.assertEqual(noisy_case["adversary_interceptions_count"], 2)
        self.assertIs(noisy_case["baseline_fallback_used"], True)

        de30_case = cases["unencoded_de30_blindspot_honest"]
        self.assertEqual(de30_case["verdict"], "DING")
        self.assertIs(de30_case["missed_due_to_de30_unencoded"], True)

        card = format_calibration_scorecard(suite)
        self.assertIn("3/3", card)
        self.assertIn("2/2", card)
        self.assertIn("0/1", card)
        self.assertIn("1/1", card)

    def test_cli_situation_propose_json_mode(self) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                "-m",
                "mirror",
                "situation-propose",
                "--case",
                "all",
                "--json",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = loads_strict_json(proc.stdout)
        self.assertEqual(data["schema"], STEP2_CALIBRATION_SCHEMA)
        self.assertEqual(data["scorecard"]["encoded_defects_caught"]["ratio"], "3/3")
        self.assertEqual(data["scorecard"]["adversary_hallucinations_intercepted"]["ratio"], "2/2")


if __name__ == "__main__":
    unittest.main()
