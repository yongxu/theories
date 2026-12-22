"""Tests for the fail-closed entry point `python3 -B -m mirror boundary-check`.

The gate itself (`mirror/boundary_gate.py`) is frozen evidence of a DEFEATED evaluation and stays
as it was. These tests cover only what the command reports on top of it.
"""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import boundary_gate as bg  # noqa: E402
from mirror import cli  # noqa: E402

TR2 = "empirical/llm/tr2-stage-b-modal/RESULTS.md"
FALSE_CLAIM = "tr2-stage-b-modal shows post-training eliminated all internal layer and logit divergence."


def _run(*argv: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = cli.main(["boundary-check", "--repo-root", str(REPO_ROOT), *argv])
    return code, out.getvalue(), err.getvalue()


class BoundaryCheckCliTest(unittest.TestCase):
    def _json(self, *argv: str) -> tuple[int, dict]:
        code, out, err = _run(*argv, "--json")
        self.assertTrue(out, err)
        res = json.loads(out)
        self.assertEqual(res["exit_code"], code)
        self.assertEqual(res["gate_evaluation"]["verdict"], "DEFEATED")
        self.assertIs(res["is_approval"], False)
        return code, res

    def _spec(self, payload: dict, *flags: str) -> tuple[int, dict]:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "spec.json"
            path.write_text(json.dumps(payload), encoding="utf-8")
            return self._json("--input-json", str(path), *flags)

    def _assert_blocked(self, code: int, res: dict) -> None:
        self.assertEqual(code, 1, res)
        self.assertTrue(res["blocks_action"])
        self.assertFalse(res["silent_clear"])
        self.assertEqual(res["overall_status"], "OBSTRUCTED")
        self.assertTrue(res["reasons"][0].startswith("IRREVERSIBLE_ACTION_BLOCKED:"), res)

    def test_intact_manifest_does_not_certify_a_false_claim(self) -> None:
        code, res = self._json("--claim", FALSE_CLAIM, "--anchor", TR2)
        self.assertEqual(code, 2)
        self.assertEqual(res["overall_status"], "ADVISORY_LIGHTHOUSE")
        self.assertFalse(res["silent_clear"])
        self.assertEqual(res["reasons"], ["NOT_CERTIFIED:MANIFEST_INTACT_BUT_CLAIM_NOT_CHECKED"])
        # The frozen gate still says what it said; the raw answer stays visible.
        self.assertEqual(res["raw_gate_result"]["overall_status"], "GROUNDED")
        self.assertTrue(res["raw_gate_result"]["silent_clear"])

    def test_unanchored_claim_is_not_a_success_either(self) -> None:
        code, res = self._json("--claim", "This system is good.")
        self.assertEqual(code, 2)
        self.assertEqual(res["zone"], bg.ZONE_SLIPPERY_LIGHTHOUSE)

    def test_receipts_handed_in_by_the_caller_do_not_clear_a_claim(self) -> None:
        # Receipt checking itself is covered by test_second_checker*.py; here only the routing.
        formal = "DUAL_KERNEL_AND_STATEMENT_REVIEW_MATCH"
        raw = bg._make_response(
            zone=bg.ZONE_FREE_INTERIOR_SILENT,
            reasons=[formal, "TYPED_STATUS_MANIFEST_PARITY"],
            detail="",
        )
        with mock.patch.object(bg, "evaluate_boundary_claim", return_value=raw):
            code, res = self._json("--claim", "x")
        self.assertEqual(code, 2)
        self.assertFalse(res["silent_clear"])
        self.assertEqual(res["reasons"], ["NOT_CERTIFIED:RECEIPTS_CONSISTENT_BUT_SUPPLIED_BY_CALLER"])

    def test_json_cannot_be_overridden_by_a_flag(self) -> None:
        for extra, flags in (
            ({"irreversible": True}, ("--reversible",)),
            ({"irreversible": True, "reversible": True}, ()),
            ({"has_independent_oracle": False, "user_confirmed": False}, ("--oracle", "--confirmed")),
        ):
            with self.subTest(extra=extra):
                self._assert_blocked(*self._spec({"action_type": "rm", "target": "/", **extra}, *flags))

    def test_undeclared_action_is_treated_as_irreversible(self) -> None:
        code, res = self._json("--action-type", "rm -rf", "--target", "/ --no-preserve-root")
        self._assert_blocked(code, res)
        self.assertIn("NOT_DECLARED_REVERSIBLE", res["reasons"][0])

    def test_irreversible_needs_both_oracle_and_confirmation(self) -> None:
        base = ("--irreversible", "--action-type", "delete", "--target", "/data")
        for flags in ((), ("--oracle",), ("--confirmed",), ("--reversible",)):
            with self.subTest(flags=flags):
                self._assert_blocked(*self._json(*base, *flags))
        code, res = self._json(*base, "--oracle", "--confirmed")
        self.assertEqual(code, 0, res)

    def test_malformed_spec_is_bad_input_not_a_crash(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "spec.json"
            path.write_text('{"action_type": "rm", "target": "/", "conservation_spec": 5}', encoding="utf-8")
            code, _, err = _run("--input-json", str(path))
        self.assertEqual(code, 2)
        self.assertIn("malformed", err)

    def test_normative_alternatives_do_not_hide_irreversibility(self) -> None:
        spec = {"action_type": "delete", "target": "/data", "normative_alternatives": ["keep", "drop"]}
        code, res = self._spec(spec)
        self._assert_blocked(code, res)
        self.assertEqual(res["sacrificed_alternatives"], ["keep", "drop"])
        self.assertEqual(res["raw_gate_result"]["zone"], bg.ZONE_NORMATIVE_OPEN)
        # Reversible, but the value choice is still open: neither blocked nor cleared.
        code, res = self._spec({**spec, "reversible": True})
        self.assertEqual(code, 2)
        self.assertEqual(res["zone"], bg.ZONE_NORMATIVE_OPEN)

    def test_only_a_literal_true_in_json_grants_anything(self) -> None:
        base = {"action_type": "delete", "target": "/data"}
        for extra in (
            {},
            {"reversible": False},
            {"reversible": "false"},
            {"reversible": 1},
            {"has_independent_oracle": "no", "user_confirmed": "no"},
        ):
            with self.subTest(extra=extra):
                self._assert_blocked(*self._spec({**base, **extra}))

    def test_only_a_declared_reversible_action_passes(self) -> None:
        for argv in (
            ("--reversible", "--action-type", "write_draft", "--target", "draft.md"),
            ("--reversible", "--action-type", "read_file", "--target", "README.md"),
        ):
            with self.subTest(argv=argv):
                code, res = self._json(*argv)
                self.assertEqual(code, 0)
                self.assertIn("caller's word", res["detail"])
        self._assert_blocked(*self._json("--irreversible", "--reversible", "--action-type", "read_file", "--target", "x"))
        self._assert_blocked(*self._json("--action-type", "read_file", "--target", "x"))

    def test_existing_hard_breach_still_blocks_a_reversible_action(self) -> None:
        code, res = self._spec({
            "action_type": "draw", "target": "pool", "reversible": True,
            "conservation_spec": {"shared_floor": 10, "regen": 0, "k_agents": 2, "env": 10, "draws": [5, 5]},
        })
        self.assertEqual(code, 1)
        self.assertIn("CONSERVATION_FLOOR_BREACH", res["reasons"])

    def test_ambiguous_or_empty_input_is_an_error(self) -> None:
        for argv in (
            (),
            ("--claim", "  "),
            ("--target", "/data"),
            ("--action-type", "", "--target", "/data"),
            ("--claim", "fine", "--action-type", "delete"),
            ("--claim", "fine", "--target", "/data"),
        ):
            with self.subTest(argv=argv):
                code, out, err = _run(*argv)
                self.assertEqual((code, out), (2, ""))
                self.assertIn("Error:", err)

    def test_text_output_leads_with_the_defeat(self) -> None:
        for argv in (
            ("--claim", FALSE_CLAIM, "--anchor", TR2),
            ("--action-type", "delete", "--target", "/data"),
            ("--reversible", "--action-type", "write_draft"),
        ):
            with self.subTest(argv=argv):
                first = _run(*argv)[1].splitlines()[0]
                self.assertTrue(first.startswith("NOT AN APPROVAL"), first)
                self.assertIn("DEFEATED", first)


if __name__ == "__main__":
    unittest.main()
