"""Adversarial Gate 2 regression tests for Stage v7b (`PRC9`).

Pure Python 3.11+ stdlib; safe under ``python3 -B -O`` (zero bare ``assert``
statements, zero ``float`` literals; JSON parsed with ``parse_float=Fraction``).
"""

from __future__ import annotations

import contextlib
import io
import json
import unittest
from fractions import Fraction
from typing import Any

from daoli.daoli_cli import main as daoli_main
from daoli.lsp import DaoliLspServer, read_lsp_message, write_lsp_message
from daoli.semantic_compiler.bridge_cgg import (
    STATUS_KERNEL_VERIFIED,
    STATUS_REJECTED_FW2,
    STATUS_UNMAPPED_YET,
    STATUS_WALL_UNDECIDABLE,
)


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def _loads_exact(raw: str | bytes) -> Any:
    if isinstance(raw, bytes):
        raw = raw.decode("utf-8")
    return json.loads(raw, parse_float=Fraction, parse_constant=_reject_nonfinite)


def _run_cli(argv: list[str]) -> tuple[int, Any]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        code = daoli_main(argv)
    return code, _loads_exact(buf.getvalue())


class TestV7bAdversarialRegressions(unittest.TestCase):
    """Regression probes capturing reproducible Stage v7b failures."""

    def test_lsp_verify_kernel_does_not_claim_verified_when_op14_is_unmapped(self) -> None:
        """Case 1 (`X者，Y也`) and Case 4 (verb) must propagate Op 14 UNDECIDED_UNMAPPED_YET."""
        in_buf = io.BytesIO()
        messages = (
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}},
            {"jsonrpc": "2.0", "method": "initialized", "params": {}},
            {
                "jsonrpc": "2.0",
                "method": "textDocument/didOpen",
                "params": {
                    "textDocument": {
                        "uri": "file:///v7b_regression.zh",
                        "languageId": "daoli",
                        "version": 1,
                        "text": "启者，开也。\n开。\n",
                    }
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "daoli/verifyKernel",
                "params": {
                    "textDocument": {"uri": "file:///v7b_regression.zh"},
                    "position": {"line": 0, "character": 0},
                    "op": 14,
                    "loci": [{"id": "依然未知"}],
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "daoli/verifyKernel",
                "params": {
                    "textDocument": {"uri": "file:///v7b_regression.zh"},
                    "position": {"line": 1, "character": 0},
                    "op": 14,
                    "loci": [{"id": "依然未知"}],
                },
            },
            {"jsonrpc": "2.0", "id": 4, "method": "shutdown", "params": {}},
            {"jsonrpc": "2.0", "method": "exit", "params": {}},
        )
        for msg in messages:
            write_lsp_message(in_buf, msg)
        in_buf.seek(0)
        out_buf = io.BytesIO()
        server = DaoliLspServer(in_buf, out_buf)
        exit_code = server.serve()
        self.assertEqual(exit_code, 0)

        out_buf.seek(0)
        responses: dict[int, dict[str, Any]] = {}
        while True:
            frame = read_lsp_message(out_buf)
            if frame is None:
                break
            if "id" in frame and frame["id"] is not None:
                responses[int(frame["id"])] = frame["result"]

        for req_id, label in ((2, "definition Case 1"), (3, "verb Case 4")):
            with self.subTest(case=label):
                res = responses[req_id]
                self.assertFalse(res["kernel_verified"])
                self.assertEqual(res["op14"]["status"], STATUS_UNMAPPED_YET)
                self.assertEqual(res["status"], STATUS_UNMAPPED_YET)
                self.assertNotEqual(res["status"], STATUS_KERNEL_VERIFIED)
                self.assertIn("loci[0].id", res["unmapped_slots"])

    def test_zh_judge_trajectory_override_forwards_wall4_loci_and_rule2(self) -> None:
        """`zh-judge --verify-kernel --trajectory` must forward unbounded/quantifier/loci/fw2."""
        cases = (
            (
                "unbounded_flag",
                {"unbounded": True},
                4,
                STATUS_WALL_UNDECIDABLE,
            ),
            (
                "quantifier_unbounded",
                {
                    "nodes": ["q0", "q1"],
                    "transitions": [["q0", "q1"], ["q1", "q1"]],
                    "viable_nodes": ["q1"],
                    "quantifier": "unbounded",
                },
                4,
                STATUS_WALL_UNDECIDABLE,
            ),
            (
                "unmapped_locus",
                {"loci": [{"id": "依然未知"}]},
                0,
                STATUS_UNMAPPED_YET,
            ),
            (
                "s3_smuggled_anchors",
                {
                    "stratum": "S3",
                    "lean_anchors": ["Becoming.Kernel.Modal"],
                },
                4,
                STATUS_REJECTED_FW2,
            ),
        )
        for label, traj_obj, expected_rc, expected_status in cases:
            with self.subTest(case=label):
                code, payload = _run_cli(
                    [
                        "zh-judge",
                        "--verify-kernel",
                        "--situation",
                        "physical_cup_edge",
                        "--trajectory",
                        json.dumps(traj_obj, ensure_ascii=False),
                        "--json",
                        "开。",
                    ]
                )
                kv = payload["kernel_verification"]
                self.assertEqual(code, expected_rc, kv)
                self.assertEqual(kv["status"], expected_status, kv)
                self.assertEqual(kv["op14"]["status"], expected_status, kv)
                self.assertFalse(kv["kernel_verified"], kv)


if __name__ == "__main__":
    unittest.main()
