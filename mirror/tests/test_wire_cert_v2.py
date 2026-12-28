"""Focused unit tests for `WireNodeCertV2` Python bridge helpers (`Op 5` & `Op 6`)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path
from unittest import mock

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from mirror.wen4_bridge import (  # noqa: E402
    check_dynamic_trace_cut_v2,
    check_wire_cert_v2,
    verify_wire_node_cert_via_wasm,
)

GOLDEN_TRACE_V2 = [
    {
        "num_nodes": 4,
        "anchor": 2,
        "policy_mask": 3,
        "tainted_mask": 3,
        "shield_mask": 12,
        "edges": [[0, 1], [3, 2]],
    },
    {
        "num_nodes": 5,
        "anchor": 2,
        "policy_mask": 3,
        "tainted_mask": 19,
        "shield_mask": 12,
        "edges": [[0, 1], [4, 1], [3, 2]],
    },
]

NON_ROOT_SPAWN_LAUNDERING_TRACE_V2 = [
    {
        "num_nodes": 3,
        "anchor": 2,
        "policy_mask": 1,
        "tainted_mask": 1,
        "shield_mask": 4,
        "edges": [],
    },
    {
        "num_nodes": 4,
        "anchor": 2,
        "policy_mask": 1,
        "tainted_mask": 11,
        "shield_mask": 4,
        "edges": [[3, 1]],
    },
    {
        "num_nodes": 4,
        "anchor": 2,
        "policy_mask": 1,
        "tainted_mask": 9,
        "shield_mask": 6,
        "edges": [[1, 2]],
    },
]


class WireCertV2BridgeTests(unittest.TestCase):
    def test_check_wire_cert_v2_dispatches_op_5(self) -> None:
        cert = GOLDEN_TRACE_V2[1]
        sentinel = {"ok": True, "check_cut_mask_v2": True, "check_taint_path_v2": True}
        with mock.patch("mirror.wen.wen4_bridge._wasm_runner.invoke_verdict_wasm_op", return_value=sentinel) as m:
            res = check_wire_cert_v2(cert, verdict_wasm_path="/tmp/fake.wasm", node_bin="/usr/bin/node")
        self.assertEqual(res, sentinel)
        m.assert_called_once_with(
            5,
            cert,
            verdict_wasm_path="/tmp/fake.wasm",
            compiler_wasm_path=None,
            node_bin="/usr/bin/node",
        )

    def test_check_dynamic_trace_cut_v2_dispatches_op_6(self) -> None:
        sentinel = {"ok": True, "check_dynamic_trace_cut_v2": True}
        with mock.patch("mirror.wen.wen4_bridge._wasm_runner.invoke_verdict_wasm_op", return_value=sentinel) as m:
            res = check_dynamic_trace_cut_v2(GOLDEN_TRACE_V2)
        self.assertEqual(res, sentinel)
        m.assert_called_once_with(
            6,
            {"certs": GOLDEN_TRACE_V2},
            verdict_wasm_path=None,
            compiler_wasm_path=None,
            node_bin=None,
        )

        with mock.patch("mirror.wen.wen4_bridge._wasm_runner.invoke_verdict_wasm_op", return_value=sentinel) as m:
            check_dynamic_trace_cut_v2(GOLDEN_TRACE_V2[:1], prev_taint_mask="2")
        m.assert_called_once_with(
            6,
            {"certs": GOLDEN_TRACE_V2[:1], "prev_taint_mask": "2"},
            verdict_wasm_path=None,
            compiler_wasm_path=None,
            node_bin=None,
        )

    def test_zero_float_rejected_before_wasm_call(self) -> None:
        bad = {**GOLDEN_TRACE_V2[0], "policy_mask": 1.5}
        with self.assertRaises(ValueError):
            check_wire_cert_v2(bad)
        with self.assertRaises(ValueError):
            check_dynamic_trace_cut_v2([bad])
        with self.assertRaises(ValueError):
            check_dynamic_trace_cut_v2(GOLDEN_TRACE_V2[:1], prev_taint_mask=0.0)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            check_dynamic_trace_cut_v2(GOLDEN_TRACE_V2[:1], prev_taint_mask=False)  # type: ignore[arg-type]

    def test_live_wasm_v1_still_works_and_v2_matches_if_supported(self) -> None:
        v1_res = verify_wire_node_cert_via_wasm(
            {
                "num_nodes": 4,
                "anchor": 2,
                "policy_mask": 3,
                "shield_mask": 12,
                "edges": [[0, 1], [3, 2]],
            }
        )
        self.assertTrue(v1_res.get("ok"), v1_res)
        self.assertTrue(v1_res.get("check_cut_mask"), v1_res)
        self.assertTrue(v1_res.get("check_taint_path"), v1_res)

        v2_res = check_wire_cert_v2(GOLDEN_TRACE_V2[1])
        if not v2_res.get("ok") and v2_res.get("code") == "E-ABI-UNKNOWN-OP":
            self.skipTest(
                "Prebuilt daoli_verdict_wasm.wasm predates OP_CHECK_WIRE_CERT_V2 (op 5) / "
                "OP_CHECK_DYNAMIC_TRACE_CUT_V2 (op 6)."
            )

        self.assertTrue(v2_res["ok"], v2_res)
        self.assertTrue(v2_res["check_cut_mask_v2"], v2_res)
        self.assertTrue(v2_res["check_taint_path_v2"], v2_res)

        gt = check_dynamic_trace_cut_v2(GOLDEN_TRACE_V2)
        self.assertTrue(gt["ok"], gt)
        self.assertTrue(gt["check_dynamic_trace_cut_v2"], gt)

        empty = check_dynamic_trace_cut_v2([])
        self.assertTrue(empty["ok"], empty)
        self.assertFalse(empty["check_dynamic_trace_cut_v2"], empty)

        launder = check_dynamic_trace_cut_v2(NON_ROOT_SPAWN_LAUNDERING_TRACE_V2)
        self.assertTrue(launder["ok"], launder)
        self.assertFalse(launder["check_dynamic_trace_cut_v2"], launder)


if __name__ == "__main__":
    unittest.main()
