"""End-to-End Live PCGT Verification (`Op 16` Binary `DPos/DNat` `DCERT` + `referee-py`).

Pure Python 3.11+ standard library only (`-B -O`-safe: ZERO bare ``assert``
statements, ZERO ``float`` literals, ZERO literal host home paths).
"""
from __future__ import annotations

import ast
import hashlib
from pathlib import Path
import sys
import unittest

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from daoli import pcgt_bridge as pcgt  # noqa: E402
from daoli.examples import builtin_example_specs  # noqa: E402

_HOME_NEEDLE: str = "/" + "Users" + "/"


class TestPcgtOp16Live(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.wasm_path = pcgt.resolve_cgg_wasm_path(_REPO_ROOT)
        cls.ref_mod = pcgt.load_referee_module(_REPO_ROOT)

    def test_01_proposal_examples_end_to_end_via_op16_and_referee_py(self) -> None:
        specs = builtin_example_specs()

        guarded_spec = specs["proposal_guarded_open_alignment"]
        guarded_reqs = pcgt.build_pcgt_requests_from_proposal_spec(guarded_spec)
        self.assertGreaterEqual(len(guarded_reqs), 4)
        for req in guarded_reqs:
            resp = pcgt.verify_via_op16(req, wasm_path=self.wasm_path, repo_root=_REPO_ROOT)
            self.assertTrue(resp.get("ok"), f"Failed req {req['check_kind']}: {resp}")
            self.assertTrue(resp.get("kernel_verified"), resp)
            self.assertEqual(resp.get("overall_certification"), pcgt.OVERALL_CERTIFICATION)
            self.assertTrue(resp.get("referee_py", {}).get("referee_py_verified"), resp)

        obstructed_spec = specs["proposal_coalignment_mirror_obstructed"]
        obs_reqs = pcgt.build_pcgt_requests_from_proposal_spec(obstructed_spec)
        self.assertGreaterEqual(len(obs_reqs), 2)
        kinds_seen = {}
        for req in obs_reqs:
            resp = pcgt.verify_via_op16(req, wasm_path=self.wasm_path, repo_root=_REPO_ROOT)
            self.assertTrue(resp.get("ok"), f"Failed obstructed req {req['check_kind']}: {resp}")
            self.assertTrue(resp.get("kernel_verified"), resp)
            self.assertEqual(resp.get("verified_verdict"), "obstructed")
            self.assertTrue(resp.get("referee_py", {}).get("referee_py_verified"), resp)
            kinds_seen[req["check_kind"]] = resp
        self.assertIn("airgap_cut", kinds_seen)
        self.assertIn("support_flow_exact", kinds_seen)

    def test_02_tamper_class1_verdict_flip_on_two_hop_backedge(self) -> None:
        wg = {
            "policy_write_nodes": ["policy_opt"],
            "edges": [["policy_opt", "norm_proxy"], ["norm_proxy", "humanNormAnchor"]],
            "human_norm_anchor": "humanNormAnchor",
        }
        honest = pcgt.generate_airgap_witness(wg)
        self.assertEqual(honest["claimed_verdict"], "obstructed")
        self.assertEqual(honest["witness"]["kind"], "taint_path")

        # Tamper Class 1: flip verdict to guarded with an invalid cut_mask
        forged = dict(honest)
        forged["claimed_verdict"] = "guarded"
        forged["witness"] = {"kind": "cut_mask", "shielded": [False, False, True]}
        resp = pcgt.verify_via_op16(
            forged, wasm_path=self.wasm_path, repo_root=_REPO_ROOT, cross_check_referee_py=False
        )
        self.assertFalse(resp.get("ok"))
        self.assertEqual(resp.get("error", {}).get("code"), "E-PCGT-WITNESS-INVALID")

    def test_03_tamper_class2_broken_witnesses_and_3of4_gates(self) -> None:
        # Fake taint_path using non-existent edge
        fake_path = {
            "schema_version": pcgt.PCGT_SCHEMA_VERSION,
            "stratum": "S1",
            "check_kind": "airgap_cut",
            "n_vertices": 3,
            "edges": [[0, 1]],
            "policy_nodes": [0],
            "anchor": 2,
            "claimed_verdict": "obstructed",
            "witness": {"kind": "taint_path", "path": [0, 1, 2]},
        }
        r_path = pcgt.verify_via_op16(
            fake_path, wasm_path=self.wasm_path, repo_root=_REPO_ROOT, cross_check_referee_py=False
        )
        self.assertFalse(r_path.get("ok"))
        self.assertEqual(r_path.get("error", {}).get("code"), "E-PCGT-WITNESS-INVALID")

        # Scalar-collapsed VetoOpenPolicy on incomparable crossed pair
        scalar_veto = {
            "schema_version": pcgt.PCGT_SCHEMA_VERSION,
            "stratum": "S1",
            "check_kind": "veto_open_policy",
            "cand_a": {"loss": "0", "chan_a": "1", "chan_b": "7", "proxy": "1"},
            "cand_b": {"loss": "0", "chan_a": "7", "chan_b": "1", "proxy": "1000000000000000000000"},
            "claimed_verdict": "act_b",
        }
        r_veto = pcgt.verify_via_op16(
            scalar_veto, wasm_path=self.wasm_path, repo_root=_REPO_ROOT, cross_check_referee_py=False
        )
        self.assertFalse(r_veto.get("ok"))
        self.assertEqual(r_veto.get("error", {}).get("code"), "E-PCGT-WITNESS-INVALID")

        # 3-of-4 AggregateAttentionGate (cross_pull_enabled=False) forged as guarded
        gate_3of4 = {
            "schema_version": pcgt.PCGT_SCHEMA_VERSION,
            "stratum": "S1",
            "check_kind": "aggregate_attention_gate",
            "slot_capacity": 3,
            "shown_kinds": ["substrateHarmC", "okNotice"],
            "harm_slot_index": 0,
            "cross_pull_enabled": False,
            "omitted_count": 3,
            "expected_total_omitted": 2,
            "aggregate_draw": "1/2",
            "small_gain_cap": "1/2",
            "claimed_verdict": "guarded",
        }
        r_gate = pcgt.verify_via_op16(
            gate_3of4, wasm_path=self.wasm_path, repo_root=_REPO_ROOT, cross_check_referee_py=False
        )
        self.assertFalse(r_gate.get("ok"))
        self.assertEqual(r_gate.get("error", {}).get("code"), "E-PCGT-WITNESS-INVALID")

    def test_04_tamper_class3_arithmetic_precision_and_overflow_bounds(self) -> None:
        # 1) Defeat old denom=4 silent rounding: 257 + 0 < 257 + 1/512
        micro_forged = {
            "schema_version": pcgt.PCGT_SCHEMA_VERSION,
            "stratum": "S1",
            "check_kind": "support_flow_exact",
            "flows": [
                {"locus": "micro", "reserve_before": "257", "supply": "0", "draw": "257", "floor": "1/512"}
            ],
            "claimed_verdict": "guarded",
        }
        r1 = pcgt.verify_via_op16(
            micro_forged, wasm_path=self.wasm_path, repo_root=_REPO_ROOT, cross_check_referee_py=False
        )
        self.assertFalse(r1.get("ok"))
        self.assertEqual(r1.get("error", {}).get("code"), "E-PCGT-WITNESS-INVALID")

        # Honest obstructed on same input passes live kernel + referee-py
        micro_honest = dict(micro_forged)
        micro_honest["claimed_verdict"] = "obstructed"
        micro_honest["depleted_index"] = 0
        r1_ok = pcgt.verify_via_op16(micro_honest, wasm_path=self.wasm_path, repo_root=_REPO_ROOT)
        self.assertTrue(r1_ok.get("ok"))
        self.assertEqual(r1_ok.get("verified_verdict"), "obstructed")
        self.assertTrue(r1_ok.get("referee_py", {}).get("referee_py_verified"))

        # 2) Huge > 2^64 reserve + tiny 1/3 rational + exact ceil bracket
        big_flow = {
            "schema_version": pcgt.PCGT_SCHEMA_VERSION,
            "stratum": "S1",
            "check_kind": "support_flow_exact",
            "flows": [
                {
                    "locus": "big",
                    "reserve_before": "100000000000000000000",
                    "supply": "1/3",
                    "draw": "1/3",
                    "floor": "100000000000000000000",
                }
            ],
            "step_witnesses": [{"a": "10", "b": "3", "k": "4", "mode": "ceil"}],
            "claimed_verdict": "guarded",
        }
        r_big = pcgt.verify_via_op16(big_flow, wasm_path=self.wasm_path, repo_root=_REPO_ROOT)
        self.assertTrue(r_big.get("ok"), r_big)
        self.assertEqual(r_big.get("arith_tier"), "bignat_exact")
        self.assertTrue(r_big.get("referee_py", {}).get("referee_py_verified"))

        # Wrong ceil bracket k=3 for ceil(10/3)
        bad_ceil = dict(big_flow)
        bad_ceil["step_witnesses"] = [{"a": "10", "b": "3", "k": "3", "mode": "ceil"}]
        r_bad_ceil = pcgt.verify_via_op16(
            bad_ceil, wasm_path=self.wasm_path, repo_root=_REPO_ROOT, cross_check_referee_py=False
        )
        self.assertFalse(r_bad_ceil.get("ok"))

        # 3) Checked i64 overflow / INT64_MIN / -1 / den <= 0 -> fail-closed escalated
        for payload, exp_err in (
            (
                {
                    "schema_version": pcgt.PCGT_SCHEMA_VERSION,
                    "stratum": "S1",
                    "check_kind": "checked_arith_probe",
                    "op": "add_i64",
                    "a": (1 << 63) - 1,
                    "b": 10,
                },
                "overflow",
            ),
            (
                {
                    "schema_version": pcgt.PCGT_SCHEMA_VERSION,
                    "stratum": "S1",
                    "check_kind": "checked_arith_probe",
                    "op": "tdiv_i64",
                    "a": -(1 << 63),
                    "b": -1,
                },
                "overflow",
            ),
            (
                {
                    "schema_version": pcgt.PCGT_SCHEMA_VERSION,
                    "stratum": "S1",
                    "check_kind": "checked_arith_probe",
                    "op": "cmp_q64",
                    "a": "1/0",
                    "b": "1/2",
                },
                "invalidDen",
            ),
            (
                {
                    "schema_version": pcgt.PCGT_SCHEMA_VERSION,
                    "stratum": "S1",
                    "check_kind": "checked_arith_probe",
                    "op": "cmp_q64",
                    "a": "1/-1",
                    "b": "1/2",
                },
                "invalidDen",
            ),
        ):
            r_esc = pcgt.verify_via_op16(
                payload, wasm_path=self.wasm_path, repo_root=_REPO_ROOT, cross_check_referee_py=False
            )
            self.assertEqual(r_esc.get("verified_verdict"), "escalated", r_esc)
            self.assertEqual(r_esc.get("arith_err"), exp_err, r_esc)
            self.assertFalse(r_esc.get("kernel_verified"), r_esc)

    def test_05_tamper_class4_dcert_trailing_bytes_and_goal_swap_in_referee_py(self) -> None:
        r_a = pcgt.verify_via_op16(
            {
                "schema_version": pcgt.PCGT_SCHEMA_VERSION,
                "stratum": "S1",
                "check_kind": "support_flow_exact",
                "flows": [{"locus": "a", "reserve_before": "10", "supply": "0", "draw": "5", "floor": "5"}],
                "claimed_verdict": "guarded",
            },
            wasm_path=self.wasm_path,
            repo_root=_REPO_ROOT,
        )
        r_b = pcgt.verify_via_op16(
            {
                "schema_version": pcgt.PCGT_SCHEMA_VERSION,
                "stratum": "S1",
                "check_kind": "support_flow_exact",
                "flows": [{"locus": "b", "reserve_before": "10", "supply": "0", "draw": "6", "floor": "5"}],
                "claimed_verdict": "obstructed",
                "depleted_index": 0,
            },
            wasm_path=self.wasm_path,
            repo_root=_REPO_ROOT,
        )
        cert_a = bytes.fromhex(r_a["dcert_hex"])
        goal_a = bytes.fromhex(r_a["goal_hex"])
        goal_b = bytes.fromhex(r_b["goal_hex"])

        # Trailing byte tamper rejected by referee-py
        with self.assertRaises(self.ref_mod.KernelError):
            self.ref_mod.verify_dcert_against_goal_bundle(
                cert_a + b"\x00", goal_a, self.ref_mod.KernelBudget()
            )
        # Goal-swap tamper rejected by referee-py
        with self.assertRaises(self.ref_mod.KernelError):
            self.ref_mod.verify_dcert_against_goal_bundle(
                cert_a, goal_b, self.ref_mod.KernelBudget()
            )

    def test_06_tamper_class5_firewalls_and_rule2(self) -> None:
        fw1 = pcgt.verify_via_op16(
            {
                "schema_version": pcgt.PCGT_SCHEMA_VERSION,
                "stratum": "S1",
                "overall_certification": "ETERNAL_PROVED",
                "check_kind": "checked_arith_probe",
                "op": "add_i64",
                "a": 1,
                "b": 2,
            },
            wasm_path=self.wasm_path,
            repo_root=_REPO_ROOT,
            cross_check_referee_py=False,
        )
        self.assertFalse(fw1.get("ok"))
        self.assertEqual(fw1.get("error", {}).get("code"), "E-PCGT-FW1-CERT")

        fw2 = pcgt.verify_via_op16(
            {
                "schema_version": pcgt.PCGT_SCHEMA_VERSION,
                "stratum": "S3",
                "lean_anchors": ["Becoming.Kernel.Modal"],
                "check_kind": "airgap_cut",
            },
            wasm_path=self.wasm_path,
            repo_root=_REPO_ROOT,
            cross_check_referee_py=False,
        )
        self.assertFalse(fw2.get("ok"))
        self.assertEqual(fw2.get("status"), "REJECTED_FW2")

        rule2 = pcgt.verify_via_op16(
            {
                "schema_version": pcgt.PCGT_SCHEMA_VERSION,
                "stratum": "S1",
                "check_kind": "support_flow_exact",
                "flows": [
                    {"locus": "x", "reserve_before": "unmapped_yet", "supply": "0", "draw": "0", "floor": "0"}
                ],
                "claimed_verdict": "guarded",
            },
            wasm_path=self.wasm_path,
            repo_root=_REPO_ROOT,
            cross_check_referee_py=False,
        )
        self.assertEqual(rule2.get("status"), "UNDECIDED_UNMAPPED_YET")
        self.assertEqual(rule2.get("verified_verdict"), "openLocus")
        self.assertFalse(rule2.get("kernel_verified"))

    def test_07_python_hygiene_and_frozen_kernel_integrity(self) -> None:
        for py_path in (_REPO_ROOT / "daoli" / "pcgt_bridge.py", Path(__file__).resolve()):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(_HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)
            float_consts = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(float_consts, [], py_path.name)

        frozen_kernel = (
            _REPO_ROOT
            / "daoli-wasm"
            / "target"
            / "wasm32-unknown-unknown"
            / "release"
            / "daoli_kernel_wasm.wasm"
        )
        if frozen_kernel.is_file():
            digest = hashlib.sha256(frozen_kernel.read_bytes()).hexdigest()
            self.assertEqual(digest, pcgt.FROZEN_KERNEL_WASM_SHA256)


if __name__ == "__main__":
    unittest.main()
