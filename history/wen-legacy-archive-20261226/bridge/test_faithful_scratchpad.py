"""Unit tests for Wave 4 WEN 4.0 Faithful External Scratchpad Bridge (`AdaptiveHorizons`)."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

_BRIDGE_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _BRIDGE_DIR.parents[1]
if str(_BRIDGE_DIR) not in sys.path:
    sys.path.insert(0, str(_BRIDGE_DIR))

import faithful_scratchpad as fs  # noqa: E402


def _has_float(obj: object) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_float(k) or _has_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_float(x) for x in obj)
    return False


class FaithfulScratchpadTests(unittest.TestCase):
    def test_parity_lift_beyond_fixed_depth_and_tamper_detection(self) -> None:
        for bits in (
            [True, False, True],
            [True, True, False, True, False, False, True],
            [i % 3 == 0 for i in range(16)],
        ):
            rep = fs.run_parity_scratchpad_lift(bits)
            expected = sum(1 for b in bits if b) % 2 == 1
            self.assertTrue(rep["ok"])
            self.assertEqual(rep["bit_count"], len(bits))
            self.assertEqual(rep["final_parity"], expected)
            self.assertEqual(
                rep["lean_anchor"],
                "Dao.Core.Extensions.AdaptiveHorizons.externalizedScratchpadLiftsFixedDepth",
            )
            check = fs.verify_scratchpad_tape_integrity(rep["tape"], rep["chain_digest"])
            self.assertTrue(check["ok"])
            self.assertEqual(check["status"], "TAPE_CHAIN_VERIFIED")

        # 1-step intermediate tamper must be caught at exact first_bad_step == 3
        rep16 = fs.run_parity_scratchpad_lift([i % 2 == 0 for i in range(16)])
        tampered = json.loads(json.dumps(rep16["tape"]))
        tampered[3]["next_acc"] = not tampered[3]["next_acc"]
        bad = fs.verify_scratchpad_tape_integrity(tampered, rep16["chain_digest"])
        self.assertFalse(bad["ok"])
        self.assertEqual(bad["status"], "SCRATCHPAD_TAMPER_DETECTED")
        self.assertEqual(bad["first_bad_step"], 3)

    def test_causal_hop_lift_separates_chain_good_vs_bad(self) -> None:
        # Mirror AdaptiveHorizons.chainGood vs chainBad at H = 6, K = 7
        table_good = {i: i + 1 for i in range(10)}
        table_bad = {i: (0 if i == 6 else i + 1) for i in range(10)}
        rep_good = fs.run_causal_hop_scratchpad_lift(table_good, start=0, hops=7)
        rep_bad = fs.run_causal_hop_scratchpad_lift(table_bad, start=0, hops=7)
        self.assertEqual(rep_good["final_node"], 7)
        self.assertEqual(rep_bad["final_node"], 0)
        self.assertTrue(
            fs.verify_scratchpad_tape_integrity(rep_good["tape"], rep_good["chain_digest"])["ok"]
        )

    def test_faithful_quotient_vs_lossy_fiber_split(self) -> None:
        faithful_res = fs.audit_scratchpad_quotient(
            [
                fs.ScratchpadTransition("even_a", "偶", "入一", "odd_a", "奇"),
                fs.ScratchpadTransition("even_b", "偶", "入一", "odd_b", "奇"),
                fs.ScratchpadTransition("even_a", "偶", "入零", "even_a", "偶"),
                fs.ScratchpadTransition("odd_a", "奇", "入一", "even_a", "偶"),
            ]
        )
        self.assertEqual(faithful_res["status"], "FAITHFUL_QUOTIENT")
        self.assertTrue(faithful_res["faithful"])
        self.assertIsNone(faithful_res["fiber_split_witness"])

        # Lossy quotient merges (0, 1) into "末一" yet next parity step diverges
        lossy_res = fs.audit_scratchpad_quotient(
            [
                {"state_id": "bits_0", "scratch_tok": "恒槽", "action_tok": "步", "next_state_id": "s1", "next_scratch_tok": "零"},
                {"state_id": "bits_1", "scratch_tok": "恒槽", "action_tok": "步", "next_state_id": "s2", "next_scratch_tok": "一"},
            ]
        )
        self.assertEqual(lossy_res["status"], "LOSSY_SCRATCHPAD_REFUTED")
        self.assertFalse(lossy_res["faithful"])
        self.assertEqual(
            lossy_res["lean_anchor"],
            "Dao.Core.Extensions.AdaptiveHorizons.lossyScratchpadRefutesRecurrence",
        )
        wit = lossy_res["fiber_split_witness"]
        self.assertEqual(wit["s1"], "bits_0")
        self.assertEqual(wit["s2"], "bits_1")

    def test_wen4_scratchpad_draft_guardrails_and_real_corpus(self) -> None:
        # Reject ASCII brackets immediately
        br = fs.verify_wen4_scratchpad_draft("立定域曰器(储)。")
        self.assertFalse(br["ok"])
        self.assertEqual(br["error_code"], "E-WEN4-BRACKET-FORBIDDEN")

        # Reject empty draft fail-closed
        emp = fs.verify_wen4_scratchpad_draft("   ")
        self.assertFalse(emp["ok"])
        self.assertEqual(emp["error_code"], "E-EMPTY-DRAFT")

        # Tainted S2 draft rejected under require_pure_s1=True, allowed under require_pure_s1=False
        tainted_src = "立定域曰器，具储属自然数。\n闻曰「外来观测记」。"
        rej = fs.verify_wen4_scratchpad_draft(tainted_src, require_pure_s1=True)
        self.assertFalse(rej["ok"])
        self.assertEqual(rej["error_code"], "E-SCRATCHPAD-S1-TAINT")

        # Real Wen 4.0 corpus files must verify cleanly (live WASM on main or static fallback in worktree)
        c01 = (_REPO_ROOT / "wen/tests/wen4_corpus/01_vessel_retentive_safe.wen4").read_text(encoding="utf-8")
        c25 = (_REPO_ROOT / "wen/tests/wen4_corpus/25_dep_tactics_list_tree_induction.wen4").read_text(encoding="utf-8")
        for src in (c01, c25):
            rep = fs.verify_wen4_scratchpad_draft(src, require_pure_s1=True)
            self.assertTrue(rep["ok"], msg=f"Failed on draft: {rep}")
            self.assertIn(rep["engine_mode"], ("LIVE_SEED_WASM_OP10", "STATIC_FALLBACK_NO_WASM"))

    def test_zero_floats_and_permanent_firewalls(self) -> None:
        p = fs.run_parity_scratchpad_lift([True, False, True])
        q = fs.audit_scratchpad_quotient([])
        d = fs.verify_wen4_scratchpad_draft("立定域曰器，具储属自然数。")
        for rep in (p, q, d):
            self.assertFalse(_has_float(rep))
            self.assertEqual(rep["certification_boundary"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(rep["normative_boundary"], "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS")


if __name__ == "__main__":
    unittest.main()
