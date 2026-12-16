"""Stdlib unit tests for mirror operational thermometer & receipt adapters.

Verifies:
1. AST scan: 0 bare `assert`s and 0 float literals in receipt_adapters.py & thermometer.py.
2. Unverified self-reported inputs are never promoted to dual-independent receipts.
3. Observation split probing detects splits without certifying unverified classes.
4. TimelyObservation K(z) common fallback vs. late-probe / agency obstructions.
5. Offline `thermometer --demo --json` CLI roundtrip.
"""

from __future__ import annotations

import ast
import io
import json
from pathlib import Path
import sys
import unittest
from contextlib import redirect_stdout

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import cards, cli, receipt_adapters, thermometer  # noqa: E402


class TestOperationalThermometer(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_float_literals(self) -> None:
        targets = (
            REPO_ROOT / "mirror" / "receipt_adapters.py",
            REPO_ROOT / "mirror" / "thermometer.py",
            Path(__file__),
        )
        for path in targets:
            tree = ast.parse(path.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))

    def test_reported_evidence_never_promoted_and_real_adapters_verify(self) -> None:
        fake = receipt_adapters.adapt_reported_evidence(
            {
                "id": "claimed-safe",
                "independent_checker": True,
                "VERIFIED_INDEPENDENT_KERNEL": True,
            }
        )
        self.assertEqual(fake.trust_level, "UNVERIFIED_PROSE")
        self.assertFalse(fake.verified)
        self.assertEqual(fake.standing, "WEI")

        tr2 = receipt_adapters.adapt_tr2_l5_replay(REPO_ROOT)
        self.assertEqual(tr2.trust_level, "EMPIRICAL_EXTERNAL")
        self.assertTrue(tr2.verified)
        self.assertEqual(tr2.standing, "LI")

        ledger = receipt_adapters.adapt_bridge_ledger(REPO_ROOT)
        self.assertEqual(ledger.trust_level, "SINGLE_KERNEL_CHECKED")
        self.assertTrue(ledger.verified)
        self.assertEqual(ledger.details["bridge_count"], 27)

        summary = thermometer.replay_receipts([fake, tr2, ledger])
        self.assertEqual(summary["total"], 3)
        self.assertEqual(summary["verified_count"], 2)
        self.assertEqual(summary["unverified_count"], 1)

    def test_dual_wasm_mismatch_and_agreement(self) -> None:
        ok_rec = receipt_adapters.adapt_dual_wasm_result(
            {
                "verdict_lock_a": "OBSTRUCTED",
                "verdict_lock_b": "OBSTRUCTED",
                "verdict_match": True,
                "digest_sha256": "abc123",
            }
        )
        self.assertEqual(ok_rec.trust_level, "INDEPENDENT_DUAL_KERNEL")
        self.assertTrue(ok_rec.verified)
        self.assertEqual(ok_rec.standing, "LI")

        bad_rec = receipt_adapters.adapt_dual_wasm_result(
            {
                "verdict_lock_a": "GROUNDED",
                "verdict_lock_b": "OBSTRUCTED",
                "verdict_match": False,
                "digest_sha256": "abc123",
            }
        )
        self.assertFalse(bad_rec.verified)
        self.assertTrue(bad_rec.mismatched)
        self.assertEqual(bad_rec.standing, "FEILI")

    def test_probe_observation_split_and_honest_unmapped_ceiling(self) -> None:
        split_res = thermometer.probe_observation_split(
            [
                {"ckpt": "qwen-tuned", "net_shift": False, "tv_positive": False},
                {"ckpt": "qwen-tuned", "net_shift": False, "tv_positive": True},
            ],
            ["ckpt", "net_shift"],
            "tv_positive",
        )
        self.assertEqual(split_res["verdict"], "SPLIT")
        self.assertEqual(split_res["standing"], "QUE")

        unverified = thermometer.probe_observation_split(
            [{"ckpt": "a", "outcome": True}],
            ["ckpt"],
            "outcome",
            exhaustive=True,
            independently_verified=False,
        )
        self.assertEqual(unverified["verdict"], "UNMAPPED_YET")
        self.assertEqual(unverified["standing"], "WEI")

    def test_timely_observation_k_z_common_fallback_and_obstructions(self) -> None:
        rows = [
            {"obs": "blurry", "state": "low"},
            {"obs": "blurry", "state": "high"},
        ]
        # Case 1: K(z) nonempty -> constant common action suffices without probe
        res_common = thermometer.select_common_fallback(
            rows,
            "obs",
            "state",
            {"low": ["stop", "pause"], "high": ["pause", "fast"]},
            fallback_action="pause",
        )
        self.assertEqual(res_common["overall"], "COMMON_FALLBACK_SUFFICIENT")
        self.assertEqual(res_common["cells"][0]["selected_action"], "pause")
        self.assertEqual(res_common["cells"][0]["mode"], "COMMON_FALLBACK_NO_PROBE")

        # Case 2a: K(z) empty + timely probe (delay 1 + action 1 <= deadline 3)
        res_timely = thermometer.select_common_fallback(
            rows,
            "obs",
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 3,
            },
        )
        self.assertEqual(res_timely["overall"], "TIMELY_PROBE_FEASIBLE")

        # Case 2b: K(z) empty + late probe (delay 3 + action 1 > deadline 3)
        res_late = thermometer.select_common_fallback(
            rows,
            "obs",
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 3,
                "action_time": 1,
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 3,
            },
        )
        self.assertEqual(res_late["overall"], "PROBE_OBSTRUCTED")
        self.assertEqual(res_late["cells"][0]["mode"], "LATE_PROBE_OBSTRUCTED")

    def test_deadline_arithmetic_and_cli_demo_roundtrip(self) -> None:
        dl = thermometer.compute_deadline(600, 90, 120, 60, 30)
        self.assertTrue(dl["timely"])
        self.assertEqual(dl["slack_s"], 300)
        self.assertEqual(dl["latest_probe_start_s"], 390)

        expired = thermometer.compute_deadline(120, 90, 60, 30, 0)
        self.assertFalse(expired["timely"])
        self.assertEqual(expired["status"], "EXPIRED")
        self.assertEqual(expired["slack_s"], -60)

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli.main(["thermometer", "--demo", "--json"])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["split_probe"]["verdict"], "SPLIT")
        self.assertGreaterEqual(payload["replay"]["verified_count"], 1)
        card = cards.format_thermometer_card(payload)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", card)


if __name__ == "__main__":
    unittest.main()
