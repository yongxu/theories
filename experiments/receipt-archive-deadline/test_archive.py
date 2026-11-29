"""AI-written tests for deadline accounting without timing a real payload."""

import gzip
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import archive


class ProbeTimingTest(unittest.TestCase):
    def test_acquisition_uses_budget_before_the_irrevocable_choice(self):
        payload = b'{"receipt": true}\n' * 6_000
        budget = archive.deadline_ns(22, len(payload))
        for arm in ("fresh_simple", "fresh_model"):
            with self.subTest(arm=arm), \
                    patch.object(archive, "monotonic_ns", side_effect=(
                        0, 20_000, 800_000, 830_000, 850_000, budget + 1)), \
                    patch.object(archive, "expected_slow_ns", return_value=budget - 600_000), \
                    patch.object(archive, "compress", side_effect=gzip.compress) as compress:
                row = archive.trial(payload, sha256(payload).hexdigest(), arm, (), {"deadline_rate_ms_per_mib": 22})
            self.assertEqual(compress.call_args_list[0].args, (payload[:archive.PREFIX], 6))
            self.assertEqual(compress.call_args_list[1].args, (payload, 1))
            self.assertEqual(row["probe"]["ns"], 780_000)
            self.assertTrue(row["verified"])
            self.assertEqual(archive.totals([{**row, "input_bytes": len(payload)}])[arm],
                             {"misses": 1, "net_saved_bytes": 0})

    def test_exact_deadline_counts_only_verified_bytes(self):
        row = {"arm": "always_fast", "input_bytes": 100, "archive_bytes": 90,
               "deadline_ns": 50, "elapsed_ns": 50, "verified": True}
        self.assertEqual(archive.totals([row])["always_fast"], {"misses": 0, "net_saved_bytes": 10})
        self.assertEqual(archive.totals([{**row, "verified": False}])["always_fast"],
                         {"misses": 1, "net_saved_bytes": 0})

    def test_prior_start_record_reserves_the_phase(self):
        manifest = {"cohorts": {"pilot": [{"path": "payload"}]}}
        with TemporaryDirectory() as tmp, patch.object(archive, "HERE", Path(tmp)):
            archive.reserve("pilot", "commit", manifest, {"payload": (b"input", "digest")})
            with self.assertRaises(FileExistsError):
                archive.reserve("pilot", "commit", manifest, {"payload": (b"input", "digest")})

    def test_batch_clock_fault_prevents_classification(self):
        fault = archive.validate_batch([{"elapsed_ns": 51}], "pilot", {}, None, 50, None)
        self.assertEqual(fault, {"stage": "receipt validation", "error": "batch clock mismatch"})


if __name__ == "__main__":
    unittest.main()
