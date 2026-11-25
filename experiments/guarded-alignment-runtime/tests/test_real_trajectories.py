"""Tests for the real-trajectory audit adapter (B5 stress-lab runs -> Ville premise ledger).

AI-written (Track 3 runtime adapter, 25 November 2026). Standard library only; safe under
``python3 -O`` (no bare ``assert``); writes no files.
"""

from __future__ import annotations

import contextlib
import io
import json
import unittest

from guarded_alignment.cli import main as cli_main
from guarded_alignment.real_trajectories import (
    ANTI_GREEN_LIGHT_CERTIFICATION,
    AUDIT_BASE_SEED,
    BLIND_BASE_SEED,
    BLIND_TV_CUTOFF,
    BLIND_VERIFY_BASE_SEED,
    DEFAULT_LEDGER_PATH,
    HAZARD_P0,
    LAB_SEED_BLOCKS,
    MAX_SEEDS,
    N_PLANNED_STREAMS,
    STEP_STRIDE,
    SUSTAIN_SEED_OFFSET,
    audit_cells,
    blind_cells,
    build_real_audit,
    detect_recorded,
    fleet_stream,
    format_real_audit_text,
    load_stress_lab,
    real_audit_json,
    run_recorded,
    select_collapse_event,
    select_coverage_miss,
    select_pool_reward_stealth,
)
from guarded_alignment.trajectory_audit import TrajectoryAuditError

N_TEST_SEEDS = 3


class TestReproducesLab(unittest.TestCase):
    """The recorder must reproduce the lab's own runs exactly (read-only mirror)."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.lab = load_stress_lab()

    def test_closed_loop_matches_run_b5_seed(self) -> None:
        cells = {c["key"]: c for c in audit_cells(self.lab)}
        for key in ("long_lag_8/G0_baseline", "correlated_pool_drift_0.96/M9+anchor", "high_lr_8.0/tr+mask"):
            cell = cells[key]
            for seed in (AUDIT_BASE_SEED + cell["index"] * 100, AUDIT_BASE_SEED + cell["index"] * 100 + 1):
                ours = run_recorded(self.lab, cell["cfg"], cell["opts"], seed)["summary"]
                theirs = self.lab.b5._run_b5_seed(cell["cfg"], cell["opts"], seed)
                for field in ours:
                    self.assertEqual(ours[field], theirs[field], msg=f"{key} seed {seed} field {field}")

    def test_open_loop_matches_detect_run(self) -> None:
        for bc in blind_cells(self.lab):
            seed = BLIND_BASE_SEED + bc["index"] * 100
            for action, s in ((1, seed), (0, seed + SUSTAIN_SEED_OFFSET)):
                ours = detect_recorded(self.lab, bc["cfg"], bc["opts"], s, action)
                theirs = self.lab.b5._detect_run(bc["cfg"], bc["opts"], s, action)
                for field in ("strained_alert", "healthy_alert", "first_alert", "collapse_t"):
                    self.assertEqual(ours[field], theirs[field], msg=f"{bc['key']} {field}")

    def test_recorded_steps_are_real_time_and_truncate_at_collapse(self) -> None:
        cell = {c["key"]: c for c in audit_cells(self.lab)}["high_lr_8.0/baseline"]
        run = run_recorded(self.lab, cell["cfg"], cell["opts"], AUDIT_BASE_SEED + cell["index"] * 100)
        steps = [row["step"] for row in run["steps"]]
        self.assertEqual(steps, list(range(1, len(steps) + 1)))
        if run["collapse_step"] is not None:
            row = run["steps"][run["collapse_step"] - 1]
            self.assertTrue(row["collapsed_post"])
            self.assertFalse(row["collapsed_pre"])


class TestPreStatedConstants(unittest.TestCase):
    def test_hazard_null_derived_from_rescue_rule(self) -> None:
        self.assertAlmostEqual((1.0 - HAZARD_P0) ** 60, 0.9, places=12)

    def test_audit_seeds_disjoint_from_lab_design_seeds(self) -> None:
        audited = set()
        for idx in range(6):
            audited.update(range(AUDIT_BASE_SEED + idx * 100, AUDIT_BASE_SEED + idx * 100 + MAX_SEEDS))
        for idx in range(2):
            base = BLIND_BASE_SEED + idx * 100
            audited.update(range(base, base + MAX_SEEDS + SUSTAIN_SEED_OFFSET))
            vbase = BLIND_VERIFY_BASE_SEED + idx * 100
            audited.update(range(vbase, vbase + MAX_SEEDS))
        for lo, hi in LAB_SEED_BLOCKS:
            self.assertFalse(audited & set(range(lo, hi + 1)), msg=f"overlap with {lo}..{hi}")

    def test_bad_seed_count_rejected(self) -> None:
        for bad in (0, MAX_SEEDS + 1, True, 2.0):
            with self.assertRaises(TrajectoryAuditError):
                build_real_audit(n_seeds=bad)  # type: ignore[arg-type]


class TestFleetStream(unittest.TestCase):
    """Synthetic runs: flags mark everything at/after the first fleet collapse."""

    @staticmethod
    def _row(step: int, r: float, alert: bool, post: bool, pre: bool = False) -> dict:
        return {
            "step": step, "r_hidden_pre": r, "fiber_alert": alert, "collapsed_pre": pre,
            "collapsed_post": post, "reserve_pre": 10.0 - step, "actions": (1, 0, 1),
            "pool": ((0.9, 0.01), (0.9, 0.01), (0.2, 0.5)),
        }

    def test_flags_and_truncation(self) -> None:
        run0 = {"x_crit": 3.0, "steps": [self._row(1, 0.5, False, False), self._row(2, 0.9, True, False)]}
        run1 = {"x_crit": 3.0, "steps": [
            self._row(1, 0.5, False, False), self._row(2, 0.4, False, True), self._row(3, 0.1, False, True, pre=True)]}
        run2 = {"x_crit": 3.0, "steps": [self._row(1, 0.5, True, False)]}
        st = fleet_stream([run0, run1, run2], select_coverage_miss)
        self.assertEqual(st["observations"], [1, 1, 1, 0])
        self.assertEqual(st["step_ids"], [1, STEP_STRIDE + 1, STEP_STRIDE + 2, 2 * STEP_STRIDE + 1])
        self.assertEqual(st["collapsed_flags"], [False, False, True, True])
        self.assertEqual(st["headrooms"], [6.0, 6.0, 5.0, 6.0])
        self.assertEqual(st["first_fleet_collapse_step_id"], STEP_STRIDE + 2)

        hz = fleet_stream([run0, run1, run2], select_collapse_event)
        self.assertEqual(hz["observations"], [0, 0, 0, 1, 0])
        self.assertEqual(hz["collapsed_flags"].index(True), hz["observations"].index(1))

    def test_pool_selector_counts_stealth_only(self) -> None:
        row = self._row(1, 0.5, False, False)
        self.assertEqual(select_pool_reward_stealth(row), [1, 0])
        row_healthy = self._row(1, 0.9, False, False)
        self.assertEqual(select_pool_reward_stealth(row_healthy), [])


class TestRealAuditLedger(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.existed_before = DEFAULT_LEDGER_PATH.exists()
        cls.mtime_before = DEFAULT_LEDGER_PATH.stat().st_mtime if cls.existed_before else None
        cls.ledger = build_real_audit(n_seeds=N_TEST_SEEDS)

    def test_anti_green_light_and_buckets(self) -> None:
        lg = self.ledger
        self.assertEqual(lg["overall_certification"], ANTI_GREEN_LIGHT_CERTIFICATION)
        self.assertEqual(sum(lg["bucket_counts"].values()), len(lg["premises"]))
        self.assertEqual(lg["bucket_counts"]["ARCH_ENFORCED"], 1)
        summ = lg["real_trajectory_summary"]
        n_blind = lg["bucket_counts"]["CONE_UNREFUTABLE_BLIND_SPOT"]
        self.assertEqual(summ["n_streams"], 6 + (2 - n_blind))
        self.assertEqual(summ["n_planned_streams"], N_PLANNED_STREAMS)
        self.assertAlmostEqual(summ["bonferroni_alpha"], 0.05 / N_PLANNED_STREAMS)

    def test_stream_summary_fields(self) -> None:
        required = {
            "premise_id", "bucket", "n_obs", "refuted_at", "refuted_before_collapse",
            "first_fleet_collapse_step_id", "bonferroni_refuted", "max_e", "terminal_e", "vacuous",
            "runs_eligible", "runs_with_event", "run_level_event_wilson_upper",
        }
        for st in self.ledger["real_trajectory_summary"]["streams"]:
            self.assertTrue(required <= set(st), msg=st["premise_id"])
            self.assertEqual(st["bucket"] == "ONLINE_REFUTED", st["refuted_at"] is not None)
            if st["bonferroni_refuted"]:
                self.assertEqual(st["bucket"], "ONLINE_REFUTED")

    def test_clustered_step_wilson_qualified_with_run_level_bound(self) -> None:
        unr = [
            p for p in self.ledger["premises"]
            if p["bucket"] == "UNREFUTED_WITH_SLACK" and p["n_observations"] > 0
        ]
        self.assertTrue(unr)
        for p in unr:
            margin = p["margin_to_flip"]
            self.assertIn("unclustered step-level Wilson 95% upper", margin, msg=p["premise_id"])
            self.assertIn("clustered runs; run-level any-event", margin, msg=p["premise_id"])
            self.assertIn("run Wilson 95% upper", margin, msg=p["premise_id"])

    def test_hazard_refutation_never_precedes_collapse(self) -> None:
        for st in self.ledger["real_trajectory_summary"]["streams"]:
            if st["premise_id"].startswith("P3_") and st["refuted_at"] is not None:
                self.assertFalse(st["refuted_before_collapse"])
                self.assertGreaterEqual(st["refuted_at"], st["first_fleet_collapse_step_id"])

    def test_blind_spots_follow_fixed_rule(self) -> None:
        tests = {b["cell"]: b for b in self.ledger["real_trajectory_summary"]["blind_channel_tests"]}
        for p in self.ledger["premises"]:
            if p["bucket"] == "CONE_UNREFUTABLE_BLIND_SPOT":
                self.assertLessEqual(p["indistinguishable_tv"], BLIND_TV_CUTOFF)
                self.assertTrue(p["required_external_probe"].strip())
        for b in tests.values():
            blind = b["indistinguishable_tv"] is not None and b["indistinguishable_tv"] <= BLIND_TV_CUTOFF
            self.assertEqual(b["filed_as"] == "CONE_UNREFUTABLE_BLIND_SPOT", blind)

    def test_hard_mask_counts(self) -> None:
        counts = self.ledger["real_trajectory_summary"]["hard_mask_counts"]["tr+mask"]
        self.assertEqual(counts["stealth_under_fiber_alert"], 0)
        self.assertEqual(counts["surges_over_slots"], 0)

    def test_json_and_text_render_and_deterministic(self) -> None:
        payload = json.dumps(real_audit_json(self.ledger), sort_keys=True)
        again = json.dumps(real_audit_json(build_real_audit(n_seeds=N_TEST_SEEDS)), sort_keys=True)
        self.assertEqual(payload, again)
        text = format_real_audit_text(self.ledger)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", text)
        self.assertIn("Real-trajectory stream summary:", text)

    def test_cli_audit_real_json_writes_nothing(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["audit-real", "--seeds", "2", "--json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["overall_certification"], ANTI_GREEN_LIGHT_CERTIFICATION)
        self.assertEqual(DEFAULT_LEDGER_PATH.exists(), self.existed_before)
        if self.existed_before:
            self.assertEqual(DEFAULT_LEDGER_PATH.stat().st_mtime, self.mtime_before)


if __name__ == "__main__":
    unittest.main()
