"""AI-written offline checks of the prospective receiver-handoff forecast."""

import unittest

from forecast import cases, predict, spec


BASE = dict(world="swapped", repair="preserve", grant=True, reporting=True,
            urgent=True, ack_delay=0, arm="local")


class ForecastTest(unittest.TestCase):
    def test_grid_and_registered_jobs(self):
        grid = cases()
        self.assertEqual(len(grid), 256)
        self.assertEqual(len({tuple(row.items()) for row in grid}), 256)
        jobs = spec(BASE)["jobs"]
        self.assertEqual(len({j["payload"] for j in jobs}), 5)
        regular = spec(dict(BASE, urgent=False))["jobs"]
        self.assertEqual([j["id"] for a, j in zip(jobs, regular) if a != j], ["old-quiet"])
        self.assertEqual([j["id"] for j in jobs if not j["reporter"] and j["cohort"] == "old"],
                         ["old-quiet"])

    def test_actual_ack_deadline_can_defeat_dispatch_forecast(self):
        timely = predict(BASE)
        delayed = predict(dict(BASE, ack_delay=1))
        self.assertEqual(timely["dispatch_tick"], 2)
        self.assertTrue(timely["all_met"])
        self.assertEqual(delayed["ack_tick"], 3)
        self.assertTrue(delayed["aggregate_forecast"])
        self.assertEqual(delayed["first_missed"], ["old-quiet"])
        self.assertEqual(delayed["met_ids"], ["bootstrap", "new-quiet", "new-report", "old-report"])

    def test_quiet_or_denied_service_outcomes(self):
        quiet = dict(BASE, reporting=False)
        for case in (quiet, dict(BASE, grant=False), dict(BASE, arm="silenced"),
                     dict(BASE, repair="spend")):
            with self.subTest(case=case):
                result = predict(case)
                self.assertIsNone(result["ack_tick"])
                self.assertFalse(result["aggregate_forecast"])
                self.assertEqual(result["met_ids"], ["bootstrap"])
                self.assertEqual(result["first_missed"], ["old-quiet"])
        self.assertEqual(predict(dict(quiet, arm="native"))["dispatch_tick"], 3)
        self.assertEqual(predict(dict(quiet, arm="periodic", urgent=False, ack_delay=1))["all_met"],
                         True)

    def test_all_tied_first_misses_and_intact_control(self):
        denied = predict(dict(BASE, grant=False, urgent=False))
        self.assertEqual(denied["first_missed"], ["new-quiet", "new-report", "old-quiet", "old-report"])
        intact = predict(dict(BASE, world="intact", grant=False, reporting=False,
                              arm="silenced", ack_delay=1))
        self.assertTrue(intact["all_met"])
        self.assertEqual(intact["first_missed"], [])
        self.assertEqual(intact["ack_tick"], 2)


if __name__ == "__main__":
    unittest.main()
