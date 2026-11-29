"""AI-written, 29 November 2026. Causality checks without using either validation log."""

from dataclasses import replace
import unittest

from replay import Ridge, Row, candidates, dispatch


class CausalDispatchTest(unittest.TestCase):
    def setUp(self):
        self.rows = [Row(i, i % 100, 0, 20 + i / 10, 20 + i / 20, 50, 20)
                     for i in range(599)]
        temperature = Ridge((0,) * 7, (1,) * 7, (0, 1, 0, 0, 0, 0, 0, 0))
        command = Ridge((0,) * 9, (1,) * 9, (0,) * 8 + (1, 1))
        self.models = {"temperature_ridge": temperature, "fresh_command": command, "delayed_command": command}

    def first_candidate_scores(self):
        origin, scores = candidates(self.rows, self.models)[0][0]
        self.assertEqual(origin, 30)
        return scores

    def test_fresh_and_delayed_command_windows(self):
        before = self.first_candidate_scores()
        self.assertEqual(before["fresh_command"], 30 + 28)
        self.assertEqual(before["delayed_command"], 20 + 18)
        self.rows[30] = replace(self.rows[30], q1=80)
        expected = {**before, "fresh_command": before["fresh_command"] + 60}
        self.assertEqual(self.first_candidate_scores(), expected)
        self.rows[20] = replace(self.rows[20], q1=70)
        expected["delayed_command"] += 60
        self.assertEqual(self.first_candidate_scores(), expected)

    def test_future_changes_do_not_reach_the_origin(self):
        before = self.first_candidate_scores()
        for i in range(31, len(self.rows)):
            self.rows[i] = replace(self.rows[i], q1=99, t1=80, t2=30, setpoint=100)
        self.assertEqual(self.first_candidate_scores(), before)

    def test_dispatch_on_first_crossing_or_last_opportunity(self):
        block = [(30, {"trend": 0.9}), (35, {"trend": -2.0}), (40, {"trend": 3.0})]
        self.assertEqual(dispatch(block, "trend", 2.0), 35)
        self.assertEqual(dispatch(block, "trend", 3.1), 40)


if __name__ == "__main__":
    unittest.main()
