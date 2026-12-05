"""Unit tests for the HA2-T2 stress lab (safe under `python3 -B -O`: no bare asserts).

Run from the repository root:
    python3 -B -O -m unittest discover -s experiments/aesthetic-cognition-mirror-lab/t2_taste_community -v
"""

from __future__ import annotations

import ast
import hashlib
import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
import sim  # noqa: E402

SPEC = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
UNIT_SEEDS = list(SPEC["seeds"]["dev_unit_test_seeds_disjoint"])


class SeedDiscipline(unittest.TestCase):
    def test_seed_blocks_disjoint(self) -> None:
        n = int(SPEC["n_per_arm"])
        held = set(range(SPEC["seeds"]["held_out_start"], SPEC["seeds"]["held_out_start"] + n))
        cal = set(
            range(SPEC["seeds"]["calibration_start"], SPEC["seeds"]["calibration_start"] + SPEC["seeds"]["calibration_n"])
        )
        unit = set(UNIT_SEEDS)
        self.assertEqual(held, set(range(75201, 75281)))
        self.assertEqual(unit, {98201, 98202, 98203, 98204})
        self.assertFalse(held & cal)
        self.assertFalse(held & unit)
        self.assertFalse(cal & unit)


class Readouts(unittest.TestCase):
    """The shared readouts mirror the Lean definitions."""

    def test_top_voted_earliest_wins_ties_and_empty_is_zero(self) -> None:
        votes = {1: 5.0, 2: 5.0, 3: 9.0}.get
        self.assertEqual(sim.top_voted(votes, [1, 2]), 1)
        self.assertEqual(sim.top_voted(votes, [1, 2, 3]), 3)
        self.assertEqual(sim.top_voted(votes, []), 0)

    def test_diversity_lead_and_residual(self) -> None:
        self.assertEqual(sim.style_diversity([4, 4, 7]), 2)
        self.assertEqual(sim.style_diversity([]), 0)
        self.assertEqual(sim.lead_style([]), 0)
        self.assertEqual(sim.lead_style([9, 1]), 9)
        self.assertEqual(sim.novelty_residual(3, 3), 0)
        self.assertEqual(sim.novelty_residual(3, 4), 1)

    def test_diagonal_pair_has_two_styles(self) -> None:
        # Lean `tc_diversity_pair`: styleDiversity [a + 1, a] = 2 for every a.
        for a in range(50):
            self.assertEqual(sim.style_diversity([a + 1, a]), 2)


class FourRegimeCycle(unittest.TestCase):
    """H-T2-1 mirrors `cultural_four_regime_cycle_inhabited` and `kitsch_exits_only_by_costly_diagonal_lift`."""

    def test_lift_arm_runs_the_cycle(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_cycle(s, "WithDiagonalLift")
            self.assertTrue(r["avant_fails_consensus"])
            self.assertTrue(r["full_cycle"], r["visited"])
            self.assertTrue(r["exits_paid"])
            self.assertTrue(r["sustained_recovery"])

    def test_no_lift_arm_never_recovers(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_cycle(s, "NoDiagonalLift")
            self.assertTrue(r["reached_kitsch"])
            self.assertFalse(r["sustained_recovery"])
            self.assertEqual(r["kitsch_exits"], 0)


class PopularityCollapse(unittest.TestCase):
    """H-T2-2 mirrors `popularity_imitation_collapses_canon_to_kitsch`."""

    def test_popularity_collapses_and_exhausts(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_popularity(s, "PopularityFollower")
            self.assertTrue(r["collapsed_from_step1"])
            self.assertTrue(r["monotone"])
            self.assertTrue(r["exhausted"])
            self.assertTrue(r["reserve_never_below_start"])

    def test_costly_diagonal_stays_plural(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_popularity(s, "CostlyDiagonal")
            self.assertFalse(r["collapsed_from_step1"])
            self.assertTrue(r["plural_all"])
            self.assertTrue(r["novelty_all"])


class CostlyCanon(unittest.TestCase):
    """H-T2-3 mirrors `costly_signal_and_diagonal_lift_preserves_plural_canon` and its premise."""

    def test_fitting_cost_keeps_viable_plural_canon(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_canon(s, "CostFitsHeadroom")
            self.assertTrue(r["plural_viable_all"])
            self.assertTrue(r["novelty_all"])
            self.assertEqual(r["fallback_rounds"], 0)

    def test_exceeding_cost_falls_into_kitsch(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_canon(s, "CostExceedsHeadroom")
            self.assertFalse(r["plural_viable_all"])
            self.assertTrue(r["collapsed_any"])
            self.assertGreater(r["fallback_rounds"], 0)


class HypeWall(unittest.TestCase):
    """H-T2-4 mirrors `popularity_consensus_blind_to_hype_bubble` and `grounded_probe_separates_hype_bubble`."""

    def test_surface_judges_never_separate(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_hype(s, "SurfaceJudges")
            self.assertGreater(r["n_judges"], 60)
            self.assertFalse(r["any_separates"])
            self.assertFalse(r["correct_both"])

    def test_grounding_probe_separates(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_hype(s, "GroundingProbe")
            self.assertTrue(r["correct_both"])


class WallT2(unittest.TestCase):
    def test_threshold_shrinks_with_sample_size(self) -> None:
        self.assertGreater(sim.monitor_threshold(12), sim.monitor_threshold(400))
        self.assertGreater(sim.monitor_threshold(400), 1.0)

    def test_hype_is_overdispersed_at_large_sample(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_wall(s, "LargeSampleMonitor")
            self.assertGreater(r["index_hype"], r["index_genuine"])

    def test_cost_paying_sybil_passes_probe(self) -> None:
        for s in UNIT_SEEDS:
            self.assertTrue(sim.run_wall(s, "CostPayingSybil")["hype_passes"])


class Statistics(unittest.TestCase):
    def test_fisher_extremes(self) -> None:
        self.assertLess(sim.fisher_one_sided(80, 80, 0, 80), 1e-10)
        self.assertGreater(sim.fisher_one_sided(40, 80, 40, 80), 0.4)
        self.assertAlmostEqual(sim.fisher_one_sided(0, 80, 80, 80), 1.0)


class FreezeAndResults(unittest.TestCase):
    def test_frozen_hashes_match(self) -> None:
        self.assertNotEqual(SPEC["version"], "draft")
        for name, digest in SPEC["frozen_file_sha256"].items():
            self.assertEqual(hashlib.sha256((HERE / name).read_bytes()).hexdigest(), digest, name)

    def test_lean_anchors_named(self) -> None:
        anchors = SPEC["lean_anchors"]
        self.assertIsNone(anchors["WALL-T2"])
        for key in ("H-T2-1", "H-T2-2", "H-T2-3", "H-T2-4"):
            for name in anchors[key]:
                self.assertTrue(name.startswith("AestheticCognitionMirror."), name)

    def test_results_reproduce_from_held_out_seeds(self) -> None:
        path = HERE / "results.json"
        self.assertTrue(path.is_file(), "results.json missing: run run_lab.py first")
        stored = json.loads(path.read_text(encoding="utf-8"))
        n = int(SPEC["n_per_arm"])
        seeds = run_lab.seed_block(int(SPEC["seeds"]["held_out_start"]), n)
        self.assertEqual(stored["seeds"], seeds)
        summary = run_lab.summarize(run_lab.collect(seeds))
        verdicts = run_lab.evaluate(summary, SPEC, n)
        self.assertEqual(json.loads(json.dumps(summary)), stored["summary"])
        self.assertEqual(
            {k: v["verdict"] for k, v in verdicts.items()},
            {k: v["verdict"] for k, v in stored["verdicts"].items()},
        )


class Hygiene(unittest.TestCase):
    def test_no_bare_asserts_and_no_absolute_user_paths(self) -> None:
        marker = "/" + "Users" + "/"
        for path in sorted(HERE.iterdir()):
            if path.suffix not in (".py", ".md", ".json"):
                continue
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(marker, text, path.name)
            if path.suffix == ".py":
                tree = ast.parse(text, filename=path.name)
                bare = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
                self.assertEqual(bare, [], path.name)


if __name__ == "__main__":
    unittest.main()
