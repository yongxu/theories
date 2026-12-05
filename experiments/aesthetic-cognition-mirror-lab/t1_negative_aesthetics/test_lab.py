"""Unit tests for the HA2-T1 stress lab (safe under `python3 -B -O`: no bare asserts).

Run from the repository root:
    python3 -B -O -m unittest discover -s experiments/aesthetic-cognition-mirror-lab/t1_negative_aesthetics -v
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
        self.assertEqual(held, set(range(75101, 75181)))
        self.assertEqual(unit, {98101, 98102, 98103, 98104})
        self.assertFalse(held & cal)
        self.assertFalse(held & unit)
        self.assertFalse(cal & unit)


class SatiationSandwich(unittest.TestCase):
    """H1 mirrors `satiation_repulsion_escapes_tong_vs_luan`."""

    def test_zero_repulsion_locks_tong(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_satiation(s, "ZeroRepulsion")
            self.assertEqual(r["diversity"], 1)
            self.assertEqual(r["satiation"], sim.H1_STEPS)
            self.assertFalse(r["breached"])

    def test_bounded_repulsion_opens_he(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_satiation(s, "BoundedRepulsion")
            self.assertGreaterEqual(r["diversity"], 2)
            self.assertGreaterEqual(r["min_res"], r["floor"])
            self.assertFalse(r["breached"])

    def test_excess_repulsion_breaches_and_stays_below(self) -> None:
        for s in UNIT_SEEDS:
            r = sim.run_satiation(s, "ExcessRepulsion")
            self.assertGreater(r["rep"], r["headroom"])
            self.assertTrue(r["breached"])
            self.assertTrue(r["breach_persistent"])


class ConsonanceLandscape(unittest.TestCase):
    """H2 mirrors `monotone_consonance_trapped_vs_dissonant_excursion`."""

    def test_landscape_invariants_and_direct_path_draw(self) -> None:
        for s in UNIT_SEEDS:
            land = sim.make_landscape(sim.rng_for("unit", "land", s))
            v = land["values"]
            peak, start = land["peak_site"], land["plateau_start"]
            barrier = v[peak + 1:start]
            self.assertLess(max(barrier), land["peak_value"])
            self.assertEqual(min(barrier), land["peak_value"] - land["depth"])
            self.assertGreater(land["plateau_value"], land["peak_value"])
            direct = sum(max(0, v[i] - v[i + 1]) for i in range(peak, start))
            self.assertEqual(direct, land["depth"])

    def test_monotone_never_crosses(self) -> None:
        for s in UNIT_SEEDS:
            self.assertFalse(sim.run_landscape(s, "MonotoneClimber")["crossed"])

    def test_unfunded_never_crosses_and_funded_keeps_floor(self) -> None:
        for s in UNIT_SEEDS:
            u = sim.run_landscape(s, "UnfundedExcursion")
            self.assertLess(u["budget"], u["depth"])
            self.assertFalse(u["crossed"])
            f = sim.run_landscape(s, "FundedExcursion")
            self.assertGreaterEqual(f["budget"], f["depth"])
            self.assertTrue(f["floor_kept"])


class TraumaMargin(unittest.TestCase):
    """H3 mirrors `excursion_exceeding_headroom_causes_irreversible_trauma`."""

    def test_exact_line_exhaustive(self) -> None:
        for floor in range(1, 6):
            for res in range(0, 14):
                for shock in range(0, 14):
                    self.assertEqual(floor + shock <= res, floor <= sim.shock_step(floor, res, shock))

    def test_below_floor_never_recovers(self) -> None:
        for floor in range(1, 6):
            for res in range(0, floor):
                for shock in range(0, 8):
                    self.assertLess(sim.shock_step(floor, res, shock), floor)

    def test_arms_on_unit_seeds(self) -> None:
        for s in UNIT_SEEDS:
            self.assertTrue(sim.run_trauma(s, "SubHeadroomShocks")["always_at_res0"])
            self.assertTrue(sim.run_trauma(s, "OverHeadroomFirstShock")["below_from_first_on"])


class WabiSabiSlack(unittest.TestCase):
    """H4 mirrors `wabi_sabi_asymmetry_preserves_slack_and_open_future`."""

    def test_three_arms(self) -> None:
        for s in UNIT_SEEDS:
            w = sim.run_craft(s, "WabiSabi")
            self.assertTrue(w["survived"])
            self.assertGreater(w["cocreation_rate"], 0.0)
            d = sim.run_craft(s, "DeadPerfection")
            self.assertEqual(d["cocreation_rate"], 0.0)
            c = sim.run_craft(s, "ChaoticBreakdown")
            self.assertFalse(c["survived"])


class WallT1(unittest.TestCase):
    def test_plan_is_within_headroom(self) -> None:
        for s in UNIT_SEEDS:
            for arm in sim.WALL_ARMS:
                r = sim.run_wall(s, arm)
                self.assertLess(r["planned"], r["headroom"])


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
