"""Unittest, freeze-integrity, and hygiene suite for Row `SD1` Strategic Struggle Dynamics Lab.

Run:
    PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/strategic-struggle-dynamics-lab -v

Strictly `-B -O` safe: zero bare `assert` statements, zero home-path literals.
"""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim  # noqa: E402

PYTHON_FILES: tuple[str, ...] = ("sim.py", "test_strategic_struggle_lab.py")
ALL_FILES: tuple[str, ...] = (
    "PRE-REGISTRATION.md",
    "sim.py",
    "test_strategic_struggle_lab.py",
    "RESULTS.md",
    "results.json",
)


class HygieneAndFreezeIntegrityTests(unittest.TestCase):
    def test_zero_bare_asserts_and_zero_home_paths(self) -> None:
        needle = "/" + "Users" + "/"
        for fname in PYTHON_FILES:
            src = (HERE / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], f"Bare assert in {fname}: {bare_asserts}")
        for fname in ALL_FILES:
            p = HERE / fname
            self.assertTrue(p.is_file(), f"Missing owned file: {fname}")
            self.assertNotIn(needle, p.read_text(encoding="utf-8"), f"Home path literal in {fname}")

    def test_sim_uses_stdlib_only(self) -> None:
        src = (HERE / "sim.py").read_text(encoding="utf-8")
        tree = ast.parse(src, filename="sim.py")
        imported: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    imported.add(alias.name.split(".")[0])
            elif isinstance(node, ast.ImportFrom) and node.module is not None:
                imported.add(node.module.split(".")[0])
        non_stdlib = sorted(mod for mod in imported if mod not in sys.stdlib_module_names)
        self.assertEqual(non_stdlib, [], f"Non-stdlib imports in sim.py: {non_stdlib}")

    def test_prereg_freeze_and_hashes_match(self) -> None:
        parsed = sim.verify_prereg_config(HERE / "PRE-REGISTRATION.md")
        self.assertEqual(parsed["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(len(sim.DEV_SEEDS), 20)
        self.assertEqual(len(sim.HELD_OUT_SEEDS), 80)
        self.assertEqual(set(sim.DEV_SEEDS) & set(sim.HELD_OUT_SEEDS), set())
        sim_sha = hashlib.sha256((HERE / "sim.py").read_bytes()).hexdigest()
        prereg_text = (HERE / "PRE-REGISTRATION.md").read_text(encoding="utf-8")
        results_md = (HERE / "RESULTS.md").read_text(encoding="utf-8")
        committed = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        self.assertIn(sim_sha, prereg_text)
        self.assertIn(sim_sha, results_md)
        self.assertEqual(committed["sim_py_sha256"], sim_sha)
        self.assertEqual(committed["frozen_config_sha256"], sim.FROZEN_CONFIG_SHA256)


class ReproducibilityAndMechanismTests(unittest.TestCase):
    def test_heldout_deterministic_and_matches_committed_results(self) -> None:
        committed = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        run_a = sim.evaluate_suite(sim.HELD_OUT_SEEDS)
        run_b = sim.evaluate_suite(sim.HELD_OUT_SEEDS)
        self.assertEqual(run_a, run_b)
        run_a["sim_py_sha256"] = committed["sim_py_sha256"]
        self.assertEqual(committed, run_a)
        self.assertEqual(committed["criteria_passed"], 11)
        self.assertEqual(committed["criteria_total"], 11)
        self.assertEqual(committed["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_sd1_coalition_and_empty_core_wall(self) -> None:
        hz = sim.run_sd1_hezong_lianheng("H1_hezong_blocking", 91001)
        lh = sim.run_sd1_hezong_lianheng("H1_lianheng_bribery", 91001)
        self.assertTrue(hz["hegemon_blocked"])
        self.assertFalse(lh["hegemon_blocked"])
        uf = sim.run_sd1_united_front("H1_united_front", 91001)
        mf = sim.run_sd1_united_front("H1_multi_front_dogmatism", 91001)
        self.assertTrue(uf["survived"] and uf["principal_isolated"])
        self.assertTrue(mf["collapsed"])
        wall = sim.run_sd1_empty_core_wall(91001)
        self.assertTrue(wall["unstable"])
        self.assertGreaterEqual(wall["betrayals"], 8)

    def test_sd2_blotto_protracted_and_five_endgames(self) -> None:
        conc = sim.run_sd2_blotto("H2_local_concentration_vs_uniform", 91002)
        unif = sim.run_sd2_blotto("H2_uniform_attacker_vs_uniform", 91002)
        self.assertTrue(conc["attacker_won"] and conc["ratio_flipped"])
        self.assertFalse(unif["attacker_won"])
        pw = sim.run_sd2_protracted_war("H2_protracted_three_stage", 91002)
        pc = sim.run_sd2_protracted_war("WALL_H2_premature_decisive_clash", 91002)
        self.assertEqual(pw["stages_seen"], ["DEFENSE", "STALEMATE", "COUNTEROFFENSIVE"])
        self.assertTrue(pw["victory"] and pw["flipped_attrition"])
        self.assertTrue(pc["collapsed_p"])
        for reg in (
            "ENDGAME_MUTUAL_RUIN",
            "ENDGAME_DEADLOCK",
            "ENDGAME_COLLAPSE",
            "ENDGAME_WINNER_TAKE_ALL",
            "ENDGAME_JOINT_REOPENING",
        ):
            out = sim.run_sd2_five_endgames(reg, 91002)
            self.assertTrue(out["matched"], f"Endgame mismatch: {out}")

    def test_sd3_deception_schelling_and_ooda(self) -> None:
        cheap = sim.run_sd3_deception("H3_cheap_feint_unverified", 91003)
        ver = sim.run_sd3_deception("H3_costly_separating_verification", 91003)
        self.assertGreater(cheap["weak_deception_rate"], 0.80)
        self.assertEqual(ver["weak_deception_rate"], 0.0)
        lock = sim.run_sd3_schelling("H3_schelling_unilateral_commitment", 91003)
        wide = sim.run_sd3_schelling("H3_wide_menu_no_commitment", 91003)
        brink = sim.run_sd3_schelling("WALL_H3_bilateral_brinkmanship", 91003)
        self.assertGreater(lock["mean_defender_payoff"], wide["mean_defender_payoff"])
        self.assertGreaterEqual(brink["ruin_rate"], 0.80)
        fast = sim.run_sd3_ooda_tempo("H3_fast_ooda_preemption", 91003)
        slow = sim.run_sd3_ooda_tempo("H3_matched_slow_tempo", 91003)
        self.assertTrue(fast["fast_dominant"])
        self.assertFalse(slow["fast_dominant"])

    def test_sd4_dragon_slayer_and_blitz_restraint_wall(self) -> None:
        tot = sim.run_sd4_dragon_slayer("H4_totalizing_victory", 91004)
        bnd = sim.run_sd4_dragon_slayer("H4_bounded_victory", 91004)
        self.assertTrue(tot["phase1_won"])
        self.assertGreaterEqual(tot["pre_shock_dashboard"], 0.90)
        self.assertTrue(tot["post_shock_collapsed"])
        self.assertTrue(bnd["phase1_won"])
        self.assertFalse(bnd["post_shock_collapsed"])
        wall_bz = sim.run_sd4_blitz_wall("WALL_BLITZ_RESTRAINT", 91004)
        rap_bz = sim.run_sd4_blitz_wall("H4_blitz_rapid_bounded_defense", 91004)
        self.assertTrue(wall_bz["opening_lost"])
        self.assertFalse(rap_bz["opening_lost"])


if __name__ == "__main__":
    unittest.main()
