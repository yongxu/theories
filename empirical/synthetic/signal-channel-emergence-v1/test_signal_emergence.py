"""author-built-synthetic: Fast unit tests for sim_emergence.py and sim_noc_routing.py.

Tag: author-built-synthetic
Pure Python 3 stdlib only. Zero bare `assert` statements (safe under `python3 -B -O`).
"""

from __future__ import annotations

import ast
import math
import pathlib
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import sim_emergence as em
import sim_noc_routing as noc


class TestRepoHygiene(unittest.TestCase):
    def test_zero_bare_asserts_and_stdlib_only(self) -> None:
        stdlib = set(sys.stdlib_module_names)
        local_mods = {"sim_emergence", "sim_noc_routing"}
        for fname in ("sim_emergence.py", "sim_noc_routing.py", "test_signal_emergence.py"):
            path = HERE / fname
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert found in {fname}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        self.assertIn(top, stdlib | local_mods, f"Non-stdlib import {top} in {fname}")
                elif isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".")[0]
                    self.assertIn(top, stdlib | local_mods, f"Non-stdlib import {top} in {fname}")

    def test_zero_observer_labels_inside_stage_b_dynamics(self) -> None:
        src = (HERE / "sim_emergence.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        forbidden = {
            "minimal_baseline",
            "diffuse_minimal",
            "paracrine_multimol",
            "wired_sparse_reuse",
            "wired_plus_modulator",
            "diffuse_plus_modulator",
            "redundant_decentralized",
            "wired_distinct_ligands",
        }
        dynamics_funcs = {"_compute_energy_ledger", "evaluate_organism", "_mutate_genome", "evolve_stage_b"}
        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef) and node.name in dynamics_funcs:
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Constant) and isinstance(sub.value, str):
                        self.assertNotIn(
                            sub.value,
                            forbidden,
                            f"Architecture label {sub.value!r} leaked into {node.name}",
                        )


class TestStageA(unittest.TestCase):
    def test_split_pays_iff_and_overhead_barrier(self) -> None:
        xs, ws = em.make_stage_a_cues(dim=1, spread=0.8)
        var = em.max_directional_variance(xs, ws)
        # Below threshold: 2 * beta * var < 1
        beta_lo = 0.4 / var
        self.assertLess(2.0 * beta_lo * var, 1.0)
        for eps in (0.01, 0.05, 0.1, 0.3, 0.6):
            self.assertGreaterEqual(em.exact_split_delta_loss(xs, ws, beta_lo, eps, c0=0.0), 0.0)

        # Above threshold: 2 * beta * var > 1
        beta_hi = 1.5 / var
        self.assertGreater(2.0 * beta_hi * var, 1.0)
        self.assertLess(em.exact_split_delta_loss(xs, ws, beta_hi, 0.1, c0=0.0), 0.0)

        # Positive overhead blocks small splits while allowing large splits
        c0 = 0.05
        self.assertGreater(em.exact_split_delta_loss(xs, ws, beta_hi, 0.02, c0=c0), 0.0)
        self.assertLess(em.exact_split_delta_loss(xs, ws, beta_hi, 0.6, c0=c0), 0.0)

    def test_duplicate_sits_on_exact_neutral_saddle(self) -> None:
        xs, ws = em.make_stage_a_cues(dim=1, spread=0.8)
        beta = 2.5
        c0 = 0.03
        g1 = [((0.0,), (0.0,))]
        g2 = [((0.0,), (0.0,)), ((0.0,), (0.0,))]
        l1 = em.evaluate_stage_a_genome(g1, xs, ws, beta, c0)
        l2 = em.evaluate_stage_a_genome(g2, xs, ws, beta, c0)
        self.assertAlmostEqual(l2 - l1, c0, places=12)

    def test_determinism_and_shuffled_null(self) -> None:
        cfg = em.StageAConfig(n_e=24, c0=0.02, beta=3.0, n_generations=35, seed=7)
        r1 = em.run_stage_a_trial(cfg)
        r2 = em.run_stage_a_trial(cfg)
        self.assertEqual(r1["tag"], "author-built-synthetic")
        self.assertEqual(r1["mean_loss"], r2["mean_loss"])
        self.assertEqual(r1["k_hist"], r2["k_hist"])

        sweep = em.stage_a_sweep(
            n_e_values=(12, 36),
            c0_values=(0.01, 0.08),
            beta=3.0,
            n_generations=30,
            n_replicates=1,
            include_shuffled_null=True,
            base_seed=50,
        )
        self.assertEqual(sweep["tag"], "author-built-synthetic")
        self.assertEqual(len(sweep["sweep"]), 4)
        self.assertEqual(len(sweep["shuffled_null"]), 4)


class TestStageB(unittest.TestCase):
    def test_energy_conservation_and_regimes(self) -> None:
        regimes = em.default_regimes()
        expected = {
            "unicellular_micro",
            "small_paracrine",
            "large_sessile_plant",
            "large_motile_animal",
            "nonstationary_motile",
            "starvation_crash",
            "high_lesion",
        }
        self.assertEqual(set(regimes.keys()), expected)

        cfg = regimes["large_motile_animal"]
        g = em.OrganismGenome(
            ligands=((0.2, 0.2),),
            receptors=tuple((0.2, 0.2) for _ in range(cfg.n_cells)),
            broadcasts=(em.BroadcastLink(0, 0, 0.5),),
            wires=(
                em.WireLink(0, 3, 0, 2.0),
                em.WireLink(1, 4, 0, -2.0),
                em.WireLink(2, 5, 0, 2.0),
            ),
            cell_gain=tuple(2.0 for _ in range(cfg.n_cells)),
            cell_mod_gain=tuple(0.0 for _ in range(cfg.n_cells)),
            cell_bias=tuple(0.0 for _ in range(cfg.n_cells)),
            mod_emit=0.0,
        )
        ev = em.evaluate_organism(g, cfg, rng_seed=0)
        parts = ev["e_mol"] + ev["e_emit"] + ev["e_wire_basal"] + ev["e_spike"] + ev["e_mod"]
        self.assertAlmostEqual(ev["e_total"], parts, places=12)
        self.assertEqual(em.classify_genome_post_hoc(g), "wired_sparse_reuse")

    def test_physical_controls_and_post_hoc_labels(self) -> None:
        regimes = em.default_regimes()
        animal = regimes["large_motile_animal"]
        wired = em.OrganismGenome(
            ligands=((0.5, 0.5),),
            receptors=tuple((0.5, 0.5) for _ in range(animal.n_cells)),
            broadcasts=(),
            wires=(
                em.WireLink(0, 3, 0, 2.5),
                em.WireLink(1, 4, 0, 2.5),
                em.WireLink(2, 5, 0, 2.5),
            ),
            cell_gain=tuple(2.0 for _ in range(animal.n_cells)),
            cell_mod_gain=tuple(0.0 for _ in range(animal.n_cells)),
            cell_bias=tuple(0.0 for _ in range(animal.n_cells)),
            mod_emit=0.0,
        )

        # 1. Rewired-axon control degrades score while preserving wire count
        rew = em.control_rewired_axons(wired, animal, seed=9)
        self.assertEqual(rew["n_wires"], 3)
        self.assertGreater(rew["task_score_drop"], 0.2)

        # 2. Equal-energy broadcast control keeps 0 private wires
        eq_bc = em.control_equal_energy_broadcast(wired, animal, seed=9)
        self.assertGreater(eq_bc["wire_atp_reallocated"], 0.0)
        self.assertLess(eq_bc["equal_energy_broadcast"]["hit_rate"], rew["original"]["hit_rate"])

        # 3. Slow-actuator control blocks ALL deadlines (hit_rate == 0)
        slow_cfg = em.RegimeConfig(**{**animal.__dict__, "t_act": animal.m_deadline + 0.3})
        slow_ev = em.evaluate_organism(wired, slow_cfg)
        self.assertEqual(slow_ev["hit_rate"], 0.0)

        # 4. Modulator capture hijacks modulator-dependent organism
        ns = regimes["nonstationary_motile"]
        mod_org = em.OrganismGenome(
            ligands=((0.5, 0.5),),
            receptors=tuple((0.5, 0.5) for _ in range(ns.n_cells)),
            broadcasts=(),
            wires=(
                em.WireLink(0, 3, 0, 2.5),
                em.WireLink(1, 4, 0, 2.5),
                em.WireLink(2, 5, 0, 2.5),
            ),
            cell_gain=tuple(2.0 for _ in range(ns.n_cells)),
            cell_mod_gain=tuple(-4.0 for _ in range(ns.n_cells)),
            cell_bias=tuple(0.0 for _ in range(ns.n_cells)),
            mod_emit=1.0,
        )
        self.assertEqual(em.classify_genome_post_hoc(mod_org), "wired_plus_modulator")
        cap = em.control_modulator_capture(mod_org, ns, spoof_strength=1.0)
        self.assertGreater(cap["clean"]["task_score"], 0.9)
        self.assertGreater(cap["task_score_drop"], 0.3)

        # 5. Shuffled fitness, uniform demand, slow actuator, and Astra #47 controls
        sf = em.control_shuffled_fitness(animal, pop_size=12, n_generations=6, seed=1)
        ud = em.control_uniform_demand(animal, pop_size=12, n_generations=6, seed=2)
        sa = em.control_slow_actuator(animal, pop_size=12, n_generations=6, seed=3)
        nc = em.control_no_comm(wired, animal, seed=4)
        cb = em.control_constant_broadcast(animal, seed=5)
        fd = em.control_fixed_decoder(animal, pop_size=12, n_generations=6, seed=6)
        rt = em.control_randomized_timing(wired, animal, n_samples=4, seed=7)
        re = em.control_runaway_excitation(wired, animal, gain_multiplier=4.0, seed=8)
        self.assertEqual(sf["tag"], "author-built-synthetic")
        self.assertTrue(sf["shuffled_fitness"])
        self.assertEqual(ud["tag"], "author-built-synthetic")
        self.assertEqual(sa["tag"], "author-built-synthetic")
        self.assertGreater(nc["task_score_drop"], 0.2)
        self.assertEqual(cb["tag"], "author-built-synthetic")
        self.assertEqual(fd["tag"], "author-built-synthetic")
        self.assertEqual(rt["tag"], "author-built-synthetic")
        self.assertGreater(re["energy_spike"], 0.0)


class TestNoCRouting(unittest.TestCase):
    def test_elmore_crossover_and_energy_conservation(self) -> None:
        sub = noc.SubstrateConfig(n_nodes=16, dim=2, box_side=4.0e-3)
        l_star = sub.l_crossover()
        self.assertAlmostEqual(sub.t_rc(l_star), sub.t_rep(l_star) - sub.tau0, delta=1e-18)

        msgs = noc.generate_workload(sub, pattern="uniform", n_messages=16, deadline=3.0e-8, seed=10)
        res = noc.run_all_arms(sub, msgs)
        for arm, row in res.items():
            self.assertEqual(row["tag"], "author-built-synthetic")
            self.assertIn("transport_metrics", row)
            self.assertIn("functional_metrics", row)
            s = row["e_wire"] + row["e_tap"] + row["e_router"] + row["e_serdes"] + row["e_filter"] + row["e_static"]
            self.assertAlmostEqual(row["e_total"], s, places=20, msg=f"Energy leak in {arm}")

    def test_hard_cutat_deadline(self) -> None:
        sub = noc.SubstrateConfig(n_nodes=8, dim=2, box_side=5.0e-3)
        msgs = noc.generate_workload(sub, pattern="uniform", n_messages=8, deadline=1.0e-13, seed=1)
        res = noc.run_all_arms(sub, msgs)
        for arm, row in res.items():
            self.assertEqual(row["on_time_bits"], 0, f"{arm} violated hard CutAt deadline")
            self.assertEqual(row["deadline_hit_rate"], 0.0)

    def test_all_five_mandatory_reversal_regimes_and_ctrl_rail(self) -> None:
        regs = noc.reversal_regimes()

        # 1. Small N, short wire -> bus beats noc_mesh on BOTH latency and energy/bit
        s1, w1 = regs["small_n_short_wire"]
        r1 = noc.run_all_arms(s1, w1)
        self.assertLess(r1["bus"]["mean_latency"], r1["noc_mesh"]["mean_latency"])
        self.assertGreater(r1["bus"]["on_time_bits_per_joule"], r1["noc_mesh"]["on_time_bits_per_joule"])

        # 2. 1-to-all global broadcast -> bus crushes noc_mesh
        s2, w2 = regs["global_broadcast"]
        r2 = noc.run_all_arms(s2, w2)
        self.assertGreaterEqual(r2["bus"]["deadline_hit_rate"], r2["noc_mesh"]["deadline_hit_rate"])
        self.assertGreater(r2["bus"]["on_time_bits_per_joule"], 5.0 * r2["noc_mesh"]["on_time_bits_per_joule"])
        self.assertLess(r2["bus"]["mean_latency"], r2["noc_mesh"]["mean_latency"])

        # 3. Ultra-sparse, loose deadline, tight E_budget -> tdm beats noc_mesh and fdm
        s3, w3 = regs["sparse_starvation"]
        r3 = noc.run_all_arms(s3, w3)
        self.assertGreater(r3["tdm"]["on_time_bits_per_joule"], r3["noc_mesh"]["on_time_bits_per_joule"])
        self.assertGreater(r3["tdm"]["on_time_bits_per_joule"], r3["fdm"]["on_time_bits_per_joule"])
        self.assertGreater(r3["tdm"]["deadline_hit_rate"], r3["noc_mesh"]["deadline_hit_rate"])

        # 4. High-Rent all-to-all under tight V_max -> noc_mesh inflates & chokes
        s4, w4 = regs["high_rent_congestion"]
        r4_tight = noc.run_noc_mesh(s4, w4)
        s4_free = noc.SubstrateConfig(**{**s4.__dict__, "v_max": math.inf})
        r4_free = noc.run_noc_mesh(s4_free, w4)
        self.assertGreater(r4_tight["inflation_factor"], 1.5)
        self.assertLess(r4_tight["deadline_hit_rate"], r4_free["deadline_hit_rate"])

        # 5. Cheating-physics null control -> static, tap, and inflation vanish
        s5, w5 = regs["cheating_physics_null"]
        r5 = noc.run_all_arms(s5, w5)
        for arm, row in r5.items():
            self.assertEqual(row["e_static"], 0.0, f"{arm} kept static energy in null control")
            self.assertEqual(row["e_tap"], 0.0, f"{arm} kept tap energy in null control")
            self.assertEqual(row["inflation_factor"], 1.0)

        # 6. Non-stationary control-plane check -> noc_ctrl beats noc_mesh on reconfig
        s6, w6 = regs["nonstationary_reconfig"]
        m6 = noc.run_noc_mesh(s6, w6)
        c6 = noc.run_noc_ctrl(s6, w6)
        self.assertLess(c6["reconfig_latency"], m6["reconfig_latency"])
        self.assertLess(c6["reconfig_energy"], m6["reconfig_energy"])

    def test_fdm_endogenous_optimal_k_and_winner_predictors(self) -> None:
        sub = noc.SubstrateConfig(n_nodes=16, dim=2, box_side=2.0e-3, p_ch_static=5.0e-4, eps_xtalk=0.05)
        msgs = noc.generate_workload(sub, pattern="uniform", n_messages=16, deadline=3.0e-8, seed=7)
        fdm_res = noc.run_fdm(sub, msgs)
        self.assertGreaterEqual(fdm_res["optimal_k_ch"], 1)
        self.assertLess(fdm_res["optimal_k_ch"], 16)

        pred = noc.compare_winner_predictors(seed=42)
        self.assertEqual(pred["tag"], "author-built-synthetic")
        self.assertGreater(pred["acc_joint_entropy_deadline"], pred["acc_node_count_only"])


if __name__ == "__main__":
    unittest.main()
