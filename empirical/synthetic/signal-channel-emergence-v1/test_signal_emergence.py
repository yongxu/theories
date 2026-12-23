"""author-built-synthetic: Behavioral falsifier tests for sim_emergence.py and sim_noc_routing.py.

Tag: author-built-synthetic
Pure Python 3 stdlib only (Python >= 3.10). Zero bare `assert` statements (safe under `-O`).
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
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {fname}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        self.assertIn(top, stdlib | local_mods)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    self.assertIn(node.module.split(".")[0], stdlib | local_mods)


class TestStageAFalsifiers(unittest.TestCase):
    def test_genome_evaluator_matches_exact_split_formula_and_critical_boundary(self) -> None:
        xs, ws = em.make_stage_a_cues(dim=1, spread=0.8)
        var = em.max_directional_variance(xs, ws)
        beta_crit = 0.5 / var  # exact 2 * beta * Var == 1.0
        self.assertAlmostEqual(2.0 * beta_crit * var, 1.0, places=12)
        for eps in (0.01, 0.05, 0.1, 0.3):
            self.assertGreater(em.exact_split_delta_loss(xs, ws, beta_crit, eps, c0=0.0), 0.0)

        beta_hi = 1.5 / var
        f0 = em.evaluate_stage_a_genome([((0.0,), (0.0,), 1.0)], xs, ws, beta_hi, c0=0.0)
        for eps in (0.05, 0.25, 0.55):
            feps = em.evaluate_stage_a_genome([((-eps,), (-eps,), 0.5), ((eps,), (eps,), 0.5)], xs, ws, beta_hi, c0=0.0)
            self.assertAlmostEqual(feps - f0, em.exact_split_delta_loss(xs, ws, beta_hi, eps, c0=0.0), places=12)

        # Positive overhead blocks small splits while allowing large splits
        self.assertGreater(em.exact_split_delta_loss(xs, ws, beta_hi, 0.02, c0=0.05), 0.0)
        self.assertLess(em.exact_split_delta_loss(xs, ws, beta_hi, 0.60, c0=0.05), 0.0)

    def test_unequal_k2_duplicate_sits_on_exact_neutral_saddle(self) -> None:
        import random
        xs, ws = em.make_stage_a_cues(dim=1, spread=0.8)
        beta = 3.0
        c0 = 0.005
        # Unequal 2-channel parent with unequal prior weights!
        parent = [((-0.4,), (-0.35,), 0.3), ((0.5,), (0.45,), 0.7)]
        dup = em._duplicate_channel(parent, 1, jitter=0.0, rng=random.Random(0))
        l_p = em.evaluate_stage_a_genome(parent, xs, ws, beta, c0)
        l_d = em.evaluate_stage_a_genome(dup, xs, ws, beta, c0)
        self.assertAlmostEqual(l_d - l_p, c0, places=12)

    def test_loss_based_emergence_defeats_shuffled_null(self) -> None:
        sw = em.stage_a_sweep(
            n_e_values=(60,),
            c0_values=(0.005,),
            beta=4.0,
            s_scale=2.0,
            n_generations=120,
            n_replicates=3,
            include_shuffled_null=True,
            base_seed=400,
        )
        sel = sw["sweep"][0]
        nul = sw["shuffled_null"][0]
        self.assertIn("ne_s_c0", sel)
        self.assertIn("ne_s_c0", nul)
        self.assertGreater(sel["emergence_rate"], nul["emergence_rate"])
        self.assertEqual(nul["emergence_rate"], 0.0)


class TestStageBFalsifiers(unittest.TestCase):
    def test_bias_only_silent_genome_scores_exact_chance(self) -> None:
        regimes = em.default_regimes()
        for name, cfg in regimes.items():
            silent = em.OrganismGenome(
                ligands=((0.5, 0.5),),
                receptors=tuple((0.5, 0.5) for _ in range(cfg.n_cells)),
                broadcasts=(),
                wires=(),
                cell_gain=tuple(0.0 for _ in range(cfg.n_cells)),
                cell_mod_gain=tuple(0.0 for _ in range(cfg.n_cells)),
                cell_bias=tuple(1.5 if i % 2 == 0 else -1.5 for i in range(cfg.n_cells)),
                mod_emit=0.0,
            )
            ev = em.evaluate_organism(silent, cfg, rng_seed=0)
            self.assertAlmostEqual(ev["task_score"], 0.5, places=6, msg=f"Bias shortcut leaked in {name}")
            self.assertEqual(ev["hit_rate"], 0.0)

    def test_hidden_context_invariance_and_physical_modulator_delay(self) -> None:
        ns = em.default_regimes()["nonstationary_motile"]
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
            cell_mod_gain=tuple(-6.0 for _ in range(ns.n_cells)),
            cell_bias=tuple(0.0 for _ in range(ns.n_cells)),
            mod_emit=1.2,
        )
        # Swap ONLY hidden_label; keep physical env_mod_cue identical!
        t_a = [em.TaskEvent(src=0, dst=3, cue=1.0, target=1.0, env_mod_cue=0.0, hidden_label=0)]
        t_b = [em.TaskEvent(src=0, dst=3, cue=1.0, target=1.0, env_mod_cue=0.0, hidden_label=99)]
        ev_a = em.evaluate_organism(mod_org, ns, tasks_override=t_a)
        ev_b = em.evaluate_organism(mod_org, ns, tasks_override=t_b)
        self.assertEqual(ev_a, ev_b)

        # Physical modulator delay: when mod_deadline is too short for d^2/D_mod, modulation fails!
        t_ctx = [em.TaskEvent(src=0, dst=3, cue=1.0, target=-1.0, env_mod_cue=1.0)]
        slow_mod_cfg = em.RegimeConfig(**{**ns.__dict__, "mod_deadline": 0.01})
        ev_fast_mod = em.evaluate_organism(mod_org, ns, tasks_override=t_ctx)
        ev_slow_mod = em.evaluate_organism(mod_org, slow_mod_cfg, tasks_override=t_ctx)
        self.assertGreater(ev_fast_mod["task_score"], 0.8)
        self.assertLess(ev_slow_mod["task_score"], 0.2)

    def test_wire_obeys_receptor_affinity_and_independent_energy_ledger(self) -> None:
        animal = em.default_regimes()["large_motile_animal"]
        matched = em.OrganismGenome(
            ligands=((0.1, 0.1),),
            receptors=tuple((0.1, 0.1) for _ in range(animal.n_cells)),
            broadcasts=(),
            wires=(em.WireLink(0, 3, 0, 2.0),),
            cell_gain=tuple(2.0 for _ in range(animal.n_cells)),
            cell_mod_gain=tuple(0.0 for _ in range(animal.n_cells)),
            cell_bias=tuple(0.0 for _ in range(animal.n_cells)),
            mod_emit=0.0,
        )
        mismatched = em.OrganismGenome(**{**matched.__dict__, "receptors": tuple((0.9, 0.9) for _ in range(animal.n_cells))})
        t_one = [em.TaskEvent(src=0, dst=3, cue=1.0, target=1.0)]
        ev_match = em.evaluate_organism(matched, animal, tasks_override=t_one)
        ev_mis = em.evaluate_organism(mismatched, animal, tasks_override=t_one)
        self.assertGreater(ev_match["task_score"], 0.9)
        self.assertAlmostEqual(ev_mis["task_score"], 0.5, places=4)

        # Independent hand-calculated 1-link ATP ledger (diameter = span_l = 2.5)
        expected_e_mol = animal.e_mol
        expected_e_wire = animal.e_wire_fixed + animal.e_wire_per_len * 2.5
        expected_e_spike = animal.e_spike * 2.5 * (0.25 + 0.5 * 2.0)
        self.assertAlmostEqual(ev_match["e_total"], expected_e_mol + expected_e_wire + expected_e_spike, places=12)

        # Drift divisor invariance: e_spike identical between stationary and drift_active=True!
        ns = em.default_regimes()["nonstationary_motile"]
        ev_ns = em.evaluate_organism(matched, ns, tasks_override=t_one)
        self.assertAlmostEqual(ev_ns["e_spike"], ev_match["e_spike"], places=12)

    def test_controls_energy_equality_and_behavioral_effects(self) -> None:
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

        # Exact equal-energy broadcast (zero double-spending!)
        eq_bc = em.control_equal_energy_broadcast(wired, animal, seed=9)
        self.assertAlmostEqual(eq_bc["budget_residual"], 0.0, places=9)

        # Rewired axons change endpoints and hurt task score
        rew = em.control_rewired_axons(wired, animal, seed=9)
        self.assertTrue(rew["endpoints_changed"])
        self.assertGreater(rew["task_score_drop"], 0.3)

        # Cue-independent constant broadcast scores chance on balanced private tasks
        cb = em.control_constant_broadcast(animal, dose=1.0, seed=5)
        self.assertAlmostEqual(cb["constant_broadcast"]["task_score"], 0.5, places=6)

        # Runaway excitation spikes energy AND drops fitness steeply!
        re = em.control_runaway_excitation(wired, animal, gain_multiplier=8.0, seed=8)
        self.assertGreater(re["energy_spike"], 5.0)
        self.assertGreater(re["fitness_drop"], 0.4)

        # Uniform demand incurs zero false broadcast crosstalk
        plant = regimes["large_sessile_plant"]
        uni_bc = em.OrganismGenome(
            ligands=((0.5, 0.5),),
            receptors=tuple((0.5, 0.5) for _ in range(plant.n_cells)),
            broadcasts=(em.BroadcastLink(0, 0, 1.5),),
            wires=(),
            cell_gain=tuple(2.0 for _ in range(plant.n_cells)),
            cell_mod_gain=tuple(0.0 for _ in range(plant.n_cells)),
            cell_bias=tuple(0.0 for _ in range(plant.n_cells)),
            mod_emit=0.0,
        )
        self.assertEqual(em.evaluate_organism(uni_bc, plant)["crosstalk_load"], 0.0)


class TestNoCRoutingFalsifiers(unittest.TestCase):
    def test_elmore_crossover_and_exact_cutat_boundary(self) -> None:
        sub = noc.SubstrateConfig(n_nodes=16, dim=2, box_side=4.0e-3)
        l_star = sub.l_crossover_zero_overhead()
        self.assertAlmostEqual(sub.t_rc(l_star), sub.t_rep(l_star) - sub.tau0, delta=1e-18)

        # Strict `<` deadline boundary triple around exact arrival time of bus
        msg = noc.Message(msg_id=0, src=0, dsts=(1,), n_bits=64, t_emit=0.0, t_dl=1.0)
        base_res = noc.run_bus(sub, [msg])
        t_arr = base_res["mean_latency"]
        eps = 1.0e-14
        hit = noc.run_bus(sub, [noc.Message(0, 0, (1,), 64, 0.0, t_arr + eps)])
        eq_miss = noc.run_bus(sub, [noc.Message(0, 0, (1,), 64, 0.0, t_arr)])
        late_miss = noc.run_bus(sub, [noc.Message(0, 0, (1,), 64, 0.0, t_arr - eps)])
        self.assertEqual(hit["on_time_bits"], 64)
        self.assertEqual(eq_miss["on_time_bits"], 0)
        self.assertEqual(late_miss["on_time_bits"], 0)

    def test_tdm_non_overlap_dark_silicon_and_repeated_transitions(self) -> None:
        # 1. TDM single serial resource must NOT overlap two simultaneous messages
        sub = noc.SubstrateConfig(n_nodes=8, dim=2, box_side=1.0e-3, serial_bw_bps=1.0e10)
        m0 = noc.Message(0, 0, (1,), 64, 0.0, 1.0e-6)
        m1 = noc.Message(1, 2, (3,), 64, 0.0, 1.0e-6)
        r_single = noc.run_tdm(sub, [m0])
        r_pair = noc.run_tdm(sub, [m0, m1])
        slot_dur = (64 + 3) / 1.0e10
        # Mean latency of 2 simultaneous msgs must be >= single + 0.5 * slot_dur
        self.assertGreaterEqual(r_pair["mean_latency"], r_single["mean_latency"] + 0.5 * slot_dur - 1e-15)

        # 2. Dark-silicon throttling rejects a single unaffordable message!
        tight = noc.SubstrateConfig(n_nodes=8, dim=2, box_side=5.0e-3, e_budget=1.0e-13, p_static_scale=0.0)
        one_msg = [noc.Message(0, 0, (7,), 64, 0.0, 1.0e-6)]
        for fn in (noc.run_bus, noc.run_tdm, noc.run_noc_mesh):
            res = fn(tight, one_msg)
            self.assertEqual(res["on_time_bits"], 0)
            self.assertEqual(res["throttled_dark_silicon_frac"], 1.0)
            self.assertLessEqual(res["e_total"], tight.e_budget + 1e-24)

        # 3. Repeated transition `0 -> 1 -> 0` counts as 2 switches and charges energy on ALL arms
        seq = [
            noc.Message(0, 0, (1,), 64, 0.0, 1.0e-6, regime_id=0),
            noc.Message(1, 0, (2,), 64, 1.0e-7, 1.0e-6, regime_id=1),
            noc.Message(2, 0, (1,), 64, 2.0e-7, 1.0e-6, regime_id=0),
        ]
        all_r = noc.run_all_arms(sub, seq, fdm_k_ch=2)
        for arm, row in all_r.items():
            self.assertGreater(row["reconfig_energy"], 0.0, f"{arm} did not charge 0->1->0 reconfig")
            self.assertGreater(row["reconfig_latency"], 0.0, f"{arm} missing reconfig latency")

    def test_non_rectangular_mesh_complete_and_dynamic_filter_kept(self) -> None:
        s8 = noc.SubstrateConfig(n_nodes=8, dim=2, box_side=1.0e-3)
        shape = noc._grid_shape(8, 2)
        self.assertEqual(shape[0] * shape[1], 8)  # 4x2 complete grid, zero missing routers!

        s_null = noc.SubstrateConfig(n_nodes=8, dim=2, box_side=2.0e-3, p_static_scale=0.0, c_tap=0.0)
        msgs = noc.generate_workload(s_null, pattern="uniform", n_messages=8, deadline=3.0e-8, seed=1)
        fdm_null = noc.run_fdm(s_null, msgs, k_ch=2)
        self.assertEqual(fdm_null["e_static"], 0.0)
        self.assertGreater(fdm_null["e_filter"], 0.0)  # dynamic e_filter NOT erased by p_static_scale!

    def test_all_seven_reversal_regimes_including_mesh_wins(self) -> None:
        regs = noc.reversal_regimes()

        # 1. Small N, short wire -> bus beats noc_mesh on BOTH latency & energy/bit
        s1, w1 = regs["small_n_short_wire"]
        r1 = noc.run_all_arms(s1, w1)
        self.assertLess(r1["bus"]["mean_latency"], r1["noc_mesh"]["mean_latency"])
        self.assertGreater(r1["bus"]["on_time_bits_per_joule"], r1["noc_mesh"]["on_time_bits_per_joule"])

        # 2. Global broadcast -> bus crushes noc_mesh AND beats fdm!
        s2, w2 = regs["global_broadcast"]
        r2 = noc.run_all_arms(s2, w2)
        self.assertGreater(r2["bus"]["on_time_bits_per_joule"], 5.0 * r2["noc_mesh"]["on_time_bits_per_joule"])
        self.assertGreaterEqual(r2["bus"]["deadline_hit_rate"], r2["fdm"]["deadline_hit_rate"])

        # 3. Sparse starvation -> tdm beats noc_mesh AND fdm (repeaters billed honestly!)
        s3, w3 = regs["sparse_starvation"]
        r3 = noc.run_all_arms(s3, w3)
        self.assertGreater(r3["tdm"]["on_time_bits_per_joule"], r3["noc_mesh"]["on_time_bits_per_joule"])
        self.assertGreater(r3["tdm"]["on_time_bits_per_joule"], r3["fdm"]["on_time_bits_per_joule"])

        # 4. Concurrent saturating LOCAL traffic -> wormhole noc_mesh genuinely WINS!
        s4, w4 = regs["mesh_wins_high_load"]
        r4 = noc.run_all_arms(s4, w4)
        self.assertGreater(r4["noc_mesh"]["deadline_hit_rate"], r4["bus"]["deadline_hit_rate"])
        self.assertGreater(r4["noc_mesh"]["deadline_hit_rate"], r4["tdm"]["deadline_hit_rate"])
        self.assertGreater(r4["noc_mesh"]["on_time_bits_per_joule"], r4["fdm"]["on_time_bits_per_joule"])

        # 5. High-Rent long-range under tight V_max -> inflation chokes hit rate
        s5, w5 = regs["high_rent_congestion"]
        r5_tight = noc.run_noc_mesh(s5, w5)
        r5_free = noc.run_noc_mesh(noc.SubstrateConfig(**{**s5.__dict__, "v_max": math.inf}), w5)
        self.assertGreater(r5_tight["inflation_factor"], 1.5)
        self.assertLess(r5_tight["deadline_hit_rate"], r5_free["deadline_hit_rate"])

        # 6. Cheating-physics null -> static, tap, and inflation vanish
        s6, w6 = regs["cheating_physics_null"]
        r6 = noc.run_all_arms(s6, w6)
        for arm, row in r6.items():
            self.assertEqual(row["e_static"], 0.0)
            self.assertEqual(row["e_tap"], 0.0)
            self.assertEqual(row["inflation_factor"], 1.0)

        # 7. Non-stationary real permutation shifts -> noc_ctrl beats noc_mesh on reconfig
        s7, w7 = regs["nonstationary_reconfig"]
        m7 = noc.run_noc_mesh(s7, w7)
        c7 = noc.run_noc_ctrl(s7, w7)
        self.assertLess(c7["reconfig_latency"], m7["reconfig_latency"])
        self.assertLess(c7["reconfig_energy"], m7["reconfig_energy"])

    def test_fdm_interior_optimum_and_predictor_properties(self) -> None:
        # Interior optimum: 1 < K* < k_max under moderate upkeep & parallel demand
        sub = noc.SubstrateConfig(
            n_nodes=16,
            dim=2,
            box_side=2.0e-3,
            p_ch_static=5.0e-5,
            p_tx=5.0e-3,
            w_ch=1.0e9,
            eps_xtalk=0.02,
            t_epoch=1.0e-6,
        )
        cal = noc.generate_workload(sub, pattern="uniform", n_messages=32, msg_bits=64, deadline=1.5e-8, epoch_span=2.0e-8, seed=11)
        eval_m = noc.generate_workload(sub, pattern="uniform", n_messages=32, msg_bits=64, deadline=1.5e-8, epoch_span=2.0e-8, seed=12)
        res = noc.run_fdm(sub, eval_m, calibration_messages=cal)
        self.assertEqual(res["fdm_k_source"], "calibrated_held_out")
        self.assertGreater(res["optimal_k_ch"], 1)
        self.assertLess(res["optimal_k_ch"], 16)

        pred = noc.compare_winner_predictors(seed=42)
        self.assertEqual(pred["n_samples"], 18)
        self.assertIn("acc_majority_baseline", pred)
        self.assertIn("acc_node_count_only", pred)
        self.assertIn("acc_joint_entropy_deadline", pred)


if __name__ == "__main__":
    unittest.main()
