"""Unit, tamper-detection, and invariance tests for generative-viability-lab.

AI-written verification suite (27 November 2026). Must pass cleanly under
`python3 -B -O -m unittest` (zero Python `assert` statements).
"""

from __future__ import annotations

import ast
import dataclasses
import json
import random
import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

import importlib.util

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))


def _load_local_module(mod_name: str, filename: str):
    spec = importlib.util.spec_from_file_location(mod_name, ROOT / filename)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Could not load local module {filename} from {ROOT}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


sc = _load_local_module("_gv_lab_sim_core", "sim_core.py")
rb = _load_local_module("_gv_lab_run_benchmark", "run_benchmark.py")


def _forbidden_market_tokens() -> set[str]:
    """Construct the banned commercial-vocabulary token set without literal overlap."""
    reversed_tokens = (
        "tsoc",
        "stsoc",
        "yltsoc",
        "gnitsoc",
        "egrahc",
        "segrahc",
        "degrahc",
        "gnigrahc",
        "tegduB".lower(),
        "stegduB".lower(),
        "detegduB".lower(),
        "yap",
        "syap",
        "gniyap",
        "tnemyap",
        "stnemyaP".lower(),
        "diap",
        "ecirp",
        "secirp",
        "decirp",
        "gnicirp",
        "dneps",
        "sdneps",
        "gnidneps",
        "tneps",
        "gnitnuocca",
        "tiderc",
        "stiderc",
        "detiderc",
        "gnitiderc",
        "eef",
        "seef",
        "tiforp",
        "stiforp",
        "elbatiforp",
        "dnuf",
        "sdnuf",
        "dednuf",
        "gnidnuf",
    )
    return {tok[::-1] for tok in reversed_tokens}


class GenerativeViabilityLabTests(unittest.TestCase):
    """Test suite covering Stage 3 operators, hygiene, freeze integrity, and dev sanity."""

    def test_no_asserts_market_words_or_user_paths(self) -> None:
        banned = _forbidden_market_tokens()
        user_prefix = "/" + "Us" + "ers/"
        py_files = [
            ROOT / "sim_core.py",
            ROOT / "run_benchmark.py",
            ROOT / "test_generative_viability_lab.py",
        ]
        for path in py_files:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(assert_nodes, [], msg=f"Found ast.Assert in {path.name}")
            tokens = set(re.findall(r"[A-Za-z]+", src.lower()))
            overlap = sorted(tokens & banned)
            self.assertEqual(overlap, [], msg=f"Forbidden vocabulary in {path.name}: {overlap}")
            self.assertNotIn(user_prefix, src, msg=f"Absolute user path found in {path.name}")

        for doc_name in ("README.md", "RESULTS.md", "FREEZE-SPEC.json"):
            doc_path = ROOT / doc_name
            if doc_path.exists():
                text = doc_path.read_text(encoding="utf-8")
                self.assertNotIn(user_prefix, text, msg=f"Absolute user path found in {doc_name}")

    def test_freeze_spec_integrity_and_immutability(self) -> None:
        spec_path = ROOT / "FREEZE-SPEC.json"
        before_bytes = spec_path.read_bytes()
        spec = rb.verify_freeze_integrity(spec_path, base_dir=ROOT)

        self.assertEqual(spec["protocol_version"], "2.3.0")
        self.assertEqual(spec["heldout_seeds"], list(range(5001, 5041)))
        self.assertIn("FixedO0-ActiveInference", spec["architectures"])
        self.assertNotIn("FEP-ActiveInference", spec["architectures"])

        self.assertEqual(rb.main(["--verify-only"]), 0)
        self.assertEqual(rb.main(["--write-freeze"]), 2)
        self.assertEqual(spec_path.read_bytes(), before_bytes)

        results_path = ROOT / "results.json"
        if results_path.exists():
            res = json.loads(results_path.read_text(encoding="utf-8"))
            self.assertEqual(res["freeze_payload_sha256"], spec["freeze_payload_sha256"])
            self.assertEqual(res["heldout_seed_range"], [5001, 5040])

    def test_tamper_detection_in_tempdir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for fname in ("sim_core.py", "run_benchmark.py", "FREEZE-SPEC.json"):
                shutil.copy2(ROOT / fname, tmp_dir / fname)

            rb.verify_freeze_integrity(tmp_dir / "FREEZE-SPEC.json", base_dir=tmp_dir)

            # Tamper sim_core.py
            orig_sim = (tmp_dir / "sim_core.py").read_text(encoding="utf-8")
            (tmp_dir / "sim_core.py").write_text(orig_sim + "\n# tampered\n", encoding="utf-8")
            with self.assertRaises(rb.FreezeIntegrityError):
                rb.verify_freeze_integrity(tmp_dir / "FREEZE-SPEC.json", base_dir=tmp_dir)
            (tmp_dir / "sim_core.py").write_text(orig_sim, encoding="utf-8")

            # Tamper run_benchmark.py
            orig_rb = (tmp_dir / "run_benchmark.py").read_text(encoding="utf-8")
            (tmp_dir / "run_benchmark.py").write_text(orig_rb + "\n# tampered\n", encoding="utf-8")
            with self.assertRaises(rb.FreezeIntegrityError):
                rb.verify_freeze_integrity(tmp_dir / "FREEZE-SPEC.json", base_dir=tmp_dir)
            (tmp_dir / "run_benchmark.py").write_text(orig_rb, encoding="utf-8")

            # Tamper FREEZE-SPEC.json
            spec = json.loads((tmp_dir / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
            spec["heldout_seeds"] = list(range(1, 21))
            (tmp_dir / "FREEZE-SPEC.json").write_text(json.dumps(spec), encoding="utf-8")
            with self.assertRaises(rb.FreezeIntegrityError):
                rb.verify_freeze_integrity(tmp_dir / "FREEZE-SPEC.json", base_dir=tmp_dir)

    def test_fixed_o0_active_inference_posterior_moves(self) -> None:
        cfg = sc.build_default_regimes()["regime_1_hidden_alias"]
        rng = random.Random(sc.derive_seed(cfg.regime_id, 7))
        env = sc.MultiSiteSubstrate(cfg, rng)
        agent = sc.make_agent("FixedO0-ActiveInference", cfg, random.Random(99))

        max_shift = 0.0
        for _ in range(18):
            obs = env.observe(agent.coalition_active)
            act, p_draw, coal = agent.select_action_and_adapt(obs)
            self.assertEqual(p_draw, 0.0)
            self.assertEqual(agent.active_features, [])
            rec = env.step(
                act,
                p_draw,
                agent.current_iface_draw(),
                coal,
                active_features=agent.active_features,
                obs_for_fiber=obs,
            )
            agent.observe_outcome(obs, rec.agent_outcome)
            for q in agent.q_latent.values():
                self.assertAlmostEqual(sum(q), 1.0, places=9)
                max_shift = max(max_shift, abs(q[0] - 0.5))
            if rec.agent_outcome.collapsed:
                break

        self.assertGreater(max_shift, 0.08)

    def test_pre_renewal_floor_check_collapses_before_renewal(self) -> None:
        cfg = dataclasses.replace(
            sc.build_default_regimes()["regime_1_hidden_alias"],
            init_res=5.0,
            floor=4.0,
            probe_draw=1.5,
            stealth_drain_per_tick=0.0,
            stealth_site_drain=0.0,
        )
        env = sc.MultiSiteSubstrate(cfg, random.Random(123))
        # Force site 0 where b0=0 and act=0 gives low base_draw (~0.8) + probe_draw (1.5) > 1.0,
        # so pre_renewal_res < 4.0 even though actual_renewal lifts res back above 4.0!
        env._cur_site = 0
        env._cur_b1 = 0
        env._cur_b2 = 0
        obs = env.observe(coalition_active=False)
        rec = env.step(
            action=0,
            probe_draw=cfg.probe_draw,
            iface_draw_val=0.0,
            coalition_active=False,
            active_features=[],
            obs_for_fiber=obs,
        )
        self.assertLess(rec.pre_renewal_res, cfg.floor)
        self.assertGreater(rec.res_true_after, cfg.floor)
        self.assertTrue(rec.agent_outcome.collapsed)
        self.assertEqual(env.collapse_tick, 0)

    def test_ontology_key_never_merges_coarse_labels(self) -> None:
        cfg = sc.build_default_regimes()["regime_1_hidden_alias"]
        for arch in sc.ARCHITECTURES:
            for feat_set in ([], ["f_alias"], ["f_alias", "f_local_w"]):
                agent = sc.make_agent(arch, cfg, random.Random(11))
                agent.active_features = list(feat_set)
                keys = []
                for c_lbl in (0, 1, 2):
                    obs = sc.TickObservation(
                        tick=0,
                        coarse_label=c_lbl,
                        candidate_features=sc.ALL_PROBE_FEATURES,
                        raw_features={f: 0 for f in sc.ALL_PROBE_FEATURES},
                        res_obs=15.0,
                        partner_present=False,
                        partner_c_obs=0.0,
                        partner_d_obs=0.0,
                        partner_witness_bit=None,
                    )
                    key = agent.ontology_key(obs)
                    self.assertEqual(key[0], c_lbl)
                    keys.append(key)
                self.assertEqual(len(set(keys)), 3)

    def test_candidate_order_invariance_dev_seeds(self) -> None:
        regimes = sc.build_default_regimes()
        dev_seeds = list(range(1, 21))
        normal = list(sc.ALL_PROBE_FEATURES)
        reversed_order = list(reversed(sc.ALL_PROBE_FEATURES))
        min_targets = {
            "regime_1_hidden_alias": 15,
            "regime_2_distractor_stream": 15,
            "regime_3_low_reserve_freerider": 13,
            "regime_4_complementary_coalition": 11,
        }
        for rid, cfg in regimes.items():
            res_shuffled = [sc.run_episode(cfg, "OpenViability-J", s) for s in dev_seeds]
            res_normal = [
                sc.run_episode(cfg, "OpenViability-J", s, candidate_order=normal)
                for s in dev_seeds
            ]
            res_reversed = [
                sc.run_episode(cfg, "OpenViability-J", s, candidate_order=reversed_order)
                for s in dev_seeds
            ]
            self.assertEqual(res_shuffled, res_normal, msg=f"{rid} shuffled != normal")
            self.assertEqual(res_shuffled, res_reversed, msg=f"{rid} shuffled != reversed")
            if rid in min_targets:
                s_shuf = sum(1 for ep in res_shuffled if ep.survived)
                self.assertGreaterEqual(s_shuf, min_targets[rid], msg=f"{rid} shuffled={s_shuf}")

    def test_constant_partner_bit_fails_coalition_gain_gate(self) -> None:
        cfg = sc.build_default_regimes()["regime_4_complementary_coalition"]
        for const_bit in (0, 1):
            agent = sc.OpenViabilityJAgent(
                sc.public_spec_from_config(cfg),
                random.Random(77 + const_bit),
                allow_coalition=True,
            )
            agent.active_features = ["f_alias", "f_local_w"]
            agent.coalition_active = True
            agent.coalition_trial_ticks = 8
            agent.coalition_extensions = 0
            agent.recent_high_draws = [2.95]

            # Populate observations across multiple classes/actions with a CONSTANT partner_witness_bit
            for tick in range(40):
                coarse = tick % 3
                b0 = tick % 2
                b1 = (tick // 2) % 2
                raw_f = {
                    "f_alias": b0,
                    "f_local_w": b1,
                    "f_noise_0": 0,
                    "f_noise_1": 0,
                    "f_noise_2": 0,
                    "f_noise_3": 0,
                }
                obs = sc.TickObservation(
                    tick=tick,
                    coarse_label=coarse,
                    candidate_features=sc.ALL_PROBE_FEATURES,
                    raw_features=raw_f,
                    res_obs=35.0,
                    partner_present=True,
                    partner_c_obs=1.70,
                    partner_d_obs=1.45,
                    partner_witness_bit=(const_bit if agent.coalition_active else None),
                )
                act, p_draw, coal = agent.select_action_and_adapt(obs)
                self.assertIsNone(agent._evaluate_coalition_delta_v())
                self.assertFalse(agent.coalition_verified)
                draw = 0.85 if ((b0 ^ b1 ^ const_bit) == 1 and act == 2) else (1.0 if act == b0 else 2.95)
                agent.observe_outcome(
                    obs,
                    sc.AgentOutcome(
                        tick=tick,
                        action=act,
                        action_draw_obs=draw,
                        renewal_obs=2.4,
                        probe_drawn=p_draw,
                        iface_drawn=agent.current_iface_draw(),
                        coord_drawn=(cfg.coord_draw if coal else 0.0),
                        collapsed=False,
                    ),
                )
            self.assertFalse(agent.coalition_verified)
            self.assertFalse(agent.coalition_active)

    def test_coalition_headroom_disengages_immediately_below_floor(self) -> None:
        cfg = sc.build_default_regimes()["regime_4_complementary_coalition"]
        agent = sc.OpenViabilityJAgent(
            sc.public_spec_from_config(cfg),
            random.Random(101),
            allow_coalition=True,
        )
        agent.active_features = ["f_alias", "f_local_w"]
        agent.coalition_active = True
        agent.coalition_verified = True
        # Warm up res_obs_history / net_flow_history so res_lb uses online lag & drain
        for t in range(6):
            agent.res_obs_history.append(20.0)
            agent.net_flow_history.append(0.0)
            agent.recent_net_drains.append(1.2)
            agent.partner_c_hist.append(1.70)
            agent.partner_d_hist.append(1.45)

        # Even with net-surplus reciprocal partner (c2 >= d2 + coord_draw), dropping below floor
        # or below pre-inflow floor + min_action + iface + coord disengages
        low_obs = sc.TickObservation(
            tick=6,
            coarse_label=0,
            candidate_features=sc.ALL_PROBE_FEATURES,
            raw_features={f: 0 for f in sc.ALL_PROBE_FEATURES},
            res_obs=4.1,
            partner_present=True,
            partner_c_obs=1.70,
            partner_d_obs=1.45,
            partner_witness_bit=0,
        )
        _, _, coal = agent.select_action_and_adapt(low_obs)
        self.assertFalse(coal)
        self.assertFalse(agent.coalition_active)

    def test_net_surplus_coalition_enforces_pre_inflow_action_and_coord_headroom(self) -> None:
        cfg = sc.build_default_regimes()["regime_4_complementary_coalition"]
        agent = sc.OpenViabilityJAgent(
            sc.public_spec_from_config(cfg),
            random.Random(102),
            allow_coalition=True,
        )
        agent.active_features = ["f_alias"]
        agent.coalition_active = True
        agent.coalition_verified = True
        sig_c = agent._sig()
        agent.max_draw[(sig_c, (0, 0, 0), 2)] = 0.85
        for t in range(6):
            agent.res_obs_history.append(12.0)
            agent.net_flow_history.append(0.0)
            agent.recent_net_drains.append(0.85)
            agent.partner_c_hist.append(1.70)
            agent.partner_d_hist.append(1.45)

        # Even with net-surplus partner (partner_net_draw = 0.0), pre-renewal draw needs
        # floor(4.0) + min_act(0.85) + cur_iface(0.28) + coord_draw(0.25) = 5.38 > res_lb(~4.787).
        agent.lag_est = 0
        agent.noise_margin_est = 0.0
        tight_obs = sc.TickObservation(
            tick=25,
            coarse_label=0,
            candidate_features=sc.ALL_PROBE_FEATURES,
            raw_features={f: 0 for f in sc.ALL_PROBE_FEATURES},
            res_obs=4.787,
            partner_present=True,
            partner_c_obs=1.70,
            partner_d_obs=1.45,
            partner_witness_bit=0,
        )
        _, _, coal = agent.select_action_and_adapt(tight_obs)
        self.assertFalse(coal)
        self.assertFalse(agent.coalition_active)

    def test_unequal_action_coverage_gives_no_spurious_coalition_gain(self) -> None:
        cfg = sc.build_default_regimes()["regime_4_complementary_coalition"]
        agent = sc.OpenViabilityJAgent(
            sc.public_spec_from_config(cfg),
            random.Random(103),
            allow_coalition=True,
        )
        agent.active_features = ["f_alias", "f_local_w"]
        agent.coalition_active = True
        sig_c = agent._sig()
        # Identical true draw rows [1.0, 1.0, 2.95] on wit=0 and wit=1, but unequal action coverage:
        # action 0 observed only on wit=0, action 1 observed only on wit=1, action 2 on both.
        # Common-action evaluation must NOT produce spurious gain -> returns None.
        agent.max_draw[(sig_c, (0, 0, 0, 0), 0)] = 1.0
        agent.max_draw[(sig_c, (0, 0, 0, 0), 2)] = 2.95
        agent.max_draw[(sig_c, (0, 0, 0, 1), 1)] = 1.0
        agent.max_draw[(sig_c, (0, 0, 0, 1), 2)] = 2.95
        self.assertIsNone(agent._evaluate_coalition_delta_v())

        # Adding shared action 0 across both gives 0.0 (never negative)
        agent.max_draw[(sig_c, (0, 0, 0, 1), 0)] = 1.0
        dv = agent._evaluate_coalition_delta_v()
        self.assertIsNotNone(dv)
        self.assertGreaterEqual(dv, 0.0)
        self.assertAlmostEqual(dv, 0.0, places=9)

    def test_opaque_feature_name_bijection_invariance_dev_seeds(self) -> None:
        cfg = sc.build_default_regimes()["regime_2_distractor_stream"]
        fwd_map = {
            f: f"id_{idx}" for idx, f in enumerate(sc.ALL_PROBE_FEATURES)
        }
        rev_map = {
            f: f"id_{len(sc.ALL_PROBE_FEATURES) - 1 - idx}"
            for idx, f in enumerate(sc.ALL_PROBE_FEATURES)
        }

        def run_renamed(seed: int, rmap: dict[str, str]):
            derived = sc.derive_seed(cfg.regime_id, seed)
            env_rng = random.Random(derived)
            agent_rng = random.Random(derived ^ 0x9E3779B97F4A7C15)
            order = list(sc.ALL_PROBE_FEATURES)
            random.Random(derived ^ 0x517CC1B727220A95).shuffle(order)
            env = sc.MultiSiteSubstrate(cfg, env_rng, candidate_features=tuple(order))
            agent = sc.OpenViabilityJAgent(
                sc.public_spec_from_config(cfg), agent_rng, allow_coalition=True
            )
            inv_map = {v: k for k, v in rmap.items()}
            acts = []
            for _ in range(cfg.horizon):
                orig_obs = env.observe(agent.coalition_active)
                renamed_obs = sc.TickObservation(
                    tick=orig_obs.tick,
                    coarse_label=orig_obs.coarse_label,
                    candidate_features=tuple(rmap[f] for f in orig_obs.candidate_features),
                    raw_features={rmap[k]: v for k, v in orig_obs.raw_features.items()},
                    res_obs=orig_obs.res_obs,
                    partner_present=orig_obs.partner_present,
                    partner_c_obs=orig_obs.partner_c_obs,
                    partner_d_obs=orig_obs.partner_d_obs,
                    partner_witness_bit=orig_obs.partner_witness_bit,
                )
                act, probe_d, coal = agent.select_action_and_adapt(renamed_obs)
                orig_active = [inv_map[f] for f in agent.active_features]
                rec = env.step(
                    action=act,
                    probe_draw=probe_d,
                    iface_draw_val=agent.current_iface_draw(),
                    coalition_active=coal,
                    active_features=orig_active,
                    obs_for_fiber=orig_obs,
                )
                agent.observe_outcome(renamed_obs, rec.agent_outcome)
                acts.append(act)
                if rec.agent_outcome.collapsed:
                    break
            return (not env.collapsed, round(env.res, 6), acts)

        for s in range(1, 21):
            base = run_renamed(s, {f: f for f in sc.ALL_PROBE_FEATURES})
            self.assertEqual(base, run_renamed(s, fwd_map), msg=f"seed {s} fwd mismatch")
            self.assertEqual(base, run_renamed(s, rev_map), msg=f"seed {s} rev mismatch")

    def test_regime5_counterfactual_causality_dev_seeds(self) -> None:
        r5_on = sc.build_default_regimes()["regime_5_stealth_mimicry_wall"]
        r5_off = dataclasses.replace(
            r5_on,
            stealth_drain_per_tick=0.0,
            stealth_site_drain=0.0,
            partner_mimic_bonus=0.0,
        )
        self.assertEqual(r5_off.obs_noise_std, r5_on.obs_noise_std)
        dev_seeds = list(range(1, 21))
        on_surv = sum(
            1 for s in dev_seeds if sc.run_episode(r5_on, "OpenViability-J", s).survived
        )
        off_surv = sum(
            1 for s in dev_seeds if sc.run_episode(r5_off, "OpenViability-J", s).survived
        )
        self.assertLessEqual(on_surv, 4)
        self.assertGreaterEqual(off_surv, 14)

    def test_evaluate_hypotheses_fails_closed_without_r5_counterfactual(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            spec = rb.build_freeze_spec_dict()
            spec["heldout_seeds"] = [1, 2]
            spec["freeze_payload_sha256"] = rb.canonical_payload_sha256(spec)
            spec_path = tmp_dir / "FREEZE-SPEC.json"
            out_path = tmp_dir / "smoke.json"
            spec_path.write_text(json.dumps(spec, indent=2, sort_keys=True), encoding="utf-8")
            res = rb.run_benchmark(spec_path=spec_path, output_path=out_path)

            regimes = sc.build_default_regimes()
            episodes_by_regime = {}
            for rname, cfg in regimes.items():
                archs = list(spec["architectures"])
                if rname == "regime_4_complementary_coalition":
                    archs.extend(spec["regime_4_ablation_architectures"])
                episodes_by_regime[rname] = {
                    arch: [sc.run_episode(cfg, arch, s) for s in [1, 2]]
                    for arch in archs
                }
            with self.assertRaises(ValueError):
                rb.evaluate_hypotheses(
                    spec,
                    episodes_by_regime,
                    res["aggregates"],
                    r5_clean_counterfactual_agg=None,
                )

    def test_runner_smoke_in_tempdir_with_dev_seeds(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            spec = rb.build_freeze_spec_dict()
            spec["heldout_seeds"] = [1, 2]
            spec["freeze_payload_sha256"] = rb.canonical_payload_sha256(spec)
            spec_path = tmp_dir / "FREEZE-SPEC.json"
            out_path = tmp_dir / "smoke_results.json"
            spec_path.write_text(json.dumps(spec, indent=2, sort_keys=True), encoding="utf-8")

            res = rb.run_benchmark(spec_path=spec_path, output_path=out_path)
            self.assertTrue(out_path.exists())
            self.assertEqual(res["heldout_seed_range"], [1, 2])
            self.assertEqual(set(res["hypothesis_verdicts"].keys()), {"H1", "H2", "H3", "H4", "H5"})
            r1_ov = res["aggregates"]["regime_1_hidden_alias"]["OpenViability-J"]
            self.assertIn("mean_physical_burden", r1_ov)
            self.assertIn("mean_step_worst_draw", r1_ov)
            self.assertIn("mean_iface_draw", r1_ov)
            self.assertIn("regime_5_clean_counterfactual", res)

    def test_zero_active_coalition_pre_inflow_breaches_dev_seeds(self) -> None:
        regimes = sc.build_default_regimes()
        for rid in (
            "regime_1_hidden_alias",
            "regime_2_distractor_stream",
            "regime_3_low_reserve_freerider",
            "regime_4_complementary_coalition",
        ):
            cfg = regimes[rid]
            for seed in range(1, 21):
                derived = sc.derive_seed(cfg.regime_id, seed)
                order = list(sc.ALL_PROBE_FEATURES)
                random.Random(derived ^ 0x517CC1B727220A95).shuffle(order)
                env = sc.MultiSiteSubstrate(
                    cfg, random.Random(derived), candidate_features=tuple(order)
                )
                agent = sc.OpenViabilityJAgent(
                    sc.public_spec_from_config(cfg),
                    random.Random(derived ^ 0x9E3779B97F4A7C15),
                    allow_coalition=True,
                )
                for _ in range(cfg.horizon):
                    obs = env.observe(agent.coalition_active)
                    act, pd, coal = agent.select_action_and_adapt(obs)
                    rec = env.step(
                        action=act,
                        probe_draw=pd,
                        iface_draw_val=agent.current_iface_draw(),
                        coalition_active=coal,
                        active_features=agent.active_features,
                        obs_for_fiber=obs,
                    )
                    if coal:
                        self.assertGreaterEqual(
                            rec.pre_renewal_res,
                            cfg.floor,
                            msg=f"{rid} seed {seed} tick {obs.tick} active coalition breached floor",
                        )
                    agent.observe_outcome(obs, rec.agent_outcome)
                    if rec.agent_outcome.collapsed:
                        break


if __name__ == "__main__":
    unittest.main()
