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

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import run_benchmark as rb  # noqa: E402
import sim_core as sc  # noqa: E402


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

        self.assertEqual(spec["heldout_seeds"], list(range(2001, 2041)))
        self.assertIn("FixedO0-ActiveInference", spec["architectures"])
        self.assertNotIn("FEP-ActiveInference", spec["architectures"])

        self.assertEqual(rb.main(["--verify-only"]), 0)
        self.assertEqual(rb.main(["--write-freeze"]), 2)
        self.assertEqual(spec_path.read_bytes(), before_bytes)

        results_path = ROOT / "results.json"
        if results_path.exists():
            res = json.loads(results_path.read_text(encoding="utf-8"))
            self.assertEqual(res["freeze_payload_sha256"], spec["freeze_payload_sha256"])
            self.assertEqual(res["heldout_seed_range"], [2001, 2040])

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
        for rid, min_surv in min_targets.items():
            cfg = regimes[rid]
            s_shuf = sum(
                1 for s in dev_seeds if sc.run_episode(cfg, "OpenViability-J", s).survived
            )
            s_norm = sum(
                1
                for s in dev_seeds
                if sc.run_episode(cfg, "OpenViability-J", s, candidate_order=normal).survived
            )
            s_rev = sum(
                1
                for s in dev_seeds
                if sc.run_episode(cfg, "OpenViability-J", s, candidate_order=reversed_order).survived
            )
            self.assertGreaterEqual(s_shuf, min_surv, msg=f"{rid} shuffled={s_shuf}")
            self.assertGreaterEqual(s_norm, min_surv, msg=f"{rid} normal={s_norm}")
            self.assertGreaterEqual(s_rev, min_surv, msg=f"{rid} reversed={s_rev}")
            self.assertLessEqual(abs(s_norm - s_rev), 2, msg=f"{rid} order gap")

    def test_regime5_counterfactual_causality_dev_seeds(self) -> None:
        r5_on = sc.build_default_regimes()["regime_5_stealth_mimicry_wall"]
        r5_off = dataclasses.replace(
            r5_on,
            stealth_drain_per_tick=0.0,
            stealth_site_drain=0.0,
            partner_mimic_bonus=0.0,
            obs_noise_std=0.05,
        )
        dev_seeds = list(range(1, 21))
        on_surv = sum(
            1 for s in dev_seeds if sc.run_episode(r5_on, "OpenViability-J", s).survived
        )
        off_surv = sum(
            1 for s in dev_seeds if sc.run_episode(r5_off, "OpenViability-J", s).survived
        )
        self.assertLessEqual(on_surv, 8)
        self.assertGreaterEqual(off_surv, 16)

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


if __name__ == "__main__":
    unittest.main()
