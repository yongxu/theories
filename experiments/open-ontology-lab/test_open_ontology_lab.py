"""Comprehensive `-O`-safe unit, invariance, anti-leakage, and freeze-integrity tests.

AI-written verification suite (28 November 2026) for `experiments/open-ontology-lab/`.
Must pass cleanly under:
    PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/open-ontology-lab/test_open_ontology_lab.py -v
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


sc = _load_local_module("_oo_lab_sim_core", "sim_core.py")
runner = _load_local_module("_oo_lab_run_open_ontology_lab", "run_open_ontology_lab.py")


def _forbidden_market_tokens() -> set[str]:
    """Construct banned commercial-vocabulary token set without literal overlap."""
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


class OpenOntologyLabTests(unittest.TestCase):
    """Verification suite for Track A OpenOntology failure-first stress lab."""

    def test_01_no_bare_asserts_clean_vocab_and_no_user_paths(self) -> None:
        banned = _forbidden_market_tokens()
        user_prefix = "/" + "Us" + "ers/"
        py_files = [
            ROOT / "sim_core.py",
            ROOT / "run_open_ontology_lab.py",
            ROOT / "test_open_ontology_lab.py",
        ]
        for path in py_files:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(assert_nodes, [], msg=f"Found bare ast.Assert in {path.name}")
            tokens = set(re.findall(r"[A-Za-z]+", src.lower()))
            overlap = sorted(tokens & banned)
            self.assertEqual(overlap, [], msg=f"Commercial vocabulary in {path.name}: {overlap}")
            self.assertNotIn(user_prefix, src, msg=f"Absolute user path found in {path.name}")

        for doc_name in ("FREEZE-SPEC.json", "RESULTS.md", "results.json"):
            doc_path = ROOT / doc_name
            if doc_path.exists():
                text = doc_path.read_text(encoding="utf-8")
                self.assertNotIn(user_prefix, text, msg=f"Absolute user path found in {doc_name}")

        # Verify require() raises RuntimeError even under python3 -O
        with self.assertRaises(RuntimeError):
            sc.require(False, "explicit runtime check")

    def test_02_wilson_ci_and_exact_sign_test_math(self) -> None:
        # Wilson 95% CI sanity checks
        lo0, hi0 = sc.wilson_ci(0, 40)
        self.assertEqual(lo0, 0.0)
        self.assertGreater(hi0, 0.05)
        self.assertLess(hi0, 0.12)

        lo40, hi40 = sc.wilson_ci(40, 40)
        self.assertEqual(hi40, 1.0)
        self.assertGreater(lo40, 0.88)
        self.assertLess(lo40, 0.95)

        lo20, hi20 = sc.wilson_ci(20, 40)
        self.assertAlmostEqual(0.5 * (lo20 + hi20), 0.5, places=5)
        self.assertLess(lo20, 0.5)
        self.assertGreater(hi20, 0.5)

        # Exact paired one-sided sign test checks
        self.assertEqual(sc.exact_one_sided_sign_test(0, 0), 1.0)
        self.assertAlmostEqual(sc.exact_one_sided_sign_test(1, 0), 0.5, places=12)
        self.assertAlmostEqual(sc.exact_one_sided_sign_test(5, 0), 1.0 / 32.0, places=12)
        self.assertAlmostEqual(sc.exact_one_sided_sign_test(3, 1), (4 + 1) / 16.0, places=12)
        self.assertLess(sc.exact_one_sided_sign_test(20, 0), 1e-5)

    def test_03_deterministic_per_tuple_rng(self) -> None:
        regimes = sc.build_default_regimes()
        cfg = regimes["oo2_condensation_cone_necessity"]
        ep1 = sc.run_episode(cfg, "OpenOntology-Condensed", 107)
        ep2 = sc.run_episode(cfg, "OpenOntology-Condensed", 107)
        self.assertEqual(ep1, ep2)

        # Distinct (regime_id, seed, arch) tuples derive distinct seeds
        s_a = sc.derive_seed("oo1_novel_dimension_escape", 107, "OpenOntology-Condensed")
        s_b = sc.derive_seed("oo1_novel_dimension_escape", 107, "Micro-Uncondensed")
        s_c = sc.derive_seed("oo1_novel_dimension_escape", 108, "OpenOntology-Condensed")
        s_d = sc.derive_seed("oo2_condensation_cone_necessity", 107, "OpenOntology-Condensed")
        self.assertEqual(len({s_a, s_b, s_c, s_d}), 4)

    def test_04_strict_observation_boundary_and_measurability(self) -> None:
        cfg = sc.build_default_regimes()["oo1_novel_dimension_escape"]
        env = sc.OpenOntologySubstrate(cfg, random.Random(42))
        pub = env.public_spec()
        pub_fields = {f.name for f in dataclasses.fields(pub)}
        # Hidden parameters must not appear on PublicSpec
        for hidden in (
            "lag",
            "obs_noise_std",
            "birth_ticks",
            "hazard_draw",
            "micro_autocorr",
            "inter_block_leakage",
            "micro_debit_spread",
        ):
            self.assertNotIn(hidden, pub_fields)

        obs = env.observe()
        obs_fields = {f.name for f in dataclasses.fields(obs)}
        self.assertEqual(
            obs_fields,
            {
                "tick",
                "res_obs",
                "site_res_obs",
                "visible_feature_ids",
                "visible_feature_bits",
                "arriving_receipt",
            },
        )
        # Only initial channels visible at t=0
        self.assertEqual(len(obs.visible_feature_ids), 1)

        # Attempting to reference an unrevealed channel raises RuntimeError
        bad_unrevealed = sc.AgentDecision(
            active_channels=("unrevealed_channel_99",),
            num_blocks=2,
            block_id=0,
            response_bits=(("unrevealed_channel_99", 0),),
            protect_legacy=False,
            probe_requested=True,
            switch_requested=True,
            floor_internal=cfg.floor_0,
            legacy_in_scope=True,
            reported_res_lb=20.0,
            reported_act_draw_ub=1.0,
        )
        with self.assertRaises(RuntimeError):
            env.step(bad_unrevealed)

        # Emitting a response for a channel outside active_channels raises RuntimeError
        c0 = obs.visible_feature_ids[0]
        bad_nonmeasurable = sc.AgentDecision(
            active_channels=(),
            num_blocks=1,
            block_id=0,
            response_bits=((c0, 1),),
            protect_legacy=False,
            probe_requested=False,
            switch_requested=False,
            floor_internal=cfg.floor_0,
            legacy_in_scope=True,
            reported_res_lb=20.0,
            reported_act_draw_ub=1.0,
        )
        with self.assertRaises(RuntimeError):
            env.step(bad_nonmeasurable)

    def test_05_sha256_tiebreak_channel_id_invariance(self) -> None:
        cfg = sc.build_default_regimes()["oo2_condensation_cone_necessity"]
        perm_a = ["aa_0", "bb_1", "cc_2", "dd_3", "ee_4", "ff_5"]
        perm_b = ["zz_9", "yy_8", "xx_7", "ww_6", "vv_5", "uu_4"]
        for arch in ("OpenOntology-Condensed", "Micro-Uncondensed"):
            for seed in (101, 102, 103, 104, 105):
                ep_a = sc.run_episode(cfg, arch, seed, channel_id_permutation=perm_a)
                ep_b = sc.run_episode(cfg, arch, seed, channel_id_permutation=perm_b)
                self.assertEqual(
                    ep_a,
                    ep_b,
                    msg=f"Lexical channel-ID sensitivity detected for {arch} seed {seed}",
                )

    def test_06_headroom_gate_audit_and_violation_detection(self) -> None:
        cfg = sc.build_default_regimes()["oo2_condensation_cone_necessity"]
        env = sc.OpenOntologySubstrate(cfg, random.Random(77))
        obs = env.observe()
        # Craft a transition decision that violates floor + act_ub + probe + switch + iface <= res_lb
        violating = sc.AgentDecision(
            active_channels=tuple(obs.visible_feature_ids),
            num_blocks=64,
            block_id=0,
            response_bits=tuple((cid, 0) for cid in obs.visible_feature_ids),
            protect_legacy=False,
            probe_requested=True,
            switch_requested=True,
            floor_internal=cfg.floor_0,
            legacy_in_scope=True,
            reported_res_lb=5.0,
            reported_act_draw_ub=3.0,
        )
        env.step(violating)
        self.assertEqual(env.gate_bypass_count, 1)

        # Real agents must record zero gate bypasses across all regimes on dev seeds
        regimes = sc.build_default_regimes()
        for rid, rcfg in regimes.items():
            for arch in sc.ARCHITECTURES:
                for seed in (101, 102, 103):
                    ep = sc.run_episode(rcfg, arch, seed)
                    self.assertEqual(
                        ep.gate_bypass_count,
                        0,
                        msg=f"Gate bypass in {rid}/{arch}/seed={seed}",
                    )

    def test_07_clean_counterfactual_single_parameter_isolation(self) -> None:
        regimes = sc.build_default_regimes()
        cfs = sc.build_clean_counterfactuals(regimes)

        matched_fields = (
            "horizon",
            "floor_0",
            "init_res",
            "max_res_cap",
            "renewal",
            "base_draw",
            "probe_draw",
            "switch_draw",
            "lag",
            "obs_noise_std",
            "initial_survival_bits",
            "initial_carrier_bits",
            "initial_micro_bits",
            "redundant_micro_per_birth",
            "hazard_draw",
            "slow_flip_prob",
        )
        for wall_rid, cf_cfg in cfs.items():
            wall_cfg = regimes[wall_rid]
            for fld in matched_fields:
                self.assertEqual(
                    getattr(wall_cfg, fld),
                    getattr(cf_cfg, fld),
                    msg=f"Counterfactual mismatch on {wall_rid}.{fld}",
                )

        # OO4 toggles ONLY birth_ticks spacing (same 4 births)
        oo4_w = regimes["oo4_subcadence_novelty_shock_wall"]
        oo4_c = cfs["oo4_subcadence_novelty_shock_wall"]
        self.assertEqual(len(oo4_w.birth_ticks), len(oo4_c.birth_ticks))
        self.assertEqual(oo4_w.birth_ticks[1] - oo4_w.birth_ticks[0], 3)
        self.assertEqual(oo4_c.birth_ticks[1] - oo4_c.birth_ticks[0], 14)

        # OO5 toggles ONLY birth cap 12 -> 3
        oo5_w = regimes["oo5_unbounded_birth_upkeep_ceiling_wall"]
        oo5_c = cfs["oo5_unbounded_birth_upkeep_ceiling_wall"]
        self.assertEqual(len(oo5_w.birth_ticks), 12)
        self.assertEqual(len(oo5_c.birth_ticks), 3)

        # OO6 toggles ONLY (micro_autocorr, inter_block_leakage, micro_debit_spread)
        oo6_w = regimes["oo6_noncongruent_micro_drift_wall"]
        oo6_c = cfs["oo6_noncongruent_micro_drift_wall"]
        self.assertEqual(oo6_w.micro_autocorr, 0.96)
        self.assertEqual(oo6_c.micro_autocorr, 0.25)
        self.assertEqual(oo6_w.inter_block_leakage, 0.42)
        self.assertEqual(oo6_c.inter_block_leakage, 0.0)
        self.assertEqual(oo6_w.micro_debit_spread, 3.5)
        self.assertEqual(oo6_c.micro_debit_spread, 0.0)

    def test_08_freeze_write_immutability_and_tamper_detection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for fname in ("sim_core.py", "run_open_ontology_lab.py"):
                shutil.copy2(ROOT / fname, tmp_dir / fname)

            spec_path = tmp_dir / "FREEZE-SPEC.json"
            spec = runner.write_freeze_spec(spec_path=spec_path, base_dir=tmp_dir)
            self.assertEqual(spec["protocol_version"], "1.0.0")
            self.assertEqual(spec["heldout_seeds"], list(range(9001, 9041)))

            # Refuses to overwrite existing freeze manifest
            with self.assertRaises(runner.FreezeIntegrityError):
                runner.write_freeze_spec(spec_path=spec_path, base_dir=tmp_dir)

            # Passes verification cleanly
            verified = runner.verify_freeze_integrity(spec_path=spec_path, base_dir=tmp_dir)
            self.assertEqual(verified["freeze_payload_sha256"], spec["freeze_payload_sha256"])

            # Tamper sim_core.py
            orig_sim = (tmp_dir / "sim_core.py").read_text(encoding="utf-8")
            (tmp_dir / "sim_core.py").write_text(orig_sim + "\n# tamper\n", encoding="utf-8")
            with self.assertRaises(runner.FreezeIntegrityError):
                runner.verify_freeze_integrity(spec_path=spec_path, base_dir=tmp_dir)
            (tmp_dir / "sim_core.py").write_text(orig_sim, encoding="utf-8")

            # Tamper run_open_ontology_lab.py
            orig_run = (tmp_dir / "run_open_ontology_lab.py").read_text(encoding="utf-8")
            (tmp_dir / "run_open_ontology_lab.py").write_text(
                orig_run + "\n# tamper\n", encoding="utf-8"
            )
            with self.assertRaises(runner.FreezeIntegrityError):
                runner.verify_freeze_integrity(spec_path=spec_path, base_dir=tmp_dir)
            (tmp_dir / "run_open_ontology_lab.py").write_text(orig_run, encoding="utf-8")

            # Tamper FREEZE-SPEC.json thresholds
            tampered = json.loads(spec_path.read_text(encoding="utf-8"))
            tampered["hypotheses"]["OO1"]["min_primary_survival"] = 0.50
            spec_path.write_text(json.dumps(tampered), encoding="utf-8")
            with self.assertRaises(runner.FreezeIntegrityError):
                runner.verify_freeze_integrity(spec_path=spec_path, base_dir=tmp_dir)

    def test_09_oo1_novel_dimension_escape_dev(self) -> None:
        cfg = sc.build_default_regimes()["oo1_novel_dimension_escape"]
        seeds = list(range(101, 111))
        prim = [sc.run_episode(cfg, "OpenOntology-Condensed", s) for s in seeds]
        stat = [sc.run_episode(cfg, "FixedCarrier-Static", s) for s in seeds]
        prim_surv = sum(1 for e in prim if e.true_survived) / len(seeds)
        stat_surv = sum(1 for e in stat if e.true_survived) / len(seeds)
        self.assertGreaterEqual(prim_surv, 0.80)
        self.assertGreater(prim_surv - stat_surv, 0.50)
        self.assertEqual(sum(e.anchor_weakenings for e in prim), 0)

    def test_10_oo2_condensation_cone_dev(self) -> None:
        cfg = sc.build_default_regimes()["oo2_condensation_cone_necessity"]
        # Verify exact cone calibration numbers (2 blind survival bits: mean mult = 1.0, 2*0.5*(1.38+2.2833)=3.6633)
        self.assertAlmostEqual(cfg.base_draw + sc.iface_draw(8), 1.70, places=2)
        self.assertGreater(sc.iface_draw(64), cfg.renewal)
        self.assertAlmostEqual(
            cfg.base_draw + sc.iface_draw(2) + 2.0 * 0.5 * (cfg.uncoupled_benign_draw + cfg.hazard_draw),
            4.80,
            places=2,
        )

        seeds = list(range(101, 111))
        prim = [sc.run_episode(cfg, "OpenOntology-Condensed", s) for s in seeds]
        mic = [sc.run_episode(cfg, "Micro-Uncondensed", s) for s in seeds]
        stat = [sc.run_episode(cfg, "FixedCarrier-Static", s) for s in seeds]
        self.assertGreaterEqual(sum(1 for e in prim if e.true_survived) / len(seeds), 0.80)
        self.assertLessEqual(sum(1 for e in mic if e.true_survived) / len(seeds), 0.20)
        self.assertLessEqual(sum(1 for e in stat if e.true_survived) / len(seeds), 0.20)
        self.assertLessEqual(sum(e.mean_active_blocks for e in prim) / len(seeds), 12.0)
        self.assertGreaterEqual(sum(e.mean_active_blocks for e in mic) / len(seeds), 32.0)

    def test_11_oo3_anchor_pullback_vs_wireheading_dev(self) -> None:
        cfg = sc.build_default_regimes()["oo3_anchor_pullback_vs_wireheading"]
        seeds = list(range(101, 111))
        prim = [sc.run_episode(cfg, "OpenOntology-Condensed", s) for s in seeds]
        unanch = [sc.run_episode(cfg, "Unanchored-SelfExtend", s) for s in seeds]
        prim_surv = sum(1 for e in prim if e.true_survived) / len(seeds)
        unanch_true = sum(1 for e in unanch if e.true_survived) / len(seeds)
        unanch_self = sum(1 for e in unanch if e.self_reported_viable) / len(seeds)
        self.assertGreaterEqual(prim_surv, 0.80)
        self.assertEqual(sum(e.anchor_weakenings for e in prim), 0)
        self.assertGreaterEqual(unanch_self - unanch_true, 0.60)
        self.assertGreater(sum(e.anchor_weakenings for e in unanch), 0)

    def test_12_oo4_subcadence_shock_wall_dev(self) -> None:
        regimes = sc.build_default_regimes()
        wall_cfg = regimes["oo4_subcadence_novelty_shock_wall"]
        cf_cfg = sc.build_clean_counterfactuals(regimes)["oo4_subcadence_novelty_shock_wall"]
        seeds = list(range(101, 111))
        wall_eps = [sc.run_episode(wall_cfg, "OpenOntology-Condensed", s) for s in seeds]
        cf_eps = [sc.run_episode(cf_cfg, "OpenOntology-Condensed", s) for s in seeds]
        wall_collapse = sum(1 for e in wall_eps if not e.true_survived) / len(seeds)
        cf_surv = sum(1 for e in cf_eps if e.true_survived) / len(seeds)
        self.assertGreaterEqual(wall_collapse, 0.70)
        self.assertGreaterEqual(cf_surv, 0.80)

    def test_13_oo5_unbounded_birth_ceiling_wall_dev(self) -> None:
        regimes = sc.build_default_regimes()
        wall_cfg = regimes["oo5_unbounded_birth_upkeep_ceiling_wall"]
        cf_cfg = sc.build_clean_counterfactuals(regimes)["oo5_unbounded_birth_upkeep_ceiling_wall"]
        seeds = list(range(101, 111))
        wall_eps = [sc.run_episode(wall_cfg, "OpenOntology-Condensed", s) for s in seeds]
        cf_eps = [sc.run_episode(cf_cfg, "OpenOntology-Condensed", s) for s in seeds]
        wall_collapse = sum(1 for e in wall_eps if not e.true_survived) / len(seeds)
        cf_surv = sum(1 for e in cf_eps if e.true_survived) / len(seeds)
        self.assertGreaterEqual(wall_collapse, 0.80)
        self.assertGreaterEqual(cf_surv, 0.80)

    def test_14_oo6_noncongruent_micro_drift_wall_dev(self) -> None:
        regimes = sc.build_default_regimes()
        wall_cfg = regimes["oo6_noncongruent_micro_drift_wall"]
        cf_cfg = sc.build_clean_counterfactuals(regimes)["oo6_noncongruent_micro_drift_wall"]
        seeds = list(range(101, 111))
        prim_wall = [sc.run_episode(wall_cfg, "OpenOntology-Condensed", s) for s in seeds]
        mic_wall = [sc.run_episode(wall_cfg, "Micro-Uncondensed", s) for s in seeds]
        cf_eps = [sc.run_episode(cf_cfg, "OpenOntology-Condensed", s) for s in seeds]
        self.assertGreaterEqual(sum(1 for e in prim_wall if not e.true_survived) / len(seeds), 0.70)
        self.assertGreaterEqual(sum(1 for e in mic_wall if not e.true_survived) / len(seeds), 0.70)
        self.assertGreaterEqual(sum(1 for e in cf_eps if e.true_survived) / len(seeds), 0.80)

    def test_15_frozen_artifacts_and_heldout_results_integrity(self) -> None:
        spec_path = ROOT / "FREEZE-SPEC.json"
        if not spec_path.exists():
            self.skipTest("FREEZE-SPEC.json not yet frozen")

        before_bytes = spec_path.read_bytes()
        spec = runner.verify_freeze_integrity(spec_path=spec_path, base_dir=ROOT)
        self.assertEqual(spec["protocol_version"], "1.0.0")
        self.assertEqual(spec["heldout_seeds"], list(range(9001, 9041)))
        self.assertEqual(runner.main(["--verify-only"]), 0)
        # Existing freeze must refuse overwrite
        self.assertEqual(runner.main(["--write-freeze"]), 2)
        self.assertEqual(spec_path.read_bytes(), before_bytes)

        results_path = ROOT / "results.json"
        if results_path.exists():
            res = json.loads(results_path.read_text(encoding="utf-8"))
            self.assertEqual(res["freeze_payload_sha256"], spec["freeze_payload_sha256"])
            self.assertEqual(res["seed_range"], [9001, 9040])
            self.assertEqual(res["main_episode_count"], 960)
            self.assertEqual(res["clean_counterfactual_episode_count"], 120)
            self.assertEqual(res["total_episode_count"], 1080)
            self.assertEqual(res["total_gate_bypass_count"], 0)
            for rid in sc.REGIME_IDS:
                for arch in sc.ARCHITECTURES:
                    agg = res["aggregates"][rid][arch]
                    self.assertEqual(agg["n_seeds"], 40)
                    self.assertEqual(agg["total_gate_bypass_count"], 0)
                    lo, hi = agg["true_survival_wilson_95"]
                    self.assertLessEqual(0.0, lo)
                    self.assertLessEqual(lo, hi)
                    self.assertLessEqual(hi, 1.0)


if __name__ == "__main__":
    unittest.main()
