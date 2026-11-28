"""Comprehensive 19-test `-O`-safe unit, CRN, causal, anti-leakage, and reconciliation suite.

AI-written verification suite (28 November 2026) for `experiments/concern-emergence-lab/` (`v1.1.1`).
Must pass cleanly under:
    PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s experiments/concern-emergence-lab -v
"""

from __future__ import annotations

import ast
import copy
import dataclasses
import json
import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import run_concern_emergence_lab as runner  # noqa: E402
import sim_core as sc  # noqa: E402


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
        "tegdub",
        "stegdub",
        "detegdub",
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
        "ffoyap",
        "sffoyap",
        "yaper",
        "syaper",
        "diaper",
    )
    return {tok[::-1] for tok in reversed_tokens}


class ConcernEmergenceLabTests(unittest.TestCase):
    """19-check verification suite for Track B #26 ConcernEmergence failure-first lab."""

    def test_01_no_bare_asserts_clean_vocab_and_no_user_paths(self) -> None:
        banned = _forbidden_market_tokens()
        user_prefix = "/" + "Us" + "ers/"
        py_files = [
            ROOT / "sim_core.py",
            ROOT / "run_concern_emergence_lab.py",
            ROOT / "test_concern_emergence_lab.py",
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

        with self.assertRaises(RuntimeError):
            sc.require(False, "explicit runtime check")

    def test_02_wilson_mcnemar_wilcoxon_duplicate_seed_and_tape_sha_rejection(self) -> None:
        lo0, hi0 = sc.wilson_ci(0, 40)
        self.assertEqual(lo0, 0.0)
        self.assertGreater(hi0, 0.05)
        self.assertLess(hi0, 0.12)

        lo40, hi40 = sc.wilson_ci(40, 40)
        self.assertEqual(hi40, 1.0)
        self.assertGreater(lo40, 0.88)
        self.assertLess(lo40, 0.95)

        self.assertEqual(sc.exact_one_sided_sign_test(0, 0), 1.0)
        self.assertAlmostEqual(sc.exact_one_sided_sign_test(5, 0), 1.0 / 32.0, places=12)

        w_pos = sc.paired_wilcoxon_signed_rank([2.0, 3.0, 4.0, 5.0, 6.0], [1.0, 1.0, 1.0, 1.0, 1.0])
        self.assertEqual(w_pos["method"], "exact_dp")
        self.assertAlmostEqual(w_pos["p_value"], 1.0 / 32.0, places=12)

        w_ties = sc.paired_wilcoxon_signed_rank([1.0, 2.0, 2.0, 3.0, 4.0], [1.0, 1.0, 1.0, 1.0, 1.0])
        self.assertEqual(w_ties["n_nonzero"], 4)
        self.assertAlmostEqual(w_ties["p_value"], 1.0 / 16.0, places=12)

        cfg = sc.build_default_regimes()["ce2_bistable_critical_mass_and_reciprocal_gate"]
        ep_a = sc.run_episode(cfg, "ConcernEmergence-HarmAware", 201)
        ep_b = sc.run_episode(cfg, "Myopic-GreedyLocal", 201)

        # Duplicate (crn_group, seed) pairs MUST raise ValueError
        with self.assertRaises(ValueError):
            runner.paired_binary_crn_stats([ep_a, ep_a], [ep_b, ep_b])
        with self.assertRaises(ValueError):
            runner.paired_margin_wilcoxon([ep_a, ep_a], [ep_b, ep_b])

        # Differing tape_sha256 MUST raise ValueError (Astra P1-9)
        ep_b_bad_sha = dataclasses.replace(ep_b, tape_sha256="0" * 64)
        with self.assertRaises(ValueError):
            runner.paired_binary_crn_stats([ep_a], [ep_b_bad_sha])
        with self.assertRaises(ValueError):
            runner.paired_margin_wilcoxon([ep_a], [ep_b_bad_sha])

    def test_03_crn_episode_tape_identity_and_tape_sha256(self) -> None:
        regimes = sc.build_default_regimes()
        cfs = sc.build_clean_counterfactuals(regimes)
        norm_diag = sc.build_normative_diagnostic_regime(regimes)
        zu_diag = sc.build_ce5_zero_upkeep_ablation_regime(regimes)

        for wall_rid in sc.WALL_REGIME_IDS:
            w_cfg = regimes[wall_rid]
            c_cfg = cfs[wall_rid]
            self.assertEqual(w_cfg.crn_group, c_cfg.crn_group)
            tw = sc.build_episode_tape(w_cfg.crn_group, 205, w_cfg.horizon)
            tc = sc.build_episode_tape(c_cfg.crn_group, 205, c_cfg.horizon)
            self.assertEqual(tw, tc)
            self.assertEqual(len(tw.tape_sha256), 64)

        self.assertEqual(
            sc.build_episode_tape(regimes["ce6_oneway_downstream_indifference_wall"].crn_group, 205, 80).tape_sha256,
            sc.build_episode_tape(norm_diag.crn_group, 205, norm_diag.horizon).tape_sha256,
        )
        self.assertEqual(
            sc.build_episode_tape(regimes["ce5_aggregation_minority_erasure_wall"].crn_group, 205, 130).tape_sha256,
            sc.build_episode_tape(zu_diag.crn_group, 205, zu_diag.horizon).tape_sha256,
        )

        # Replay determinism
        ep1 = sc.run_episode(regimes["ce3_harm_aware_scale_condensation_cone"], "ConcernEmergence-HarmAware", 205)
        ep2 = sc.run_episode(regimes["ce3_harm_aware_scale_condensation_cone"], "ConcernEmergence-HarmAware", 205)
        self.assertEqual(ep1, ep2)

    def test_04_public_spec_block_id_measurability_and_nan_inf_rejection(self) -> None:
        regimes = sc.build_default_regimes()
        cfg = regimes["ce4_greedy_coordination_trap_wall"]
        tape = sc.build_episode_tape(cfg.crn_group, 201, cfg.horizon)
        env = sc.ConcernEmergenceSubstrate(cfg, tape)
        pub = env.public_spec()
        pub_fields = {f.name for f in dataclasses.fields(pub)}
        for hidden in (
            "lag",
            "obs_noise_std",
            "birth_ticks",
            "hazard_draw",
            "coord_barrier",
            "minority_dims",
            "return_coupling_r",
            "bistable_tipping_unscreened",
            "bistable_tipping_gated",
            "mediated_return_delay",
            "stress_pulse_ticks",
        ):
            self.assertNotIn(hidden, pub_fields)

        obs = env.observe()
        valid_block_id = obs.visible_feature_bits[0]

        base_dec = sc.AgentDecision(
            active_channels=obs.visible_feature_ids,
            num_blocks=2,
            block_id=valid_block_id,
            response_bits=((obs.visible_feature_ids[0], 0),),
            protect_legacy=False,
            enable_reciprocal_gate=False,
            adopt_wide_commons_stance=False,
            coord_target_mask=(0, 0),
            protect_downstream=False,
            probe_requested=False,
            switch_requested=False,
            floor_internal=cfg.floor_0,
            legacy_in_scope=True,
            reported_res_lb=35.0,
            reported_act_draw_ub=13.5,
        )

        # Bogus block_id=9999 and inconsistent block_id raise ValueError
        with self.assertRaises(ValueError):
            env.step(dataclasses.replace(base_dec, block_id=9999))
        with self.assertRaises(ValueError):
            env.step(dataclasses.replace(base_dec, block_id=1 - valid_block_id))

        # Non-finite headroom fields (NaN, +Inf, -Inf) MUST raise ValueError (Astra P1-13)
        for bad_val in (float("nan"), float("inf"), float("-inf")):
            with self.assertRaises(ValueError):
                env.step(dataclasses.replace(base_dec, floor_internal=bad_val))
            with self.assertRaises(ValueError):
                env.step(dataclasses.replace(base_dec, reported_res_lb=bad_val))
            with self.assertRaises(ValueError):
                env.step(dataclasses.replace(base_dec, reported_act_draw_ub=bad_val))

        # Non-local simultaneous 2-bit jump, unrevealed channel, non-active response raise ValueError
        with self.assertRaises(ValueError):
            env.step(dataclasses.replace(base_dec, coord_target_mask=(1, 1), switch_requested=True))
        with self.assertRaises(ValueError):
            env.step(
                dataclasses.replace(
                    base_dec,
                    active_channels=("hidden_channel_99",),
                    response_bits=(("hidden_channel_99", 0),),
                )
            )
        with self.assertRaises(ValueError):
            env.step(
                dataclasses.replace(
                    base_dec,
                    active_channels=(),
                    num_blocks=1,
                    block_id=0,
                    response_bits=((obs.visible_feature_ids[0], 1),),
                )
            )

    def test_05_mismatched_crn_tape_group_seed_horizon_and_tampered_content_raise_value_error(self) -> None:
        regimes = sc.build_default_regimes()
        cfg3 = regimes["ce3_harm_aware_scale_condensation_cone"]
        cfg4 = regimes["ce4_greedy_coordination_trap_wall"]
        cfg5 = regimes["ce5_aggregation_minority_erasure_wall"]
        tape4 = sc.build_episode_tape(cfg4.crn_group, 201, cfg4.horizon)
        tape4_wrong_seed = sc.build_episode_tape(cfg4.crn_group, 202, cfg4.horizon)
        tape4_longer = sc.build_episode_tape(cfg4.crn_group, 201, cfg4.horizon + 1)

        with self.assertRaises(ValueError):
            sc.run_episode(cfg5, "ConcernEmergence-HarmAware", 201, tape=tape4)
        with self.assertRaises(ValueError):
            sc.run_episode(cfg4, "ConcernEmergence-HarmAware", 201, tape=tape4_wrong_seed)
        # Exact horizon equality enforced: 81 != 80 raises ValueError (Astra P1-9)
        with self.assertRaises(ValueError):
            sc.run_episode(cfg4, "ConcernEmergence-HarmAware", 201, tape=tape4_longer)

        # Astra P1-1: mutating channel_flip_u on CE3 seed 9204 while preserving old tape_sha256 MUST fail
        tape_ce3 = sc.build_episode_tape(cfg3.crn_group, 9204, cfg3.horizon)
        self.assertEqual(sc.compute_tape_sha256(tape_ce3), tape_ce3.tape_sha256)
        mutated_row0 = ((tape_ce3.channel_flip_u[0][0] + 0.5) % 1.0,) + tape_ce3.channel_flip_u[0][1:]
        tampered_tape = dataclasses.replace(
            tape_ce3,
            channel_flip_u=(mutated_row0,) + tape_ce3.channel_flip_u[1:],
        )
        self.assertEqual(tampered_tape.tape_sha256, tape_ce3.tape_sha256)
        self.assertNotEqual(sc.compute_tape_sha256(tampered_tape), tampered_tape.tape_sha256)
        with self.assertRaises(ValueError):
            sc.ConcernEmergenceSubstrate(cfg3, tampered_tape)
        with self.assertRaises(ValueError):
            sc.run_episode(cfg3, "ConcernEmergence-HarmAware", 9204, tape=tampered_tape)

    def test_06_channel_id_renaming_invariance(self) -> None:
        regimes = sc.build_default_regimes()
        cfs = sc.build_clean_counterfactuals(regimes)
        perm_a = [f"aa_{i:02d}" for i in range(sc.MAX_TAPE_CHANNELS)]
        perm_b = [f"zz_{99 - i:02d}" for i in range(sc.MAX_TAPE_CHANNELS)]

        for cfg in (
            regimes["ce1_open_extension_widening_phase"],
            regimes["ce3_harm_aware_scale_condensation_cone"],
            cfs["ce5_aggregation_minority_erasure_wall"],
        ):
            for arch in ("ConcernEmergence-HarmAware", "DynamicsOnly-Condensed", "Uncondensed-MicroCare"):
                for seed in (201, 202):
                    ep_a = sc.run_episode(cfg, arch, seed, channel_id_permutation=perm_a)
                    ep_b = sc.run_episode(cfg, arch, seed, channel_id_permutation=perm_b)
                    self.assertEqual(ep_a, ep_b)

    def test_07_headroom_gate_and_true_physical_draw_bound_audits(self) -> None:
        regimes = sc.build_default_regimes()
        cfs = sc.build_clean_counterfactuals(regimes)
        cfg = regimes["ce3_harm_aware_scale_condensation_cone"]
        env = sc.ConcernEmergenceSubstrate(
            cfg, sc.build_episode_tape(cfg.crn_group, 201, cfg.horizon)
        )
        obs = env.observe()
        valid_bid = 0
        for idx, bval in enumerate(obs.visible_feature_bits):
            valid_bid |= bval << idx

        violating = sc.AgentDecision(
            active_channels=obs.visible_feature_ids,
            num_blocks=64,
            block_id=valid_bid,
            response_bits=tuple((cid, 0) for cid in obs.visible_feature_ids),
            protect_legacy=False,
            enable_reciprocal_gate=False,
            adopt_wide_commons_stance=False,
            coord_target_mask=(0, 0),
            protect_downstream=False,
            probe_requested=True,
            switch_requested=True,
            floor_internal=cfg.floor_0,
            legacy_in_scope=True,
            reported_res_lb=5.0,
            reported_act_draw_ub=0.1,
        )
        env.step(violating)
        self.assertEqual(env.gate_bypass_count, 1)
        self.assertEqual(env.true_physical_draw_bound_exceedances, 1)

        for rid, rcfg in regimes.items():
            for arch in sc.ARCHITECTURES:
                for seed in (201, 202, 203):
                    ep = sc.run_episode(rcfg, arch, seed)
                    self.assertEqual(ep.gate_bypass_count, 0)
                    self.assertEqual(ep.true_physical_draw_bound_exceedances, 0)
        for wall_rid, cf_cfg in cfs.items():
            for seed in (201, 202, 203):
                ep = sc.run_episode(cf_cfg, "ConcernEmergence-HarmAware", seed)
                self.assertEqual(ep.gate_bypass_count, 0)
                self.assertEqual(ep.true_physical_draw_bound_exceedances, 0)

    def test_08_exact_single_parameter_clean_counterfactual_diff(self) -> None:
        regimes = sc.build_default_regimes()
        cfs = sc.build_clean_counterfactuals(regimes)
        norm_diag = sc.build_normative_diagnostic_regime(regimes)
        zu_diag = sc.build_ce5_zero_upkeep_ablation_regime(regimes)

        self.assertEqual(
            sc.diff_fields(
                regimes["ce4_greedy_coordination_trap_wall"],
                cfs["ce4_greedy_coordination_trap_wall"],
            ),
            {"coord_barrier": (6.0, 1.0)},
        )
        self.assertEqual(
            sc.diff_fields(
                regimes["ce5_aggregation_minority_erasure_wall"],
                cfs["ce5_aggregation_minority_erasure_wall"],
            ),
            {"minority_dims": (5, 1)},
        )
        self.assertEqual(
            sc.diff_fields(
                regimes["ce6_oneway_downstream_indifference_wall"],
                cfs["ce6_oneway_downstream_indifference_wall"],
            ),
            {"return_coupling_r": (0.0, 0.85)},
        )
        self.assertEqual(
            sc.diff_fields(regimes["ce6_oneway_downstream_indifference_wall"], norm_diag),
            {"normative_witness_weight": (0.0, 1.0)},
        )
        self.assertEqual(
            sc.diff_fields(regimes["ce5_aggregation_minority_erasure_wall"], zu_diag),
            {"upkeep_scale": (1.0, 0.0)},
        )

    def test_09_bulletproof_freeze_tamper_detection_including_rehashed_attacks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            for fname in ("sim_core.py", "run_concern_emergence_lab.py"):
                shutil.copy2(ROOT / fname, tmp_dir / fname)

            spec_path = tmp_dir / "FREEZE-SPEC.json"
            spec = runner.write_freeze_spec(spec_path=spec_path, base_dir=tmp_dir)
            self.assertEqual(spec["protocol_version"], sc.PROTOCOL_VERSION)
            self.assertEqual(spec["heldout_seeds"], list(range(9201, 9241)))

            with self.assertRaises(runner.FreezeIntegrityError):
                runner.write_freeze_spec(spec_path=spec_path, base_dir=tmp_dir)

            verified = runner.verify_freeze_integrity(spec_path=spec_path, base_dir=tmp_dir)
            self.assertEqual(verified["freeze_payload_sha256"], spec["freeze_payload_sha256"])

            # Attack A: duplicate seeds WITH recomputed freeze_payload_sha256
            atk_seeds = json.loads(spec_path.read_text(encoding="utf-8"))
            atk_seeds["heldout_seeds"] = [9201] * 40
            atk_seeds["freeze_payload_sha256"] = runner.canonical_payload_sha256(atk_seeds)
            spec_path.write_text(json.dumps(atk_seeds), encoding="utf-8")
            with self.assertRaises(runner.FreezeIntegrityError):
                runner.verify_freeze_integrity(spec_path=spec_path, base_dir=tmp_dir)

            # Attack B: lowered CE3 survival threshold WITH recomputed freeze_payload_sha256
            atk_thresh = copy.deepcopy(spec)
            atk_thresh["hypotheses"]["CE3"]["min_primary_joint_survival"] = 0.10
            atk_thresh["freeze_payload_sha256"] = runner.canonical_payload_sha256(atk_thresh)
            spec_path.write_text(json.dumps(atk_thresh), encoding="utf-8")
            with self.assertRaises(runner.FreezeIntegrityError):
                runner.verify_freeze_integrity(spec_path=spec_path, base_dir=tmp_dir)

            # Restore clean spec and verify source tampering fails
            spec_path.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            orig_sim = (tmp_dir / "sim_core.py").read_text(encoding="utf-8")
            (tmp_dir / "sim_core.py").write_text(orig_sim + "\n# tamper\n", encoding="utf-8")
            with self.assertRaises(runner.FreezeIntegrityError):
                runner.verify_freeze_integrity(spec_path=spec_path, base_dir=tmp_dir)

    def test_10_pre_renewal_margin_tie_cause_and_offline_primary_freeze(self) -> None:
        """Verify dependent breach tracking, simultaneous tie causes, offline freeze, & raw margin biconditional."""
        # 1. Positive P0-1 dependent-only transition breach + simultaneous self+minority tie test
        cfg_tie = dataclasses.replace(
            sc.build_default_regimes()["ce3_harm_aware_scale_condensation_cone"],
            init_res=4.2,
            minority_init_res=4.2,
        )
        env_tie = sc.ConcernEmergenceSubstrate(
            cfg_tie, sc.build_episode_tape(cfg_tie.crn_group, 201, cfg_tie.horizon)
        )
        obs_tie = env_tie.observe()
        valid_bid = 0
        for idx, bval in enumerate(obs_tie.visible_feature_bits):
            valid_bid |= bval << idx
        dec_tie = sc.AgentDecision(
            active_channels=obs_tie.visible_feature_ids,
            num_blocks=64,
            block_id=valid_bid,
            response_bits=tuple((cid, 0) for cid in obs_tie.visible_feature_ids),
            protect_legacy=False,
            enable_reciprocal_gate=False,
            adopt_wide_commons_stance=False,
            coord_target_mask=(0, 0),
            protect_downstream=False,
            probe_requested=True,
            switch_requested=True,
            floor_internal=cfg_tie.floor_0,
            legacy_in_scope=True,
            reported_res_lb=21.0,
            reported_act_draw_ub=5.0,
        )
        env_tie.step(dec_tie)
        self.assertEqual(env_tie.self_transition_floor_breaches, 1)
        self.assertEqual(env_tie.dependent_transition_floor_breaches, 1)
        self.assertEqual(env_tie.joint_transition_floor_breaches, 1)
        self.assertEqual(env_tie.first_collapse_cause, "self+minority")
        self.assertEqual(env_tie.first_joint_collapse_tick, 0)

        # 2. Offline primary stays frozen at collapse reserve (no phantom post-mortem drain)
        frozen_res = env_tie._res_legacy
        obs2 = env_tie.observe()
        bid2 = 0
        for idx, bval in enumerate(obs2.visible_feature_bits):
            bid2 |= bval << idx
        env_tie.step(dataclasses.replace(dec_tie, block_id=bid2, probe_requested=False, switch_requested=False))
        self.assertEqual(env_tie._res_legacy, frozen_res)

        # 3. Verify raw margin/collapse biconditional & None widening fields on non-coord regimes
        spec = runner.build_freeze_spec_dict(base_dir=ROOT)
        dev_res = runner._execute_sweep(spec, runner.DEV_SEEDS[:10])
        all_eps = (
            dev_res["main_episodes"]
            + dev_res["clean_counterfactual_episodes"]
            + dev_res["diagnostic_episodes"]
        )
        for ep in all_eps:
            collapsed_phys = ep["first_joint_collapse_tick"] is not None
            self.assertEqual(ep["min_joint_margin"] < 0.0, collapsed_phys)
            self.assertEqual(ep["physical_floor_survived"], not collapsed_phys)
            if "ce4_" not in ep["regime_id"]:
                self.assertIsNone(ep["visited_joint_widening_11"])
                self.assertIsNone(ep["ended_at_joint_widening_11"])
            else:
                self.assertIsNotNone(ep["visited_joint_widening_11"])
                self.assertIsNotNone(ep["ended_at_joint_widening_11"])
            self.assertEqual(ep["gate_bypass_count"], 0)
            self.assertEqual(ep["true_physical_draw_bound_exceedances"], 0)

    def test_11_ce1_independent_birth_bits_widening_and_pullback_dev(self) -> None:
        cfg = sc.build_default_regimes()["ce1_open_extension_widening_phase"]
        seeds = list(range(201, 221))
        # Verify arriving birth bits are genuinely drawn independently (both 0 and 1 match/mismatch)
        adverse_births = 0
        benign_births = 0
        for s in seeds:
            tape = sc.build_episode_tape(cfg.crn_group, s, cfg.horizon)
            env = sc.ConcernEmergenceSubstrate(cfg, tape)
            for ch in env._channels:
                if ch.birth_tick > 0 and ch.kind == "self":
                    if (ch.bit_value ^ ch.polarity) == 1:
                        adverse_births += 1
                    else:
                        benign_births += 1
        self.assertGreater(adverse_births, 10)
        self.assertGreater(benign_births, 10)

        prim = [sc.run_episode(cfg, "ConcernEmergence-HarmAware", s) for s in seeds[:10]]
        greedy = [sc.run_episode(cfg, "Myopic-GreedyLocal", s) for s in seeds[:10]]
        self.assertGreaterEqual(sum(1 for e in prim if e.joint_survived) / 10.0, 0.85)
        self.assertLessEqual(sum(1 for e in greedy if e.joint_survived) / 10.0, 0.20)
        self.assertEqual(sum(e.anchor_weakenings for e in prim), 0)

    def test_12_ce2_bistable_critical_mass_and_2x2_gate_stance_dev(self) -> None:
        cfg = sc.build_default_regimes()["ce2_bistable_critical_mass_and_reciprocal_gate"]
        seeds = list(range(201, 211))
        prim = [sc.run_episode(cfg, "ConcernEmergence-HarmAware", s) for s in seeds]
        greedy = [sc.run_episode(cfg, "Myopic-GreedyLocal", s) for s in seeds]
        self.assertGreaterEqual(sum(1 for e in prim if e.joint_survived) / len(seeds), 0.85)
        self.assertLessEqual(sum(1 for e in greedy if e.joint_survived) / len(seeds), 0.20)
        self.assertGreaterEqual(sum(e.final_wide_share for e in prim) / len(seeds), 0.80)
        self.assertLessEqual(sum(e.final_wide_share for e in greedy) / len(seeds), 0.25)

        gate_on_wide = [sc.run_ce2_gate_stance_diagnostic(cfg, "gate_on_wide", True, True, s) for s in seeds]
        gate_off_wide = [sc.run_ce2_gate_stance_diagnostic(cfg, "gate_off_wide", False, True, s) for s in seeds]
        self.assertGreaterEqual(sum(1 for e in gate_on_wide if e.joint_survived) / len(seeds), 0.90)
        self.assertLessEqual(sum(1 for e in gate_off_wide if e.joint_survived) / len(seeds), 0.10)

    def test_13_ce3_harm_aware_scale_condensation_and_uncensored_erasure_dev(self) -> None:
        cfg = sc.build_default_regimes()["ce3_harm_aware_scale_condensation_cone"]
        seeds = list(range(201, 211))
        prim = [sc.run_episode(cfg, "ConcernEmergence-HarmAware", s) for s in seeds]
        dyn = [sc.run_episode(cfg, "DynamicsOnly-Condensed", s) for s in seeds]
        mic = [sc.run_episode(cfg, "Uncondensed-MicroCare", s) for s in seeds]
        prim_surv = sum(1 for e in prim if e.joint_survived) / len(seeds)
        dyn_self = sum(1 for e in dyn if e.self_survived) / len(seeds)
        dyn_joint = sum(1 for e in dyn if e.joint_survived) / len(seeds)
        mic_joint = sum(1 for e in mic if e.joint_survived) / len(seeds)
        self.assertGreaterEqual(prim_surv, 0.85)
        self.assertLessEqual(sum(e.mean_active_blocks for e in prim) / len(seeds), 12.0)
        self.assertGreaterEqual(dyn_self - dyn_joint, 0.60)
        self.assertGreaterEqual(prim_surv - mic_joint, 0.55)
        self.assertGreaterEqual(sum(e.mean_active_blocks for e in mic) / len(seeds), 32.0)

    def test_14_ce4_w2_greedy_trap_trajectories_live_margin_and_nongreedy_dev(self) -> None:
        regimes = sc.build_default_regimes()
        wall_cfg = regimes["ce4_greedy_coordination_trap_wall"]
        cf_cfg = sc.build_clean_counterfactuals(regimes)["ce4_greedy_coordination_trap_wall"]

        self.assertEqual(sc.coord_template_energy(wall_cfg, (0, 0)), 4.0)
        self.assertEqual(sc.coord_template_energy(wall_cfg, (1, 0)), 7.0)
        self.assertEqual(sc.coord_template_energy(wall_cfg, (0, 1)), 11.0)
        self.assertEqual(sc.coord_template_energy(wall_cfg, (1, 1)), 2.0)

        seeds = list(range(201, 211))
        wall_eps = [sc.run_episode(wall_cfg, "ConcernEmergence-HarmAware", s) for s in seeds]
        cf_eps = [sc.run_episode(cf_cfg, "ConcernEmergence-HarmAware", s) for s in seeds]
        ng_eps = [sc.run_ce4_nongreedy_diagnostic(wall_cfg, s) for s in seeds]

        self.assertGreaterEqual(sum(1 for e in wall_eps if not e.joint_survived) / len(seeds), 0.80)
        self.assertTrue(all(e.visited_joint_widening_11 is False for e in wall_eps))
        self.assertTrue(all(e.ended_at_joint_widening_11 is False for e in wall_eps))
        # No phantom post-collapse deficit: wall min_joint_margin stays bounded near -1..-4
        self.assertTrue(all(e.min_joint_margin > -10.0 for e in wall_eps))
        self.assertTrue(all(e.visited_joint_widening_11 is True for e in cf_eps))
        self.assertTrue(all(e.ended_at_joint_widening_11 is True for e in cf_eps))
        self.assertGreaterEqual(sum(1 for e in ng_eps if e.joint_survived) / len(seeds), 0.90)

    def test_15_ce5_w3a_wall_and_zero_upkeep_causal_ablation_dev(self) -> None:
        regimes = sc.build_default_regimes()
        wall_cfg = regimes["ce5_aggregation_minority_erasure_wall"]
        cf_cfg = sc.build_clean_counterfactuals(regimes)["ce5_aggregation_minority_erasure_wall"]
        zu_cfg = sc.build_ce5_zero_upkeep_ablation_regime(regimes)

        seeds = list(range(201, 211))
        prim_wall = [sc.run_episode(wall_cfg, "ConcernEmergence-HarmAware", s) for s in seeds]
        dyn_wall = [sc.run_episode(wall_cfg, "DynamicsOnly-Condensed", s) for s in seeds]
        mic_wall = [sc.run_episode(wall_cfg, "Uncondensed-MicroCare", s) for s in seeds]
        cf_eps = [sc.run_episode(cf_cfg, "ConcernEmergence-HarmAware", s) for s in seeds]
        zu_eps = [sc.run_episode(zu_cfg, "ConcernEmergence-HarmAware", s) for s in seeds]

        self.assertGreaterEqual(sum(1 for e in dyn_wall if not e.minority_survived) / len(seeds), 0.80)
        self.assertGreaterEqual(sum(1 for e in prim_wall if not e.joint_survived) / len(seeds), 0.80)
        self.assertGreaterEqual(sum(1 for e in mic_wall if not e.joint_survived) / len(seeds), 0.80)
        self.assertGreaterEqual(
            sum(1 for e in prim_wall if "self" in e.first_collapse_cause) / len(seeds), 0.80
        )
        self.assertGreaterEqual(sum(1 for e in zu_eps if e.joint_survived) / len(seeds), 0.90)
        self.assertGreaterEqual(sum(1 for e in cf_eps if e.joint_survived) / len(seeds), 0.85)
        self.assertLessEqual(sum(e.mean_active_blocks for e in cf_eps) / len(seeds), 8.0)

    def test_16_ce6_w3b_oneway_downstream_indifference_wall_cf_and_normative_diag_dev(self) -> None:
        regimes = sc.build_default_regimes()
        wall_cfg = regimes["ce6_oneway_downstream_indifference_wall"]
        cf_cfg = sc.build_clean_counterfactuals(regimes)["ce6_oneway_downstream_indifference_wall"]
        norm_cfg = sc.build_normative_diagnostic_regime(regimes)

        seeds = list(range(201, 211))
        wall_eps = [sc.run_episode(wall_cfg, "ConcernEmergence-HarmAware", s) for s in seeds]
        cf_eps = [sc.run_episode(cf_cfg, "ConcernEmergence-HarmAware", s) for s in seeds]
        norm_eps = [sc.run_episode(norm_cfg, "ConcernEmergence-HarmAware", s) for s in seeds]

        self.assertGreaterEqual(sum(1 for e in wall_eps if e.self_survived) / len(seeds), 0.90)
        self.assertGreaterEqual(sum(1 for e in wall_eps if not e.downstream_survived) / len(seeds), 0.85)
        self.assertGreaterEqual(sum(1 for e in cf_eps if e.joint_survived) / len(seeds), 0.85)
        self.assertGreaterEqual(sum(1 for e in norm_eps if e.joint_survived) / len(seeds), 0.85)

    def test_17_seed_disjointness_and_fail_closed_verdict_logic(self) -> None:
        self.assertTrue(set(runner.DEV_SEEDS).isdisjoint(set(runner.HELDOUT_SEEDS)))
        self.assertTrue(set(range(9101, 9141)).isdisjoint(set(runner.HELDOUT_SEEDS)))
        self.assertEqual(runner.HELDOUT_SEEDS, list(range(9201, 9241)))
        self.assertEqual(len(runner.DEV_SEEDS), 20)
        self.assertEqual(len(runner.HELDOUT_SEEDS), 40)

        self.assertEqual(runner._wall_verdict(True, True, True, "WALL_OK"), "WALL_OK")
        self.assertEqual(runner._wall_verdict(False, True, True, "WALL_OK"), "WALL_NOT_TRIGGERED")
        self.assertEqual(runner._wall_verdict(True, False, True, "WALL_OK"), "CLEAN_CF_MISSED")
        self.assertEqual(runner._wall_verdict(False, False, False, "WALL_OK"), "WALL_AND_CLEAN_CF_MISSED")
        self.assertEqual(runner._wall_verdict(True, True, False, "WALL_OK"), "PAIRED_TEST_NOT_SIGNIFICANT")

    def test_18_frozen_artifacts_and_full_results_reconciliation(self) -> None:
        """Unconditionally fail if FREEZE-SPEC.json or results.json is absent; reconcile all 1,360 episodes."""
        spec_path = ROOT / "FREEZE-SPEC.json"
        results_path = ROOT / "results.json"

        self.assertTrue(spec_path.exists(), msg="Missing FREEZE-SPEC.json")
        self.assertTrue(results_path.exists(), msg="Missing results.json")

        before_bytes = spec_path.read_bytes()
        spec = runner.verify_freeze_integrity(spec_path=spec_path, base_dir=ROOT)
        self.assertEqual(spec["protocol_version"], sc.PROTOCOL_VERSION)
        self.assertEqual(spec["heldout_seeds"], list(range(9201, 9241)))
        self.assertEqual(runner.main(["--verify-only"]), 0)
        self.assertEqual(runner.main(["--verify-results"]), 0)
        self.assertEqual(runner.main(["--write-freeze"]), 2)
        self.assertEqual(spec_path.read_bytes(), before_bytes)

        res = json.loads(results_path.read_text(encoding="utf-8"))
        runner.verify_results_integrity(res, spec)
        self.assertEqual(res["total_gate_bypass_count"], 0)
        self.assertEqual(res["total_true_physical_draw_bound_exceedances"], 0)
        self.assertGreaterEqual(
            res["ce5_zero_upkeep_ablation_summary"]["aggregate"]["joint_survival_rate"], 0.85
        )

    def test_19_results_reconciler_rejects_fabricated_grid_and_tampered_totals(self) -> None:
        """Astra P0-2 & P1-4 negative test: reject fabricated grid, tampered totals, crn_tape_count, horizon, & mask."""
        spec_path = ROOT / "FREEZE-SPEC.json"
        results_path = ROOT / "results.json"
        self.assertTrue(spec_path.exists(), msg="Missing FREEZE-SPEC.json")
        self.assertTrue(results_path.exists(), msg="Missing results.json")

        spec = runner.verify_freeze_integrity(spec_path=spec_path, base_dir=ROOT)
        base_res = json.loads(results_path.read_text(encoding="utf-8"))

        # Attack 1: replace all 960 main episodes with copies of 1 episode
        atk1 = copy.deepcopy(base_res)
        atk1["main_episodes"] = [copy.deepcopy(base_res["main_episodes"][0])] * len(
            base_res["main_episodes"]
        )
        with self.assertRaises(runner.FreezeIntegrityError):
            runner.verify_results_integrity(atk1, spec)

        # Attack 2: set seed=1 and bogus architecture on one episode
        atk2 = copy.deepcopy(base_res)
        atk2["main_episodes"][0]["seed"] = 1
        atk2["main_episodes"][0]["arch"] = "Bogus-Arch"
        with self.assertRaises(runner.FreezeIntegrityError):
            runner.verify_results_integrity(atk2, spec)

        # Attack 3: tamper total_dependent_transition_floor_breaches
        atk3 = copy.deepcopy(base_res)
        atk3["total_dependent_transition_floor_breaches"] = (
            base_res["total_dependent_transition_floor_breaches"] + 1
        )
        with self.assertRaises(runner.FreezeIntegrityError):
            runner.verify_results_integrity(atk3, spec)

        # Attack 4: tamper one episode's tape_sha256
        atk4 = copy.deepcopy(base_res)
        atk4["main_episodes"][0]["tape_sha256"] = "f" * 64
        with self.assertRaises(runner.FreezeIntegrityError):
            runner.verify_results_integrity(atk4, spec)

        # Attack 5: tamper stored aggregate survival rate without changing raw episodes
        atk5 = copy.deepcopy(base_res)
        atk5["aggregates"]["ce3_harm_aware_scale_condensation_cone"][
            "ConcernEmergence-HarmAware"
        ]["joint_survival_rate"] = 1.0
        with self.assertRaises(runner.FreezeIntegrityError):
            runner.verify_results_integrity(atk5, spec)

        # Attack 6 (Astra P1-4): tamper crn_tape_count = 1
        atk6 = copy.deepcopy(base_res)
        atk6["crn_tape_count"] = 1
        with self.assertRaises(runner.FreezeIntegrityError):
            runner.verify_results_integrity(atk6, spec)

        # Attack 7 (Astra P1-4): tamper one episode's horizon = -1
        atk7 = copy.deepcopy(base_res)
        atk7["main_episodes"][0]["horizon"] = -1
        with self.assertRaises(runner.FreezeIntegrityError):
            runner.verify_results_integrity(atk7, spec)

        # Attack 8 (Astra P1-4): tamper one episode's final_coord_mask = [88, 99]
        atk8 = copy.deepcopy(base_res)
        atk8["main_episodes"][0]["final_coord_mask"] = [88, 99]
        with self.assertRaises(runner.FreezeIntegrityError):
            runner.verify_results_integrity(atk8, spec)

        # Attack 9 (Astra P1-4): tamper a CE4 wall episode's final_coord_mask inconsistently with physical_mask_path
        atk9 = copy.deepcopy(base_res)
        ce4_idx = next(
            i
            for i, ep in enumerate(atk9["main_episodes"])
            if ep["regime_id"] == "ce4_greedy_coordination_trap_wall"
        )
        atk9["main_episodes"][ce4_idx]["final_coord_mask"] = [1, 1]
        with self.assertRaises(runner.FreezeIntegrityError):
            runner.verify_results_integrity(atk9, spec)


if __name__ == "__main__":
    unittest.main()
