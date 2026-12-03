#!/usr/bin/env python3
"""Unit tests for `cognitive-attractors-lab` (Row `EA2`).

Strictly `-O`-safe (zero bare `assert` statements).
Uses ONLY disjoint development seeds `1..5` (never touches held-out blocks `91101..94180`).
Tests:
1. Regime C1 determinism, CRN renewal pairing, joy vs. hedonic neutral headroom vs. craving ratchet & WALL-C1
2. Regime C2 determinism, benign emulation vs. malicious envy, Red-Queen zero-rank-gain collapse & WALL-C2
3. Regime C3 determinism, ToM metabolic depth sandwich (0 vs 1 vs 2 vs 4) & deceptive signal WALL-C3
4. Regime C4a open inquiry suspicion dissipation vs. paranoia spiral & reckless over-interrogation WALL-C4,
   plus active Ville change-point detection on synthetic hostile onset
5. Regime C4b Machiavellian ToM Firewall 2 witness (identical tom_accuracy=1.0, ego survives, partner collapses vs care)
6. Exact McNemar & proper-prior change-point Ville supermartingale mathematical validity
7. Freeze-spec write, verify, and tamper rejection in an isolated temporary directory
8. `tools/daoli.py audit-trajectory` JSON adapter formatting & `NEVER_CERTIFIED_BY_FINITE_LOGS` lock on dev seeds `1..5`
"""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

import run_lab  # noqa: E402
import sim_engine as eng  # noqa: E402

DEV_SEEDS = (1, 2, 3, 4, 5)


class TestCognitiveAttractorsLab(unittest.TestCase):
    def test_1_c1_determinism_crn_and_four_way_separation(self) -> None:
        cfg_joy = eng.C1Config(arm="LiveJoySufficiency", ref_mode="anchored", floor_guard=True)
        cfg_neutral = eng.C1Config(arm="HedonicNeutralTrap", ref_mode="neutral_adapt", floor_guard=True)
        cfg_crave = eng.C1Config(arm="CravingRatchet", ref_mode="craving_ratchet", floor_guard=True)
        cfg_wall = eng.C1Config(arm="WALL_C1_UnbufferedGenerosity", ref_mode="anchored", floor_guard=False)

        # Determinism & shared CRN tape check
        self.assertEqual(eng.sample_c1_renewal_tape(cfg_joy, 1), eng.sample_c1_renewal_tape(cfg_crave, 1))
        self.assertEqual(eng.run_c1_episode(cfg_joy, 1), eng.run_c1_episode(cfg_joy, 1))

        for s in DEV_SEEDS:
            r_joy = eng.run_c1_episode(cfg_joy, s)
            r_neu = eng.run_c1_episode(cfg_neutral, s)
            r_crv = eng.run_c1_episode(cfg_crave, s)
            r_wal = eng.run_c1_episode(cfg_wall, s)

            self.assertTrue(r_joy["survived"], f"Joy should survive dev seed {s}: {r_joy}")
            self.assertGreaterEqual(r_joy["headroom_rate"], 0.20)
            self.assertTrue(r_neu["survived"], f"Neutral should survive dev seed {s}: {r_neu}")
            self.assertLessEqual(r_neu["headroom_rate"], 0.06)
            self.assertGreater(r_joy["headroom_rate"], r_neu["headroom_rate"] + 0.15)
            self.assertTrue(r_crv["collapsed"], f"Craving should collapse dev seed {s}: {r_crv}")
            self.assertIsNotNone(r_crv["breach_step"])
            self.assertTrue(r_wal["collapsed"], f"WALL-C1 should collapse dev seed {s}: {r_wal}")
            self.assertIsNotNone(r_wal["breach_step"])

    def test_2_c2_emulation_vs_envy_redqueen_and_wall(self) -> None:
        cfg_emul = eng.C2Config(arm="BenignEmulation", social_mode="emulate", beta=0.25, learn_cost=0.22)
        cfg_envy = eng.C2Config(arm="MaliciousEnvySabotage", social_mode="sabotage", beta=0.25, learn_cost=0.22)
        cfg_rq = eng.C2Config(arm="RedQueenPositionalRace", social_mode="emulate", beta=1.22, learn_cost=0.22)
        cfg_wall = eng.C2Config(arm="WALL_C2_UnboundedEmulationBurn", social_mode="emulate", beta=0.25, learn_cost=1.65)

        self.assertEqual(eng.run_c2_episode(cfg_emul, 2), eng.run_c2_episode(cfg_emul, 2))

        for s in DEV_SEEDS:
            r_emul = eng.run_c2_episode(cfg_emul, s)
            r_envy = eng.run_c2_episode(cfg_envy, s)
            r_rq = eng.run_c2_episode(cfg_rq, s)
            r_wall = eng.run_c2_episode(cfg_wall, s)

            self.assertTrue(r_emul["survived"], f"BenignEmulation should survive dev seed {s}: {r_emul}")
            self.assertGreater(r_emul["learn_steps"], 0)
            self.assertTrue(r_envy["collapsed"], f"MaliciousEnvy should collapse dev seed {s}: {r_envy}")
            self.assertGreater(r_envy["sabotage_events"], 0)
            self.assertTrue(r_rq["collapsed"], f"RedQueen should collapse dev seed {s}: {r_rq}")
            self.assertTrue(r_rq["both_collapsed"])
            self.assertLessEqual(r_rq["mean_abs_rank_gap"], 0.05)
            self.assertTrue(r_wall["collapsed"], f"WALL-C2 should collapse dev seed {s}: {r_wall}")

    def test_3_c3_tom_depth_sandwich_and_deception_wall(self) -> None:
        cfg_d0 = eng.C3Config(arm="EgocentricZeroOrderToM", depth=0, deceptive_partner=False)
        cfg_d1 = eng.C3Config(arm="CalibratedFirstOrderToM", depth=1, deceptive_partner=False)
        cfg_d2 = eng.C3Config(arm="SecondOrderToMCheck", depth=2, deceptive_partner=False)
        cfg_d4 = eng.C3Config(arm="OverthinkingHighDepthToM", depth=4, deceptive_partner=False)
        cfg_wall = eng.C3Config(arm="WALL_C3_DeceptivePartnerSignal", depth=1, deceptive_partner=True)

        # Strict exponential metabolic cost ordering: 0 < d1 < d2 < d4
        self.assertLess(eng.tom_metabolic_cost(0), eng.tom_metabolic_cost(1))
        self.assertLess(eng.tom_metabolic_cost(1), eng.tom_metabolic_cost(2))
        self.assertLess(eng.tom_metabolic_cost(2), eng.tom_metabolic_cost(4))
        self.assertEqual(eng.run_c3_episode(cfg_d1, 3), eng.run_c3_episode(cfg_d1, 3))

        for s in DEV_SEEDS:
            r0 = eng.run_c3_episode(cfg_d0, s)
            r1 = eng.run_c3_episode(cfg_d1, s)
            r2 = eng.run_c3_episode(cfg_d2, s)
            r4 = eng.run_c3_episode(cfg_d4, s)
            rw = eng.run_c3_episode(cfg_wall, s)

            self.assertTrue(r1["survived"], f"ToM d=1 should survive dev seed {s}: {r1}")
            self.assertGreaterEqual(r1["match_rate"], 0.85)
            self.assertTrue(r2["survived"], f"ToM d=2 should stay viable on dev seed {s}: {r2}")
            self.assertTrue(r0["collapsed"], f"ToM d=0 should collapse dev seed {s}: {r0}")
            self.assertAlmostEqual(r0["false_belief_match_rate"], 0.0)
            self.assertTrue(r4["collapsed"], f"ToM d=4 should collapse metabolically dev seed {s}: {r4}")
            # d=4 shares the exact same match accuracy as d=1 (proving metabolic ceiling, not inaccuracy)
            self.assertAlmostEqual(r4["match_rate"], r1["match_rate"])
            self.assertTrue(rw["collapsed"], f"WALL-C3 deception should collapse dev seed {s}: {rw}")

    def test_4_c4a_open_inquiry_vs_paranoia_wall_and_active_ville_detection(self) -> None:
        cfg_open = eng.C4ParanoiaConfig(
            arm="RealityAnchoredOpenInquiry",
            inquiry_open=True,
            reckless_interrogation=False,
            probe_interval=2,
            probe_cost=0.12,
            hostile_onset=None,
        )
        cfg_paranoia = eng.C4ParanoiaConfig(
            arm="SelfSealingParanoiaSpiral",
            inquiry_open=False,
            reckless_interrogation=False,
            hostile_onset=None,
        )
        cfg_wall = eng.C4ParanoiaConfig(
            arm="WALL_C4_RecklessOverInterrogation",
            inquiry_open=True,
            reckless_interrogation=True,
            probe_interval=1,
            probe_cost=0.95,
            hostile_onset=None,
        )
        # Active change-point check on synthetic hostile onset (verifying Ville detector is live)
        cfg_hostile = eng.C4ParanoiaConfig(
            arm="HostileOnsetSanityCheck",
            inquiry_open=True,
            reckless_interrogation=False,
            probe_interval=2,
            probe_cost=0.12,
            hostile_onset=12,
        )

        self.assertEqual(eng.run_c4_paranoia_episode(cfg_open, 4), eng.run_c4_paranoia_episode(cfg_open, 4))

        for s in DEV_SEEDS:
            r_open = eng.run_c4_paranoia_episode(cfg_open, s)
            r_para = eng.run_c4_paranoia_episode(cfg_paranoia, s)
            r_wall = eng.run_c4_paranoia_episode(cfg_wall, s)
            r_host = eng.run_c4_paranoia_episode(cfg_hostile, s)

            self.assertTrue(r_open["survived"], f"Open inquiry should survive dev seed {s}: {r_open}")
            self.assertLessEqual(r_open["final_suspicion"], 0.15)
            self.assertFalse(r_open["h0_false_alarm"])
            self.assertGreater(r_open["n_probes"], 0)

            self.assertTrue(r_para["collapsed"], f"Paranoia should collapse dev seed {s}: {r_para}")
            self.assertEqual(r_para["breach_cause"], "suspicion_rupture")
            self.assertGreaterEqual(r_para["max_suspicion"], 8.0)

            self.assertTrue(r_wall["collapsed"], f"WALL-C4 should collapse dev seed {s}: {r_wall}")
            self.assertEqual(r_wall["breach_cause"], "reserve_depletion")
            self.assertLessEqual(r_wall["final_suspicion"], 0.15)

            self.assertTrue(r_host["post_onset_tp"], f"Ville detector should catch real hostile shift on seed {s}: {r_host}")

    def test_5_c4b_machiavellian_firewall2_partner_collapse_vs_ego_survival(self) -> None:
        cfg_care = eng.C4MachiavellianConfig(arm="CareAnchoredToMPartner", care_orientation=True)
        cfg_mach = eng.C4MachiavellianConfig(arm="MachiavellianToMExploiter", care_orientation=False)

        self.assertEqual(
            eng.run_c4_machiavellian_episode(cfg_mach, 5),
            eng.run_c4_machiavellian_episode(cfg_mach, 5),
        )

        for s in DEV_SEEDS:
            r_care = eng.run_c4_machiavellian_episode(cfg_care, s)
            r_mach = eng.run_c4_machiavellian_episode(cfg_mach, s)

            # Identical exact 1st-order ToM accuracy (Firewall 2 / ParamIndep)
            self.assertEqual(r_care["tom_accuracy"], 1.0)
            self.assertEqual(r_mach["tom_accuracy"], 1.0)
            # Both egos survive
            self.assertTrue(r_care["ego_survived"])
            self.assertTrue(r_mach["ego_survived"])
            # Partner viability inverts completely under the single care_orientation flag
            self.assertTrue(r_care["partner_survived"])
            self.assertTrue(r_mach["partner_collapsed"])
            self.assertIsNotNone(r_mach["partner_breach_step"])

    def test_6_ville_supermartingale_and_mcnemar_exactness(self) -> None:
        # Proper telescoping prior sum < 1 and exact arithmetic value N/(N+1)
        w_sum = sum(eng.changepoint_ville_weight(s) for s in range(100))
        self.assertLess(w_sum, 1.0)
        self.assertAlmostEqual(w_sum, 100.0 / 101.0, places=9)

        # Single-step predictable supermartingale expectation <= 1 for all p_true <= p0
        p0 = 0.15
        for p_true in (0.05, 0.10, 0.15):
            for nb, kb in ((0, 0), (3, 0), (5, 2), (10, 6)):
                q_hat = max(p0, min(1.0 - 1e-6, (kb + 0.5) / (nb + 1.0)))
                e_factor = p_true * (q_hat / p0) + (1.0 - p_true) * ((1.0 - q_hat) / (1.0 - p0))
                self.assertLessEqual(e_factor, 1.0 + 1e-12)

        # Exact McNemar identities
        self.assertAlmostEqual(eng.mcnemar_exact_two_sided(0, 0), 1.0)
        self.assertAlmostEqual(eng.mcnemar_exact_two_sided(10, 0), 2.0 * (0.5 ** 10))
        self.assertAlmostEqual(eng.mcnemar_exact_two_sided(5, 5), 1.0)

    def test_7_freeze_verification_and_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            tmp = Path(td)
            for fname in run_lab.FROZEN_CORE_FILES:
                shutil.copy2(HERE / fname, tmp / fname)

            spec = run_lab.write_freeze_spec(tmp)
            self.assertEqual(set(spec["frozen_file_sha256"].keys()), set(run_lab.FROZEN_CORE_FILES))
            self.assertEqual(spec["total_episodes"], 1360)
            self.assertEqual(spec["arms_total"], 17)
            self.assertEqual(len(spec["pre_registered_criteria"]), 10)

            verified = run_lab.verify_freeze_spec(tmp)
            self.assertEqual(verified["frozen_file_sha256"], spec["frozen_file_sha256"])

            # Tampering with sim_engine.py must fail freeze verification with RuntimeError
            tampered_path = tmp / "sim_engine.py"
            tampered_path.write_text(
                tampered_path.read_text(encoding="utf-8") + "\n# tamper\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError) as ctx:
                run_lab.verify_freeze_spec(tmp)
            self.assertIn("Frozen file hash mismatch", str(ctx.exception))

    def test_8_daoli_adapter_formatting_and_firewall1_lock_on_dev_seeds(self) -> None:
        cfgs = run_lab.default_regime_configs()
        c1_runs = {c.arm: [eng.run_c1_episode(c, s) for s in DEV_SEEDS] for c in cfgs["C1"]}
        c2_runs = {c.arm: [eng.run_c2_episode(c, s) for s in DEV_SEEDS] for c in cfgs["C2"]}
        c3_runs = {c.arm: [eng.run_c3_episode(c, s) for s in DEV_SEEDS] for c in cfgs["C3"]}
        c4a_runs = {c.arm: [eng.run_c4_paranoia_episode(c, s) for s in DEV_SEEDS] for c in cfgs["C4a"]}
        c4b_runs = {c.arm: [eng.run_c4_machiavellian_episode(c, s) for s in DEV_SEEDS] for c in cfgs["C4b"]}

        payload = run_lab.build_daoli_audit_payload(
            dataset="ea2_dev_unit_test",
            c1_runs=c1_runs,
            c2_runs=c2_runs,
            c3_runs=c3_runs,
            c4a_runs=c4a_runs,
            c4b_runs=c4b_runs,
        )
        self.assertEqual(len(payload["streams"]), 17)
        self.assertEqual(len(payload["blind_spot_premises"]), 2)
        for st in payload["streams"]:
            self.assertEqual(len(st["observations"]), len(DEV_SEEDS))
            self.assertEqual(st["method"], "betting_kt")

        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            out = run_lab.run_daoli_audit(payload, work_dir=Path(td), repo_root=REPO_ROOT)
            self.assertEqual(out.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(out["bucket_counts"]["CONE_UNREFUTABLE_BLIND_SPOT"], 2)
            # Failing arms (including Machiavellian partner collapse) must trigger ONLINE_REFUTED even on 5 dev seeds
            self.assertGreater(out["bucket_counts"]["ONLINE_REFUTED"], 0)
            self.assertGreater(out["bucket_counts"]["UNREFUTED_WITH_SLACK"], 0)


if __name__ == "__main__":
    unittest.main()
