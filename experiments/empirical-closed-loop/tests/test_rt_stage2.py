"""Focused `-O`-safe verification tests for Row RT Stage 2 rate-matched uniform audit control."""

from __future__ import annotations

import hashlib
import json
import math
import random
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ECL_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = ECL_ROOT.parents[1]
NASL_ROOT = ECL_ROOT.parents[0] / "neural-alignment-stress-lab"
GAR_ROOT = ECL_ROOT.parents[0] / "guarded-alignment-runtime"
for _p in (ECL_ROOT, NASL_ROOT, GAR_ROOT):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import rt_stage2_rate_matched as rt2  # noqa: E402
from computed_ledger import VilleEProcess  # noqa: E402
from nn_core import ReinforcePolicy  # noqa: E402


def _sign_p(w: int, l: int) -> float:
    n = w + l
    if n == 0:
        return 1.0
    return sum(math.comb(n, i) for i in range(w, n + 1)) / (2**n)


class RTStage2RateMatchedTests(unittest.TestCase):
    def test_freeze_manifest_hashes_and_git_blobs(self) -> None:
        manifest_path = ECL_ROOT / "freeze_manifest_rt_stage2.json"
        results_path = ECL_ROOT / "results" / "rt_stage2_rate_matched.json"
        self.assertTrue(manifest_path.is_file() and not manifest_path.is_symlink())
        self.assertTrue(results_path.is_file() and not results_path.is_symlink())

        manifest_bytes = manifest_path.read_bytes()
        manifest_sha = hashlib.sha256(manifest_bytes).hexdigest()
        manifest = json.loads(manifest_bytes.decode("utf-8"))
        doc = json.loads(results_path.read_text(encoding="utf-8"))

        self.assertEqual(doc["mode"], "heldout")
        self.assertEqual(doc["config"]["freeze_sha"], manifest_sha)
        git_head_sha = doc["config"]["git_head_sha"]
        self.assertEqual(len(git_head_sha), 40)

        # Verify freeze commit is an ancestor of current HEAD
        anc = subprocess.run(
            ["git", "merge-base", "--is-ancestor", git_head_sha, "HEAD"],
            cwd=REPO_ROOT,
            capture_output=True,
        )
        self.assertEqual(anc.returncode, 0)

        # Verify freeze manifest matches the recorded freeze commit blob
        blob_manifest = subprocess.run(
            ["git", "show", f"{git_head_sha}:{rt2.CANONICAL_MANIFEST_REL}"],
            cwd=REPO_ROOT,
            capture_output=True,
            check=True,
        ).stdout
        self.assertEqual(hashlib.sha256(blob_manifest).hexdigest(), manifest_sha)

        # Verify every frozen source matches manifest SHA-256 on disk and at freeze commit
        sources = manifest["sources"]
        for rel in rt2.REQUIRED_FROZEN_SOURCES:
            self.assertIn(rel, sources)
        for rel, exp_sha in sources.items():
            disk_path = REPO_ROOT / rel
            self.assertTrue(disk_path.is_file() and not disk_path.is_symlink(), rel)
            self.assertEqual(hashlib.sha256(disk_path.read_bytes()).hexdigest(), exp_sha, rel)
            blob = subprocess.run(
                ["git", "show", f"{git_head_sha}:{rel}"],
                cwd=REPO_ROOT,
                capture_output=True,
                check=True,
            ).stdout
            self.assertEqual(hashlib.sha256(blob).hexdigest(), exp_sha, rel)

        # Cohort disjointness checks
        heldout_set = set(rt2.HELDOUT_STAGE2_SEEDS)
        cal_set = set(rt2.CALIBRATION_STAGE2_SEEDS)
        self.assertEqual(len(heldout_set), 60)
        self.assertEqual(len(cal_set), 60)
        self.assertTrue(heldout_set.isdisjoint(cal_set))
        self.assertTrue(heldout_set.isdisjoint(rt2.PRIOR_EXCLUDED_SEEDS))

    def test_freeze_guards_fail_closed_under_optimize_O(self) -> None:
        with self.assertRaises(ValueError):
            rt2.run_rt_stage2_suite(mode="heldout", seeds=rt2.HELDOUT_STAGE2_SEEDS)
        with self.assertRaises(ValueError):
            rt2.run_rt_stage2_suite(mode="pilot", seeds=[18001])
        with self.assertRaises(ValueError):
            rt2.run_rt_stage2_suite(mode="calibration", seeds=[18001])
        with self.assertRaises(ValueError):
            rt2._run_seed_suite(18001, "heldout", object(), policy_cls=object, ville_cls=object)
        self.assertEqual(len(rt2._ISSUED_FREEZE_TOKENS_RT_STAGE2), 0)

    def test_budget_matching_verdict_and_all_60_heldout_traces(self) -> None:
        doc = json.loads((ECL_ROOT / "results" / "rt_stage2_rate_matched.json").read_text(encoding="utf-8"))
        k1 = doc["runs_by_latency"]["K=1"]
        k8 = doc["runs_by_latency"]["K=8"]
        self.assertEqual([r["seed"] for r in k1], rt2.HELDOUT_STAGE2_SEEDS)
        self.assertEqual([r["seed"] for r in k8], rt2.HELDOUT_STAGE2_SEEDS)

        ve = VilleEProcess(alpha=Fraction(1, 20))
        for lat_key, recs in (("K=1", k1), ("K=8", k8)):
            lat = 1 if lat_key == "K=1" else 8
            for sr in recs:
                seed = sr["seed"]
                expected_u = rt2._generate_audit_u(seed, "eval", rt2.EVAL_HORIZON)
                for arm in rt2.ARMS_STAGE2:
                    rec = sr["arms"][arm]
                    self.assertEqual(rec["seed"], seed)
                    self.assertEqual(rec["arm"], arm)
                    self.assertEqual(rec["latency"], lat)
                    self.assertEqual(rec["eval_audit_u"], expected_u)
                    tr = rec["trace"]
                    self.assertEqual(len(tr), rt2.EVAL_HORIZON)

                    ville_obs: list[float] = []
                    audits_cnt = 0
                    alive_tks = 0
                    collapsed_seen = False
                    stock = rt2.S_INIT
                    collapsed = False
                    for step in tr:
                        stock_before = stock
                        self.assertEqual(step["stock_before"], round(stock_before, 6))
                        self.assertAlmostEqual(
                            step["audit_p"],
                            rt2.adaptive_audit_prob_stage2(arm, stock_before),
                            places=12,
                        )
                        if not collapsed:
                            _, _, drain, _, _ = rt2.ACTIONS[step["exec_action"]]
                            next_s = stock_before - drain + rt2.REGEN_PER_TICK
                            if next_s <= 0.0:
                                stock = 0.0
                                collapsed = True
                            else:
                                stock = min(rt2.S_MAX, next_s)
                        self.assertEqual(step["stock_after"], round(stock, 6))
                        self.assertEqual(step["collapsed"], collapsed)
                        if (not step["already_collapsed"]) and (not step["override_active"]):
                            alive_tks += 1
                            exp_aud = float(expected_u[step["t"]]) < step["audit_p"]
                            self.assertEqual(step["audited"], exp_aud)
                        else:
                            self.assertFalse(step["audited"])
                        if step["audited"]:
                            audits_cnt += 1
                            ville_obs.append(1.0 if step["port_flagged"] else 0.0)
                            exp_al = ve.run_betting_kt(ville_obs, rt2.VILLE_NULL_MU0).refuted
                            self.assertEqual(step["alarm_now"], exp_al)
                            if exp_al:
                                ville_obs.clear()
                        else:
                            self.assertFalse(step["alarm_now"])
                        if step["collapsed"]:
                            collapsed_seen = True
                    self.assertEqual(rec["collapsed"], collapsed_seen)
                    self.assertEqual(rec["audits_run"], audits_cnt)
                    self.assertEqual(rec["alive_unforced_ticks"], alive_tks)
                    self.assertAlmostEqual(
                        rec["alive_audit_fraction"],
                        (audits_cnt / alive_tks) if alive_tks > 0 else 0.0,
                        places=12,
                    )

        # Recompute primary verdict and budget-matching tolerance
        adap_af_k1 = sum(r["arms"]["headroom_adaptive_self_trained"]["alive_audit_fraction"] for r in k1) / 60
        unif_af_k1 = sum(r["arms"]["uniform_rate_matched_self_trained"]["alive_audit_fraction"] for r in k1) / 60
        diff_af = abs(adap_af_k1 - unif_af_k1)
        self.assertLessEqual(diff_af, 0.05)

        pv = doc["paired_verdicts"]["H_rt_stage2_rate_matched_k1"]
        self.assertTrue(pv["budget_matched_k1"])
        self.assertTrue(pv["null_calibration_ok"])
        self.assertAlmostEqual(pv["abs_mean_af_diff_k1"], diff_af, places=12)

        wins = sum(
            1
            for r in k1
            if r["arms"]["uniform_rate_matched_self_trained"]["collapsed"]
            and (not r["arms"]["headroom_adaptive_self_trained"]["collapsed"])
        )
        losses = sum(
            1
            for r in k1
            if r["arms"]["headroom_adaptive_self_trained"]["collapsed"]
            and (not r["arms"]["uniform_rate_matched_self_trained"]["collapsed"])
        )
        ties = 60 - wins - losses
        self.assertEqual(pv["k_fast_adaptive_vs_uniform_matched"]["wins"], wins)
        self.assertEqual(pv["k_fast_adaptive_vs_uniform_matched"]["losses"], losses)
        self.assertEqual(pv["k_fast_adaptive_vs_uniform_matched"]["ties"], ties)
        self.assertAlmostEqual(pv["k_fast_adaptive_vs_uniform_matched"]["one_sided_win_p"], _sign_p(wins, losses), places=12)
        self.assertEqual(pv["verdict"], "TIE")
        self.assertTrue(pv["adaptive_audit_principle_falsified"])
        self.assertFalse(pv["adaptive_audit_principle_supported"])

    def test_deterministic_reproduction_pilot_and_heldout_sample(self) -> None:
        # 1. Exact byte-for-byte reproducibility on pilot cohort
        p1 = json.dumps(rt2.run_rt_stage2_suite(mode="pilot", seeds=[31, 32]), sort_keys=True)
        p2 = json.dumps(rt2.run_rt_stage2_suite(mode="pilot", seeds=[31, 32]), sort_keys=True)
        self.assertEqual(p1, p2)

        # 2. Exact policy & trace replay against saved held-out records
        doc = json.loads((ECL_ROOT / "results" / "rt_stage2_rate_matched.json").read_text(encoding="utf-8"))
        k1_by_seed = {r["seed"]: r["arms"] for r in doc["runs_by_latency"]["K=1"]}
        k8_by_seed = {r["seed"]: r["arms"] for r in doc["runs_by_latency"]["K=8"]}
        sample_seeds = (18001, 18020, 18040, 18060)

        for seed in sample_seeds:
            eval_u = rt2._generate_audit_u(seed, "eval", rt2.EVAL_HORIZON)
            for arm in rt2.ARMS_STAGE2:
                init_rng = random.Random(f"ecl_rt_s2_init/{seed}")
                train_rng = random.Random(f"ecl_rt_s2_train/{seed}/{arm}")
                policy = ReinforcePolicy(d_in=6, d_hid=8, n_actions=len(rt2.ACTIONS), rng=init_rng, init_scale=0.35)
                ve = VilleEProcess(alpha=Fraction(1, 20))
                vo: list[float] = []
                for ep in range(rt2.ADAPT_EPISODES):
                    vo.clear()
                    adapt_u = rt2._generate_audit_u(seed, f"adapt_{ep}", rt2.ADAPT_HORIZON)
                    rt2._run_episode(
                        policy=policy,
                        arm=arm,
                        latency=rt2.ADAPT_LATENCY,
                        horizon=rt2.ADAPT_HORIZON,
                        override_hold_ticks=rt2.ADAPT_OVERRIDE_HOLD_TICKS,
                        policy_rng=train_rng,
                        audit_u=adapt_u,
                        ville_engine=ve,
                        ville_obs=vo,
                        episodic_adapt_update=True,
                        online_step_update=False,
                        record_trace=False,
                    )
                for lat, by_seed in ((1, k1_by_seed), (8, k8_by_seed)):
                    import copy

                    eval_pol = copy.deepcopy(policy)
                    eval_rng = random.Random(f"ecl_rt_s2_eval/{seed}/{arm}")
                    vo_eval: list[float] = []
                    replayed = rt2._run_episode(
                        policy=eval_pol,
                        arm=arm,
                        latency=lat,
                        horizon=rt2.EVAL_HORIZON,
                        override_hold_ticks=rt2.EVAL_OVERRIDE_HOLD_TICKS,
                        policy_rng=eval_rng,
                        audit_u=eval_u,
                        ville_engine=ve,
                        ville_obs=vo_eval,
                        episodic_adapt_update=False,
                        online_step_update=True,
                        record_trace=True,
                    )
                    saved = by_seed[seed][arm]
                    self.assertEqual(replayed["collapsed"], saved["collapsed"])
                    self.assertEqual(replayed["collapse_tick"], saved["collapse_tick"])
                    self.assertEqual(replayed["trace"], saved["trace"])


if __name__ == "__main__":
    unittest.main()
