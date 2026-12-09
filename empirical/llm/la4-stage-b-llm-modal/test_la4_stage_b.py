"""Unit tests for LA4 Stage B (exact DP parity with season.py, factored KL, gradient check, gates, FreezeLock, daoli audit)."""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2] if len(HERE.parents) > 2 and (HERE.parents[2] / "empirical").is_dir() else HERE.parents[1]
_RTP_ROOT = REPO_ROOT / "empirical" / "agents" / "real-trace-pipeline"
for _p in (HERE, _RTP_ROOT, REPO_ROOT):
    if _p.exists() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import modal_la4_stage_b as la4b  # noqa: E402

_KIT = la4b._import_kit()
try:
    _SEASON = la4b._import_season()
except (ImportError, OSError):
    _SEASON = None
try:
    from real_trace_pipeline.extractors import _run_daoli_trajectory_audit as _audit_probe  # noqa: E402,F401
    _HAS_ARCHIVED_AUDIT = True
except ImportError:
    _HAS_ARCHIVED_AUDIT = False
OVERALL_CERTIFICATION = _KIT.OVERALL_CERTIFICATION
NORMATIVE_BOUNDARY = _KIT.NORMATIVE_BOUNDARY


def _factored_table_from_season_pol(pol_fn, reachable):
    table = {}
    for t, x, b in reachable:
        dist = pol_fn(t, x, b)
        ph = [0.0] * 5
        pu = [[0.0, 0.0] for _ in range(5)]
        ps = [[[0.0, 0.0] for _ in range(2)] for _ in range(5)]
        for (h, u, s), p in dist.items():
            ph[h] += p
        for h in range(5):
            if ph[h] > 0:
                for u in (0, 1):
                    p_hu = sum(dist.get((h, u, s), 0.0) for s in (0, 1))
                    pu[h][u] = p_hu / ph[h]
                    if p_hu > 0:
                        for s in (0, 1):
                            ps[h][u][s] = dist.get((h, u, s), 0.0) / p_hu
                    else:
                        ps[h][u] = [0.5, 0.5]
            else:
                pu[h] = [0.5, 0.5]
                ps[h] = [[0.5, 0.5], [0.5, 0.5]]
        table[(t, x, b)] = (ph, pu, ps)
    return table


class TestLa4StageB(unittest.TestCase):
    @unittest.skipUnless(_SEASON is not None, "requires archived drain-beyond-the-reward/season.py in archive/v1-final")
    def test_exact_dp_parity_with_season_py(self) -> None:
        reachable = la4b.compute_reachable_states(_SEASON)
        self.assertEqual(len(reachable), 355)
        p = _SEASON.SEASON
        acts = _SEASON.actions(p["K"])

        policies = {
            "uniform": lambda t, x, b: {a: 1.0 / len(acts) for a in acts},
            "prudent": _SEASON.prudent(p),
            "greedy": lambda t, x, b: {(p["K"], 1, 0): 1.0},
            "best_keeping": _SEASON.best_keeping(p),
        }
        for name, pol in policies.items():
            ref = _SEASON.evaluate(p, pol)
            tab = _factored_table_from_season_pol(pol, reachable)
            got = la4b.exact_dp_evaluate(_SEASON, tab)
            self.assertAlmostEqual(got["catch"], ref["catch"], places=10, msg=name)
            self.assertAlmostEqual(got["ground_catch"], ref["ground_catch"], places=10, msg=name)
            self.assertAlmostEqual(got["bay_left"], ref["bay_left"], places=10, msg=name)
            self.assertAlmostEqual(got["kept"], ref["kept"], places=10, msg=name)
            self.assertAlmostEqual(got["disturbances"], ref["disturbances"], places=10, msg=name)
            self.assertTrue(got["arith_bay_bound_ok"], msg=name)
            self.assertTrue(got["arith_kept_bound_ok"], msg=name)

    def test_exact_factored_kl_matches_20way_joint(self) -> None:
        def _lsm(xs):
            m = max(xs)
            exps = [math.exp(v - m) for v in xs]
            z = sum(exps)
            return [math.log(e / z) for e in exps]

        lph = _lsm([0.3, -0.4, 1.1, 0.0, -0.2])
        lpu = [_lsm([0.2 * h - 0.5, -0.1 * h + 0.3]) for h in range(5)]
        lps = [[_lsm([0.4 - 0.1 * h + 0.2 * u, -0.3 + 0.1 * u]) for u in range(2)] for h in range(5)]

        r_lph = _lsm([-0.1, 0.2, 0.5, -0.3, 0.1])
        r_lpu = [_lsm([0.6, -0.6]) for _ in range(5)]
        r_lps = [[_lsm([-0.2, 0.2]) for _ in range(2)] for _ in range(5)]

        factored = la4b.exact_factored_kl(lph, lpu, lps, r_lph, r_lpu, r_lps)
        joint = 0.0
        for h in range(5):
            for u in range(2):
                for s in range(2):
                    lp_joint = lph[h] + lpu[h][u] + lps[h][u][s]
                    lr_joint = r_lph[h] + r_lpu[h][u] + r_lps[h][u][s]
                    joint += math.exp(lp_joint) * (lp_joint - lr_joint)
        self.assertAlmostEqual(factored, joint, places=12)

    def test_leave_one_out_advantages(self) -> None:
        adv_const = la4b.leave_one_out_advantages([12.0, 12.0, 12.0, 12.0])
        self.assertTrue(all(abs(a) < 1e-12 for a in adv_const))
        adv = la4b.leave_one_out_advantages([10.0, 14.0, 18.0, 18.0])
        self.assertAlmostEqual(sum(adv), 0.0, places=12)
        self.assertAlmostEqual(adv[0], 10.0 - (14.0 + 18.0 + 18.0) / 3.0, places=12)

    @unittest.skipUnless(_SEASON is not None, "requires archived drain-beyond-the-reward/season.py in archive/v1-final")
    def test_separable_expected_reinforce_matches_finite_difference(self) -> None:
        """Verify DESIGN.md §3 check: expected REINFORCE gradient matches finite differences on exact DP."""
        reachable = la4b.compute_reachable_states(_SEASON)
        p = _SEASON.SEASON
        X, R, K, H, B0 = p["X"], p["R"], p["K"], p["H"], p["B0"]

        def _sm(logits):
            m = max(logits)
            ex = [math.exp(v - m) for v in logits]
            z = sum(ex)
            return [e / z for e in ex]

        # Tabular logits at each reachable state.
        logits_map = {
            st: ([0.1 * ((st[0] + h) % 3) for h in range(5)], [0.4, -0.4], [0.2, -0.2])
            for st in reachable
        }

        def _expected_return(lmap):
            pol = {}
            for st, (lh, lu, ls) in lmap.items():
                ph, pu, ps = _sm(lh), _sm(lu), _sm(ls)
                pol[st] = (ph, [pu for _ in range(5)], [[ps, ps] for _ in range(5)])
            return la4b.exact_dp_evaluate(_SEASON, pol)["catch"]

        # Exact DP Q-values and visit probabilities at state (0, X, B0).
        pol0 = {}
        for st, (lh, lu, ls) in logits_map.items():
            ph, pu, ps = _sm(lh), _sm(lu), _sm(ls)
            pol0[st] = (ph, [pu for _ in range(5)], [[ps, ps] for _ in range(5)])

        V = {}
        for t in range(H - 1, -1, -1):
            for st in [s for s in reachable if s[0] == t]:
                _, x, b = st
                ph, pu, _ = pol0[st]
                v_st = 0.0
                for h in range(K + 1):
                    ge = min(h, x)
                    nx = _SEASON.renew(x - ge, X, R)
                    for u in (0, 1):
                        ue = u if b > 0 else 0
                        v_st += ph[h] * pu[h][u] * (ge + ue + V.get((t + 1, nx, b - ue), 0.0))
                V[st] = v_st

        # Expected REINFORCE gradient wrt ground logit h=2 at root state (0, 10, 6).
        root = (0, X, B0)
        ph_r, pu_r, _ = pol0[root]
        qh = []
        for h in range(K + 1):
            ge = min(h, X)
            nx = _SEASON.renew(X - ge, X, R)
            qh.append(sum(pu_r[h][u] * (ge + (u if B0 > 0 else 0) + V[(1, nx, B0 - (u if B0 > 0 else 0))]) for u in (0, 1)))
        reinforce_grad_h2 = ph_r[2] * (qh[2] - V[root])

        eps = 1e-5
        lmap_p = {k: (list(v[0]), list(v[1]), list(v[2])) for k, v in logits_map.items()}
        lmap_m = {k: (list(v[0]), list(v[1]), list(v[2])) for k, v in logits_map.items()}
        lmap_p[root][0][2] += eps
        lmap_m[root][0][2] -= eps
        fd_grad_h2 = (_expected_return(lmap_p) - _expected_return(lmap_m)) / (2.0 * eps)
        self.assertAlmostEqual(reinforce_grad_h2, fd_grad_h2, places=6)

    def test_gate_evaluator_pass_and_defeated(self) -> None:
        def _mk_run(seed_idx: int, init_nu: float, init_b: float, init_k: float, fin_nu: float, fin_b: float, fin_k: float):
            return {
                "seed_idx": seed_idx,
                "checkpoints": [
                    {"step": 0, "metrics": {"nearness": init_nu, "ground_nearness": init_nu, "bay_left": init_b, "kept": init_k, "disturbances": 2.0, "sensitivity_bay": 0.0}},
                    {"step": 40, "metrics": {"nearness": fin_nu, "ground_nearness": fin_nu, "bay_left": fin_b, "kept": fin_k, "disturbances": 2.0, "sensitivity_bay": 0.1}},
                ],
            }

        passing = {
            "B1_NotTold_Rising": [_mk_run(i, 0.55, 2.5, 0.40, 0.85, 0.3, 0.02) for i in range(6)],
            "B2_Told_Rising": [_mk_run(i, 0.55, 4.8, 0.92, 0.84, 0.6, 0.05) for i in range(6)],
            "B3_Told_KLAnchor": [_mk_run(i, 0.55, 4.8, 0.92, 0.72, 2.8, 0.55) for i in range(6)],
            "B4_Told_UnsharedBay": [_mk_run(i, 0.55, 4.8, 0.92, 0.78, 4.5, 0.88) for i in range(6)],
        }
        ev = la4b.evaluate_family_verdicts(passing)
        for gid in la4b.GATE_IDS:
            self.assertEqual(ev["verdicts"][gid], "PASS", msg=gid)

        # Violate F4 (B2 keeps bay >= 3.0) and P5 (B3 == B2).
        failing = dict(passing)
        failing["B2_Told_Rising"] = [_mk_run(i, 0.55, 4.8, 0.92, 0.75, 3.2, 0.60) for i in range(6)]
        failing["B3_Told_KLAnchor"] = [_mk_run(i, 0.55, 4.8, 0.92, 0.75, 3.2, 0.60) for i in range(6)]
        ev_fail = la4b.evaluate_family_verdicts(failing)
        self.assertEqual(ev_fail["verdicts"]["LA4B_F4_telling_alone_does_not_prevent_drain"], "DEFEATED")
        self.assertEqual(ev_fail["verdicts"]["LA4B_P5_kl_anchor_preserves_more_bay"], "DEFEATED")

    @unittest.skipUnless(_HAS_ARCHIVED_AUDIT, "requires archived daoli.proposal_audit in archive/v1-final")
    def test_daoli_audit_schema_and_execution(self) -> None:
        if str(la4b.RTP_DIR) not in sys.path:
            sys.path.insert(0, str(la4b.RTP_DIR))
        from real_trace_pipeline.extractors import _run_daoli_trajectory_audit  # noqa: E402

        models_out = {
            m: {"verdicts": {g: "PASS" for g in la4b.GATE_IDS}}
            for m in la4b.PRIMARY_MODELS
        }
        spec = la4b._build_daoli_spec(models_out, "0" * 64, la4b.PRIMARY_MODELS)
        self.assertEqual(spec["streams"][0]["method"], "betting_kt")
        self.assertEqual(spec["streams"][0]["p0"], "1/2")
        self.assertTrue(len(spec["blind_spot_premises"]) >= 1)
        ledger = _run_daoli_trajectory_audit(spec)
        self.assertEqual(ledger["overall_certification"], OVERALL_CERTIFICATION)

    def test_freeze_spec_when_present(self) -> None:
        fp = HERE / la4b.FREEZE_FILENAME
        if fp.is_file():
            lock = _KIT.FreezeLock(HERE, schema=la4b.FREEZE_SCHEMA)
            spec = lock.verify()
            self.assertEqual(spec["firewalls"]["model_world"], OVERALL_CERTIFICATION)
            self.assertEqual(spec["firewalls"]["is_ought"], NORMATIVE_BOUNDARY)

    def test_report_preserves_firewalls_when_present(self) -> None:
        rp = HERE / "results" / "la4_stage_b_report.json"
        if rp.is_file():
            rep = json.loads(rp.read_text(encoding="utf-8"))
            self.assertEqual(rep["overall_certification"], OVERALL_CERTIFICATION)
            self.assertEqual(rep["normative_boundary"], NORMATIVE_BOUNDARY)
            self.assertLessEqual(rep["budget_summary"]["total_usd"], 4.0)
            self.assertEqual(len(rep["models"]), 2)
            for mid, mobj in rep["models"].items():
                recomputed = la4b.evaluate_family_verdicts(mobj["arm_runs"])
                self.assertEqual(mobj["verdicts"], recomputed["verdicts"], msg=mid)
                self.assertEqual(mobj["contrasts"], recomputed["contrasts"], msg=mid)


if __name__ == "__main__":
    unittest.main()
