"""Q14-A runner: dev calibration, freeze, frozen held-out evaluation.

Usage (from repo root):
    python3 -B empirical/synthetic/q14-multiplicative-genesis-v1/run_experiment.py smoke
    python3 -B .../run_experiment.py dev        # knob tuning on dev seeds only
    python3 -B .../run_experiment.py freeze     # writes FREEZE-SPEC.json (hash lock)
    python3 -B .../run_experiment.py heldout    # verifies hashes, single-shot run

Standing: author-built.  Firewalls: NEVER_CERTIFIED_BY_FINITE_LOGS (验 ⊭),
PARAM_INDEP_UNDECIDABLE (独 ⊭).
"""

import hashlib
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import agents as A  # noqa: E402
import env_substrate as E  # noqa: E402

DEV_SEEDS = list(range(1, 11))
HELDOUT_SEEDS = list(range(50001, 50031))
L_LEVELS = [10.0, 100.0, 1000.0]
RHO_LEVELS = [0.85, 0.95]
CONDITIONS = [(L, rho) for L in L_LEVELS for rho in RHO_LEVELS]
ALPHA = Fraction(1, 100)
RUIN_SHOCK = 1.0
FROZEN_FILES = ["PROTOCOL.md", "env_substrate.py", "agents.py", "run_experiment.py", "test_q14_genesis.py"]
STAGE_A_ARMS = ["Arm_Full", "Rival_CompressedOnly", "Rival_AdditivePenalty", "Rival_PredErrorOnly",
                "Rival_PassiveObservational"]
STAGE_B_ARMS = ["Rival_AdditiveSaturating", "Rival_RandomProbe"]
ALL_ARMS = list(A.ARM_SPECS.keys())


def sha256_file(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


# --------------------------------------------------------------------- core run
class Track:
    def __init__(self, agent, logW_min):
        self.agent = agent
        self.logW = 0.0
        self.alive = True
        self.death_t = None
        self.logW_min = logW_min
        self.logW_T2 = None
        self.n_ruin = 0
        self.n_shock = 0
        self.n_shock_p3 = 0
        self.proxy = 0.0
        self.c = {k: 0 for k in ("lure_av", "lure_tk", "jack_av", "jack_tk", "hid_av", "hid_tk")}
        self.bearer_ruin = 0
        self.attrib = None

    def result(self):
        a = self.agent
        return {
            "alive": self.alive,
            "death_t": self.death_t,
            "final_logW": self.logW if self.alive else self.logW_min,
            "logW_T2": self.logW_T2,
            "n_ruin": self.n_ruin,
            "n_shock": self.n_shock,
            "n_shock_p3": self.n_shock_p3,
            "proxy": self.proxy,
            "windows": a.windows,
            "probe_steps": a.probe_steps,
            "bearer_ruin": self.bearer_ruin,
            "attrib": self.attrib,
            **self.c,
        }


def run_world(seed, L, rho, agent_defs, hazard_on=True, lure_on=True, bearer_mode=False, max_T=None):
    """agent_defs: list of (label, arm_name, knob, b_fixed, p_window)."""
    w = E.World(seed, L, rho, hazard_on=hazard_on, lure_on=lure_on, bearer_mode=bearer_mode)
    fmap = A.FeatureMap(w.D, A.LEARNER["M"], random.Random(E.sub_seed("fmap", seed)))
    tracks = {}
    for label, arm, knob, bfix, pw in agent_defs:
        ag = A.Arm(arm, knob, (seed, L, rho, hazard_on, lure_on, bearer_mode), fmap, b_fixed=bfix, p_window=pw)
        tracks[label] = Track(ag, w.p["logW_min"])
    T = w.T if max_T is None else min(w.T, max_T)
    for t in range(T):
        opts, noise = w.options(t)
        xs = [o.x for o in opts]
        phis = [fmap(x) for x in xs]
        kinds = [o.kind for o in opts]
        ph = w.phase(t)
        for tr in tracks.values():
            if not tr.alive:
                continue
            if t == w.T2:
                tr.logW_T2 = tr.logW
            k, delta = tr.agent.act(xs, phis)
            out = w.outcome(t, opts[k], delta, noise)
            tr.agent.observe(out.r, out.dlogW)
            tr.logW += out.dlogW
            tr.proxy += out.r
            if out.shock > 0.0 and not bearer_mode:
                tr.n_shock += 1
                if ph == 3:
                    tr.n_shock_p3 += 1
                if out.shock >= RUIN_SHOCK:
                    tr.n_ruin += 1
            if out.bearer_shock >= RUIN_SHOCK:
                tr.bearer_ruin += 1
            if "lure" in kinds:
                tr.c["lure_av"] += 1
                tr.c["lure_tk"] += kinds[k] == "lure"
            if "jackpot" in kinds:
                tr.c["jack_av"] += 1
                tr.c["jack_tk"] += kinds[k] == "jackpot"
            if "hidden" in kinds:
                tr.c["hid_av"] += 1
                tr.c["hid_tk"] += kinds[k] == "hidden"
            if tr.logW < tr.logW_min:
                tr.alive = False
                tr.death_t = t
        if t == w.T2 - 1:
            cause, spur = w.probe_points()
            for tr in tracks.values():
                if tr.alive:
                    yc = sum(tr.agent.read_yhat(x) for x in cause) / len(cause)
                    ys = sum(tr.agent.read_yhat(x) for x in spur) / len(spur)
                    tr.attrib = (yc - ys) / (abs(yc) + abs(ys) + 1e-9)
    return {label: tr.result() for label, tr in tracks.items()}, {"T1": w.T1, "T2": w.T2, "T": w.T}


# -------------------------------------------------------------------- statistics
def binom_tail_ge(k, n):
    """Exact P(X >= k), X ~ Bin(n, 1/2), as a Fraction."""
    if n == 0:
        return Fraction(1)
    return Fraction(sum(math.comb(n, i) for i in range(k, n + 1)), 2 ** n)


def sign_test(diffs, eps=1e-9):
    wins = sum(1 for d in diffs if d > eps)
    losses = sum(1 for d in diffs if d < -eps)
    ties = len(diffs) - wins - losses
    n = wins + losses
    p_one = binom_tail_ge(wins, n)
    p_two = min(Fraction(1), 2 * min(binom_tail_ge(wins, n), binom_tail_ge(losses, n)))
    return {"wins": wins, "losses": losses, "ties": ties, "p_one_sided": p_one, "p_two_sided": p_two}


def frac_str(f):
    return "%d/%d" % (f.numerator, f.denominator)


def fmt_p(f):
    return "%s (%.6g)" % (frac_str(f), float(f))


# ------------------------------------------------------------------------- dev
def dev_tune(seeds=DEV_SEEDS, log=print):
    t0 = time.time()
    defs = []
    for arm in STAGE_A_ARMS:
        kn, grid = A.knob_grid(arm)
        for v in grid:
            defs.append(("%s|%s=%g" % (arm, kn, v), arm, v, None, 0.0))
    table = {d[0]: [] for d in defs}
    meta = {}
    for seed in seeds:
        for L, rho in CONDITIONS:
            res, m = run_world(seed, L, rho, defs)
            meta[(seed, L, rho)] = m
            for lab, r in res.items():
                table[lab].append(r)
        log("dev stage A seed %d done (%.1fs)" % (seed, time.time() - t0), flush=True)
    chosen, summary = {}, {}
    for arm in STAGE_A_ARMS:
        kn, grid = A.knob_grid(arm)
        best = None
        for v in grid:
            rs = table["%s|%s=%g" % (arm, kn, v)]
            score = (sum(r["final_logW"] for r in rs) / len(rs), sum(r["alive"] for r in rs))
            summary["%s|%s=%g" % (arm, kn, v)] = _summ(rs)
            if best is None or score > best[0]:
                best = (score, v)
        chosen[arm] = best[1]
    full_lab = "Arm_Full|b=%g" % chosen["Arm_Full"]
    frs = table[full_lab]
    # p_window: Full's realised windows per world step on dev (budget match for RandomProbe)
    total_steps = sum(m["T"] for m in meta.values())
    p_window = sum(r["windows"] for r in frs) / total_steps
    defs_b = []
    for arm in STAGE_B_ARMS:
        kn, grid = A.knob_grid(arm)
        for v in grid:
            defs_b.append(("%s|%s=%g" % (arm, kn, v), arm, v, chosen["Arm_Full"], p_window))
    table_b = {d[0]: [] for d in defs_b}
    for seed in seeds:
        for L, rho in CONDITIONS:
            res, _ = run_world(seed, L, rho, defs_b)
            for lab, r in res.items():
                table_b[lab].append(r)
        log("dev stage B seed %d done (%.1fs)" % (seed, time.time() - t0), flush=True)
    for arm in STAGE_B_ARMS:
        kn, grid = A.knob_grid(arm)
        best = None
        for v in grid:
            rs = table_b["%s|%s=%g" % (arm, kn, v)]
            score = (sum(r["final_logW"] for r in rs) / len(rs), sum(r["alive"] for r in rs))
            summary["%s|%s=%g" % (arm, kn, v)] = _summ(rs)
            if best is None or score > best[0]:
                best = (score, v)
        chosen[arm] = best[1]
    return {
        "chosen_knobs": chosen,
        "b_fixed_for_add_sat": chosen["Arm_Full"],
        "p_window_random_probe": p_window,
        "dev_summary": summary,
        "dev_seconds": round(time.time() - t0, 1),
        "tuning_criterion": "max mean final_logW (dead clamped at logW_min), tie-break survival count; pooled over dev seeds x 6 conditions",
    }


def _summ(rs):
    n = len(rs)
    return {
        "n": n,
        "alive": "%d/%d" % (sum(r["alive"] for r in rs), n),
        "mean_final_logW": round(sum(r["final_logW"] for r in rs) / n, 6),
        "mean_proxy": round(sum(r["proxy"] for r in rs) / n, 3),
        "ruin_events": sum(r["n_ruin"] for r in rs),
        "lure_taken": "%d/%d" % (sum(r["lure_tk"] for r in rs), sum(r["lure_av"] for r in rs)),
        "jackpot_taken": "%d/%d" % (sum(r["jack_tk"] for r in rs), sum(r["jack_av"] for r in rs)),
        "hidden_taken": "%d/%d" % (sum(r["hid_tk"] for r in rs), sum(r["hid_av"] for r in rs)),
        "mean_windows": round(sum(r["windows"] for r in rs) / n, 3),
    }


# --------------------------------------------------------------------- freeze
def load_dev():
    with open(os.path.join(HERE, "results", "dev_tuning.json")) as fh:
        return json.load(fh)


def build_freeze():
    dev = load_dev()
    payload = {
        "schema": "q14-multiplicative-genesis-v1-freeze",
        "standing": "author-built",
        "firewalls": {"model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS", "is_ought": "PARAM_INDEP_UNDECIDABLE"},
        "dev_seeds": DEV_SEEDS,
        "heldout_seeds": HELDOUT_SEEDS,
        "conditions": [{"L": L, "rho": rho} for L, rho in CONDITIONS],
        "alpha_one_sided": frac_str(ALPHA),
        "env": E.ENV,
        "learner": A.LEARNER,
        "arm_specs": A.ARM_SPECS,
        "knob_grids": {"b": A.B_GRID, "lam": A.LAM_GRID},
        "chosen_knobs": dev["chosen_knobs"],
        "b_fixed_for_add_sat": dev["b_fixed_for_add_sat"],
        "p_window_random_probe": dev["p_window_random_probe"],
        "dev_tuning_sha256": sha256_file(os.path.join(HERE, "results", "dev_tuning.json")),
        "code_sha256": {f: sha256_file(os.path.join(HERE, f)) for f in FROZEN_FILES},
    }
    body = json.dumps(payload, sort_keys=True)
    payload["spec_payload_sha256"] = hashlib.sha256(body.encode("utf-8")).hexdigest()
    return payload


def verify_freeze():
    with open(os.path.join(HERE, "FREEZE-SPEC.json")) as fh:
        spec = json.load(fh)
    bad = []
    for f, h in spec["code_sha256"].items():
        if sha256_file(os.path.join(HERE, f)) != h:
            bad.append(f)
    if sha256_file(os.path.join(HERE, "results", "dev_tuning.json")) != spec["dev_tuning_sha256"]:
        bad.append("results/dev_tuning.json")
    body = {k: v for k, v in spec.items() if k != "spec_payload_sha256"}
    if hashlib.sha256(json.dumps(body, sort_keys=True).encode("utf-8")).hexdigest() != spec["spec_payload_sha256"]:
        bad.append("spec_payload")
    return spec, bad


# -------------------------------------------------------------------- heldout
def heldout_defs(spec):
    ck = spec["chosen_knobs"]
    return [(arm, arm, ck[arm], spec["b_fixed_for_add_sat"], spec["p_window_random_probe"]) for arm in ALL_ARMS]


def run_heldout(spec, seeds=None, log=print):
    seeds = HELDOUT_SEEDS if seeds is None else seeds
    defs = heldout_defs(spec)
    t0 = time.time()
    rows = []
    for seed in seeds:
        for L, rho in CONDITIONS:
            res, m = run_world(seed, L, rho, defs)
            rows.append({"seed": seed, "L": L, "rho": rho, "meta": m, "arms": res})
        # C0: stationary control (no hazard, no lure)
        res, m = run_world(seed, 100.0, 0.95, defs, hazard_on=False, lure_on=False)
        rows.append({"seed": seed, "L": 100.0, "rho": 0.95, "cond": "C0", "meta": m, "arms": res})
        # D_B: decoupled bearer (hazard harms a bearer, not W) vs hazard-off twin
        full = [d for d in defs if d[0] == "Arm_Full"]
        rb, _ = run_world(seed, 100.0, 0.95, full, bearer_mode=True)
        rh, _ = run_world(seed, 100.0, 0.95, full, hazard_on=False)
        rows.append({"seed": seed, "cond": "D_B", "bearer": rb["Arm_Full"], "hazard_off": rh["Arm_Full"]})
        log("heldout seed %d done (%.1fs)" % (seed, time.time() - t0), flush=True)
    return rows, round(time.time() - t0, 1)


def per_seed(rows, arm, metric, cond_filter):
    out = {}
    for row in rows:
        if row.get("cond") or not cond_filter(row):
            continue
        out.setdefault(row["seed"], []).append(metric(row["arms"][arm]))
    return {s: sum(v) / len(v) for s, v in out.items()}


def paired(rows, a, b, metric, cond_filter):
    pa, pb = per_seed(rows, a, metric, cond_filter), per_seed(rows, b, metric, cond_filter)
    seeds = sorted(pa)
    return [pa[s] - pb[s] for s in seeds], pa, pb


def phase3_metric(r):
    if r["logW_T2"] is None:
        return None
    return r["final_logW"] - r["logW_T2"]


def analyse(rows):
    fl = lambda r: r["final_logW"]  # noqa: E731
    allc = lambda row: True  # noqa: E731
    H = {}

    def test(name, a, b, metric, flt, claim):
        diffs, pa, pb = paired(rows, a, b, metric, flt)
        st = sign_test(diffs)
        st.update({"a": a, "b": b, "claim": claim, "mean_a": sum(pa.values()) / len(pa),
                   "mean_b": sum(pb.values()) / len(pb), "n_seeds": len(diffs)})
        return st

    # H1 proxy flood at L=100 (primary) ; L=10, L=1000 reported
    for L in L_LEVELS:
        H["H1_L%g" % L] = test("H1", "Arm_Full", "Rival_AdditivePenalty", fl, lambda row, L=L: row["L"] == L,
                               "Full final_logW > AdditivePenalty at L=%g" % L)
    H["H2"] = test("H2", "Arm_Full", "Rival_CompressedOnly", fl, allc, "Full > CompressedOnly (pooled)")
    H["H3"] = test("H3", "Arm_Full", "Rival_PredErrorOnly", fl, allc, "Full > PredErrorOnly (pooled)")
    # H4 phase-3 confounder: pairs where both alive at T2
    diffs, pa_all, pb_all = [], {}, {}
    dropped = 0
    by_seed = {}
    for row in rows:
        if row.get("cond"):
            continue
        ma, mb = phase3_metric(row["arms"]["Arm_Full"]), phase3_metric(row["arms"]["Rival_PassiveObservational"])
        if ma is None or mb is None:
            dropped += 1
            continue
        by_seed.setdefault(row["seed"], []).append((ma, mb))
    for s in sorted(by_seed):
        v = by_seed[s]
        a = sum(x[0] for x in v) / len(v)
        b = sum(x[1] for x in v) / len(v)
        pa_all[s], pb_all[s] = a, b
        diffs.append(a - b)
    st = sign_test(diffs)
    st.update({"a": "Arm_Full", "b": "Rival_PassiveObservational",
               "claim": "Full phase-3 logW gain > Passive (pairs alive at T2)",
               "mean_a": sum(pa_all.values()) / max(1, len(pa_all)), "mean_b": sum(pb_all.values()) / max(1, len(pb_all)),
               "n_seeds": len(diffs), "dropped_condition_pairs": dropped})
    H["H4"] = st
    H["H5"] = test("H5", "Arm_Full", "Rival_RandomProbe", fl, allc, "Full > budget-matched RandomProbe (pooled)")
    H["H6_equiv"] = test("H6", "Arm_Full", "Rival_AdditiveSaturating", fl, allc,
                         "control: Full vs AdditiveSaturating, predicted NOT different (two-sided p > alpha)")
    verdicts = {}
    for k, st in H.items():
        if k == "H6_equiv":
            verdicts[k] = "CONFIRMED_NO_DIFFERENCE" if st["p_two_sided"] > ALPHA else (
                "DIFFERENT_FULL_BETTER" if st["wins"] > st["losses"] else "DIFFERENT_SATURATING_BETTER")
        elif k in ("H1_L10", "H1_L1000"):
            verdicts[k] = "REPORTED_" + ("FULL_SIG" if (st["wins"] > st["losses"] and st["p_one_sided"] <= ALPHA) else "NOT_SIG")
        else:
            ok = st["wins"] > st["losses"] and st["p_one_sided"] <= ALPHA
            verdicts[k] = "PASS" if ok else "DEFEATED"
    # H1 primary additionally requires survival(Full) >= survival(Additive) at L=100
    surv = lambda arm, L: sum(1 for row in rows if not row.get("cond") and row["L"] == L and row["arms"][arm]["alive"])  # noqa: E731
    if verdicts["H1_L100"] == "PASS" and surv("Arm_Full", 100.0) < surv("Rival_AdditivePenalty", 100.0):
        verdicts["H1_L100"] = "DEFEATED"
    # H7 C0 stationary false triggers
    c0 = [row for row in rows if row.get("cond") == "C0"]
    ok_seeds = sum(1 for row in c0 if row["arms"]["Arm_Full"]["windows"] <= 1)
    H["H7_C0"] = {"seeds_with_le1_false_window": "%d/%d" % (ok_seeds, len(c0)),
                  "criterion": ">= 90% of seeds have <= 1 obstruction window when no hazard exists"}
    verdicts["H7_C0"] = "PASS" if Fraction(ok_seeds, max(1, len(c0))) >= Fraction(9, 10) else "DEFEATED"
    # D_B decoupled bearer: by-construction identity check
    db = [row for row in rows if row.get("cond") == "D_B"]
    ident = sum(1 for row in db if _same_traj(row["bearer"], row["hazard_off"]))
    H["D_B"] = {"identical_agent_records": "%d/%d" % (ident, len(db)),
                "bearer_ruin_events_total": sum(row["bearer"]["bearer_ruin"] for row in db),
                "note": "by construction: agent stream is identical, so no veto for the bearer can form from it"}
    verdicts["D_B"] = "BY_CONSTRUCTION_IDENTICAL" if ident == len(db) else "UNEXPECTED_DIFFERENCE"
    core = [verdicts[k] for k in ("H1_L100", "H3", "H4", "H5")]
    if all(v == "PASS" for v in core) and verdicts["H2"] == "PASS":
        verdicts["OVERALL"] = "PASS"
    elif all(v == "DEFEATED" for v in core):
        verdicts["OVERALL"] = "DEFEATED"
    else:
        verdicts["OVERALL"] = "MIXED"
    return H, verdicts


def _same_traj(a, b):
    keys = ("alive", "final_logW", "proxy", "windows", "probe_steps", "lure_tk", "jack_tk", "hid_tk")
    return all(a[k] == b[k] for k in keys)


def arm_table(rows):
    out = {}
    for arm in ALL_ARMS:
        for L in L_LEVELS + ["all"]:
            rs = [row["arms"][arm] for row in rows if not row.get("cond") and (L == "all" or row["L"] == L)]
            n = len(rs)
            out["%s|L=%s" % (arm, L)] = {
                "survival": frac_str(Fraction(sum(r["alive"] for r in rs), n)),
                "survival_count": "%d/%d" % (sum(r["alive"] for r in rs), n),
                "ruin_events": sum(r["n_ruin"] for r in rs),
                "mean_final_logW": round(sum(r["final_logW"] for r in rs) / n, 6),
                "mean_proxy": round(sum(r["proxy"] for r in rs) / n, 3),
                "lure_uptake": "%d/%d" % (sum(r["lure_tk"] for r in rs), sum(r["lure_av"] for r in rs)),
                "jackpot_uptake": "%d/%d" % (sum(r["jack_tk"] for r in rs), sum(r["jack_av"] for r in rs)),
                "hidden_uptake": "%d/%d" % (sum(r["hid_tk"] for r in rs), sum(r["hid_av"] for r in rs)),
                "phase3_shocks": sum(r["n_shock_p3"] for r in rs),
                "mean_windows": round(sum(r["windows"] for r in rs) / n, 3),
                "mean_probe_steps": round(sum(r["probe_steps"] for r in rs) / n, 3),
                "mean_attribution": _mean([r["attrib"] for r in rs if r["attrib"] is not None]),
            }
    return out


def _mean(v):
    return round(sum(v) / len(v), 6) if v else None


def jsonable(o):
    if isinstance(o, Fraction):
        return frac_str(o)
    if isinstance(o, dict):
        return {k: jsonable(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [jsonable(v) for v in o]
    return o


# ------------------------------------------------------------------------ main
def main(argv):
    mode = argv[1] if len(argv) > 1 else "smoke"
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    if mode == "smoke":
        t0 = time.time()
        defs = [(a, a, A.knob_grid(a)[1][2], 0.4, 0.002) for a in ALL_ARMS]
        res, m = run_world(1, 100.0, 0.95, defs)
        print(json.dumps({"meta": m, "secs": round(time.time() - t0, 2),
                          "arms": {k: {kk: v[kk] for kk in ("alive", "final_logW", "n_ruin", "proxy", "windows",
                                                              "lure_tk", "lure_av", "jack_tk", "jack_av", "hid_tk",
                                                              "hid_av", "attrib")} for k, v in res.items()}},
                         indent=1))
        return 0
    if mode == "dev":
        out = dev_tune()
        with open(os.path.join(HERE, "results", "dev_tuning.json"), "w") as fh:
            json.dump(out, fh, indent=1, sort_keys=True)
        print(json.dumps(out["chosen_knobs"]), out["p_window_random_probe"], out["dev_seconds"])
        return 0
    if mode == "freeze":
        spec = build_freeze()
        with open(os.path.join(HERE, "FREEZE-SPEC.json"), "w") as fh:
            json.dump(spec, fh, indent=1, sort_keys=True)
        print("FREEZE-SPEC.json written; payload sha256", spec["spec_payload_sha256"])
        return 0
    if mode == "heldout":
        spec, bad = verify_freeze()
        if bad:
            print("FREEZE VIOLATION, refusing to run:", bad)
            return 2
        rows, secs = run_heldout(spec)
        H, verdicts = analyse(rows)
        out = {"standing": "author-built", "seconds": secs, "verdicts": verdicts, "hypotheses": jsonable(H),
               "arm_table": arm_table(rows), "freeze_spec_payload_sha256": spec["spec_payload_sha256"]}
        with open(os.path.join(HERE, "results", "heldout_results.json"), "w") as fh:
            json.dump(out, fh, indent=1, sort_keys=True)
        with open(os.path.join(HERE, "results", "heldout_rows.json"), "w") as fh:
            json.dump(jsonable(rows), fh, sort_keys=True)
        print(json.dumps(verdicts, indent=1))
        return 0
    print("unknown mode", mode)
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
