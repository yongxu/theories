"""Prospective QOld evaluation for the Q14 open-substrate pilot (author-built).

Usage (from this directory or anywhere):

    python3 -B prospective_eval.py --write-freeze   # compute locks; run BEFORE any held-out run
    python3 -B prospective_eval.py --verify-freeze  # check locks only
    python3 -B prospective_eval.py --run            # single-shot held-out run (refuses on lock mismatch)

The frozen specification lives in FREEZE-SPEC.json (key "spec").  This script
reads every number it uses from there.  Held-out outcome labels are joined only
inside the scoring functions; predictors receive training features, training
labels and held-out features, nothing else.
"""

import argparse
import bisect
import hashlib
import json
import math
import os
import random
import subprocess
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import substrate  # noqa: E402

FREEZE_PATH = os.path.join(HERE, "FREEZE-SPEC.json")
RESULTS_JSON = os.path.join(HERE, "RESULTS.json")
LOCKED_FILES = ["PROTOCOL.md", "substrate.py", "prospective_eval.py"]
OBSERVERS = ["MAJ", "QOLD_BIN", "QOLD4", "SPEC4", "SPEC_FULL", "RAND4", "RANDSPEC4"]
KNN_OBSERVERS = ["QOLD4", "SPEC4", "SPEC_FULL", "RAND4", "RANDSPEC4"]


# --------------------------------------------------------------------------
# freeze utilities
# --------------------------------------------------------------------------

def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def sha256_text(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def file_sha256(path):
    with open(path, "rb") as fh:
        data = fh.read()
    return hashlib.sha256(data).hexdigest(), len(data)


def load_freeze(path=FREEZE_PATH):
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh)


def verify_freeze(freeze, base_dir=HERE):
    """Return a list of human-readable mismatches (empty list = locks hold)."""
    problems = []
    if freeze.get("spec_sha256") != sha256_text(canonical(freeze["spec"])):
        problems.append("spec_sha256 mismatch")
    locked = freeze.get("locked_files") or {}
    for name in LOCKED_FILES:
        if name not in locked:
            problems.append("missing lock for " + name)
            continue
        digest, size = file_sha256(os.path.join(base_dir, name))
        if digest != locked[name]["sha256"] or size != locked[name]["bytes"]:
            problems.append("sha256 mismatch for " + name)
    return problems


def write_freeze(path=FREEZE_PATH, base_dir=HERE):
    freeze = load_freeze(path)
    freeze["spec_sha256"] = sha256_text(canonical(freeze["spec"]))
    locks = {}
    for name in LOCKED_FILES:
        digest, size = file_sha256(os.path.join(base_dir, name))
        locks[name] = {"sha256": digest, "bytes": size}
    freeze["locked_files"] = locks
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(freeze, fh, indent=2, sort_keys=True, ensure_ascii=False)
        fh.write("\n")
    return freeze


# --------------------------------------------------------------------------
# QOld: the frozen old readout (formula fixed before any trajectory existed)
# --------------------------------------------------------------------------

def qold4(u, v):
    """Spatial mean and population variance of both fields."""
    n = len(u)
    mu = sum(u) / n
    mv = sum(v) / n
    vu = sum((x - mu) ** 2 for x in u) / n
    vv = sum((x - mv) ** 2 for x in v) / n
    return [mu, mv, vu, vv]


def tertile_edges(values):
    s = sorted(values)
    n = len(s)
    return [s[n // 3], s[(2 * n) // 3]]


def fit_qold_quotient(baseline_vectors):
    """Per-coordinate tertile cut points from baseline-window vectors only."""
    dims = len(baseline_vectors[0])
    return [tertile_edges([vec[d] for vec in baseline_vectors]) for d in range(dims)]


def qold_bin(vec, edges):
    return tuple(bisect.bisect_right(e, x) for x, e in zip(vec, edges))


def baseline_support(baseline_vectors):
    dims = len(baseline_vectors[0])
    return [(min(vec[d] for vec in baseline_vectors), max(vec[d] for vec in baseline_vectors))
            for d in range(dims)]


def outside_support(vec, support):
    return any(x < lo or x > hi for x, (lo, hi) in zip(vec, support))


# --------------------------------------------------------------------------
# generic raw-field observers (task-agnostic; never see F, k, world or label)
# --------------------------------------------------------------------------

_TRIG_CACHE = {}


def _trig(n):
    if n not in _TRIG_CACHE:
        tabs = []
        for kk in range(1, n // 2 + 1):
            tabs.append(([math.cos(2.0 * math.pi * kk * j / n) for j in range(n)],
                         [math.sin(2.0 * math.pi * kk * j / n) for j in range(n)]))
        _TRIG_CACHE[n] = tabs
    return _TRIG_CACHE[n]


def power_spectrum(v):
    """|DFT_k|^2 / n^2 for k = 1 .. n//2 (mean removed by construction)."""
    n = len(v)
    out = []
    for cs, sn in _trig(n):
        re = sum(a * b for a, b in zip(v, cs))
        im = sum(a * b for a, b in zip(v, sn))
        out.append((re * re + im * im) / (n * n))
    return out


def dyadic_bands(n_freq, n_bands=4):
    """Index ranges [1], [2,3], [4..7], ... ; the last band absorbs the rest."""
    bands = []
    lo = 1
    width = 1
    for b in range(n_bands):
        hi = n_freq if b == n_bands - 1 else min(n_freq, lo + width - 1)
        bands.append((lo, hi))
        lo = hi + 1
        width *= 2
    return bands


def log10p(x, eps):
    return math.log10(x + eps)


def random_matrix(seed, n_out, n_in):
    rng = random.Random(seed)
    scale = 1.0 / math.sqrt(n_in)
    return [[rng.gauss(0.0, 1.0) * scale for _ in range(n_in)] for _ in range(n_out)]


def project(W, x):
    return [sum(a * b for a, b in zip(row, x)) for row in W]


class FeatureMaps(object):
    def __init__(self, n_cells, obs_spec):
        self.n = n_cells
        self.eps = obs_spec["log_eps"]
        self.n_freq = n_cells // 2
        self.bands = dyadic_bands(self.n_freq, obs_spec["spec_bands"])
        self.W_raw = random_matrix(obs_spec["rand_feature_seed"], obs_spec["rand_dim"], 2 * n_cells)
        self.W_spec = random_matrix(obs_spec["rand_feature_seed"] + 1, obs_spec["rand_dim"], self.n_freq)

    def all_features(self, u, v):
        ps = power_spectrum(v)
        spec_full = [log10p(p, self.eps) for p in ps]
        spec4 = []
        for lo, hi in self.bands:
            chunk = ps[lo - 1:hi]
            spec4.append(log10p(sum(chunk) / len(chunk), self.eps))
        return {
            "QOLD4": qold4(u, v),
            "SPEC4": spec4,
            "SPEC_FULL": spec_full,
            "RAND4": project(self.W_raw, list(u) + list(v)),
            "RANDSPEC4": project(self.W_spec, spec_full),
        }


# --------------------------------------------------------------------------
# predictors: (train_X, train_y, test_X) -> predictions.  No test labels.
# --------------------------------------------------------------------------

def majority_label(train_y):
    ones = sum(train_y)
    return 1 if 2 * ones > len(train_y) else 0  # tie -> 0 (collapse)


def zscore_fit(X):
    d = len(X[0])
    n = len(X)
    means = [sum(row[j] for row in X) / n for j in range(d)]
    sds = []
    for j in range(d):
        s = math.sqrt(sum((row[j] - means[j]) ** 2 for row in X) / n)
        sds.append(s if s > 1e-12 else 1.0)
    return means, sds


def knn_predict(train_X, train_y, test_X, k):
    means, sds = zscore_fit(train_X)
    Z = [[(x - m) / s for x, m, s in zip(row, means, sds)] for row in train_X]
    preds = []
    for row in test_X:
        z = [(x - m) / s for x, m, s in zip(row, means, sds)]
        dists = []
        for idx, zt in enumerate(Z):
            dists.append((sum((a - b) ** 2 for a, b in zip(z, zt)), idx))
        dists.sort()
        votes = sum(train_y[idx] for _, idx in dists[:k])
        preds.append(1 if 2 * votes > k else 0)
    return preds


def quotient_predict(train_bins, train_y, test_bins):
    fallback = majority_label(train_y)
    table = {}
    for b, y in zip(train_bins, train_y):
        table.setdefault(b, []).append(y)
    preds = []
    for b in test_bins:
        if b in table:
            preds.append(majority_label(table[b]))
        else:
            preds.append(fallback)
    return preds


# --------------------------------------------------------------------------
# exact scoring
# --------------------------------------------------------------------------

def accuracy(pred, y):
    if not y:
        return Fraction(0)
    return Fraction(sum(1 for a, b in zip(pred, y) if a == b), len(y))


def binom_upper_tail(b, n):
    """P(X >= b) for X ~ Bin(n, 1/2), exact."""
    if n == 0:
        return Fraction(1)
    return Fraction(sum(math.comb(n, i) for i in range(b, n + 1)), 2 ** n)


def discordant(pred_a, pred_b, y):
    b = sum(1 for pa, pb, t in zip(pred_a, pred_b, y) if pa == t and pb != t)
    c = sum(1 for pa, pb, t in zip(pred_a, pred_b, y) if pa != t and pb == t)
    return b, c


def split_pairs(bins, y):
    """Within-condition QOld-bin collisions and how many of them split in outcome."""
    groups = {}
    for b, t in zip(bins, y):
        groups.setdefault(b, []).append(t)
    collisions = 0
    splits = 0
    for labels in groups.values():
        m = len(labels)
        ones = sum(labels)
        collisions += m * (m - 1) // 2
        splits += ones * (m - ones)
    return collisions, splits


def frac_str(x):
    return "%d/%d" % (x.numerator, x.denominator)


# --------------------------------------------------------------------------
# simulation
# --------------------------------------------------------------------------

def snapshot_times(spec):
    times = set(spec["schedule"]["baseline_times"]) | set(spec["schedule"]["profile_times"])
    times.add(spec["schedule"]["t_obs"])
    times.add(spec["schedule"]["t_end"])
    return sorted(times)


def simulate_gs(world, seed, spec):
    s = spec["gray_scott"]
    sch = spec["schedule"]
    snaps = substrate.gray_scott_run(
        world["F"], world["k"], seed, spec["n_cells"], sch["t_end"], s["dt"], s["Du"], s["Dv"],
        s["noise_sigma"], s["noise_every"], s["init_width"], s["init_noise"], snapshot_times(spec))
    u_end, v_end = snaps[sch["t_end"]]
    label = 1 if sum(v_end) / len(v_end) > spec["labels"]["gs_viable_mean_v_gt"] else 0
    return snaps, label


def simulate_nc(seed, spec):
    s = spec["allee_control"]
    sch = spec["schedule"]
    snaps = substrate.allee_run(
        seed, spec["n_cells"], sch["t_end"], s["dt"], s["D"], s["a"], s["n_modes"],
        s["mean_range"], s["amp_range"], snapshot_times(spec))
    u_end, _ = snaps[sch["t_end"]]
    label = 1 if sum(u_end) / len(u_end) > spec["labels"]["nc_viable_mean_u_gt"] else 0
    return snaps, label


def featurize_runs(runs, fmaps, times):
    for r in runs:
        r["feats"] = {}
        for t in times:
            u, v = r["snaps"][t]
            r["feats"][t] = fmaps.all_features(u, v)


# --------------------------------------------------------------------------
# per-condition evaluation
# --------------------------------------------------------------------------

def predict_all(train_runs, held_feats_by_t, t, k, edges):
    """held_feats_by_t: list of feature dicts (held-out, label-free)."""
    train_y = [r["y"] for r in train_runs]
    preds = {"MAJ": [majority_label(train_y)] * len(held_feats_by_t)}
    train_bins = [qold_bin(r["feats"][t]["QOLD4"], edges) for r in train_runs]
    held_bins = [qold_bin(f["QOLD4"], edges) for f in held_feats_by_t]
    preds["QOLD_BIN"] = quotient_predict(train_bins, train_y, held_bins)
    for name in KNN_OBSERVERS:
        preds[name] = knn_predict([r["feats"][t][name] for r in train_runs], train_y,
                                  [f[name] for f in held_feats_by_t], k)
    return preds, held_bins


def is_mixed(train_y, min_minority):
    ones = sum(train_y)
    return min(ones, len(train_y) - ones) >= min_minority


def evaluate_condition(train_runs, held_runs, spec):
    sch = spec["schedule"]
    k = spec["observers"]["knn_k"]
    baseline_vecs = [r["feats"][t]["QOLD4"] for r in train_runs for t in sch["baseline_times"]]
    edges = fit_qold_quotient(baseline_vecs)
    support = baseline_support(baseline_vecs)
    eval_times = sorted(set(sch["profile_times"]) | {sch["t_obs"]})
    out = {"edges": edges, "per_t": {}}
    for t in eval_times:
        held_feats = [r["feats"][t] for r in held_runs]
        preds, held_bins = predict_all(train_runs, held_feats, t, k, edges)
        out["per_t"][t] = {"preds": preds, "bins": held_bins,
                           "outside_support": [outside_support(f["QOLD4"], support) for f in held_feats]}
    return out


# --------------------------------------------------------------------------
# hypothesis tests over a pooled set of conditions
# --------------------------------------------------------------------------

def pooled_tests(conds, t, spec):
    """conds: list of (held_y, eval_out).  Returns exact statistics at time t."""
    th = spec["thresholds"]
    y_all = []
    preds_all = {name: [] for name in OBSERVERS}
    collisions = splits = 0
    outside = 0
    for held_y, ev in conds:
        pt = ev["per_t"][t]
        y_all.extend(held_y)
        for name in OBSERVERS:
            preds_all[name].extend(pt["preds"][name])
        c, s = split_pairs(pt["bins"], held_y)
        collisions += c
        splits += s
        outside += sum(1 for x in pt["outside_support"] if x)
    n = len(y_all)
    res = {"n_held": n, "n_viable": sum(y_all)}
    res["acc"] = {name: accuracy(preds_all[name], y_all) for name in OBSERVERS}
    res["qold_bin_collisions"] = collisions
    res["qold_bin_split_pairs"] = splits
    res["split_fraction"] = Fraction(splits, collisions) if collisions else Fraction(0)
    res["outside_baseline_support"] = Fraction(outside, n) if n else Fraction(0)
    b, c = discordant(preds_all["SPEC4"], preds_all["QOLD4"], y_all)
    res["mcnemar_spec4_vs_qold4"] = {"b_spec4_only": b, "c_qold4_only": c,
                                     "p_one_sided": binom_upper_tail(b, b + c)}
    b2, c2 = discordant(preds_all["SPEC4"], preds_all["QOLD_BIN"], y_all)
    res["mcnemar_spec4_vs_qold_bin"] = {"b_spec4_only": b2, "c_qold_bin_only": c2,
                                        "p_one_sided": binom_upper_tail(b2, b2 + c2)}
    minority = min(sum(y_all), n - sum(y_all)) if n else 0
    res["H1_supply"] = bool(
        n > 0
        and Fraction(minority, n) >= Fraction(th["h1_min_minority_fraction"])
        and splits >= th["h1_min_split_pairs"]
        and res["split_fraction"] >= Fraction(th["h1_min_split_fraction"]))
    acc = res["acc"]
    res["H2_raw_beats_fixed"] = bool(
        n > 0
        and res["mcnemar_spec4_vs_qold4"]["p_one_sided"] <= Fraction(th["h2_alpha"])
        and acc["SPEC4"] >= acc["RAND4"]
        and acc["SPEC4"] >= acc["RANDSPEC4"]
        and acc["SPEC4"] > acc["MAJ"])
    return res


def h3_no_preexisting(conds, spec):
    t0 = spec["schedule"]["h3_time"]
    st = pooled_tests(conds, t0, spec)
    gap = st["acc"]["SPEC4"] - st["acc"]["MAJ"]
    return bool(st["n_held"] > 0 and gap <= Fraction(spec["thresholds"]["h3_max_gap_over_majority"])), gap


# --------------------------------------------------------------------------
# driver
# --------------------------------------------------------------------------

def run_experiment(spec, progress=False):
    t_start = time.time()
    fmaps = FeatureMaps(spec["n_cells"], spec["observers"])
    times = snapshot_times(spec)
    seeds = spec["seeds"]
    min_minority = spec["thresholds"]["mixed_min_minority_train"]
    gs_conds = []
    world_rows = []
    run_rows = []
    for w_idx, world in enumerate(spec["gray_scott"]["worlds"]):
        train = [{"seed": seeds["gs_train_base"] + 1000 * w_idx + i} for i in range(seeds["n_train"])]
        held = [{"seed": seeds["gs_heldout_base"] + 1000 * w_idx + i} for i in range(seeds["n_heldout"])]
        for r in train + held:
            r["snaps"], r["y"] = simulate_gs(world, r["seed"], spec)
        featurize_runs(train + held, fmaps, times)
        train_y = [r["y"] for r in train]
        held_y = [r["y"] for r in held]
        mixed = is_mixed(train_y, min_minority)
        ev = evaluate_condition(train, held, spec)
        world_rows.append({"world": world["name"], "F": world["F"], "k": world["k"],
                           "train_viable": sum(train_y), "n_train": len(train_y),
                           "heldout_viable": sum(held_y), "n_heldout": len(held_y),
                           "mixed_by_training": mixed})
        for r in held:
            run_rows.append({"substrate": "gray_scott", "world": world["name"], "seed": r["seed"],
                             "y": r["y"], "qold_t_obs": r["feats"][spec["schedule"]["t_obs"]]["QOLD4"]})
        if mixed:
            gs_conds.append((held_y, ev))
        for r in train + held:
            r.pop("snaps", None)
        if progress:
            print("world %s done (%.1fs)" % (world["name"], time.time() - t_start))

    nc_train = [{"seed": seeds["nc_train_base"] + i} for i in range(seeds["n_train"])]
    nc_held = [{"seed": seeds["nc_heldout_base"] + i} for i in range(seeds["n_heldout"])]
    for r in nc_train + nc_held:
        r["snaps"], r["y"] = simulate_nc(r["seed"], spec)
    featurize_runs(nc_train + nc_held, fmaps, times)
    nc_train_y = [r["y"] for r in nc_train]
    nc_held_y = [r["y"] for r in nc_held]
    nc_mixed = is_mixed(nc_train_y, min_minority)
    nc_ev = evaluate_condition(nc_train, nc_held, spec)
    nc_conds = [(nc_held_y, nc_ev)]
    for r in nc_held:
        run_rows.append({"substrate": "allee_control", "world": "NC", "seed": r["seed"], "y": r["y"],
                         "qold_t_obs": r["feats"][spec["schedule"]["t_obs"]]["QOLD4"]})

    sch = spec["schedule"]
    result = {"worlds": world_rows,
              "nc": {"train_viable": sum(nc_train_y), "heldout_viable": sum(nc_held_y),
                     "n_train": len(nc_train_y), "n_heldout": len(nc_held_y),
                     "mixed_by_training": nc_mixed},
              "gs_mixed_worlds": [w["world"] for w in world_rows if w["mixed_by_training"]]}

    profile_times = sorted(set(sch["profile_times"]) | {sch["t_obs"]})
    if gs_conds:
        result["gs_primary"] = pooled_tests(gs_conds, sch["t_obs"], spec)
        result["gs_profile"] = {t: pooled_tests(gs_conds, t, spec)["acc"] for t in profile_times}
        h3, gap = h3_no_preexisting(gs_conds, spec)
        result["gs_H3"] = {"pass": h3, "spec4_minus_maj_at_h3_time": gap}
    nc_checks = {}
    nc_checks["t_obs"] = pooled_tests(nc_conds, sch["t_obs"], spec)
    nc_checks["baseline_end"] = pooled_tests(nc_conds, sch["nc_false_alarm_times"][0], spec)
    result["nc_profile"] = {t: pooled_tests(nc_conds, t, spec)["acc"] for t in profile_times}
    nc_h3, nc_gap = h3_no_preexisting(nc_conds, spec)
    false_alarm_times = []
    for t in sch["nc_false_alarm_times"]:
        st = pooled_tests(nc_conds, t, spec)
        if st["H1_supply"] and st["H2_raw_beats_fixed"]:
            false_alarm_times.append(t)
    result["nc_checks"] = nc_checks
    result["nc_H3"] = {"pass": nc_h3, "spec4_minus_maj_at_h3_time": nc_gap}
    result["nc_g4_false_alarm"] = bool(nc_mixed and false_alarm_times)
    result["nc_g4_false_alarm_times"] = false_alarm_times
    result["nc_full_criterion_pass"] = bool(nc_mixed and false_alarm_times and nc_h3)
    result["verdict"] = decide_verdict(result, nc_mixed)
    result["heldout_runs"] = run_rows
    result["elapsed_seconds"] = round(time.time() - t_start, 2)
    return result


def decide_verdict(result, nc_mixed):
    """Frozen decision rule (see PROTOCOL.md section 6)."""
    if "gs_primary" not in result or not result["gs_primary"]["H1_supply"]:
        return "SUPPLY_LIMITED"
    if not result["gs_primary"]["H2_raw_beats_fixed"]:
        return "DEFEATED"
    if result["gs_H3"]["pass"] and nc_mixed and not result["nc_full_criterion_pass"]:
        return "PASS"
    return "MIXED"


def jsonable(obj):
    if isinstance(obj, Fraction):
        return frac_str(obj)
    if isinstance(obj, dict):
        return {str(k): jsonable(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [jsonable(v) for v in obj]
    if isinstance(obj, float):
        return float("%.10g" % obj)
    return obj


def git_info():
    info = {}
    try:
        info["head"] = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE,
                                               stderr=subprocess.DEVNULL).decode().strip()
        st = subprocess.check_output(["git", "status", "--porcelain", "--"] + LOCKED_FILES + ["FREEZE-SPEC.json"],
                                     cwd=HERE, stderr=subprocess.DEVNULL).decode()
        info["locked_files_clean_in_git"] = (st.strip() == "")
    except Exception as exc:  # pragma: no cover - git missing
        info["error"] = repr(exc)
    return info


def main(argv=None):
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--write-freeze", action="store_true")
    g.add_argument("--verify-freeze", action="store_true")
    g.add_argument("--run", action="store_true")
    args = ap.parse_args(argv)
    if args.write_freeze:
        if os.path.exists(RESULTS_JSON):
            print("refusing: RESULTS.json exists; the freeze must precede the held-out run")
            return 2
        fr = write_freeze()
        print("spec_sha256", fr["spec_sha256"])
        return 0
    freeze = load_freeze()
    problems = verify_freeze(freeze)
    if args.verify_freeze:
        print("FREEZE OK" if not problems else "FREEZE BROKEN: " + "; ".join(problems))
        return 0 if not problems else 1
    if problems:
        print("refusing to run, freeze broken: " + "; ".join(problems))
        return 1
    result = run_experiment(freeze["spec"], progress=True)
    payload = jsonable({k: v for k, v in result.items() if k != "elapsed_seconds"})
    if os.path.exists(RESULTS_JSON):
        with open(RESULTS_JSON, "r", encoding="utf-8") as fh:
            old = json.load(fh)
        same = canonical(old["result"]) == canonical(payload)
        print("REPRODUCED identical result" if same else "DIFFERENT from stored RESULTS.json; not overwriting")
        print("verdict", payload["verdict"], "elapsed", result["elapsed_seconds"])
        return 0 if same else 3
    doc = {"experiment_id": freeze["experiment_id"], "standing": freeze["standing"],
           "spec_sha256": freeze["spec_sha256"], "git_at_run": git_info(),
           "elapsed_seconds": result["elapsed_seconds"], "result": payload}
    with open(RESULTS_JSON, "w", encoding="utf-8") as fh:
        json.dump(doc, fh, indent=1, sort_keys=True, ensure_ascii=False)
        fh.write("\n")
    print("verdict", payload["verdict"], "elapsed", result["elapsed_seconds"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
