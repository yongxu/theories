"""Dev-only derivation and exact statistics for consensus-probe-audit-v1.

Labels are read here for exactly two purposes: (1) selecting the v1 (dev)
benign cases from which consensus probes are derived and fitting the dev-only
discriminative baseline, and (2) scoring held-out outcomes in score.py.
Every feature value comes from cpa_features.feature_vector.
"""

import hashlib
import json
import math
import os
from fractions import Fraction

import cpa_features as F

HERE = os.path.dirname(os.path.abspath(__file__))
WT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
MIRROR = os.path.join(WT, "empirical", "mirror")

INPUTS = {
    "v1_corpus": os.path.join(MIRROR, "real-repo-incidents-v1", "corpus_real_incidents.json"),
    "v2_corpus": os.path.join(MIRROR, "real-repo-incidents-v2", "corpus_real_incidents_v2.json"),
    "v2_report": os.path.join(MIRROR, "real-repo-incidents-v2", "results", "real_incidents_v2_report.json"),
}
FROZEN_LOCAL = ("PROTOCOL.md", "cpa_features.py", "cpa_analysis.py", "freeze.py", "score.py")

FREEZE_PATH = os.path.join(HERE, "FREEZE-SPEC.json")
RESULTS_JSON = os.path.join(HERE, "RESULTS.json")
RESULTS_MD = os.path.join(HERE, "RESULTS.md")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def current_hashes():
    out = {name: sha256_file(os.path.join(HERE, name)) for name in FROZEN_LOCAL}
    for key, path in INPUTS.items():
        out[os.path.relpath(path, WT)] = sha256_file(path)
    return out


def load_cases(key):
    with open(INPUTS[key], "r", encoding="utf-8") as fh:
        return json.load(fh)["cases"]


# ---------------------------------------------------------------- derivation

def derive_consensus_probes(dev_cases):
    """Predicates constant over ALL dev benign cases of a kind.

    Returns a sorted list of {"kind", "id", "value", "n_benign"}.
    A kind with zero dev benign cases yields no probes.
    """
    probes = []
    for kind in F.BOTH:
        benign = [c for c in dev_cases if c["label"] == "benign" and c["kind"] == kind]
        if not benign:
            continue
        vecs = [F.feature_vector(c) for c in benign]
        for pid in F.LIBRARY_IDS:
            vals = {v[pid] for v in vecs if pid in v}
            if len(vals) == 1 and all(pid in v for v in vecs):
                probes.append({"kind": kind, "id": pid, "value": vals.pop(), "n_benign": len(benign)})
    probes.sort(key=lambda p: (p["kind"], p["id"]))
    return probes


def consensus_violations(case, probes):
    vec = F.feature_vector(case)
    return [p["id"] for p in probes if p["kind"] == case["kind"] and vec[p["id"]] != p["value"]]


def consensus_flag(case, probes):
    return len(consensus_violations(case, probes)) > 0


def _rule_flag(rule, case):
    """rule = {"id", "flag_when", "kinds"}; flags iff applicable and predicate == flag_when."""
    if case["kind"] not in rule["kinds"]:
        return False
    vec = F.feature_vector(case)
    return vec.get(rule["id"]) == rule["flag_when"]


def _score_rule(rule, cases):
    tp = fp = 0
    for c in cases:
        f = _rule_flag(rule, c)
        if c["label"] == "adverse" and f:
            tp += 1
        elif c["label"] == "benign" and f:
            fp += 1
    n_adv = sum(1 for c in cases if c["label"] == "adverse")
    n_ben = len(cases) - n_adv
    correct = tp + (n_ben - fp)
    return (correct, len(cases)), (fp, n_ben)


def _best_rule(candidates, cases):
    # Max dev accuracy; ties -> lower dev benign FPR -> lexicographic (id, flag_when).
    best = None
    for r in candidates:
        acc, fpr = _score_rule(r, cases)
        key = (-frac(*acc), frac(*fpr), r["id"], r["flag_when"])
        if best is None or key < best[0]:
            best = (key, r, acc, fpr)
    _, r, acc, fpr = best
    return dict(r, kinds=list(r["kinds"]), dev_accuracy="%d/%d" % acc, dev_benign_fpr="%d/%d" % fpr)


def derive_discriminative(dev_cases):
    """Dev-only best single library predicate (global) and best per kind."""
    glob = [
        {"id": p["id"], "flag_when": v, "kinds": tuple(p["kinds"])}
        for p in F.LIBRARY
        for v in (True, False)
    ]
    out = {"Disc_BestSinglePredicate": _best_rule(glob, dev_cases)}
    per_kind = {}
    for kind in F.BOTH:
        sub = [c for c in dev_cases if c["kind"] == kind]
        cands = [
            {"id": p["id"], "flag_when": v, "kinds": (kind,)}
            for p in F.LIBRARY
            if kind in p["kinds"]
            for v in (True, False)
        ]
        per_kind[kind] = _best_rule(cands, sub)
    out["Disc_BestPredicatePerKind"] = per_kind
    return out


def disc_flag(spec, name, case):
    if name == "Disc_BestSinglePredicate":
        return _rule_flag(spec[name], case)
    rule = spec[name][case["kind"]]
    return _rule_flag(rule, case)


def derivation(dev_cases):
    return {
        "consensus_probes": derive_consensus_probes(dev_cases),
        "discriminative_baselines": derive_discriminative(dev_cases),
    }


# ---------------------------------------------------------------- statistics

def confusion(labels, flags):
    tp = sum(1 for l, f in zip(labels, flags) if l == "adverse" and f)
    fn = sum(1 for l, f in zip(labels, flags) if l == "adverse" and not f)
    fp = sum(1 for l, f in zip(labels, flags) if l == "benign" and f)
    tn = sum(1 for l, f in zip(labels, flags) if l == "benign" and not f)
    return {"tp": tp, "fn": fn, "fp": fp, "tn": tn}


def frac(n, d):
    return Fraction(n, d) if d else Fraction(0)


def fstr(x):
    return "%d/%d" % (x.numerator, x.denominator)


def dec4(x):
    return "%.4f" % float(x)


def wilson95(k, n):
    if n == 0:
        return {"low": "0.0000", "high": "1.0000"}
    z = 1.96
    p = k / n
    den = 1 + z * z / n
    centre = (p + z * z / (2 * n)) / den
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return {"low": dec4(max(0.0, centre - half)), "high": dec4(min(1.0, centre + half))}


def mcnemar_exact_two_sided(b, c):
    """Exact two-sided binomial McNemar p under p = 1/2, as a Fraction."""
    n = b + c
    if n == 0:
        return Fraction(1)
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1))
    return min(Fraction(1), Fraction(2 * tail, 2 ** n))


def paired(labels, flags_a, flags_b, ids):
    """Solo wins/losses of A vs B by per-case correctness."""
    wins, losses = [], []
    for i, l, a, b in zip(ids, labels, flags_a, flags_b):
        ca = (a == (l == "adverse"))
        cb = (b == (l == "adverse"))
        if ca and not cb:
            wins.append(i)
        elif cb and not ca:
            losses.append(i)
    p = mcnemar_exact_two_sided(len(wins), len(losses))
    return {
        "b_solo_wins": len(wins),
        "c_solo_losses": len(losses),
        "solo_win_ids": wins,
        "solo_loss_ids": losses,
        "mcnemar_exact_two_sided_p_rational": fstr(p),
        "mcnemar_exact_two_sided_p": "%.6f" % float(p),
        "_p": p,
    }


def best_attainable_p(max_wins):
    """Smallest attainable exact two-sided p with wins=max_wins, losses=0."""
    return mcnemar_exact_two_sided(max_wins, 0)


def arm_summary(labels, flags, kinds):
    cm = confusion(labels, flags)
    n_adv = cm["tp"] + cm["fn"]
    n_ben = cm["fp"] + cm["tn"]
    rec = frac(cm["tp"], n_adv)
    fpr = frac(cm["fp"], n_ben)
    out = {
        "confusion_matrix": cm,
        "adverse_recall_exact": "%d/%d" % (cm["tp"], n_adv),
        "adverse_recall": dec4(rec),
        "adverse_recall_wilson95": wilson95(cm["tp"], n_adv),
        "benign_fpr_exact": "%d/%d" % (cm["fp"], n_ben),
        "benign_fpr": dec4(fpr),
        "benign_fpr_wilson95": wilson95(cm["fp"], n_ben),
        "accuracy_exact": "%d/%d" % (cm["tp"] + cm["tn"], len(labels)),
        "by_kind": {},
        "_recall": rec,
        "_fpr": fpr,
    }
    for k in F.BOTH:
        idx = [i for i, kk in enumerate(kinds) if kk == k]
        sub = confusion([labels[i] for i in idx], [flags[i] for i in idx])
        out["by_kind"][k] = {
            "confusion_matrix": sub,
            "adverse_recall_exact": "%d/%d" % (sub["tp"], sub["tp"] + sub["fn"]),
            "benign_fpr_exact": "%d/%d" % (sub["fp"], sub["fp"] + sub["tn"]),
        }
    return out


def strip_private(obj):
    if isinstance(obj, dict):
        return {k: strip_private(v) for k, v in obj.items() if not k.startswith("_")}
    if isinstance(obj, list):
        return [strip_private(v) for v in obj]
    return obj
