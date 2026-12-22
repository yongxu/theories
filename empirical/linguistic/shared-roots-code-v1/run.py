"""One-shot scoring run of shared-roots-code-v1. Needs FREEZE-SPEC.json.

    nice -n 15 python3 -B run.py
"""

import os

for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ.setdefault(_name, "4")

import hashlib  # noqa: E402
import json  # noqa: E402
import sys  # noqa: E402
import time  # noqa: E402

import numpy as np  # noqa: E402

import build_inputs as B  # noqa: E402
import reader as R  # noqa: E402

HERE = B.HERE
FREEZE_PATH = os.path.join(HERE, "FREEZE-SPEC.json")
RESULTS_PATH = os.path.join(HERE, "RESULTS.json")

PARAMS = {
    "deals": 999,
    "side_deals": 199,
    "learned_sizes": [7, 15, 30, 60, 166],
    "a2_cuts": [10000, 30000, 100000, 300000],
    "a3_top": 100,
    "rank_p": 0.005,
    "saving": 0.005,
    "as_good": 0.001,
    "seeds": {"dyn": 10000, "fam": 20000, "R": 30000, "a2_block_order": 40000, "spread": 50000,
              "older": 60000},
}
JUDGED_SETS = ("H1", "H2")
PRIMARY = ("dyn", "fam")
OUTCOMES = ("NO SIGNAL", "TRACE", "SIGNAL, BELOW LEARNED", "SIGNAL, LEVEL WITH LEARNED")


def sha256_file(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def compare_with_deals(value, deals):
    """value and deals are bits per position; lower is better."""
    if value is None:
        return None
    deals = np.asarray(deals)
    median = float(np.median(deals))
    at_least = int((deals <= value).sum())
    return {"median_deal": median, "best_deal": float(deals.min()), "deals": len(deals),
            "rank": 1 + at_least, "p": (1 + at_least) / (1 + len(deals)),
            "saving_vs_median": (median - value) / median}


def deal_scores(reader, tune, held, lab, k, bins, base, count):
    out = {name: [] for name in held}
    for i in range(count):
        res = R.s1(tune, held, reader.model(R.deal(lab, bins, base + i), k))
        for name in held:
            out[name].append(res["bits"][name])
    return out


def s1_report(reader, tune, held, w, rivals, bins, base, count):
    """No groups, W, the learned rivals and W's place among the deals, on each held-out set.

    w and each rival: (labels, number of groups). The rival "L" is the one claim B asks about."""
    none = R.s1(tune, held, None)
    models = {name: reader.model(*pair) for name, pair in {"W": w, **rivals}.items()}
    own = {name: R.s1(tune, held, g) for name, g in models.items()}
    deals = deal_scores(reader, tune, held, *w, bins, base, count)
    spread = PARAMS["seeds"]["spread"]
    of_w = (models["W"], own["W"]["m"])
    return {
        "m": {name: s["m"] for name, s in own.items()},
        "sets": {name: {"positions": h.n, **h.weight(), "none": none["bits"][name],
                        **{arm: s["bits"][name] for arm, s in own.items()},
                        "W_minus_none": h.difference(of_w, (None, 0.0), spread),
                        "W_minus_L": h.difference(of_w, (models["L"], own["L"]["m"]), spread),
                        "deals": compare_with_deals(own["W"]["bits"][name], deals[name])}
                 for name, h in held.items()},
    }


def judge(row, params):
    """The parts of claims A and B for one W on one held-out set."""
    d = row["deals"]
    if d is None:
        return {"rank": False, "helps": False, "saving": False, "as_good_as_learned": False}
    return {"rank": bool(d["p"] <= params["rank_p"]),
            "helps": bool(row["W"] < row["none"]),
            "saving": bool(d["saving_vs_median"] >= params["saving"]),
            "as_good_as_learned": bool(row["W"] <= row["L"] * (1 + params["as_good"]))}


def outcome(judged):
    """One of OUTCOMES for one W. A part counts only if it holds on every judged set."""
    both = {part: all(judged[name][part] for name in JUDGED_SETS) for part in judged[JUDGED_SETS[0]]}
    if not (both["rank"] and both["helps"]):
        return OUTCOMES[0]
    if not both["saving"]:
        return OUTCOMES[1]
    return OUTCOMES[3 if both["as_good_as_learned"] else 2]


def cost_line(none, arm):
    """Text bits an arm saves on the judged sets together, its table, and what is left."""
    saved = sum(none["text_bits"][h] - arm["text_bits"][h] for h in JUDGED_SETS)
    return {"H1_H2_bits_saved": saved, "table_bits": arm["table_bits"], "H1_H2_net": saved - arm["table_bits"]}


class Desk:
    """TRAIN counts and the scored positions for one list A."""

    def __init__(self, a_chars, train_text, tune_text, held_masked):
        self.a = a_chars
        self.vocab = R.Vocab(a_chars, [train_text, tune_text] + [t for d in held_masked.values() for t, _ in d])
        self.tune_pos = R.Positions(self.vocab, [(tune_text, None)])
        self.held_pos = {name: R.Positions(self.vocab, docs) for name, docs in held_masked.items()}
        self.reader = R.Reader(self.vocab, train_text)
        self.bins = R.frequency_bins(self.reader.n1[:self.vocab.na])
        self.tune, self.held = self.new_pairs(self.reader)

    def new_pairs(self, reader, drop=None):
        return (R.NewPairs(reader, self.tune_pos, drop),
                {name: R.NewPairs(reader, pos, drop) for name, pos in self.held_pos.items()})

    def flags(self, chars):
        return np.concatenate((np.isin(self.a, list(chars)), np.zeros(self.vocab.size - self.vocab.na, dtype=bool)))


def compute(read_docs, held_docs, atlas, radicals, params=PARAMS, log=lambda s: None):
    """read_docs: [(path, folded, unfolded)]; held_docs: {name: [same]}; radicals: {char: number};
    atlas: {'dyn': {char: label}, 'fam': same, 'older': labels from older senses only,
    'naming': characters whose mapped senses name a held-out work,
    'particles': characters of the family of particles}."""
    seeds, sizes = params["seeds"], params["learned_sizes"]
    train_blocks, tune_blocks = B.split_blocks(B.blocks_of(read_docs))
    train_text = " ".join(b[0] for b in train_blocks)
    tune_text = " ".join(b[0] for b in tune_blocks)
    windows = B.read_windows(read_docs)
    held_masked, removed = {}, {}
    for name, docs in held_docs.items():
        held_masked[name] = [(folded, B.overlap_mask(folded, windows)) for _, folded, _ in docs]
        removed[name] = {path: [sum(mask), len(mask)]
                         for (path, _, _), (_, mask) in zip(docs, held_masked[name])}
    log("overlap done")

    a_chars = sorted(atlas["dyn"])
    desk = Desk(a_chars, train_text, tune_text, held_masked)
    reader, bins = desk.reader, desk.bins
    labels = {"dyn": atlas["dyn"], "fam": atlas["fam"],
              "R": R.radical_labels(a_chars, R.written_forms(train_blocks), radicals)}
    arms = {name: R.as_vector(a_chars, row) for name, row in labels.items()}
    learned, best, on_tune = R.learn_and_choose(reader, desk.tune, sizes)
    rival = (learned[best], best)
    log("learned groups of sizes %s; TUNE chose %d" % (sorted(learned), best))

    out = {"a_size": len(a_chars), "learned_size": best, "learned_on_tune": {str(k): v for k, v in on_tune.items()},
           "s1_positions": {name: h.n for name, h in desk.held.items()}, "tune_s1_positions": desk.tune.n,
           "list_of_A_bits": R.log2_choose(int((reader.n1 > 0).sum()), len(a_chars)),
           "overlap_removed": removed, "arms": {}}
    cost_none = R.s2(reader, desk.tune_pos, desk.held_pos, None, 0)
    cost_l = R.s2(reader, desk.tune_pos, desk.held_pos, *rival)
    out["cost"] = {"none": cost_none, "L": {**cost_l, **cost_line(cost_none, cost_l)}}
    for name, (lab, k) in arms.items():
        if k not in learned:
            learned[k] = R.learn_groups(R.a_matrix(reader), reader.n1[:desk.vocab.na], k)[0]
        s1 = s1_report(reader, desk.tune, {**desk.held, "TUNE": desk.tune}, (lab, k), {"L": rival, "L_same_size": (learned[k], k)},
                       bins, seeds[name], params["deals"])
        cost = R.s2(reader, desk.tune_pos, desk.held_pos, lab, k)
        judged = {h: judge(row, params) for h, row in s1["sets"].items()}
        out["arms"][name] = {"groups": k, "s1": s1, "judged": judged, "outcome": outcome(judged)}
        out["cost"][name] = {**cost, **cost_line(cost_none, cost)}
        log("main scores %s done" % name)
    out["outcome"] = max((out["arms"][name]["outcome"] for name in PRIMARY), key=OUTCOMES.index)

    # A1: does W add to what is learned
    out["A1"] = {}
    for name in PRIMARY:
        lab, k = arms[name]
        first = reader.model(*rival)
        own = R.s1_two(desk.tune, desk.held, first, reader.model(lab, k))
        deals = {h: [] for h in held_docs}
        for i in range(params["side_deals"]):
            res = R.s1_two(desk.tune, desk.held, first, reader.model(R.deal(lab, bins, seeds[name] + i), k))
            for h in held_docs:
                deals[h].append(res["bits"][h])
        out["A1"][name] = {"m_L": own["m1"], "m_W": own["m2"], "sets": {
            h: {"L_plus_W": own["bits"][h], "deals": compare_with_deals(own["bits"][h], deals[h])}
            for h in held_docs}}
    log("A1 done")

    # A2: a reader who has read little
    rng = np.random.Generator(np.random.PCG64(seeds["a2_block_order"]))
    shuffled = [train_blocks[i][0] for i in rng.permutation(len(train_blocks))]
    out["A2"] = {}
    for size in params["a2_cuts"]:
        parts, have = [], 0
        for block in shuffled:
            if have >= size:
                break
            parts.append(_first_chars(block, size - have))
            have += len(parts[-1]) - parts[-1].count(" ")
        cut = R.Reader(desk.vocab, " ".join(parts))
        tune, held = desk.new_pairs(cut)
        cut_learned, cut_best, _ = R.learn_and_choose(cut, tune, sizes)
        out["A2"][str(size)] = {"train_chars": have, "learned_size": cut_best, "W": {
            name: s1_report(cut, tune, held, arms[name], {"L": (cut_learned[cut_best], cut_best)}, bins,
                            seeds[name], params["side_deals"]) for name in PRIMARY}}
        log("A2 %d done" % size)

    # A3, A6, A7: S1 with some characters taken out as context, as outcome and as candidate
    order = np.lexsort((np.arange(desk.vocab.size), -reader.n1))[:params["a3_top"]]
    common = np.zeros(desk.vocab.size, dtype=bool)
    common[order] = True
    for key, drop in (("A3", common), ("A6", desk.flags(atlas["naming"])), ("A7", desk.flags(atlas["particles"]))):
        tune, held = desk.new_pairs(reader, drop)
        stay = [b[~drop[b]] for b in bins]  # only the characters that stay change labels in a deal
        out[key] = {name: s1_report(reader, tune, held, arms[name], {"L": rival}, stay, seeds[name],
                                    params["side_deals"]) for name in PRIMARY}
        log(key + " done")

    # A8: W_dyn from older senses only, over the shorter list of characters that have one
    old = Desk(sorted(atlas["older"]), train_text, tune_text, held_masked)
    lab, k = R.as_vector(old.a, atlas["older"])
    old_learned, old_best, _ = R.learn_and_choose(old.reader, old.tune, [s for s in sizes if s < len(old.a) // 2])
    report = s1_report(old.reader, old.tune, old.held, (lab, k), {"L": (old_learned[old_best], old_best)},
                       old.bins, seeds["older"], params["deals"])
    judged = {h: judge(row, params) for h, row in report["sets"].items()}
    out["A8"] = {"a_size": len(old.a), "groups": k, "learned_size": old_best, "s1": report,
                 "judged": judged, "outcome": outcome(judged)}
    log("A8 done")
    return out


def _first_chars(text, n):
    """The text up to its n-th Han character."""
    seen = 0
    for i, ch in enumerate(text):
        if ch != " ":
            seen += 1
            if seen == n:
                return text[:i + 1]
    return text


def verify_freeze(spec_path=FREEZE_PATH):
    with open(spec_path, encoding="utf-8") as fh:
        spec = json.load(fh)
    for rel, digest in spec["sha256"].items():
        if sha256_file(os.path.join(B.REPO, rel)) != digest:
            raise SystemExit("hash mismatch since the freeze: " + rel)
    if any(os.path.relpath(p, B.REPO) not in spec["sha256"] for p in B.atlas_files()):
        raise SystemExit("an atlas file was added since the freeze")
    if spec["params"] != PARAMS:
        raise SystemExit("parameters differ from the frozen ones")
    return spec


def main():
    if os.path.exists(RESULTS_PATH):
        sys.exit("RESULTS.json exists; the run is one-shot. Refusing to overwrite.")
    if not os.path.exists(FREEZE_PATH):
        sys.exit("No FREEZE-SPEC.json; run freeze.py first.")
    if not B.tag_present():
        sys.exit("The tag %s is absent (shallow clone?); the texts cannot be read." % B.TAG)
    spec = verify_freeze()
    if np.__version__ != spec["numpy"]:
        sys.exit("numpy differs from the frozen version, and the deals depend on it")
    start = time.time()
    log = lambda s: print("[%6.1fs] %s" % (time.time() - start, s), flush=True)
    fold, radicals = B.load_fold(), B.load_radicals()
    inputs = json.load(open(B.INPUTS_PATH, encoding="utf-8"))["inputs"]
    corpus = B.load_corpus(fold, inputs)  # checks each blob's sha256
    log("inputs cleaned")
    train_blocks, _ = B.split_blocks(B.blocks_of(corpus["READ"]))
    atlas = B.load_atlas(fold, R.written_forms(train_blocks))
    held = {name: corpus[name] for name in ("H1", "H2", "H3")}
    result = compute(corpus["READ"], held, atlas, radicals, PARAMS, log)
    result = {"experiment_id": spec["experiment_id"], "freeze_spec_sha256": sha256_file(FREEZE_PATH),
              "numpy": np.__version__, **result}
    with open(RESULTS_PATH, "x", encoding="utf-8") as fh:
        json.dump(result, fh, ensure_ascii=False, indent=1, sort_keys=True)
        fh.write("\n")
    log("wrote RESULTS.json, outcome " + result["outcome"])


if __name__ == "__main__":
    main()
