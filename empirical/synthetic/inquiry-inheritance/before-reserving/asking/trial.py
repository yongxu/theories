"""One sender, one received wire. Roll all evaluations from D's actual balances."""
from dataclasses import astuple
import gzip
import json
from pathlib import Path
import sys

from ask import Learner, Plan, shape, gap, SCALE
from continuation import (Project, np, old, S, learn, Purse, choices, inquiry, end, result,
                          need, close)

TRAIN = range(1301001, 1305097)
TEST = range(1307001, 1308537)
KEY = [20261215, 107]
SITES = ("split", "hold")
TAGS = ("full", "plain", "force", "late", "first", "opposite", "H", "arrived",
        "gap", "root", "C", "D")
CHANNELS = ("G", "H", "arrived")


def assignment(seed):
    rng = np.random.default_rng([*KEY, seed])
    mode = int(rng.integers(2))
    j = int(rng.integers(8)) if rng.integers(4) else -1
    return mode, j, float(rng.random())


def prepare(p):
    parents, words = zip(*(p.parent(i) for i in range(2)), strict=True)
    if None in words:
        return None
    c, cw = p.assemble([r["end"][0] for r in parents], words, None, "learn")
    if not cw or 2*min(c["end"]) < 304*S:
        return None
    extra = 96 if 2*min(c["end"]) >= 400*S else 0
    d, dw = p.advance(c["end"], cw, "D", "split", cw, "extra", 1, extra)
    # Public arrangement for everyone except the two old, fixed comparators.
    sent = cw if dw == learn.pack(learn.ZERO) else dw
    pool = choices(sent)
    opened = old.Allowance(Purse(d["end"], "E"), 1, 160+extra).can(2)
    return cw, dw, d, extra, pool, opened


def features(pool, x):
    return np.column_stack([learn.reader(x)(learn.unpack(w)[-1]) for w in pool])


def plans(models, form, table):
    out = models["G"].predict(form, table)
    for tag in ("H", "arrived"):
        out[tag] = models[tag].predict(form, table)["full"]
    out.update(gap=gap(form, table), root=Plan(-1, 0, 0))
    return out


def receipts(z):
    if z["report"] is None:
        return dict.fromkeys(CHANNELS, None)
    return dict(G=z["report"], H=z["H"][1] if z["H"] else 0, arrived=SCALE)


def record(path, h):
    e = path["E"]
    return dict(result(path, h), E=[e["action"], e["inquiry"]["diagnose"]["steps"][:1],
                                      e["end"], -sum(t for k, t in e["bills"] if k != "income")],
                F=path["F"]["end"], beforeH=path["tails"][0]["end"] if path["tails"] else None)


def stage(p, packet, mode, strategy, train=False):
    cw, dw, d, extra, pool, opened = packet
    form = shape(pool)
    incoming = dict(d, letter=p.refer(pool[0]))
    paths, cache = {}, {}
    entries = {}
    if opened:
        # Reserve and charge the common menu before giving any candidate policy x.
        # Each counterfactual below starts at D and books this same fee once.
        preview = Purse(d["end"], "E")
        limit = old.Allowance(preview, 1, 160 + extra)
        limit.pay("diagnose.menu", 1)
        x = p.field.paid("E", mode)("diagnose", 0)
        table = features(pool, x)
        options = strategy(form, table)
    else:
        tagset = ["trial"] if train else TAGS[:-2]
        options = {k: Plan(-1, 0, 0) for k in tagset}
        table = None
    if not train:
        for tag, word in (("C", cw), ("D", dw)):
            options[tag] = Plan(-1, pool.index(word) if word in pool else -1,
                                pool.index(word) if word in pool else -1)

    for tag, rule in options.items():
        sel = astuple(rule)
        if sel in cache and rule.minus >= 0:
            entries[tag] = cache[sel]
            continue
        known = cw if tag == "C" else dw if tag == "D" else None
        used = []
        if not opened or rule.minus < 0:
            root = known if known is not None else pool[0]
            path = p.onward(d, root, mode, cw, extra)
            used.append([None, rule.minus])
        else:
            def row(board):
                need(np.array_equal(board, x) and not used, "menu changed")
                return rule.slot

            def select(y):
                index = rule.choose(y)
                used.append([y, index])
                return pool[index]

            path = inquiry(p, incoming, extra, mode, cw, row, select)
        (sign, index), = used
        h = end(p, cw, mode, path, both=False)
        key = str(len(paths))
        paths[key] = record(path, h)
        entries[tag] = [*sel, sign, index, key]
        cache[sel] = entries[tag]
    return dict(paths=paths, actions=entries), form, table


def make(seed, state, training):
    p = Project(seed)
    try:
        out = dict(seed=seed)
        packet = prepare(p)
        if not packet:
            return out
        cw, dw, d, extra, pool, opened = packet
        out.update(kind=d["action"], cash=d["end"], reserve=extra, opened=opened,
                   letter=pool[0].decode("ascii"), original=pool.index(cw) if cw in pool else -1)
        if training:
            mode, j, u = assignment(seed)
            k = int(u*len(pool))
            event, form, table = stage(p, packet, SITES[mode],
                                        lambda f, t: dict(trial=Plan(j, k, k)), True)
            out.update(site=mode, trial=event)
            if opened:
                z = event["paths"]["0"]
                sign = event["actions"]["trial"][3]
                reading = table[j] if j >= 0 else None
                for tag, receipt in receipts(z).items():
                    state[tag].record(form, k, reading, sign, receipt)
        else:
            for i, mode in enumerate(SITES):
                event, _, _ = stage(p, packet, mode, lambda f, t: plans(state, f, t))
                out[mode] = event
        return out
    finally:
        close(p)


def rows():
    learners = {k: Learner() for k in CHANNELS}
    for seed in TRAIN:
        yield make(seed, learners, True)
    locked = {k: learner.freeze() for k, learner in learners.items()}
    for seed in TEST:
        yield make(seed, locked, False)


def save(dest):
    with dest.open("xb") as file, gzip.GzipFile(filename="", mode="wb", mtime=0,
                                               compresslevel=6, fileobj=file) as output:
        for i, row in enumerate(rows(), 1):
            line = json.dumps(row, allow_nan=False, separators=(",", ":"))
            output.write((line+"\n").encode("ascii"))
            if i % 128 == 0:
                print(i, row["seed"], flush=True)


if __name__ == "__main__":
    save(Path(sys.argv[1]))
