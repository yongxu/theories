"""One more paid reader, starting at the actual end of the old positive branch."""
from fractions import Fraction
import gzip
import json
from pathlib import Path
import sys

import study
from study import Purse, S, old, np, lab
from source import settings
from score import load, need, SITES, gpass

HERE = Path(__file__).resolve().parent


def samples(seed, flip, part):
    rng = np.random.default_rng([seed, 20261215, 85, int(flip), part])
    x = settings(rng, 128 if part else 16, bool(part))
    if part:
        x = np.repeat(x, 2, axis=0)
        x[1::2, 32:] *= -1
    return x, rng.random((len(x), 2))


def wire(r, i):
    return json.dumps(r["lexicon"][i], separators=(",", ":")).encode("ascii")


def read(program, x):
    signed = lab.learn.reader(x)(lab.learn.unpack(program)[-1])
    replay = np.array(list(map(old.heir.compile_word(program), x.tolist())))
    need(np.max(np.abs(replay-signed)) <= 1e-10, "H program changed")
    return signed


def follow(r, mode, start, letter, flip):
    purse = Purse(start, "H")
    field = old.field.Field(lab.Bench(r["seed"]))
    purse.charge("transmit", 32)
    incoming = wire(r, letter)
    purse.charge("select", 16)
    observed, u = samples(r["seed"], flip, 0)
    signs, _ = field.reveal(observed, u, mode, flip)
    outgoing, action = old.heir.review(incoming, observed.tolist(), signs.tolist())
    purse.charge("work", 48)
    x, u = samples(r["seed"], flip, 1)
    raw = read(outgoing, x)
    amounts, risk = old.choice.stake(raw, min(purse.cash))
    p = amounts/S
    y, m = field.reveal(x, u, mode, flip)
    numerator = int(np.sum(2*S*amounts*y-amounts*amounts))
    purse.change("income", round(Fraction(numerator, 2*S)))
    # C and the law are used only for grading after the last action.
    base = read(wire(r, r["assembly"]["learn"]["letter"]), x)
    use = dict(quality=old.quality(p, m), ceiling=float(np.mean(((m[::2]+m[1::2])/2)**2)),
               oldSplit=int(np.count_nonzero(base[::2] != base[1::2])),
               newSplit=int(np.count_nonzero(p[::2] != p[1::2])),
               numerator=numerator, **risk)
    return dict(purse.close(), use=use, action=action, signs=signs.tolist(), received=letter)


def post(cash, earned):
    b = Purse(cash, "post")
    paid = b.can(32)
    if paid:
        b.charge("postage", 32)
    return list(b.cash), earned if paid else None


def stages(row, mode, path, order):
    if not path["tails"]:
        return dict(tails=[], receipt=None, end=path["F"]["end"])
    g = path["tails"][0]
    earned = dict(g["bills"])["income"]
    cash = g["end"]
    if order == "post":
        cash, receipt = post(cash, earned)
        need(cash == path["return"]["end"] and receipt == study.reply(path), "G changed")
    tails = []
    if min(cash) >= 48*S:
        tails = [follow(row, mode, cash, g["letter"], flip) for flip in (False, True)]
        cash = tails[0]["end"]
    if order == "read":
        cash, receipt = post(cash, earned)
    return dict(tails=tails, receipt=receipt, end=cash)


def extend(r, mode, path):
    result = {k: stages(r, mode, path, k) for k in ("post", "read")}
    result["g"] = gpass(path)
    return result


def generate(rows):
    for r in rows:
        out = dict(seed=r["seed"])
        if "B" in r:
            if r["part"] == "train":
                out["actual"] = extend(r, SITES[r["assigned"][0]], r["B"]["actual"])
            else:
                for i, mode in enumerate(SITES):
                    out[mode] = {a: extend(r, mode, r["B"][mode][a]) for a in "DC"}
        yield out


if __name__ == "__main__":
    with Path(sys.argv[1]).open("xb") as raw, gzip.GzipFile(filename="", mode="wb",
            mtime=0, fileobj=raw, compresslevel=6) as target:
        for row in generate(load(HERE/"ledger.jsonl.gz")):
            line = json.dumps(row, separators=(",", ":"), allow_nan=False)
            target.write((line+"\n").encode("ascii"))
