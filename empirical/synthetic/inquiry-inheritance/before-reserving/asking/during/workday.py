"""A funded, one-way continuation from G in the failed trial."""
from dataclasses import astuple
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import sys

from listener import METHODS, S, np, learn, perform
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import grade_trial
from continuation import Project, old, need, close, inquiry, end, post, Purse, wire, material
from trial import prepare, record
import source

WORLDS = ("local", "steady", "global")
KEY = [20261215, 115]


def inherited(p, row):
    packet = prepare(p)
    need(packet, "upstream start changed")
    c, _, d, extra, pool, ready = packet
    need(ready and pool[0].decode() == row["letter"], "wrong received word")
    event = row["split"]
    j, a, b, sign, chosen, _ = event["actions"]["full"]

    def choose(y):
        need(sign == y and chosen == (a if y == -1 else b), "not the paid sign")
        return pool[chosen]
    path = inquiry(p, dict(d, letter=p.refer(pool[0])), extra, "split", c, lambda _: j, choose)
    need(record(path, end(p, c, "split", path, both=False)) == grade_trial.record(event, "full"),
         "changed prior")
    if not path["tails"]:
        return None
    g = path["tails"][0]
    return g["end"], dict(g["bills"])["income"], wire(material(p, c), g["letter"])


def generate(p):
    seed = p.world.seed
    rng = np.random.default_rng([seed, *KEY, 0])
    axis = int(rng.choice([j for j in range(32, 40) if j != p.world.cue]))
    cut = float(rng.uniform(-.4, .4))
    at = int(rng.integers(32, 97))
    inputs = []
    for i, n in enumerate((256, 16, 128), 1):
        r = np.random.default_rng([seed, *KEY, i])
        x = source.settings(r, n, i != 2)
        if i == 3:
            x = np.repeat(x, 2, axis=0)
            x[1::2, axis] *= -1
        y, m = p.field.reveal(x, r.random((len(x), 2)), "split")
        inputs.append((x, y, m))
    return axis, cut, at, inputs


def branch(setting, key):
    axis, cut, at, data = setting
    for i, (x, y, m) in enumerate(data):
        switch = np.full(len(y), key == "global")
        if key == "local":
            switch = x[:, axis] > cut
        if not i:
            switch[:at] = False
        yield x, np.where(switch, -y, y), np.where(switch, -m, m)


def job(program, start, data, initial, method):
    x, y, m = data
    bank = Purse(start, "H")
    for label, price in (("transmit", 32), ("work", 48), ("feedback", 1)):
        bank.charge(label, price)
    amounts = []

    def take(i):
        need(i == len(amounts), "future input")
        return x[i], float(initial[i])

    def book(i, amount):
        need(i == len(amounts), "future result")
        amounts.append(amount)
        return 2*S*amount*int(y[i])-amount*amount

    reader, net = perform(program, method, min(bank.cash), take, book)
    if reader.paid is not None:
        bank.charge("search", 14)
    a = np.array(amounts, dtype="<i2")
    wide = a.astype(np.int64)
    need(len(a) == 256 and net == int(np.sum(2*S*wide*y-wide**2)),
         "not the work performed")
    bank.change("income", round(Fraction(net, 2*S)))
    forecast = a/S
    offer = reader.deliver()
    old.heir.compile_word(offer)
    return dict(start=reader.trigger, search=reader.paid, accept=reader.accept,
                changed=offer != program,
                tried=reader.attempts, gate=astuple(reader.gate) if reader.gate else None,
                used=reader.action, num=net, end=list(bank.cash),
                trace=hashlib.sha256(a.tobytes()).hexdigest()[:32],
                quality=old.quality(forecast, m), last=old.quality(forecast[-64:], m[-64:])), offer


def successor(cash, word, paid, new, read):
    if min(cash) < 48*S:
        return None
    x, y, _ = paid
    proposal, decision = old.heir.review(word, x.tolist(), y.tolist())
    values = read(learn.unpack(proposal)[-1])
    a, risk = old.choice.stake(values, min(cash)-48*S)
    _, signs, m = new
    income = old.earnings(a/S, signs)
    wallets = [v-48*S+income for v in cash]
    need(min(wallets) >= 0, "I went negative")
    return dict(action=decision, earned=income, end=wallets, quality=old.quality(a/S, m),
                split=int(np.count_nonzero(a[::2] != a[1::2])), scale=risk["c"])


def run_site(legacy, key, draws):
    start, earned, word = legacy
    hi, qi, wi = branch(draws, key)
    g = learn.unpack(word)[-1]
    raw = learn.reader(hi[0])(g)
    read = learn.reader(wi[0])
    received = read(g)
    m = wi[2]
    event = dict(oldSplit=int(np.count_nonzero(received[::2] != received[1::2])),
                 ceiling=float(np.mean(((m[::2]+m[1::2])/2)**2)), arms={})
    outcomes = {}
    for method in METHODS:
        h, offer = job(word, start, hi, raw, method)
        wallets, report = post(h["end"], earned)
        def continue_with(w):
            k = tuple(wallets), w
            if k not in outcomes:
                outcomes[k] = successor(wallets, w, qi, wi, read)
            return outcomes[k]

        i = continue_with(offer)
        event["arms"][method] = dict(h, posted=report, I=i)
        if method == "try":
            event["prior"] = continue_with(word)
    return event


def one(row):
    seed = row["seed"]
    p = Project(seed)
    try:
        prior = inherited(p, row)
        out = dict(seed=seed)
        if not prior:
            return out
        start, earned, word = prior
        out.update(start=start, earned=earned, word=word.decode("ascii"))
        if min(start) < 81*(S//2):
            out["closed"] = post(start, earned)
            return out
        draws = generate(p)
        out.update(axis=draws[0], cut=draws[1], at=draws[2])
        for key in WORLDS:
            out[key] = run_site(prior, key, draws)
        return out
    finally:
        close(p)


def save(dest):
    rows = grade_trial.read(HERE.parent/"trials.jsonl.gz")[1]
    with dest.open("xb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb",
                                              compresslevel=6, mtime=0) as target:
        for n, r in enumerate(rows, 1):
            target.write((json.dumps(one(r), separators=(",", ":"), allow_nan=False)+"\n").encode())
            if n%64 == 0:
                print(n, r["seed"], flush=True)


if __name__ == "__main__":
    save(Path(sys.argv[1]))
