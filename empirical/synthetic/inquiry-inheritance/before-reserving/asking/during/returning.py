"""Fresh upstream lives. I sees one program and can quote earlier completed subprograms."""
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import sys

from hearing import LIVE, listen, S
from size import selective
from workday import (np, learn, old, Project, need, close, post, wire, material, generate,
                     job, branch, grade_trial, prepare, inquiry)
from continuation import choices
from trial import features
from ask import shape
from replay_sample import regenerate

HERE = Path(__file__).resolve().parent
IDS = range(1311001, 1313049)
STATIONS = ("local", "steady", "global")
ARRANGEMENTS = ("fixed", "selective", "copy", "copySize")


def frozen():
    train = grade_trial.read(HERE.parent/"trials.jsonl.gz")[0]
    return regenerate(train)["G"].freeze()


def continue_to_g(p, policy):
    batch = prepare(p)
    if not batch:
        return None
    c, _, d, extra, pool, eligible = batch
    if not eligible:
        path = p.onward(d, pool[0], "split", c, extra)
    else:
        menu = p.field.paid("E", "split")("diagnose", 0)
        plan = policy.predict(shape(pool), features(pool, menu))["full"]
        def buy(x):
            need(np.array_equal(x, menu), "unexpected menu")
            return plan.slot
        path = inquiry(p, dict(d, letter=p.refer(pool[0])), extra, "split", c, buy,
                       lambda y: pool[plan.choose(y)])
    if not path["tails"]:
        return None
    g = path["tails"][0]
    return g["end"], dict(g["bills"])["income"], wire(material(p, c), g["letter"])


def pair(word, inputs):
    roots = choices(word)
    earlier = next((w for w in roots[1:] if learn.unpack(w)[-1][0] == 4), word)
    read = learn.reader(inputs)
    return earlier, tuple(read(learn.unpack(w)[-1]) for w in (word, earlier))


def record(a, y, m, room, **extra):
    num = int(np.sum(a*(2*S*y-a)))
    earned = round(Fraction(num, 2*S))
    need(room+earned >= 0, "overdrawn")
    acts = a/S
    return dict(room=room, earned=earned, quality=old.quality(acts, m),
                last=old.quality(acts[-64:], m[-64:]),
                trace=hashlib.sha256(a.astype("<i2").tobytes()).hexdigest()[:32], **extra)


def batch_work(cash, word, paid, batch, key):
    room = min(cash)-(48 if key in ("fixed", "selective") else 40)*S
    if room < 0:
        return None
    if key in ("fixed", "selective"):
        chosen, act = old.heir.review(word, paid[0].tolist(), paid[1].tolist())
    else:
        chosen, act = word, "keep"
    x, y, m = batch
    raw = learn.reader(x)(learn.unpack(chosen)[-1])
    if key in ("selective", "copySize"):
        a, _ = selective(raw, room)
    else:
        a, _ = old.choice.stake(raw, room)
    return record(a, y, m, room, action=act, split=int(np.count_nonzero(a[::2] != a[1::2])))


def price_bound(m, remaining):
    """Exact, fixed t=3/4. Omit the live fee so the static rival has more money."""
    means = map(lambda x: abs(Fraction(float(x))), m)
    surplus = sum(max(0, v-Fraction(3,4))**2 for v in means)*Fraction(4, 7)
    budget = Fraction(2048*remaining+S-remaining%2, S*S)
    return str((Fraction(3,4)*budget+surplus)/256)


def roll(cash, predictions, y, m, order, key):
    room = min(cash)-81*512
    need(room >= 0, "insufficient initial money")
    inputs = list(zip(*(np.rint(v[order]*S).astype(int).tolist() for v in predictions),
                      strict=True))
    results = y[order].tolist()
    actions = []
    def offer(j):
        need(j==len(actions), "lookahead")
        return inputs[j]
    def settle(j, a):
        need(j==len(actions), "repeated settlement")
        actions.append(a)
        return a*(2048*results[j]-a)
    report = listen(key, room, offer, settle)
    return record(np.array(actions, dtype=np.int64), y[order], m[order], room, **report)


def start(seed, policy):
    p = Project(seed)
    try:
        line = continue_to_g(p, policy)
        out = dict(seed=seed)
        if not line:
            return out
        start, income, g = line
        out.update(start=start, G=income, word=g.decode("ascii"))
        if min(start) < 81*512:
            out["closed"] = post(start, income)
            return out
        draws = generate(p)
        out.update(axis=draws[0], cut=draws[1], at=draws[2])
        order = np.random.default_rng([seed,20261215,119,0]).permutation(256)
        for mode in STATIONS:
            task, paid, wi = branch(draws, mode)
            raw = learn.reader(task[0])(learn.unpack(g)[-1])
            h, letter = job(g, start, task, raw, "try")
            cash, mail = post(h["end"], income)
            legacy = learn.reader(wi[0])(learn.unpack(g)[-1])
            m = wi[2]
            rec = dict(h=h, sent=letter.decode("ascii"), cash=cash, mail=mail,
                       oldSplit=int(np.count_nonzero(legacy[::2] != legacy[1::2])),
                       ceiling=float(np.mean(((m[::2]+m[1::2])/2)**2)),
                       settled={k:batch_work(cash, letter, paid, wi, k) for k in ARRANGEMENTS})
            out[mode] = rec
            if mode == "local" and 80*512 <= min(cash) < 81*512:
                _, redo, restored = branch(draws, "steady")
                rec["copyOnly"] = batch_work(cash, letter, redo, restored, "copy")
            if mode == "local" and min(cash) >= 81*512:
                # Everything before I is identical, including the paid report.
                _, redo, restored = branch(draws, "steady")
                need(np.array_equal(restored[0], wi[0]), "unmatched inputs")
                earlier, forecasts = pair(letter, wi[0])
                rec["otherIsG"] = earlier == g
                rec["opposites"] = bool(np.all((forecasts[0] == forecasts[1]) |
                                               (forecasts[0] == -forecasts[1])))
                rec["upper"] = price_bound(m, min(cash)-40*S)
                for name, obs, new in (("stay", paid, wi), ("restore", redo, restored)):
                    rec[name] = {k:roll(cash, forecasts, new[1], new[2], order, k) for k in LIVE}
                    rec[name]["review"] = batch_work(cash, letter, obs, new, "fixed")
                    rec[name]["copy"] = batch_work(cash, letter, obs, new, "copy")
        return out
    finally:
        close(p)


def save(dest):
    fixed = frozen()
    with dest.open("xb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb",
                                               mtime=0, compresslevel=6) as archive:
        for j, seed in enumerate(IDS, 1):
            line = json.dumps(start(seed, fixed), separators=(",", ":"), allow_nan=False)
            archive.write((line+"\n").encode("ascii"))
            if j%64 == 0:
                print(j, seed, flush=True)


if __name__ == "__main__":
    save(Path(sys.argv[1]))
