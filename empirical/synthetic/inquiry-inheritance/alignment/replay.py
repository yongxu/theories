"""Independently reconstruct the frozen alignment receipts from raw decks.

Only Device's two sensor bases and unlabelled random decks are reused. No
writer, recipient, instrument, scoring or judging routine is called. Amounts,
letters and sample digests must agree exactly. Floating evidence is compared
up to 1e-10 because projections and the singular vectors use different sums.
"""
from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
import json
import math
import os
from pathlib import Path

for variable in ("VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np
from pool import Device


ARMS = ("three", "horizontal", "axes", "scramble", "one", "price")
WORLDS = ("stay", "flip", "erase", "mix", "mixflip")
VIEWS = ("direct", "mirror")
EMPTY = "[1,[]]"
TERNARY = (1+2j, 1-2j, complex(-5/3))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def match(actual, expected, path):
    require(type(actual) is type(expected), path + " type")
    if type(expected) is dict:
        require(actual.keys() == expected.keys(), path + " fields")
        for key, value in expected.items():
            match(actual[key], value, f"{path}.{key}")
    elif type(expected) is list:
        require(len(actual) == len(expected), path + " length")
        for i, value in enumerate(expected):
            match(actual[i], value, f"{path}[{i}]")
    elif type(expected) is float:
        require(abs(actual-expected) <= 1e-10, f"{path}: {actual} vs {expected}")
    else:
        require(actual == expected, path)


def encode(terms):
    def quant(x):
        return min(32767, max(-32767, round(float(x)*2048)))
    data = [[[[quant(z.real), quant(z.imag)] for z in v] for v in pair] for pair in terms]
    return json.dumps([1, data], separators=(",", ":"))


@lru_cache(maxsize=256)
def factors(text):
    require(type(text) is str and len(text.encode("ascii")) <= 1600, "letter size")
    version, terms = json.loads(text)
    require(type(version) is int and version == 1 and type(terms) is list
            and len(terms) <= 2, "grammar")
    result = []
    for pair in terms:
        require(type(pair) is list and len(pair) == 2, "term")
        for v in pair:
            require(type(v) is list and len(v) == 6, "factor")
            for c in v:
                require(type(c) is list and len(c) == 2 and
                        all(type(k) is int and abs(k) <= 32767 for k in c), "coefficient")
        result.append(tuple(np.array([complex(a, b)/2048 for a, b in v]) for v in pair))
    require(encode(result) == text, "noncanonical letter")
    return tuple(result)


def scaled(text, ratio):
    return encode([(ratio*u, v) for u, v in factors(text)])


def matrix(text):
    w = np.zeros((6, 6), dtype=complex)
    for u, v in factors(text):
        w += u[:, None]*v
    return w


def prediction(text, x, y):
    return np.einsum("ij,ij->i", x @ matrix(text), y)


def leading(x, y, residual):
    # Recover the largest left singular direction from a Hermitian eigenproblem.
    m = (x.T*residual) @ y * (4/len(x))
    eig, basis = np.linalg.eigh(m @ m.conj().T)
    require(eig[-1] > eig[-2], "non-unique leading component")
    u = basis[:, -1]
    anchor = u[abs(u).argmax()]
    u = u*(abs(anchor)/anchor)*math.sqrt(math.sqrt(eig[-1]))
    v = (u.conj() @ m) / np.sum(abs(u)**2)
    return u, v


def coefficient(p, t):
    d = float(np.sum(abs(p)**2))
    return complex(np.sum(p.conj()*t))/d if d else 0j


def gain(text, data):
    x, y, t = data
    p = prediction(text, x, y)
    return float(np.mean(abs(t)**2-abs(t-p)**2))


def first(buy):
    candidate = encode([leading(*buy("fit", 1536))])
    score = gain(candidate, buy("select", 256))
    choice = ("first", candidate) if score > .03 else ("retire", EMPTY)
    return *choice, dict(proposal=candidate, score=score)


def revise(letter, buy, capacity, allow):
    x, y, t = buy("check", 96)
    r = coefficient(prediction(letter, x, y), t).real
    evidence = dict(diagnosis=r)
    reverse = scaled(letter, -1)
    if abs(r) >= .78:
        return ("keep", letter, evidence) if r > 0 else ("flip", reverse, evidence)
    free = capacity - 96 - 128 - 256 - 64
    size = max((96 * 2**k for k in range(5) if 96 * 2**k <= free), default=0)
    if size == 0:
        return "retire", EMPTY, evidence
    x, y, t = buy("fit", size)
    p = prediction(letter, x, y)
    c = coefficient(p, t)
    c /= max(1, abs(c)/1.5)
    adjusted = scaled(letter, c)
    options = dict(retire=EMPTY, keep=letter, flip=reverse, refit=adjusted)
    if allow:
        options["extend"] = encode((*factors(adjusted), leading(x, y, t-c*p)))
    check = buy("select", 128)
    scores = {k:gain(txt, check) for k, txt in options.items()}
    best = max(("keep", "flip", "refit"), key=scores.get)
    if allow and scores["extend"] > .03 + max(0, scores[best]):
        best = "extend"
    elif scores[best] <= .03:
        best = "retire"
    evidence.update(coef=[c.real, c.imag], scores=scores, proposal=options.get("extend", EMPTY))
    return best, options[best], evidence


def review(letter, buy):
    # Re-evaluate the two competing signs on each whole observed prefix.
    rows, log = [], []
    if letter != EMPTY:
        for _ in range(8):
            rows.append(buy("read", 32))
            x, y, t = map(np.concatenate, zip(*rows))
            p = prediction(letter, x, y)
            cross = float(np.sum(2*(p.real*t.real + p.imag*t.imag)))
            norm = float(np.sum(abs(p)**2))
            log.append([cross, norm])
            if abs(cross) > norm + 2*math.sqrt(len(p)):
                if cross > 0:
                    return "keep", letter, log
                return "flip", scaled(letter, -1), log
    return "retire", EMPTY, log


def digest(*arrays):
    return sha256(b"".join(a.tobytes() for a in arrays)).hexdigest()


def sample(z, u, axis, arm):
    if arm == "horizontal":
        return (2*(u < (1+z.real)/2)-1).astype(complex)
    if arm == "axes":
        vertical = axis < .5
        pos = u < (1+np.where(vertical, z.imag, z.real))/2
        return np.where(vertical, 2j, 2)*(2*pos-1)
    a = (5+3*z.real)/16
    probs = np.column_stack((a+z.imag/4, a-z.imag/4, 3*(1-z.real)/8))
    require(np.min(probs) >= 0 and np.max(abs(probs.sum(1)-1)) < 1e-12, "three outcomes")
    return np.asarray(TERNARY)[np.argmax(probs.cumsum(1) > u[:, None], axis=1)]


def permute(seed, key, offset, y, t):
    rng = np.random.default_rng([seed, key, 701, offset])
    indices = np.arange(len(t))
    for value in TERNARY:
        bucket = np.flatnonzero(t == value)
        shuffled = bucket.copy()
        rng.shuffle(shuffled)
        indices[bucket] = shuffled
    require(np.array_equal(t, t[indices]) and len(set(indices)) == len(t), "bad pairing")
    return y[indices]


def adds_second_term(path):
    """The mixed-history requirement on a single orientation, before ablation."""
    d = path["D"]["mix"]
    forward, reverse = (path["E"][w] for w in WORLDS[-2:])
    return (d["action"] == "extend" and len(factors(d["report"])) == 2
            and forward["action"] == "keep" and reverse["action"] == "flip"
            and min(d["Q"], forward["Q"], reverse["Q"]) > .2525
            and min(forward["later"]["expected"], reverse["later"]["expected"]) > .24)


class Panel:
    def __init__(self, seed, count):
        self.seed, self.count = seed, count
        self.device = Device(seed)
        self.left, self.right = self.device.mat
        for axes in (self.left, self.right):
            require(np.max(abs(axes @ axes.conj().T - 2*np.eye(2))) < 1e-12, "sensor basis")
        self.cases = {}

    def law(self, world, mirror):
        w = self.left[0, :, None]*self.right[0]
        if world.startswith("mix"):
            w = (w + self.left[1, :, None]*self.right[1])/2
        multiplier = 0 if world == "erase" else (-.9 if world.endswith("flip") else .9)
        return multiplier*(w.conj() if mirror else w)

    def uses(self, world, mirror, text):
        key = world, mirror
        if key not in self.cases:
            x, y, u, turn = self.device.deck(50+WORLDS.index(world))
            z = np.einsum("ij,jk,ik->i", x, self.law(world, mirror), y)
            directions = np.exp(2j*np.pi*(turn[:, None]+np.arange(5)/5))
            probs = (1+z.real[:, None]*directions.real+z.imag[:, None]*directions.imag)/5
            require(np.min(probs) >= 0 and np.max(abs(probs.sum(1)-1)) < 1e-12, "five outcomes")
            answer = np.argmax(probs.cumsum(1) > u[:, None], axis=1)
            self.cases[key] = x, y, directions, probs, answer, digest(x, y, directions, answer)
        x, y, directions, probs, answer, file = self.cases[key]
        p = prediction(text, x, y)
        values = directions.real*p.real[:, None]+directions.imag*p.imag[:, None]
        choices = np.argmax(values, axis=1)
        self.count["five-way rows"] += 2048
        return dict(count=2048, hits=int(np.count_nonzero(choices == answer)),
                    expected=float(probs[np.arange(2048), choices].mean()),
                    best=float(probs.max(1).mean()), file=file, choices=digest(choices))

    def stage(self, entry, view, arm, world, stage, balance, letter):
        mirror = view == "mirror"
        price = 3 if arm == "price" and stage != "C" else 1
        reserve = dict(C=2400, D=320*price, E=64*price)[stage]
        keys = dict(C=dict(fit=10, select=11), E=dict(read=40+WORLDS.index(world)),
                    D={s:20+3*WORLDS.index(world)+i for i, s in enumerate(("check", "fit", "select"))})
        starts, bills = Counter(), []
        w = self.law(world, mirror)

        def buy(part, n):
            k, offset = keys[stage][part], starts[part]
            starts[part] += n
            after = balance-price*sum(starts.values())
            require(n > 0 and starts[part] <= 2048 and after >= reserve, "unfunded purchase")
            x, y, u, axis = (v[offset:offset+n] for v in self.device.deck(k))
            z = np.einsum("ij,jk,ik->i", x, w, y)
            t = sample(z, u, axis, arm)
            if arm == "scramble":
                y = permute(self.seed, k, offset, y, t)
            bills.append([part, offset, n, price, after, digest(x, y, t)])
            self.count["paid blocks"] += 1
            self.count["readings"] += n
            return x, y, t

        if stage == "C":
            action, text, evidence = first(buy)
        elif stage == "D":
            action, text, evidence = revise(letter, buy, balance//price, arm != "one")
        else:
            action, text, evidence = review(letter, buy)
        width = len(factors(entry["report"]))
        own = matrix(entry["report"])
        q = float(np.sum(2*(own.conj()*w).real - abs(own)**2)/4)
        if width <= 1 and world.startswith("mix"):
            require(q <= .2025+1e-11, "rank-one limit")
        if arm == "one":
            require(width <= 1, "control added a term")
        total = sum(starts.values())
        expected = dict(start=balance, paid=bills, action=action, n=total, end=balance-price*total,
                        report=text, evidence=evidence, Q=q)
        if stage == "E":
            expected["later"] = self.uses(world, mirror, entry["report"])
        match(entry, expected, f"{self.seed}.{view}.{arm}.{stage}.{world}")
        self.count[stage+" "+action] += 1

    def run(self, views):
        require(set(views) == set(VIEWS), "orientation")
        changes = []
        for view in VIEWS:
            require(set(views[view]) == set(ARMS), "missing arm")
            for arm in ARMS:
                group = views[view][arm]
                c, d, e = (group[k] for k in "CDE")
                require(set(group) == set("CDE") and set(d) == set(WORLDS[:-1])
                        and set(e) == set(WORLDS), "missing continuation")
                self.stage(c, view, arm, "stay", "C", 4192, None)
                for w in WORLDS[:-1]:
                    self.stage(d[w], view, arm, w, "D", c["end"], c["report"])
                for w in WORLDS:
                    sender = d["mix" if w == "mixflip" else w]
                    self.stage(e[w], view, arm, w, "E", sender["end"], sender["report"])
            changes.extend(self.controls(views[view]))
        self.reflection(*(views[v]["horizontal"] for v in VIEWS))
        for arm in ("three", "axes"):
            both = all(adds_second_term(views[v][arm]) for v in VIEWS)
            self.count[arm+" C pairs"] += int(both)
            if arm == "three":
                self.count["F pairs"] += int(both and min(changes) > .005)
        self.count["pairs"] += 1

    def controls(self, view):
        up = view["three"]
        for arm in ("one", "price"):
            require(up["C"] == view[arm]["C"], "different initial letters")
        for w, d in up["D"].items():
            one = view["one"]["D"][w]
            require(d["paid"] == one["paid"], "unpaired model comparison")
            if "scores" in d["evidence"]:
                scores = d["evidence"]["scores"]
                require(one["evidence"]["scores"] == {k:v for k, v in scores.items()
                                                       if k != "extend"}, "changed alternatives")
        for w in WORLDS[-2:]:
            a, b = (view[k]["E"][w]["later"] for k in ("three", "one"))
            require(a["file"] == b["file"], "different five-way questions")
            delta = a["expected"]-b["expected"]
            self.count["comparisons"] += 1
            self.count["expected gain > .005"] += int(delta > .005)
            self.count["expected decline"] += int(delta < 0)
            self.count["fewer hits"] += int(a["hits"] < b["hits"])
            self.count["extra hits"] += a["hits"]-b["hits"]
            yield delta

    @staticmethod
    def reflection(a, b):
        def stages(v):
            yield v["C"]
            for s in ("D", "E"):
                for w in v[s]:
                    yield v[s][w]
        for left, right in zip(stages(a), stages(b), strict=True):
            for key in ("start", "paid", "n", "end", "report", "action", "evidence"):
                require(left[key] == right[key], "horizontal record changed")
        require(a["C"]["Q"]+b["C"]["Q"] <= .81+1e-11, "reflection limit")


def main():
    count = Counter()
    with gzip.open(Path(__file__).with_name("ledger.jsonl.gz"), "rt", encoding="ascii") as book:
        for seed, line in zip(range(1271101, 1271133), book, strict=True):
            record = json.loads(line)
            require(record["seed"] == seed and type(record["seed"]) is int, "starting pair")
            Panel(seed, count).run(record["views"])
    print(json.dumps(count, sort_keys=True))


if __name__ == "__main__":
    main()
