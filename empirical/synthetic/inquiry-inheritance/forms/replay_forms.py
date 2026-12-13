"""Replay the high-price histories from paid rows, without the forward pipeline.

Reuses the independent alignment recipient, the underlying sensor axes/decks,
and NumPy's SVD and symmetric eigensolver. The numerical basis matters here:
even rotations within an exact plane can change the rounded letter. All bills,
letters, actions, use files and five-way choices must be byte-exact. Scalar
evidence uses the preceding replay's absolute tolerance of 1e-10.
"""
from collections import Counter
import gzip
from itertools import combinations_with_replacement, permutations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"alignment"))
import replay as aid
from replay import np, require, match

METHODS = ("free", "exact", "soft", "dropL", "dropR", "flat", "one")
PAIRS = tuple(combinations_with_replacement(range(6), 2))


def project(z):
    return z.real[:, None]*z.real + z.imag[:, None]*z.imag


def distance(columns, truth):
    if len(truth) != columns.shape[1]:
        return None
    found = [project(z) for z in columns.T]
    return min(max(float(np.sqrt(np.sum((a-b)**2))) for a, b in zip(truth, order, strict=True))
               for order in permutations(found))


def spectrum(rows):
    """A column per monomial, with unit Frobenius basis for symmetric forms."""
    require(rows.shape == (192, 6), "structure needs the paid fit block alone")
    columns = []
    for i, j in PAIRS:
        column = rows[:, i]*rows[:, j]
        if i != j:
            column = column*np.sqrt(2)
        columns.append(column-column.mean())
    design = np.asarray(columns).T
    u, singular, vt = np.linalg.svd(design, full_matrices=False)
    require(np.max(abs((u*singular) @ vt - design)) < 1e-11, "singular reconstruction")
    ratios = [float(a/max(b, singular[0]*1e-12))
              for a, b in zip(singular[:-1], singular[1:], strict=True)]
    gap = max(ratios)
    exact = sum(int(s <= 1e-10*singular[0]) for s in singular)
    soft = 20-ratios.index(gap) if gap >= 1.8 else 0
    return vt, gap, dict(exact=exact, soft=soft)


def planes(rows, vt, n):
    if n not in (1, 2, 3):
        return np.empty((6, 0), dtype=complex), 0.
    # Use the same seeded orientations; independently rank the possible planes.
    weights = np.random.default_rng(1213).standard_normal((12, n))
    candidates = weights @ vt[-n:]
    forms = np.empty((12, 6, 6))
    for column, (i, j) in zip(candidates.T, PAIRS, strict=True):
        forms[:, i, j] = forms[:, j, i] = column if i == j else column/np.sqrt(2)
    eigenvalues, vec = np.linalg.eigh(forms)
    require(np.max(abs(forms @ vec - vec*eigenvalues[:, None])) < 1e-11, "plane decomposition")
    modes = vec[:, :, ::2] + 1j*vec[:, :, 1::2]
    loss = np.mean((abs(rows @ modes)**2-1)**2, axis=1)
    choices = []
    for i, errors in enumerate(loss):
        indices = sorted(range(3), key=errors.__getitem__)[:n]
        choices.append((sum(float(errors[j]) for j in indices), i, indices))
    miss, row, indices = min(choices)
    return modes[row][:, indices], miss


def search(x, y, residual, frames, method):
    """Exhaust all products and independently project the residual onto each."""
    libraries = []
    for columns, remove in zip(frames, ("dropL", "dropR"), strict=True):
        if method in (remove, "flat"):
            eye = np.eye(6)
            columns = (eye[:, ::2]+1j*eye[:, 1::2])[:, :columns.shape[1]]
        libraries.append(np.hstack((columns, columns.conj())))
    left, right = libraries
    best = None
    for i, a in enumerate((x @ left).T):
        for j, b in enumerate((y @ right).T):
            feature = a*b
            scale = aid.coefficient(feature, residual)
            gain = float(abs(scale)**2*np.sum(abs(feature)**2))
            if best is None or gain > best["gain"]:
                best = dict(count=left.shape[1]*right.shape[1], i=i, j=j, gain=gain)
                term = (left[:, i]*scale, right[:, j])
    return term, best


def alternate(method, free, letter, paid, frames):
    """D's diagnostics, budget and old alternatives cannot change across methods."""
    if method == "free" or "fit" not in paid:
        return free, {}
    info = free[2]
    x, y, t = paid["fit"]
    c = complex(*info["coef"])
    tuned = aid.scaled(letter, c)
    choices = dict(retire=aid.EMPTY, keep=letter, flip=aid.scaled(letter, -1), refit=tuned)
    detail = {}
    if method != "one":
        sides = frames["exact" if method == "exact" else "soft"]
        if any(side.shape[1] == 0 for side in sides):
            return free, {}
        residual = t - c*aid.prediction(letter, x, y)
        term, detail = search(x, y, residual, sides, method)
        choices["extend"] = aid.encode((*aid.factors(tuned), term))
    scores = {k:aid.gain(v, paid["select"]) for k, v in choices.items()}
    best = "retire"
    for key in ("keep", "flip", "refit"):
        if scores[key] > max(.03, scores[best]):
            best = key
    if "extend" in scores and scores["extend"] > scores[best]+.03:
        # The margin is measured from the best existing nonempty option even
        # if it fell just short of the threshold for sending that option.
        if scores["extend"] > max(scores[k] for k in ("keep", "flip", "refit"))+.03:
            best = "extend"
    evidence = dict(info, scores=scores, proposal=choices.get("extend", aid.EMPTY))
    return (best, choices[best], evidence), detail


class Account:
    """Release only the paid prefix and check its hash before using it."""
    def __init__(self, panel, original, stage, world, mirror, balance):
        self.p, self.stage, self.world, self.mirror = panel, stage, world, mirror
        self.start = self.balance = balance
        self.price = 1 if stage == "C" else 3
        self.reserve = {"C":2400, "D":960, "E":192}[stage]
        self.offsets = Counter()
        self.receipts, self.claimed, self.data = [], original["paid"], {}

    def buy(self, part, n):
        idx = aid.WORLDS.index(self.world)
        directory = dict(C=dict(fit=10, select=11),
                         D=dict(check=20+3*idx, fit=21+3*idx, select=22+3*idx),
                         E=dict(read=40+idx))
        k = directory[self.stage][part]
        start = self.offsets[part]
        self.balance -= self.price*n
        require(self.balance >= self.reserve and 0 < n <= 2048-start, "unsafe bill")
        raw_x, raw_y, u, axis = (a[start:start+n] for a in self.p.device.deck(k))
        law = self.p.law(self.world, self.mirror)
        z = np.einsum("ij,jk,ik->i", raw_x, law, raw_y)
        t = aid.sample(z, u, axis, "price")
        x, y = (a[start:start+n].copy() for a in self.p.display(k))
        ticket = [part, start, n, self.price, self.balance, aid.digest(x, y, t)]
        i = len(self.receipts)
        require(i < len(self.claimed), "purchase omitted")
        match(self.claimed[i], ticket, f"{self.stage} purchase {part} at {start}")
        self.receipts.append(ticket)
        self.offsets[part] += n
        self.data[part] = (x, y, t)
        return x, y, t

    def check(self, entry, choice, tag):
        act, text, evidence = choice
        require(self.balance >= self.reserve, "reserve")
        q = self.p.quality(entry["report"], self.world, self.mirror)
        expected = dict(start=self.start, end=self.balance, paid=self.receipts,
                        n=sum(self.offsets.values()), action=act, report=text, evidence=evidence, Q=q)
        if self.stage == "E":
            expected["later"] = self.p.uses(self.world, self.mirror, entry["report"])
        match(entry, expected, tag)
        self.p.count[self.stage] += 1
        self.p.count[self.stage+" purchases"] += len(self.receipts)
        self.p.count[self.stage+" readings"] += expected["n"]


class Forms(aid.Panel):
    def __init__(self, seed, error, count):
        super().__init__(seed, count)
        self.eta = error/100
        self.blocks = 2 if seed >= 1272133 else 3
        self.groups, self.displays = [], {}
        for basis in (self.left, self.right):
            a, b = map(project, basis)
            self.groups.append((a, b) if self.blocks == 2 else (a, b, np.eye(6)-a-b))

    def display(self, k):
        if k not in self.displays:
            result = []
            for side, x in enumerate(self.device.deck(k)[:2]):
                def noise(stream):
                    rng = np.random.default_rng([self.seed, k, stream, side])
                    return rng.standard_normal(x.shape)/np.sqrt(2)
                if self.blocks == 2:
                    p, q = self.groups[side]
                    x = x @ (p+q) + noise(44) @ (np.eye(6)-(p+q))
                if self.eta:
                    x = (x + self.eta*noise(45))/np.sqrt(1+self.eta**2)
                result.append(x)
            self.displays[k] = result
        return self.displays[k]

    def quality(self, text, world, mirror):
        pred, truth = aid.matrix(text), self.law(world, mirror)
        shrink = 1/(1+self.eta**2)
        q = float(np.sum(2*shrink*(pred.conj()*truth).real-abs(pred)**2)/4)
        ceiling = .81 if world == "stay" else (.405 if len(aid.factors(text)) == 2 else .2025)
        require(q <= ceiling*shrink**2 + 1e-10, "noisy quality ceiling")
        return q

    def uses(self, world, mirror, text):
        # The true outcome retains clean phases; only the policy sees noise.
        key = world, mirror
        if key not in self.cases:
            k = 50+aid.WORLDS.index(world)
            x, y, u, turn = self.device.deck(k)
            z = np.einsum("ij,jk,ik->i", x, self.law(world, mirror), y)
            directions = np.exp(2j*np.pi*(turn[:, None]+np.arange(5)/5))
            probs = (1+z.real[:, None]*directions.real+z.imag[:, None]*directions.imag)/5
            require(np.min(probs) >= 0 and np.max(abs(probs.sum(1)-1)) < 1e-12, "five outcomes")
            answer = np.argmax(probs.cumsum(1) > u[:, None], axis=1)
            a, b = self.display(k)
            self.cases[key] = a, b, directions, probs, answer, aid.digest(a, b, directions, answer)
        return super().uses(world, mirror, text)

    def recover(self, paid, audit, tag):
        if "fit" not in paid:
            require(audit == {}, "unpaid local recovery")
            return {}
        result, checks = {"exact":[], "soft":[]}, {"exact":[], "soft":[]}
        for side, x in enumerate(paid["fit"][:2]):
            vt, gap, sizes = spectrum(x)
            reused = {}
            for name, size in sizes.items():
                if size not in reused:
                    reused[size] = planes(x, vt, size)
                columns, miss = reused[size]
                result[name].append(columns)
                dist = distance(columns, self.groups[side])
                checks[name].append(dict(count=columns.shape[1], gap=gap, miss=miss, distance=dist))
                self.count[name+" sides"] += 1
                self.count[name+" wrong counts"] += int(dist is None)
                if dist is not None:
                    self.count[name+" max error"] = max(self.count[name+" max error"], dist)
        match(audit, checks, tag+".axes")
        return result

    def check_view(self, view, data, old):
        mirror = view == "mirror"
        c = data["C"]
        start = Account(self, c, "C", "stay", mirror, 4192)
        start.check(c, aid.first(start.buy), view+".C")
        if old:
            require(c == old["C"], "old C")
        for world in ("stay", "mix"):
            tag = view+"."+world
            group = data[world]
            require(set(group["arms"]) == set(METHODS), "menu")
            control = group["arms"]["free"]["D"]
            d = Account(self, control, "D", world, mirror, c["end"])
            free = aid.revise(c["report"], d.buy, c["end"]//3, True)
            require(d.offsets in ({"check":96}, {"check":96, "fit":192, "select":128}),
                    "incorrect high-price search")
            frames = self.recover(d.data, group["axes"], tag)
            futures = ("mix", "mixflip") if world == "mix" else ("stay",)
            for method, records in group["arms"].items():
                arm = tag+"."+method
                row, later = records["D"], records["E"]
                require(set(later) == set(futures), "missing E")
                choice, search_log = alternate(method, free, c["report"], d.data, frames)
                match(records["search"], search_log, arm+".search")
                d.check(row, choice, arm+".D")
                if method == "one":
                    require(len(aid.factors(row["report"])) <= 1, "extra term")
                if old and method == "free":
                    require(row == old["D"][world], "old D")
                for case, e in later.items():
                    bill = Account(self, e, "E", case, mirror, row["end"])
                    bill.check(e, aid.review(row["report"], bill.buy), arm+".E."+case)
                    if old and method == "free":
                        require(e == old["E"][case], "old E")

    def check_all(self, row, old):
        require(row["count"] == self.blocks and set(row["views"]) == set(aid.VIEWS), "stratum")
        for view, data in row["views"].items():
            self.check_view(view, data, old["views"][view]["price"] if old else None)
        mix = [v["mix"]["arms"] for v in row["views"].values()]
        for method in METHODS:
            ok = all(aid.adds_second_term(dict(D={"mix":m[method]["D"]}, E=m[method]["E"]))
                     for m in mix)
            self.count["J "+method] += int(ok)
            if method == "soft" and ok:
                improves = all(m[method]["E"][w]["later"]["expected"] -
                               m["one"]["E"][w]["later"]["expected"] > .005
                               for m in mix for w in ("mix", "mixflip"))
                self.count["U soft"] += int(improves)
                self.count[f"J soft {self.blocks} planes"] += 1
        self.count["pairs"] += 1


def entries(name):
    with gzip.open(name, "rt", encoding="ascii") as file:
        yield from map(json.loads, file)


def main():
    old = {r["seed"]:r for r in entries(HERE.parent/"alignment"/"ledger.jsonl.gz")}
    require(set(old) == set(range(1271101, 1271133)), "prior ledger")
    plan = [(s, 0) for s in sorted(old)] + [(s, k) for s in range(1272101, 1272165)
                                            for k in (0, 8, 65)]
    results = {}
    for (seed, error), record in zip(plan, entries(HERE/"ledger.jsonl.gz"), strict=True):
        require(record["seed"] == seed and record["error"] == error, "wrong start")
        count = results.setdefault("old" if seed in old else str(error), Counter())
        try:
            Forms(seed, error, count).check_all(record, old.get(seed))
        except Exception as exc:
            raise ValueError(f"seed={seed} error={error}: {exc}") from exc
    print(json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()
