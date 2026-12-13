"""Check every work row and paid handoff without invoking the worker's policy.

The replayer commits a row from the current forecast and available slack, then
incorporates the feedback actually visible. The digest covers every rounded
forecast, action and sign. Account checks use a single rounding per batch.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "renewal"))
from check import Renewal, assess, ensure, np, terms
from verify_room import S, heir, source

FEES = dict(live=49, late=49, close=48, older=49, price=80, shift=49)
REPEATED = {1268346, 1268361, 1268378, 1268420}
LIABILITY = tuple(8*m*(2*S+m) for m in range(S+1))
KEEP_G = 96*512


def halt(arm, cash, target, empty, initial, history):
    """Report the first failed admission condition in the registered order."""
    if arm == "rest":
        return "rest"
    tests = ((empty, "empty"), (min(cash) >= target, "target"),
             (len(history) == 128, "time"),
             (min(cash) - FEES[arm]*512 < KEEP_G, "cost"),
             (sum(history[-4:] or initial) <= 0, "return"))
    return next((label for failed, label in tests if failed), None)


def progressive(ticks, room, report):
    """When purchased the callback delivers a sign only after fixing the action."""
    visible = 2*S*room + S - room % 2
    actions = []
    for t in ticks:
        maximum = bisect_right(LIABILITY, visible) - 1
        a = max(-maximum, min(maximum, int(t)))
        actions.append(a)
        sign = report(len(actions)-1) if report is not None else (-1 if a >= 0 else 1)
        visible += a*(2*S*int(sign)-a)
        ensure(visible >= 0, "overspent within batch")
    return np.asarray(actions, dtype=np.int64)


def preset(ticks, room):
    """Search the uniform scale in rounded currency instead of using an inverse."""
    def loss(c):
        amounts = abs(ticks)*c//S
        worst = int(np.sum((amounts+S)**2 - S**2))
        return round(Fraction(worst, 2*S))
    c = bisect_right(range(S+1), room, key=loss) - 1
    return np.trunc(ticks*c/S).astype(np.int64)


def receipt(ticks, signs, room, arm):
    ensure(room >= 0 and ticks.shape == signs.shape == (256,) and
           np.all(abs(ticks) <= S) and np.all(abs(signs) == 1), "invalid work inputs")
    if arm == "close":
        actions = preset(ticks, room)
    else:
        actions = progressive(ticks, room, None if arm == "late" else signs.__getitem__)
    matrix = np.column_stack((ticks, actions, signs)).astype("<i2")
    numerator = int(np.sum(actions*(2*S*signs-actions)))
    income = round(Fraction(numerator, 2*S))
    ensure(income >= -room, "unfunded work settlement")
    return dict(num=numerator, income=income, paid=FEES[arm],
                digest=sha256(matrix.tobytes()).hexdigest())


class Reader(Renewal):
    """One seed, repetition and phase. Caches never cross that boundary."""
    def __init__(self, world, row, phase, counts):
        self.world, self.row, self.phase, self.counts = world, row, phase, counts
        self.words = [json.dumps(w, separators=(",", ":")).encode("ascii") for w in row["lexicon"]]
        ensure(len(self.words) == len(set(self.words)), "duplicate program")
        self.nodes = [terms(b) for b in self.words]
        self.read = [heir.compile_word(b) for b in self.words]
        self.cache, self.tests, self.reviews, self.forecasts, self.decks = {}, {}, {}, {}, {}

    def deck(self, stage, part, twice=False):
        key = stage, part
        if key not in self.decks:
            self.world.switch(self.phase)
            x, u = self.world.deck(stage, part)
            if part == "act":
                x = self.world.inputs(stage, part, "twice")
                gate = self.row["gates"][1 if stage == "G" else 2]
                reflected = x[::2].copy()
                reflected[:, :, gate] *= -1
                ensure(np.array_equal(reflected, x[1::2]), "wrong paired use")
            ensure(np.all(((x[..., 0] > 0) & (x[..., 16] > 0)) == (part == "act")),
                   "inquiry and use overlap")
            self.decks[key] = x, u
        return self.decks[key]

    def readings(self, stage, part, mode, flip=False, slots=None):
        x, u = self.deck(stage, part)
        if slots is None:
            x, u = x[:, 0], u[:, 0]
        else:
            ids = np.arange(len(slots))
            x, u = x[ids, slots], u[ids, slots]
        return self.signs(x, u, self.phase)

    def signs(self, x, u, phase):
        # Draw the two independent signs using the frozen settings and uniforms.
        # The third change flips an already drawn product, never the second axis.
        base = self.world.base
        left = .94*np.tanh(x[:, :16] @ base.axes[0])
        right = .94*base.sign*np.tanh(x[:, 16:32] @ base.axes[1])
        for j, t in zip(self.row["gates"][:2], self.row["cuts"][:2], strict=True):
            right[x[:, j] > t] *= -1
        y = np.where(u[:, 0] < (1+left)/2, 1, -1) * np.where(u[:, 1] < (1+right)/2, 1, -1)
        sign = -1 if phase == "flip" else 1
        if phase == "third":
            sign = np.where(x[:, self.row["gates"][2]] > self.row["cuts"][2], -1, 1)
        return x, y*sign, left*right*sign

    def work(self, i, shift):
        rng = np.random.default_rng([self.row["seed"], 20261213, 701, self.row["rep"], 1, i])
        x = np.repeat(source.settings(rng, 128, True), 2, axis=0)
        x[1::2, self.row["gates"][1]] *= -1
        _, y, m = self.signs(x, rng.random((256, 2)), "flip" if shift else "same")
        a, b, c = self.world.work(i, shift)
        ensure(np.array_equal(a, x) and np.array_equal(b, y) and np.array_equal(c, m),
               "different work input, sign or mean")
        return x, y

    def handoff(self, step, stage, cash, incoming, reference):
        ensure(step["stage"] == stage and step["start"] == cash and
               step["received"] == incoming and 0 <= step["letter"] < len(self.words),
               "handoff disconnected")
        if stage == "E":
            assess.check_evidence(step, "test", self.row["lexicon"])
            self.letters(step, "test", "twice")
        else:
            ensure(assess.grade.audit_step(step, cash, incoming, stage, "test", 1, 0,
                                           self.row["lexicon"]), "unpaid review")
            self.review(step, "twice", False)
        self.use(step, "twice", "test", reference, 0, False)
        self.counts[self.phase + " " + {"G": "G", "E": "H", "F": "I"}[stage]] += 1


def continuation(world, prior, row, counts):
    d, _, f = prior["steps"]
    ensure(prior["seed"] == row["seed"] and f["stop"] is None and
           row["lexicon"][:len(prior["lexicon"])] == prior["lexicon"], "not original F")
    ensure(prior["gates"] + [world.third] == row["gates"] and
           prior["cuts"] + [world.threshold] == row["cuts"] and
           len(set(row["gates"])) == 3, "different experiment")
    ensure(set(row["trials"]) == {*FEES, "rest"}, "missing arm")
    same, flip, third, still = (Reader(world, row, k, counts)
                                for k in ("same", "flip", "third", "still"))
    cache = {}
    for arm, trial in row["trials"].items():
        worker = d if arm == "older" else f
        cash = list(f["end"])
        first = [v for k, v in f["bills"] if k == "income"]
        history = []
        target = min(d["start"]) + KEEP_G
        empty = any(row["lexicon"][a["letter"]] == [1, [[4, 0]]] for a in (f, worker))
        ensure(len(first) == 1 and len(trial["work"]) <= 128, "initial income or overrun")
        for i, sent in enumerate(trial["work"]):
            ensure(halt(arm, cash, target, empty, first, history) is None,
                   "work after stopping condition")
            cash = [v-FEES[arm]*512 for v in cash]
            room = min(cash) - KEEP_G
            ensure(room >= 0, "G's funds spent before the feedback arrived")
            key = i, worker["letter"], arm == "shift" and i >= 2
            if key not in cache:
                x, y = same.work(i, key[2])
                ensure(np.all((x[:, 0] > 0) & (x[:, 16] > 0)), "work outside use region")
                run = same.read[worker["letter"]]
                ticks = np.array([round(S * run(a)) for a in x.tolist()], dtype=np.int64)
                cache[key] = ticks, y
            result = receipt(*cache[key], room, arm)
            ensure(result == sent, f"changed {arm} batch {i}")
            history.append(result["income"])
            cash = [v+result["income"] for v in cash]
            counts["work batches"] += 1
            counts["work rows"] += 256
        reason = halt(arm, cash, target, empty, first, history)
        ensure(reason is not None and reason == trial["stop"], f"incorrect {arm} stop")
        counts["stop " + reason] += 1
        ensure(cash == trial["end"], "wrong carry to G")
        advance = min(cash) >= KEEP_G
        ensure(len(trial["tails"]) == 2*advance, "missing G branch")
        more = False
        if advance:
            g, reverse = trial["tails"]
            same.handoff(g, "G", cash, f["letter"], d["letter"])
            flip.handoff(reverse, "G", cash, f["letter"], d["letter"])
            for part in ("select", "act"):
                x, u = same.deck("G", part)
                other_x, other_u = flip.deck("G", part)
                ensure(not np.array_equal(x, other_x) and not np.array_equal(u, other_u),
                       "coupled G settings")
            more = all(x >= target for x, target in zip(g["end"], d["start"], strict=True))
        for branch, reader in (("later", third), ("still", still)):
            ensure(len(trial[branch]) == 2*more, "wrong continuation after G")
            if more:
                h, last = trial[branch]
                reader.handoff(h, "E", [v-32*512 for v in g["end"]], g["letter"], g["letter"])
                reader.handoff(last, "F", h["end"], h["letter"], g["letter"])
    for stage, part in third.decks.keys() & still.decks.keys():
        ensure(all(np.array_equal(a, b) for a, b in
                   zip(third.deck(stage, part), still.deck(stage, part), strict=True)),
               "different inputs in the third-change control")
    counts["continuations"] += 1


def stream(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf8") as src:
        yield from map(json.loads, src)


def main():
    from lives import World
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path, nargs="?", default=HERE/"ledger.jsonl.gz")
    args = parser.parse_args()
    old = {}
    for r in stream(HERE.parent/"renewal"/"ledger.jsonl.gz"):
        old[r["seed"]] = {k: r[k] for k in ("seed", "lexicon", "gates", "cuts")}
        old[r["seed"]]["steps"] = r["trials"]["1/twice/test"]["steps"]
    pending = {(n, i) for n in range(1268301, 1268429) for i in range(32 if n in REPEATED else 1)}
    counts = Counter()
    for row in stream(args.ledger):
        key = row["seed"], row["rep"]
        ensure(key in pending, "duplicate or unexpected start")
        pending.remove(key)
        try:
            world = World(*key)
            continuation(world, old[key[0]], row, counts)
            world.deck.cache_clear()
        except Exception as exc:
            raise ValueError(f"seed, repetition {key}: {exc}") from exc
    ensure(not pending, "missing starts")
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
