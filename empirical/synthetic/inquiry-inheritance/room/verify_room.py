"""Receipt-only audit of fb6c44b288. No run, field, choice, lab or learn import.

Use the original source for common inputs, independently reconstruct the second
axis, later settings and signed readings, and run the recipient's interpreter.
The frozen grader checks paths, bills and endpoints. This check verifies what
the bills and reported gains refer to, without rerunning candidate searches.
"""
from collections import Counter
from fractions import Fraction
import gzip
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_uses import Check, close, ensure, heir, np
import grade
import source

S = 1024


def action(raw, use, room, full):
    """Reconstruct each recorded action. The all-opposite outcome is attainable.

    Rounded worst loss is nondecreasing in the common scale. Test the claimed
    scale and its immediate successor using exact half-even rounding, bypassing
    both the forward binary search and the grader's threshold formula.
    """
    c = use["c"]
    ensure(type(c) is int and 0 <= c <= S and use["r"] == room, "bad scale or room")
    forecasts = np.array([round(S * value) for value in raw], dtype=np.int64)

    def at(scale):
        t = np.trunc(forecasts * scale / S).astype(np.int64)
        loss = int(np.sum((S + abs(t)) ** 2 - S**2))
        return t, loss

    ticks, worst = at(c)
    following = at(c+1)[1] if c < S else None
    ensure((worst, following) == (use["loss"], use["next"]), "false worst loss")
    if full:
        ensure(c == S, "full control attenuated")
    else:
        ensure(round(Fraction(worst, 2*S)) <= room, "unsafe exposure")
        ensure(following is None or round(Fraction(following, 2*S)) > room,
               "feasible larger exposure")
    return ticks / S


class Replay:
    def __init__(self, row, counts):
        self.row, self.counts = row, counts
        seed = row["seed"]
        base = source.Bench(seed)
        self.early = Check(dict(row, paths={}, axis=base.sign, gate=row["gates"][0],
                                threshold=row["cuts"][0]), counts)
        self.words, self.read = self.early.words, self.early.read
        self.world = self.early.world
        rng = np.random.default_rng([seed, 500])
        self.other = int(rng.choice(sorted(set(range(32, 40)) - {base.cue})))
        self.cut = float(rng.uniform(-.4, .4))
        ensure(row["gates"] == [base.cue, self.other] and
               row["cuts"] == [base.threshold, self.cut], "wrong physical gates")
        self.decks, self.forecasts, self.tests, self.reviews = {}, {}, {}, {}

    def deck(self, stage, part, twice=False):
        """Only the final paired-use layout can depend on the second change."""
        key = stage, part, twice
        if key not in self.decks:
            if stage != "G" and part in ("act", "select"):
                x, u = self.world.deck(stage + "." + part)
            else:
                stream = 600 + 8*"DEFG".index(stage) + (
                    "diagnose", "study", "confirm", "select", "act").index(part)
                rng = np.random.default_rng([self.world.seed, stream])
                if part == "act":
                    x = np.repeat(source.settings(rng, 128, True), 2, axis=0)[:, None, :]
                    x[1::2, :, 32:] *= -1
                else:
                    n, width = {"diagnose": (12, 8), "confirm": (12, 8),
                                "study": (64, 8), "select": (16, 1)}[part]
                    x = source.settings(rng, n*width, False).reshape(n, width, 40)
                u = rng.random((*x.shape[:2], 2))
            if twice:
                x = np.repeat(x[::2], 2, axis=0)
                x[1::2, :, self.other] *= -1
            ensure(np.all(((x[..., 0] > 0) & (x[..., 16] > 0)) == (part == "act")),
                   "training and use regions crossed")
            self.decks[key] = x, u
        return self.decks[key]

    def readings(self, stage, part, mode, flip=False, slots=None):
        x, u = self.deck(stage, part, part == "act" and mode == "twice")
        if slots is None:
            x, u = x[:, 0], u[:, 0]
        else:
            i = np.arange(len(slots))
            x, u = x[i, slots], u[i, slots]
        a = .94*np.tanh(x[:, :16] @ self.world.axes[0])
        b = np.tanh(x[:, 16:32] @ self.world.axes[1])
        if mode == "turn":
            b = np.sqrt(np.maximum(0, 1-b**2))
        b *= .94*self.world.sign
        if mode in ("split", "twice", "after"):
            b[x[:, self.world.cue] > self.world.threshold] *= -1
        if mode == "twice":
            b[x[:, self.other] > self.cut] *= -1
        if mode in ("reverse", "after"):
            b *= -1
        if mode == "erase":
            b.fill(0)
        y = np.where(u[:, 0] < (1+a)/2, 1, -1)
        if mode != "left":
            y *= np.where(u[:, 1] < (1+b)/2, 1, -1)
            a *= b
        return x, (-y if flip else y), (-a if flip else a)

    def predictions(self, stage, part, letter, twice=False):
        # Within one seed equal layouts share x, never labels or balances.
        key = stage, part, letter, twice
        if key not in self.forecasts:
            x = self.deck(stage, part, twice)[0]
            p = list(map(self.read[letter], x.reshape(-1, 40).tolist()))
            self.forecasts[key] = np.array(p).reshape(x.shape[:2])
        return self.forecasts[key]

    def use(self, log, mode, route, original, extra, flip):
        stage = log["stage"]
        if "use" not in log:
            ensure(log["stop"] and not any(k in ("work", "income") for k, _ in log["bills"]),
                   "paid use missing")
            return
        u = log["use"]
        key = stage, mode, flip
        if key not in self.tests:
            self.tests[key] = self.readings(stage, "act", mode, flip)[1:]
        y, m = self.tests[key]
        old = self.predictions(stage, "act", original, mode == "twice")[:, 0]
        raw = self.predictions(stage, "act", log["letter"], mode == "twice")[:, 0]
        ensure(len(y) == u["rows"] == 256 and 0 <= u["replay"] <= 1e-10, "use layout")
        limited = route not in ("seek", "repeat")
        if limited:
            reserve = {"D": 256, "E": 112, "F": 0, "G": 0}[stage] + extra
            cash = min(log["start"])
            for name, delta in log["bills"]:
                if name == "income":
                    break
                cash += delta
            p = action(raw, u, cash - reserve * (S//2), route == "full")
            self.counts["full control" if route == "full" else "safe scales"] += 1
        else:
            ensure("c" not in u, "scaled historical arm")
            p = raw
        total = math.fsum(1 - (p-y)**2)
        close(total, u["total"], "realized gain")
        if limited:
            ensure(total*S*S == u["numerator"], "gain numerator")
        income = [v for k, v in log["bills"] if k == "income"]
        ensure(income == [round(total*S/2)], "actual wallet income")
        close(math.fsum(m**2 - (m-p)**2)/256, u["quality"], "action value")
        if "raw" in u:
            close(math.fsum(m**2 - (m-raw)**2)/256, u["raw"], "statement value")
        for label, values in (("oldSplit", old), ("newSplit", p)):
            ensure(np.count_nonzero(values[::2] != values[1::2]) == u[label], label)
        best = (m[::2]+m[1::2])/2
        close(math.fsum(best**2)/128, u["ceiling"], "shared-prediction ceiling")
        self.counts["uses " + stage] += 1

    def review(self, log, mode, flip):
        if log["stop"] == "select":
            ensure("action" not in log and "letter" not in log, "unpaid review")
            return
        stage, letter = log["stage"], log["received"]
        key = stage, mode, flip, letter
        if key not in self.reviews:
            x, y, _ = self.readings(stage, "select", mode, flip)
            self.reviews[key] = heir.review(self.words[letter], x.tolist(), y.tolist())
        ensure(self.reviews[key] == (self.words[log["letter"]], log["action"]), "wrong review")
        self.counts["independent reviews"] += 1

    def inquiry(self, log, mode, route, price, extra):
        stage, incoming, trace = log["stage"], log["received"], log["inquiry"]
        floor = (304 if stage == "D" else 160) + extra
        spare = max(0, (2*min(log["start"])-floor*S)*2 // (3*S))
        decision = "keep"
        for part in ("diagnose", "confirm"):
            if part not in trace:
                break
            record = trace[part]
            slots, paid = [], []
            for i, (pick, bid, sign) in enumerate(record["steps"]):
                fee = int(i % 8 == 0)
                ensure(spare >= fee+price, "unaffordable menu")
                spare -= fee
                if sign:
                    spare -= price
                    slots.append(pick)
                    paid.append(sign)
            if record["stop"] != "price":
                ensure(record["stop"] == ("limit" if len(paid) == 12 else "budget") and
                       (len(paid) == 12 or spare < price + int(len(paid) % 8 == 0)),
                       "early stop")
            if paid:
                y = self.readings(stage, part, mode, slots=slots)[1]
                ensure(y.tolist() == paid, "false purchased sign")
                decision = max(record["weights"], key=record["weights"].get)
            if part == "confirm":
                break
            weights = record["weights"]
            n = 0
            if paid and max(weights["keep"], weights["reverse"]) < .95 and route != "keepOnly":
                n = next((k for k in (64, 48, 32, 24)
                          if k*price+k//8+14+12*price+2 <= spare), 0)
            ensure(n == len(trace.get("study", "")) and bool(n) == ("confirm" in trace),
                   "study length")
            if n:
                spare -= n*price+n//8+14
                chosen = list(map(int, trace["study"]))
                x, y, _ = self.readings(stage, "study", mode, slots=chosen)
                ensure("".join("+" if v == 1 else "-" for v in y) == trace["observed"],
                       "study signs")
                if route != "blind":
                    board = self.predictions(stage, "study", incoming)[:n]
                    ensure(np.argmax(abs(board), axis=1).tolist() == chosen, "study settings")
                self.counts["studies"] += 1
        ensure(decision == log["proposal"], "wrong posterior choice")
        forced = route == "copyE" and stage == "E"
        ensure(log["action"] == ("forced" if forced else decision), "wrong handoff")
        if forced or decision == "keep":
            ensure(incoming == log["letter"], "not the agreed copy")
        elif decision == "retire":
            ensure(self.words[log["letter"]] == b"[1,[[4,0]]]", "not retired")
        elif decision == "reverse":
            base = self.row["lexicon"][incoming][1]
            ensure(self.row["lexicon"][log["letter"]][1] ==
                   [*base, [4, 0, len(base) - 1, -S]], "not reversed")
        elif decision == "new":
            # Study index identifies the chosen family and empirical octile.
            index, kind = divmod(trace["fit"]["index"], 9)
            if route == "fixed":
                index = 32
            if index < 40 and kind >= 2:
                t = round(S * float(np.quantile(x[:, index], (kind-1)/8)))
                program = self.row["lexicon"][log["letter"]][1]
                ensure(any(op[0] == 3 and program[op[2]] == [1, index] and op[3] == t
                           for op in program), "unsourced coordinate or threshold")
                self.counts["learned cuts"] += 1

    def run(self):
        self.early.run()
        if not self.row["trials"]:
            return
        c = self.row["assembly"]["learn"]
        for key, trial in self.row["trials"].items():
            price, future, arm = key.split("/")
            route, extra = trial["route"], trial["reserve"]
            steps = trial["steps"]
            if arm == "extra" and not extra and route == "extra":
                baseline = self.row["trials"][f"{price}/{future}/cover"]
                ensure(steps == baseline["steps"] and trial["tails"] == baseline["tails"],
                       "different fallback")
                self.counts["400 to 304"] += 1
            for i, log in enumerate(steps + trial["tails"]):
                stage, flip = log["stage"], i == 4
                ensure("letter" not in log or 0 <= log["letter"] < len(self.words), "bad letter")
                mode = "split" if stage == "D" and future in ("after", "twice") else future
                reference = steps[0] if mode == "twice" else c
                if "inquiry" in log:
                    self.inquiry(log, mode, route, int(price), extra)
                elif stage == "D":
                    self.early.paid_probes(log, mode, route, int(price))
                else:
                    self.review(log, mode, flip)
                self.use(log, mode, route, reference["letter"], 0 if stage == "G" else extra, flip)
            self.counts["paired G"] += int(bool(trial["tails"]))
        self.world.deck.cache_clear()


def main():
    with gzip.open(HERE / "ledger.jsonl.gz", "rt", encoding="utf8") as src:
        rows = list(map(json.loads, src))
    expected = json.loads((HERE / "score.json").read_text(encoding="utf8"))
    ensure(grade.summarize(rows) == expected, "published score differs")
    counts = Counter()
    for row in rows:
        try:
            Replay(row, counts).run()
        except Exception as exc:
            raise ValueError(f"seed {row['seed']}: {exc}") from exc
    print("Checked", len(rows), "seeds")
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
