"""Recompute uses and receipts from d9f24ab914's settings and c66b30f741's ledger.

No population fitting or new trials. The original scorer checks all payments,
terminations and verdicts. Here the posted income must also follow independently
from the signed shots and the recipient's evaluation of the delivered bytes.
This does not refit C/D's rejected programs or reselect the refinement settings.
"""
from collections import Counter
import gzip
import json
import math
import os
from pathlib import Path

for name in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS",
             "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np

import heir
from source import Bench
import verdict

HERE = Path(__file__).resolve().parent


def wire(data):
    return json.dumps(data, separators=(",", ":"), allow_nan=False).encode("ascii")


def ensure(ok, message):
    if not ok:
        raise ValueError(message)


def close(actual, logged, field):
    ensure(abs(actual - logged) <= 1e-10, f"{field}: expected {actual}, got {logged}")


def local_word(world, side):
    """Identify the two local and the two unrelated senders by their paid shots."""
    x, y, _ = world.local(side)
    direction = np.sum(x[:768] * y[:768, None], axis=0)
    direction /= max(np.linalg.norm(direction), 1e-12)
    candidates = []
    for scale in (.25, .5, 1, 1.5, 2, 3, 5):
        weights = np.rint(1024 * scale * direction).astype(int)
        projection = np.tanh(x[768:] @ (weights/1024))
        for g in (512, 768, 896, 1024):
            loss = np.sum((y[768:] - g/1024*projection)**2)
            candidates.append((loss, [0, 16*side, g, *weights.tolist()]))
    return wire([1, [min(candidates, key=lambda c: c[0])[1]]])


def expected_reads(start, price, arm, votes):
    """Compare D's observed schedule to the stop conditions, before any income."""
    spare = 2 * min(start) // 1024 - 160 - 48 * price
    pilot = 12 * price + 2
    if arm == "repeat" or spare < pilot:
        return {}
    sizes = {"first": 12}
    spare -= pilot
    longest = arm in ("long", "longblind")
    if spare >= pilot and (longest or abs(votes[0]) < 8):
        sizes["second"] = 12
        spare -= pilot
    if longest or 2 * abs(votes[-1]) < sum(sizes.values()):
        for n in (64, 32):
            if spare >= 2 * (n * price + n//8 + 14):
                sizes.update(find=n, refine=n)
                break
    return sizes


class Check:
    """Caches last exactly one seed. Reused executions still count as path entries."""

    def __init__(self, row, counts):
        self.row, self.counts = row, counts
        self.world = Bench(row["seed"])
        ensure((row["axis"], row["gate"], row["threshold"]) ==
               (self.world.sign, self.world.cue, self.world.threshold), "source drift")
        self.words = [wire(data) for data in row["lexicon"]]
        self.read = [heir.compile_word(b) for b in self.words]
        ensure(len(set(self.words)) == len(self.words), "duplicate letter")
        self.counts["programs"] += len(self.words)
        self.blocks, self.predictions, self.reviews, self.probes = {}, {}, {}, {}

    def block(self, name, mode):
        key = name, mode
        if key not in self.blocks:
            if name in ("L", "R"):
                side = int(name == "R")
                x, y, m = self.world.local(side, use=True)
                x = np.pad(x, ((0, 0), (16*side, 24-16*side)))
            else:
                x, y, m = self.world.draw(name, mode)
                ensure(np.all(((x[:, 0] > 0) & (x[:, 16] > 0)) == name.endswith(".act")),
                       "selection/use overlap")
            self.blocks[key] = x, y, m
        return self.blocks[key]

    def predictions_at(self, name, mode, letter):
        key = name, mode, letter
        if key not in self.predictions:
            x = self.block(name, mode)[0]
            self.predictions[key] = np.array(list(map(self.read[letter], x.tolist())))
            self.counts["distinct prediction rows"] += len(x)
        return self.predictions[key]

    def use(self, log, mode, original=None):
        stage = log["stage"]
        if "use" not in log:
            ensure(log["stop"] and not any(b[0] in ("work", "income") for b in log["bills"]),
                   "missing paid use")
            return
        name = stage if stage in ("L", "R") else stage + ".act"
        x, y, m = self.block(name, mode)
        p = self.predictions_at(name, mode, log["letter"])
        u = log["use"]
        ensure(u["rows"] == len(x) and 0 <= u["replay"] <= 1e-10, "invalid use block")
        total = math.fsum(1 - (y - p)**2)
        close(total, u["total"], "realized gain")
        close(math.fsum(m**2 - (m - p)**2) / len(x), u["quality"], "expected gain")
        income = [v for item, v in log["bills"] if item == "income"]
        ensure(income == [round(1024 * total / len(log["start"]))], "wallet income")
        if original is not None:
            a, b = x[::2], x[1::2]
            ensure(np.array_equal(a[:, :32], b[:, :32]) and
                   np.array_equal(a[:, 32:], -b[:, 32:]), "unpaired use")
            old = self.predictions_at(name, mode, original)
            for field, values in (("oldSplit", old), ("newSplit", p)):
                ensure(np.count_nonzero(values[::2] != values[1::2]) == u[field], field)
            optimum = (m[::2] + m[1::2]) / 2
            close(math.fsum(optimum**2) / len(a), u["ceiling"], "common-answer ceiling")
        self.counts["use blocks"] += 1
        self.counts["use rows"] += len(x)

    def selection(self, log, mode, errors):
        """Check the actual winner's held-out loss, not all rejected fits."""
        name = log["stage"] + ".select"
        _, y, _ = self.block(name, mode)
        chosen = log["action"]
        ensure(chosen == min(errors, key=errors.get), "winner not minimal")
        p = self.predictions_at(name, mode, log["letter"])
        close(math.fsum((y - p)**2), errors[chosen], "selection loss")
        close(len(y), errors["retire"], "retirement loss")
        if log["stage"] == "D":
            old = self.predictions_at(name, mode, log["received"])
            close(math.fsum((y - old)**2), errors["keep"], "keep loss")
            close(math.fsum((y + old)**2), errors["reverse"], "reverse loss")
        self.counts["C/D selections"] += 1

    def paid_probes(self, log, mode, arm, price):
        votes, summed = [], 0
        for part, (positions, signs) in log["purchases"].items():
            key = part, mode, positions, log["received"]
            if key not in self.probes:
                name = "D." + part
                index = np.array(list(map(int, positions)))
                x, y, _ = self.world.draw(name, mode, index)
                ensure(not np.any((x[:, 0] > 0) & (x[:, 16] > 0)), "unpaid region")
                observed = "".join("+" if yn == 1 else "-" for yn in y)
                check, tally = None, None
                if part != "refine":
                    board = self.world.show(name, len(index))
                    p = np.array(list(map(self.read[log["received"]],
                                          board.reshape(-1, 40).tolist()))).reshape(len(index), 8)
                    check = np.argmax(abs(p), axis=1).tolist() == index.tolist()
                    own = p[np.arange(len(index)), index]
                    tally = int(np.dot(np.where(own >= 0, 1, -1), y))
                self.probes[key] = observed, check, tally
            observed, check, tally = self.probes[key]
            ensure(observed == signs, "paid signs")
            if arm not in ("blind", "longblind") and part != "refine":
                ensure(check, "selected setting")
            if part in ("first", "second"):
                summed += tally
                votes.append(summed)
            self.counts["D purchased survey rows"] += len(signs)
        ensure(votes == log["votes"], "diagnostic votes")
        sizes = {k: len(v[0]) for k, v in log["purchases"].items()}
        ensure(sizes == expected_reads(log["start"], price, arm, votes), "stopping rule")
        if votes:
            self.selection(log, mode, log["errors"])
        else:
            ensure(log["letter"] == log["received"] and log["action"] == "pass", "free edit")

    def review(self, log, mode, arm):
        if log["stop"] == "select":
            ensure("action" not in log and "letter" not in log, "unpaid review")
            return
        stage, received = log["stage"], log["received"]
        key = stage, mode, received
        if key not in self.reviews:
            x, y, _ = self.block(stage + ".select", mode)
            self.reviews[key] = heir.review(self.words[received], x.tolist(), y.tolist())
        outgoing, action = self.reviews[key]
        if stage == "E" and arm == "copyE":
            outgoing, action = self.words[received], "forced"
        ensure((outgoing, action) == (self.words[log["letter"]], log["action"]), "review result")
        self.counts["E/F selections"] += 1

    def run(self):
        for side, log in enumerate(self.row["parents"]):
            ensure(local_word(self.world, side) == self.words[log["letter"]], "local word")
            self.use(log, "local")
        assembly = self.row["assembly"]
        if not assembly:
            return
        foreign = Bench(self.row["seed"] + 1000000)
        alt = assembly["stranger"]["heard"]
        ensure(len(alt) == 2, "unrelated senders")
        for i, letter in enumerate(alt):
            ensure(0 <= letter < len(self.words) and local_word(foreign, i) == self.words[letter],
                   "unrelated word")
        for arm, log in assembly.items():
            # The frozen scorer separately checks both substitutions and the empty envelope.
            if arm not in ("stranger", "hideL", "hideR", "unaided"):
                ensure(log["heard"] == assembly["learn"]["heard"], "wrong speaker")
            if log.get("stats"):
                self.selection(log, "hold", log["stats"]["errors"])
            self.use(log, "hold")
        original = assembly["learn"]["letter"]
        for key, chain in self.row["paths"].items():
            price, future, arm = key.split("/")
            for log in chain:
                if "letter" in log:
                    ensure(0 <= log["letter"] < len(self.words), "undeliverable word")
                mode = future
                if log["stage"] == "D":
                    mode = "split" if future == "after" else future
                    self.paid_probes(log, mode, arm, int(price))
                else:
                    self.review(log, mode, arm)
                self.use(log, mode, original)
        self.world.deck.cache_clear()


def main():
    with gzip.open(HERE / "ledger.jsonl.gz", "rt", encoding="utf8") as src:
        rows = list(map(json.loads, src))
    expected = json.loads((HERE / "score.json").read_text(encoding="utf8"))
    ensure(verdict.summarize(rows) == expected, "frozen score differs")
    counts = Counter()
    for row in rows:
        try:
            Check(row, counts).run()
        except Exception as exc:
            raise ValueError(f"seed {row['seed']}: {exc}") from exc
    print("Checked frozen verdicts and", len(rows), "seeds")
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
