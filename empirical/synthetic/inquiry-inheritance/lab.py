"""Run the preregistered histories. Only this layer can draw or settle any bill."""
from __future__ import annotations

import os
for env in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS",
            "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[env] = "1"

import json
import sys
from pathlib import Path
import numpy as np

import heir
import learn
from source import Bench, MODES

SEEDS = range(1265301,1265333)
FIRST = ("learn", "hideL", "hideR", "unaided", "linear", "stranger",
         "permuted", "product", "calibrated")
NEXT = ("seek", "repeat", "blind", "long", "longblind", "permuted", "old", "fixed", "copyE")
UNIT = 1024
RESERVE = 160
SEARCH = 14


class End(Exception):
    """This history may not buy anything else."""


class Purse:
    def __init__(self, balances, stage):
        self.cash = tuple(balances)
        self.log = dict(stage=stage, start=list(balances), bills=[], stop=None)

    def can(self, amount):
        return min(self.cash)*len(self.cash) >= amount*UNIT

    def charge(self, item, amount):
        # The two contributors split the cost, neither can spend the other's balance.
        if not self.can(amount):
            self.log["stop"] = item
            raise End
        self.change(item, -amount*UNIT//len(self.cash))

    def change(self, item, ticks):
        self.log["bills"].append([item, ticks])
        self.cash = tuple(x + ticks for x in self.cash)
        if min(self.cash) < 0:
            self.log["stop"] = item
            raise End

    def close(self):
        self.log["end"] = list(self.cash)
        return self.log


def quote(n, price):
    return n*price + (n+7)//8


def pair_concat(a, b):
    return tuple(np.concatenate(uv, axis=0) for uv in zip(a, b, strict=True))


def investigate(received, price, policy, bank, survey, validate):
    """No world labels. The two callbacks give access only after purchasing."""
    log = bank.log
    log.update(purchases={}, votes=[], reads=0)
    def buy(part, count, attempt=None):
        bank.charge(part, quote(count, price))
        rows = survey(part, count)
        picks = learn.select(received, rows, policy, attempt)
        x, y = survey(part, count, picks)
        log["purchases"][part] = ["".join(map(str, picks)), "".join("+" if v>0 else "-" for v in y)]
        log["reads"] += count
        return x, y

    def affordable(amount):
        return bank.can(RESERVE + 48*price + amount)

    if policy == "repeat" or not affordable(quote(12, price)):
        return "pass", received
    pilot = buy("first", 12)
    votes = learn.diagnose(received, *pilot)
    log["votes"].append(votes)
    if (abs(votes) < 8 or policy in ("long","longblind")) and affordable(quote(12, price)):
        pilot = pair_concat(pilot, buy("second", 12))
        votes = learn.diagnose(received, *pilot)
        log["votes"].append(votes)
    fit = None
    if 2*abs(votes) < len(pilot[1]) or policy in ("long","longblind"):
        for n in (64,32):
            if not affordable(2*(quote(n,price)+SEARCH)):
                continue
            first = buy("find", n)
            bank.charge("firstSearch", SEARCH)
            temp = learn.propose(received, *first, policy)
            follow = buy("refine", n, temp)
            bank.charge("finalSearch", SEARCH)
            fit = learn.propose(received, *pair_concat(first, follow), policy)
            log["search"] = [temp[-1], fit[-1]]
            break
    bank.charge("select", 48*price)
    log["reads"] += 48
    action, out, log["errors"] = learn.decide(received, fit, validate())
    return action, out


def score(wire, base, x, y, m):
    """Used by the cashier, never the learner. Independently execute the wire."""
    run = learn.reader(x)
    p = run(learn.unpack(wire)[-1])
    other = heir.compile_word(wire)
    replay = np.fromiter(map(other, x.tolist()), dtype=float)
    error = float(np.max(np.abs(p - replay)))
    if not error <= 1e-10 or not np.all(np.abs(m) <= 1):
        raise ValueError("receipt does not reproduce the same claim")
    q = dict(total=float(np.sum(2*y*p-p*p)), quality=float(np.mean(2*m*p-p*p)),
             replay=error, rows=len(y))
    if base is not None:
        prev = run(learn.unpack(base)[-1])
        if not np.all(x[::2,:32] == x[1::2,:32]) or not np.all(x[::2,32:] == -x[1::2,32:]):
            raise ValueError("unpaired input")
        q.update(oldSplit=int(np.count_nonzero(prev[::2] != prev[1::2])),
                 newSplit=int(np.count_nonzero(p[::2] != p[1::2])),
                 ceiling=float(np.mean(((m[::2]+m[1::2])*.5)**2)))
    return q


def signal(world, side):
    x, y, _ = world.local(side)
    return learn.pack(learn.estimate(16*side, x, y))


class History:
    def __init__(self, seed):
        self.world = Bench(seed)
        self.elsewhere = Bench(seed + 1000000)
        self.words = {}
        self.executed = {}

    def refer(self, wire):
        if wire not in self.words:
            heir.compile_word(wire)
            self.words[wire] = len(self.words)
        return self.words[wire]

    def settle(self, bank, wire, mode, original=None):
        letter = self.refer(wire)
        bank.log["letter"] = letter
        stage = bank.log["stage"]
        bank.charge("work", 48)
        key = (stage, letter, mode, original)
        if key not in self.executed:
            x, y, m = self.world.draw(stage+".act", mode)
            if not np.all((x[:,0] > 0) & (x[:,16] > 0)):
                raise ValueError("training inputs in test")
            self.executed[key] = score(wire, original, x, y, m)
        usage = self.executed[key]
        bank.log["use"] = usage
        bank.change("income", round(usage["total"]*UNIT/len(bank.cash)))
        if stage != "F":
            bank.charge("transmit", 32)

    def parent(self, side):
        bank = Purse([1248*UNIT], "LR"[side])
        try:
            bank.charge("train", 1024)
            bank.charge("fit", 16)
            bank.charge("ship", 32)
            word = signal(self.world, side)
            # Local authors prepay the envelope. No second charge on delivery.
            bank.log["letter"] = self.refer(word)
            bank.charge("work", 48)
            x, y, m = self.world.local(side, use=True)
            x = np.pad(x, ((0,0), (16*side,24-16*side)))
            bank.log["use"] = usage = score(word, None, x, y, m)
            bank.change("income", round(usage["total"]*UNIT))
        except End:
            word = None
        return bank.close(), word

    def assemble(self, cash, words, foreign, policy):
        bank = Purse(cash, "C")
        letters = [foreign[i] if policy in ("stranger", "hide"+"LR"[i]) else words[i]
                   for i in (0, 1)]
        bank.log["heard"] = [] if policy == "unaided" else list(map(self.refer, letters))
        try:
            bank.charge("train", 192)
            bank.charge("search", 30)
            bank.charge("select", 96)
            training = self.world.draw("C.train", "hold")[:2]
            valid = self.world.draw("C.select", "hold")[:2]
            if policy == "unaided":
                letters = []
            action, candidate, stats = learn.together(letters, *training, valid, policy)
            bank.log.update(action=action, stats=stats)
            self.settle(bank, candidate, "hold")
        except End:
            candidate = None
        return bank.close(), candidate

    def coauthor(self, cash, original, mode, price, method):
        bank = Purse(cash, "D")
        bank.log["received"] = self.refer(original)
        def survey(name, n, picks=None):
            if picks is None:
                return self.world.show("D."+name, n)
            if len(picks) != n:
                raise ValueError("unpaid rows")
            return self.world.draw("D."+name, mode, picks)[:2]
        def validate():
            return self.world.draw("D.select", mode)[:2]
        try:
            action, outgoing = investigate(original, price, method, bank, survey, validate)
            bank.log["action"] = action
            self.settle(bank, outgoing, mode, original)
        except End:
            outgoing = None
        return bank.close(), outgoing

    def receive(self, cash, letter, stage, mode, original, force_copy):
        bank = Purse(cash, stage)
        bank.log["received"] = self.refer(letter)
        try:
            bank.charge("select", 64 if stage == "E" else 32)
            x, y, _ = self.world.draw(stage+".select", mode)
            # The actual receiver works only with bytes and independent evidence.
            outgoing, action = heir.review(bytes(letter), x.tolist(), y.tolist())
            if force_copy and stage == "E":
                outgoing, action = letter, "forced"
            bank.log["action"] = action
            self.settle(bank, outgoing, mode, original)
        except End:
            outgoing = None
        return bank.close(), outgoing

    def continue_from(self, d, next_word, original, mode, force_copy):
        chain = [d]
        for stage in ("E", "F"):
            if next_word is None:
                break
            log, next_word = self.receive(chain[-1]["end"], next_word, stage, mode, original, force_copy)
            chain.append(log)
        return chain

    def experiment(self):
        parents, words = zip(*(self.parent(side) for side in (0,1)), strict=True)
        row = dict(seed=self.world.seed, axis=self.world.sign, gate=self.world.cue,
                   threshold=self.world.threshold, parents=parents, assembly={}, paths={})
        if None not in words:
            cash = [p["end"][0] for p in parents]
            foreign = [signal(self.elsewhere, side) for side in (0,1)]
            for policy in FIRST:
                log, word = self.assemble(cash, words, foreign, policy)
                row["assembly"][policy] = log
                if policy == "learn":
                    original = word
            if original is not None:
                first = row["assembly"]["learn"]["end"]
                for p in (1,4):
                    for mode in MODES:
                        for method in NEXT:
                            d, w = self.coauthor(first, original, mode, p, method)
                            for end in (mode,"after") if mode=="split" else (mode,):
                                row["paths"][f"{p}/{end}/{method}"] = self.continue_from(
                                    d, w, original, end, method == "copyE")
        row["lexicon"] = [json.loads(b) for b in self.words]
        self.world.deck.cache_clear()
        return row


def run(dest):
    with dest.open("x", encoding="utf-8") as ledger:
        for seed in SEEDS:
            row = History(seed).experiment()
            print(json.dumps(row, separators=(",", ":"), allow_nan=False), file=ledger, flush=True)
            print(f"checked through {seed}", flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
