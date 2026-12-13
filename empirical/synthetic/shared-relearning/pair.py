"""PC2. Two separate accounts with a single opportunity to lend. Local CPU only."""
from __future__ import annotations

import argparse
import csv
import hashlib
import inspect
import itertools
import math
import sys
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "paid-concepts"
FROZEN = "45457b7393b2b1aafe94bef7e2bb83ca32a839fabd4f231d27433f784a33316d"
if hashlib.sha256((BASE / "run.py").read_bytes()).hexdigest() != FROZEN:
    raise ValueError("PC1 changed")
sys.path.insert(0, str(BASE))
import run as pc

pc.require(Path(pc.__file__).resolve() == BASE / "run.py", "wrong PC1 module")
SEEDS = range(1262301, 1262333)
METHODS = ("review", "reset", "copy")
ORDERS = ("ST", "TS", "TT")
MODES = ("solo", "left", "right", "gate", "noisy", "early")
ENV = {"S": "stable", "T": "turn"}
LEND = pc.PRICE
HALF = LEND // 2


def quoted_lab(repo):
    # Add one pre-update output from the same residuals as StepObservation.
    # No second observation, no new noise and no changes to the update rule.
    body = inspect.getsource(pc.archive)
    before = "reserve = yield residual_loss, active_dim, bg_n"
    after = before + ", tuple(delta_noisy_list)"
    body = pc.replace_once(body, before, after)
    scope = vars(pc).copy()
    exec(compile(body, "pc2-observation", "exec"), scope)
    return scope["archive"](repo)


@dataclass
class Account:
    reserve: int = pc.INITIAL
    stock: int = pc.SLOTS
    steps: int = 0
    stop: str = ""
    received: str = ""
    born: list = field(default_factory=list)
    gains: list = field(default_factory=list)
    overlap: str = "-"

    def open_epoch(self, t, incoming, inspect_pair):
        if self.stop:
            return
        pc.require(t == self.steps, "illegal restart")
        if t:
            if self.stock < 13 or self.reserve < LEND:
                self.stop = "material" if self.stock < 13 else "fee"
                return
            self.stock -= 13
            self.reserve -= LEND
        self.received += str(int(bool(incoming)))
        if inspect_pair:
            if self.reserve < pc.CHECK:
                self.stop = "check"
                return
            self.reserve -= pc.CHECK

    def status(self):
        return self.steps, (pc.SLOTS - self.stock)//13, self.reserve, self.stop or "complete"

    def fields(self):
        return [*self.status(), self.received, ",".join(map(str,self.born)) or "-",
                ",".join(f"{t}={gain:.17g}" for t,gain in self.gains) or "-", self.overlap]


@dataclass
class Pair:
    order: str
    mode: str
    people: tuple = field(default_factory=lambda: (Account(), Account()))
    lender: int = -1
    paid60: int = 0
    paid90: int = 0
    bits: str = "-"

    def transfer(self, source, amount):
        a,b = self.people[source],self.people[1-source]
        if a.stop or b.stop or a.reserve < amount or b.reserve+amount > pc.CAP:
            return 0
        money = a.reserve+b.reserve
        a.reserve -= amount
        b.reserve += amount
        pc.require(money == a.reserve+b.reserve, "money changed hands incorrectly")
        return amount

    def clear(self, t, offers):
        if any(a.stop for a in self.people):
            return
        if t == 30:
            source = -1
            if self.mode in ("left","right"):
                source = int(self.mode == "right")
            elif self.mode in ("gate","early","noisy"):
                # Only these two local comparisons can orient the loan.
                index = 2 if self.mode == "noisy" else 0
                self.bits = "".join(str(int(a.reserve >= offers[w][index]))
                                    for w,a in zip(self.order,self.people))
                if self.bits in ("10","01"):
                    source = self.bits.index("1")
            if source >= 0 and self.transfer(source,LEND):
                self.lender = source
        elif self.lender >= 0:
            if t == 60:
                self.paid60 = self.transfer(1-self.lender, LEND if self.mode == "early" else HALF)
            elif t == 90 and self.paid60 == HALF:
                self.paid90 = self.transfer(1-self.lender, HALF)

    def fields(self):
        return [self.order, self.mode, self.bits, self.lender, self.paid60, self.paid90,
                *self.people[0].fields(), *self.people[1].fields()]


def rounds(seed, lab, stream, targets, rule, audit):
    """All 18 pairs run in lockstep. Only living accounts take steps.

    Up to the first unpaid batch, the same (seed, world, rule) gives identical
    learning states. The frozen learner does not use reserve for prediction
    or learning. Share only this pure computation, never cash or eligibility.
    """
    pairs = [Pair(order,mode) for order,mode in itertools.product(ORDERS,MODES)]
    members = {w:[a for pair in pairs for side,a in zip(pair.order,pair.people) if side == w]
               for w in ENV}
    carry = {w:() for w in ENV}
    for i in range(3):
        incoming = {w:pc.packet(carry[w],rule) for w in ENV}
        review = {w:bool(incoming[w]) and rule == "review" for w in ENV}
        learners = {}
        for w in ENV:
            for a in members[w]:
                a.open_epoch(i*30,incoming[w],review[w])
            learners[w] = lab.generation(pc.epoch(stream, targets[w], i), lab.ARMS[4],
                                         eta_def=0.0, arm1_lr=0.14,
                                         inherited=incoming[w], muted=False, inspect=review[w])
        for j in range(30):
            t = 30*i+j
            offers = {}
            for w in ENV:
                if any(not a.stop for a in members[w]):
                    loss,width,bg,deltas = next(learners[w])
                    bill = pc.cost(lab, loss,width,bg, bool(i and j==0), review[w] and j==0)
                    proxy = round((0.30 + 0.09*width + sum(d*d for d in deltas)/96)*pc.UNIT)
                    pc.require(width in (4,6) and len(deltas)==96 and bill.need>0, "quote")
                    offers[w] = (bill.need, bill.flow, proxy)
            if t in (30,60):
                for pair in pairs:
                    pair.clear(t,offers)
            for w,(need,flow,proxy) in offers.items():
                for a in members[w]:
                    if not a.stop and a.reserve < need:
                        a.stop = "floor"
                live = [a for a in members[w] if not a.stop]
                notice = [seed,rule,w,t,need,flow,proxy,int(bool(incoming[w])),int(review[w] and not j)]
                if not live:
                    audit.writerow([*notice,"-","-","-"])
                    continue
                born,gain,carry[w] = learners[w].send(live[0].reserve/pc.UNIT)
                sim = "-"
                if born and i == 1 and review[w]:
                    sim = format(pc.overlap(incoming[w][0], carry[w][0]), ".17g")
                check = "-" if gain is None else format(gain,".17g")
                audit.writerow([*notice,int(born),check,sim])
                for a in live:
                    pc.require(a.steps == t and a.reserve >= need, "unpaid update")
                    if born:
                        a.born.append(t)
                    if gain is not None:
                        pc.require(math.isfinite(gain), "gain")
                        a.gains.append((t,gain))
                    if sim != "-":
                        a.overlap = sim
                    a.steps += 1
                    a.reserve = min(pc.CAP, max(0,a.reserve+flow))
        for learner in learners.values():
            learner.close()
    for pair in pairs:
        pair.clear(90,{})
    return pairs


def baseline(original, stream, targets, rule, pairs):
    """Fresh PC1 instances for both solo roles. Compare only to the paid paths."""
    solo = pairs[0]
    pc.require((solo.order,solo.mode) == ("ST","solo"), "order")
    for w,person in zip(solo.order,solo.people):
        trial = pc.Trial()
        for i in range(3):
            if not trial.stop:
                pc.run_epoch(original, pc.epoch(stream,targets[w],i),i,rule,trial)
        pc.require(person.status() == trial.status() and tuple(person.born) == trial.births
                   and tuple(person.gains) == trial.gains
                   and person.received == "".join(map(str,trial.imported)), (w,rule,"PC1"))


PERSON = "updates built left stop received births gains overlap".split()
COLUMNS = ["seed","rule","order","mode","bits","lender","paid60","paid90",
           *(f"{s}_{v}" for s in ("L","R") for v in PERSON)]
LEDGER = "seed rule world t need flow proxy incoming review born gain overlap".split()


def run(dest, repo, seeds=SEEDS):
    orig = pc.archive(repo)
    lab = quoted_lab(repo)
    dest.mkdir(parents=True,exist_ok=True)
    with (dest/"pairs.tsv").open("x",encoding="utf-8",newline="") as pairs_file, \
         (dest/"charges.tsv").open("x",encoding="utf-8",newline="") as ledger_file:
        ledger = csv.writer(ledger_file,delimiter="\t",lineterminator="\n")
        records = csv.writer(pairs_file,delimiter="\t",lineterminator="\n")
        records.writerow(COLUMNS)
        ledger.writerow(LEDGER)
        for seed in seeds:
            stream = lab.build_episode_stream(lab.generate_seed_geometry(seed),lab.REGIMES[1])
            targets = {w:pc.world(lab,stream,env) for w,env in ENV.items()}
            pc.require(targets["S"][:30] == targets["T"][:30], "mismatched prefix")
            for rule in METHODS:
                pairs = rounds(seed,lab,stream,targets,rule,ledger)
                baseline(orig,stream,targets,rule,pairs)
                for pair in pairs:
                    records.writerow([seed,rule,*pair.fields()])
            ledger_file.flush()
            pairs_file.flush()
            print(f"Finished {seed}.",flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("dest",type=Path)
    cli.add_argument("--repo",type=Path,default=HERE.parents[2])
    args = cli.parse_args()
    run(args.dest,args.repo)
