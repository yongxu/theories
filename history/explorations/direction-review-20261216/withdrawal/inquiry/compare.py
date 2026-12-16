"""Retrospective comparisons of the original schedule, one cut and one interval."""
import csv
import json
import sys
import tempfile
from pathlib import Path
from types import FunctionType

from assess import SEEDS, load
from fees import ROOT, insist, rows
from fresh import frozen, variants

OLD = range(1262301, 1262333)
HERE = Path(__file__).resolve().parent


class Collect:
    def __init__(self):
        self.values = []

    def writerow(self, row):
        self.values.append(tuple(map(str, row)))


def terms(pair):
    # Use the frozen fee implementation. The only new action is to choose
    # the repayment amounts at 30, still before taking the additional reply.
    priced = variants(pair)
    base = priced.__globals__["Pair"]

    class Schedule(base):
        amount = 0

        def quote_amount(self, own):
            if self.mode == "interval":
                return 428820 if 1910000 <= own < 2020000 else 360000
            return 362926 if own >= 2020000 else 428820

        def clear(self, t, offers):
            if self.mode not in ("conditional", "interval"):
                return super().clear(t, offers)
            if t == 30:
                a, b = self.people
                left, right = self.quote_amount(a.reserve), self.quote_amount(b.reserve)
                mode, self.mode = self.mode, "half36"
                try:
                    super().clear(t, offers)
                finally:
                    self.mode = mode
                if self.quote != "none":
                    insist(left == right, "no common schedule")
                    self.amount = left
            elif self.amount and self.lender == 0:
                if t == 60:
                    self.paid60 = self.transfer(1, self.amount)
                elif t == 90 and self.paid60 == self.amount:
                    self.paid90 = self.transfer(1, 720000 - self.amount)
            else:
                super().clear(t, offers)

    env = {**priced.__globals__, "Pair": Schedule, "MODES": ("solo", "gate", "half36", "conditional", "interval")}
    return FunctionType(priced.__code__, env, priced.__name__)


def compare(pair, out):
    original = {(int(r["seed"]), r["mode"]): r for r in rows("pairs.tsv")
                if r["order"] == "ST" and r["mode"] in ("solo", "gate")}
    current, _ = load(HERE / "new")
    runtimes = terms(pair)
    lab = pair.quoted_lab(ROOT)
    table = []
    for seed in (*OLD, *SEEDS):
        stream = lab.build_episode_stream(lab.generate_seed_geometry(seed), lab.REGIMES[1])
        targets = {w: pair.pc.world(lab, stream, env) for w, env in pair.ENV.items()}
        audit = Collect()
        solo, gate, half, rule, interval = runtimes(seed, lab, stream, targets, "review", audit)
        source = original if seed in OLD else current
        check_arms = (solo, gate) if seed in OLD else (solo, gate, half)
        for a in check_arms:
            actual = dict(zip(pair.COLUMNS, map(str, [seed, "review", *a.fields()])))
            insist(all(source[seed, a.mode][k] == v for k, v in actual.items()), (seed, a.mode))
        for other in (rule, interval):
            insist((half.bits, half.quote, half.fees, half.lender) ==
                   (other.bits, other.quote, other.fees, other.lender), seed)
        # The PC2 transaction routine makes transfers only while both are active.
        # Check the three claimed successes against all observed bills independently.
        for a in (half, rule, interval):
            active = a.quote != "none"
            second = a.amount if a is not half and active else 360000
            cleared = a.lender == 0 and a.paid60 + a.paid90 == 720000
            closed = cleared and all(p.steps == 90 for p in a.people)
            if closed:
                insist(a.paid60 == second and a.paid90 == 720000-second, seed)
                for side, sign in (("S", 1), ("T", -1)):
                    bills = [row for row in audit.values if row[2] == side]
                    insist(len(bills) == 90, seed)
                    money = 3200000
                    for t, bill in enumerate(bills):
                        money -= 720000*int(t in (30, 60)) + 36000*int(bill[8])
                        if t == 30:
                            money -= 18000
                            insist(money >= 0, seed)
                            money -= sign*720000
                        if t == 60:
                            insist(money >= 0, seed)
                            money += sign*second
                        insist(int(bill[4]) <= money <= 3300000, (seed, t))
                        money = min(3300000, max(0, money+int(bill[5])))
                    money += sign*(720000-second)
                    insist(0 <= money <= 3300000 and money == a.people[int(sign < 0)].reserve, seed)
            table.append(dict(seed=seed, mode=a.mode, bits=a.bits, answer=a.quote,
                              advance=720000 if a.lender == 0 else 0,
                              scheduled=second if a.lender == 0 else 0,
                              paid60=a.paid60, paid90=a.paid90,
                              left=a.people[0].steps, right=a.people[1].steps,
                              left_cash=a.people[0].reserve, right_cash=a.people[1].reserve,
                              lost_lender=int(solo.people[0].steps == 90 and a.people[0].steps < 90),
                              closed=int(closed)))
    with (out / "comparison.tsv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=table[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(table)
    for panel in (OLD, SEEDS):
        for mode in ("half36", "conditional", "interval"):
            group = [r for r in table if r["seed"] in panel and r["mode"] == mode and r["answer"] != "none"]
            print(panel.start, mode, json.dumps(dict(
                charged=len(group), loans=sum(r["advance"] > 0 for r in group),
                both_completed_and_repaid=[r["seed"] for r in group if r["closed"]],
                lost_lenders=sum(r["lost_lender"] for r in group),
                outstanding=sum(r["advance"] - r["paid60"] - r["paid90"] for r in group))))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        compare(frozen(Path(work)), Path(sys.argv[1]))
