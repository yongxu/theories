"""Counterfactual PC2 fee splits. Read frozen public bills. Never fit or run a learner."""
import argparse
import csv
import io
import json
import subprocess
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
PC2 = "empirical/synthetic/shared-relearning"
REV = "f903280a884befee120b10d7f55d5b02dc312919"
CAP, LOAN, CHECK = 3_300_000, 720_000, 36_000


def insist(ok, where):
    if not ok:
        raise ValueError(where)


def rows(name):
    raw = subprocess.check_output(["git", "show", f"{REV}:{PC2}/{name}"], cwd=ROOT)
    with io.StringIO(raw.decode("utf-8"), newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if row["rule"] == "review":
                yield row


@dataclass(frozen=True)
class Bill:
    t: int
    floor: int
    flow: int
    review: int
    delivery: bool

    def toll(self):
        return LOAN * self.delivery + CHECK * self.review


def run(bills, cash):
    for b in bills:
        cash -= b.toll()
        if cash < b.floor:
            return b.t, cash
        cash = min(CAP, max(0, cash + b.flow))
    return bills[-1].t + 1, cash


def required(bills):
    target = 0
    for b in reversed(bills):
        insist(target <= CAP, "unreachable reserve")
        target = b.toll() + max(b.floor, target - b.flow if target else 0)
    return target


@dataclass(frozen=True)
class Offer:
    seed: int
    left: int
    right: int
    demand: int
    bills: tuple

    def possible(self):
        return self.right + LOAN >= self.demand

    def minimum(self):
        if self.possible():
            return LOAN + self.bills[0].floor
        return required(self.bills)

    def limits(self):
        x = self.left - self.minimum()
        y = self.right
        if self.possible():
            y = min(y, self.right + LOAN - self.demand)
        return x, y

    def replay(self, x, y):
        # No future tape enters either participant's decision.
        a, b = self.left - x, self.right - y
        if min(a, b) < 0:
            return "fee_unaffordable"
        if b + LOAN < self.demand:
            if self.possible():
                return "start_lost"
            t, _ = run(self.bills, a)
            return "ok" if t == 90 else f"lender_stops_at_{t}"
        if a < LOAN or b + LOAN > CAP:
            return "transfer_fails"
        return "ok" if a - LOAN >= self.bills[0].floor else "lender_cannot_start"

    def record(self):
        x, y = self.limits()
        insist(min(x, y) >= 0, (self.seed, "zero fee failed"))
        for u, v in [(0, 0), (x, 0), (0, y), (x, y), (x//2, y//2)]:
            insist(self.replay(u, v) == "ok", (self.seed, u, v))
        failures = [self.replay(x+1, 0), self.replay(0, y+1)]
        insist("ok" not in failures, (self.seed, "loose bound"))
        return dict(seed=self.seed, full_advance_opens=self.possible(),
                    left=self.left, right=self.right, left_floor=self.bills[0].floor,
                    right_floor=self.demand, left_needed=self.minimum(),
                    left_limit=x, right_limit=y, next_left=failures[0], next_right=failures[1])


def panel():
    attempts, tapes = {}, {}
    for r in rows("pairs.tsv"):
        if r["order"] == "ST" and r["mode"] in ("solo", "gate"):
            key = int(r["seed"]), r["mode"]
            insist(key not in attempts, key)
            attempts[key] = r
    for r in rows("charges.tsv"):
        t = int(r["t"])
        bills = tapes.setdefault((int(r["seed"]), r["world"]), [])
        insist(t == len(bills) and int(r["need"]) > 0 and
               r["review"] in ("0", "1"), "bill format")
        bills.append(Bill(t, int(r["need"]), int(r["flow"]), int(r["review"]), t in (30, 60)))
    seeds = range(1262301, 1262333)
    insist(len(attempts) == len(tapes) == 2 * len(seeds), "panel size")
    for seed in seeds:
        gate, solo = attempts[seed, "gate"], attempts[seed, "solo"]
        a, b = tapes[seed, "S"], tapes[seed, "T"]
        before = [run(w[:30], 3_200_000) for w in (a, b)]
        insist(all(t == 30 for t, _ in before), seed)
        left, right = (u - w[30].toll() for w, (_, u) in zip((a, b), before))
        insist(min(left, right) >= 0, (seed, "old tolls"))
        flags = f"{int(left >= a[30].floor)}{int(right >= b[30].floor)}"
        insist(flags == gate["bits"] and flags in ("00", "10", "11"), seed)
        insist(gate["lender"] == ("0" if flags == "10" else "-1"), seed)
        if flags != "10":
            continue
        insist(left == right, (seed, "different pre-offer balances"))
        insist(len(a) == 90 and right + LOAN <= CAP and left >= LOAN, seed)
        insist(run(a, 3_200_000) == (90, int(solo["L_left"])) and solo["L_updates"] == "90", seed)
        # Batch 30's original tolls have already been charged.
        remaining = (Bill(30, a[30].floor, a[30].flow, 0, False), *a[31:])
        case = Offer(seed, left, right, b[30].floor, remaining)
        insist(case.possible() == (int(gate["R_updates"]) > 30)
               and int(gate["L_updates"]) > 30 and solo["R_updates"] == "30", seed)
        yield case



def evaluate(cases):
    records = [c.record() for c in cases]
    insist(len(records) == 27 and sum(c.possible() for c in cases) == 9, "original strata")
    a, b = (min(r[k] for r in records) for k in ("left_limit", "right_limit"))

    def misses(x, y):
        failure = {c.seed: c.replay(x, y) for c in cases if c.replay(x, y) != "ok"}
        insist(bool(failure) == (x > a or y > b), (x, y))
        return failure

    lo, hi = max(0, CHECK - b), min(a, CHECK)
    equal = misses(CHECK//2, CHECK//2)
    compares = {"lender": misses(CHECK, 0), "borrower": misses(0, CHECK), "half": equal}
    if lo <= hi:
        insist(not misses(lo, CHECK-lo) and not misses(hi, CHECK-hi), "price endpoints")
    insist(not misses(a, b) and misses(a+1, b) and misses(a, b+1), "panel endpoints")
    return dict(primary_passed=bool(equal and lo <= hi), price=CHECK, max_total=a+b,
                max_left=a, max_right=b, feasible_left_at_price=[lo, hi] if lo <= hi else [],
                left_binding=[r["seed"] for r in records if r["left_limit"] == a],
                right_binding=[r["seed"] for r in records if r["right_limit"] == b],
                failures=compares, cases=records)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    cases = list(panel())
    result = evaluate(cases)
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print({k: v for k, v in result.items() if k not in ("cases", "failures")})
    print("Misses", {k: len(v) for k, v in result["failures"].items()})


if __name__ == "__main__":
    main()
