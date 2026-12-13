"""Post hoc, integer-only replay of PC2's S/T review quotes. No learner, no imputation."""
import argparse
import csv
import hashlib
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[4] / "empirical/synthetic/shared-relearning/charges.tsv"
DIGEST = "fbfbb126f75a6cd05ba63f481c869c100d5be5383d14738aece33a3203bb990b"
SEEDS = range(1262301, 1262333)
C, INITIAL = 3_300_000, 3_200_000
REBUILD, CHECK = 720_000, 36_000


def require(test, where):
    if not test:
        raise ValueError(where)


@dataclass(frozen=True)
class Bill:
    fee: int
    need: int
    flow: int
    quoted_only: bool

    def close(self, x):
        require(self.need <= x <= C, ("gate", self, x))
        return min(C, max(0, x + self.flow))


def load():
    require(hashlib.sha256(SOURCE.read_bytes()).hexdigest() == DIGEST, "charges.tsv changed")
    panel = {s: {w: [] for w in "ST"} for s in SEEDS}
    with SOURCE.open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            if r["rule"] != "review":
                continue
            tape = panel[int(r["seed"])][r["world"]]
            t, check = int(r["t"]), int(r["review"])
            opening = t in (30, 60)  # two local rebuilds of 13 units out of 26
            require(len(tape) == t < 90 and (not tape or not tape[-1].quoted_only), r)
            require(check in (0, 1) and (not check or opening), r)
            b = Bill(REBUILD * opening + CHECK * check, int(r["need"]),
                     int(r["flow"]), r["born"] == "-")
            require(b.need > 0 and b.need + b.flow >= 0, r)
            tape.append(b)
    for pair in panel.values():
        for tape in pair.values():
            require(tape and (len(tape) == 90 or tape[-1].quoted_only), "incomplete quote")
    return panel


def solo(tape):
    cash = INITIAL
    for t, b in enumerate(tape):
        if cash < b.fee or cash - b.fee < b.need:
            return str(t)
        cash = b.close(cash - b.fee)
    return "done" if len(tape) == 90 else "unknown"


@dataclass(frozen=True)
class Result:
    status: str
    t: int
    available: int
    required: int
    cap_excess: int
    spill: int


def replay(left, right, *, before=False, trace=False):
    """Both sides actually pay. The upper bound itself permits even freer transfers."""
    x = y = INITIAL
    upper = 2 * INITIAL
    spill = 0
    if trace:
        print("t openS openT feeS feeT needS needT S_to_T gateS gateT flowS flowT endS endT")
    for t, (s, b) in enumerate(zip(left, right)):  # stop at the shorter account
        available = upper - s.fee - b.fee
        required = s.need + b.need
        # Balances at the gates. If the transfer comes first, fees must fit too.
        cs = C - s.fee if before else C
        ct = C - b.fee if before else C
        excess = max(0, s.need - cs, b.need - ct)
        if available < required or excess:
            return Result("blocked", t, available, required, excess, spill)
        # A constructive split. Project half onto the feasible integer interval.
        lo, hi = max(s.need, available - ct), min(cs, available - b.need)
        require(lo <= hi, ("empty interval", t))
        target = min(hi, max(lo, available // 2))
        transfer = x - s.fee - target  # signed, S to T
        a, d = x, y
        if not before:
            require(a >= s.fee and d >= b.fee, ("local fee", t))
            a, d = a - s.fee, d - b.fee
        a, d = a - transfer, d + transfer
        require(0 <= a <= C and 0 <= d <= C, ("transfer", t))
        if before:
            require(a >= s.fee and d >= b.fee, ("fee after transfer", t))
            a, d = a - s.fee, d - b.fee
        require(a + d == available, ("conservation", t))
        end_s, end_t = s.close(a), b.close(d)
        if trace:
            print(t, x, y, s.fee, b.fee, s.need, b.need, transfer,
                  a, d, s.flow, b.flow, end_s, end_t)
        raw = available + s.flow + b.flow
        upper = min(2 * C, raw)
        require(end_s + end_t == upper, ("bound not attained", t))
        spill += raw - upper
        x, y = end_s, end_t
    return Result("done" if t == 89 else "unknown", t, available, required, 0, spill)


def backward(rows, before):
    """Reverse the scalar screen only. No individual split is assumed here."""
    required = 0
    for s, b in reversed(rows):
        cap_s = C - s.fee if before else C
        cap_t = C - b.fee if before else C
        if required > 2 * C or s.need > cap_s or b.need > cap_t:
            return False
        required = s.fee + b.fee + max(s.need + b.need, required - s.flow - b.flow)
    return required <= 2 * INITIAL


def settled(pair):
    """Retain the published witness. No obligation to repay in replay() above."""
    s, t = pair["S"], pair["T"]
    require(len(s) == len(t) == 90, "settlement needs two complete tapes")
    x = y = INITIAL
    for i, (a, b) in enumerate(zip(s, t)):
        require(not a.quoted_only and not b.quoted_only, ("no original update", i))
        require(x >= a.fee and y >= b.fee, ("original fees", i))
        z = {30: 600_000, 60: -300_000}.get(i, 0)
        x = a.close(x - a.fee - z)
        y = b.close(y - b.fee + z)
    require(y >= 300_000 and x + 300_000 <= C, "final payment")
    return x + 300_000, y - 300_000


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trace", type=int, choices=SEEDS, metavar="SEED")
    args = parser.parse_args()
    counts = Counter()
    panel = load()
    print("seed soloS soloT post t available required gap cap_excess spill pre t pre_cap_excess")
    for seed, pair in panel.items():
        s, b = pair["S"], pair["T"]
        one, two = solo(s), solo(b)
        post = replay(s, b, trace=seed == args.trace)
        pre = replay(s, b, before=True)
        rows = list(zip(s, b))
        counts["prefixes"] += len(rows)
        for before, result in [(False, post), (True, pre)]:
            require(replay(b, s, before=before) == result, ("role order", seed))
            for stop in range(1, len(rows) + 1):
                passed = result.status != "blocked" or stop <= result.t
                require(backward(rows[:stop], before) == passed, ("reverse", seed, stop))
        print(seed, one, two, post.status, post.t, post.available, post.required,
              post.required - post.available, post.cap_excess, post.spill,
              pre.status, pre.t, pre.cap_excess)
        for side, outcome in [("S", one), ("T", two)]:
            status = "blocked" if outcome.isdigit() else outcome
            counts[f"solo_{side}_{status}"] += 1
        counts["post_" + post.status] += 1
        counts["pre_" + pre.status] += 1
        if post.status == "blocked":
            counts["total_short"] += post.available < post.required
            counts["also_cap"] += bool(post.cap_excess)
            counts["short_at_" + str(post.t)] += 1
            counts["S_alone_done_in_blocked"] += one == "done"
    print(" ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    print("1262324 settled S T", *settled(panel[1262324]))


if __name__ == "__main__":
    main()
