"""Replay the four frozen ledgers as a finite menu. No data generation."""
from dataclasses import dataclass
from fractions import Fraction
import gzip
import io
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[4]
FIRST = "23146ddb4f33ec7efa6e0901bfe9c8cfe26c1ada:empirical/synthetic/inquiry-inheritance"
LAST = "6ebeb7da91056351555f263bd2c1893590f8322c:docs/design/direction-review/correction-handoff"
FOUR = (1268346, 1268361, 1268378, 1268420)
ZERO = [1, [[4, 0]]]
TEST, DUE, HALF, USE = 16384, 49152, 25088, 24576
WORK = ("held", "advance")
MODES = ("ignore", "veto", "reopen")
WHO = ("none", "left", "right")
PHASE = ("keep", "reverse")


def check(ok, why):
    if not ok:
        raise ValueError(why)


def rows(ref):
    data = subprocess.check_output(["git", "show", ref], cwd=ROOT)
    with gzip.GzipFile(fileobj=io.BytesIO(data)) as stream:
        yield from map(json.loads, stream)


def histories():
    first = rows(FIRST+"/renewal/ledger.jsonl.gz")
    feedback = rows(FIRST+"/feedback/ledger.jsonl.gz")
    base = rows(LAST+"/ledger.jsonl.gz")
    alt = rows(LAST+"/advance.jsonl.gz")
    for seed in range(1268301, 1268429):
        src = next(first)
        check(src["seed"] == seed, "shifted origin")
        for rep in range(32 if seed in FOUR else 1):
            old, held, other = next(feedback), next(base), next(alt)
            check(all((v["seed"], v["rep"]) == (seed, rep) for v in (old, held, other)),
                  "shifted future")
            if other.get("unchanged"):
                check(set(other) == {"seed", "rep", "unchanged"}, "unexplained replacement")
                other = held
            else:
                k = other["advances"][0]["index"]
                check(k == len(held["work"]) and held["work"] == other["work"][:k],
                      "different work before first advance")
            yield src, old, held, other
    check(all(next(s, None) is None for s in (first, feedback, base, alt)), "extra future")


def pay(cash, entries, floor=(0, 0)):
    """Both balances must cover the floor throughout, including the endpoint."""
    for delta in [(0, 0), *entries]:
        check(all(type(x) is int for x in delta), "fractional entry")
        cash = [x+d for x, d in zip(cash, delta, strict=True)]
        check(all(x >= f for x, f in zip(cash, floor, strict=True)), "earlier default")
    return cash


def reverse(wire):
    root = wire[1][-1].copy()
    for k in range(3, 19) if root[0] == 0 else range(1, len(root), 2):
        root[k] *= -1
    return [1, wire[1][:-1]+[root]]


def stage(cash, wire, bank, vocab, name, who="none"):
    check(bank["stage"] == name and bank["stop"] is None and cash == bank["start"],
          "wrong stage or initial balance")
    check(vocab[bank["received"]] == wire, "lost incoming letter")
    action = bank["action"]
    out = vocab[bank["letter"]]
    if name in ("F", "G"):
        check({"keep": wire, "reverse": reverse(wire), "retire": ZERO}[action] == out,
              "wrong outgoing rule")
    bills, use = bank["bills"], bank["use"]
    if name == "G":
        check(bills[:3] == [["transmit", -TEST], ["select", -TEST//2], ["work", -USE]]
              and len(bills) == 4, "wrong G charges")
    if name == "F":
        check(bills[:2] == [["select", -TEST], ["work", -USE]] and len(bills) == 3,
              "wrong selection charge")
    if name in ("D", "E"):
        check(bills[-3] == ["work", -USE] and bills[-1] == ["transmit", -TEST],
              "missing use or delivery")
    check(("personal" in bank) == (who != "none"), "unexplained private evidence")
    for kind, value in bills:
        if kind == "income":
            room = min(cash)-{"D": 131072, "E": 57344, "F": 0, "G": 0}[name]
            bound = 2048*room+1024-room % 2
            check(use["r"] == room >= 0 and use["loss"] <= bound and
                  ((use["next"] is None and use["c"] == 1024) or
                   (use["next"] is not None and use["c"] < 1024 and use["next"] > bound)),
                  "stake not matched to remaining accounts")
            check(value == round(Fraction(use["numerator"], 2048)), "income differs from use")
        cash = pay(cash, [(value, value)])
        if kind == "select" and who != "none":
            p = bank["personal"]
            check(p["payer"] == WHO.index(who)-1 and p["amount"] == TEST and
                  len(p["signs"]) == 16 and set(p["signs"]) <= {-1, 1}, "wrong payer or price")
            cash = pay(cash, [(-TEST, 0) if who == "left" else (0, -TEST)], (USE, USE))
    check(cash == bank["end"] and sum(b[0] == "income" for b in bills) == 1,
          "unmatched stage endpoint")
    return cash, out


def earlier(src):
    steps = src["trials"]["1/twice/test"]["steps"]
    start = steps[0]["start"]
    check(start == src["assembly"]["learn"]["end"], "not funded by C")
    cash = start
    wire = src["lexicon"][steps[0]["received"]]
    for name, bank in zip("DEF", steps, strict=True):
        cash, wire = stage(cash, wire, bank, src["lexicon"], name)
    return start, cash, wire, dict(steps[-1]["bills"])["income"]


def employment(prior, row, kind):
    start, cash, wire, last = prior
    hold = [TEST if min(cash) >= DUE and x >= DUE+TEST else 0 for x in cash]
    check(hold == row["held"], "retrospective registration")
    floors = [DUE+h for h in hold]
    shifts, tape, incomes = [], [], []
    while True:
        free = [x-r for x, r in zip(cash, floors, strict=True)]
        if wire == ZERO:
            stop = "empty"
        elif min(cash) >= min(start)+DUE:
            stop = "target"
        elif len(incomes) >= 128:
            stop = "time"
        elif kind == "held" and min(cash) < DUE+HALF:
            stop = "cost"
        elif (sum(incomes[-4:]) if incomes else last) <= 0:
            stop = "return"
        elif min(free) < 0 or sum(free) < 2*HALF or (kind == "held" and min(free) < HALF):
            stop = "refusal"
        else:
            stop = None
        if stop:
            break
        offset = 0
        if min(free) < HALF:
            gap = min(HALF, abs(free[0]-free[1])//2)
            offset = gap if free[0] < HALF else -gap
        job = row["work"][len(incomes)]
        income = job["income"]
        check(job["paid"] == 49 and income == round(Fraction(job["num"], 2048)),
              "work amount")
        block = [(offset-HALF, -offset-HALF), (income, income)]
        cash = pay(cash, block, floors)
        tape.extend(block)
        owed = 0
        if offset:
            j = int(offset < 0)
            returned = min(abs(offset), cash[j]-floors[j])
            owed = abs(offset)-returned
            shifts.append(dict(index=len(incomes), offset=offset, owed=owed))
            repaid = returned if j == 0 else -returned
            tape.append((-repaid, repaid))
            cash = pay(cash, [tape[-1]], floors)
        incomes.append(income)
        if owed:
            break
    check(len(incomes) == len(row["work"]) and cash == row["end"] and
          shifts == row.get("advances", []), "work endpoint, debt or timing")
    if kind == "held":
        check(stop == row["stop"], "different reason for stopping work")
    return cash, tape


def effective(t):
    u = t["use"]
    return (t["stop"] is None and u["oldSplit"] == 0 and u["newSplit"] > 0 and
            u["quality"] > u["ceiling"]+.05)


def third(vocab, gates, later):
    if not later or later[0]["action"] != "new":
        return False
    code = vocab[later[0]["letter"]][1]
    ids = [code[o[2]][1] for o in code if o[0] == 3 and code[o[2]][0] == 1]
    return ids == gates and all(map(effective, later))


@dataclass(frozen=True)
class Route:
    cash: tuple
    proposal: str
    # A payer's reading may only be used after choosing that payer.
    readings: dict
    levels: dict
    origin: tuple
    worked: bool
    reserve: str = "no"


def set_aside(row, phase, origin, levels, gates, upper):
    """Use the unspent G, then possibly reserve the right-hand fee.
    Only the evaluator compares the separately recorded H input."""
    g = row["unspent"]["tails"][phase]
    level = levels["none", ""]
    left, right = g["end"]
    if not (g["action"] == "keep" and row["held"][1] == TEST and
            left >= origin[0] and right >= origin[1]+TEST):
        return "no", level
    if phase:
        return "stop", level
    transmitted = pay([left, right-TEST], [(-TEST, -TEST)])
    later = row["parties"][1]["ignore"]["later"]
    if not (later and later[0]["start"] == transmitted and later[0]["received"] == g["letter"]):
        return "unknown", (2+int(upper) if level >= 2 else level)
    # Same task and seed, same message and *spendable* cash at H, cache reset.
    # The original G outcome of the paid route is never substituted.
    return "matched", (2+int(third(row["lexicon"], gates, later)) if level >= 2 else level)


def branch(prior, gates, row, cash, phase, reserve=None):
    start, _, wire, _ = prior
    vocab = row["lexicon"]
    free = row["unspent"]
    check([bool(m) for m in row["parties"]] == list(map(bool, row["held"])), "wrong rights")
    if min(cash) < DUE:
        check(not any(row["held"]) and not free["tails"] and not free["later"], "unfunded G")
        return Route(tuple(cash), "closed", {"none": ""}, {("none", ""): 0}, tuple(start), False)
    proposal = free["tails"][phase]["action"]
    evidence = {"none": ""}
    levels = {}
    for j, who in enumerate(WHO):
        options = {"": free} if not j else row["parties"][j-1]
        if not options:
            continue
        if j:
            # Noise is a negative control in the original study, never a real reading here.
            check(set(options) == {*MODES, "noise"}, "missing comparison")
            actual = options["ignore"]["tails"][phase]["personal"]
            check(actual["proposal"] == proposal, "observation changed before purchase")
            evidence[who] = actual["opinion"]
        for mode in MODES if j else ("",):
            trial = options[mode]
            check(len(trial["tails"]) == 2, "missing G continuation")
            g = trial["tails"][phase]
            if j:
                check(actual == g["personal"], "changed evidence at equal fee")
                if mode == "ignore" or actual["opinion"] == proposal:
                    check(g["action"] == proposal, "incorrect default")
                elif mode == "veto":
                    check(g["action"] == "retire", "incorrect veto")
            end, letter = stage(cash, wire, g, vocab, "G", who)
            restored = all(x >= y for x, y in zip(end, start, strict=True))
            level = int(g["action"] == PHASE[phase] and effective(g))
            if level and restored:
                level = 2
            if phase == 0:
                later = trial["later"]
                check(len(later) == (2 if restored else 0), "wrong authorization at H")
                if later:
                    after = pay(end, [(-TEST, -TEST)])
                    for name, step in zip("EF", later, strict=True):
                        after, letter = stage(after, letter, step, vocab, name)
                    if level == 2 and third(vocab, gates, later):
                        level = 3
            levels[who, mode] = level
    match = "no"
    if reserve is not None:
        match, levels["reserve", ""] = set_aside(row, phase, start, levels, gates, reserve == "upper")
        evidence["reserve"] = ""
    return Route(tuple(cash), proposal, evidence, levels, tuple(start), bool(row["work"]), match)


@dataclass(frozen=True)
class Case:
    seed: int
    rep: int
    phase: int
    routes: dict

    def key(self):
        return f"{self.rep}/{PHASE[self.phase]}"


def cases(reserve=None):
    for src, old, held, other in histories():
        prior = earlier(src)
        for k, row in zip(WORK, (held, other), strict=True):
            employment(prior, row, k)
        for phase in (0, 1):
            routes = {k: branch(prior, old["gates"], r, r["end"], phase, reserve)
                      for k, r in zip(WORK, (held, other), strict=True)}
            yield Case(old["seed"], old["rep"], phase, routes)
