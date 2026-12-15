"""Old room histories. No selection, fitting, or generation of new starts."""
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

ROOM = Path(__file__).resolve().parents[1] / "room"
sys.path.insert(0, str(ROOM))
import grade
from verify_room import Replay, ensure, np

S = 1024
DUE = 48 * S  # one wallet, in ticks
ZERO = [1, [[4, 0]]]
ARMS = ("cover", "extra")


def recipient(tails):
    return ([t["action"] for t in tails] == ["keep", "reverse"]
            and all(grade.first.excess(tails, i) for i in (0, 1)))


def describe(row, arm):
    trial = grade.route(row, "split", arm)
    d, e, f = trial["steps"]
    g = trial["tails"]
    ensure(grade.first.done([d, e, f]), "failed before F")
    late = recipient(g)
    full = grade.more(row, arm)
    ensure(full == (grade.novelty(row, arm) and late), "changed endpoint")
    return dict(open=bool(g), joint=full, later=late, dAction=d["action"],
                size=len(d["inquiry"].get("study", "")), eAction=e["action"],
                fAction=f["action"], zero=[row["lexicon"][s["letter"]] == ZERO
                                           for s in (d, e, f)],
                sentZero=bool(g) and row["lexicon"][f["letter"]] == ZERO,
                separated=any(t["use"]["newSplit"] for t in g),
                beforeF=min(f["start"])-40*S, endF=min(f["end"]),
                gAction=[t["action"] for t in g],
                dMargin=d["use"]["quality"]-d["use"]["ceiling"],
                gMargin=[t["use"]["quality"]-t["use"]["ceiling"] for t in g])


def category(z):
    return int(z["open"]) + int(z["joint"])


def first_loss(row, z):
    if not z["size"]:
        return "no study"
    if z["dAction"] != "new":
        return "no new choice"
    if not grade.novelty(row, "extra"):
        return "D below criterion"
    if z["gAction"] != ["keep", "reverse"]:
        return "G direction"
    return "G below criterion"


def best_threshold(rows, key):
    # Include both constants, and never resolve tied balances by row order.
    def value(z):
        return category(z) if key == "jointWithOpening" else z[key]

    forced = [(r["cash"], value(r["extra"]) > value(r["cover"]))
              for r in rows if value(r["cover"]) != value(r["extra"])]
    cuts = sorted({-1, *(x for x, _ in forced)})
    return {side: min([sum(((x <= t) == below) != take for x, take in forced), t]
                      for t in cuts) for side, below in (("extraBelowOrAt", True),
                                                        ("extraAbove", False))}


def scales(raw, n=S):
    terms = np.rint(raw*S).astype(np.int64)
    mags = np.arange(n+1)[:, None] * abs(terms)[None, :] // S
    return mags * np.sign(terms)


def paid(acts, signs):
    # Integer numerators below 2**53, divided by a power of two.
    return np.rint((2*S*(acts @ signs) - (acts*acts).sum(axis=-1))/(2*S)).astype(np.int64)


def loss(acts):
    return np.rint((2*S*abs(acts) + acts*acts).sum(axis=-1)/(2*S)).astype(np.int64)


def shortest_flips(acts, y, end):
    """Same change of external signs on both arms. Return None if insufficient."""
    wins = acts*y
    ids = sorted((i for i in range(len(acts)) if wins[i] > 0),
                 key=lambda i: -int(wins[i]))
    total = end
    for k, i in enumerate(ids, 1):
        # One change shifts a wallet by an even integer, even at a half-tick tie.
        total -= 2*int(wins[i])
        if total < DUE:
            return ids[:k]
    return None


def actual(analysis, log, due):
    raw = analysis.predictions("F", "act", log["letter"])[:, 0]
    acts = scales(raw, log["use"]["c"])
    prior = min(log["start"]) - 40*S
    ensure(int(loss(acts[-1])) <= prior - due and prior == log["use"]["r"] + due,
           "F exposure")
    return prior, acts


def test_later(analysis, log, flip, available):
    """All-F-scale sweep. G chooses again at its OWN post-fee balance."""
    raw = analysis.predictions("G", "act", log["letter"])[:, 0]
    acts = scales(raw)
    needs = loss(acts)
    ensure(bool(np.all(np.diff(needs) >= 0)), "unordered exposure")
    idx = np.searchsorted(needs, available, side="right") - 1
    ensure(idx[-1] == log["use"]["c"], "G replay scale")
    _, _, m = analysis.readings("G", "act", "split", flip)
    p = acts / S
    q = np.mean(2*p*m-p*p, axis=1)
    split = np.any(acts[:, ::2] != acts[:, 1::2], axis=1)
    gap = q - log["use"]["ceiling"] - .05
    ensure(log["use"]["oldSplit"] == 0 and abs(q[idx[-1]]-log["use"]["quality"]) < 1e-10
           and np.min(abs(gap)) > 1e-12, "ambiguous boundary")
    return (idx >= 0) & split[idx] & (gap[idx] > 0)


def conflict(row, analysis):
    a, b = [grade.route(row, "split", arm) for arm in ARMS]
    pa, acts = actual(analysis, a["steps"][2], 0)
    pb, other = actual(analysis, b["steps"][2], DUE)
    _, y, mu = analysis.readings("F", "act", "split")
    ensure(bool(np.all(abs(mu) < 1)), "not full sign support")
    ends = pa + paid(acts, y)
    ensure(ends[-1] == min(a["steps"][2]["end"]) and
           pb+paid(other[-1], y) == min(b["steps"][2]["end"]), "F replay")
    ensure(b["reserve"] == 96 and pb-loss(other[-1]) >= DUE, "B lacks guarantee")
    change = shortest_flips(acts[-1], y, int(ends[-1]))
    result = dict(fScale=len(acts)-1, flips=change)
    if change:
        altered = y.copy()
        altered[change] *= -1
        ends2 = [int(start+paid(h, altered)) for start, h in
                 ((pa, acts[-1]), (pb, other[-1]))]
        ensure(0 <= ends2[0] < DUE <= ends2[1], "no conflict")
        ensure(ends2[0]+2*abs(int(acts[-1, change[-1]])) >= DUE, "not minimal")
        result["changedEnd"] = ends2
    durable = pa-loss(acts) >= DUE
    success = np.logical_and.reduce([test_later(analysis, g, bool(i), ends-DUE)
                                     for i, g in enumerate(a["tails"])])
    ensure(success[-1] and recipient(a["tails"]), "original did not pass")
    safe = np.flatnonzero(durable)
    good = np.flatnonzero(success)
    both = np.flatnonzero(success & durable)
    result.update(safeMax=int(safe[-1]) if len(safe) else None,
                  goodMin=int(good[0]), both=len(both),
                  maxWorks=bool(len(safe) and success[safe[-1]]))
    return result


def inspect(row, audit):
    grade.verify(row)
    record = dict(seed=row["seed"], cash=2*min(row["assembly"]["learn"]["end"]))
    replay = Replay(row, audit)
    for arm in ARMS:
        record[arm] = describe(row, arm)
        route = grade.route(row, "split", arm)
        for i, log in enumerate(route["steps"] + route["tails"]):
            extra = route["reserve"] if i < 3 else 0
            if i < 2:
                replay.inquiry(log, "split", route["route"], 1, extra)
            else:
                replay.review(log, "split", i == 4)
            replay.use(log, "split", route["route"], row["assembly"]["learn"]["letter"],
                       extra, i == 4)
    a, b = (record[k] for k in ARMS)
    if a["joint"] and not b["joint"]:
        record.update(firstLoss=first_loss(row, b), conflict=conflict(row, replay))
    replay.world.deck.cache_clear()
    return record


def transition(x, y):
    return "both" if x and y else "lost" if x else "added" if y else "neither"


def summarize(rows):
    out = {}
    for key in ("open", "joint", "later", "sentZero", "separated"):
        sets = {label: [] for label in ("both", "lost", "added", "neither")}
        for r in rows:
            sets[transition(r["cover"][key], r["extra"][key])].append(r["seed"])
        out[key] = {label: len(v) for label, v in sets.items()}
    loss_rows = [r for r in rows if "firstLoss" in r]
    problems = [r["conflict"] for r in loss_rows]
    rescue = [r for r in rows if r["extra"]["open"] and not r["cover"]["open"]]
    ensure(len(rescue) == 5 and len(problems) == 18, "not the original contrast")
    out["thresholds"] = {k: best_threshold(rows, k) for k in ("jointWithOpening", "later")}
    out["lostJoint"] = dict(first=Counter(r["firstLoss"] for r in loss_rows),
                             keptLater=sum(r["extra"]["later"] for r in loss_rows),
                             noMinimum=sum(r["cash"] < 485.5*S for r in loss_rows))
    out["newlyOpened"] = dict(allZero=sum(all(r["extra"]["zero"]) for r in rescue),
                               tooLate=sum(r["cover"]["beforeF"] < DUE for r in rescue))
    flips = [len(z["flips"]) for z in problems if z["flips"]]
    out["F"] = dict(changed=len(flips), range=[min(flips), max(flips)] if flips else [],
                    insufficient=sum(z["safeMax"] is None for z in problems),
                    noOverlap=sum(z["safeMax"] is not None and not z["both"] for z in problems),
                    works=sum(bool(z["both"]) for z in problems),
                    largestWorks=sum(z["maxWorks"] for z in problems))
    return out


def main():
    audit = Counter()
    with gzip.open(ROOM/"ledger.jsonl.gz", "rt", encoding="utf8") as src:
        rows = [inspect(json.loads(line), audit) for line in src]
    ensure([r["seed"] for r in rows] == list(range(1266301, 1266365)), "wrong starts")
    print(json.dumps(dict(summary=summarize(rows), checked=audit, rows=rows),
                     indent=2, ensure_ascii=False, allow_nan=False))


if __name__ == "__main__":
    main()
