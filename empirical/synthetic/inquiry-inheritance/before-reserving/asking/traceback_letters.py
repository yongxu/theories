"""Discovery only. Reopen a prefix of the actual, paid diagnosis at E."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE))
import study
from study import learn, Project
from after import wire, stages
from score import load, need, gpass, SITES


def older(letter):
    """One envelope, no indication which terms the sender used before."""
    for node in reversed(learn.unpack(letter)[:-1]):
        if node[0] == 4:
            return learn.pack(node)
    return None


def prefix(paths):
    trails = [paths[k]["E"]["inquiry"]["diagnose"]["steps"] for k in "CD"]
    paid = []
    for (j, _, sign), (i, _, other) in zip(*trails):
        if j != i or not sign or not other:
            break
        need(sign == other, "same row, different outcomes")
        paid.append([j, sign])
    return paid


def details(path, h):
    def outcome(entry):
        if not entry["tails"]:
            return [None, None, False]
        z = entry["tails"][0]
        return [z["use"]["quality"], dict(z["bills"])["income"], gpass(entry)]
    return dict(G=outcome(path), H=outcome(h), report=h["receipt"],
                end=h["end"], E=path["E"]["action"])


def verdict(z, what):
    g, h = z["G"], z["H"]
    if what.startswith("two"):
        return all(z[person][2] for person in what[3:])
    return z["report"] is not None and (
        all((x[1] or 0) > 0 for x in (g, h)) if what == "earn"
        else all((z[k][0] or 0) > .05 for k in what))


def only(arms, what):
    return "".join(k for k in "CD" if verdict(arms[k], what))


def opposed(arms, what):
    return {only(side, what) for side in arms} == {"C", "D"}


def replay(r, before, edit):
    p = Project(r["seed"])
    p.words = {wire(r, i): i for i in range(len(r["lexicon"]))}
    d = r["B"]["D"]
    c = wire(r, d["received"])
    offers = dict(C=c, D=wire(r, d["letter"]))
    observe = p.field.paid

    def changed(stage, mode):
        see = observe(stage, mode)

        def get(part, i, j=None):
            a = see(part, i, j)
            if stage == "E" and part == "diagnose" and i == edit and j is not None:
                need([j, a] == before[edit], "not on the shared prefix")
                return -a
            return a
        return get
    p.field.paid = changed
    paths, result = {}, {}
    try:
        for k in "CD":
            path = p.onward(d, offers[k], "split", c, r["B"]["reserve"])
            paths[k] = path
            words = [json.loads(w) for w in p.words]
            h = stages(dict(r, lexicon=words), "split", path, "read")
            result[k] = details(path, h)
        if edit is not None:
            j, sign = before[edit]
            need(prefix(paths)[:edit+1] == before[:edit]+[[j, -sign]], "edit drift")
        return result
    finally:
        p.world.deck.cache_clear()
        p.field.deck.cache_clear()


def examine(rows, extra):
    totals, kinds, seen = Counter(), defaultdict(Counter), Counter()
    lengths = Counter()
    site, flip = defaultdict(list), defaultdict(list)
    first = {}
    for r, h in zip(rows, extra, strict=True):
        seed = r["seed"]
        need(seed == h["seed"], "not the same project")
        totals["rows"] += 1
        if "B" not in r:
            continue
        b, d = r["B"], r["B"]["D"]
        c, sent = (wire(r, d[k]) for k in ("received", "letter"))
        ar = [dict((k, details(b[x][k], h[x][k]["read"])) for k in "CD") for x in SITES]
        pre, other = (prefix(b[x]) for x in SITES)
        subset = c != sent and learn.unpack(c)[-1] in learn.unpack(sent)[:-1]
        found = c != sent and older(sent) == c
        keys = dict(entry=True, same=c == sent, sub=subset, extracted=found,
                    paid=bool(pre), usable=found and bool(pre))
        for k, v in keys.items():
            totals[k] += int(v)
            kinds[d["action"]][k] += int(v)
        if c == sent:
            need(all(a["C"] == a["D"] for a in ar), "identical message replay drift")
            continue
        lengths[len(pre)] += 1
        for what in ("G", "H", "GH", "earn"):
            codes = [only(a, what) for a in ar]
            if not opposed(ar, what):
                continue
            match = bool(pre and other and pre[0][0] == other[0][0] and pre[0][1] != other[0][1])
            site[what].append([seed, codes, found, match])
            if found and match:
                first.setdefault("site"+what, dict(seed=seed, arms=ar, readings=[pre, other]))
        if not pre:
            continue
        need(ar[0] == replay(r, pre, None), "did not reproduce both unmodified paths")
        for i in range(len(pre)):
            swapped = replay(r, pre, i)
            pair = [ar[0], swapped]
            seen["edits"] += 1
            paid = all(path[k]["report"] is not None for path in pair for k in "CD")
            seen["fourLetters"] += int(paid)
            for what in ("twoG", "twoH", "twoGH"):
                if opposed(pair, what):
                    code = [only(a, what) for a in pair]
                    flip[what].append([seed, i, code, found, paid])
                    first.setdefault("edit"+what, dict(seed=seed, arms=pair, step=i,
                                                       readings=pre, found=found, paid=paid))
    return dict(rows=totals, kinds=kinds, lengths=dict(sorted(lengths.items())),
                stations={k: site[k] for k in ("G", "H", "GH", "earn")}, swaps=seen,
                edits={k: flip[k] for k in ("twoG", "twoH", "twoGH")}, first=first)


if __name__ == "__main__":
    result = examine(load(BASE/"ledger.jsonl.gz")[256:], load(BASE/"after.jsonl.gz")[256:])
    print(json.dumps(result, indent=2, allow_nan=False))
