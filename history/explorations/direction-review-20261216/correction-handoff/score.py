"""Endpoint rules only. No candidate generation, branch selection or new draws."""
from collections import Counter
import json
from pathlib import Path
import sys

from tempfile import TemporaryDirectory

from original import FOUR, cases, require, rows, snapshot


def effective(step):
    u = step["use"]
    return (step["stop"] is None and u["oldSplit"] == 0 and u["newSplit"] > 0
            and u["quality"] > u["ceiling"]+.05)


def third(vocab, gates, later):
    if not later or later[0]["action"] != "new":
        return False
    code = vocab[later[0]["letter"]][1]
    ids = [code[o[2]][1] for o in code if o[0] == 3 and code[o[2]][0] == 1]
    return ids == gates and all(map(effective, later))


def status(trial, start, vocab, gates):
    g = trial["tails"]
    require(len(g) in (0, 2), "missing branch")
    valid = [t["action"] == a and effective(t)
             for t, a in zip(g, ("keep", "reverse"))]
    restored = [all(x >= d for x, d in zip(t["end"], start, strict=True)) for t in g]
    usable = len(valid) == 2 and all(valid)
    ready = usable and all(restored)
    new = third(vocab, gates, trial["later"])
    return dict(valid=valid, usable=usable, ready=ready, H=bool(trial["later"]),
                discovered=new, complete=ready and new,
                still=trial["still"][0]["action"] if trial["still"] else None)


def rights(cash, price=16):
    return [min(cash) >= 48*1024 and x >= (48+price)*1024 for x in cash]


def extract(prior, old, now):
    key = [old["seed"], old["rep"]]
    require(key == [now["seed"], now["rep"]], "unmatched future")
    d, _, f = prior["trials"]["1/twice/test"]["steps"]
    before = f["end"]
    initial = rights(before)
    require(now["held"] == [16384*int(r) for r in initial], "wrong registration")
    result = {}
    for name in ("rest", "live", "held"):
        new = name == "held"
        account = now if new else old["trials"][name]
        trial = account["unspent"] if new else account
        word = (now if new else old)["lexicon"]
        r = status(trial, d["start"], word, old["gates"])
        r.update(rights=rights(account["end"]), separate=rights(account["end"], 48),
                 end=account["end"], jobs=len(account["work"]), stop=account["stop"])
        result[name] = r
    require(all(bool(r["valid"]) == (min(before) >= 49152) for r in result.values()),
            "changed G eligibility")
    parties = []
    for who, tries in enumerate(now["parties"]):
        require(bool(tries) == initial[who], "missing or extra voter")
        require(not tries or set(tries) == {"ignore", "veto", "reopen", "noise"}, "missing mode")
        table = {}
        for mode, trial in tries.items():
            r = status(trial, d["start"], now["lexicon"], old["gates"])
            r["dissent"] = [t["personal"]["proposal"] != t["personal"]["opinion"]
                            for t in trial["tails"]]
            table[mode] = r
        parties.append(table)
    return dict(key=key, before=before, initial=initial, arms=result, parties=parties)


def differences(records, a, b, q):
    def changed(x, y):
        return [r["key"] for r in records if r["arms"][x][q] and not r["arms"][y][q]]
    return dict(gained=changed(b, a), lost=changed(a, b))


def options(row, goals):
    """Actions attaining each individually attainable goal and retaining each old right."""
    a = row["arms"]
    wanted = [q for q in goals if a["rest"][q] or a["live"][q]]
    return {k for k in ("rest", "live")
            if all(a[k][q] for q in wanted)
            and all(not b or ok for b, ok in zip(row["initial"], a[k]["rights"], strict=True))}


def conflict(records):
    pairs = [options(r, ("usable", "complete")) for r in records]
    selected = {k: [r["key"] for r, a in zip(records, pairs, strict=True) if v == a]
            for k, v in (("rest", {"rest"}), ("live", {"live"}), ("neither", set()))}

    fixed = {k: sum(k in a for a in pairs) for k in ("rest", "live")}
    known, shared = sum(map(bool, pairs)), 0
    splits = []
    for seed in sorted({r["key"][0] for r in records}):
        same = [(r["key"], a) for r, a in zip(records, pairs, strict=True) if r["key"][0] == seed]
        forced = {k: [key for key, a in same if a == {k}] for k in fixed}
        shared += max(sum(k in a for _, a in same) for k in fixed)
        if all(forced.values()):
            splits.append([forced["rest"][0], forced["live"][0]])
    return dict(**selected, fixed=fixed, byOrigin=shared, hindsight=known, splits=splits)


def summarize(records):
    counts, moves = {}, {}
    for name in ("rest", "live", "held"):
        a = [r["arms"][name] for r in records]
        counts[name] = dict(
            G=sum(bool(t["valid"]) for t in a),
            worked=sum(t["jobs"] > 0 for t in a),
            refused=sum(t["stop"] == "refusal" for t in a),
            rights=sum(sum(t["rights"]) for t in a),
            separate=sum(sum(t["separate"]) for t in a),
            lost=[[*r["key"], i] for r, t in zip(records, a, strict=True)
                  for i in (0, 1) if r["initial"][i] and not t["rights"][i]],
            still=dict(Counter(t["still"] for t in a if t["H"])),
            **{q: sum(t[q] for t in a) for q in ("usable", "ready", "H", "discovered", "complete")})
    for name, base in (("live", "rest"), ("held", "live"), ("held", "rest")):
        moves[name+"-"+base] = {q: differences(records, base, name, q)
                                for q in ("usable", "complete")}
    people = [([*r["key"], who], p, r["arms"]["held"])
              for r in records for who, p in enumerate(r["parties"]) if p]
    review = {}
    for method in ("ignore", "veto", "reopen", "noise"):
        compare = {}
        for phase in (0, 1):
            def changes(x, y):
                return [k for k, p, _ in people if p[x]["valid"][phase] and not p[y]["valid"][phase]]
            compare[("same", "flip")[phase]] = dict(
                gained=changes(method, "ignore"), lost=changes("ignore", method),
                valid=sum(p[method]["valid"][phase] for _, p, _ in people),
                dissent=sum(p[method]["dissent"][phase] for _, p, _ in people))
        review[method] = dict(
            **compare,
            **{q: sum(p[method][q] for _, p, _ in people)
               for q in ("usable", "ready", "H", "discovered", "complete")},
            still=dict(Counter(p[method]["still"] for _, p, _ in people if p[method]["H"])),
            **{q+"Lost": [k for k, p, _ in people if p["ignore"][q] and not p[method][q]]
               for q in ("usable", "complete")},
            **{q+"Gained": [k for k, p, _ in people if not p["ignore"][q] and p[method][q]]
               for q in ("usable", "complete")})
    paid = {q: dict(lost=[k for k, p, u in people if u[q] and not p["ignore"][q]],
                    gained=[k for k, p, u in people if not u[q] and p["ignore"][q]])
            for q in ("usable", "complete")}
    decisive = [k for k, p, _ in people if p["reopen"]["complete"] and
                not p["ignore"]["complete"] and not p["noise"]["complete"]
                and any(p["reopen"]["dissent"])]
    # A change in the flip branch alone never causes discovery in the other branch.
    renewal = {k: [] for k in ("opens", "changes", "already", "noiseAlso", "restAlso")}
    for row in records:
        for who, p in enumerate(row["parties"]):
            key = [*row["key"], who]
            if key in decisive:
                before = p["ignore"]
                kind = "already" if before["discovered"] else "changes" if before["H"] else "opens"
                renewal[kind].append(key)
                if p["noise"]["discovered"]:
                    renewal["noiseAlso"].append(key)
                if row["arms"]["rest"]["complete"]:
                    renewal["restAlso"].append(key)
    return dict(renewal=renewal, n=len(records), people=len(people), arms=counts, moves=moves,
                binary=conflict(records), paid=paid, review=review, decisive=decisive)


def net(r):
    return sum(len(r[k]["gained"])-len(r[k]["lost"]) for k in ("same", "flip"))


def results(records):
    first = summarize([r for r in records if r["key"][1] == 0])
    by = {str(s): summarize([r for r in records if r["key"][0] == s]) for s in FOUR}
    a, r = first["arms"], first["review"]
    verdict = dict(
        A=bool(a["live"]["lost"]) and all(
            x["arms"]["held"]["G"] == x["arms"]["rest"]["G"]
            and not x["arms"]["held"]["lost"] for x in [first, *by.values()]),
        B=any(t["moves"]["held-rest"]["complete"]["gained"] for t in by.values()),
        C=net(r["reopen"]) > max(0, net(r["noise"])),
        D=any(t["decisive"] for t in by.values()))
    return dict(verdict=verdict, first=first, repeated=by)


def read(path):
    with TemporaryDirectory() as tmp:
        return [extract(src, old, new)
                for (src, old), new in zip(cases(snapshot(tmp)), rows(path), strict=True)]


if __name__ == "__main__":
    print(json.dumps(results(read(Path(sys.argv[1]))), indent=2, allow_nan=False))
