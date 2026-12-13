"""Frozen ledger-only decisions. No model, generator or fitting imports."""
from collections import Counter
from itertools import product
import json
import math
from pathlib import Path
import sys

MODES = ("hold", "reverse", "split", "turn", "erase", "left", "after")
ACTIONS = ("seek", "repeat", "blind", "long", "longblind", "permuted", "old", "fixed", "copyE")
CUTS = ("hideL", "hideR", "unaided", "linear", "stranger", "permuted")
PRICE = (1,4)


def require(value, message):
    if not value:
        raise ValueError(message)


def audit(log, stage, cash, vocab, price=1):
    require(log["stage"] == stage and log["start"] == cash, "history drift")
    cost = dict(work=48, transmit=32)
    sequence = []
    if stage in "LR":
        cost.update(train=1024, fit=16, ship=32)
        sequence = ["train","fit","ship"]
    if stage == "C":
        cost.update(train=192, search=30, select=96)
        sequence = ["train","search","select"]
    if stage == "D":
        probes = log["purchases"]
        count = 0
        require(list(probes) in ([], ["first"], ["first","second"],
                ["first","find","refine"], ["first","second","find","refine"]), "bad schedule")
        for name, (setting, sign) in probes.items():
            size = len(setting)
            allowed = (12,) if name in ("first","second") else (32,64)
            require(size in allowed and len(sign) == size and set(sign) <= set("+-")
                    and set(setting) <= set("01234567"), "unpaid or malformed sample")
            count += size
            cost[name] = size*price + math.ceil(size/8)
            sequence.append(name)
            if name in ("find","refine"):
                label = "firstSearch" if name == "find" else "finalSearch"
                cost[label] = 14
                sequence.append(label)
        if count:
            count += 48
            cost["select"] = 48*price
            sequence.append("select")
            require(2*min(cash) >= (sum(cost[a] for a in sequence)+160)*1024, "overcommit")
        require(count == log["reads"], "wrong number purchased")
    if stage in "EF":
        cost["select"] = 64 if stage == "E" else 32
        sequence.append("select")
    sequence += ["work","income"]
    if stage in "CDE":
        sequence.append("transmit")
    for i, item in enumerate(sequence):
        if item != "income" and min(cash)*len(cash) < 1024*cost[item]:
            require(log["stop"] == item and len(log["bills"]) == i and
                    cash == log["end"], "unauthorized payment")
            return False
        if item == "income":
            u = log["use"]
            require(u["replay"] <= 1e-10 and -3.000001 <= u["quality"] <= 1.000001
                    and u["rows"] == (512 if stage in "LR" else 384 if stage == "C" else 256),
                    "invalid reading")
            require(0 <= log["letter"] < len(vocab), "letter")
            delta = round(u["total"]*1024/len(cash))
        else:
            delta = -1024*cost[item]//len(cash)
        require(log["bills"][i] == [item,delta], "wrong payment")
        cash = [v + delta for v in cash]
        if min(cash) < 0:
            require(log["stop"] == "income" and cash == log["end"] and len(log["bills"]) == i+1,
                    "continued after default")
            return False
    require(log["stop"] is None and len(log["bills"]) == len(sequence) and cash == log["end"],
            "incorrect termination")
    return True


def verify(row):
    a = row["assembly"]
    v = row["lexicon"]
    p = row["parents"]
    require(len(p) == 2, "parent count")
    ok = [audit(x, s, [1248*1024], v) for x,s in zip(p,"LR",strict=True)]
    end = [x["end"][0] for x in p]
    if not all(ok):
        require(not a and not row["paths"], "unpaid parent")
        return
    require(set(a) == set(("learn","product","calibrated",*CUTS)), "missing withdrawal")
    heard = [x["letter"] for x in p]
    alt = a["stranger"]["heard"]
    require(a["learn"]["heard"] == heard and a["hideL"]["heard"] == [alt[0],heard[1]]
            and a["hideR"]["heard"] == [heard[0],alt[1]] and not a["unaided"]["heard"],
            "withdrawal drift")
    usable = {k:audit(l,"C",end,v) for k,l in a.items()}
    if not usable["learn"]:
        require(not row["paths"], "unpaid common speaker")
        return
    require(set(row["paths"]) == {f"{p}/{m}/{h}" for p,m,h in product(PRICE,MODES,ACTIONS)},
            "missing path")
    for key, chain in row["paths"].items():
        price, mode, arm = key.split("/")
        prev = a["learn"]
        for i, stage in enumerate("DEF"):
            t = chain[i]
            require(t["received"] == prev["letter"], "wrong letter")
            if not audit(t, stage, prev["end"], v, int(price)):
                require(len(chain) == i+1, "post-stop observation")
                break
            prev = t
        else:
            require(len(chain) == 3, "extra or missing recipient")
        d = chain[0]
        if arm == "copyE":
            require(d == row["paths"][f"{price}/{mode}/seek"][0], "unequal D before E")
            if len(chain)>1 and "letter" in chain[1]:
                require(chain[1]["letter"] == d["letter"], "E did not copy")
        if arm == "longblind":
            require(d["reads"] == row["paths"][f"{price}/{mode}/long"][0]["reads"], "unmatched cost")
        if arm == "repeat":
            require(d["reads"] == 0 and d["action"] == "pass", "changed control")
        if arm in ("blind","longblind"):
            require(all(set(s) == {"0"} for s,_ in d["purchases"].values()), "chosen setting")
        if mode == "after":
            require(d == row["paths"][f"{price}/split/{arm}"][0], "changed prehistory")


def path(r, mode, arm="seek", price=1):
    return r["paths"].get(f"{price}/{mode}/{arm}", [])


def done(c):
    return len(c) == 3 and c[-1]["stop"] is None


def used(c, i):
    return i < len(c) and c[i]["stop"] is None


def q(c, i=2):
    return c[i]["use"]["quality"] if used(c,i) else 0.


def excess(c, i):
    if not used(c,i):
        return False
    u = c[i]["use"]
    return u["oldSplit"] == 0 and u["newSplit"] > 0 and q(c,i) > u["ceiling"]+.05


def joint(r):
    a = r["assembly"]
    if not a or a["learn"]["stop"] is not None:
        return False
    main = a["learn"]
    tokens = r["lexicon"][main["letter"]][1]
    loc = [r["lexicon"][item["letter"]][1][0] for item in r["parents"]]
    return (main["action"] == "new" and all(t in tokens for t in loc) and
            main["use"]["quality"] > .10 and all(
                a[k]["stop"] is None and main["use"]["quality"] > a[k]["use"]["quality"]+.05
                for k in CUTS))


def split(r):
    c = path(r,"split")
    return (joint(r) and excess(c,0) and excess(c,1) and c[0]["action"] == "new" and
            all(used(path(r,"split",a),0) and q(c,0) > q(path(r,"split",a),0)+.05
                for a in ("old","fixed","permuted")))


def inheritance(r):
    a,b,c,d = (path(r,m) for m in ("hold","erase","split","after"))
    return (split(r) and all(map(done,(a,b,c,d))) and a[1]["action"] == "keep"
            and (b[0]["action"] == "retire" or b[1]["action"] == "retire")
            and q(a,1)>0 and d[1]["action"] == "reverse" and excess(d,2)
            and used(path(r,"after","copyE"),1) and q(d,1)>q(path(r,"after","copyE"),1))


def summarize(rows):
    require([r["seed"] for r in rows] == list(range(1265301,1265333)), "denominator")
    for r in rows:
        verify(r)

    def ids(test):
        return [r["seed"] for r in rows if test(r)]

    def beats_given(r):
        a = r["assembly"]
        return joint(r) and all(a[k]["stop"] is None and
            a["learn"]["use"]["quality"] > a[k]["use"]["quality"] for k in ("product","calibrated"))

    def budget_change(r):
        for mode in MODES:
            lo, hi = path(r,mode), path(r,mode,price=4)
            if lo and hi and (lo[0]["reads"] != hi[0]["reads"] or lo[0]["action"] != hi[0]["action"]):
                return True
        return False

    def aggregate(mode, arm, price):
        chains = [path(r, mode, arm, price) for r in rows]
        histories = [c for c in chains if c]
        return dict(completed=sum(map(done,chains)),
                    reads=sum(c[0]["reads"] for c in histories),
                    decisions=[dict(sorted(Counter(c[i].get("action","stopped")
                               for c in histories if len(c)>i).items())) for i in range(3)],
                    gains=[math.fsum(q(c,i) for c in chains)/len(rows) for i in range(3)])

    per = {f"{p}/{m}/{h}":aggregate(m,h,p) for p,m,h in product(PRICE,MODES,ACTIONS)}
    def val(m,h="seek"):
        return per[f"1/{m}/{h}"]
    point = val("split")["gains"][2] > val("split","blind")["gains"][2]
    economical = {m:(val(m)["reads"] < val(m,"long")["reads"] and
                     val(m)["gains"][2] >= val(m,"long")["gains"][2])
                  for m in ("hold","reverse")}
    protected, lost = {}, {}
    for p,m in product(PRICE, MODES):
        key = f"{p}/{m}"
        protected[key] = ids(lambda r: done(path(r,m,"repeat",p)))
        lost[key] = ids(lambda r: done(path(r,m,"repeat",p)) and not done(path(r,m,"seek",p)))
    j, s, h = ids(joint), ids(split), ids(inheritance)
    price_effect = ids(budget_change)
    guard = {str(p):all(protected[f"{p}/{m}"] and not lost[f"{p}/{m}"] for m in MODES)
             for p in PRICE}
    verdict = dict(P1=len(j) >= 16, P2=len(s) >= 8,
                   P3=point and all(economical.values()) and bool(price_effect), P4=len(h) >= 4,
                   P5=guard["1"])
    assembly = {k:math.fsum(r["assembly"][k]["use"]["quality"] if r["assembly"] and
                r["assembly"][k]["stop"] is None else 0. for r in rows)/len(rows)
                for k in ("learn","product","calibrated",*CUTS)}
    return dict(verdict=verdict, joint=j, stronger=ids(beats_given), new_split=s, inherited=h,
                choice=point, timing=economical, price_effect=price_effect, protection=guard,
                baseline=protected, lost=lost, assembly=assembly, paths=per)


if __name__ == "__main__":
    rows = list(map(json.loads, Path(sys.argv[1]).read_text().splitlines()))
    print(json.dumps(summarize(rows), indent=2, allow_nan=False))
