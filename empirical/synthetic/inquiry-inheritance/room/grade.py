"""Prospective endpoint rules. No sampling or execution of participant code."""
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verdict as first

need = first.require
S = 1024
MODES = (*first.MODES, "twice")
ARMS = {1:("cover","extra","repeat","seek","full","blind","keepOnly","permuted","fixed","copyE"),
        4:("cover","repeat","seek","blind")}


def audit_step(entry, cash, previous, name, route, price, extra, vocab):
    cap = route not in ("repeat","seek","full")
    need(entry["stage"] == name and entry["start"] == cash and
         entry["received"] == previous, "not the delivered program")
    if route in ("seek","repeat"):
        return first.audit(entry,name,cash,vocab,price)
    bills, cost = [], 0
    def spend(k,n):
        nonlocal cost
        bills.append([k,-512*n])
        cost += n

    if name in "DE":
        record = entry["inquiry"]
        for label in ("diagnose","confirm"):
            if label not in record:
                continue
            t = record[label]
            need(len(t["steps"]) <= 12, "too many questions")
            for pos, (pick,offer,y) in enumerate(t["steps"]):
                need(0<=pick<8 and (route!="blind" or pick==0), "wrong setting")
                if pos%8==0:
                    spend(label+".menu",1)
                if y:
                    need(y in (-1,1) and offer>=price-1e-8, "unprofitable bid")
                    spend(label+".read",price)
                else:
                    need(pos+1==len(t["steps"]) and t["stop"]=="price"
                         and offer<=price+1e-8, "continued after declining")
            if label=="diagnose" and "study" in record:
                study = record["study"]
                n = len(study)
                need(n in (24,32,48,64) and len(record["observed"])==n and
                     route!="keepOnly" and "confirm" in record, "wrong search fee")
                need(set(study)<=set("01234567") and (route!="blind" or set(study)=={"0"}),
                     "wrong study setting")
                spend("study",n*price+n//8)
                spend("search",14)
        due = extra + (304 if name=="D" else 160)
        need(3*cost*S <= 2*max(0,2*min(cash)-due*S), "exceeded allowance")
    else:
        if name=="G":
            spend("transmit",32)
        spend("select",32 if name=="F" else 16)

    spend("work",48)
    if "use" in entry:
        u = entry["use"]
        after = dict(D=256,E=112,F=0,G=0)[name] + (extra if name!="G" else 0)
        r = min(cash) - 512*(cost+after)
        need(r == u["r"] and 0<=u["c"]<=1024 and -3.000001<=u["quality"]<=1.000001,
             "invalid exposure")
        if cap:
            bound = 2048*r + 1024 - r%2
            need(0 <= u["loss"] <= bound and (u["next"] is None and u["c"]==1024 or
                 u["c"]<1024 and bound < u["next"]), "not the largest safe choice")
        else:
            need(u["c"]==1024, "attenuated control")
        need(u["rows"]==256 and u["replay"]<=1e-10 and u["numerator"]==u["total"]*S*S,
             "inconsistent batch")
        bills.append(["income", round(Fraction(u["numerator"], 2*S))])
        if name in "DE":
            spend("transmit",32)
    for i, (k, delta) in enumerate(bills):
        if k!="income" and min(cash)<-delta:
            need(not cap and entry["stop"]==k and entry["bills"]==bills[:i] and
                 entry["end"]==cash, "payment failure")
            return False
        cash = [c+delta for c in cash]
        if min(cash)<0:
            need(not cap and entry["stop"]=="income" and entry["bills"]==bills[:i+1]
                 and entry["end"]==cash, "post-loss activation")
            return False
    need(entry["stop"] is None and "use" in entry and bills==entry["bills"] and
         entry["end"]==cash, "invalid settlement")
    return True


def route(r, m, a="cover", p=1):
    return r["trials"].get(f"{p}/{m}/{a}",dict(steps=[],tails=[]))


def path(r, m, a="cover", p=1):
    return route(r,m,a,p)["steps"]


def verify(r):
    vocab = r["lexicon"]
    parents = r["parents"]
    measured = [first.audit(t,side,[1248*S],vocab) for side,t in zip("LR",parents,strict=True)]
    assembly = r["assembly"]
    if not all(measured):
        need(not assembly and not r["trials"], "after default")
        return
    start = [t["end"][0] for t in parents]
    need(set(assembly) == set(("learn","product","calibrated",*first.CUTS)), "C control")
    used = {k:first.audit(a,"C",start,vocab) for k,a in assembly.items()}
    if not used["learn"]:
        need(not r["trials"], "after C default")
        return
    letters = [t["letter"] for t in parents]
    other = assembly["stranger"]["heard"]
    need(assembly["learn"]["heard"]==letters and
         assembly["hideL"]["heard"]==[other[0],letters[1]] and
         assembly["hideR"]["heard"]==[letters[0],other[1]], "wrong withdrawals")
    c = assembly["learn"]
    room = 2*min(c["end"])
    wanted = {f"{p}/{m}/{a}" for p in ARMS for m in MODES for a in ARMS[p]}
    need(set(r["trials"])==wanted, "incomplete controls")
    for key, result in r["trials"].items():
        price,mode,arm = key.split("/")
        p = int(price)
        method = "repeat" if room<304*S and arm!="seek" else arm
        extra = 96 if room>=400*S and arm=="extra" else 0
        need((result["reserve"],result["route"]) == (extra,method), "misallocated reserve")
        steps = result["steps"]
        if mode in ("after","twice"):
            need(steps[0]==path(r,"split",arm,p)[0], "initial exposure to future")
        if method == "copyE":
            active = path(r,mode,"cover",p)
            need(steps[0]==active[0] and steps[1]["inquiry"]==active[1]["inquiry"] and
                 steps[1]["letter"]==steps[0]["letter"], "copied after different experience")
        if method=="repeat" and arm!="repeat":
            need(steps==path(r,mode,"repeat",p),"uncommitted fallback")
        prev = c
        for idx,name in enumerate("DEF"):
            t = steps[idx]
            if not audit_step(t,prev["end"],prev["letter"],name,method,p,extra,vocab):
                need(len(steps)==idx+1 and not result["tails"], "execution after failure")
                break
            prev = t
        else:
            need(len(steps)==3, "length")
            if extra:
                need(min(prev["end"])*2>=96*S, "spent G's reserve")
            tails = result["tails"]
            affordable = method in ("cover","extra") and min(prev["end"])*2>=96*S
            need(len(tails)==2*affordable, "counterfactual check missing")
            for t in tails:
                need(audit_step(t,prev["end"],prev["letter"],"G",method,p,0,vocab),
                     "unpaid G")


def novelty(r, policy="cover"):
    c = path(r,"split",policy)
    return (first.joint(r) and first.done(c) and c[0]["action"]=="new"
            and first.excess(c,0))


def repaired(r):
    a,b,c,d,e = (path(r,m) for m in ("hold","erase","split","after","twice"))
    same = path(r,"after","copyE")
    return (novelty(r) and all(map(first.done,(a,b,c,d))) and first.excess(c,2)
            and d[1]["action"]=="reverse" and first.used(same,1) and
            first.q(d,1)>first.q(same,1) and first.excess(d,2)
            and a[1]["action"]=="keep" and first.q(a,1)>0
            and "retire" in (b[0]["action"],b[1]["action"]))


def axes(r,t):
    code = r["lexicon"][t["letter"]][1]
    return [code[o[2]][1] for o in code if o[0]==3 and code[o[2]][0]==1]


def twice(r):
    c = path(r,"twice")
    return (novelty(r) and first.done(c) and c[1]["action"]=="new" and
            first.excess(c,1) and first.excess(c,2) and axes(r,c[0])==r["gates"][:1] and
            axes(r,c[1])==r["gates"])


def more(r, arm="extra"):
    result = route(r,"split",arm)
    tails = result["tails"]
    return (novelty(r,arm) and len(tails)==2 and [g["action"] for g in tails]==["keep","reverse"]
            and all(first.excess(tails,i) for i in (0,1)))


def readings(step):
    return sum(-v for k,v in step["bills"]
               if k in ("diagnose.read","confirm.read","study","diagnose.menu","confirm.menu",
                        "search","select","first","second","firstSearch","find","refine","finalSearch"))/512


def read_count(log):
    if "reads" in log:
        return log["reads"]
    if "inquiry" in log:
        z = log["inquiry"]
        return len(z.get("study",""))+sum(bool(y) for k,h in z.items() if
                k in ("diagnose","confirm") for _,_,y in h["steps"])
    return sum(-ticks//512 for k,ticks in log["bills"] if k=="select")


def summarize(rows):
    need([r["seed"] for r in rows]==list(range(1266301,1266365)),"wrong denominator")
    for r in rows:
        verify(r)

    def ids(test):
        return [r["seed"] for r in rows if test(r)]

    def group(m,a,p=1):
        cs = [path(r,m,a,p) for r in rows]
        return dict(done=sum(map(first.done,cs)),
                    gain=[math.fsum(first.q(c,i) for c in cs)/len(rows) for i in range(3)],
                    actions=[dict(sorted(Counter(c[i].get("action","stop") for c in cs
                                  if i<len(c)).items())) for i in range(3)],
                    labels=[sum(read_count(c[i]) for c in cs if i<len(c)) for i in (0,1)],
                    paid=[sum(readings(c[i]) for c in cs if i<len(c)) for i in (0,1)])
    table = {f"{p}/{m}/{a}":group(m,a,p) for p in ARMS for m in MODES for a in ARMS[p]}
    lost, retained, saved = {},{},{}
    for p in ARMS:
        for m in MODES:
            key = f"{p}/{m}"
            def ok(r,a):
                return first.done(path(r,m,a,p))
            retained[key]=ids(lambda r:ok(r,"repeat"))
            lost[key]=ids(lambda r:ok(r,"repeat") and not ok(r,"cover"))
            saved[key]=ids(lambda r:not ok(r,"seek") and ok(r,"cover")
                           and route(r,m,"cover",p)["route"]=="cover")
    def eligible(r,minimum):
        z = r["assembly"].get("learn")
        return z is not None and z["stop"] is None and 2*min(z["end"])>=minimum*S
    def voluntary(r):
        return any(item["stop"]=="price" for m in MODES for t in path(r,m)
                   for k,item in t.get("inquiry",{}).items() if k in ("diagnose","confirm"))
    def count(c):
        return [read_count(t) for t in c[:2]]
    differing = ids(lambda r:eligible(r,304) and any(
                    count(path(r,m))!=count(path(r,m,p=4)) for m in MODES))
    choices = {m:table[f"1/{m}/cover"]["gain"][2]>table[f"1/{m}/blind"]["gain"][2]
               for m in ("split","twice")}
    guard = {str(p):all(retained[f"{p}/{m}"] and not lost[f"{p}/{m}"] for m in MODES)
             for p in ARMS}
    fix,both,nexts = ids(repaired),ids(twice),ids(lambda r:eligible(r,400) and more(r))
    verdict = dict(R1=guard["1"] and any(saved[f"1/{m}"] for m in MODES),
                   R2=len(fix)>=4, R3=bool(both), R4=all(choices.values()) and bool(ids(voluntary))
                   and bool(differing), R5=bool(nexts))
    return dict(verdict=verdict, eligible={str(n):ids(lambda r:eligible(r,n)) for n in (304,400)},
                contribution=ids(first.joint), new=ids(novelty),revised=fix,twice=both,
                voluntary=ids(voluntary),price=differing,settings=choices,more=nexts,
                opportunistic=ids(lambda r:more(r,"cover")),guard=guard,baseline=retained,
                lost=lost,saved=saved,table=table)


if __name__=="__main__":
    rows = list(map(json.loads, Path(sys.argv[1]).read_text().splitlines()))
    print(json.dumps(summarize(rows),indent=2,allow_nan=False))
