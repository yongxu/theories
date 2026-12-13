"""Fixed accounting and endpoint rules. No fitted models or fresh data here."""
from collections import Counter
from fractions import Fraction
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"renewal"))
import assess
from assess import first,grade,need
import work

S = 1024
FOUR = (1268346,1268361,1268378,1268420)
ARMS = ("live","late","close","rest","older","price","shift")
CONTROL = ("late","close","rest","older")


def has_earned(d,gs):
    return (len(gs)==2 and [t["action"] for t in gs]==["keep","reverse"] and
            all(first.excess(gs,i) and all(x>=s for x,s in zip(t["end"],d["start"],strict=True))
                for i,t in enumerate(gs)))


def third(r,hi):
    return (len(hi)==2 and hi[0]["action"]=="new" and
            grade.axes(r,hi[0])==r["gates"] and all(first.excess(hi,i) for i in (0,1)))


def review(prev,r,arm):
    d,_,f = prev["trials"]["1/twice/test"]["steps"]
    v = r["lexicon"]
    t = r["trials"][arm]
    empty = [1,[[4,0]]] in (v[f["letter"]],v[d["letter"] if arm=="older" else f["letter"]])
    cash = f["end"][:]
    jobs = t["work"]
    goal = min(d["start"]) + work.DUE
    last = dict(f["bills"])["income"]
    for i,j in enumerate(jobs):
        need(not work.stop(arm,cash,goal,empty,last,jobs[:i]),"continued after stop")
        cost = 512*work.FEES[arm]
        need(j["paid"]*512==cost and min(cash)>=work.DUE+cost,"unpaid or wrong fee")
        need(type(j["num"]) is int and type(j["income"]) is int and
             round(Fraction(j["num"],2*S))==j["income"],"extra rounding")
        if arm in ("close","late"):
            need(j["income"]<=min(cash)-cost-work.DUE,"impossible closing payment")
        cash = [x-cost+j["income"] for x in cash]
        need(min(cash)>=work.DUE,"borrowed from G")
    need(t["stop"] and work.stop(arm,cash,goal,empty,last,jobs)==t["stop"]
         and cash==t["end"],"wrong stop")
    g = t["tails"]
    need(len(g)==(2 if min(f["end"])>=work.DUE else 0),"changed G access")
    for step in g:
        need(grade.audit_step(step,cash,f["letter"],"G","cover",1,0,v),"G")
    for branch in ("later","still"):
        pair = t[branch]
        due = bool(g) and min(g[0]["end"])>=min(d["start"])
        need(len(pair)==(2 if due else 0),"altered H eligibility")
        if due:
            h,j = pair
            need(h["stage"]=="E" and h["start"]==[x-32*512 for x in g[0]["end"]]
                 and min(h["start"])>=160*512 and h["received"]==g[0]["letter"],"G to H")
            assess.check_evidence(h,"test",v)
            need(grade.audit_step(j,h["end"],h["letter"],"F","cover",1,0,v),"H to I")
    return dict(start=min(f["end"])/512,end=min(cash)/512,jobs=len(jobs),
                net=(min(cash)-min(f["end"]))/512,opened=bool(g),
                ready=has_earned(d,g),entered=bool(t["later"]),third=third(r,t["later"]),
                steady=t["still"][0]["action"] if t["still"] else None,
                I=first.q(t["still"],1) if t["still"] else None)


def check(prev,r):
    need(prev["seed"]==r["seed"] and prev["lexicon"]==r["lexicon"][:len(prev["lexicon"])]
         and r["gates"][:2]==prev["gates"] and r["cuts"][:2]==prev["cuts"]
         and len(r["gates"])==len(set(r["gates"]))==3 and 32<=r["gates"][2]<40
         and len(r["cuts"])==3 and abs(r["cuts"][2])<=.4 and
         set(r["trials"])==set(ARMS),"wrong comparison")
    x = {a:review(prev,r,a) for a in ARMS}
    b = x["live"]["net"]>0 and all(x[a]["net"]<=0 for a in ("late","close"))
    c = x["live"]["ready"] and all(not x[a]["ready"] for a in CONTROL)
    return dict(seed=r["seed"],rep=r["rep"],B=b,C=c,E=c and x["live"]["third"],out=x)


def aggregate(rs):
    table = {}
    for a in ARMS:
        ts = [r["out"][a] for r in rs]
        yes = [t for t in ts if t["entered"]]
        table[a] = dict(jobs=sum(t["jobs"] for t in ts),worked=sum(t["jobs"]>0 for t in ts),
                        gain=sum(t["net"]>0 for t in ts),loss=sum(t["net"]<0 for t in ts),
                        total=sum(t["net"] for t in ts),
                        G=sum(t["opened"] for t in ts),ready=sum(t["ready"] for t in ts),
                        H=len(yes),third=sum(t["third"] for t in ts),
                        joint=sum(t["ready"] and t["third"] for t in ts),
                        steady=dict(sorted(Counter(t["steady"] for t in yes).items())),
                        mean_I=sum(t["I"] for t in yes)/len(yes) if yes else None)
    return dict(n=len(rs),table=table,
                B=[[r["seed"],r["rep"]] for r in rs if r["B"]],
                C=[[r["seed"],r["rep"]] for r in rs if r["C"]],
                E=[[r["seed"],r["rep"]] for r in rs if r["E"]])


def repeatable(stats):
    v = stats["table"]
    n = v["live"]["ready"]
    return n>=16 and all(n>v[a]["ready"] for a in CONTROL)


def summarize(before,rows):
    old = assess.summarize(before)
    need(old==json.loads((HERE.parent/"renewal"/"score.json").read_text()) and
         old["test"]["conjunction"]==list(FOUR),"changed past")
    ids = {r["seed"]:r for r in before}
    need([(r["seed"],r["rep"]) for r in rows]==[(s,i) for s in ids
        for i in range(32 if s in FOUR else 1)],"missing or duplicate continuation")
    checks = [check(ids[r["seed"]],r) for r in rows]
    pop = aggregate([r for r in checks if r["rep"]==0])
    by = {str(s):aggregate([r for r in checks if r["seed"]==s]) for s in FOUR}
    winners = [s for s in FOUR if repeatable(by[str(s)])]
    def any_id(k):
        return any(stats[k] for stats in by.values())
    return dict(verdict=dict(A=pop["table"]["live"]["G"]>0,B=any_id("B"),
                             C=any_id("C"),D=bool(winners),E=any_id("E")),
                repeatable=winners,population=pop,by=by)


def calculate(name):
    with gzip.open(HERE.parent/"renewal"/"ledger.jsonl.gz","rt") as f:
        before = list(map(json.loads,f))
    opener = gzip.open if str(name).endswith(".gz") else open
    with opener(name,"rt") as f:
        return summarize(before,list(map(json.loads,f)))


if __name__=="__main__":
    print(json.dumps(calculate(sys.argv[1]),indent=2,allow_nan=False))
