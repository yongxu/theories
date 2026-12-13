"""Check fees, history identities and prospective endpoints on receipts."""
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "room"))
import grade as old
from grade import need, first, path, MODES, route, S

ARMS = ("cover","copyOld","single","pair","half","plain","reuse","blocked","blind","copyE")


def purchases(entry, name):
    z = entry["inquiry"]
    ledger = []
    funds = (2*min(entry["start"]) - (304 if entry["stage"] == "D" else 160)*S)*2//(3*S)
    def pay(k,n):
        nonlocal funds
        need(funds>=n, "unaffordable purchase")
        funds -= n
        ledger.append([k,-512*n])
    def check(part):
        t = z[part]
        rows = t["steps"]
        need(len(rows)<=12,"query length")
        if "depth" in t:
            need(t["menu_only"]==(not rows and funds==1), "unread menu")
            if t["menu_only"]:
                pay(part+".menu",1)
        for i, (j,bid,y) in enumerate(rows):
            need(0<=j<8 and (name!="blind" or j==0) and math.isfinite(bid),"menu")
            if i%8==0:
                pay(part+".menu",1)
            need(funds>=1, "couldn't pay")
            if y:
                need(y in (-1,1) and bid>=1-1e-8,"bid")
                pay(part+".read",1)
            else:
                need(i==len(rows)-1 and bid<=1+1e-8 and t["stop"]=="price","refusal")
        if not rows or rows[-1][2]:
            need(t["stop"]==("limit" if len(rows)==12 else "budget") and
                 (len(rows)==12 or funds<1+int(len(rows)%8==0)), "early termination")
        need(abs(sum(t["weights"].values())-1)<1e-10,"posterior")
        return any(r[2] for r in rows)
    asked = check("diagnose")
    w = z["diagnose"]["weights"]
    reopen = name in ("reuse","blocked","blind","copyE")
    n = 0
    if asked and max(w["keep"], w["reverse"]) < .95:
        n = next((k for k in (64,48,32,24) if k+k//8+28+int(reopen)<=funds),0)
    need(n==len(z.get("study","")) and bool(n)==("confirm" in z),"search length")
    if n:
        need(set(z["study"])<=set("01234567") and len(z["observed"])==n and
             set(z["observed"])<=set("+-") and (name!="blind" or set(z["study"])=={"0"}),
             "unpaid reading")
        pay("study",n+n//8)
        pay("search",14+int(reopen))
        if check("confirm"):
            need(entry["proposal"]==z["confirm"]["pick"],"wrong delivery")
    return ledger


def verify(row):
    a = row["assembly"]
    v = row["lexicon"]
    parents = row["parents"]
    paid = [first.audit(t,s,[1248*S],v) for t,s in zip(parents,"LR",strict=True)]
    if not all(paid):
        need(not a and not row["trials"],"parent default")
        return
    money = [t["end"][0] for t in parents]
    need(set(a)==set(("learn","product","calibrated",*first.CUTS)),"withdrawal")
    ok = {k:first.audit(t,"C",money,v) for k,t in a.items()}
    if not ok["learn"]:
        need(not row["trials"],"C default")
        return
    c = a["learn"]
    other = a["stranger"]["heard"]
    ours = [t["letter"] for t in parents]
    need(c["heard"]==ours and not a["unaided"]["heard"] and
         a["hideL"]["heard"]==[other[0],ours[1]] and a["hideR"]["heard"]==[ours[0],other[1]],
         "C intervention")
    active = 2*min(c["end"])>=304*S
    need(set(row["trials"])=={f"1/{m}/{k}" for k in ARMS for m in MODES}, "denominator")
    for m in MODES:
        for name in ARMS:
            trial = route(row,m,name)
            steps = trial["steps"]
            need(not trial["tails"] and trial["reserve"]==0 and
                 trial["route"]==(name if active else "repeat"),"route")
            if m in ("after","twice"):
                need(steps[0]==path(row,"split",name)[0],"leaked future")
            if active and name in ("copyE","copyOld"):
                base = path(row,m,"reuse" if name=="copyE" else "cover")
                need(base[0]==steps[0] and base[1]["inquiry"]==steps[1]["inquiry"] and
                     base[1]["bills"][:-2]==steps[1]["bills"][:-2] and
                     steps[1]["action"]=="forced" and steps[1]["letter"]==steps[0]["letter"],
                     "copy not matched")
            prev = c
            for pos, s in enumerate("DEF"):
                t = steps[pos]
                money = prev["end"]
                need(t["received"]==prev["letter"] and t["start"]==money and t["stage"]==s,
                     "discontinuous history")
                if not active or s=="F" or name in ("cover","copyOld"):
                    if not old.audit_step(t,money,prev["letter"],s,trial["route"],1,0,v):
                        need(not active and len(steps)==pos+1,"continued after default")
                        break
                else:
                    z = purchases(t,name)
                    z.append(["work",-48*512])
                    use = t["use"]
                    reserve = 256 if s=="D" else 112
                    room = min(money)+sum(b for _,b in z)-512*reserve
                    bound = 2048*room+1024-room%2
                    need(room==use["r"] and room>=0 and 0<=use["c"]<=1024 and
                         0<=use["loss"]<=bound and (use["next"] is None and use["c"]==S or
                         use["c"]<S and bound<use["next"]),"exposure")
                    need(use["replay"]<=1e-10 and use["rows"]==256 and
                         use["numerator"]==use["total"]*S*S and 0<=t["letter"]<len(v),"replay")
                    z.extend([["income",round(Fraction(use["numerator"],2*S))],["transmit",-32*512]])
                    need(z==t["bills"] and t["stop"] is None and
                         [x+sum(d for _,d in z) for x in money]==t["end"] and
                         min(t["end"])>=512*(reserve-32),"cash")
                prev = t
            else:
                need(len(steps)==3,"extra reader")


def mapped(row, arm):
    """Reapply both frozen conjunctions, matching each active arm to its own copy."""
    return dict(row,trials={
        f"1/{m}/{a}":route(row,m,actual) for m in MODES for a,actual in
        [("cover",arm),("copyE","copyOld" if arm=="cover" else "copyE")]})


def eligible(r):
    return route(r,"hold","reuse").get("route")=="reuse"


def summarize(rows):
    import dormant
    need([r["seed"] for r in rows]==list(range(1267301,1267365)), "denominator")
    for r in rows:
        verify(r)

    def ids(test):
        return [r["seed"] for r in rows if test(r)]

    def group(m,a):
        cs = [path(r,m,a) for r in rows]
        def logs(i):
            return [c[i] for c in cs if len(c)>i]
        return dict(
            done=sum(map(first.done,cs)),
            gain=[math.fsum(first.q(c,i) for c in cs)/len(rows) for i in range(3)],
            actions=[dict(sorted(Counter(t.get("action","stopped") for t in logs(i)).items()))
                     for i in range(3)],
            labels=[sum(old.read_count(t) for t in logs(i)) for i in (0,1)],
            paid=[sum(old.readings(t) for t in logs(i)) for i in (0,1)],
            study=[sum("study" in t.get("inquiry",{}) for t in logs(i)) for i in (0,1)])
    table = {f"{m}/{a}":group(m,a) for m in MODES for a in ARMS}
    def score(m,a):
        return table[f"{m}/{a}"]["gain"][2]
    def initial(r,m,a):
        return sum(bool(t[2]) for t in path(r,m,a)[0]["inquiry"]["diagnose"]["steps"])
    buyers = {a:ids(lambda r:eligible(r) and initial(r,"hold",a)>0)
              for a in ("single","pair","half","reuse")}
    illegal = ids(lambda r:eligible(r) and any(
        old.read_count(t) for m in MODES for t in path(r,m,"single")[:2]))
    revised = {a:ids(lambda r:eligible(r) and old.repaired(mapped(r,a))) for a in ("cover","reuse")}
    twice = {a:ids(lambda r:eligible(r) and old.twice(mapped(r,a)))
             for a in ("cover","single","pair","half","plain","reuse","blocked","blind")}
    enough = ids(lambda r:eligible(r) and first.joint(r) and all(
                 first.done(path(r,m,"reuse")) for m in MODES))
    def recovered(r):
        t,b = path(r,"turn","reuse"),path(r,"turn","blocked")
        return (eligible(r) and first.joint(r) and first.done(t) and first.done(b)
                and t[0]["action"]=="part" and first.q(t,0)>first.q(b,0)+.05 and
                first.q(t,2)>first.q(b,2)+.05)
    pieces = ids(recovered)
    lost = ids(lambda r:any(first.done(path(r,m,"cover")) and
                            not first.done(path(r,m,"reuse")) for m in MODES))
    verdict = dict(
        Q1=bool(buyers["pair"]) and not illegal and score("hold","pair")>score("hold","single"),
        Q2=bool(buyers["half"]) and not illegal and score("hold","half")>score("hold","single"),
        Q3=len(revised["reuse"])>=4 and len(revised["reuse"])>len(revised["cover"]),
        Q4=bool(twice["reuse"]) and bool(enough) and not lost,
        Q5=bool(pieces) and score("turn","reuse")>max(0,score("turn","blocked")))
    return dict(verdict=verdict,eligible=ids(eligible), joint_and_paid=enough, buyers=buyers,
                single_violations=illegal, revised=revised, twice=twice, reacquired=pieces,
                lost=lost, dormant=dormant.summarize(rows),table=table)


if __name__=="__main__":
    panel = list(map(json.loads,Path(sys.argv[1]).read_text().splitlines()))
    print(json.dumps(summarize(panel),indent=2,allow_nan=False))
