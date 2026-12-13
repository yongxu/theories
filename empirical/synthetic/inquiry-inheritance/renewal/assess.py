"""Frozen tests, computed from the ledger. No participant code or label generator."""
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"room"))
import grade
from grade import path, route, need, first, MODES, S

ARMS = ("cover","copyOld","test","copyE","mute","permuted","blind")


def check_evidence(t, arm, vocab):
    h = t["inquiry"]
    stage = t["stage"]
    floor = 304 if stage=="D" else 160
    funds = (2*min(t["start"]) - floor*S)*2//(3*S)
    bills = []
    def pay(key,amount):
        nonlocal funds
        need(funds>=amount,"allowance")
        funds -= amount
        bills.append([key,-512*amount])

    cap = [Fraction(1,4),Fraction(1,4),Fraction(1,2)]
    def reconcile(z,stop):
        need(z["stop"]==stop and cap==[Fraction(a,b) for a,b in z["ratios"]],"wealth or stopping")
    def read(part):
        z = h[part]
        need(len(z["steps"])<=12,"too many reads")
        for i,(pick,stakes,y) in enumerate(z["steps"]):
            need(0<=pick<8 and (arm!="blind" or pick==0) and y in (-1,1) and
                 max(cap)<10 and len(stakes)==3 and stakes[0]==-stakes[1]
                 and (part!="diagnose" or stakes[2]==0),"pre-read")
            if i%8==0:
                pay(part+".menu",1)
            pay(part+".read",1)
            for j,v in enumerate(stakes):
                need(type(v) is int and abs(v)<=1024,"unbounded stake")
                cap[j] *= 1+Fraction(y*v,1280)
        count = len(z["steps"])
        if max(cap)>=10:
            reconcile(z,"cross")
        elif count==12:
            reconcile(z,"limit")
        else:
            need(funds<1+int(count%8==0),"premature stop")
            reconcile(z,"budget")

    zero = [1,[[4,0]]]
    if vocab[t["received"]]==zero:
        need(h=={"empty":True},"unavailable proposal")
    else:
        read("diagnose")
        n = next((k for k in (64,48,32,24) if funds>=k+k//8+28),0) if max(cap)<10 else 0
        need(n==h.get("target",0) and bool(n)==("study" in h),"wrong study")
        if n:
            size = len(h["study"])
            need(size in range(8,n+1,8) and len(h["observed"])==size and
                 set(h["study"])<=set("01234567") and set(h["observed"])<=set("+-") and
                 (arm!="blind" or set(h["study"])=={"0"}),"invalid paid prefix")
            need(len(h["quoted"])==size,"missing study quote")
            for i,(k,v) in enumerate(zip(h["quoted"],h["observed"],strict=True)):
                if i%8==0:
                    need(max(cap)<10,"extended after acceptance")
                    pay("study",9)
                need(type(k) is int and abs(k)<=1024,"impossible quote")
                gain = Fraction(k if v=="+" else -k,1280)
                cap[0] *= 1+gain
                cap[1] *= 1-gain
            need(cap[2]==Fraction(1,2) and min(cap)>=0, "used labels to test their own fit")
            need(max(cap)>=10 or size==n, "shortened study")
            reconcile(h["atStudy"], "cross" if max(cap)>=10 else "limit")
        later = n>0 and max(cap)<10
        need(later==("confirm" in h) and later==("fit" in h) and later==("candidate" in h),"fresh evidence missing")
        if later:
            pay("search",14)
            read("confirm")
    best = ("keep","reverse","new")[cap.index(max(cap))] if max(cap)>=10 else "retire"
    need(t["proposal"]==best,"wrong crossing")
    action = ("forced" if stage=="E" and arm=="copyE" else
              "withheld" if arm=="mute" and best=="new" else best)
    need(t["action"]==action and 0<=t["letter"]<len(vocab),"improper delivery")
    if action in ("keep","forced"):
        need(t["letter"]==t["received"],"wrong copy")
    if action in ("retire","withheld"):
        need(vocab[t["letter"]]==zero,"not silent")
    if action=="reverse":
        body = vocab[t["received"]][1]
        need(vocab[t["letter"]]==[1,body+[[4,0,len(body)-1,-1024]]],"wrong reverse")
    if action=="new":
        need(vocab[t["letter"]]==json.loads(h["candidate"]),"candidate substituted")
    bills.append(["work",-48*512])
    use = t["use"]
    owed = 256 if stage=="D" else 112
    slack = min(t["start"])+sum(delta for _,delta in bills)-512*owed
    bound = 2048*slack+1024-slack%2
    need(slack>=0 and use["r"]==slack and 0<=use["c"]<=1024 and 0<=use["loss"]<=bound
         and (use["next"] is None and use["c"]==S or use["c"]<S and bound<use["next"])
         and use["replay"]<=1e-10 and use["rows"]==256
         and use["numerator"]==use["total"]*S*S,"invalid scale")
    bills.extend([["income", round(Fraction(use["numerator"],2048))],["transmit",-32*512]])
    need(t["bills"]==bills and t["stop"] is None and
         [x+sum(v for _,v in bills) for x in t["start"]]==t["end"] and
         min(t["end"])>=512*(owed-32),"out of funds")


def verify(r):
    v = r["lexicon"]
    parents = r["parents"]
    paid = [first.audit(t,s,[1248*S],v) for t,s in zip(parents,"LR",strict=True)]
    a = r["assembly"]
    if not all(paid):
        need(not r["trials"] and not a,"parent exit")
        return
    money = [p["end"][0] for p in parents]
    need(set(a)==set(("learn","product","calibrated",*first.CUTS)),"C comparisons")
    ok = {k:first.audit(t,"C",money,v) for k,t in a.items()}
    if not ok["learn"]:
        need(not r["trials"],"C exit")
        return
    c = a["learn"]
    other = a["stranger"]["heard"]
    ours = [x["letter"] for x in parents]
    need(c["heard"]==ours and not a["unaided"]["heard"] and
         a["hideL"]["heard"]==[other[0],ours[1]] and a["hideR"]["heard"]==[ours[0],other[1]],
         "withdrawal")
    active = min(c["end"])>=304*512
    need(set(r["trials"])=={f"1/{m}/{a}" for m in MODES for a in ARMS},"arm missing")
    for m in MODES:
        for k in ARMS:
            result = route(r,m,k)
            name = k if active else "repeat"
            need(result["route"]==name and not result["reserve"],"reserved for G")
            steps = result["steps"]
            if m in ("twice","after"):
                need(steps[0]==path(r,"split",k)[0],"early divergence")
            if name in ("copyE","copyOld"):
                x = path(r,m,"test" if k=="copyE" else "cover")
                need(steps[0]==x[0] and steps[1]["inquiry"]==x[1]["inquiry"] and
                     steps[1]["bills"][:-2]==x[1]["bills"][:-2] and
                     steps[1]["letter"]==steps[0]["letter"] and steps[1]["action"]=="forced",
                     "forced comparison")
            if name=="mute":
                x = path(r,m,"test")[0]
                need(steps[0]["inquiry"]==x["inquiry"] and
                     steps[0]["bills"][:-2]==x["bills"][:-2], "D effort differs")
            prev = c
            for i,s in enumerate("DEF"):
                t = steps[i]
                need(t["stage"]==s and t["start"]==prev["end"] and t["received"]==prev["letter"],
                     "unsent letter")
                if s=="F" or name in ("repeat","cover","copyOld"):
                    if not grade.audit_step(t,prev["end"],prev["letter"],s,name,1,0,v):
                        need(not active and len(steps)==i+1 and not result["tails"],"post-stop")
                        break
                else:
                    check_evidence(t,name,v)
                prev = t
            else:
                need(len(steps)==3,"missing reader")
                debt = min(prev["end"])>=96*512 and name in ("cover","test")
                need(len(result["tails"])==2*debt,"G affordability mismatch")
                for g in result["tails"]:
                    need(grade.audit_step(g,prev["end"],prev["letter"],"G",name,1,0,v),"G exit")


def mapped(r,arm):
    return dict(r,trials={f"1/{m}/{a}":route(r,m,b) for m in MODES
                for a,b in (("cover",arm),("copyE","copyOld" if arm=="cover" else "copyE"))})


def eligible(r):
    return route(r,"hold","test").get("route")=="test"


def balances(c):
    start = min(c[0]["start"])
    cost = sum(-x for t in c for k,x in t["bills"] if k!="income")
    income = sum(x for t in c for k,x in t["bills"] if k=="income")
    end = min(c[-1]["end"])
    need(start-cost+income==end,"counterfactual accounting")
    return dict(start=start/512,cost=cost/512,earned=income/512,
                end=end/512,unaided=(start-cost)/512,
                opened=start-cost<96*512<=end,
                narrowly=0<=start-cost<96*512<=end,
                replaced=end>=start)


def continue_ok(r,m,arm):
    t = route(r,m,arm)
    tails = t["tails"]
    return (len(tails)==2 and [g["action"] for g in tails]==["keep","reverse"] and
            all(first.excess(tails,i) for i in (0,1)))


def summarize(rows):
    need([r["seed"] for r in rows]==list(range(1268301,1268429)),"denominator")
    for r in rows:
        verify(r)

    def ids(fn):
        return [r["seed"] for r in rows if eligible(r) and fn(r)]

    def outcomes(arm):
        fix = ids(lambda r:grade.repaired(mapped(r,arm)))
        both = ids(lambda r:grade.twice(mapped(r,arm)))
        use = ids(lambda r:r["seed"] in both and continue_ok(r,"twice",arm))
        gained = ids(lambda r:r["seed"] in use and balances(path(r,"twice",arm))["opened"])
        strict = ids(lambda r:r["seed"] in gained and balances(path(r,"twice",arm))["narrowly"])
        all_at_once = ids(lambda r:r["seed"] in fix and r["seed"] in strict)
        return dict(fix=fix,twice=both,read_again=use,opened=gained,narrow=strict,
                    conjunction=all_at_once)

    def grouping(m,a):
        runs = [path(r,m,a) for r in rows]
        def entries(i):
            return [c[i] for c in runs if i<len(c)]
        def labels(t):
            if "inquiry" not in t or a in ("cover","copyOld"):
                return grade.read_count(t)
            h = t["inquiry"]
            return len(h.get("study",""))+sum(len(h.get(k,{}).get("steps",[]))
                                             for k in ("diagnose","confirm"))
        out = dict(done=sum(map(first.done,runs)),
                   gain=[math.fsum(first.q(c,i) for c in runs)/len(rows) for i in range(3)],
                   labels=[sum(map(labels,entries(i))) for i in (0,1)],
                   paid=[sum(map(grade.readings,entries(i))) for i in (0,1)],
                   actions=[dict(sorted(Counter(t.get("action","stop") for t in entries(i)).items()))
                            for i in (0,1,2)])
        if a in ("cover","test"):
            out["next"] = ids(lambda r:len(route(r,m,a)["tails"])==2)
            out["opened"] = ids(lambda r:balances(path(r,m,a))["opened"])
            out["narrow"] = ids(lambda r:balances(path(r,m,a))["narrowly"])
            out["unfunded"] = ids(lambda r:balances(path(r,m,a))["unaided"]<0)
            out["replaced"] = ids(lambda r:balances(path(r,m,a))["replaced"])
        return out

    table = {m+"/"+a:grouping(m,a) for m in MODES for a in ARMS}
    def gain(m,a):
        return table[m+"/"+a]["gain"][2]
    active = ids(lambda _:True)
    control, test = outcomes("cover"), outcomes("test")
    lost = [r["seed"] for r in rows if any(first.done(path(r,m,"cover")) and
            not first.done(path(r,m,"test")) for m in MODES)]
    false = {a:ids(lambda r:path(r,"erase",a)[0]["action"]!="retire") for a in ("test","cover")}
    acted = {a:ids(lambda r:first.q(path(r,"erase",a),0)<0) for a in ("test","cover")}
    silence = ids(lambda r:path(r,"hold","test")[0]["action"]=="retire")
    cases = ids(lambda r:r["seed"] in test["twice"] and
                first.q(path(r,"twice","test"))>first.q(path(r,"twice","mute"))+.05 and
                first.q(path(r,"twice","test"))>first.q(path(r,"twice","permuted"))+.05)
    verdict = dict(
        A=bool(active) and 10*len(false["test"])<=len(active) and
          len(false["test"])<len(false["cover"]) and gain("hold","test")>0,
        B=len(test["fix"])>=4 and len(test["fix"])>len(control["fix"]),
        C=bool(cases) and not lost and all(gain("twice","test")>gain("twice",k)
                                           for k in ("mute","permuted","blind")),
        D=bool(test["narrow"]),
        E=bool(test["conjunction"]))
    return dict(verdict=verdict, eligible=active, joint=ids(first.joint), lost=lost,
                control=control,test=test, detected=cases,false_on_erase=false,
                silence_on_hold=silence,actual_on_erase=acted,table=table)


if __name__=="__main__":
    rows = list(map(json.loads,Path(sys.argv[1]).read_text().splitlines()))
    print(json.dumps(summarize(rows),indent=2,allow_nan=False))
