"""Independently clear the current floors and score the two frozen predictions."""
import csv
import itertools
import json
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEEDS = range(1262301,1262333)
NINE = [1262303,1262304,1262309,1262314,1262319,1262322,1262323,1262326,1262327]
CAP = 3300000


def require(cond, key):
    if not cond:
        raise ValueError(key)


def load_tapes(path, fresh):
    out = defaultdict(list)
    with path.open(encoding="utf-8") as f:
        for r in csv.DictReader(f,delimiter="\t"):
            if not fresh and r["rule"] != "review":
                continue
            s,w,i = int(r["seed"]),r["side" if fresh else "world"],int(r["t"])
            tape = out[s,w]
            need,flow,review = (int(r[k]) for k in ("need","flow","review"))
            require(i==len(tape)<90 and need>0 and need+flow>=0, (s,w,i))
            require(review in (0,1) and (not review or i in (30,60)), "review time")
            born = r["birth" if fresh else "born"]
            require(born in (("0","1") if fresh else ("0","1","-")), "birth code")
            if fresh:
                require((r["gain"] != "-")==bool(review), "review record")
            tape.append((need,flow,(720000 if i in (30,60) else 0)+36000*review,
                         born, r["gain"]))
    require(set(out)==set(itertools.product(SEEDS,"ST")),"panel")
    return out


def joint(a,b):
    total = 6400000
    for i,(x,y) in enumerate(zip(a,b)):
        total -= x[2] + y[2]
        if total < x[0]+y[0] or max(x[0],y[0])>CAP:
            return i
        total = min(2*CAP, total+x[1]+y[1])
    return None


def replay(a,b):
    cash=[3200000,3200000]
    count,build=[0,0],[0,0]
    stop=[None,None]
    moves=[]
    for t,rows in enumerate(zip(a,b,strict=True)):
        for j,row in enumerate(rows):
            if stop[j] or not row[2]:
                continue
            if cash[j] < 720000:
                stop[j] = "fee"
                continue
            cash[j] -= 720000
            build[j] += 1
            if cash[j] < row[2]-720000:
                stop[j] = "check"
                continue
            cash[j] -= row[2]-720000
        if not any(stop):
            # Feasible signed transfers lie in an interval. Project zero onto it.
            low = max(rows[1][0]-cash[1],cash[0]-CAP)
            high = min(cash[0]-rows[0][0],CAP-cash[1])
            move = max(low,min(high,0)) if low<=high else 0
            if move:
                moves.append([t,move])
                cash = [cash[0]-move,cash[1]+move]
        for j,row in enumerate(rows):
            if stop[j]:
                continue
            if cash[j] < row[0]:
                stop[j]="floor"
            else:
                count[j]+=1
                cash[j]=min(CAP,cash[j]+row[1])
    people=[]
    for j,path in enumerate([a,b]):
        ops=path[:count[j]]
        people.append(dict(status=[count[j],build[j],cash[j],stop[j] or "complete"],
                           births=[i for i,r in enumerate(ops) if r[3]=="1"],
                           reviews=[[i,float(r[4])] for i,r in enumerate(ops) if r[4]!="-"]))
    net=sum(x[1] for x in moves)
    after=[cash[0]+net,cash[1]-net]
    why="unfinished" if any(stop) else "cash" if min(after)<0 else "capacity" if max(after)>CAP else "settled"
    return {"people":people,"moves":moves,"net":net,"return":why,
            "closing":after if why=="settled" else cash}


def assess(src):
    old=load_tapes(HERE.parent/"charges.tsv",False)
    new=load_tapes(src/"reference.tsv",True)
    with (src/"paid.jsonl").open(encoding="utf-8") as f:
        paid=[json.loads(l) for l in f]
    require([r["seed"] for r in paid]==list(SEEDS),"paid order")
    with (HERE.parent/"pairs.tsv").open(encoding="utf-8") as f:
        solo={int(r["seed"]):r for r in csv.DictReader(f,delimiter="\t")
              if r["rule"]=="review" and r["mode"]=="solo" and r["order"]=="ST"}
    selected,finished,settled,earlier=[],[],[],[]
    before,after={},{}
    for s,live in zip(SEEDS,paid,strict=True):
        for w in "ST":
            full=new[s,w]
            require(len(full)==90,"truncated reference")
            for i,r in enumerate(old[s,w]):
                require(r[:3]==full[i][:3] and (r[3]=="-" or full[i]==r),(s,w,i,"prefix"))
        a,b=new[s,"S"],new[s,"T"]
        result=replay(a,b)
        require(live==dict(seed=s,**result), (s,"independent replay"))
        start=joint(old[s,"S"],old[s,"T"])
        end=joint(a,b)
        if start is None and min(len(old[s,w]) for w in "ST")<90:
            selected.append(s)
        if start is not None:
            before[s]=start
        if end is not None:
            after[s]=end
        if result["return"]!="unfinished":
            require(end is None,(s,"false upper bound"))
            finished.append(s)
        if result["return"]=="settled":
            settled.append(s)
        for j,side in enumerate("LR"):
            if int(solo[s][side+"_updates"])==90 and result["people"][j]["status"][0]<90:
                earlier.append([s,"ST"[j]])
    require(selected==NINE and len(before)==22,"selection")
    return dict(P1=bool(set(NINE)&set(finished)),P2=bool(set(NINE)&set(settled)),
                nine=NINE,both_finished=finished,settled=settled,
                originally_finished_now_stopped=earlier,blocked_on_old_prefix=before,
                blocked_on_reference=after,
                unresolved=[s for s in SEEDS if s not in after and s not in finished])


if __name__=="__main__":
    print(json.dumps(assess(Path(sys.argv[1])),indent=2))
