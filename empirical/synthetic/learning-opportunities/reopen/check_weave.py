"""Replay from the N1 reader, without importing the Q or V solver.

Uses direct threshold matrices, compares all items independently, and finds the
earliest disqualifying prefix of each proposed question with bit operations.
"""
from collections import Counter
import gzip
from itertools import combinations
import json
from pathlib import Path
import random
import sys

import numpy as np
import torch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
STORE = HERE/"woven"
sys.path.insert(0,str(ROOT/"next-learner"))
import run as earlier  # the original protocol, including C's actual decision rule
from network import read_weights, require, restore, setup, sha

PAIRS = list(combinations(range(9),2))
PAIRS.sort(key=lambda pair: pair[0]//3!=pair[1]//3)
PARAMS = np.asarray([(k,c) for k in range(-15,16,2) for c in range(-128,129)]+
                    [(k,c) for k in range(-14,15,2) for c in range(-128,129)])
Q = earlier.RAW-11
TABLE = (17*Q[:,0,None]+Q[:,1,None]*PARAMS[:,0])>=PARAMS[:,1]
PRACTICES = 16*257
METHODS = ("both","nine","new")


def num(item):
    return 23*item[0]+item[1]


def pack(values):
    return np.packbits(values,bitorder="little").tobytes()


def mask(values):
    return int.from_bytes(pack(values),"little")


def arrange(row):
    items = list(map(num,row["q"]))
    a,b,c = row["actions"]
    y,z,old = row["letters"]
    require(old==0)
    def response(option):
        # Present both possible B replies to the original code, with A's actual reply.
        repeat = lambda ix:np.asarray([ix,ix])
        return earlier.later(repeat(items[6:]),repeat([items[0],items[1+a]]),
                             repeat(y),repeat([items[3],items[4+option]]),
                             np.asarray([0,1]),repeat(row["i"]%2))
    require(int(response(b)[z])==c)
    flags = TABLE[items]
    ok = (((flags[0]^flags[1+a])==y)&((flags[3]^flags[4+b])==z)&(flags[6]==flags[7+c]))
    pick = response(1-b)[(flags[3]^flags[5-b]).astype(int)]
    alt = flags[6]^np.where(pick==1,flags[8],flags[7])
    direct = flags[6]^flags[8-c]
    order = np.flatnonzero(ok[:PRACTICES]).tolist()
    random.Random(940000000+10000*(row["seed"]-615301)+row["i"]).shuffle(order)
    yes = iter(j for j in order if alt[j])
    no = iter(j for j in order if not alt[j])
    # Avoid advancing either iterator while consuming the other.
    seq = [x for _ in order for x in (next(yes,None),next(no,None)) if x is not None]
    hold = PRACTICES+np.flatnonzero(ok[PRACTICES:])
    original = row["place"]+PRACTICES
    require(len(seq)==row["trained"] and len(hold)==row["n"] and ok[original])
    require(int(alt[original])==row["actual"] and int(direct[original])==row["direct"])
    require(int(alt[hold].sum())==row["potential"])
    return items,np.asarray(seq,dtype=int),hold,alt


def first_answer(pairs,codes,y,n):
    ones = (1<<n)-1
    for p,q in pairs:
        h = codes(p)^codes(q)^y
        if h in (0,ones):
            return [list(divmod(p,23)),list(divmod(q,23)),int(h==0)]
    return None


def extras(items):
    return sorted({23*(x//23)+y%23 for x in items for y in items}-set(items))


def fit(row,items,seq,alt):
    n = len(seq)
    wanted = alt[seq]
    encoded,full,part = row["paid"]
    require(pack(wanted).hex()==encoded,"labels")
    a,b,c = row["actions"]
    if not n or np.all(wanted==wanted[0]):
        require(not full and not part and row["bill"]==[0,0,0])
        return [int(wanted[0]) if n else None]*3
    edges = [(3,5-b),(6,8-c),(0,2-a),(0,3),(0,6)]
    for (l,r),(x,y,column) in zip(edges,full):
        require((num(x),num(y))==(items[l],items[r]))
        require(pack(TABLE[items[l],seq]^TABLE[items[r],seq]).hex()==column)
    old = {u:mask(TABLE[u,seq]) for u in items}
    tgt = mask(wanted)
    def learn(pairs):
        return first_answer(((items[l],items[r]) for l,r in pairs),old.get,tgt,n)
    two = learn(edges[:2])
    nine = two or learn(PAIRS)
    require(len(full)==(2 if two else 5))
    if nine:
        require(not part and row["bill"]==[len(full),0,0])
        return [two,nine,nine]
    new = None
    count = size = 0
    for p in extras(items):
        index = TABLE[p,seq]
        codes = mask(index)
        prefix = 0
        # Last surviving partner determines exactly how many paid observations are needed.
        for t in items:
            bits = codes^old[t]^tgt
            if bits&1:
                bits ^= (1<<n)-1
            if bits==0:
                new = [list(divmod(p,23)),list(divmod(t,23)),int(not bool(index[0]^TABLE[t,seq[0]]^wanted[0]))]
                prefix = n
                break
            prefix = max(prefix,(bits&-bits).bit_length())
        charged = pack((index^TABLE[items[0],seq])[:prefix]).hex()
        require(part[count]==[list(divmod(p,23)),prefix,charged],"additional comparison")
        count+=1
        size+=prefix
        if new:
            break
    require(count==len(part) and row["bill"]==[5,count,size])
    return [None,None,new]


def capacity(items,hold,alt,b,c):
    y = alt[hold]
    if y.all() or not y.any():
        return "free"
    columns = {}
    def col(item):
        if item not in columns:
            columns[item] = mask(TABLE[item,hold])
        return columns[item]
    sets = ([(items[3],items[5-b]),(items[6],items[8-c])],combinations(items,2),
            ((u,v) for u in extras(items) for v in items))
    for key,group in zip(METHODS,sets):
        if first_answer(group,col,mask(y),len(y)):
            return key
    return "none"


def verify(row):
    items,seq,hold,y = arrange(row)
    fitted = fit(row,items,seq,y)
    kind = capacity(items,hold,y,*row["actions"][1:])
    require(kind==row["kind"],"availability",row["seed"],row["i"])
    for method,r in zip(METHODS,fitted,strict=True):
        if isinstance(r,list):
            answer = (TABLE[num(r[0])]^TABLE[num(r[1])])==r[2]
        else:
            answer = np.full(len(y),bool(r))
        bad = hold[answer[hold]!=y[hold]]
        expected = dict(rule=r,change=int(answer[row["place"]+PRACTICES]),
                        missed=int((y[hold]&~answer[hold]).sum()),wasted=int((~y[hold]&answer[hold]).sum()),
                        first_error=int(bad[0])-PRACTICES if len(bad) else None)
        require(expected==row["reading"][method],method,row["seed"],row["i"])


def tally(rows,entry):
    n = len(rows)
    need = sum(r["kind"]!="free" for r in rows)
    extra = sum(r["trained"] for r in rows)
    require(entry["capacity"]==Counter(r["kind"] for r in rows))
    require(entry["eligible"]==n and entry["informative"]==need and entry["n"]==2048)
    require(extra==entry["repeats"] and entry["visits"]==4112*n+extra)
    for name,key in (("sites","n"),("possible","actual"),("direct","direct")):
        require(entry[name]==sum(r[key] for r in rows))
    bill = sum((36 if r["bill"][0]==5 else r["bill"][0])*r["trained"] for r in rows)
    visits = sum(r["bill"][2] for r in rows)
    require(entry["all_pairs_cost"]==bill+9*visits and entry["new_point_visits"]==visits)
    for arm,limit in zip(METHODS,(2,5,77)):
        stats = Counter()
        peak = 0
        for r in rows:
            choice = r["reading"][arm]
            val = choice["rule"]
            info = r["kind"]!="free"
            passed = val is not None and choice["first_error"] is None
            if not passed and val is not None:
                stats["wrong"]+=1
                stats["easy_error"]+=int(not info)
            if passed and info:
                stats["exact"]+=1
                stats["added"]+=int(r["kind"]==arm)
            if val is None:
                stats["undecided"]+=1
                stats["undecided_informative"]+=int(info)
            stats["changes"]+=choice["change"]
            stats["found"]+=choice["change"]*r["actual"]
            stats["asked"]+=int(isinstance(val,list))
            stats["missed"]+=choice["missed"]
            stats["wasted"]+=choice["wasted"]
            all_old,new,k = r["bill"]
            peak = max(peak,min(limit,all_old+new))
            stats["practice_probes"]+=min(limit,all_old)*r["trained"]+(k if arm=="new" else 0)
        stats["most_at_one_place"] = peak
        require(stats==Counter(entry["results"][arm]),arm,stats)
    b,w,x = (entry["results"][k] for k in METHODS)
    bits = dict(V1=w["exact"]>b["exact"],V2=x["added"]>0,V3=x["wrong"]==0 and x["exact"]>0)
    require(entry["criteria"]==bits)
    return bits


@torch.no_grad()
def main():
    setup()
    report = json.loads((STORE/"summary.json").read_text())
    require(sha(HERE/"WEAVE.zh.md")==report["plan"])
    require(all(sha(STORE/p)==v for p,v in report["files"].items()))
    for example in json.loads((STORE/"discovery.json").read_text()):
        verify(example)
    totals = Counter()
    with gzip.open(STORE/"paths.jsonl.gz") as tape:
        for seed in range(615301,615307):
            source = ROOT/"handoff/fits"/f"{seed}.npz"
            weights = read_weights(source,seed)
            require(sha(source)==json.loads(source.with_suffix(".json").read_text())["weights"])
            pool = weights["order"][-54:].tolist()
            x = torch.tensor([[*item,23] for item in earlier.RAW],dtype=torch.long)
            h = restore(weights,"teach")(x)[2].double().numpy()
            rows = []
            for i in range(2048):
                row = json.loads(next(tape))
                rng = random.Random(930000000+10000*(seed-615301)+i)
                while True:
                    sample = rng.sample(pool,9)
                    residues = earlier.RAW[sample].sum(axis=1).reshape(3,3)%23
                    if all(len(set(xs))==3 for xs in residues):
                        break
                j = rng.randrange(15)*257+rng.randrange(257)
                require(row["seed"]==seed and i==row["i"] and row["place"]==j)
                require(list(map(num,row["q"]))==sample)
                menus = np.array(sample).reshape(3,1,3)
                tie = np.array([i%2])
                a = earlier.farthest(h,menus[0],tie)
                u,v = earlier.pairs(menus[0],a),earlier.pairs(menus[1],tie)
                def marks(pair):
                    p,q = TABLE[pair,j+PRACTICES].T
                    return (p^q).astype(int)
                c = earlier.later(menus[2],u,marks(u),v,marks(v),tie)
                require(row["actions"]==[int(a[0]),int(tie[0]),int(c[0])])
                require(row["letters"]==[int(marks(pair)[0]) for pair in (u,v,earlier.pairs(menus[2],c))])
                if row["letters"][2]:
                    require("kind" not in row)
                    continue
                verify(row)
                row.pop("paid")
                rows.append(row)
            totals.update(tally(rows,report["results"][str(seed)]))
            print("verified",seed,len(rows),flush=True)
        require(not tape.read(1))
    require(dict(totals)==report["counts"])
    require(report["passed"]=={k:totals[k]>=x for k,x in zip(("V1","V2","V3"),(4,2,5))})
    print("All new questions, prices, returns, transfers and verdicts checked.")


if __name__=="__main__":
    main()
