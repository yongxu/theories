"""Independent integer-set reconstruction. Does not import run.py, reader.py or N1 code."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import gzip
import hashlib
from itertools import combinations
import json
from pathlib import Path
import random

import numpy as np
from effect import gain_loss

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
DATA = HERE/"recorded"
ORIGINAL = BASE/"next-learner/recorded"
PAIRS = tuple(combinations(range(9),2))
WITHIN = tuple(pair for pair in PAIRS if pair[0]//3==pair[1]//3)
CLASSES = ("constant","within","cross","two")
PRIME = (1<<(16*257))-1
EVEN = (1<<(15*257))-1


def require(ok,*msg):
    if not ok:
        raise ValueError(msg)


def positions(code):
    while code:
        lowest = code & -code
        yield lowest.bit_length()-1
        code ^= lowest


@lru_cache(maxsize=None)
def marks(item,odd):
    """Each slope contributes an initial interval of cutoffs, packed low to high."""
    x,y = item
    bits = 0
    for slope in range(15 if odd else 14,-16 if odd else -15,-2):
        last = 17*(x-11)+slope*(y-11)
        length = max(0,min(257,last+129))
        bits = (bits<<257)+((1<<length)-1)
    return bits


def question(seed,i,pool):
    r = random.Random(seed*100000+10000+i)
    while True:
        draw = r.sample(pool,9)
        q = [divmod(j,23) for j in draw]
        if all(len({sum(item)%23 for item in q[off:off+3]})==3 for off in (0,3,6)):
            break
    place = r.randrange(15)*257+r.randrange(257)
    reserved = r.randrange(2)+1
    require(reserved==1 and all(r.randrange(8)>0 for _ in range(6)),"ineligible",seed,i)
    return q,place


def revisit(q,act,letter,tie,odd):
    a,b,c = act
    aa,bb,cc = letter
    require(cc in (0,1))
    def vector(s,j):
        return [abs(x-y) for x,y in zip(q[s],q[s+1+j])]
    def respond(which,y):
        observed = [(vector(0,a),aa),(vector(3,which),y)]
        def predict(j):
            v = vector(6,j)
            def dist(example):
                return sum((x-z)**2 for x,z in zip(v,example[0]))
            return min(observed,key=dist)[1]
        p = [predict(0),predict(1)]
        return tie if p[0]==p[1] else p.index(1)
    require(respond(b,bb)==c,"old C")
    bits = tuple(marks(item,odd) for item in q)
    key = PRIME if odd else EVEN
    for j,pick,fact in zip((0,3,6),act,letter,strict=True):
        answer = bits[j]^bits[j+1+pick]
        key &= answer if fact else ~answer
    active = 0
    other_b = bits[3]^bits[5-b]
    for y in (0,1):
        if respond(1-b,y)!=c:
            active |= key & (other_b if y else ~other_b)
    direct = (bits[6]^bits[8-c]) & key
    gain,loss = gain_loss(key,cc,active,direct)
    return dict(bits=bits,key=key,P=active,D=direct,U=gain,loss=loss)


def ways(record):
    key,bits,target = record["key"],record["bits"],record["U"]
    if target==0 or target==key:
        return "constant",[list(p) for p in PAIRS if ((bits[p[0]]^bits[p[1]])&key) in (0,key)]
    choices = [[l,r] for l,r in PAIRS if ((bits[l]^bits[r])&key) in (target,key^target)]
    if not choices:
        return "two",[]
    return ("within" if any(l//3==r//3 for l,r in choices) else "cross"),choices


def decide(rule,world):
    (p,want) = rule
    key = world["key"]
    if p is None:
        return key if want else 0
    got = (world["bits"][p[0]]^world["bits"][p[1]]) & key
    return got if want else key^got


def estimate(groups,options,labels,probes):
    """Compute exact rational error rates. Enumerate the original menu in order."""
    counts = Counter()
    errors = Counter()
    for point,amount,prediction in zip(options,labels,probes,strict=True):
        counts[point]+=1
        errors[point]+=int(amount!=prediction)
    def rows():
        total = len(labels)
        good = sum(labels)
        yield [[None,0],good,total]
        yield [[None,1],total-good,total]
        for pair in groups:
            n = counts[pair]
            if not n:
                continue
            yield [[list(pair),1],errors[pair],n]
            yield [[list(pair),0],n-errors[pair],n]
    return min(rows(),key=lambda row:Fraction(row[1]+1,row[2]+2))


def lesson(row,world,tape):
    a,b,c = row["actions"]
    seed,i = row["seed"],row["i"]
    ids = list(positions(world["key"]))
    n = len(ids)
    require(n==row["trained"])
    bits = world["bits"]
    raw = tape.read(2*n)
    r = random.Random(915000000+10000*(seed-615101)+i)
    names = list(raw[0::2])
    require(names==[r.randrange(36) for _ in ids],"questions")
    targets = [int((world["U"]>>j)&1) for j in ids]
    outcomes = list(targets)
    copy = targets.copy()
    random.Random(925000000+10000*(seed-615101)+i).shuffle(copy)
    ref = row["lessons"]
    for u,(arm,options) in enumerate([("together",PAIRS),("within",WITHIN),
                                     ("backup",((3,5-b),(6,8-c)))],1):
        menu = [options[index%len(options)] for index in names]
        hist = [((bits[l]^bits[r])>>j)&1 for j,(l,r) in zip(ids,menu)]
        for ix,yes in enumerate(hist):
            outcomes[ix] |= yes<<u
        require(estimate(options,menu,targets,hist)==ref[arm],seed,i,arm)
        if u==1:
            require(estimate(options,menu,copy,hist)==ref["shuffled"],seed,i,"shuffle")
    require(estimate((),[None]*n,targets,[0]*n)==ref["none"])
    require(bytes(outcomes)==raw[1::2],"paid practice records")
    return n


def check_outcomes(row,world,place):
    a,b,c = row["actions"]
    tie = row["i"]%2
    key,y = world["key"],world["U"]
    bit = 1<<place
    require(key&bit and key.bit_count()==row["n"],"compatible")
    require(row["site"]==[int(bool(world[m]&bit)) for m in "PDU"],"original")
    require(all(world[k].bit_count()==row[k] for k in "PDU"))
    kind,pairs = ways(world)
    require(kind==row["kind"] and pairs==row["questions"],"availability")
    rul = {k:v[0] for k,v in row["lessons"].items()}
    rul.update(fixed=[[5-b,6],0],leave=[None,0],always=[None,1],
               rotation=[None,int(tie!=b)],reversed=[None,int(tie==b)])
    for name,r in rul.items():
        picks = decide(r,world)
        diff = picks^y
        expected = dict(ask=int(r[0] is not None),missed=(y&~picks).bit_count(),
                        wasted=(picks&~y).bit_count(),got=int(bool(bit&picks&y)),
                        change=int(bool(bit&picks)),first_error=next(positions(diff),None))
        require(expected==row["outcomes"][name],row["seed"],row["i"],name,"replay")
    exact = int(bool(bit&y))
    require(row["outcomes"]["two"]==dict(ask=2,missed=0,wasted=0,got=exact,change=exact))
    require(row["outcomes"]["direct"]==dict(ask=0,change=1,got=int(bool(bit&world["D"]))))


def bill(r,n,k):
    require(r==dict(visits=n,probes=k,sent=3*n+k,tests=3*n+k,postage=3*n+k,reserve=n))


def aggregate(rows,result,status):
    n = len(rows)
    require(n==result["menus"] and n==status["reopen"] and status==result["flow"])
    require(Counter(row["kind"] for row in rows)==result["classes"])
    require(sum(r["n"] for r in rows)==result["compatible"])
    for j,k in enumerate("PDU"):
        require(sum(row[k] for row in rows)==result["sums"][k])
        require(sum(row["site"][j] for row in rows)==result["original"][k])
    m = sum(row["trained"] for row in rows)
    bill(result["practice"],4112*n+m,m)
    bill(result["practice_no_probe"],4112*n+m,0)
    require(set(result["arms"])==set(rows[0]["outcomes"]))
    for arm,entry in result["arms"].items():
        def s(key):
            return sum(x["outcomes"][arm][key] for x in rows)
        bill(entry["actual_cost"],n,s("ask"))
        require(s("got")==entry["got"] and s("change")==entry["changed"])
        if arm=="direct":
            continue
        require(s("missed")==entry["missed"] and s("wasted")==entry["wasted"])
        for k in CLASSES:
            passed = sum(row["kind"]==k and not (row["outcomes"][arm]["missed"] or
                         row["outcomes"][arm]["wasted"]) for row in rows)
            require(passed==entry["exact"][k])
        require(sum(entry["exact"][k] for k in CLASSES[1:])==entry["informative"])
    a = result["arms"]
    expected = dict(Q1=result["classes"].get("cross",0)>0,Q2=a["together"]["exact"]["cross"]>0,
                    Q3=a["together"]["informative"]>max(a[v]["informative"]
                                            for v in ("within","backup","shuffled","fixed")))
    require(expected==result["criteria"])


def main():
    results = json.loads((DATA/"results.json").read_text())
    for filename,h in results["files"].items():
        require(hashlib.sha256((DATA/filename).read_bytes()).hexdigest()==h,filename)
    require(hashlib.sha256((HERE/"PLAN.zh.md").read_bytes()).hexdigest()==results["plan"])
    scores = Counter()
    held = []
    counts = Counter()
    with gzip.open(DATA/"decisions.jsonl.gz") as rows, gzip.open(DATA/"practice.bin.gz") as tape:
        for line in gzip.open(ORIGINAL/"decisions.jsonl.gz"):
            d = json.loads(line)
            s = d["seed"]
            with np.load(BASE/"fits"/f"{s}.npz",allow_pickle=False) as z:
                pool = z["order"][-54:].tolist()
            actions,letters = d["test"]["runs"]["hidden"]
            status,group = Counter(),[]
            for i in range(2048):
                if "+"*3!="".join(stage[i] for stage in d["test"]["status"]):
                    status["missing"]+=1
                elif letters[2][i]=="1":
                    status["already"]+=1
                else:
                    status["reopen"]+=1
                    row = json.loads(next(rows))
                    require(row["i"]==i and row["seed"]==s)
                    act = [int(stage[i]) for stage in actions]
                    fact = [int(stage[i]) for stage in letters]
                    require(act==row["actions"] and fact==row["letters"])
                    q,place = question(s,i,pool)
                    detail = (q,act,fact,i%2)
                    lesson(row,revisit(*detail,True),tape)
                    check_outcomes(row,revisit(*detail,False),place)
                    group.append(row)
            r = results["seeds"][str(s)]
            aggregate(group,r,status)
            print("reconstructed",s,len(group),flush=True)
            if s>615101:
                held.extend(group)
                counts.update(status)
                scores.update(r["criteria"])
        require(not tape.read(1) and not rows.read(1))
    aggregate(held,results["held"],counts)
    require(sum(counts.values())==10240 and scores==results["counts"])
    require({k:v>=4 for k,v in scores.items()}==results["passed"])
    print("Checked every paid practice record, question, decision, compatibility class and grade.")


if __name__=="__main__":
    main()
