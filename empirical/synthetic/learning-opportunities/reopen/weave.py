"""Public questions from paid practices. Only the referee enumerates the held settings."""
import argparse
from collections import Counter
from itertools import product
import gzip
import json
from pathlib import Path
import random
import sys

import numpy as np
import torch

from audit import BASE, DATA, HERE, PAIRS, marks, positions, question, require, revisit
from invent import choose, recombinations
sys.path.insert(0,str(BASE/"inward"))
from network import questions, read_weights, restore, setup, sha

SPEC = "40ca4b3cf1b4f99cf82c92bf5b35d67352e2682e6927400f82ca5d34713a90ad"
FITS = BASE/"handoff/fits"
SEEDS = range(615301,615307)
LEVELS = ("both","nine","new")


@torch.no_grad()
def network(seed):
    p = FITS/f"{seed}.npz"
    require(sha(p)==json.loads(p.with_suffix(".json").read_text())["weights"])
    b = read_weights(p,seed)
    _,_,h = restore(b,"teach")(questions()[0])
    return b["order"][-54:].tolist(),h.double().numpy()


def closest(q,act,letters,tie):
    a,b = act
    def diff(j,p):
        return [abs(x-y) for x,y in zip(q[j],q[p])]
    u,v = diff(0,1+a),diff(3,4+b)
    def predict(j):
        z = diff(6,j)
        dist = lambda w:sum((x-y)**2 for x,y in zip(z,w))
        return letters[int(dist(v)<dist(u))]
    p0,p1 = predict(7),predict(8)
    return tie if p0==p1 else p1


def record(pool,h,seed,i):
    rng = random.Random(930000000+10000*(seed-615301)+i)
    while True:
        raw = rng.sample(pool,9)
        q = list(map(lambda x:divmod(x,23),raw))
        if all(len({sum(t)%23 for t in q[start:start+3]})==3 for start in (0,3,6)):
            break
    k,m = 2*rng.randrange(15)-14,rng.randrange(-128,129)
    def bit(item):
        return 17*(item[0]-11)+k*(item[1]-11)>=m
    values = list(map(bit,q))
    tie = i%2
    d,e = ((h[raw[1:3]]-h[raw[0]])**2).sum(axis=1)
    a = tie if d==e else int(e>d)
    b = tie
    texts = [int(values[0]^values[1+a]),int(values[3]^values[4+b])]
    c = closest(q,(a,b),texts,tie)
    texts.append(int(values[6]^values[7+c]))
    return q,[a,b,c],texts,((k+14)//2)*257+m+128


def ordered(values,seed,i):
    ix = list(positions(values["key"]))
    random.Random(940000000+10000*(seed-615301)+i).shuffle(ix)
    columns = [[k for k in ix if (values["U"]>>k)&1==v] for v in (1,0)]
    return [col[j] for j in range(max(map(len,columns))) for col in columns if j<len(col)]


def access(values,seq):
    """An index in seq is private to the referee. The caller receives only requested bits."""
    def gather(bits):
        packed = np.frombuffer(bits.to_bytes(514,"little"),dtype=np.uint8)
        return np.unpackbits(packed,bitorder="little")[seq].astype(bool)
    labels = gather(values["U"])
    full, partial = [], []
    def ask_all(x,y):
        reply = gather(marks(x,True)^marks(y,True))
        full.append([x,y,np.packbits(reply,bitorder="little").tobytes().hex()])
        return reply
    def ask_one(x,y,j):
        result = bool(((marks(x,True)^marks(y,True))>>seq[j])&1)
        if j==0:
            partial.append([x,y,[]])
        require(partial[-1][:2]==[x,y] and len(partial[-1][2])==j)
        partial[-1][2].append(result)
        return result
    return labels,full,partial,ask_all,ask_one


def predict(rule,w,odd=False):
    if rule is None or rule==0:
        return 0
    if rule==1:
        return w["key"]
    x,y,when = rule
    observation = (marks(x,odd)^marks(y,odd)) & w["key"]
    return observation if when else observation^w["key"]


def bounds(q,act,w):
    if w["U"] in (0,w["key"]):
        return "free"
    def solves(p,r):
        return ((marks(p,False)^marks(r,False))&w["key"]) in (w["U"],w["U"]^w["key"])
    if solves(q[3],q[5-act[1]]) or solves(q[6],q[8-act[2]]):
        return "both"
    if any(solves(q[i],q[j]) for i,j in PAIRS):
        return "nine"
    if any(solves(p,r) for p,r in product(recombinations(q),q)):
        return "new"
    return "none"


def exercise(seed,i,q,act,texts,place):
    earlier = revisit(q,act,texts,i%2,True)
    seq = ordered(earlier,seed,i)
    y,full,partial,ask_all,ask_one = access(earlier,seq)
    rules = choose(q,act,texts,y,ask_all,ask_one)
    require(all(rule is None or predict(rule,earlier,True)==earlier["U"] for rule in rules),
            "unsupported rule")
    # No compatible test site is used in either the charges or the choice of rules.
    w = revisit(q,act,texts,i%2,False)
    require(w["key"]&(1<<place))
    kind = bounds(q,act,w)
    result = {}
    for level,r in zip(LEVELS,rules,strict=True):
        output = predict(r,w)
        errors = output ^ w["U"]
        result[level] = dict(rule=r,change=int((output>>place)&1),
                             missed=(w["U"]&~output).bit_count(),wasted=(output&~w["U"]).bit_count(),
                             first_error=next(positions(errors),None))
    extra = sum(len(seq1) for _,_,seq1 in partial)
    # At each place, an independently allocated message is needed per extra question.
    peak = len(full)+len(partial)
    require(peak<=77 and len(full) in (0,2,5))
    packed = [[x,len(ob),np.packbits(ob,bitorder="little").tobytes().hex()]
              for x,_,ob in partial]
    history = [np.packbits(y,bitorder="little").tobytes().hex(),full,packed]
    return dict(kind=kind,n=w["key"].bit_count(),trained=len(seq),potential=w["U"].bit_count(),
                actual=(w["U"]>>place)&1,direct=(w["D"]>>place)&1,reading=result,
                bill=[len(full),len(partial),extra],paid=history)


def summarize(records):
    eligible = [r for r in records if "kind" in r]
    info = [r for r in eligible if r["kind"]!="free"]
    counts = Counter(r["kind"] for r in eligible)
    reports = {}
    for j,level in enumerate(LEVELS):
        z = Counter()
        for d in eligible:
            rl = d["reading"][level]
            known = rl["rule"] is not None
            good = known and rl["first_error"] is None
            if d["kind"]!="free":
                z["exact"]+=int(good)
                z["added"]+=int(good and d["kind"]==level)
                z["undecided_informative"]+=int(not known)
            else:
                z["easy_error"]+=int(known and not good)
            z["wrong"]+=int(known and not good)
            z["undecided"]+=int(not known)
            z["changes"]+=rl["change"]
            z["found"]+=rl["change"]*d["actual"]
            z["asked"]+=int(isinstance(rl["rule"],list))
            z["missed"]+=rl["missed"]
            z["wasted"]+=rl["wasted"]
            n,m,k = d["bill"]
            probes = min(n,2 if j==0 else 5)
            z["practice_probes"]+=probes*d["trained"]+(k if j==2 else 0)
            z["most_at_one_place"]=max(z["most_at_one_place"],probes+(m if j==2 else 0))
        reports[level] = dict(z)
    encounters = len(eligible)*4112
    repeat = sum(r["trained"] for r in eligible)
    # Counterfactual cost of buying all 36 original comparisons wherever the second
    # round starts, then the nine pairs at each actually visited new-point/site.
    packed = sum(36*r["trained"] for r in eligible if r["bill"][0]==5)
    base = sum(2*r["trained"] for r in eligible if r["bill"][0]==2)
    extra = sum(r["bill"][2] for r in eligible)
    flags = dict(V1=reports["nine"]["exact"]>reports["both"]["exact"],
                 V2=reports["new"]["added"]>0,
                 V3=reports["new"]["wrong"]==0 and reports["new"]["exact"]>0)
    return dict(n=len(records),eligible=len(eligible),informative=len(info),capacity=dict(counts),
                repeats=repeat,visits=encounters+repeat,all_pairs_cost=packed+base+9*extra,
                new_point_visits=extra,sites=sum(r["n"] for r in eligible),
                direct=sum(r["direct"] for r in eligible),possible=sum(r["actual"] for r in eligible),
                results=reports,criteria=flags)


def discovery():
    samples = []
    for line in gzip.open(DATA/"decisions.jsonl.gz"):
        r = json.loads(line)
        s,i = r["seed"],r["i"]
        if (s,i) not in ((615101,217),(615104,882)):
            continue
        with np.load(BASE/"fits"/f"{s}.npz") as z:
            q,p = question(s,i,z["order"][-54:].tolist())
        act,letters = r["actions"],r["letters"]
        samples.append(dict(seed=s,i=i,q=q,actions=act,letters=letters,place=p,
                            **exercise(s,i,q,act,letters,p)))
    return samples


def line(x):
    return (json.dumps(x,sort_keys=True,allow_nan=False,separators=(",",":"))+"\n").encode()


def run(dest):
    setup()
    require(sha(HERE/"WEAVE.zh.md")==SPEC)
    dest.mkdir(parents=True,exist_ok=False)
    (dest/"discovery.json").write_bytes(line(discovery()))
    reports = {}
    with gzip.GzipFile(dest/"paths.jsonl.gz","wb",mtime=0) as g:
        for seed in SEEDS:
            pool,h = network(seed)
            records = []
            for i in range(2048):
                q,act,letters,place = record(pool,h,seed,i)
                r = dict(seed=seed,i=i,q=q,actions=act,letters=letters,place=place)
                if not letters[2]:
                    r.update(exercise(seed,i,q,act,letters,place))
                g.write(line(r))
                r.pop("paid",None)
                records.append(r)
            reports[seed] = data = summarize(records)
            print(seed,data["capacity"],data["criteria"],flush=True)
    scores = {k:sum(r["criteria"][k] for r in reports.values()) for k in ("V1","V2","V3")}
    summary = dict(plan=SPEC,results=reports,counts=scores,
                   passed={k:v>=limit for (k,v),limit in zip(scores.items(),(4,2,5),strict=True)},
                   files={p.name:sha(p) for p in sorted(dest.iterdir())})
    (dest/"summary.json").write_bytes(line(summary))
    print(scores)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("dest",type=Path)
    run(ap.parse_args().dest)
