"""Run the frozen Q exercise. All unchosen comparisons belong to the evaluator."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import random
import sys

import numpy as np
from reader import PAIRS, WITHIN, Rule, choose

HERE = Path(__file__).resolve().parent
OLD = HERE.parent/"next-learner"
sys.path.insert(0,str(OLD))
from audit import channel, questions

PLAN = "ff861b855924c14447f5b9a592e90ee0c5f0a8469b2e0703bb43b3155dbf5c3c"
CASES = ("constant","within","cross","two")
ORDERS = ("together","within","backup","shuffled","none","fixed","leave","always",
          "rotation","reversed","direct","two")


def require(cond, *message):
    if not cond:
        raise ValueError(message)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def grid(odd):
    return np.repeat(np.arange(-15 if odd else -14,16 if odd else 15,2),257), np.tile(
        np.arange(-128,129),16 if odd else 15)


PRACTICE, TEST = grid(True), grid(False)


def mechanism(questions9, a, b, tie):
    """Which example does each of C's options resemble? Tied distances prefer A."""
    def feature(start,j):
        return np.abs(questions9[start]-questions9[start+1+j])

    u = feature(0,a)
    v = feature(3,b)
    def uses_b(j):
        w = feature(6,j)
        return ((v-w)**2).sum() < ((u-w)**2).sum()
    left, right = uses_b(0), uses_b(1)
    def decide(first,second):
        x = second if left else first
        y = second if right else first
        return np.where(x==y,tie,y).astype(int)
    return decide


def meet(q, grid_, decision, actions, letters):
    """Repeat the three original operations. Only matching receipts qualify."""
    k,c = grid_
    table = 17*(q[:,0]-11)+k[:,None]*(q[:,1]-11)>=c[:,None]
    a,b,old = actions
    first = table[:,0]^table[:,1+a]
    second = table[:,3]^table[:,4+b]
    chosen = decision(first,second)
    last = table[:,6]^table[np.arange(len(k)),7+chosen]
    same = (first==letters[0]) & (second==letters[1]) & ~last
    require(np.all(chosen[same]==old),"different old choices")
    return table, np.flatnonzero(same)


def redo(table, decision, a, b):
    first = table[:,0]^table[:,1+a]
    second = table[:,3]^table[:,4+b]
    chosen = decision(first,second)
    return chosen, table[:,6]^table[np.arange(len(table)),7+chosen]


def practice(table, alt_decide, seed, i, actions):
    a,b,old = actions
    menus = dict(together=PAIRS,within=WITHIN,backup=((3,5-b),(6,8-old)))
    rng = random.Random(915000000+10000*(seed-615101)+i)
    draws = np.fromiter((rng.randrange(36) for _ in range(len(table))),dtype=int)
    replies = {}
    for arm,menu in menus.items():
        ask = draws%len(menu)
        l,r = np.array(menu)[ask].T
        rows = np.arange(len(ask))
        replies[arm] = (ask,table[rows,l]^table[rows,r])
    # The later revisit happens only after the new comparison has been chosen.
    _, target = redo(table,alt_decide,a,1-b)
    index = list(range(len(table)))
    random.Random(925000000+10000*(seed-615101)+i).shuffle(index)
    lessons = {key:choose(menus[key],*sample,target) for key,sample in replies.items()}
    lessons["shuffled"] = choose(PAIRS,*replies["together"],target[index])
    lessons["none"] = choose((),None,None,target)
    # One byte per chosen index and one per four-bit record, in the qualifying order.
    bits = np.zeros(len(table), dtype=np.uint8)
    for offset,values in enumerate([target]+[v[1] for v in replies.values()]):
        bits |= values.astype(np.uint8)<<offset
    history = np.stack((draws,bits),axis=1).astype(np.uint8)
    return lessons,history.tobytes()


def assay(table, actions, letters, alt_decide, tie, here, lessons):
    """The learner has frozen its rules before this function is called."""
    a,b,old = actions
    chosen, gain = redo(table,alt_decide,a,1-b)
    moves = chosen!=old
    direct = table[:,6]^table[:,8-old]
    require(np.array_equal(moves&direct,gain),"control or opportunity")
    trial_b = table[:,3]^table[:,5-b]
    two = (alt_decide(bool(letters[0]),trial_b)!=old)&direct
    require(np.array_equal(two,gain),"two-question certificate")
    decisive = []
    for x,y in PAIRS:
        probe = table[:,x]^table[:,y]
        if np.all(probe==gain) or np.all(probe!=gain):
            decisive.append((x,y))
    if gain.all() or not gain.any():
        kind = "constant"
    elif any(p in WITHIN for p in decisive):
        kind = "within"
    elif decisive:
        kind = "cross"
    else:
        kind = "two"
    rules = {arm:l[0] for arm,l in lessons.items()}
    rules.update(fixed=Rule((5-b,6),0),leave=Rule(None,0),always=Rule(None,1),
                 rotation=Rule(None,int(b!=tie)),reversed=Rule(None,int(b==tie)))
    predictions = {}
    for arm,r in rules.items():
        answer = None if r.question is None else table[:,r.question[0]]^table[:,r.question[1]]
        decision = np.broadcast_to(r.act(answer),gain.shape)
        missed = int(np.count_nonzero(gain & ~decision))
        wasted = int(np.count_nonzero(~gain & decision))
        wrong = np.flatnonzero(gain!=decision)
        predictions[arm] = dict(ask=int(r.question is not None),missed=missed,wasted=wasted,
                                change=int(decision[here]),got=int(decision[here] and gain[here]),
                                first_error=int(wrong[0]) if len(wrong) else None)
    predictions["two"] = dict(ask=2,missed=0,wasted=0,change=int(two[here]),got=int(two[here]))
    # Directly changing C uses another permission. Its score does not predict B's effect.
    predictions["direct"] = dict(ask=0,change=1,got=int(direct[here]))
    return dict(kind=kind,n=len(table),U=int(gain.sum()),D=int(direct.sum()),P=int(moves.sum()),
                site=[int(y[here]) for y in (moves,direct,gain)],questions=decisive,
                outcomes=predictions)


def solve(seed,i,q,site,actions,letters):
    a,b,old = actions
    base = mechanism(q,a,b,i%2)
    other = mechanism(q,a,1-b,i%2)
    pool,qualified = meet(q,PRACTICE,base,actions,letters)
    lessons,tape = practice(pool[qualified],other,seed,i,actions)
    hold,compatible = meet(q,TEST,base,actions,letters)
    actual_id = ((site[0]+14)//2)*257+site[1]+128
    here = int(np.searchsorted(compatible,actual_id))
    require(compatible[here]==actual_id,"original place",seed,i)
    record = assay(hold[compatible],actions,letters,other,i%2,here,lessons)
    for result in record["outcomes"].values():
        if result.get("first_error") is not None:
            result["first_error"] = int(compatible[result["first_error"]])
    record.update(seed=seed,i=i,actions=actions,letters=letters,trained=len(qualified),lessons=lessons)
    return record,tape


def totals(rows,flow):
    n = len(rows)
    by_type = Counter(r["kind"] for r in rows)
    available = sum(r["n"] for r in rows)
    practices = n*len(PRACTICE[0])
    followed = sum(r["trained"] for r in rows)
    def charge(encounters,extra):
        return dict(visits=encounters,probes=extra,sent=3*encounters+extra,
                    tests=3*encounters+extra,postage=3*encounters+extra,reserve=encounters)
    reports = {}
    for arm in ORDERS:
        entries = [r["outcomes"][arm] for r in rows]
        scored = dict(changed=sum(c["change"] for c in entries),got=sum(c["got"] for c in entries),
                      actual_cost=charge(n,sum(c["ask"] for c in entries)))
        if arm!="direct":
            solved = Counter(r["kind"] for r,c in zip(rows,entries,strict=True)
                             if not c["missed"] and not c["wasted"])
            scored.update(exact={k:solved[k] for k in CASES},informative=numbers(solved),
                          missed=sum(c["missed"] for c in entries),wasted=sum(c["wasted"] for c in entries))
        reports[arm] = scored
    totals = dict(flow=dict(flow),menus=n,classes=dict(by_type),compatible=available,
                  original={name:sum(r["site"][j] for r in rows) for j,name in enumerate("PDU")},
                  sums={key:sum(r[key] for r in rows) for key in "PDU"},
                  practice=charge(practices+followed,followed),
                  practice_no_probe=charge(practices+followed,0),arms=reports)
    main = reports["together"]
    totals["criteria"] = dict(Q1=by_type["cross"]>0,Q2=bool(main["exact"]["cross"]),
                            Q3=all(main["informative"]>reports[o]["informative"]
                                   for o in ("within","backup","shuffled","fixed")))
    return totals


def numbers(tally):
    return sum(tally[k] for k in CASES if k!="constant")


def encode(item):
    return (json.dumps(item,sort_keys=True,separators=(",",":"),allow_nan=False)+"\n").encode()


def run(dest):
    require(sha(HERE/"PLAN.zh.md")==PLAN,"frozen plan")
    dest.mkdir(parents=True,exist_ok=False)
    source = OLD/"recorded"
    old = json.loads((source/"scores.json").read_text())
    digest = hashlib.sha256()
    summaries, all_rows, all_flow = {}, [], Counter()
    with gzip.open(source/"decisions.jsonl.gz","rb") as f, \
            gzip.GzipFile(dest/"decisions.jsonl.gz","wb",mtime=0) as g, \
            gzip.GzipFile(dest/"practice.bin.gz","wb",mtime=0) as h:
        for line in f:
            digest.update(line)
            record = json.loads(line)
            s = record["seed"]
            with np.load(HERE.parent/"fits"/f"{s}.npz",allow_pickle=False) as x:
                pool = x["order"].tolist()[475:]
            test = record["test"]
            pos,status = test["runs"]["hidden"],test["status"]
            rows,flow = [],Counter()
            for i in range(2048):
                if not all(col[i]=="+" for col in status):
                    flow["missing"]+=1
                    continue
                if pos[1][2][i]!="0":
                    flow["already"]+=1
                    continue
                flow["reopen"]+=1
                xyz,site,reserve,wires,_,_ = questions(s,1,i,pool)
                require(channel(wires,reserve)=="+++" and reserve==1,"fees",s,i)
                actions,letters = [[int(x[i]) for x in part] for part in pos]
                row,tape = solve(s,i,np.array(xyz).reshape(9,2),site,actions,letters)
                rows.append(row)
                g.write(encode(row))
                h.write(tape)
            result = totals(rows,flow)
            summaries[s] = result
            if s!=615101:
                all_rows.extend(rows)
                all_flow.update(flow)
            print(s,result["classes"],result["criteria"],flush=True)
    require(sorted(summaries)==list(range(615101,615107)),"seeds")
    require(digest.hexdigest()==old["records"],"source")
    grades = {key:sum(r["criteria"][key] for s,r in summaries.items() if s!=615101)
              for key in ("Q1","Q2","Q3")}
    data = dict(plan=PLAN,base=old["records"],seeds=summaries,held=totals(all_rows,all_flow),
                counts=grades,passed={k:v>=4 for k,v in grades.items()},
                files={p.name:sha(p) for p in sorted(dest.iterdir())})
    (dest/"results.json").write_bytes(encode(data))
    print(grades,flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest",type=Path)
    run(parser.parse_args().dest)
