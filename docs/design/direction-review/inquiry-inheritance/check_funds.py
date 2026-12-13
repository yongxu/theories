"""Check the joint opening and the forced-copy counterfactual on exact, signed bills.

The Python reader supplies the ledger and the list of witnesses. Lean proves
the payment assertions for the supplied lists, not the Python generator.
"""
from collections import Counter
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
Q = ROOT/"empirical/synthetic/inquiry-inheritance/renewal"
PRICE = Q.parents[1]/"paid-concepts/Price.lean"
NAMES = ("shifted","separate","fromPrice","both","witnessedIff","routeIff","restoredIff")


def check(x,msg):
    if not x:
        raise ValueError(msg)


def steps(row,arm):
    return row["trials"]["1/twice/"+arm]["steps"]


def tape(logs, start):
    cash = start
    out = []
    for t in logs:
        check(t["start"]==cash and t["stop"] is None, "unpaid receipt")
        for k,n in t["bills"]:
            check(type(n) is int and (k=="income" or n<0), "bad signed tick")
            cash = [v+n for v in cash]
            out.append((k,n))
        check(t["end"]==cash,"settlement")
    return out,cash


def pair(row):
    a,b = steps(row,"test"),steps(row,"copyE")
    check(a[0]==b[0] and a[1]["inquiry"]==b[1]["inquiry"] and
          b[1]["action"]=="forced" and b[1]["letter"]==b[0]["letter"],"changed experiment")
    start = a[0]["start"]
    base,actual = tape(a,start)
    copy,alternate = tape(b,start)
    seq = []
    for (k,x),(l,y) in zip(base,copy,strict=True):
        check(k==l and (k=="income" or x==y),"different charges")
        seq.append(f".returns ({x}) ({y})" if k=="income" else f".debit {-x}")
    return start,seq,actual,alternate


def declaration(row):
    s = row["seed"]
    start,seq,end,other = pair(row)
    tails = row["trials"]["1/twice/test"]["tails"]
    check([x["action"] for x in tails]==["keep","reverse"],"G decisions")
    earnings = []
    for g in tails:
        items,_ = tape([g],end)
        check(items[:-1]==[("transmit",-16384),("select",-8192),("work",-24576)]
              and items[-1][0]=="income", "incorrect G price")
        earnings.append(items[-1][1])
    record = f"{start[0]} {start[1]} [{', '.join(seq)}] ({earnings[0]}) ({earnings[1]})"
    print(f"seed {s}, lesser balances before G: {min(end)/512} vs {min(other)/512}",flush=True)
    return f"""theorem seed{s} : separation {record} :=
  (witnessedIff _ _ _ _ _).mp (by decide +kernel)
#print axioms seed{s}
"""

def compare(rows,keep):
    stats = Counter()
    omitted,seeds,proofs = [],[],[]
    for row in rows:
        seed = row["seed"]
        seeds.append(seed)
        t = row["trials"].get("1/twice/test")
        if not t or t["route"]=="repeat":
            check(seed not in keep,"invalid witness")
            omitted.append(seed)
            continue
        check(t["route"]=="test","unknown protocol")
        _,_,a,b = pair(row)
        stats[(min(a)>=96*512,min(b)>=96*512)] += 1
        if seed in keep:
            proofs.append(declaration(row))
    check(len(proofs)==len(keep) and len(set(keep))==len(keep),"missing witness")
    return stats,omitted,seeds,proofs


def recovery(rows):
    """Follow every first-continuation E witness to the *actual* I.
    G's branches use the same capital. They are never added together.
    """
    new = Q.parent/"feedback"
    sys.path.insert(0,str(new))
    from judge import summarize
    with gzip.open(new/"ledger.jsonl.gz","rt") as src:
        cont = list(map(json.loads,src))
    results = summarize(rows,cont)
    check(results==json.loads((new/"score.json").read_text()),"different GHI paths")
    before = {r["seed"]:r for r in rows}
    after = {(r["seed"],r["rep"]):r for r in cont}
    examples = results["population"]["E"]
    check(bool(examples),"no first-repetition E witness")
    proofs = {}
    for seed,rep in examples:
        d = steps(before[seed],"test")
        a,b = d[0]["start"]
        initial,at_f = tape(d,[a,b])
        t = after[seed,rep]["trials"]["live"]
        jobs = [v for j in t["work"] for v in (-512*j["paid"],j["income"])]
        free = t["end"]
        keep,turned = t["tails"]
        yes,kb = tape([keep],free)
        no,rb = tape([turned],free)
        later,finish = tape(t["later"],[v-16384 for v in kb])
        def nums(items):
            return [v for _,v in items]
        billed = [nums(initial),jobs,nums(yes),nums(no),[-16384,*nums(later)]]
        args = " ".join(map(str,[a,b,*billed,*at_f,*free,*kb,*rb,*finish]))
        name = f"backToInquiry{seed}v{rep}"
        check(rep==0 and name not in proofs,"wrong witness")
        proofs[name] = f"""theorem {name} : restored {args} :=
  (restoredIff {" ".join(["_"]*17)}).mp (by decide +kernel)
#print axioms {name}
"""
        print(f"Replenished and used: {seed}/{rep} {len(jobs)//2} jobs; I left {finish}")
    return proofs


def verify(tmp):
    sys.path.insert(0,str(Q))
    from assess import summarize
    verdict = json.loads((Q/"score.json").read_text())
    keep = verdict["test"]["conjunction"]
    check(bool(keep),"empty intersection")
    with gzip.open(Q/"ledger.jsonl.gz","rt") as src:
        rows = list(map(json.loads,src))
    check(summarize(rows)==verdict,"changed verdict or receipts")
    stats,omitted,seeds,proofs = compare(rows,keep)
    check(seeds==list(range(1268301,1268429)), "denominator")
    print("Not reached or fallback",omitted,flush=True)
    for k in [(True,True),(True,False),(False,True),(False,False)]:
        print("G entry (chosen, forced)",k,stats[k],flush=True)

    extra = recovery(rows)
    generated = tmp/"ReviewBills.lean"
    prelude = """import Funded
import Lean
open Funded
#print axioms PaidConcepts.exact
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
"""
    guard = """
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := #[``Funded.witnessedIff]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if let some info := env.find? n then
        for dep in info.getUsedConstantsAsSet do
          todo := todo.push dep
  unless seen.contains ``PaidConcepts.exact do
    throwError "missing PC1 threshold theorem"
"""
    generated.write_text(prelude+"".join("#print axioms Funded."+k+"\n" for k in NAMES)
                         +"".join(proofs)+"".join(extra.values())+guard)
    env = dict(os.environ,LEAN_PATH=str(tmp),LEAN_NUM_THREADS="1")
    for path in (PRICE,HERE/"Funded.lean",generated):
        result = subprocess.run(["lean","-j1","-DwarningAsError=true","-R",str(path.parent),
                                 "-o",str(tmp/path.with_suffix(".olean").name),str(path)],
                                cwd=ROOT/"formal",env=env,stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT,text=True)
        check(result.returncode==0, result.stdout[:1700]+result.stdout[-600:])
    report = result.stdout.splitlines()
    subjects = ["PaidConcepts.exact"]+["Funded."+k for k in NAMES]+["seed"+str(k) for k in keep]+list(extra)
    check(len(report)==len(subjects), "incomplete axiom report")
    for name,line in zip(subjects,report,strict=True):
        check(line == f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]",line)
        print(line)


if __name__=="__main__":
    with TemporaryDirectory() as dest:
        verify(Path(dest))
