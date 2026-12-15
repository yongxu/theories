"""Re-run the previously successful C case using only N1 decisions and raw outcomes.

Derive actual changes, losses and earliest loss locations by direct scoring. No Q
bitsets or formulas for the effect enter this check.
"""
from collections import Counter
import gzip
import json
from pathlib import Path
import sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"next-learner"))
from audit import questions, evaluate_choice, check


def replay():
    counts = Counter()
    pools = {}
    examples = {}
    first = {}
    with gzip.open(HERE/"recorded/decisions.jsonl.gz") as stream:
        for r in map(json.loads,stream):
            seed,i = r["seed"],r["i"]
            if seed==615101 and i!=217:
                continue
            if seed not in pools:
                with np.load(HERE.parent/"fits"/f"{seed}.npz",allow_pickle=False) as z:
                    pools[seed]=z["order"][-54:].tolist()
            abc,*_ = questions(seed,1,i,pools[seed])
            a,b,c = r["actions"]
            pair,want = r["lessons"]["together"][0]
            q = np.array(abc).reshape(9,2)
            slopes = np.arange(-14,15,2)[:,None]
            cuts = np.arange(-128,129)
            raw = (17*(q[:,0]-11)+slopes*(q[:,1]-11))[:,None,:]>=cuts[None,:,None]
            same = np.all((raw[:,:,[0,3,6]]!=raw[:,:,[1+a,4+b,7+c]])==
                          np.array(r["letters"][:2]+[1]),axis=2)
            first[seed,i] = None
            actions = Counter()
            for ki,ci in zip(*np.nonzero(same),strict=True):
                site = int(slopes[ki,0]),int(cuts[ci])
                _,before,old = evaluate_choice(abc,site,"+++",a,b,i%2)
                check(before==c and list(old)==r["letters"][:2]+[1])
                _,after,new = evaluate_choice(abc,site,"+++",a,1-b,i%2)
                actions["possible_harm"]+=int(new[-1]<old[-1])
                take = want if pair is None else (raw[ki,ci,pair[0]]!=raw[ki,ci,pair[1]])==want
                if not take:
                    continue
                if new[-1]<old[-1]:
                    code = "other_harm"
                    if first[seed,i] is None:
                        first[seed,i]=int(ki*257+ci)
                else:
                    code = "moved_still_successful" if after!=before else "stayed_successful"
                actions[code]+=1
                actions["other_flips"]+=1
                if seed!=615101 and code not in examples:
                    examples[code]=(seed,i,site,old,new,before,after)
            if seed!=615101:
                counts.update(actions)
                counts.update(other_menus=int(same.any()),other_places=int(same.sum()),
                              harmed_menus=int(actions["other_harm"]>0))
    check(counts["other_flips"]==sum(counts[k] for k in
          ("other_harm","moved_still_successful","stayed_successful")))
    print("C already successful",dict(counts),flush=True)
    print("Replay examples",examples,flush=True)
    return counts,first


def compare(path):
    counts,first = replay()
    doc = json.loads(path.read_text())
    for k,n in counts.items():
        check(doc["held"][k]==n,k,n)
    for example in [doc["discovery"],*doc["examples"]]:
        check(first[example["seed"],example["i"]]==example["first_harm"],example["seed"],example["i"])


if __name__=="__main__":
    compare(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"extended.json")
