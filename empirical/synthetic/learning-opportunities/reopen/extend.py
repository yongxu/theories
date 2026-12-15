"""Post-hoc limits on Q. No learner or archived decision is updated."""
from collections import Counter, defaultdict
import gzip
from itertools import product
import json
import sys
from pathlib import Path
import numpy as np
from audit import BASE, DATA, PAIRS, WITHIN, decide, marks, positions, question, require, revisit, ways

POINTS = list(product(range(23),repeat=2))


def expanded(world,q):
    """Pair x,y succeeds iff code(y) equals code(x) xor target up to a constant."""
    key,target = world["key"],world["U"]
    require(0<target<key)
    columns = [marks(item,False)&key for item in POINTS]
    groups = defaultdict(list)
    for index,x in enumerate(columns):
        groups[x].append(index)
    kept = set(q)
    sizes = [0,0,0]
    witness = [None,None,None]
    common = set(POINTS)
    for i,x in enumerate(columns):
        for code in (x^target,x^target^key):
            for j in groups.get(code,()):
                if j<=i:
                    continue
                add = int(POINTS[i] not in kept)+int(POINTS[j] not in kept)
                sizes[add]+=1
                common.intersection_update((POINTS[i],POINTS[j]))
                if witness[add] is None:
                    witness[add] = [POINTS[i],POINTS[j],int((x^code)==target)]
    require(sizes[0]==len(ways(world)[1]),"original menu")
    # Independently verify all negative claims using a set of possible residuals.
    codes = set(columns)
    absent = codes.isdisjoint({c^target for c in codes}) and codes.isdisjoint({c^target^key for c in codes})
    require(absent==(not any(sizes)),"expanded availability")
    return dict(pairs=sizes,example=witness,common=sorted(common) if any(sizes) else [])


def rich(train,test,pairs):
    """All comparisons in a place, with the very same U on that repeated visit."""
    rules = [[None,0],[None,1]] + [[list(pair),v] for pair in pairs for v in (1,0)]
    def errors(w,r):
        return (decide(r,w)^w["U"]).bit_count()
    n = train["key"].bit_count()
    candidates = rules if n else rules[:2]
    best = min(candidates,key=lambda r:errors(train,r))
    err = errors(train,best)
    tied = [r for r in candidates if errors(train,r)==err]
    miss = decide(best,test)^test["U"]
    return dict(rule=best,training_error=err,errors=miss.bit_count(),
                first_error=next(positions(miss),None),ties=len(tied),
                ties_exact=sum(errors(test,r)==0 for r in tied))


def example(q,act,letters,tie):
    w = revisit(q,act,letters,tie,False)
    kind,pairs = ways(w)
    return dict(q=q,kind=kind,exact=pairs,sites=w["key"].bit_count(),
                U=w["U"].bit_count(),D=w["D"].bit_count(),P=w["P"].bit_count())


def main(dest):
    cases,checks = [],Counter()
    # Independent reviewer's example. It is a constructed menu, not an observation.
    toy = [(x,11) for x in [11,13,17,5,6,12,9,8,16]]
    proxy = example(toy,[0,0,0],[0,0,0],0)
    require(proxy["kind"]=="cross" and [0,6] in proxy["exact"] and [5,6] in proxy["exact"])
    toyworld = revisit(toy,[0,0,0],[0,0,0],0,False)
    require(decide([[0,6],1],toyworld)==toyworld["U"] and decide([[5,6],0],toyworld)!=toyworld["U"])
    require(set(positions(toyworld["U"]))=={257*j+c+128 for c in range(-33,1) for j in range(15)})
    pools = {}
    for line in gzip.open(DATA/"decisions.jsonl.gz"):
        row = json.loads(line)
        s,i = row["seed"],row["i"]
        discovery = s==615101
        if discovery and i!=217:
            continue
        if s not in pools:
            with np.load(BASE/"fits"/f"{s}.npz",allow_pickle=False) as z:
                pools[s] = z["order"][-54:].tolist()
        q,actual = question(s,i,pools[s])
        act,letters = row["actions"],row["letters"]
        train,test = [revisit(q,act,letters,i%2,odd) for odd in (True,False)]
        require(test["key"]&(1<<actual) and train["key"].bit_count()==row["trained"])
        qrule = row["lessons"]["together"][0]
        target = test["U"]
        other = revisit(q,act,letters[:2]+[1],i%2,False)
        switches = decide(qrule,other)
        require(not (switches & ~other["key"]),"switch outside the matching sites")
        # Already at 1. A move to another successful item keeps the original outcome.
        harm = switches & other["loss"]
        retained = switches & other["P"] & other["D"]
        stayed = switches & ~other["P"]
        require(not other["U"] and (harm | retained | stayed)==switches)
        require(harm.bit_count()+retained.bit_count()+stayed.bit_count()==switches.bit_count())
        backup = [(3,5-act[1]),(6,8-act[2])]
        rich_arms = {k:rich(train,test,pairs) for k,pairs in
                     (("together",PAIRS),("within",WITHIN),("backup",backup))}
        if not discovery:
            checks.update(other_places=other["key"].bit_count(),other_flips=switches.bit_count(),
                          other_harm=harm.bit_count(),harmed_menus=int(harm!=0),
                          moved_still_successful=retained.bit_count(),stayed_successful=stayed.bit_count(),
                          possible_harm=other["loss"].bit_count(),training=row["trained"],
                          other_menus=bool(other["key"]))
            for mode in ("D","P"):
                checks[mode+"_wasted"]+=(test[mode]&~target).bit_count()
                checks[mode+"_wasted_actual"]+=int(bool((1<<actual)&(test[mode]&~target)))
                require(not (target&~test[mode]))
            if row["kind"]=="constant":
                continue
        alternative = expanded(test,q)
        data = dict(seed=s,i=i,kind=row["kind"],expanded=alternative,full=rich_arms,
                    direct=test["D"]==target,movement=test["P"]==target,
                    first_harm=next(positions(harm),None),old_rule=qrule)
        if discovery:
            require(alternative["pairs"]==[3,95,0] and alternative["common"]==[(16,19)])
            first = data
            continue
        cases.append(data)
        add = next((j for j,v in enumerate(alternative["pairs"]) if v),"none")
        checks["new_"+str(add)]+=1
        checks["D_exact"]+=int(data["direct"])
        checks["P_exact"]+=int(data["movement"])
        checks["D_or_P_exact"]+=int(data["direct"] or data["movement"])
        checks["neither"+str(bool(test["key"]&~(test["P"]|test["D"])))]+=1
        checks["P_D_00_"+row["kind"]]+=int(bool(test["key"]&~(test["P"]|test["D"])))
        for arm,item in rich_arms.items():
            if not item["errors"]:
                checks["rich_"+arm]+=1
                checks["rich_"+arm+"_"+row["kind"]]+=1
            elif not item["training_error"]:
                checks[arm+"_split"]+=1
                checks[arm+"_tie_escape"]+=int(item["ties_exact"]>0)
            if not row["outcomes"][arm]["missed"] and not row["outcomes"][arm]["wasted"]:
                checks[arm+"_lost"]+=int(item["errors"]>0)
            elif not item["errors"]:
                checks[arm+"_gained"]+=1
    result = dict(held=checks,discovery=first,proxy=proxy,examples=cases)
    with dest.open("x") as f:
        json.dump(result,f,sort_keys=True,separators=(",",":"))
        f.write("\n")
    print(dict(checks))
    print(first)
    print("Independent synthetic counterexample",proxy)


if __name__=="__main__":
    main(Path(sys.argv[1]))
