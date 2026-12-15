"""The new verdicts concern two distinct ways of starting the same learner."""
from collections import Counter
import gzip
import json
from pathlib import Path
import sys
from score_revision import SITES, read, comparison, pair, N

KEYS = ("probe","fit","fit95","reader","reader1","cheap","retract")


def grade(source, fresh):
    with gzip.open(fresh,"rt",encoding="ascii") as f:
        extra = [json.loads(s) for s in f]
    report, checks, passed = {}, {}, {}
    for start in ("resume","contact"):
        table = {"stable":[],"moving":[]}
        first = Counter()
        for r,z in zip(source,extra,strict=True):
            if r["seed"]!=z["seed"] or ("AA" in r)!=("AA" in z):
                raise ValueError("changed eligibility")
            if "AA" not in z:
                continue
            mixed = {}
            for group in SITES:
                def get(key):
                    if start=="resume" or key in ("reader","reader1"):
                        return z[group][start+"/"+key]
                    return r[group][key]
                mixed[group]={key:dict(get(key),change=None) for key in KEYS}
                for key in ("reader","reader1"):
                    for origin in (start,"blank"):
                        samples = z[group][origin+"/"+key]["first"]
                        for k,t in enumerate(samples):
                            label = "never" if t is None else "prefix" if t<=134 else "later"
                            first[origin+"/"+key+"/"+str(k)+"/"+label]+=1
            for kind,sites in (("stable",SITES[:2]),("moving",SITES[2:])):
                table[kind].append({k:pair(mixed,sites,k)
                                    for k in KEYS})
        checks[start] = dict(first)
        summary = {}
        for kind,items in table.items():
            diffs = {a+"-"+b:comparison(items,a,b) for a,b in
                     (("reader","reader1"),("fit95","fit"),("reader","probe"),
                      ("reader","cheap"),("reader","fit95"),("fit","retract"))}
            summary[kind] = dict(diffs=diffs,
                    values={k:{p:sum(x[k][p] for x in items)/(1 if p=="both" else N)
                               for p in ("q","inc","late","both")} for k in KEYS})
        report[start] = summary
        def beat(place,name,fields,d):
            return all(d*summary[place]["diffs"][name][p]["mean"]>0 for p in fields)
        i = 1 if start=="resume" else 3
        passed["R"+str(i)] = all(beat("stable",k,("q","inc"),-1) and
                                 beat("moving",k,("late","inc"),1)
                                 for k in ("reader-reader1","fit95-fit"))
        passed["R"+str(i+1)] = all(beat("moving","reader-"+k,("q","inc","both"),1)
                                   for k in ("probe","cheap"))
    return dict(n=len(source),passed=passed,first=checks,details=report)


if __name__=="__main__":
    print(json.dumps(grade(read(Path(sys.argv[1])),Path(sys.argv[2])),allow_nan=False,
                     separators=(",",":")))
