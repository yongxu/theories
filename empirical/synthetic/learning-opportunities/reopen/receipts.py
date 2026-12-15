"""Price sensitivity on the V records. Does not rescore V or refit on held sites."""
from collections import Counter
import gzip
import json
import sys
from pathlib import Path
from audit import HERE, marks, positions, require, revisit


def count(row):
    q = list(map(tuple,row["q"]))
    a,b,c = row["actions"]
    detail = q,row["actions"],row["letters"],row["i"]%2
    t,w = [revisit(*detail,odd) for odd in (True,False)]
    n = t["key"].bit_count()
    old,attempted,additional = row["bill"]
    costs = Counter()
    costs["normal"]=n*old+additional
    costs["use_existing"]=additional+max(old-2,0)*n
    costs["peak"]=old+attempted
    costs["shared_peak_upper"]=max(old-2,0)+attempted
    # If the two consecutive actual trials both disclose their messages,
    # B's alternative has already been measured; C's has been measured exactly
    # where C moved. Which of the two methods will be selected is unchanged.
    if old:
        signal = (marks(q[3],True)^marks(q[5-b],True))&t["key"]
        y = t["U"]
        costs["saved_B"]+=n
        if signal in (y,y^t["key"]):
            require(old==2 and row["reading"]["both"]["rule"][:2]==row["q"][3:4]+row["q"][5-b:6-b])
            costs["saved_C_early"]+=n
        else:
            costs["saved_C_moved"]+=t["P"].bit_count()
            missing = (t["key"]&~t["P"]).bit_count()
            costs["use_existing"]+=missing
            costs["shared_peak_upper"]+=int(missing>0)
            require(t["D"]&t["P"]==t["U"])
    require(costs["normal"]==costs["use_existing"]+sum(costs[k] for k in
            ("saved_B","saved_C_early","saved_C_moved")),"charges")
    if row["kind"]!="free":
        costs["active"]=1
        for policy,item in row["reading"].items():
            costs["solved_"+policy]=int(item["rule"] is not None and item["first_error"] is None)
    if attempted:
        costs["extended_menus"]+=1
        coded = row["reading"]["new"]["rule"]
        require(row["reading"]["nine"]["rule"] is None)
        if coded is not None:
            costs["new_rules"]+=1
            costs["new_wrong"]+=int(row["reading"]["new"]["first_error"] is not None)
            costs["new_exact"]+=int(row["reading"]["new"]["first_error"] is None)
            costs["new_old_impossible"]+=int(row["kind"]=="new")
            costs["new_places"]+=w["key"].bit_count()
            costs["new_positive"]+=w["U"].bit_count()
            costs["new_training_places"]+=n
            costs["new_actual_change"]+=row["reading"]["new"]["change"]
            costs["new_attempts"]+=additional
    before,after = (row["reading"][k] for k in ("nine","new"))
    if before["rule"] is not None:
        require(before==after)
    costs["wrong_change"]=int(after["rule"] is not None and after["first_error"] is not None)-int(
                          before["rule"] is not None and before["first_error"] is not None)
    return costs,w


def main(out):
    totals = Counter()
    peaks = Counter()
    examples = []
    with gzip.open(HERE/"woven/paths.jsonl.gz") as f:
        for line in f:
            r = json.loads(line)
            if "kind" not in r:
                continue
            result,w = count(r)
            for metric in ("peak","shared_peak_upper"):
                peaks[metric] = max(peaks[metric],result.pop(metric))
            totals.update(result)
            if r["kind"]=="new" or result["new_rules"] or (
                    r["reading"]["new"]["first_error"] is not None and r["reading"]["new"]["rule"] is not None):
                k = r["reading"]["new"]["first_error"]
                if k is None:
                    k = next(positions(w["U"]),None)
                cases = {}
                for p in (0,1):
                    for d in (0,1):
                        z = w["key"] & (w["P"] if p else ~w["P"]) & (w["D"] if d else ~w["D"])
                        cases[f"{p}{d}"] = z.bit_count()
                examples.append(dict(seed=r["seed"],i=r["i"],charges=dict(result),cases=cases,
                                     place=None if k is None else [k//257*2-14,k%257-128]))
    with out.open("x") as f:
        json.dump(dict(held=dict(totals),peaks=dict(peaks),examples=examples),
                  f,sort_keys=True,separators=(",",":"))
        f.write("\n")
    print(dict(totals),dict(peaks))


if __name__=="__main__":
    main(Path(sys.argv[1]))
