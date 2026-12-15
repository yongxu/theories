"""Write a portable, offline extract. No training, sampling, or external requests."""
import argparse
import gzip
import json
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def extract():
    data = json.loads((ROOT/"handoff/results.json").read_text())["results"]
    readings = {}
    for k,row in data.items():
        with np.load(ROOT/"handoff/fits"/f"{k}.npz",allow_pickle=False) as z:
            ids = z["order"][400:].tolist()
        views = row["rows"]["teach"]["readers"]
        choices = {}
        for name,r in views.items():
            if name.startswith("turn"):
                continue
            digits = r["choices"]
            count = sum(((i//23+i%23)%2)==int(c) for i,c in zip(ids,digits,strict=True))
            if count!=r["correct"] or len(ids)!=129:
                raise ValueError(("reader mismatch",k,name))
            choices[name] = digits
        readings[k] = dict(ids=ids,choices=choices)
    trial = json.loads((ROOT/"advice/short_records/outcome.json").read_text())["results"]
    methods = {}
    for key in ["trial","long_trial","notice","report","if_changed","both","quota","rotate"]:
        records = []
        for phase in ("early","middle","end"):
            rows = [item["histories"][key][phase] for run in trial.values() for item in run["rows"].values()]
            records.append({p:sum(x[p] for x in rows) for p in ["n","found","postage","app_postage","c_paid"]})
        methods[key] = records
    paid = json.loads((ROOT/"advice/recorded/results.json").read_text())["results"]
    limits = json.loads((ROOT/"advice/ceiling.json").read_text())
    rows = {}
    for key,run in paid.items():
        r = limits[key]["original"]
        sites = {}
        for axis in ("X","Y"):
            policy = run["training"][axis]["learned"]["trial"]["policy"]
            found = run["testing"][axis]["arms"]["trial"]["found"]
            site = r["sites"][axis]
            values = site["all"]
            if len(values)!=25 or values[policy[0]*5+policy[1]]!=found or max(values)!=site["menu"]:
                raise ValueError(("policy mismatch",key,axis))
            sites[axis] = dict(values=values,policy=policy,free=site["free"])
        base = r["debt"]+r["reference"]
        if any(sum(v[f] if f=="free" else max(v["values"]) for v in sites.values())-base
               !=r["K4"][f] for f in ("menu","free")):
            raise ValueError(("conditional bound",key))
        rows[key] = dict(debt=r["debt"],reference=r["reference"],sites=sites)
    examples = {}
    keys = [(615301,536),(615306,1460),(615303,1076),(615301,887),(615104,882),(615101,217)]
    def retain(entry):
        name=entry["seed"],entry["i"]
        if name in keys:
            item={k:entry[k] for k in ("seed","i","q","letters","actions","place","n","kind","trained",
                                       "bill","potential")}
            item["result"]=entry["reading"]["new"]
            examples[name]=item
    root = ROOT/"reopen/woven"
    with gzip.open(root/"paths.jsonl.gz") as tape:
        for line in tape:
            retain(json.loads(line))
    for entry in json.loads((root/"discovery.json").read_text()):
        retain(entry)
    return dict(readings=readings,methods=methods,ceilings=rows,cases=[examples[key] for key in keys])


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    with args.output.open("x") as f:
        f.write("const ledger="+json.dumps(extract(),separators=(",",":"))+";\n")
