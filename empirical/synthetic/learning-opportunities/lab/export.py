"""Write a portable, offline extract. No training, sampling, or external requests."""
import argparse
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
    return dict(readings=readings,methods=methods)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    with args.output.open("x") as f:
        f.write("const ledger="+json.dumps(extract(),separators=(",",":"))+";\n")
