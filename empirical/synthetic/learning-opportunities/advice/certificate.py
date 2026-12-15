"""Copy just the empirical premises into Lean, without a proof generator."""
import json
from pathlib import Path
import sys


def facts(folder):
    ceilings=json.loads((folder/"ceiling.json").read_text())
    old=json.loads((folder/"recorded/results.json").read_text())["results"]
    rows=[]
    for key,d in old.items():
        result=ceilings[key]["original"]
        entries=[]
        for ax in "XY":
            site=result["sites"][ax]
            (left,right),absent=site["split"][0]
            if site["all"]!=[absent+i+j for i in left for j in right] or len(left)!=5 or len(right)!=5:
                raise ValueError("factorization")
            entries.append(f"⟨{absent}, {left}, {right}⟩")
        earlier=lambda method:sum(x["arms"][method]["found"] for x in d["training"].values())
        later=sum(x["arms"]["report"]["found"] for x in d["testing"].values())
        full=sum(x["free"] for x in result["sites"].values())
        rows.append(f"  ⟨{key}, {earlier('trial')}, {earlier('report')}, {later}, {full},\n"
                    +f"    {entries[0]},\n    {entries[1]}⟩")
    return ",\n".join(rows)


if __name__=="__main__":
    here=Path(__file__).resolve().parent
    block=facts(here)
    if "--print" in sys.argv:
        print(block)
    else:
        script=here.parent/"proof/Menus.lean"
        body=script.read_text().split("def rows : List Run := [\n")[1].split("\n]")[0]
        if body!=block:
            raise ValueError("saved empirical premises differ")
        print("Six empirical menus agree with the certificate.")
