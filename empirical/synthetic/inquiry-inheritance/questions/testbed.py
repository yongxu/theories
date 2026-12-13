"""A third prospective panel. Keep the same two authors, C, and protected accounts."""
from pathlib import Path
import sys
import json

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"room"))

import run as old
import policy


class Project(old.Project):
    def advance(self, cash, incoming, stage, mode, base, name, price, extra, flip=False):
        if stage == "F" or name in ("cover", "copyOld", "repeat"):
            original = "copyE" if name=="copyOld" else name
            return super().advance(cash,incoming,stage,mode,base,original,price,extra,flip)
        if stage not in ("D","E") or price!=1 or extra or flip:
            raise ValueError("unexpected panel")
        b = old.Purse(cash,stage)
        b.log["received"] = self.refer(incoming)
        limits = old.Allowance(b,price,304 if stage=="D" else 160)
        answer,wire,details = policy.investigate(incoming,limits,name,self.field.paid(stage,mode))
        b.log.update(proposal=answer, inquiry=details, action=answer)
        if stage=="E" and name=="copyE":
            wire = incoming
            b.log["action"] = "forced"
        self.act(b,wire,mode,base,256 if stage=="D" else 112,"cover")
        return b.close(),wire

    def branches(self,row,cw):
        import dormant
        start = row["assembly"]["learn"]["end"]
        for m in old.lab.MODES:
            ends = ("split","after","twice") if m=="split" else (m,)
            for name in ("cover","copyOld","single","pair","half","plain",
                         "reuse","blocked","blind","copyE"):
                method = name if 2*min(start)>=304*old.S else "repeat"
                if method=="repeat":
                    d,dw = self.coauthor(start,cw,m,1,method)
                else:
                    d,dw = self.advance(start,cw,"D",m,cw,method,1,0)
                for end in ends:
                    last = d
                    word = dw
                    base = dw if end=="twice" else cw
                    steps = [d]
                    for s in ("E","F"):
                        if word is None:
                            break
                        last,word = self.advance(last["end"],word,s,end,base,method,1,0)
                        steps.append(last)
                    row["trials"][f"1/{end}/{name}"] = dict(steps=steps,tails=[],route=method,reserve=0)
        row["dormant"] = dormant.branch(self,row)


def main(path):
    with path.open("x", encoding="utf-8") as out:
        for seed in range(1267301,1267365):
            data = Project(seed).panel()
            print(json.dumps(data,separators=(",",":"),allow_nan=False),file=out,flush=True)
            print(f"checked through {seed}",flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
