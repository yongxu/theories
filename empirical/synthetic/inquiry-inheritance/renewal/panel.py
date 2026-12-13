"""Same generation equations, prices and reserve to F. Continue with actual earnings."""
from pathlib import Path
import sys
import json

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"room"))
import run as old
import listen


class Project(old.Project):
    def advance(self,cash,incoming,stage,mode,base,arm,price,extra,flip=False):
        if stage in ("F","G") or arm in ("cover","copyOld","repeat"):
            kind = "copyE" if arm=="copyOld" else arm
            return super().advance(cash,incoming,stage,mode,base,kind,price,extra,flip)
        if stage not in ("D","E") or price!=1 or extra or flip:
            raise ValueError("unexpected inquiry")
        b = old.Purse(cash,stage)
        b.log["received"] = self.refer(incoming)
        budget = old.Allowance(b,price,304 if stage=="D" else 160)
        action,wire,record = listen.investigate(incoming,budget,arm,self.field.paid(stage,mode))
        b.log.update(inquiry=record, proposal=action, action=action)
        if arm=="copyE" and stage=="E":
            b.log["action"] = "forced"
            wire = incoming
        if arm=="mute" and action=="new":
            b.log["action"] = "withheld"
            wire = old.learn.pack(old.learn.ZERO)
        self.act(b,wire,mode,base,256 if stage=="D" else 112,"cover")
        return b.close(),wire

    def branches(self,row,cw):
        start = row["assembly"]["learn"]["end"]
        for mode in old.lab.MODES:
            ends = (mode,"after","twice") if mode=="split" else (mode,)
            for name in ("cover","copyOld","test","copyE","mute","permuted","blind"):
                method = name if 2*min(start)>=304*old.S else "repeat"
                if method=="repeat":
                    d,dw = self.coauthor(start,cw,mode,1,method)
                else:
                    d,dw = self.advance(start,cw,"D",mode,cw,method,1,0)
                for end in ends:
                    trial = self.follow(d,dw,cw,end,method,1,0)
                    steps = trial["steps"]
                    if method=="test" and min(steps[-1]["end"])>=96*512:
                        fw = next(word for word,i in self.words.items() if i==steps[-1]["letter"])
                        ref = dw if end=="twice" else cw
                        for flip in (False,True):
                            g,_ = self.advance(steps[-1]["end"],fw,"G",end,ref,method,1,0,flip)
                            trial["tails"].append(g)
                    trial.update(route=method,reserve=0)
                    row["trials"][f"1/{end}/{name}"] = trial


def main(path):
    with path.open("x",encoding="utf8") as stream:
        for seed in range(1268301,1268429):
            row = Project(seed).panel()
            print(json.dumps(row,separators=(",",":"),allow_nan=False),file=stream,flush=True)
            print("through",seed,flush=True)


if __name__=="__main__":
    main(Path(sys.argv[1]))
