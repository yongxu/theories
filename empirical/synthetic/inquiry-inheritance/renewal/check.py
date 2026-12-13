"""Regenerate paid evidence with the alternative reader and independent fits.

The ledger-only checker verifies bills, stopping, witnesses and endpoints.
Use fresh reconstruction of the readings and of both the coefficients and
the scores of the selected columns. No reuse of the forward policy code.
"""
from collections import Counter
from fractions import Fraction
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"questions"))
from verify_questions import Questions, terms, selected_fit, ensure, np, ZERO
import assess


class Renewal(Questions):
    def letters(self,step,arm,mode):
        stage,log = step["stage"],step["inquiry"]
        root = self.nodes[step["received"]][-1]
        proposals = dict(keep=root,reverse=(4,0,root,-1024),retire=ZERO)
        wealth = [Fraction(1,4),Fraction(1,4),Fraction(1,2)]

        def inspect(part,slots):
            x,y,_ = self.readings(stage,part,mode,slots=slots)
            def stake(node):
                return np.rint(1024*self.board(stage,part,node)[:len(slots)]).astype(int)
            prior = stake(root)
            next_term = stake(proposals["new"]) if part=="confirm" else np.zeros_like(prior)
            column = next_term if part=="confirm" else prior
            expected = np.zeros(len(slots),int) if arm=="blind" else abs(column).argmax(axis=1)
            ensure(expected.tolist()==slots,"wrong menu item")
            if part=="study":
                ensure(log["observed"]=="".join("+" if v==1 else "-" for v in y),"wrong study sign")
                record = log["atStudy"]
            else:
                record = log[part]
            for i,j in enumerate(slots):
                k = [int(prior[i,j]),-int(prior[i,j]),int(next_term[i,j])]
                if part=="study":
                    if i%8==0:
                        ensure(max(wealth)<10,"overbought study")
                    ensure(log["quoted"][i]==k[0],"unjustified quote")
                else:
                    ensure(max(wealth)<10 and record["steps"][i]==[j,k,int(y[i])],"label or stake")
                for a,u in enumerate(k):
                    wealth[a] *= Fraction(1280+int(y[i])*u,1280)
            ensure(record["ratios"]==[[b.numerator,b.denominator] for b in wealth],"false crossing")
            self.counts["purchased "+part] += len(slots)
            return x,y

        if root!=ZERO:
            inspect("diagnose",[j for j,_,_ in log["diagnose"]["steps"]])
        if "study" in log:
            x,y = inspect("study",list(map(int,log["study"])))
            if "confirm" in log:
                if arm=="permuted":
                    y = np.roll(y,1)
                fit = selected_fit(self.nodes[step["received"]],x,y,log["fit"])["new"]
                ensure(terms(log["candidate"])[-1]==fit,"changed after fitting")
                proposals["new"] = fit
                self.counts["fits"] += 1
                inspect("confirm",[j for j,_,_ in log["confirm"]["steps"]])
        best = ("keep","reverse","new")[wealth.index(max(wealth))] if max(wealth)>=10 else "retire"
        expected = proposals[best]
        if arm=="copyE" and stage=="E":
            expected = root
        if arm=="mute" and best=="new":
            expected = ZERO
        ensure(self.nodes[step["letter"]][-1]==expected and step["proposal"]==best,"handed off")
        self.counts["evidence reviews"] += 1

    def run(self):
        self.early.run()
        if not self.row["trials"]:
            return
        self.cache = {}
        self.nodes = [terms(word) for word in self.words]
        original = self.row["assembly"]["learn"]["letter"]
        for key,trial in self.row["trials"].items():
            _,end,_ = key.split("/")
            arm,steps = trial["route"],trial["steps"]
            for i,t in enumerate(steps+trial["tails"]):
                stage = t["stage"]
                flip = i==4
                mode = "split" if stage=="D" and end in ("after","twice") else end
                ref = steps[0]["letter"] if mode=="twice" else original
                try:
                    if arm=="repeat" and stage=="D":
                        self.early.paid_probes(t,mode,arm,1)
                    elif arm=="repeat" or stage in ("F","G"):
                        self.review(t,mode,flip)
                    elif arm in ("cover","copyOld"):
                        self.paid_letter(t,arm,mode)
                    else:
                        self.letters(t,arm,mode)
                    self.use(t,mode,arm,ref,0,flip)
                except Exception as exc:
                    raise ValueError(f"{key} {stage}: {exc}") from exc
        self.world.deck.cache_clear()


def main():
    with gzip.open(HERE/"ledger.jsonl.gz","rt") as src:
        rows = list(map(json.loads,src))
    ensure(assess.summarize(rows)==json.loads((HERE/"score.json").read_text()),"results")
    counts = Counter()
    for row in rows:
        try:
            Renewal(row,counts).run()
        except Exception as exc:
            raise ValueError(f"seed {row['seed']}: {exc}") from exc
    print("Checked",len(rows),"seeds")
    print(json.dumps(counts,sort_keys=True))


if __name__=="__main__":
    main()
