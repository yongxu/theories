"""New paid opportunities after the fixed F accounts."""

from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"renewal"))
import panel
from panel import old
from run import field, lab, learn, np, choice
import source
import work

S = work.S
FOUR = (1268346,1268361,1268378,1268420)
ZERO = learn.pack(learn.ZERO)


def prior():
    with gzip.open(HERE.parent/"renewal"/"ledger.jsonl.gz","rt") as f:
        yield from map(json.loads,f)


def wire(row,t):
    return json.dumps(row["lexicon"][t["letter"]],separators=(",",":")).encode("ascii")


def histories(row):
    d,_,f = row["trials"]["1/twice/test"]["steps"]
    return d["start"],f["end"],wire(row,d),wire(row,f),dict(f["bills"])["income"]


class World(field.Field):
    """Each phase selects its own data. Subjects only receive paid answers or a score."""
    def __init__(self,seed,rep):
        super().__init__(lab.Bench(seed))
        self.key = [seed, 20261213, 701, rep]
        rng = np.random.default_rng([*self.key,0])
        self.third = int(rng.choice([j for j in range(32,40)
                                     if j not in (self.base.cue,self.other)]))
        self.threshold = float(rng.uniform(-.4,.4))
        self.phase = "same"

    def raw(self,key,n,width,paired):
        rng = np.random.default_rng([*self.key,*key])
        x = source.settings(rng,n*width//(2 if paired else 1),paired)
        if paired:
            x = np.repeat(x,2,axis=0)
        return x.reshape(n,width,40),rng.random((n,width,2))

    def work(self,i,flip=False):
        x,u = self.raw([1,i],256,1,True)
        x[1::2,0,self.other] *= -1
        x = x[:,0]
        y,m = super().reveal(x,u[:,0],"twice",flip)
        return x,y,m

    def _deck(self,stage,part):
        i = ("diagnose","study","confirm","select","act").index(part)
        if (stage=="G") != (self.phase in ("same","flip")):
            raise ValueError("incorrect phase")
        n = {"diagnose":12, "study":64, "confirm":12,
             "select":16 if stage=="G" else 32,"act":256}[part]
        width = 1 if part in ("select","act") else 8
        key = [2,{"same":0,"flip":1,"third":2,"still":2}[self.phase],"GEF".index(stage),i]
        return self.raw(key,n,width,part=="act")

    def inputs(self,stage,part,mode):
        if mode!="twice" or part!="act":
            raise ValueError("not an application")
        x = self.deck(stage,part)[0].copy()
        j = self.other if stage=="G" else self.third
        x[1::2,0,j] *= -1
        return x

    def reveal(self,x,u,mode,flip=False):
        if mode!="twice" or flip:
            raise ValueError("unexpected source")
        y,m = super().reveal(x,u,mode)
        if self.phase=="third":
            sign = np.where(x[:,self.third]>self.threshold,-1,1)
            return y*sign,m*sign
        return (-y,-m) if self.phase=="flip" else (y,m)

    def switch(self,phase):
        self.phase = phase
        self.deck.cache_clear()


def job(arm,balances,root,source_job):
    fee = work.FEES[arm]
    slack = min(balances)-fee*512-work.DUE
    if slack<0:
        raise ValueError("unpaid work")
    x,y,_ = source_job()
    p = learn.reader(x)(root)
    t = np.rint(S*p).astype(np.int64)
    room = 2*S*slack+S-slack%2
    if arm=="close":
        a = choice.stake(p,slack)[0]
    else:
        def feedback(i,action):
            return 2*S*action*int(y[i])-action**2
        a = np.array(work.actions(t,room,None if arm=="late" else feedback),dtype=np.int64)
    num = int(np.sum(2*S*a*y - a*a))
    income = round(Fraction(num,2*S))
    after = [v-fee*512+income for v in balances]
    if min(after)<work.DUE:
        raise ValueError("reserve lost")
    payload = np.column_stack((t,a,y)).astype("<i2").tobytes()
    return after,dict(paid=fee,num=num,income=income,digest=hashlib.sha256(payload).hexdigest())


class Extension(panel.Project):
    def __init__(self,row,rep):
        super().__init__(row["seed"])
        self.field = World(row["seed"],rep)
        for i,program in enumerate(row["lexicon"]):
            if self.refer(json.dumps(program,separators=(",",":")).encode("ascii"))!=i:
                raise ValueError("duplicate transmitted program")
        self.origin,self.before,self.dw,self.fw,self.last = histories(row)

    def branch(self,arm):
        cash = self.before[:]
        target = min(self.origin)+work.DUE
        selected = self.dw if arm=="older" else self.fw
        root = learn.unpack(selected)[-1]
        empty = self.fw==ZERO or selected==ZERO
        history = []
        while True:
            reason = work.stop(arm,cash,target,empty,self.last,history)
            if reason:
                break
            i = len(history)
            cash,t = job(arm,cash,root,lambda: self.field.work(i,arm=="shift" and i>=2))
            history.append(t)
        tails = []
        fresh = {"later":[],"still":[]}
        if min(cash)>=work.DUE:
            for phase in ("same","flip"):
                self.field.switch(phase)
                self.calculated.clear()
                g,gw = self.advance(cash,self.fw,"G","twice",self.dw,"cover",1,0)
                tails.append(g)
                if phase=="same" and min(g["end"])>=min(self.origin):
                    entry = [v-32*512 for v in g["end"]]
                    for k,m in (("later","third"),("still","still")):
                        self.field.switch(m)
                        self.calculated.clear()
                        h,hw = self.advance(entry,gw,"E","twice",gw,"test",1,0)
                        j,_ = self.advance(h["end"],hw,"F","twice",gw,"test",1,0)
                        fresh[k] = [h,j]
        return dict(work=history,end=cash,stop=reason,tails=tails,**fresh)

    def study(self,rep):
        w = self.field
        trials = {arm:self.branch(arm) for arm in work.FEES}
        vocab = [json.loads(k) for k in self.words]
        return dict(seed=w.base.seed,rep=rep,gates=[w.base.cue,w.other,w.third],
                    cuts=[w.base.threshold,w.cut,w.threshold],lexicon=vocab,trials=trials)


def main(dest):
    with dest.open("x",encoding="utf8") as f:
        for row in prior():
            for rep in range(32 if row["seed"] in FOUR else 1):
                answer = Extension(row,rep).study(rep)
                print(json.dumps(answer,separators=(",",":"),allow_nan=False),file=f,flush=True)
            print("through",row["seed"],flush=True)


if __name__=="__main__":
    main(Path(sys.argv[1]))
