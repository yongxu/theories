"""The scorer knows the change and sensor error. The learner sees only paid rows."""
import itertools
from pathlib import Path
import sys
import numpy as np

BASE = Path(__file__).resolve().parents[1]/"alignment"
sys.path.insert(0,str(BASE))
import pool
import wire
import study
import induce
from pool import enforce

NEW = range(1272101,1272165)
ERR = (0,8,65)
METHODS = ("free","exact","soft","dropL","dropR","flat","one")
WORLD = ("stay","mix","mixflip")


def blocks(seed):
    return 2 if seed>=1272133 else 3


def projector(z):
    return np.outer(z.real,z.real)+np.outer(z.imag,z.imag)


class Noisy(pool.Device):
    def __init__(self,seed,error):
        super().__init__(seed)
        self.error = error
        self.eta = error/100
        self.groups = []
        self.displays = {}
        self.finals = {}
        for true in self.mat:
            a,b = map(projector,true)
            remainder = np.eye(6)-a-b
            self.groups.append(([a,b,remainder] if blocks(seed)==3 else [a,b]))

    def distance(self,side,frame):
        truth = self.groups[side]
        if frame.count!=len(truth):
            return None
        found = [projector(v) for v in frame.modes.T]
        return min(max(float(np.linalg.norm(a-b)) for a,b in zip(order,truth,strict=True))
                   for order in itertools.permutations(found))

    def display(self,k):
        if k not in self.displays:
            seen = []
            for side,x in enumerate(self.deck(k)[:2]):
                if blocks(self.seed)==2:
                    signal = sum(self.groups[side])
                    nuisance = np.random.default_rng([self.seed,k,44,side]).normal(size=x.shape)/np.sqrt(2)
                    x = x@signal + nuisance@(np.eye(6)-signal)
                if self.error:
                    g = np.random.default_rng([self.seed,k,45,side]).normal(size=x.shape)/np.sqrt(2)
                    x = (x+self.eta*g)/np.sqrt(1+self.eta**2)
                seen.append(x)
            self.displays[k] = seen
        return self.displays[k]

    def pair(self,k,world,mirror,arm,start,n):
        enforce(arm=="price","high price only")
        _,_,t = super().pair(k,world,mirror,arm,start,n)
        a,b = self.display(k)
        return a[start:start+n].copy(),b[start:start+n].copy(),t

    def unseen(self,world,mirror):
        if (world,mirror) not in self.finals:
            _,_,w,probs,actual = super().unseen(world,mirror)
            x,y = self.display(pool.key("F",world,None))
            self.finals[world,mirror] = x,y,w,probs,actual
        return self.finals[world,mirror]

    def score(self,world,mirror,buf):
        target = self.true(world,mirror)/(1+self.eta**2)
        diff = wire.matrix(buf)-target
        return float((np.vdot(target,target)-np.vdot(diff,diff)).real/4)


def read_stage(device,mirror,stage,world,start,prior):
    # Keep the price, evidence and recipients exactly as frozen. Replace the
    # examiner's population score only, to account for the degraded inputs.
    row = study.live(device,mirror,"price",stage,world,start,prior)
    row["Q"] = device.score(world,mirror,row["report"].encode())
    return row
