"""Extra contexts. Identical old paid settings where the first protocol applies."""
from functools import lru_cache
import numpy as np

import source

MODES = (*source.MODES, "after", "twice")


class Field:
    def __init__(self, original):
        self.base = original
        r = np.random.default_rng([original.seed, 500])
        self.other = int(r.choice([j for j in range(32,40) if j != original.cue]))
        self.cut = float(r.uniform(-.4,.4))
        self.deck = lru_cache(None)(self._deck)

    def _deck(self, stage, part):
        if (part == "act" and stage != "G") or (part == "select" and stage in ("E","F")):
            x,u = self.base.deck(stage+"."+part)
            return x.copy(),u.copy()
        key = ("diagnose","study","confirm","select","act").index(part)
        rng = np.random.default_rng([self.base.seed, 600 + "DEFG".index(stage)*8 + key])
        n = {"diagnose":12,"confirm":12,"study":64,"select":16,"act":256}[part]
        size = 1 if part in ("act","select") else 8
        paired = part=="act"
        x = source.settings(rng, n*size//(2 if paired else 1), paired)
        if paired:
            x = np.repeat(x,2,axis=0)
            x[1::2,32:] *= -1
        return x.reshape(n,size,40),rng.random((n,size,2))

    def inputs(self, stage, part, mode):
        x = self.deck(stage,part)[0].copy()
        if mode == "twice" and part == "act":
            x[1::2] = x[::2]
            x[1::2,0,self.other] *= -1
        return x

    def reveal(self,x,u,mode,flip=False):
        """Exactly the old conditional sign convention. A new axis reversal only after D."""
        w = self.base
        a = .94 * np.tanh(x[:,:16] @ w.axes[0])
        b = np.tanh(x[:,16:32] @ w.axes[1])
        if mode == "turn":
            b = np.sqrt(np.maximum(0,1-b*b))
        multiplier = w.sign * .94
        if mode == "reverse":
            multiplier = -multiplier
        elif mode in ("split","after","twice"):
            multiplier *= np.where(x[:,w.cue] > w.threshold,-1,1)
            if mode == "after":
                multiplier = -multiplier
            if mode == "twice":
                multiplier *= np.where(x[:,self.other] > self.cut,-1,1)
        elif mode == "erase":
            multiplier = 0.
        elif mode not in MODES:
            raise ValueError(mode)
        b *= multiplier
        outcome = source.shot(a, u[:,0])
        if mode != "left":
            outcome *= source.shot(b,u[:,1])
            a *= b
        return (-outcome,-a) if flip else (outcome,a)

    def paid(self,stage,mode):
        def observe(part, i, j=None):
            n = i if part=="study" else i+1
            x,u = self.deck(stage,part)
            if j is None:
                return (x[:n] if part=="study" else x[i]).copy()
            if part=="study":
                k = np.arange(n)
                chosen = x[k,j].copy()
                return chosen,self.reveal(chosen,u[k,j],mode)[0]
            return int(self.reveal(x[i,j][None,:], u[i,j][None,:],mode)[0][0])
        return observe

    def read(self,stage,mode,flip=False):
        x,u = self.deck(stage,"select")
        y,_ = self.reveal(x[:,0],u[:,0],mode,flip)
        return x[:,0].tolist(), y.tolist()
