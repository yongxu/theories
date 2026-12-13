"""Latent paired preparations and private observations. No fitting or selection."""
import hashlib
import numpy as np

D = ("stay","flip","erase","mix")
E = (*D,"mixflip")
ARM = ("three","horizontal","axes","scramble","one","price")
SEEDS = range(1271101,1271133)
MIRRORS = ("direct","mirror")
LEVEL = .9
SIGNS = np.array([1+2j,1-2j,-5/3+0j])
TEST = 2048
START = 4192


def enforce(ok, message):
    if not ok:
        raise ValueError(message)


def key(stage,world,part):
    if stage=="C":
        return 10+("fit","select").index(part)
    if stage=="D":
        return 20+3*D.index(world)+("check","fit","select").index(part)
    if stage in ("E","F"):
        return (40 if stage=="E" else 50)+E.index(world)
    raise ValueError("stage")


def block_hash(*arrays):
    h = hashlib.sha256()
    for v in arrays:
        h.update(np.ascontiguousarray(v).view(np.uint8))
    return h.hexdigest()


def weights(world):
    return {"stay":(.9,0),"flip":(-.9,0),"erase":(0,0),"mix":(.45,.45),
            "mixflip":(-.45,-.45)}[world]


def mix(world,mirror,left,right):
    a,b = weights(world)
    w = a*np.outer(left[0],right[0])+b*np.outer(left[1],right[1])
    return w.conj() if mirror else w


def instrument(z,u,axis,arm):
    if arm=="horizontal":
        return np.where(2*u<1+z.real,1.+0j,-1.+0j)
    if arm=="axes":
        vertical = axis<.5
        mean = np.where(vertical,z.imag,z.real)
        return np.where(vertical,2j,2)*np.where(2*u<1+mean,1,-1)
    p0 = (5+3*z.real+4*z.imag)/16
    p01 = (5+3*z.real)/8
    enforce(np.all((0<=p0)&(p0<=p01)&(p01<=1)),"negative Born mass")
    return np.where(u<p0,SIGNS[0],np.where(u<p01,SIGNS[1],SIGNS[2]))


def rematch(t,rng):
    # Only original inputs and visible outcomes survive within each file.
    perm = np.arange(len(t))
    for o in SIGNS:
        s = np.flatnonzero(t==o)
        perm[s] = rng.permutation(s)
    enforce(np.array_equal(t[perm],t) and len(np.unique(perm))==len(t),"mismatch")
    return perm


class Device:
    def __init__(self,seed):
        self.seed = seed
        rng = np.random.default_rng([seed,0])
        self.rot = []
        self.mat = []
        for side in range(2):
            q = np.linalg.qr(rng.normal(size=(6,6)))[0]
            self.rot.append(q)
            mode = []
            for j in rng.permutation(3)[:2]:
                turn = (np.exp(2j*np.pi*rng.random()) if side else 1)
                sign = rng.choice([-1,1]) if side else 1
                mode.append((q[2*j]+1j*sign*q[2*j+1])*turn)
            self.mat.append(np.asarray(mode))
        self._cache = {}

    def true(self,world,mirror):
        return mix(world,mirror,*self.mat)

    def deck(self,k):
        # Fixed length even when an arm buys a shorter prefix.
        if k not in self._cache:
            rng = np.random.default_rng([self.seed,k])
            views = []
            for rot in self.rot:
                angles = rng.uniform(0,2*np.pi,(TEST,3))
                raw = np.stack((np.cos(angles),np.sin(angles)),axis=-1).reshape(TEST,6)
                s = rng.choice([-1,1],size=(TEST,1))
                views.append((s*raw)@rot)
            self._cache[k] = (*views,rng.random(TEST),rng.random(TEST))
        return self._cache[k]

    def pair(self,k,world,mirror,arm,start,n):
        # The event id is the common index. It is not supplied to the learner.
        x,y,u,axis = (v[start:start+n] for v in self.deck(k))
        z = ((x@self.true(world,mirror))*y).sum(axis=1)
        t = instrument(z,u,axis,arm)
        if arm=="scramble":
            y = y[rematch(t,np.random.default_rng([self.seed,k,701,start]))]
        return x.copy(), y.copy(), t

    def unseen(self,world,mirror):
        x,y,u,turn = self.deck(key("F",world,None))
        z = ((x@self.true(world,mirror))*y).sum(axis=1)
        w = np.exp(2j*np.pi*(turn[:,None]+np.arange(5)/5))
        probs = (1+(w.conj()*z[:,None]).real)/5
        enforce(np.min(probs)>=0 and np.max(abs(probs.sum(1)-1))<1e-12,"last POVM")
        actual = (u[:,None]>=probs.cumsum(1)[:,:-1]).sum(1)
        return x.copy(),y.copy(),w,probs,actual

