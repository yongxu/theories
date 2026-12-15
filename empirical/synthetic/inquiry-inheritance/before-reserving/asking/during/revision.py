"""Unpaired successor inputs. Neither I nor H gets an environment name."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

from listening_again import choose_when, METHODS, S
from returning import continue_to_g, frozen, np, old, learn, generate, branch, job, post, pair, record
from workday import close, Project, need, source

IDS = range(1315001, 1319097)
CODES = ("AA","BB","AB","BA")


def worlds(p, axis, cut):
    r = np.random.default_rng([p.world.seed,20261215,133])
    x = source.settings(r,256,True)
    y,m = p.field.reveal(x,r.random((256,2)),"split")
    conditions = dict(A=np.where(x[:,axis]>cut,-1,1), B=np.ones(256,dtype=int))
    result = {}
    for tag in CODES:
        z = np.concatenate([conditions[tag[0]][:128],conditions[tag[1]][128:]])
        result[tag] = (y*z,m*z)
    return x,result


def run_one(rule, room, inputs, y, m):
    acts = []
    def show(i):
        need(i==len(acts),"lookahead")
        return inputs[i]
    def book(i,a):
        need(i==len(acts),"repeated settlement")
        acts.append(a)
        return a*(2048*int(y[i])-a)
    change,n = choose_when(rule, room, show, book)
    a = np.asarray(acts,dtype=np.int64)
    first = hashlib.sha256(a[:128].astype("<i2").tobytes()).hexdigest()[:24]
    return record(a,y,m,room,change=change,seen=n,half=first,
                  second=old.quality(a[128:]/S,m[128:]))


def one(seed, frozen_rule):
    p = Project(seed)
    try:
        path = continue_to_g(p,frozen_rule)
        out = dict(seed=seed)
        if path is None:
            return out
        start, g, word = path
        out.update(start=start,G=g,word=word.decode("ascii"))
        if min(start)<81*512:
            out["closed"] = post(start, g)
            return out
        draws = generate(p)
        axis, cut, at, _ = draws
        task = next(branch(draws,"local"))
        raw = learn.reader(task[0])(learn.unpack(word)[-1])
        h, letter = job(word,start,task,raw,"try")
        cash, mailed = post(h["end"], g)
        out.update(h=h,sent=letter.decode("ascii"),axis=axis,cut=cut,at=at,
                   cash=cash,mail=mailed)
        room = min(cash)-81*512
        if room<0:
            return out
        x, possible = worlds(p,axis,cut)
        other, pred = pair(letter,x)
        out.update(otherIsG=other==word)
        readings = list(zip(*(np.rint(t*S).astype(int).tolist() for t in pred),strict=True))
        for tag,(y,m) in possible.items():
            out[tag] = {a:run_one(a,room,readings,y,m) for a in METHODS}
        return out
    finally:
        close(p)


def save(dest):
    policy = frozen()
    with dest.open("xb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb",
                                               mtime=0,compresslevel=6) as file:
        for i,seed in enumerate(IDS,1):
            file.write((json.dumps(one(seed,policy),allow_nan=False,separators=(",",":"))+"\n").encode())
            if i%128==0:
                print(i,seed,flush=True)


if __name__=="__main__":
    save(Path(sys.argv[1]))
