"""Replay the paid question. Replace only D's proposed term, re-run the unchanged choice."""
import gzip
import json
from pathlib import Path
import sys
import numpy as np
import structure
from noisy import (BASE, NEW, ERR, METHODS, WORLD, Noisy, pool, wire, induce, blocks,
                   enforce, read_stage)


def refresh(letter,mode,fit,valid,frames):
    x,y,t = fit
    p = wire.run(letter,x,y)
    c = induce.scalar(p,t)
    if abs(c)>1.5:
        c *= 1.5/abs(c)
    tuned = wire.rescale(letter,c)
    options = dict(retire=wire.EMPTY,keep=letter,flip=wire.rescale(letter,-1),refit=tuned)
    detail = {}
    if mode!="one":
        if mode=="free" or not all(f.count for f in frames):
            extra = induce.propose(x,y,t-c*p)
        else:
            extra,detail = structure.propose(x,y,t-c*p,*frames,mode)
        options["extend"] = wire.encode(wire.decode(tuned)+[extra])
    q = {k:induce.quality(v,valid) for k,v in options.items()}
    old = max(("keep","flip","refit"),key=q.get)
    choice = old if q[old]>.03 else "retire"
    if mode!="one" and q["extend"]>max(.03,q[old]+.03):
        choice = "extend"
    return choice,options[choice],dict(coef=[c.real,c.imag],scores=q,
        proposal=options.get("extend",wire.EMPTY).decode()),detail


def purchased(device,mirror,world,d):
    data = {}
    for part,start,n,c,after,h in d["paid"]:
        if part not in ("fit","select"):
            continue
        block = device.pair(pool.key("D",world,part),world,mirror,"price",start,n)
        enforce(pool.block_hash(*block)==h,"unpaid data")
        data[part] = block
    return data


def local(device,rows,strict):
    frames = tuple(structure.find(x,strict) for x in rows[:2])
    checked = [dict(**f.digest(),distance=device.distance(i,f)) for i,f in enumerate(frames)]
    return frames,checked


def continuation(device,mirror,world,c):
    letter = c["report"].encode()
    d = read_stage(device,mirror,"D",world,c["end"],letter)
    data = purchased(device,mirror,world,d)
    outputs,audit,frames = {},{},{}
    if data:
        for algorithm in ("soft","exact"):
            frames[algorithm],audit[algorithm] = local(device,data["fit"],algorithm=="exact")
    for mode in METHODS:
        details = {}
        row = d
        if data:
            use = frames["exact" if mode=="exact" else "soft"]
            action,proposed,evidence,details = refresh(letter,mode,data["fit"],data["select"],use)
            review = dict(diagnosis=d["evidence"]["diagnosis"],**evidence)
            row = dict(d,action=action,report=proposed.decode(),evidence=review,
                       Q=device.score(world,mirror,proposed))
        if mode=="free":
            enforce(d==row,"original rule not restored")
        es = {}
        for case in (WORLD[1:] if world=="mix" else (world,)):
            es[case] = read_stage(device,mirror,"E",case,row["end"],row["report"].encode())
        outputs[mode] = dict(D=row,E=es,search=details)
    return dict(axes=audit,arms=outputs)


def trials(seed,error):
    device = Noisy(seed,error)
    record = {}
    for i,name in enumerate(pool.MIRRORS):
        mirror = bool(i)
        c = read_stage(device,mirror,"C","stay",pool.START,None)
        record[name] = dict(C=c,**{w:continuation(device,mirror,w,c) for w in ("stay","mix")})
    return dict(seed=seed,error=error,count=blocks(seed),views=record)


def old():
    with gzip.open(BASE/"ledger.jsonl.gz","rt") as src:
        for row in map(json.loads,src):
            yield row


def check_source(item,past):
    enforce((item["seed"],item["error"])==(past["seed"],0),"context")
    for name,v in item["views"].items():
        g = past["views"][name]["price"]
        enforce(v["C"]==g["C"],"old C")
        for w in ("stay","mix"):
            control = v[w]["arms"]["free"]
            enforce(control["D"]==g["D"][w],"old D")
            for world,entry in control["E"].items():
                enforce(entry==g["E"][world],"old E")


def generate(dest):
    def log(item):
        print(json.dumps(item,separators=(",",":"),allow_nan=False),file=f,flush=True)
        print("closed",item["seed"],item["error"],flush=True)
    with dest.open("x",encoding="ascii") as f:
        for past in old():
            item = trials(past["seed"],0)
            check_source(item,past)
            log(item)
        for seed in NEW:
            for error in ERR:
                log(trials(seed,error))


if __name__=="__main__":
    generate(Path(sys.argv[1]))
