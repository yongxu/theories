"""Pay, align and hand over bytes. Only the assessor sees out-of-sample scores."""
import collections
import json
from pathlib import Path
import sys
import numpy as np
from pool import ARM, D, MIRRORS, SEEDS, START, TEST, Device, block_hash, enforce, key
import induce
import wire


def price(arm):
    return 3 if arm=="price" else 1


def assess(device,world,mirror,buf):
    own = wire.matrix(buf)
    law = device.true(world,mirror)
    error = own-law
    return float((np.vdot(law,law)-np.vdot(error,error)).real/4)


def final(device,world,mirror,buf):
    x,y,directions,p,answer = device.unseen(world,mirror)
    policy = wire.act(buf,x,y,directions)
    return dict(count=len(policy),hits=int(np.sum(policy==answer)),
                expected=float(np.mean(p[np.arange(len(p)),policy])),
                best=float(p.max(axis=1).mean()),
                file=block_hash(x,y,directions,answer),
                choices=block_hash(policy))


def live(device,mirror,arm,stage,world,funds,letter):
    paid = []
    c = 1 if stage=="C" else price(arm)
    floor = {"C":2400,"D":320*c,"E":64*c}[stage]
    used = collections.Counter()
    start = funds

    def buy(part,n):
        nonlocal funds
        enforce(type(n) is int and n>0 and used[part]+n<=TEST,"length")
        enforce(funds-c*n>=floor,"reserved")
        funds -= c*n
        data = device.pair(key(stage,world,part),world,mirror,arm,used[part],n)
        paid.append([part,used[part],n,c,funds,block_hash(*data)])
        used[part] += n
        return data

    if stage=="C":
        act,buf,info = induce.compose(buy)
    elif stage=="D":
        act,buf,info = induce.change(letter,buy,start,c,arm!="one")
    else:
        act,buf,info = induce.review(letter,buy)
    result = dict(start=start,paid=paid,action=act,n=sum(used.values()),end=funds,
                  report=buf.decode(),evidence=info,Q=assess(device,world,mirror,buf))
    if stage=="E":
        result["later"] = final(device,world,mirror,buf)
    return result


def path(device,mirror,arm):
    c = live(device,mirror,arm,"C","stay",START,None)
    d,e = {},{}
    for w in D:
        s = live(device,mirror,arm,"D",w,c["end"],c["report"].encode())
        d[w] = s
        for next_world in (("mix","mixflip") if w=="mix" else (w,)):
            e[next_world] = live(device,mirror,arm,"E",next_world,s["end"],s["report"].encode())
    return dict(C=c,D=d,E=e)


def group(seed):
    device = Device(seed)
    return dict(seed=seed,views={
        name:{arm:path(device,i==1,arm) for arm in ARM} for i,name in enumerate(MIRRORS)
    })


def main(dest):
    with dest.open("x",encoding="ascii") as out:
        for seed in SEEDS:
            print(json.dumps(group(seed),ensure_ascii=True,separators=(",",":"),allow_nan=False),
                  file=out,flush=True)
            print("through",seed,flush=True)


if __name__=="__main__":
    main(Path(sys.argv[1]))

