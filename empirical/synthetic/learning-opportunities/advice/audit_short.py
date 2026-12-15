"""Reconstruct all individual actions without importing the policy or training code."""
import json
from pathlib import Path
from collections import Counter
import numpy as np
import torch
from audit import (COORD, HERE, SEEDS, draw, num, questions, read_weights, require, restore, setup,
                   sha, sha_arrays, shape, train_policy)

ROOT = HERE/"short_records"
FIX = {"fixed_x":[1,2],"fixed_y":[3,4],"rotate":[0,0]}
SHORT = 4096


def check(episode, record, tape, axis, h, ending, quota):
    menu,k,c,res,wires,b_try,t,perm = episode
    keys = sorted(record["histories"])
    n = len(menu)
    u = np.arange(n)%2
    a0,ar,b0,br,c0,cr = wires.T
    block = (res==2)&a0&b0
    at,bt = a0&ar,b0&~block&br
    # Two reviewers count distances and local changes from raw item indices.
    x,y = COORD[menu].transpose(2,0,1)-11
    if axis=="Y":
        x,y = y,x
    label = 17*x+k[:,None]*y>=c[:,None]
    diff = np.array([label[:,z:z+1]!=label[:,z+1:z+3] for z in (0,3,6)])
    dist = [np.abs(COORD[menu[:,z:z+1]]-COORD[menu[:,z+1:z+3]]) for z in (0,3,6)]
    a_score = np.sum((h[menu[:,0:1]]-h[menu[:,1:3]])**2,axis=-1)
    def best(m):
        return np.where(m[:,0]==m[:,1],u,(m[:,1]>m[:,0]).astype(int))
    ix = np.arange(n)
    a = best(a_score)
    av = np.where(at, diff[0,ix,a],-1)
    rules = np.array([u]+[best(sign*dist[1][:,:,j]) for j in (0,1) for sign in (1,-1)])
    at_c = np.sum((dist[2]-dist[0][ix,a][:,None])**2,axis=-1)
    all_tapes = tape[("end_" if ending else "start_")+axis]
    for pos,key in enumerate(keys):
        policy = FIX[key] if key in FIX else record["lessons"][key]["policy"]
        length = 0 if key in FIX or ending else (n if key.startswith("long_") else SHORT)
        b = np.where(av<0,u,np.where(av==0,rules[policy[0]],rules[policy[1]]))
        b[:length] = b_try[:length]
        bv = np.where(bt,diff[1,ix,b],-1)
        bt_c = np.sum((dist[2]-dist[1][ix,b][:,None])**2,axis=-1)
        estimates = np.where(at_c<=bt_c,av[:,None],bv[:,None])
        v = np.where(at&bt,best(estimates),u)
        request = np.ones(n,dtype=bool)
        arm = key.removeprefix("long_")
        attempt = arm in ("trial","shuffle")
        if arm in ("notice","if_changed","trial","shuffle"):
            request[:length] = v[:length]!=u[:length]
        if arm in ("both","quota"):
            request[:length] = (at&bt)[:length]
            if arm=="quota":
                request[:length] &= quota[:length]==0
        chosen = np.where((ix<length)&(t==0)&attempt,u,v)
        out = np.where(c0,diff[2,ix,chosen],-1)
        post = request & c0
        require(np.array_equal(all_tapes[pos],np.stack([b,chosen,post,out])), key,"decisions")
        if length:
            use = slice(length)
            valid = (post&cr)[use]
            z = np.where(valid,1 if arm=="notice" else 2*out[use]-1,0)
            if attempt:
                z *= 2*t[use]-1
            if key=="shuffle":
                z[valid] = z[[j for j in perm if j<length and valid[j]]]
            require(np.array_equal(tape[axis+"_"+key],z),"credit",key)
            choices = [[num(z[(av[use]==bit)&(b[use]==d[use])]) for d in rules] for bit in (0,1)]
            train_policy(choices,record["lessons"][key])
        intervals = [("end",slice(None))] if ending else [("early",slice(SHORT)),("middle",slice(SHORT,None))]
        for slot,region in intervals:
            row = record["histories"][key][slot]
            shape(row,wires[region],res[region],block[region],u[region],chosen[region],out[region],
                  request[region])
            require(row["c_paid"]==num(post[region]) and
                    row["app_postage"]==num((post&(ix>=length))[region]),"postage")
            ob,ov,op,oy = all_tapes[keys.index("trial")]
            cnt = lambda truth:num(truth[region])
            costs = dict(b_changed=cnt(b!=ob),c_changed=cnt(chosen!=ov),
                         more=cnt((out==1)&(oy!=1)),fewer=cnt((out!=1)&(oy==1)),
                         pay_new=cnt(post&(op==0)),pay_saved=cnt(~post&(op==1)))
            require(row["vs_trial"]==costs and row["fewer_switches"]==cnt((ov!=u)&(chosen==u))
                    and row["changed_from_b_default"]==cnt((b!=u)&(chosen==u)),key,"matched")


@torch.no_grad()
def verify():
    summary = json.loads((ROOT/"outcome.json").read_text())
    counts = [Counter(),Counter()]
    for seed in [*SEEDS,*range(615301,615307)]:
        folder = HERE.parent/("fits" if seed in SEEDS else "handoff/fits")
        w = read_weights(folder/f"{seed}.npz",seed)
        h = restore(w,"teach")(questions()[0])[2].double().numpy()
        r = summary["results"][str(seed)]
        raw = ROOT/f"{seed}.npz"
        require(sha(raw)==r["trace"],seed,"digest")
        with np.load(raw,allow_pickle=False) as tape:
            for test in (False,True):
                pool = w["order"][475:] if test else w["order"][400:475]
                scene = draw(seed+6000,test,pool)
                q = np.random.default_rng(6159000+seed+10000*test).integers(10,size=len(scene[0]))
                require(sha_arrays(*scene,q)==r["end" if test else "start"],seed,"draws")
                for axis in "XY":
                    check(scene,r["rows"][axis],tape,axis,h,test,q)
        def found(name,phase=("early","middle","end")):
            return sum(x["histories"][name][i]["found"] for x in r["rows"].values() for i in phase)
        a = found("trial")
        v = dict(S1=a>found("long_trial"),
                 S2=all(a>found(z) for z in ("report","shuffle")),
                 S3=all(a>found(z) for z in ("if_changed","both","quota","notice")),
                 S4=all(found("notice",["end"])>found(z,["end"]) for z in FIX))
        require(v==r["verdict"],seed,"grade")
        counts[int(seed not in SEEDS)].update(v)
        print("verified",seed,flush=True)
    total = {k:[c[k] for c in counts] for k in counts[0]}
    require(total==summary["counts"] and {k:(min(v)>=4 and sum(v)>=9) for k,v in total.items()}
            ==summary["passed"],"criteria")


if __name__=="__main__":
    setup()
    verify()
