"""Frozen equal-horizon comparison, including a report of change alone."""
from pathlib import Path
import argparse
import json
import sys

import numpy as np
import torch

import run_trial as k
from network import SEEDS, questions, read_weights, require, restore, setup, sha, write_json

HERE = Path(__file__).resolve().parent
SPLIT = 4096
ALL = tuple(SEEDS)+tuple(range(615301,615307))
SPECS = ("report", "if_changed", "trial", "shuffle", "notice", "both", "quota")
LATE = ("report","if_changed","trial")
FIXED = {"rotate":[0,0], "fixed_x":[1,2], "fixed_y":[3,4]}


@torch.no_grad()
def hidden(seed):
    folder = HERE.parent/("fits" if seed in SEEDS else "handoff/fits")
    weights = folder/f"{seed}.npz"
    require(sha(weights)==json.loads((folder/f"{seed}.json").read_text())["weights"],"weights")
    z = read_weights(weights,seed)
    h = restore(z,"teach")(questions()[0])[2].double().numpy()
    return h,z["order"]


def relative(here, other):
    b,c,post,val = here
    bz,cz,pz,ref = other
    return dict(b_changed=k.number(b!=bz), c_changed=k.number(c!=cz),
                more=k.number((val==1)&(ref!=1)), fewer=k.number((val!=1)&(ref==1)),
                pay_new=k.number(post&~pz), pay_saved=k.number(pz&~post))


def receipts(env, axis, h, t, perm, quota):
    state, money, u, a, ab, rules = k.prepare(env,axis,h)
    draw = env.draw
    v,bb = k.propose(env,axis,state,a,ab,draw,u)
    switch, two = v!=u,(ab>=0)&(bb>=0)
    require(np.all(~switch | two),"wrong gate")
    rows = {}
    for proposal in SPECS:
        for length in ([SPLIT,k.TRAIN] if proposal in LATE else [SPLIT]):
            sl = slice(length)
            key = proposal if length==SPLIT else "long_"+proposal
            if proposal=="shuffle":
                trial = rows["trial"]
                votes = k.permuted(trial["votes"],perm)
                rows[key] = {**trial,"votes":votes,
                             "lesson":k.learn(rules[sl],ab[sl],draw[sl],votes)}
                continue
            use = np.where(t==1,v,u) if proposal=="trial" else v
            request = {"report":np.ones_like(two),"trial":switch,"if_changed":switch,
                       "notice":switch,"both":two,"quota":two&(quota==0)}[proposal]
            paid, funds = k.delivered(state,money,request,env.reserve)
            outcome, sent = k.at_site(env,axis,paid,2,use)
            if proposal=="notice":
                votes = (sent[sl]>=0).astype(int)
            else:
                votes = np.where(sent[sl]>=0,2*sent[sl]-1,0)
                if proposal=="trial":
                    votes *= 2*t[sl]-1
            lesson = k.learn(rules[sl],ab[sl],draw[sl],votes)
            rows[key] = dict(votes=votes,lesson=lesson,b=draw[sl],c=use[sl],real=outcome[sl],
                             status=paid[sl],money=funds[sl])
    return rows


def stage(env, axis, h, lessons, phase):
    state, money, u, a, ab, rules = k.prepare(env,axis,h)
    blocks, tapes = {}, {}
    changed = {}
    for key in (*lessons,*FIXED):
        if key in lessons:
            learn = lessons[key]
            policy = learn["lesson"]["policy"]
        else:
            policy = FIXED[key]
        # In the exploration interval use only actions actually taken there.
        # Evaluate the learned policy from its own first application onward.
        n = len(learn["votes"]) if phase=="start" and key in lessons else 0
        b = k.decide(rules[n:],ab[n:],policy)
        if n:
            b = np.concatenate((learn["b"],b))
        v, _ = k.propose(env,axis,state,a,ab,b,u)
        status, funds = state, money
        if n:
            v = np.concatenate((learn["c"],v[n:]))
            status = np.concatenate((learn["status"],state[n:]))
            funds = np.concatenate((learn["money"],money[n:]))
        y, _ = k.at_site(env,axis,status,2,v)
        if n:
            require(np.array_equal(y[:n],learn["real"]), "exploration drift")
        post = np.isin(status[:,2],("+","x"))
        tapes[key] = np.stack([b,v,post,y])
        if phase=="start":
            intervals = {"early":slice(0,SPLIT),"middle":slice(SPLIT,None)}
        else:
            intervals = {"end":slice(None)}
        blocks[key] = {}
        for slot,ix in intervals.items():
            row = k.totals(status[ix],funds[ix],env.reserve[ix],y[ix],v[ix],u[ix])
            row["c_paid"] = k.number(post[ix])
            row["app_postage"] = (row["c_paid"] if
                                  (key in FIXED or phase=="end" or
                                   (slot=="middle" and not key.startswith("long_"))) else 0)
            row["changed_from_b_default"] = k.number((b[ix]!=u[ix]) & (v[ix]==u[ix]))
            blocks[key][slot] = row
        changed[key] = v!=u
    for key in tapes:
        for slot,ix in intervals.items():
            def take(name):
                b,v,post,y = tapes[name][:,ix]
                return b,v,post.astype(bool),y
            blocks[key][slot]["vs_trial"] = relative(take(key),take("trial"))
            blocks[key][slot]["fewer_switches"] = k.number(changed["trial"][ix]&~changed[key][ix])
    rows = np.stack([tapes[k] for k in sorted(tapes)])
    return blocks,rows.astype("i1")


def run(seed,root):
    h,order = hidden(seed)
    results = {}
    raw = {}
    start,t,perm = k.situation(seed+6000,order[400:475],False)
    end,t2,perm2 = k.situation(seed+6000,order[475:],True)
    quota = np.random.default_rng(6159000+seed).integers(10,size=k.TRAIN)
    quota2 = np.random.default_rng(6159000+seed+10000).integers(10,size=k.TEST)
    for axis in k.AXES:
        learning = receipts(start,axis,h,t,perm,quota)
        before, raw["start_"+axis] = stage(start,axis,h,learning,"start")
        after, raw["end_"+axis] = stage(end,axis,h,learning,"end")
        for key in learning:
            raw[axis+"_"+key] = learning[key]["votes"].astype("i1")
        results[axis] = dict(lessons={key:r["lesson"] for key,r in learning.items()},
                             histories={key:{**before[key],**after[key]} for key in sorted(before)})
    path = root/f"{seed}.npz"
    with path.open("xb") as f:
        np.savez_compressed(f,**raw)
    def found(key,area=("early","middle","end")):
        return sum(results[a]["histories"][key][slot]["found"] for a in k.AXES for slot in area)
    def last(key):
        return found(key,("end",))
    verdict = dict(S1=found("trial")>found("long_trial"),
                   S2=found("trial")>max(found("report"),found("shuffle")),
                   S3=found("trial")>max(map(found,("if_changed","notice","both","quota"))),
                   S4=last("notice")>max(map(last,FIXED)))
    return dict(rows=results,verdict=verdict,trace=sha(path),
                start=k.digest(*start,t,perm,quota),end=k.digest(*end,t2,perm2,quota2))


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    setup()
    require(np.__version__=="2.4.6" and
            sha(HERE/"SHORT.zh.md")=="c379471736c3cd5b1999ea47aff06b35b6845f7b23d19c5d1c45cd2bd0f640cc"
            and sha(Path(k.__file__))=="726a530dbeccbeae04123d3bf43b8fd60dfde22c64ee9eca646c87e5b6826911"
            and sha(Path(k.prev.__file__))==k.ORIGINAL, "protocol")
    args.output.mkdir(parents=True,exist_ok=False)
    records={}
    for seed in ALL:
        records[str(seed)]=row=run(seed,args.output)
        print(seed,row["verdict"],flush=True)
    keys = ("S1","S2","S3","S4")
    counts = {key:[sum(records[str(s)]["verdict"][key] for s in batch)
                   for batch in (ALL[:6],ALL[6:])] for key in keys}
    write_json(args.output/"outcome.json",dict(results=records,counts=counts,
                                                passed={k:sum(v)>=9 and min(v)>=4 for k,v in counts.items()}))
    print(counts)
