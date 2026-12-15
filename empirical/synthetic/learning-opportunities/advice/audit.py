"""Second implementation. Recreate menus, every observed decision, both possible B
continuations, and the subset informative about C. No training or calls to run_trial."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
import torch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"inward"))
from network import P, SEEDS, questions, read_weights, require, restore, setup, sha, write_json

COORD = np.array([divmod(i,P) for i in range(P**2)])
RES = COORD.sum(1)%P
NAMES = ["report", "if_changed", "trial", "shuffle", "all_trial"]


def sha_arrays(*arrays):
    stream = b"".join(x.astype("<i4").tobytes() for x in arrays)
    return hashlib.sha256(stream).hexdigest()


def draw(seed, test, pool):
    count = 16384 if test else 32768
    r = np.random.default_rng(6155000+2*(seed-615101)+int(test))
    selections = []
    while len(selections)<count:
        pick = r.choice(pool, size=9, replace=False)
        if all(len(set(RES[pick[k:k+3]]))==3 for k in (0,3,6)):
            selections.append(pick)
    menus = np.asarray(selections)
    k = 2*r.integers(16-int(test), size=count) - 15 + int(test)
    c = r.integers(-128,129,count)
    res = r.integers(2,size=count)+1
    line = r.integers(8,size=(count,6)) > 0
    explore, adopt = r.integers(2,size=count), r.integers(2,size=count)
    order = r.permutation(count)
    return menus,k,c,res,line,explore,adopt,order


def num(mask):
    return int(mask.sum())


def shape(summary, lines, reserve, b_refusal, v, act, outcomes, ask):
    n = len(reserve)
    tests = num(lines[:,::2])
    postage = tests - num(b_refusal) - num(lines[:,4]&~ask)
    expect = dict(n=n,dispatch=3*n,measured=tests,postage=postage,retained=7*n-postage-tests,
                  refused=num(b_refusal),protected=num(reserve),c_reply=num(lines[:,4]&lines[:,5]&ask),
                  changed=num(act!=v),found=num(outcomes>0),found_r2=num((outcomes>0)&(reserve==2)))
    require(all(summary[k]==x for k,x in expect.items()),"payment or totals",expect,summary)


def train_policy(ballots, scores):
    # Independently enumerate the 25 joint policies, scoring only exposures to the
    # actual choices. The preorder selects the same pair as independent argmax.
    values = np.array([[a+b for b in ballots[1]] for a in ballots[0]])
    best = list(map(int, divmod(int(values.argmax()),5)))
    require(best==scores["policy"] and ballots==scores["votes"],"policy",scores,ballots)


def run_axis(r, tape, obs, scene, axis, test, ceiling):
    menus,k,c,res,lines,b,t,perm = scene
    n = len(c)
    u = np.arange(n)%2
    a0,ar,b0,br,c0,cr = lines.T
    refuse_b = (res==2)&a0&b0
    at,bt,ct = a0&ar, b0&~refuse_b&br, c0&cr
    always = np.ones(n,dtype=bool)
    # The auditor can look at all menus. No such table is passed to the learner.
    x,z = COORD[menus].transpose(2,0,1)-11
    if axis=="Y":
        x,z = z,x
    local = (17*x+k[:,None]*z >= c[:,None]).reshape(n,3,3)
    diff = local[:,:,1:] != local[:,:,:1]
    take = lambda stage,j: diff[np.arange(n),stage,j.astype(int)].astype(int)
    aa = obs[menus[:,0:1]] - obs[menus[:,1:3]]
    l0,l1 = (aa*aa).sum(-1).T
    a = np.where(l0==l1,u,l1>l0)
    av = np.where(at,take(0,a),-1)
    d = np.abs(COORD[menus[:,3:4]]-COORD[menus[:,4:6]])
    rules = np.stack([u]+[np.where(d[:,0,j]==d[:,1,j],u,
                                    sign*(d[:,1,j]-d[:,0,j])>0)
                          for j in (0,1) for sign in (1,-1)])
    # Locate the closest actual example for each of C's two comparisons.
    ad = np.abs(COORD[menus[:,0]]-COORD[menus[np.arange(n),a+1]])
    cd = np.abs(COORD[menus[:,6:7]]-COORD[menus[:,7:9]])
    ca = ((ad[:,None]-cd)**2).sum(-1)
    def continue_as(act):
        bb = np.where(bt,take(1,act),-1)
        cb = ((d[np.arange(n),act][:,None]-cd)**2).sum(-1)
        model = np.where(ca<=cb, av[:,None], bb[:,None])
        altered = at&bt&(model[:,0]!=model[:,1])
        return np.where(altered,model[:,1],u),bb
    def actual(act):
        return np.where(c0,take(2,act),-1)
    stage = "testing" if test else "training"
    current = r[stage][axis]
    log = tape[("test_" if test else "train_")+axis]
    require(np.all(~(refuse_b&bt)),"refusal")
    def policy(which):
        return np.where(av<0,u,np.where(av==0,rules[which[0]],rules[which[1]]))
    if not test:
        v,bb = continue_as(b)
        trial = np.where(t==1,v,u)
        changed = u!=v
        require(sha_arrays(a,av,b,bb,v)==current["exposure"],"first decisions")
        require(np.array_equal(log,np.stack([a,av,bb,v,actual(trial),actual(v)])),"training tape")
        require(current["would_switch"]==num(changed) and current["declined"]==num(changed&(t==0)),
                "training movements")
        require(np.all((res==1)|~changed), "switched without funds")
        credit = {}
        for name in NAMES:
            experiment = name not in ("report","if_changed")
            action = trial if experiment else v
            requested = always if name in ("report","all_trial") else changed
            paid = requested&ct
            received = np.where(paid,actual(action),-1)
            vote = np.where(paid,2*received-1,0)
            if experiment:
                vote *= 2*t-1
            credit[name] = vote
            summary = current["arms"][name]
            shape(summary,lines,res,refuse_b,u,action,actual(action),requested)
            require(summary["votes"]==num(paid) and
                    summary["receipt_hash"]==sha_arrays(action,actual(action),received),"receipt")
            for size in (4096,n):
                points = vote[:size].copy()
                if name=="shuffle":
                    seq = [j for j in perm if j<size and vote[j]!=0]
                    points[points!=0] = vote[seq]
                ballots = [[num(points[(av[:size]==i)&(b[:size]==choice[:size])])
                            for choice in rules] for i in [0,1]]
                scores = current["learned"][name]
                train_policy(ballots,scores if size==n else scores["prefix"])
        # Counterfactual check of postage bias. No knowledge of C's alternative action.
        no_return_loss = np.where(c0&changed,(2*t-1)*(2*actual(trial)-1),0)
        positive_only = np.where((actual(trial)>0),credit["trial"],0)
        def totals(s):
            return [[num(s[(av==i)&(b==choice)]) for choice in rules] for i in (0,1)]
        opportunities = [dict(changes=num(changed&(t==val)), delivered=num(changed&(t==val)&ct),
                              positive=num(changed&(t==val)&ct&(actual(trial)>0))) for val in (0,1)]
        return dict(by_coin=opportunities,all_returns=np.argmax(totals(no_return_loss),axis=1).tolist(),
                    positive_only=np.argmax(totals(positive_only),axis=1).tolist(),
                    prefix=[num(actual(choice)[:4096]==1) for choice in (v,trial)])
    require(sha_arrays(a,av)==current["first"],"first letter")
    both = np.array([actual(continue_as(np.full(n,i))[0]) for i in [0,1]])
    can_change = both[0]!=both[1]
    mean = num((both[0]==1)&(both[1]==1))
    learned = r["training"][axis]["learned"]
    alt = r["training"]["Y" if axis=="X" else "X"]["learned"]
    policies = {k:v["policy"] for k,v in learned.items()}
    policies.update({"short_"+k:v["prefix"]["policy"] for k,v in learned.items()})
    policies.update(rotate=[0,0],fixed_x=[1,2],fixed_y=[3,4],foreign=alt["trial"]["policy"],
                    late=learned["trial"]["policy"])
    test_stats = dict(common=mean,scope=num(can_change),success={})
    require(set(policies)==set(current["order"])==set(current["arms"]),"keys")
    for j,key in enumerate(current["order"]):
        step = policy(policies[key])
        v = u if key=="late" else continue_as(step)[0]
        pay = actual(v)
        require(np.array_equal(log[j],np.stack([step,v,pay])), "testing",axis,key)
        summary = current["arms"][key]
        shape(summary,lines,res,refuse_b,u,v,pay,always)
        if key!="late":
            hits = num((pay==1)&can_change)
            test_stats["success"][key] = hits
            require(mean+hits==summary["found"],"effect partition")
        ref = log[current["order"].index("trial")]
        require(summary["vs_trial"]==dict(changed_b=num(step!=ref[0]),changed_c=num(v!=ref[1]),
                gained=num((pay>0)&(ref[2]!=1)),lost=num((pay!=1)&(ref[2]>0))), "flow")
    # Check the separately produced 25-rule and pointwise bounds before accepting them.
    rows=np.arange(n)
    envelope=[int(sum(both[policy([i,j]),rows]>0)) for i in range(5) for j in range(5)]
    require(envelope==ceiling["all"] and max(envelope)==ceiling["menu"] and
            mean+num(can_change)==ceiling["free"],"post-hoc bound",axis)
    for label in ("all_returns","positive_only"):
        action = policy(r["sensitivity"][axis][label])
        v,_ = continue_as(action)
        test_stats["success"][label] = num((actual(v)>0)&can_change)
    return test_stats


@torch.no_grad()
def verify(root):
    summary = json.loads((root/"results.json").read_text())
    extra,counts = {},Counter()
    for seed in SEEDS:
        r = summary["results"][str(seed)]
        upper=json.loads((HERE/"ceiling.json").read_text())[str(seed)]["original"]["sites"]
        wt = HERE.parent/"fits"/f"{seed}.npz"
        weights = read_weights(wt,seed)
        h = restore(weights,"teach")(questions()[0])[2].double().numpy()
        require(sha(root/f"{seed}.npz")==r["trace"],"receipt digest")
        out = {}
        with np.load(root/f"{seed}.npz",allow_pickle=False) as records:
            for test in (False,True):
                pool = weights["order"][475:] if test else weights["order"][400:475]
                scene = draw(seed,test,pool)
                require(sha_arrays(*scene)==r["test_hash" if test else "train_hash"],"schedule")
                reports = {axis:run_axis(r,records,h,scene,axis,test,upper[axis]) for axis in ("X","Y")}
                out["test" if test else "train"] = reports
                if not test:
                    r["sensitivity"] = reports
        extra[str(seed)] = out
        def amount(name,stage="testing",axes="XY"):
            return sum(r[stage][ax]["arms"][name]["found"] for ax in axes)
        value = amount("trial")
        grades = dict(K1=amount("fixed_x",axes="X")>amount("rotate",axes="X"),
                      K2=all(value>amount(k) for k in ("rotate","report","shuffle")),
                      K3=all(value>amount(k) for k in ("fixed_x","fixed_y","foreign")),
                      K4=value+amount("trial","training")>amount("report")+amount("report","training"))
        require(grades==r["verdict"],"verdict")
        counts.update(grades)
        print("verified",seed,grades,flush=True)
    require(dict(counts)==summary["counts"] and
            {k:v>=5 for k,v in counts.items()}==summary["passed"],"tally")
    return extra


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    args = ap.parse_args()
    setup()
    write_json(args.output, verify(HERE/"recorded"))
