"""Only requested reviews and one realized outcome per trial. PLAN.zh.md fixes every arm."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"next-learner"))
import run as prev
from network import SEEDS, require, setup, sha, write_json

SPEC = "209e56f776f948434bd933300cac77987ccea0e80157bc99e43d084aebfc92cf"
ORIGINAL = "a6e4f79061f026c9b3ac5ddc08ed47cb00093e035288e1812df88237a57ffc79"
ARMS = ("report", "if_changed", "trial", "shuffle", "all_trial")
AXES = ("X", "Y")
TRAIN, TEST = 32768, 16384


def number(x):
    return int(np.count_nonzero(x))


def digest(*arrays):
    h = hashlib.sha256()
    for a in arrays:
        h.update(a.astype("<i4").tobytes())
    return h.hexdigest()


def situation(s, pool, testing):
    n = TEST if testing else TRAIN
    rng = np.random.default_rng(6155000+2*(s-615101)+int(testing))
    menus = np.empty((n, 3, 3), dtype=int)
    residues = prev.RAW.sum(1) % 23
    for i in range(n):
        while True:
            q = rng.choice(pool, 9, replace=False)
            r = residues[q]
            if all(r[m] != r[m+1] and r[m] != r[m+2] and r[m+1] != r[m+2] for m in (0,3,6)):
                menus[i] = q.reshape(3,3)
                break
    slope = 2*rng.integers(15,size=n)-14 if testing else 2*rng.integers(16,size=n)-15
    env = prev.Situation(menus, slope, rng.integers(-128,129,size=n), 1+rng.integers(2,size=n),
                         rng.integers(8,size=(n,3,2)) != 0, rng.integers(2,size=n))
    coin = rng.integers(2,size=n)
    perm = rng.permutation(n)
    return env, coin, perm


def at_site(env, axis, status, stage, choice):
    """Use the local convention solely to evaluate a *selected*, delivered request."""
    if axis == "Y":
        m = env.menus
        env = env._replace(menus=(m%23)*23+m//23)
    return prev.measure(env, status, stage, choice)


def alternatives(menu, default):
    d = np.abs(prev.RAW[menu[:, 1:]] - prev.RAW[menu[:, :1]])
    rules = [default]
    for j in (0, 1):
        for scale in (1,-1):
            rules.append(prev.pick(scale*d[:,:,j],default))
    return np.column_stack(rules)


def learn(rules, a, action, signal):
    """Rules see the received first bit, the current menu and this arm's votes only."""
    ballots = np.where(rules == action[:,None], signal[:,None], 0)
    table = [ballots[a==bit].sum(axis=0).tolist() for bit in (0,1)]
    return dict(votes=table, policy=[int(np.argmax(r)) for r in table])


def decide(rules, a, policy):
    return np.choose(a+1, [rules[:,0], rules[:,policy[0]],rules[:,policy[1]]])


def permuted(scores, permutation):
    n = len(scores)
    result = scores.copy()
    order = permutation[permutation<n]
    chosen = order[scores[order]!=0]
    result[scores!=0] = scores[chosen]
    require(np.array_equal(result==0, scores==0) and int(result.sum())==int(scores.sum()),
            "shuffle lost a vote")
    return result


def delivered(status, base_money, ask, reserve):
    actual = status.copy()
    paid = np.isin(status[:,2], ("+","x"))
    saved = paid & ~ask
    money = base_money + saved
    actual[~ask & (actual[:,2]!="-"),2] = "."
    require(np.all(money>=reserve), "reserve")
    return actual, money


def totals(status, money, reserve, measured, enacted, base):
    n = len(money)
    postage = np.isin(status, ("+","x")).sum(axis=1)
    charged = (status!="-").sum(axis=1)
    require(np.all(7 == postage+charged+money), "payment")
    return dict(n=n, dispatch=3*n, measured=int(charged.sum()), postage=int(postage.sum()),
                refused=number(status=="r"), retained=int(money.sum()), protected=int(reserve.sum()),
                c_reply=number(status[:,2]=="+"), changed=number(enacted!=base),
                found=number(measured==1), found_r2=number((measured==1)&(reserve==2)))


def prepare(env, axis, h):
    state, funds = prev.payments(env)
    base = np.arange(len(funds))%2
    a = prev.farthest(h, env.menus[:,0], base)
    _, ab = at_site(env, axis, state, 0, a)
    rules = alternatives(env.menus[:,1],base)
    return state, funds, base, a, ab, rules


def propose(env, axis, state, a, ab, b, base):
    _, bb = at_site(env, axis, state, 1, b)
    v = prev.later(env.menus[:,2],prev.pairs(env.menus[:,0],a),ab,
                   prev.pairs(env.menus[:,1],b),bb,base)
    require(np.all((v==base) | ((ab>=0)&(bb>=0)&(ab!=bb)&(env.reserve==1))),
            "impossible switch")
    return v, bb


def train(env, coin, perm, axis, h):
    state, funds, base, a, ab, rules = prepare(env, axis, h)
    b = env.draw
    v, bb = propose(env, axis, state, a, ab, b, base)
    changes = v!=base
    votes, stat, obs = {}, {}, {}
    for name in ARMS:
        if name=="shuffle":
            votes[name] = permuted(votes["trial"], perm)
            stat[name] = dict(stat["trial"])
            continue
        trial = name in ("trial","all_trial")
        ask = changes if name in ("if_changed","trial") else np.ones(TRAIN,dtype=bool)
        actual = np.where(coin==1,v,base) if trial else v
        paid, money = delivered(state, funds, ask, env.reserve)
        reward, post = at_site(env,axis,paid,2,actual)
        require(np.array_equal(post>=0,(state[:,2]=="+")&ask), "receipt")
        credit = np.where(post>=0, 2*post-1, 0)
        votes[name] = credit*(2*coin-1) if trial else credit
        stat[name] = totals(paid,money,env.reserve,reward,actual,base)
        stat[name]["votes"] = number(credit)
        stat[name]["receipt_hash"] = digest(actual,reward,post)
        obs[name] = reward
    require(np.array_equal(obs["trial"],obs["all_trial"]) and
            np.array_equal(obs["report"],obs["if_changed"]), "unequal physical arms")
    require(np.all((obs["trial"]==obs["report"]) | (changes & (coin==0))), "trial timing")
    lessons = {}
    for name in ARMS:
        learning = learn(rules, ab, b, votes[name])
        prefix = (permuted(votes["trial"][:4096],perm) if name=="shuffle" else votes[name][:4096])
        learning["prefix"] = learn(rules[:4096], ab[:4096], b[:4096], prefix)
        lessons[name] = learning
    dif = dict(gained=number((obs["trial"]==1)&(obs["report"]!=1)),
               lost=number((obs["trial"]!=1)&(obs["report"]==1)))
    return dict(arms=stat, learned=lessons, would_switch=number(changes),
                declined=number(changes&(coin==0)), trial_vs_report=dif,
                exposure=digest(a,ab,b,bb,v)), np.stack([a,ab,bb,v,obs["trial"],obs["report"]])


def evaluate(env, axis, h, learned, other):
    state, funds, base, a, ab, rules = prepare(env, axis, h)
    cases = {k:v["policy"] for k,v in learned.items()}
    cases.update({"short_"+k:v["prefix"]["policy"] for k,v in learned.items()})
    cases.update(rotate=[0,0], fixed_x=[1,2], fixed_y=[3,4],
                 foreign=other["trial"]["policy"],late=cases["trial"])
    result, runs = {}, {}
    for key, rule in cases.items():
        b = decide(rules, ab, rule)
        v, bb = propose(env, axis, state, a, ab, b, base)
        if key=="late":
            v = prev.later(env.menus[:,2],prev.pairs(env.menus[:,0],a),ab,
                           prev.pairs(env.menus[:,1],b),bb*0-1,base)
            require(np.array_equal(v,base), "late leak")
        reward, _ = at_site(env,axis,state,2,v)
        result[key] = totals(state,funds,env.reserve,reward,v,base)
        runs[key] = np.stack([b,v,reward])
    for name, row in runs.items():
        record = runs["trial"]
        result[name]["vs_trial"] = dict(changed_b=number(row[0]!=record[0]),
                                         changed_c=number(row[1]!=record[1]),
                                         gained=number((row[2]==1)&(record[2]!=1)),
                                         lost=number((record[2]==1)&(row[2]!=1)))
    return dict(arms=result, order=list(runs), first=digest(a,ab)), np.stack(list(runs.values()))


def grades(rows):
    def total(name, stage="testing"):
        return sum(rows[stage][ax]["arms"][name]["found"] for ax in AXES)
    x = rows["testing"]["X"]["arms"]
    return {"K1":x["fixed_x"]["found"]>x["rotate"]["found"],
            "K2":total("trial")>max(map(total,["rotate","report","shuffle"])),
            "K3":total("trial")>max(map(total,["fixed_x","fixed_y","foreign"])),
            "K4":total("trial")+total("trial","training") > total("report")+total("report","training")}


def run_one(seed, out):
    order, views = prev.views(seed)
    h = views["hidden"]
    training = situation(seed, order[400:475], False)
    testing = situation(seed, order[475:], True)
    result = dict(training={},testing={},train_hash=digest(*training[0], *training[1:]),
                  test_hash=digest(*testing[0], *testing[1:]))
    records = {}
    for axis in AXES:
        row, tape = train(*training,axis,h)
        result["training"][axis] = row
        records["train_"+axis] = tape.astype("i1")
    for axis, other in [("X","Y"),("Y","X")]:
        row, tape = evaluate(testing[0],axis,h,result["training"][axis]["learned"],
                             result["training"][other]["learned"])
        result["testing"][axis] = row
        records["test_"+axis] = tape.astype("i1")
    target = out/f"{seed}.npz"
    with target.open("xb") as f:
        np.savez_compressed(f,**records)
    result.update(trace=sha(target), verdict=grades(result))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    setup()
    require(sha(HERE/"PLAN.zh.md")==SPEC and sha(Path(prev.__file__))==ORIGINAL, "protocol")
    require(np.__version__ == "2.4.6","numpy version")
    args.output.mkdir(parents=True,exist_ok=False)
    runs = {}
    for seed in SEEDS:
        runs[str(seed)] = result = run_one(seed,args.output)
        print(seed,result["verdict"],flush=True)
    count = {k:sum(row["verdict"][k] for row in runs.values()) for k in result["verdict"]}
    write_json(args.output/"results.json",dict(results=runs,counts=count,
                                               passed={k:v>=5 for k,v in count.items()}))
