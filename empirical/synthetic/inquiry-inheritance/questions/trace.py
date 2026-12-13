"""Retrospective only. Locate losses between invention, validation and delivery.

Use the D who sees the first change before the three endings diverge.
At the already incurred cost of that D, measure the proposed column even
if D rejected it. Withheld truth is available only to the evaluator.
This is a diagnostic, not a new decision rule or an achievable score.
"""
from collections import Counter
import gzip
import json
from pathlib import Path
from testbed import old, HERE
from run import np, learn
from decide import eligible, path, first, need, S, ARMS


def reconstruct(r, world, m, step, arm):
    """Fit solely to the purchased rows. Record the selected candidate before confirmation."""
    t = step["inquiry"]
    if "study" not in t:
        return None
    slots = list(map(int,t["study"]))
    board = world.paid(step["stage"],m)
    x,y = board("study",len(slots),np.array(slots))
    need("".join("+" if v==1 else "-" for v in y)==t["observed"],"signs")
    wire = json.dumps(r["lexicon"][step["received"]],separators=(",",":")).encode()
    _,new,pivot,meta = learn.propose(wire,x,y,"seek")
    need(meta==t["fit"], "not the proposed column")
    sent = learn.pack(new)
    adopted = step["action"]=="new"
    if adopted:
        need(r["lexicon"][step["letter"]]==json.loads(sent), "fake delivery")
    cue = pivot[2][1] if pivot and pivot[0]==3 and pivot[2][0]==1 else None
    u = step["use"]
    count = sum(bool(v) for _,_,v in t["confirm"]["steps"])
    layout = world.inputs(step["stage"],"act",m)[:,0]
    mean = world.reveal(layout,world.deck(step["stage"],"act")[1][:,0],m)[1]
    raw = learn.reader(layout)(new)
    p = old.effective(raw,u["r"],"cover")[0]
    advantage = old.quality(p,mean) - u["ceiling"]
    good = bool(u["oldSplit"]==0 and np.any(p[::2]!=p[1::2]) and advantage>.05)
    if adopted:
        need(abs(old.quality(p,mean)-u["quality"])<1e-12,"counterfactual mismatch")
    return dict(arm=arm, seed=r["seed"], actual=step["action"], cue=cue, read=count,
                true_cue=r["gates"][int(m=="twice")], adopted=adopted, qualified=good,
                margin=advantage, proposed=json.loads(sent))


def diagnose(rows):
    results = {}
    same = 0
    for r in rows:
        if not eligible(r):
            continue
        branch = old.field.Field(old.lab.Bench(r["seed"]))
        a,b = (path(r,"split",name)[0]["inquiry"] for name in ("cover","plain"))
        for k in ("diagnose","study","observed","fit"):
            need(a.get(k)==b.get(k),"unmatched pre-confirmation experience")
        same += 1
        for arm in ARMS:
            if arm in ("copyE","copyOld"):
                continue
            c = path(r,"twice",arm)
            for i,m in enumerate(("split","twice")):
                key = c[i]["stage"]+"/"+arm
                records = results.setdefault(key, [])
                item = reconstruct(r,branch,m,c[i],arm)
                if item:
                    records.append(item)
        branch.deck.cache_clear()
        branch.base.deck.cache_clear()
    out = {}
    for k,items in results.items():
        match = [t for t in items if t["cue"]==t["true_cue"]]
        good = [t for t in match if t["qualified"]]
        rej = [t for t in good if not t["adopted"]]
        out[k] = dict(study=len(items), matched=len(match),
                      confirm=sum(t["read"]>0 for t in match),
                      transmitted=sum(t["adopted"] for t in match),
                      would_exceed=len(good),
                      both=sum(t["adopted"] for t in good),
                      withheld=[t["seed"] for t in rej],
                      no_read=sum(t["read"]==0 for t in rej),
                      instead=dict(Counter(t["actual"] for t in rej)))
    return dict(matched_through_study=same, table=out)


if __name__ == "__main__":
    with gzip.open(HERE/"ledger.jsonl.gz","rt") as stream:
        print(json.dumps(diagnose(list(map(json.loads,stream))),indent=2))
