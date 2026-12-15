"""Audit every saved fixed reader via the dual ridge system. Diagnostic penalty sweep."""
import json
import sys
from pathlib import Path
import argparse
import numpy as np
import torch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "inward"))
from network import read_weights, restore, require, sha, questions, setup, write_json

LEVELS = (0, -2, -4, -6, -8, -10)


def dual(x, train, yy, test, scale, penalty=1.):
    a = x[train].astype(float)
    z = x[test].astype(float)-a.mean(0)
    a -= a.mean(0)
    if scale:
        size = np.linalg.norm(a)/np.sqrt(len(a))
        a = a/(size or 1.)
        z = z/(size or 1.)
    y = yy[train].astype(float)*2-1
    dual_coef = np.linalg.solve(a@a.T+penalty*np.eye(len(a)),y-y.mean())
    return ((z @ (a.T@dual_coef))+y.mean()) > 0


def independent(m, h, M, seed):
    sort = np.argsort(-m, axis=1, kind="stable")
    j = np.arange(len(m))
    rank = np.empty_like(sort)
    rank[j[:,None],sort] = np.arange(m.shape[1])
    top = np.eye(m.shape[1])[sort[:,:2]].reshape(len(m),-1)
    gap = m[j,sort[:,0]]-m[j,sort[:,1]]
    p = torch.from_numpy(m).softmax(1).numpy()
    center = lambda z:z-z.mean(1,keepdims=True)
    table = {"winner":top[:,:m.shape[1]],"two":np.c_[top,gap],"hidden":h,
             "raw":m,"shift":m.mean(1,keepdims=True),"centered":center(np.log(p)),
             "probability":p,"rank":rank,"sorted":np.sort(m)}
    for digits in (2,4,6,8,12):
        z = np.rint(p*10**digits)
        table["log"+str(digits)] = center(np.log(np.maximum(.5,z)))
    for i in range(8):
        r = np.random.default_rng(6154000+(seed-615301)*8+i).normal(size=(48,48))
        q,upper = np.linalg.qr(r)
        q = q @ np.diag(np.sign(np.diag(upper)))
        table["turn"+str(i)] = (h @ q.T) @ M.T
    return table


@torch.no_grad()
def run():
    setup()
    report = json.loads((HERE/"results.json").read_text())
    x, base, y = questions()
    y = y.numpy()
    totals = {}
    for seed in range(615301,615307):
        meta = json.loads((HERE/"fits"/f"{seed}.json").read_text())
        source = HERE/"fits"/f"{seed}.npz"
        require(sha(source)==meta["weights"],"weights")
        blob = read_weights(source,seed)
        train, test = blob["order"][:128],blob["order"][400:]
        data = report["results"][str(seed)]
        for name, saved in data["rows"].items():
            model = restore(blob,name)
            lg,aux,h = model(x)
            m = lg.double().numpy()
            M = model.head.weight.double().numpy()
            require(saved["main"]==int(sum(m[test].argmax(1)==base.numpy()[test])) and
                    saved["aux"]==int(sum(aux.numpy()[test].argmax(1)==y[test])),seed,name)
            columns = independent(m,h.double().numpy(),M,seed)
            require(set(columns)==set(saved["readers"]),seed,"columns")
            for k,z in columns.items():
                row = saved["readers"][k]
                a = dual(z,train,y,test,False)
                b = dual(z,train,y,test,True)
                require("".join(map(str,a.astype(int)))==row["choices"] and
                        int(sum(a==y[test]))==row["correct"] and int(sum(b==y[test]))==row["scaled"],
                        seed,name,k,"dual")
            if name=="teach":
                totals[str(seed)] = {str(e):int(sum(dual(columns["probability"],train,y,test,False,
                                                    10.**e)==y[test])) for e in LEVELS}
        saved = data["rows"]
        scores = lambda a: saved[a]["readers"]["centered"]["correct"]
        c = scores("teach")
        top = saved["teach"]["readers"]["winner"]["correct"]
        rank = saved["teach"]["readers"]["rank"]["correct"]
        ok = (saved["fork"]["main"]>=117 and saved["fork"]["aux"]>=117
              and saved["teach"]["main"]>=117)
        require(data["gate"]==ok and data["grades"]==dict(
            L1=ok and c>=max(123,top+20),
            L2=ok and all(saved[n]["main"]>=117 and scores(n)+20<=c for n in ("never","stop")),
            L3=ok and rank>=max(110,top+15),
            L4=sum(saved["teach"]["readers"][f"turn{i}"]["correct"]>=117 for i in range(8))>=6),
            "grading",seed)
        for arm in ("stop","teach","never"):
            steps = blob["steps."+arm]
            if arm!="never":
                steps = np.r_[blob["steps.shared"][:-1],steps]
            require(len(steps)==6001,"steps")
            hits = np.nonzero(steps==320)[0]
            waves = [[int(a),int(a)+int(np.nonzero(steps[a:b]<=256)[0][0]),
                      int(steps[a:b].min()),int(b)] for a,b in zip(hits,hits[1:])
                     if steps[a:b].min()<=256]
            require(data["history"][arm]["waves"]["completed"]==waves, "dip history")
        print("verified",seed,flush=True)
    return totals


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    write_json(args.output,run())
