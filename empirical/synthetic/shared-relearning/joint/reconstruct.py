"""Second implementation of the observations, bills and inherited head updates.

No trial or policy imports. Re-use PC1 for its environment and first-generation
learning. Check the joint fit by its normal equations and extremal eigenpairs.
"""
from collections import Counter
from dataclasses import replace
import math
import random
import sys

import audit
from audit import HERE, require

sys.path.insert(0, str(HERE.parent))
from pair import pc


def feature(dot, packet, x):
    p, m, _ = packet
    a, b = dot(x, p), dot(x, m)
    return (a*a - b*b) / 2


def predict(dot, packet, x):
    return packet[2] * feature(dot, packet, x) if packet else 0.0


def check_fit(lib, row, incoming, packet, examples):
    """Check the asserted eigenspaces, allowing a sign change in either axis."""
    if not packet:
        require(not incoming, "nonempty inputs lost in projection")
        return
    dot = lib.dot
    columns = [[predict(dot, q, x) for x, _ in examples] for q in incoming]
    y = [e for _, e in examples]
    a = columns[0]
    aa = dot(a,a) + 1e-9
    if len(columns) == 2:
        b = columns[1]
        ab = dot(a,b)
        second = (dot(b,y) - ab*dot(a,y)/aa) / (dot(b,b) + 1e-9 - ab*ab/aa)
        weights = [(dot(a,y) - second*ab)/aa, second]
    else:
        weights = [dot(a,y)/aa]
    basis = range(16)
    def apply(v):
        return [sum(w*c*(dot(p,v)*p[i] - dot(m,v)*m[i])
                    for w,(p,m,c) in zip(weights,incoming,strict=True)) for i in basis]
    values, _ = lib.jacobi_sym_eigh([apply([float(i==j) for i in basis]) for j in basis],4096)
    for v, extreme in zip(packet[:2],(max(values),min(values)),strict=True):
        require(max(abs(u - extreme*z) for u,z in zip(apply(v),v)) < 1e-7, "not an extreme axis")
    f = [feature(dot, packet, x) for x,_ in examples]
    require(abs(dot(f,y) - packet[2]*(dot(f,f)+1e-9)) < 1e-8, ("bad coefficient",row["t"]))


def verify_side(lib, p, j, counts):
    seed = p["seed"]
    g = lib.generate_seed_geometry(seed)
    st = lib.build_episode_stream(replace(g, seed=seed + 10000000*j),lib.REGIMES[1])
    dot = lib.dot
    theta = math.pi * (1+random.Random(20000000+seed).random())/6
    cs, sn = math.cos(theta),math.sin(theta)
    def target(t,x,y,which):
        a = dot(x,g.u1)*dot(x,g.u2)
        b = dot(x,g.u1)*dot(x,g.u3)
        if t < 30:
            add = (b if j else a) if t >= g.t_shift else 0
        else:
            add = (cs*b - sn*a) if which else (cs*a + sn*b)
        return dot(y,g.c_star) + add

    first = [tuple(target(t,x,y,j) for x,y in zip(xs,ys))
             for t,(xs,ys) in enumerate(zip(st.x_batches[:30],st.y_task_true[:30]))]
    origin = pc.Trial()
    pc.run_epoch(lib,pc.epoch(st,tuple(first),0),0,"copy",origin)
    r = p["legs"][p["first"][j]]
    require([(b.need,b.flow) for b in origin.tape] == [(a,b) for a,b,_ in r["bills"]], "PC1")
    require((origin.steps,origin.reserve,list(origin.births)) == (r["steps"],r["left"],r["births"]),
            "first-generation history")
    packets = p["packets"]
    if r["output"]:
        a,b,c = packets[r["output"]]
        require(origin.pair == ((tuple(a),tuple(b),c),) or origin.pair == ((a,b,c),), "first packet")
    else:
        require(not origin.pair or origin.steps < 30, "missing delivery")
    counts["initial"] += 1

    for r in p["legs"]:
        if r["side"] != j or not r["t"] or not r["bills"]:
            continue
        live = packets.get(r["start"])
        given = [packets[r[k]] for k in ("own","offer") if r[k]]
        for step, bill in enumerate(r["bills"]):
            t = r["t"] + step
            width = 6 if live else 4
            err, task, gradient = 0., 0., 0.
            observed = []
            for i,x in enumerate(st.x_batches[t]):
                y = st.y_task_true[t][i]
                projected = lib.mat_vec(g.phi0,x)
                base = dot(g.c_star,projected)
                amount = target(t,x,y,j ^ r["change"])
                answer = base + predict(dot,live,x)
                if step == 0 and i < r["probe"]:
                    observed.append((x, amount - base + st.env_drifts[t] + st.obs_noises[t][i]))
                    err += (amount - base)**2
                else:
                    err += (amount - answer)**2
                task += sum((z-w)**2 for z,w in zip(projected,y))
                if live:
                    e = amount - answer + st.env_drifts[t] + st.obs_noises[t][i]
                    gradient -= 2 * e * feature(dot,live,x) * (1/96)
            load = (err+task)/96 + .09*width
            need = round((.30 + load)*1000000)
            flow = round((.036 - .058*load + st.bg_noises[t])*1000000)
            require([need,flow,width] == bill, ("actual batch",seed,j,t,r["request"]))
            counts["bills"] += 1
            if t == 30 and observed and r["request"] != "probe":
                check_fit(lib,r,given,live,observed)
                counts["fits"] += 1
            if t == 60 and "evidence" in r:
                evidence = [[e]+[predict(dot,q,x) for q in given] for x,e in observed]
                require(evidence == r["evidence"], ("actual pilot",seed,j))
                counts["tickets"] += 1
            if not live or r["request"] == "review":
                # A new birth or deletion requires the full PC1 learner.
                break
            if t < r["steps"]:
                live = [live[0], live[1], live[2]-.20*gradient]
        if live and r["request"] != "review" and r["stop"] == "paid":
            require(live == packets[r["output"]], ("updated packet",seed,j,r["t"]))
            counts["inherited"] += 1


def main():
    panels = audit.read(HERE/"ledger.jsonl")
    audit.score(panels)
    lib = pc.archive(HERE.parents[3])
    counts = Counter()
    for p in panels:
        for j in (0,1):
            verify_side(lib,p,j,counts)
    print(dict(counts))


if __name__ == "__main__":
    main()
