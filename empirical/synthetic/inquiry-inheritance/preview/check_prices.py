"""Independently recover the first bill and signal of batch 60 from the archived stream."""
from dataclasses import replace
from hashlib import sha256
import json
import math
from pathlib import Path
from random import Random
from subprocess import check_output
import sys
from types import ModuleType

ROOT = Path(__file__).resolve().parents[4]


def stream_source():
    key = ("51a1415c6735e7d335ae750331a5ea5ef3d6c4eb:"
           "experiments/nonlinear-concept-emergence-lab/lab.py")
    raw = check_output(["git","show",key], cwd=ROOT)
    if sha256(raw).hexdigest() != "66ecd60da9b2e061afa8f1b24a2288869727fcb5af841feb5419d18030452380":
        raise ValueError("wrong lab")
    lab = ModuleType("fixed_environment")
    sys.modules[lab.__name__] = lab
    exec(compile(raw, key, "exec"), vars(lab))
    return lab


def dot(w, x):
    return sum(a*b for a,b in zip(w,x,strict=True))


def predict(packet, x):
    if not packet:
        return None
    u,v,c = packet
    a,b = dot(u,x), dot(v,x)
    return c/2*(a*a-b*b)


def charge(block, j, c, theta, packs, trace):
    geometry = block.geom
    first, gain, truth, task = [], [[], []], [], 0.0
    for i, x in enumerate(block.x_batches[60]):
        h = block.y_task_true[60][i]
        f = [dot(row,x) for row in geometry.phi0]
        a,b = (dot(geometry.u1,x)*dot(v,x) for v in (geometry.u2,geometry.u3))
        s,t = math.sin(theta), math.cos(theta)
        d = dot(geometry.c_star,h) + (t*a+s*b, -s*a+t*b)[j^c]
        first.append(dot(geometry.c_star,f))
        truth.append(d)
        task += sum((y-z)**2 for y,z in zip(h,f,strict=True))
        for m in (0,1):
            gain[m].append(predict(packs[m], x))
    for i, obs in enumerate(trace["observed"]):
        y = truth[i]-first[i]+block.env_drifts[60]+block.obs_noises[60][i]
        if obs != [y, gain[0][i], gain[1][i]]:
            raise ValueError("signal mismatch")
    count = 0
    for k, pair in enumerate(trace["books"]):
        for m, run in enumerate(pair):
            if not run["bills"]:
                continue
            sq = 0.0
            for i, target in enumerate(truth):
                yhat = first[i] if i < k or not packs[m] else first[i]+gain[m][i]
                delta = target-yhat
                sq += delta**2 if k else delta*delta
            w = 6 if packs[m] else 4
            cost = (sq+task)/96 + .09*w
            floor = round((.30 + cost)*1e6)
            flow = round((.036 - .058*cost + block.bg_noises[60])*1e6)
            if run["bills"][0] != [floor, flow, w]:
                raise ValueError(("bill mismatch", k, m))
            count += 1
    return len(trace["observed"]), count


def verify(path):
    lab = stream_source()
    observations, bills = 0, 0
    for line in path.read_text().splitlines():
        p = json.loads(line)
        seed = p["seed"]
        theta = math.pi * (1+Random(20000000+seed).random()) / 6
        geometry = lab.generate_seed_geometry(seed)
        for j in (0,1):
            if p["endings"][j][0] is None:
                continue
            g = replace(geometry, seed=seed+j*10000000)
            stream = lab.build_episode_stream(g, "R_NONLINEAR_INTERACTION")
            packs = [p["packets"].get(p["middle"][k]["output"]) for k in (j,1-j)]
            for c,t in enumerate(p["endings"][j]):
                a,b = charge(stream,j,c,theta,packs,t)
                observations += a
                bills += b
    print(f"Verified {observations} observed triples and {bills} starting bills.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
