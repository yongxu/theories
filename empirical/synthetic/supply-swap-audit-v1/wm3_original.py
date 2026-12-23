"""The WM3 learner, copied without change from the archive tag.

Source: archive/v1-final:experiments/emergent-compositional-language-lab/run_lab.py
SHA-256 of that whole file:
9991c3665e5c84447e614750332abf5bd86120f09eb1bbab62178134dc465b2d

Only the constants and the functions the audit needs are here. Do not edit them.
`test_supply_audit.py` compares each one with the tagged file, character by
character, and checks that they give the published WM3 figure on its own seeds.
"""
from __future__ import annotations

import math
import random

SOURCE_TAG = "archive/v1-final"
SOURCE_PATH = "experiments/emergent-compositional-language-lab/run_lab.py"
SOURCE_SHA256 = "9991c3665e5c84447e614750332abf5bd86120f09eb1bbab62178134dc465b2d"
COPIED = ['CONSTANTS', 'rand_ortho', 'matvec', 'softmax', 'sqdist', 'make_world', 'kmeans_fit', 'run_episode']

CONSTANTS = {
    "M": 5,
    "N": 5,
    "D_SENDER": 10,
    "D_RECEIVER": 16,
    "SCALE_A": 1.6,
    "SCALE_B": 0.7,
    "TRAIN_EXTRA": 7,
    "V_WIDE": 40,
    "V_NARROW": 5,
    "V_SLOT1": 5,
    "V_SLOT2": 5,
    "EPOCHS": 55,
    "LR": 0.25,
    "TEMP": 0.35,
    "KMEANS_RESTARTS": 6,
    "KMEANS_ITERS": 18,
    "MISALIGNED_NOISE": 0.25,
}


def rand_ortho(rng: random.Random, d: int) -> list[list[float]]:
    mat = [[rng.gauss(0.0, 1.0) for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(i):
            dot = sum(mat[i][k] * mat[j][k] for k in range(d))
            for k in range(d):
                mat[i][k] -= dot * mat[j][k]
        norm = math.sqrt(sum(v * v for v in mat[i]))
        inv = 1.0 / max(norm, 1e-12)
        for k in range(d):
            mat[i][k] *= inv
    return mat


def matvec(mat: list[list[float]], x: list[float]) -> list[float]:
    return [sum(row[j] * x[j] for j in range(len(x))) for row in mat]


def softmax(logits: list[float], temp: float = 1.0) -> list[float]:
    m = max(logits)
    inv_t = 1.0 / temp
    exps = [math.exp(max(-30.0, min(30.0, (v - m) * inv_t))) for v in logits]
    s = sum(exps)
    inv_s = 1.0 / s
    return [e * inv_s for e in exps]


def sqdist(u: list[float], v: list[float]) -> float:
    acc = 0.0
    for a, b in zip(u, v):
        d = a - b
        acc += d * d
    return acc


def make_world(
    seed: int,
    train_extra: int = CONSTANTS["TRAIN_EXTRA"],
) -> tuple[
    dict[tuple[int, int], list[float]],
    dict[tuple[int, int], list[float]],
    list[tuple[int, int]],
    list[tuple[int, int]],
]:
    m = CONSTANTS["M"]
    n = CONSTANTS["N"]
    d1 = CONSTANTS["D_SENDER"]
    d2 = CONSTANTS["D_RECEIVER"]
    rng = random.Random(seed)
    q1 = rand_ortho(rng, d1)
    q2 = rand_ortho(rng, d2)

    p1a = [[CONSTANTS["SCALE_A"] * v for v in row] for row in rand_ortho(rng, d1 // 2)[:m]]
    p1b = [[CONSTANTS["SCALE_B"] * v for v in row] for row in rand_ortho(rng, d1 // 2)[:n]]
    p2a = rand_ortho(rng, d2 // 2)[:m]
    p2b = rand_ortho(rng, d2 // 2)[:n]

    x_sender: dict[tuple[int, int], list[float]] = {}
    y_receiver: dict[tuple[int, int], list[float]] = {}
    for a in range(m):
        for b in range(n):
            x_sender[(a, b)] = matvec(q1, p1a[a] + p1b[b])
            y_receiver[(a, b)] = matvec(q2, p2a[a] + p2b[b])

    perm_a = list(range(m))
    perm_b = list(range(n))
    rng.shuffle(perm_a)
    rng.shuffle(perm_b)
    train: set[tuple[int, int]] = {(perm_a[0], perm_b[0])}
    in_a = [perm_a[0]]
    in_b = [perm_b[0]]
    rem_a = perm_a[1:]
    rem_b = perm_b[1:]
    while rem_a or rem_b:
        if rem_a and (not rem_b or rng.random() < 0.5):
            a = rem_a.pop()
            train.add((a, rng.choice(in_b)))
            in_a.append(a)
        else:
            b = rem_b.pop()
            train.add((rng.choice(in_a), b))
            in_b.append(b)

    all_pairs = [(a, b) for a in range(m) for b in range(n)]
    novel_pool = [p for p in all_pairs if p not in train]
    rng.shuffle(novel_pool)
    for p in novel_pool[:train_extra]:
        train.add(p)
    test = [p for p in all_pairs if p not in train]
    return x_sender, y_receiver, sorted(train), sorted(test)


def kmeans_fit(
    vecs: list[list[float]],
    k_clusters: int,
    rng: random.Random,
    restarts: int,
    iters: int,
) -> list[list[float]]:
    d = len(vecs[0])
    n = len(vecs)
    best_loss = 1e18
    best_c: list[list[float]] = []
    for _ in range(restarts):
        c_list = [vecs[rng.randrange(n)][:]]
        while len(c_list) < k_clusters:
            dists = [min(sqdist(v, c) for c in c_list) for v in vecs]
            tot = sum(dists)
            if tot <= 1e-12:
                c_list.append(vecs[rng.randrange(n)][:])
            else:
                r = rng.random() * tot
                acc = 0.0
                chosen = vecs[-1]
                for v, dv in zip(vecs, dists):
                    acc += dv
                    if acc >= r:
                        chosen = v
                        break
                c_list.append(chosen[:])
        for _ in range(iters):
            sums = [[0.0] * d for _ in range(k_clusters)]
            cnts = [0] * k_clusters
            d_list: list[float] = []
            for v in vecs:
                bk = 0
                bd = sqdist(v, c_list[0])
                for k in range(1, k_clusters):
                    dk = sqdist(v, c_list[k])
                    if dk < bd:
                        bd = dk
                        bk = k
                cnts[bk] += 1
                d_list.append(bd)
                row = sums[bk]
                for j in range(d):
                    row[j] += v[j]
            for k in range(k_clusters):
                if cnts[k] > 0:
                    inv = 1.0 / cnts[k]
                    row = sums[k]
                    c_list[k] = [row[j] * inv for j in range(d)]
                else:
                    worst = max(range(n), key=lambda i: d_list[i])
                    c_list[k] = vecs[worst][:]
        loss = sum(min(sqdist(v, c_list[k]) for k in range(k_clusters)) for v in vecs)
        if loss < best_loss:
            best_loss = loss
            best_c = [row[:] for row in c_list]
    return best_c


def run_episode(seed: int, arm: str) -> dict[str, float | int | str]:
    m = CONSTANTS["M"]
    n = CONSTANTS["N"]
    d1 = CONSTANTS["D_SENDER"]
    d2 = CONSTANTS["D_RECEIVER"]
    epochs = CONSTANTS["EPOCHS"]
    lr = CONSTANTS["LR"]
    temp = CONSTANTS["TEMP"]
    restarts = CONSTANTS["KMEANS_RESTARTS"]
    iters = CONSTANTS["KMEANS_ITERS"]

    train_extra = 0 if arm == "Arm2_MinimalTree" else CONSTANTS["TRAIN_EXTRA"]
    x_s, y_r, train, test = make_world(seed, train_extra=train_extra)
    rng = random.Random(seed + 999)
    all_pairs = [(a, b) for a in range(m) for b in range(n)]
    y_list = [y_r[p] for p in all_pairs]
    x_tr = [x_s[p] for p in train]

    if arm in ("Arm0_WideHolistic", "Arm1_TooNarrow"):
        v_size = CONSTANTS["V_WIDE"] if arm == "Arm0_WideHolistic" else CONSTANTS["V_NARROW"]
        codebook = kmeans_fit(x_tr, v_size, rng, restarts=restarts, iters=iters)
        u_dec = [[rng.gauss(0.0, 0.05) for _ in range(d2)] for _ in range(v_size)]
        tr_codes = [
            (a, b, min(range(v_size), key=lambda v: sqdist(x_s[(a, b)], codebook[v])))
            for (a, b) in train
        ]
        for _ in range(epochs):
            for a, b, v in tr_codes:
                u_vec = u_dec[v]
                scores = [sum(u_vec[k] * yp[k] for k in range(d2)) for yp in y_list]
                probs = softmax(scores, temp=temp)
                t_idx = a * n + b
                for idx, yp in enumerate(y_list):
                    coeff = probs[idx] - (1.0 if idx == t_idx else 0.0)
                    if abs(coeff) > 1e-9:
                        step = lr * coeff
                        for k in range(d2):
                            u_vec[k] -= step * yp[k]

        def eval_single(pairs: list[tuple[int, int]]) -> float:
            ok = 0
            for a, b in pairs:
                x = x_s[(a, b)]
                v = min(range(v_size), key=lambda vv: sqdist(x, codebook[vv]))
                u_vec = u_dec[v]
                best_idx = max(
                    range(len(all_pairs)),
                    key=lambda idx: sum(u_vec[k] * y_list[idx][k] for k in range(d2)),
                )
                if all_pairs[best_idx] == (a, b):
                    ok += 1
            return ok / len(pairs)

        return {
            "seed": seed,
            "arm": arm,
            "train_size": len(train),
            "test_size": len(test),
            "alphabet_symbols": v_size,
            "train_acc": eval_single(train),
            "test_acc": eval_single(test),
        }

    v1_size = CONSTANTS["V_SLOT1"]
    v2_size = CONSTANTS["V_SLOT2"]
    misaligned = arm == "Arm3_MisalignedOrNoisyChannel"
    c1 = kmeans_fit(x_tr, v1_size, rng, restarts=restarts, iters=iters)
    res_tr: list[list[float]] = []
    for x in x_tr:
        v1 = min(range(v1_size), key=lambda v: sqdist(x, c1[v]))
        res_tr.append([x[k] - c1[v1][k] for k in range(d1)])
    c2 = kmeans_fit(res_tr, v2_size, rng, restarts=restarts, iters=iters)

    def encode_msg(x: list[float], apply_noise: bool) -> tuple[int, int]:
        v1 = min(range(v1_size), key=lambda v: sqdist(x, c1[v]))
        r = [x[k] - c1[v1][k] for k in range(d1)]
        v2 = min(range(v2_size), key=lambda v: sqdist(r, c2[v]))
        if misaligned:
            if v2 % 2 == 1:
                v1 = (v1 + v2) % v1_size
            if apply_noise and rng.random() < CONSTANTS["MISALIGNED_NOISE"]:
                v1 = (v1 + 1 + rng.randrange(v1_size - 1)) % v1_size
        return v1, v2

    u1 = [[rng.gauss(0.0, 0.05) for _ in range(d2)] for _ in range(v1_size)]
    u2 = [[rng.gauss(0.0, 0.05) for _ in range(d2)] for _ in range(v2_size)]
    for _ in range(epochs):
        for a, b in train:
            v1, v2 = encode_msg(x_s[(a, b)], apply_noise=True)
            u1v, u2v = u1[v1], u2[v2]
            u_vec = [u1v[k] + u2v[k] for k in range(d2)]
            scores = [sum(u_vec[k] * yp[k] for k in range(d2)) for yp in y_list]
            probs = softmax(scores, temp=temp)
            t_idx = a * n + b
            for idx, yp in enumerate(y_list):
                coeff = probs[idx] - (1.0 if idx == t_idx else 0.0)
                if abs(coeff) > 1e-9:
                    step = lr * coeff
                    for k in range(d2):
                        delta = step * yp[k]
                        u1v[k] -= delta
                        u2v[k] -= delta

    def eval_factored(pairs: list[tuple[int, int]]) -> float:
        ok = 0
        for a, b in pairs:
            v1, v2 = encode_msg(x_s[(a, b)], apply_noise=misaligned)
            u_vec = [u1[v1][k] + u2[v2][k] for k in range(d2)]
            best_idx = max(
                range(len(all_pairs)),
                key=lambda idx: sum(u_vec[k] * y_list[idx][k] for k in range(d2)),
            )
            if all_pairs[best_idx] == (a, b):
                ok += 1
        return ok / len(pairs)

    return {
        "seed": seed,
        "arm": arm,
        "train_size": len(train),
        "test_size": len(test),
        "alphabet_symbols": v1_size + v2_size,
        "train_acc": eval_factored(train),
        "test_acc": eval_factored(test),
    }
