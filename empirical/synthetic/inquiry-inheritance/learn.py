"""Learn bounded instructions from paid rows. No worlds, balances or hidden parameters."""
from __future__ import annotations

import json
from itertools import combinations_with_replacement
from functools import lru_cache

import numpy as np

S = 1024
ZERO = (4, 0)
RAW = tuple((1, i) for i in range(40))


def quant(z):
    return max(-32767, min(32767, round(S * float(z))))


def pack(root):
    table = []
    @lru_cache(None)
    def emit(term):
        op = term[0]
        if op in (0, 1):
            row = list(term)
        elif op in (2, 3):
            row = [op, emit(term[1]), emit(term[2]), *term[3:]]
        else:
            row = [4, term[1]]
            for node, q in term[2:]:
                row.extend([emit(node), q])
        table.append(row)
        return len(table) - 1
    emit(root)
    if len(table) > 32 or len(table[-1]) > 19:
        raise ValueError("instruction quota")
    wire = json.dumps([1, table], separators=(",", ":")).encode("ascii")
    if len(wire) > 2032:
        raise ValueError("no room for a reverse")
    return wire


def unpack(wire):
    """Internal self-hosted reader for already checked letters."""
    version, steps = json.loads(wire)
    if version != 1:
        raise ValueError("version")
    table = []
    for row in steps:
        tag = row[0]
        if tag in (0, 1):
            node = tuple(row)
        elif tag in (2, 3):
            node = (tag, table[row[1]], table[row[2]], *row[3:])
        else:
            node = (4, row[1], *((table[j], q) for j, q in zip(row[2::2], row[3::2], strict=True)))
        table.append(node)
    return table


def reader(x):
    """Every term evaluates to one real for each row, before its truth is observed."""
    @lru_cache(None)
    def run(node):
        op = node[0]
        if op == 0:
            lo, g = node[1:3]
            return (g/S) * np.tanh(x[:, lo:lo+16] @ (np.array(node[3:])/S))
        if op == 1:
            return x[:, node[1]]
        if op == 2:
            return run(node[1]) * run(node[2])
        if op == 3:
            y = run(node[1])
            return np.where(run(node[2]) <= node[3]/S, y, -y)
        z = np.full(len(x), node[1]/S)
        for term, c in node[2:]:
            z += run(term) * (c/S)
        return z.clip(-1, 1)
    return run


def estimate(offset, x, y):
    """Only local input and signed shots. Orientation is supervised, scale is held out."""
    u = x[:768].T @ y[:768]
    u /= max(float(np.linalg.norm(u)), 1e-12)
    test = reader(np.pad(x[768:], ((0, 0), (offset, 24-offset))))
    def loss(node):
        return float(np.sum((test(node) - y[768:])**2))
    return min(((0, offset, g, *map(quant, scale*u))
                for scale in (.25, .5, 1., 1.5, 2., 3., 5.)
                for g in (512, 768, 896, 1024)), key=loss)


def affine(terms, weights):
    return (4, quant(weights[0]), *((t, quant(w)) for t, w in
              zip(terms, weights[1:], strict=True) if quant(w)))


def best(options, x, y):
    run = reader(x)
    scores = {k: float(np.sum((run(node)-y)**2)) for k, node in options.items()}
    which = min(scores, key=scores.get)
    return which, pack(options[which]), scores


def extend(x, y, old, menu):
    """One-column extension of the entire old span, not a marginal correlation."""
    run = reader(x)
    basis = np.column_stack([np.ones(len(y)), *(run(t) for t in old)])
    b = np.linalg.lstsq(basis, y, rcond=1e-10)[0]
    resid = y - basis @ b
    h = np.column_stack([run(t) for t in menu])
    # Project all candidates even when the incumbent has become a constant.
    w = np.linalg.pinv(basis, rcond=1e-10) @ h
    v = h - basis @ w
    norm = np.einsum("ij,ij->j", v, v)
    corr = resid @ v
    gains = np.divide(corr**2, norm, out=np.zeros_like(corr), where=norm > 1e-10)
    j = int(np.argmax(gains))
    old_fit = affine(old, b)
    if gains[j] <= 1e-10:
        return old_fit, old_fit, None, dict(count=len(menu), gain=0.0)
    c = corr[j] / norm[j]
    new = affine((*old, menu[j]), np.append(b - c*w[:, j], c))
    return old_fit, new, menu[j], dict(count=len(menu), gain=float(gains[j]), index=j,
                                      encoded=float(resid @ resid - np.sum((run(new)-y)**2)))


def together(letters, x, y, valid, policy):
    # A missing parent never supplies a feature to the unaided learner.
    old = tuple(unpack(b)[-1] for b in letters)
    if policy == "unaided":
        old = ()
    if policy == "permuted":
        y = np.roll(y, 1)
    if policy == "product":
        return "given", pack((4, 0, ((2, *old), S))), {}
    if policy == "calibrated":
        prod = (2, *old)
        design = np.column_stack([np.ones(len(y)), reader(x)(prod)])
        node = affine([prod], np.linalg.lstsq(design, y, rcond=1e-10)[0])
        return "given", pack(node), {}
    menu = [*RAW, *((2, a, b) for a, b in combinations_with_replacement((*RAW, *old), 2))]
    linear, new, _, stats = extend(x, y, old, menu)
    opts = {"retire": ZERO, "refit": linear}
    if policy != "linear":
        opts["new"] = new
    act, letter, errors = best(opts, *valid)
    return act, letter, dict(stats, errors=errors)


def propose(wire, x, y, policy):
    steps = unpack(wire)
    old = steps[-1]
    terms = list(dict.fromkeys([*RAW, *steps]))
    if policy == "fixed":
        terms = [RAW[32]]
    if policy == "old":
        terms = [old]
    if len(terms) > 48:
        raise ValueError("unpriced proposal")
    if policy == "permuted":
        y = np.roll(y, 1)
    run = reader(x)
    cuts = np.quantile(np.column_stack([run(t) for t in terms]), np.arange(1,8)/8, axis=0)
    menu = []
    for i, t in enumerate(terms):
        menu.extend([t, (2, old, t)])
        menu.extend((3, old, t, quant(v)) for v in cuts[:, i])
    return extend(x, y, [old], menu)


def select(wire, contexts, policy, tentative=None):
    """Choose indices into an unlabelled board. Candidates may differ along all axes."""
    n, size, dim = contexts.shape
    if policy in ("blind","longblind"):
        return np.zeros(n, dtype=int)
    run = reader(contexts.reshape(-1, dim))
    now = run(unpack(wire)[-1])
    value = np.abs(now)
    if tentative is not None:
        _, new, pivot, _ = tentative
        if pivot is not None and pivot[0] == 3:
            value = value / (1 + 4*np.abs(run(pivot[2]) - pivot[3]/S))
        else:
            value = np.abs(now - run(new))
    return np.argmax(value.reshape(n, size), axis=1)


def diagnose(wire, x, y):
    p = reader(x)(unpack(wire)[-1])
    return int(np.sum(np.where(p >= 0, 1, -1) * y))


def decide(wire, fitted, valid):
    root = unpack(wire)[-1]
    opts = {"keep": root, "retire": ZERO, "reverse": (4, 0, (root, -S))}
    if fitted is not None:
        linear, new, _, _ = fitted
        opts.update(refit=linear, new=new)
    return best(opts, *valid)
