#!/usr/bin/env python3
"""Two-sided certificates for the positive adversary bound Adv(g) of a small Boolean function.

Pure stdlib, `python3 -B -O` safe (zero `assert`).

Why this file exists (draft §3 E5, Fable 5.2 referee P1): the KRW1 helper `base_spectral_adv2` uses
the Hamming-1 adjacency matrix, which is ONE feasible adversary matrix.  It is a LOWER bound on Adv^2,
so `log2(L / Adv2_spectral)` is an UPPER bound on gamma2, not gamma2.  For NAE_3 it reports 3.0,
while the true value is Adv(NAE_3)^2 = 9/2.  Here both sides are certified:

  * primal (lower bound):  for any non-negative Gamma on pairs (x, y) with g(x) != g(y),
        Adv(g) >= ||Gamma|| / max_i ||Gamma o D_i||,       D_i[x, y] = [x_i != y_i].
    ||Gamma|| is bounded BELOW by a Rayleigh quotient and each ||Gamma o D_i|| ABOVE by the
    Collatz-Wielandt bound  lambda_max(M) <= max_j (M v)_j / v_j  (M >= 0, v > 0), so the reported
    lower bound does not depend on the optimiser having converged.
  * dual (upper bound, Spalek-Szegedy 2006 minimax form):  for any probability vectors p_x on [n],
        Adv(g) <= max_{g(x) != g(y)} 1 / sum_{i : x_i != y_i} sqrt(p_x(i) p_y(i)).

Both optimisers are plain first-order methods; only the evaluated certificates are reported.
"""
from __future__ import annotations

import itertools
import math
import sys
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parent / "krw-frontier-lab"))

from kw_solver import BooleanFunction, require  # noqa: E402

Matrix = List[List[float]]


def _gram(G: Matrix) -> Matrix:
    rows, cols = len(G), len(G[0])
    return [[sum(G[r][a] * G[r][b] for r in range(rows)) for b in range(cols)] for a in range(cols)]


def _matvec(M: Matrix, v: Sequence[float]) -> List[float]:
    return [sum(row[j] * v[j] for j in range(len(v))) for row in M]


def _top_vec(M: Matrix, iters: int = 200) -> List[float]:
    n = len(M)
    v = [1.0] * n
    for _ in range(iters):
        w = _matvec(M, v)
        s = math.sqrt(sum(t * t for t in w))
        if s == 0.0:
            return [1.0] * n
        v = [t / s for t in w]
    return v


def norm_lower(G: Matrix) -> float:
    """sqrt of a Rayleigh quotient of G^T G: a certified lower bound on the spectral norm."""
    M = _gram(G)
    v = _top_vec(M)
    num = sum(a * b for a, b in zip(v, _matvec(M, v)))
    den = sum(a * a for a in v)
    return math.sqrt(max(0.0, num / den))


def norm_upper(G: Matrix) -> float:
    """sqrt of the Collatz-Wielandt bound of G^T G (non-negative): a certified upper bound."""
    M = _gram(G)
    if all(all(t == 0.0 for t in row) for row in M):
        return 0.0
    v = [max(t, 1e-12) for t in _top_vec(M)]
    w = _matvec(M, v)
    return math.sqrt(max(w[j] / v[j] for j in range(len(v))))


def _pairs(g: BooleanFunction) -> Tuple[List[int], List[int]]:
    return list(g.ones), list(g.zeros)


def primal_lower(g: BooleanFunction, steps: int = 1200, lr: float = 0.05) -> Tuple[float, Matrix]:
    """Adam ascent on log||Gamma|| - softmax_i log||Gamma_i||, Gamma = exp(theta) >= 0.

    Started from the Hamming-1 matrix (KRW1's `base_spectral_adv2`), so the certified value is never
    below that spectral bound; every iterate is certified and the best certificate is returned."""
    X, Y = _pairs(g)
    n = g.n
    th = [[0.0 if (X[a] ^ Y[b]).bit_count() == 1 else -4.0 for b in range(len(Y))] for a in range(len(X))]
    mom = [[0.0] * len(Y) for _ in X]
    vel = [[0.0] * len(Y) for _ in X]

    def masked(G: Matrix, i: int) -> Matrix:
        return [[G[a][b] if ((X[a] ^ Y[b]) >> i) & 1 else 0.0 for b in range(len(Y))] for a in range(len(X))]

    def certify(G: Matrix) -> float:
        den = max(norm_upper(masked(G, i)) for i in range(n))
        return norm_lower(G) / den if den > 0 else 0.0

    G0 = [[1.0 if (X[a] ^ Y[b]).bit_count() == 1 else 0.0 for b in range(len(Y))] for a in range(len(X))]
    best_val, best_G = certify(G0), G0
    for t in range(steps):
        G = [[math.exp(v) for v in row] for row in th]
        if t % 10 == 0 or t == steps - 1:
            val = certify(G)
            if val > best_val:
                best_val, best_G = val, [row[:] for row in G]
        v = _top_vec(_gram(G), 40)
        u = _matvec(G, v)
        s = math.sqrt(sum(x * x for x in u)) or 1.0
        u = [x / s for x in u]
        grad = [[u[a] * v[b] / s for b in range(len(Y))] for a in range(len(X))]
        sig_i, uv_i = [], []
        for i in range(n):
            Gi = masked(G, i)
            vi = _top_vec(_gram(Gi), 40)
            ui = _matvec(Gi, vi)
            si = math.sqrt(sum(x * x for x in ui)) or 1e-300
            sig_i.append(si)
            uv_i.append(([x / si for x in ui], vi))
        temp = 200.0
        mx = max(math.log(s_) for s_ in sig_i)
        wts = [math.exp(temp * (math.log(s_) - mx)) for s_ in sig_i]
        z = sum(wts)
        for i in range(n):
            ui, vi = uv_i[i]
            c = wts[i] / z / sig_i[i]
            for a in range(len(X)):
                for b in range(len(Y)):
                    if ((X[a] ^ Y[b]) >> i) & 1:
                        grad[a][b] -= c * ui[a] * vi[b]
        for a in range(len(X)):
            for b in range(len(Y)):
                gr = grad[a][b] * G[a][b]
                mom[a][b] = 0.9 * mom[a][b] + 0.1 * gr
                vel[a][b] = 0.999 * vel[a][b] + 0.001 * gr * gr
                mh = mom[a][b] / (1 - 0.9 ** (t + 1))
                vh = vel[a][b] / (1 - 0.999 ** (t + 1))
                th[a][b] += lr * mh / (math.sqrt(vh) + 1e-12)
        m = max(max(row) for row in th)
        th = [[max(-30.0, v - m) for v in row] for row in th]
    # rounding: optima often sit on a face (some entries -> 0) that the exp-parametrisation only
    # approaches; certify thresholded copies of the best matrix as well (each is again a valid Gamma).
    top = max(max(row) for row in best_G)
    for thr in (0.5, 0.25, 0.1, 0.05, 0.01):
        for binary in (False, True):
            H = [[(1.0 if binary else v) if v >= thr * top else 0.0 for v in row] for row in best_G]
            if any(any(v > 0 for v in row) for row in H):
                val = certify(H)
                if val > best_val:
                    best_val, best_G = val, H
    return best_val, best_G


def dual_value(g: BooleanFunction, P: Dict[int, List[float]]) -> float:
    """max over sensitive pairs of 1 / sum_{i: x_i != y_i} sqrt(p_x(i) p_y(i)): a certified upper bound."""
    X, Y = _pairs(g)
    worst = 0.0
    for x in X:
        for y in Y:
            s = sum(math.sqrt(P[x][i] * P[y][i]) for i in range(g.n) if ((x ^ y) >> i) & 1)
            worst = max(worst, math.inf if s == 0 else 1.0 / s)
    return worst


def symmetry_group(g: BooleanFunction) -> List[Tuple[Tuple[int, ...], int]]:
    """(sigma, c) with x -> sigma(x) xor c mapping g to g or to 1 - g (bit i of x goes to bit sigma[i])."""
    n = g.n
    out = []
    for sigma in itertools.permutations(range(n)):
        for c in range(1 << n):
            img = [g.tt[_act(sigma, c, x)] for x in range(1 << n)]
            if img == list(g.tt) or img == [1 - v for v in g.tt]:
                out.append((sigma, c))
    return out


def _act(sigma: Sequence[int], c: int, x: int) -> int:
    y = 0
    for i, si in enumerate(sigma):
        if (x >> i) & 1:
            y |= 1 << si
    return y ^ c


def symmetrize(P: Dict[int, List[float]], group: Sequence[Tuple[Tuple[int, ...], int]]) -> Dict[int, List[float]]:
    """Group average of a dual weight scheme.  P -> min-pair-sum is concave and group-invariant
    (h maps sensitive pairs to sensitive pairs and x xor y to sigma(x xor y)), so averaging never
    increases the dual value 1 / min-pair-sum."""
    n = len(next(iter(P.values())))
    out = {}
    for x in P:
        acc = [0.0] * n
        for sigma, c in group:
            hx = _act(sigma, c, x)
            for i in range(n):
                acc[i] += P[hx][sigma[i]]
        out[x] = [v / len(group) for v in acc]
    return out


def dual_upper(g: BooleanFunction, steps: int = 6000, lr: float = 0.5) -> Tuple[float, Dict[int, List[float]]]:
    """Exponentiated-gradient ascent on a soft-min of the pair sums (concave in P), projected onto
    group-invariant weight schemes at every step; every iterate is a valid certificate."""
    X, Y = _pairs(g)
    words = X + Y
    n = g.n
    group = symmetry_group(g)
    logp = {w: [0.0] * n for w in words}
    pairs = [(x, y, [i for i in range(n) if ((x ^ y) >> i) & 1]) for x in X for y in Y]
    best = math.inf
    bestP: Dict[int, List[float]] = {}
    for t in range(steps):
        P = {}
        for w in words:
            m = max(logp[w])
            e = [math.exp(v - m) for v in logp[w]]
            s = sum(e)
            P[w] = [v / s for v in e]
        if len(group) <= 64 or t == steps - 1:
            P = symmetrize(P, group)
        val = dual_value(g, P)
        if val < best:
            best, bestP = val, {w: p[:] for w, p in P.items()}
        sums = [sum(math.sqrt(P[x][i] * P[y][i]) for i in idx) for x, y, idx in pairs]
        temp = 50.0 + t / 4.0
        mn = min(sums)
        wts = [math.exp(-temp * (s - mn)) for s in sums]
        z = sum(wts)
        grad = {w: [0.0] * n for w in words}
        for (x, y, idx), wt in zip(pairs, wts):
            c = wt / z
            for i in idx:
                r = math.sqrt(P[y][i] / max(P[x][i], 1e-300))
                grad[x][i] += c * 0.5 * r
                grad[y][i] += c * 0.5 / max(r, 1e-300)
        step = lr / math.sqrt(1 + t / 100)
        for w in words:
            # exponentiated-gradient (multiplicative-weights) step on the simplex, gradient clipped
            logp[w] = [max(-60.0, math.log(max(P[w][i], 1e-300)) + step * min(grad[w][i], 5.0)) for i in range(n)]
    return best, bestP


def nae3_exact_certificates() -> Tuple[Matrix, Dict[int, List[float]]]:
    """Hand certificates showing Adv(NAE_3)^2 = 9/2 exactly (draft E5).

    Primal: Gamma[z, x] = 1 if |x xor z| = 1, 1/2 if |x xor z| = 2  (z in {000, 111}); then
    ||Gamma||^2 = 3 (1 + 1/2)^2 = 27/4 and every ||Gamma o D_i||^2 = 1 + 2 (1/2)^2 = 3/2, ratio^2 = 9/2.
    Dual: p_z uniform for z in {000, 111}; for the other six words weight 2/3 on the minority
    coordinate and 1/6 on each other; every sensitive pair then sums to sqrt(2/9), value^2 = 9/2."""
    zeros = [0b000, 0b111]
    ones = [x for x in range(8) if x not in zeros]
    G = [[1.0 if bin(x ^ z).count("1") == 1 else 0.5 for z in zeros] for x in ones]
    P: Dict[int, List[float]] = {z: [1 / 3] * 3 for z in zeros}
    for x in ones:
        minority = [i for i in range(3) if ((x >> i) & 1) != (1 if bin(x).count("1") == 2 else 0)][0]
        P[x] = [2 / 3 if i == minority else 1 / 6 for i in range(3)]
    return G, P


def primal_value(g: BooleanFunction, G: Matrix) -> float:
    """Certified lower bound ||Gamma||_lower / max_i ||Gamma o D_i||_upper for a given Gamma (rows = ones)."""
    X, Y = _pairs(g)
    den = max(norm_upper([[G[a][b] if ((X[a] ^ Y[b]) >> i) & 1 else 0.0 for b in range(len(Y))]
                          for a in range(len(X))]) for i in range(g.n))
    return norm_lower(G) / den


def adversary_bracket(g: BooleanFunction, formula_size_upper: int = 0) -> Dict[str, Any]:
    """Certified bracket for Adv(g)^2.  `formula_size_upper`, if > 0, adds L >= Adv^2 [Lit, LLS 2006]."""
    require(len(g.ones) > 0 and len(g.zeros) > 0, f"{g.name} is constant")
    lo, _ = primal_lower(g)
    hi, _ = dual_upper(g)
    require(lo <= hi * (1 + 1e-9), f"{g.name}: primal {lo} exceeds dual {hi}")
    hi2 = hi * hi
    source = "dual weight scheme"
    if formula_size_upper and formula_size_upper < hi2:
        hi2, source = float(formula_size_upper), "L >= Adv^2 (Laplante-Lee-Szegedy)"
    return {"adv2_lower": lo * lo, "adv2_upper": hi2, "adv2_upper_source": source,
            "adv2_dual_upper": hi * hi}
