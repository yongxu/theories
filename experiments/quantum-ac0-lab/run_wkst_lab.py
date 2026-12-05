#!/usr/bin/env python3
"""WKST1 / Direction A lab: shallow quantum circuits vs. AC0, and leakage-tolerant BGK.

Pure standard library, `python3 -B -O` safe (no `assert` statements anywhere).

What this lab checks numerically (each item mirrors a statement in
`drafts/2026-12-06-grand-unification/wkst-ac0-blueprint.md` and the Lean draft
`QuantumAC0Advantage`):

A1  Leakage-tolerant GHZ (BGK1 x KRW1.SC5):
    - every deterministic local GHZ strategy wins at most 3 of the 4 promise triples;
    - a measurement-dependent strategy with mutual information exactly log(4/3) wins with
      probability 1 (tightness of the threshold);
    - random leaky strategies obey the Donsker-Varadhan line
      c * win <= I + log((3 e^c + 1) / 4) for every c > 0, and win < 1 whenever I < log(4/3).
A2  Watts-Kothari-Schaeffer-Tal (STOC 2019) pieces:
    - Parity Halving Problem (PHP) on a cat state: exact Born probability 1, and the
      unnormalized amplitude equals 1 + i^|x| (-1)^|y|;
    - Relaxed PHP (RPHP) on graphs via a poor man's cat state (vertex |+>, edge-parity
      ancillas, S^x, H): every outcome with nonzero amplitude satisfies the RPHP relation;
    - classical n-player parity-halving game ceiling 1/2 + 2^-ceil(n/2) (exhaustive);
    - separated-set NC0 bound |W - L| * sqrt(2^|S|) <= 2^n on random local circuits;
    - greedy separated-set size n <= 2 |S| (l * (2 m l // n) + 1);
    - RPHP -> PHP reduction (extra outputs x_v AND d_e along routing paths);
    - boundary trials: the 1D-line RPHP is solved classically with certainty (WKST footnote 5),
      PHP_{n, n(n-1)/2} is solved by locality-2 AND gates (the m-dependence is necessary);
    - Hastad-style random-restriction collapse of random width-w DNFs (empirical tail vs (5pw)^t);
    - AC0SwitchingWall: parity's minimal decision-tree depth equals the alive count on every subcube,
      no term narrower than n implies parity, trees are width-depth DNFs querying < 2^depth variables;
    - root join: random depth-<=t tree families obey the bias wall with locality 2^t, and on large
      alive sets each such family loses some even-weight input.
"""
from __future__ import annotations

import cmath
import itertools
import json
import math
import random
import sys

sys.dont_write_bytecode = True

TOL = 1e-12


# ---------------------------------------------------------------------------
# Small helpers
# ---------------------------------------------------------------------------

def hw(bits) -> int:
    return sum(1 for b in bits if b)


def even_inputs(n: int):
    for x in itertools.product((0, 1), repeat=n):
        if hw(x) % 2 == 0:
            yield x


def php_wins(x, y) -> bool:
    return hw(y) % 2 == (hw(x) // 2) % 2


# ---------------------------------------------------------------------------
# Tiny statevector simulator (qubit 0 is the most significant bit of the index)
# ---------------------------------------------------------------------------

class State:
    def __init__(self, nq: int) -> None:
        self.nq = nq
        self.amp = [0j] * (1 << nq)
        self.amp[0] = 1 + 0j

    def _bit(self, idx: int, q: int) -> int:
        return (idx >> (self.nq - 1 - q)) & 1

    def h(self, q: int) -> None:
        s = 1 / math.sqrt(2)
        mask = 1 << (self.nq - 1 - q)
        a = self.amp
        for i in range(len(a)):
            if not i & mask:
                j = i | mask
                u, v = a[i], a[j]
                a[i], a[j] = s * (u + v), s * (u - v)

    def s(self, q: int) -> None:
        mask = 1 << (self.nq - 1 - q)
        for i in range(len(self.amp)):
            if i & mask:
                self.amp[i] *= 1j

    def cnot(self, c: int, t: int) -> None:
        cm = 1 << (self.nq - 1 - c)
        tm = 1 << (self.nq - 1 - t)
        a = self.amp
        for i in range(len(a)):
            if (i & cm) and not (i & tm):
                j = i | tm
                a[i], a[j] = a[j], a[i]

    def probs(self):
        return [abs(v) ** 2 for v in self.amp]


# ---------------------------------------------------------------------------
# A1: leakage-tolerant GHZ
# ---------------------------------------------------------------------------

GHZ_TRIPLES = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
BOOL_FUNS = [(0, 0), (0, 1), (1, 0), (1, 1)]  # f(0), f(1)


def ghz_win(t, f1, f2, f3) -> bool:
    x1, x2, x3 = t
    y = f1[x1] ^ f2[x2] ^ f3[x3]
    return y == (x1 | x2 | x3)


def local_ghz_strategies():
    return list(itertools.product(BOOL_FUNS, repeat=3))


def verify_local_ghz_ceiling() -> dict:
    strategies = local_ghz_strategies()
    counts = [sum(ghz_win(t, *s) for t in GHZ_TRIPLES) for s in strategies]
    excluded = {}
    for s, c in zip(strategies, counts):
        if c == 3:
            lost = [k for k, t in enumerate(GHZ_TRIPLES) if not ghz_win(t, *s)]
            excluded.setdefault(lost[0], s)
    return {
        "strategies": len(strategies),
        "max_wins": max(counts),
        "excluded_triples_realized": sorted(excluded),
        "witness_per_excluded_triple": {str(k): [list(f) for f in v] for k, v in excluded.items()},
    }


def kl(p, q) -> float:
    return sum(pi * math.log(pi / qi) for pi, qi in zip(p, q) if pi > 0)


def leaky_stats(weights, posts, wins):
    """weights[l], posts[l][t], wins[l][t] in {0,1}; returns (mutual information, win)."""
    unif = [0.25] * 4
    info = sum(w * kl(p, unif) for w, p in zip(weights, posts))
    win = sum(w * sum(p[t] * wins[l][t] for t in range(4)) for l, (w, p) in enumerate(zip(weights, posts)))
    return info, win


def threshold_strategy():
    ceiling = verify_local_ghz_ceiling()
    wit = ceiling["witness_per_excluded_triple"]
    weights = [0.25] * 4
    posts = [[0.0 if t == k else 1 / 3 for t in range(4)] for k in range(4)]
    wins = []
    for k in range(4):
        f = [tuple(v) for v in wit[str(k)]]
        wins.append([1 if ghz_win(t, *f) else 0 for t in GHZ_TRIPLES])
    marg = [sum(weights[l] * posts[l][t] for l in range(4)) for t in range(4)]
    info, win = leaky_stats(weights, posts, wins)
    return {"mutual_information": info, "log_4_3": math.log(4 / 3), "win": win,
            "marginal": marg}


def dv_bound(info: float, c: float) -> float:
    return (info + math.log((3 * math.exp(c) + 1) / 4)) / c


def optimal_curve(info: float) -> float:
    """psi(B) = 1 - eps*(B) where eps* solves eps log(4 eps) + (1-eps) log(4(1-eps)/3) = B."""
    if info >= math.log(4 / 3):
        return 1.0

    def b_of(eps: float) -> float:
        t1 = eps * math.log(4 * eps) if eps > 0 else 0.0
        return t1 + (1 - eps) * math.log(4 * (1 - eps) / 3)

    lo, hi = 0.0, 0.25  # b_of decreasing on [0, 1/4]
    for _ in range(200):
        mid = (lo + hi) / 2
        if b_of(mid) > info:
            lo = mid
        else:
            hi = mid
    return 1 - hi


def random_leaky_strategy(rng: random.Random, nl: int):
    strategies = local_ghz_strategies()
    resp = [rng.choice(strategies) for _ in range(nl)]
    wins = [[1 if ghz_win(t, *s) else 0 for t in GHZ_TRIPLES] for s in resp]
    # joint p(t, l) with uniform t-marginal: p(t, l) = 1/4 * r_t(l)
    joint = [[0.0] * nl for _ in range(4)]
    sharp = rng.choice([0.2, 1.0, 5.0])
    for t in range(4):
        raw = [rng.random() ** sharp for _ in range(nl)]
        if rng.random() < 0.5:
            # bias the hidden variable towards strategies that win on t (leakage)
            raw = [r * (1 + 4 * wins[l][t] * rng.random()) for l, r in enumerate(raw)]
        z = sum(raw)
        for l in range(nl):
            joint[t][l] = 0.25 * raw[l] / z
    weights = [sum(joint[t][l] for t in range(4)) for l in range(nl)]
    posts = [[joint[t][l] / weights[l] for t in range(4)] for l in range(nl)]
    return weights, posts, wins


def verify_leaky_bounds(trials: int = 3000, seed: int = 20261206) -> dict:
    rng = random.Random(seed)
    cs = [0.05, 0.25, 0.5, math.log(3), 2.0, 4.0, 8.0]
    worst_dv_slack = float("inf")
    worst_curve_slack = float("inf")
    below_threshold = 0
    below_threshold_max_win = 0.0
    for _ in range(trials):
        weights, posts, wins = random_leaky_strategy(rng, rng.randint(1, 8))
        info, win = leaky_stats(weights, posts, wins)
        for c in cs:
            worst_dv_slack = min(worst_dv_slack, dv_bound(info, c) - win)
        worst_curve_slack = min(worst_curve_slack, optimal_curve(info) - win)
        if info < math.log(4 / 3):
            below_threshold += 1
            below_threshold_max_win = max(below_threshold_max_win, win)
    table = []
    for b in [0.0, 0.01, 0.05, 0.1, math.log(6 / 5), 0.2, 0.25, math.log(4 / 3)]:
        best_dv = min(dv_bound(b, c) for c in [0.01 * k for k in range(1, 3000)])
        table.append({"B": b, "optimal_curve": optimal_curve(b), "dv_bound_at_log3": dv_bound(b, math.log(3)),
                      "best_dv_bound": best_dv})
    return {
        "trials": trials,
        "worst_dv_slack": worst_dv_slack,
        "worst_curve_slack": worst_curve_slack,
        "below_threshold_trials": below_threshold,
        "below_threshold_max_win": below_threshold_max_win,
        "curve_table": table,
    }


# ---------------------------------------------------------------------------
# A2: PHP on a cat state
# ---------------------------------------------------------------------------

def verify_php_cat(max_n: int = 6) -> dict:
    cases = 0
    max_loss = 0.0
    max_amp_err = 0.0
    for n in range(1, max_n + 1):
        for x in even_inputs(n):
            st = State(n)
            st.h(0)
            for q in range(1, n):
                st.cnot(0, q)  # prepare cat state (log-depth in general; advice in WKST Thm 2)
            for q in range(n):
                if x[q]:
                    st.s(q)
            for q in range(n):
                st.h(q)
            pr = st.probs()
            win = 0.0
            for idx, p in enumerate(pr):
                y = [(idx >> (n - 1 - q)) & 1 for q in range(n)]
                if php_wins(x, y):
                    win += p
                formula = (1 + (1j ** hw(x)) * ((-1) ** hw(y))) / math.sqrt(2 ** (n + 1))
                max_amp_err = max(max_amp_err, abs(st.amp[idx] - formula))
            max_loss = max(max_loss, abs(1 - win))
            cases += 1
    return {"cases": cases, "max_win_deficit": max_loss, "max_amplitude_error": max_amp_err}


# ---------------------------------------------------------------------------
# A2: RPHP on graphs via poor man's cat state
# ---------------------------------------------------------------------------

def grid_edges(rows: int, cols: int, comb_tree: bool):
    def v(r, c):
        return r * cols + c
    edges = []
    for c in range(cols - 1):
        edges.append((v(0, c), v(0, c + 1)))
    for c in range(cols):
        for r in range(rows - 1):
            edges.append((v(r, c), v(r + 1, c)))
    if not comb_tree:
        for r in range(1, rows):
            for c in range(cols - 1):
                edges.append((v(r, c), v(r, c + 1)))
    return rows * cols, edges


def path_edges(n: int):
    return n, [(i, i + 1) for i in range(n - 1)]


def consistent(z, d, edges) -> bool:
    return all((z[u] ^ z[w]) == d[k] for k, (u, w) in enumerate(edges))


def rphp_wins(x, y, d, edges) -> bool:
    n = len(x)
    for z in itertools.product((0, 1), repeat=n):
        if consistent(z, d, edges):
            inner = sum(a & b for a, b in zip(x, z))
            if hw(y) % 2 == (hw(x) // 2 + inner) % 2:
                return True
    return False


def run_rphp_circuit(n: int, edges, x):
    """Vertex qubits 0..n-1, edge qubits n..n+|E|-1. Returns list of (prob, d, y)."""
    ne = len(edges)
    st = State(n + ne)
    for q in range(n):
        st.h(q)
    for k, (u, w) in enumerate(edges):
        st.cnot(u, n + k)
        st.cnot(w, n + k)
    for q in range(n):
        if x[q]:
            st.s(q)
    for q in range(n):
        st.h(q)  # edge qubits are measured in Z; they commute with these vertex gates
    out = []
    nq = n + ne
    for idx, p in enumerate(st.probs()):
        if p > TOL:
            bits = [(idx >> (nq - 1 - q)) & 1 for q in range(nq)]
            out.append((p, tuple(bits[n:]), tuple(bits[:n])))
    return out


def verify_rphp_graphs() -> dict:
    graphs = {
        "path3": path_edges(3),
        "path4": path_edges(4),
        "cycle4": (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        "grid2x2_full": grid_edges(2, 2, comb_tree=False),
        "grid2x3_comb": grid_edges(2, 3, comb_tree=True),
        "grid2x3_full": grid_edges(2, 3, comb_tree=False),
    }
    report = {}
    for name, (n, edges) in graphs.items():
        worst = 0.0
        cases = 0
        for x in even_inputs(n):
            outcomes = run_rphp_circuit(n, edges, x)
            win = sum(p for p, d, y in outcomes if rphp_wins(x, y, d, edges))
            total = sum(p for p, _, _ in outcomes)
            worst = max(worst, abs(1 - win), abs(1 - total))
            cases += 1
        report[name] = {"inputs": cases, "max_win_deficit": worst}
    return report


# ---------------------------------------------------------------------------
# A2: classical parity-halving game and separated NC0 bound
# ---------------------------------------------------------------------------

def verify_game_ceiling(max_n: int = 7) -> dict:
    rows = []
    for n in range(1, max_n + 1):
        xs = list(even_inputs(n))
        best = 0
        for strat in itertools.product(BOOL_FUNS, repeat=n):
            w = sum(1 for x in xs if php_wins(x, [strat[i][x[i]] for i in range(n)]))
            best = max(best, w)
        bound = 0.5 + 2.0 ** (-math.ceil(n / 2))
        rows.append({"n": n, "best": best / len(xs), "ceiling": bound,
                     "sqrt_form": 0.5 + 2.0 ** (-n / 2)})
    return {"rows": rows}


def greedy_separated(n: int, deps):
    """Greedy (low-degree first) set S with |D_j cap S| <= 1 for every output j."""
    conflict = {i: set() for i in range(n)}
    for dj in deps:
        for a in dj:
            for b in dj:
                if a != b:
                    conflict[a].add(b)
    order = sorted(range(n), key=lambda i: len(conflict[i]))
    chosen, banned = [], set()
    for i in order:
        if i not in banned:
            chosen.append(i)
            banned |= conflict[i] | {i}
    return chosen


def verify_separated_bound(trials: int = 200, seed: int = 7) -> dict:
    rng = random.Random(seed)
    worst_ratio = 0.0
    worst_greedy_margin = None
    for _ in range(trials):
        n = rng.randint(4, 10)
        m = rng.randint(1, 12)
        ell = rng.randint(1, 3)
        deps = [tuple(sorted(rng.sample(range(n), rng.randint(1, ell)))) for _ in range(m)]
        tables = [{bits: rng.randint(0, 1) for bits in itertools.product((0, 1), repeat=len(dj))} for dj in deps]
        wins = losses = 0
        for x in itertools.product((0, 1), repeat=n):
            if hw(x) % 2:
                continue
            y = [tables[j][tuple(x[i] for i in deps[j])] for j in range(m)]
            if php_wins(x, y):
                wins += 1
            else:
                losses += 1
        sep = greedy_separated(n, deps)
        lhs = abs(wins - losses) * math.sqrt(2 ** len(sep))
        worst_ratio = max(worst_ratio, lhs / 2 ** n)
        margin = 2 * len(sep) * (ell * ((2 * m * ell) // n) + 1) - n
        worst_greedy_margin = margin if worst_greedy_margin is None else min(worst_greedy_margin, margin)
    return {"trials": trials, "worst_bias_ratio": worst_ratio, "worst_greedy_margin": worst_greedy_margin}


# ---------------------------------------------------------------------------
# A2: reduction and boundary trials
# ---------------------------------------------------------------------------

def comb_paths(rows: int, cols: int):
    """Routing paths (edge index lists) from root (0,0) in the comb tree of grid_edges."""
    n, edges = grid_edges(rows, cols, comb_tree=True)
    index = {e: k for k, e in enumerate(edges)}
    paths = []
    for r in range(rows):
        for c in range(cols):
            p = [index[(cc, cc + 1)] for cc in range(c)]
            p += [index[(rr * cols + c, (rr + 1) * cols + c)] for rr in range(r)]
            paths.append(p)
    return n, edges, paths


def verify_reduction(trials: int = 400, seed: int = 11) -> dict:
    rng = random.Random(seed)
    n, edges, paths = comb_paths(3, 3)
    agree = 0
    for _ in range(trials):
        x = [rng.randint(0, 1) for _ in range(n)]
        if hw(x) % 2:
            x[0] ^= 1
        y = [rng.randint(0, 1) for _ in range(n)]
        d = [rng.randint(0, 1) for _ in range(len(edges))]
        extra = [x[v] & d[e] for v in range(n) for e in paths[v]]
        if rphp_wins(x, y, d, edges) == php_wins(x, list(y) + extra):
            agree += 1
    max_len = max(len(p) for p in paths)
    return {"trials": trials, "agree": agree, "vertices": n, "max_path_length": max_len,
            "extra_outputs": sum(len(p) for p in paths)}


def verify_line_cheat(max_n: int = 10) -> dict:
    """WKST footnote 5: on the path graph, y = 0 and d_i = x_i solves RPHP with certainty."""
    worst = 1.0
    for n in range(2, max_n + 1):
        _, edges = path_edges(n)
        for x in even_inputs(n):
            d = [x[i] for i in range(n - 1)]
            # z_0 = 0, z_{i+1} = z_i xor d_i is the unique (up to complement) consistent z
            z = [0]
            for i in range(n - 1):
                z.append(z[-1] ^ d[i])
            inner = sum(a & b for a, b in zip(x, z))
            ok = 0 == (hw(x) // 2 + inner) % 2
            worst = min(worst, 1.0 if ok else 0.0)
    return {"max_n": max_n, "min_success": worst}


def verify_quadratic_and_gates(max_n: int = 10) -> dict:
    """PHP_{n, n(n-1)/2}: outputs x_i AND x_j (i<j) have parity C(|x|,2) = |x|/2 mod 2."""
    worst = 1.0
    for n in range(1, max_n + 1):
        for x in even_inputs(n):
            y = [x[i] & x[j] for i in range(n) for j in range(i + 1, n)]
            worst = min(worst, 1.0 if php_wins(x, y) else 0.0)
    return {"max_n": max_n, "min_success": worst}


def grid_line_cheat_success(rows: int = 3, cols: int = 3) -> dict:
    """The line cheat transplanted to the comb tree (d_e = x_{child endpoint}) is no longer exact."""
    n, edges, _ = comb_paths(rows, cols)
    wins = total = 0
    for x in even_inputs(n):
        d = [x[w] for (_, w) in edges]
        if rphp_wins(x, [0] * n, d, edges):
            wins += 1
        total += 1
    return {"vertices": n, "success": wins / total}


# ---------------------------------------------------------------------------
# A2: random restrictions collapse width-w DNFs (empirical Hastad tail)
# ---------------------------------------------------------------------------

def dt_depth(f, alive):
    """Exact minimal decision-tree depth of f restricted to the alive variables (memoized)."""
    memo = {}

    def go(assign):
        key = tuple(sorted(assign.items()))
        if key in memo:
            return memo[key]
        free = [v for v in alive if v not in assign]
        vals = set()
        for bits in itertools.product((0, 1), repeat=len(free)):
            full = dict(assign)
            full.update(zip(free, bits))
            vals.add(f(full))
            if len(vals) > 1:
                break
        if len(vals) <= 1:
            memo[key] = 0
            return 0
        best = min(1 + max(go({**assign, v: 0}), go({**assign, v: 1})) for v in free)
        memo[key] = best
        return best

    return go({})


def verify_switching_tail(trials: int = 300, seed: int = 3, n: int = 40, width: int = 2,
                          terms: int = 30, p: float = 0.08, ts=(1, 2, 3)) -> dict:
    rng = random.Random(seed)
    exceed = {t: 0 for t in ts}
    alive_total = 0
    for _ in range(trials):
        dnf = [[(v, rng.randint(0, 1)) for v in rng.sample(range(n), width)] for _ in range(terms)]
        rho = {}
        alive = []
        for v in range(n):
            if rng.random() < p:
                alive.append(v)
            else:
                rho[v] = rng.randint(0, 1)
        alive_total += len(alive)

        def f(assign, dnf=dnf, rho=rho):
            full = {**rho, **assign}
            return int(any(all(full[v] == b for v, b in term) for term in dnf))

        depth = dt_depth(f, alive)
        for t in ts:
            if depth >= t:
                exceed[t] += 1
    return {"trials": trials, "n": n, "width": width, "terms": terms, "p": p,
            "tails": [{"t": t, "empirical": exceed[t] / trials, "hastad_bound": (5 * p * width) ** t}
                      for t in ts],
            "mean_alive": alive_total / trials}


# ---------------------------------------------------------------------------
# A2: AC0SwitchingWall (deterministic half of Hastad) and the collapsed join
# ---------------------------------------------------------------------------

def parity(bits) -> int:
    return hw(bits) % 2


def verify_parity_depth_wall(max_n: int = 5) -> dict:
    """Exact minimal DT depth of parity on every subcube equals the alive count."""
    cases = mismatches = 0
    for n in range(1, max_n + 1):
        for alive_mask in itertools.product((0, 1), repeat=n):
            alive = [i for i in range(n) if alive_mask[i]]
            fixed = [i for i in range(n) if not alive_mask[i]]
            for zbits in itertools.product((0, 1), repeat=len(fixed)):
                rho = dict(zip(fixed, zbits))

                def f(assign, rho=rho, n=n):
                    full = {**rho, **assign}
                    return parity([full[i] for i in range(n)])

                cases += 1
                if dt_depth(f, alive) != len(alive):
                    mismatches += 1
    return {"max_n": max_n, "subcubes": cases, "mismatches": mismatches}


def verify_parity_no_short_implicant(max_n: int = 5) -> dict:
    """No consistent term of width < n implies parity on the full cube (the width wall's core)."""
    short_implicants = 0
    terms_checked = 0
    for n in range(1, max_n + 1):
        cube = list(itertools.product((0, 1), repeat=n))
        for width in range(0, n):
            for vars_ in itertools.combinations(range(n), width):
                for vals in itertools.product((0, 1), repeat=width):
                    terms_checked += 1
                    sat = [x for x in cube if all(x[v] == b for v, b in zip(vars_, vals))]
                    if sat and all(parity(x) == 1 for x in sat):
                        short_implicants += 1
    return {"max_n": max_n, "terms_checked": terms_checked, "short_implicants": short_implicants}


def random_tree(rng: random.Random, n: int, depth: int):
    if depth == 0 or rng.random() < 0.25:
        return ("leaf", rng.randint(0, 1))
    return ("node", rng.randrange(n), random_tree(rng, n, depth - 1), random_tree(rng, n, depth - 1))


def tree_eval(t, x) -> int:
    while t[0] == "node":
        t = t[3] if x[t[1]] else t[2]
    return t[1]


def tree_depth(t) -> int:
    return 0 if t[0] == "leaf" else 1 + max(tree_depth(t[2]), tree_depth(t[3]))


def tree_vars(t) -> set:
    return set() if t[0] == "leaf" else {t[1]} | tree_vars(t[2]) | tree_vars(t[3])


def tree_dnf(t):
    if t[0] == "leaf":
        return [[]] if t[1] else []
    return [[(t[1], 0)] + c for c in tree_dnf(t[2])] + [[(t[1], 1)] + c for c in tree_dnf(t[3])]


def dnf_eval(dnf, x) -> int:
    return int(any(all(x[v] == b for v, b in term) for term in dnf))


def verify_tree_normal_forms(trials: int = 300, seed: int = 5) -> dict:
    rng = random.Random(seed)
    eval_mismatch = width_violations = vars_violations = 0
    for _ in range(trials):
        n = rng.randint(1, 7)
        t = random_tree(rng, n, rng.randint(0, 4))
        d = tree_depth(t)
        dnf = tree_dnf(t)
        if len(tree_vars(t)) + 1 > 2 ** d:
            vars_violations += 1
        if any(len(c) > d for c in dnf):
            width_violations += 1
        for x in itertools.product((0, 1), repeat=n):
            if dnf_eval(dnf, x) != tree_eval(t, x):
                eval_mismatch += 1
    return {"trials": trials, "eval_mismatch": eval_mismatch, "width_violations": width_violations,
            "vars_violations": vars_violations}


def verify_collapsed_ceiling(trials: int = 150, seed: int = 13) -> dict:
    """Random depth-<=t tree families: the bias wall with locality |vars| <= 2^t - 1 (root join)."""
    rng = random.Random(seed)
    worst_ratio = 0.0
    worst_margin = None
    for _ in range(trials):
        n = rng.randint(4, 10)
        m = rng.randint(1, 10)
        t = rng.randint(0, 2)
        trees = [random_tree(rng, n, t) for _ in range(m)]
        deps = [tuple(sorted(tree_vars(tr))) for tr in trees]
        wins = losses = 0
        for x in itertools.product((0, 1), repeat=n):
            if hw(x) % 2:
                continue
            y = [tree_eval(tr, x) for tr in trees]
            if php_wins(x, y):
                wins += 1
            else:
                losses += 1
        sep = greedy_separated(n, deps)
        worst_ratio = max(worst_ratio, abs(wins - losses) * math.sqrt(2 ** len(sep)) / 2 ** n)
        ell = 2 ** t
        margin = 2 * len(sep) * (ell * ((2 * m * ell) // n) + 1) - n
        worst_margin = margin if worst_margin is None else min(worst_margin, margin)
    return {"trials": trials, "worst_bias_ratio": worst_ratio, "worst_greedy_margin": worst_margin}


def verify_collapsed_loses(trials: int = 60, seed: int = 17, n: int = 12) -> dict:
    """When 4 (2^t floor(2 m 2^t / n) + 1) < n, every collapsed family loses some even input."""
    rng = random.Random(seed)
    eligible = lost_somewhere = 0
    by_depth = {0: 0, 1: 0}
    for _ in range(trials):
        t = rng.randint(0, 1)
        m = rng.randint(1, 3)
        k = 2 ** t * ((2 * m * 2 ** t) // n) + 1
        if not 4 * k < n:
            continue
        eligible += 1
        by_depth[t] += 1
        trees = [random_tree(rng, n, t) for _ in range(m)]
        for x in itertools.product((0, 1), repeat=n):
            if hw(x) % 2 == 0 and not php_wins(x, [tree_eval(tr, x) for tr in trees]):
                lost_somewhere += 1
                break
    return {"n": n, "eligible": eligible, "eligible_by_depth": by_depth, "lost_somewhere": lost_somewhere}


def verify_collapsed_rphp_ceiling(trials: int = 40, seed: int = 19, rows: int = 2, cols: int = 3) -> dict:
    """collapsed_rphp_success_le on the comb grid (full cube, A = V): random depth-<=t trees for every
    vertex output Y_v and edge output Dd_e. Checks (i) every RPHP win is a PHP win of the parity-lifted
    family (rphp_reduction_correct), (ii) RPHP success <= 1/2 + 1/sqrt(2)^|S| for the greedy separated S
    of the lifted read sets {vars(TY_v)} and {v} | vars(TD_e) (locality <= 2^t + 1), (iii) the greedy
    size bound |V| <= 2|S|((2^t+1) floor(2 m' (2^t+1) / |V|) + 1) with m' = |V| + sum_v |walk v|."""
    rng = random.Random(seed)
    n, edges, paths = comb_paths(rows, cols)
    m_lift = n + sum(len(p) for p in paths)
    evens = 2 ** (n - 1)
    injection_failures = ceiling_violations = 0
    worst_slack = None
    worst_margin = None
    best_success = 0.0
    for _ in range(trials):
        t = rng.randint(0, 2)
        ty = [random_tree(rng, n, t) for _ in range(n)]
        td = [random_tree(rng, n, t) for _ in range(len(edges))]
        wins = 0
        for x in even_inputs(n):
            y = [tree_eval(tr, x) for tr in ty]
            d = [tree_eval(tr, x) for tr in td]
            if rphp_wins(x, y, d, edges):
                wins += 1
                extra = [x[v] & d[e] for v in range(n) for e in paths[v]]
                if not php_wins(x, y + extra):
                    injection_failures += 1
        deps = [tuple(sorted(tree_vars(tr))) for tr in ty]
        deps += [tuple(sorted({v} | tree_vars(td[e]))) for v in range(n) for e in paths[v]]
        sep = greedy_separated(n, deps)
        success = wins / evens
        ceiling = 0.5 + 1.0 / math.sqrt(2) ** len(sep)
        if success > ceiling + TOL:
            ceiling_violations += 1
        slack = ceiling - success
        worst_slack = slack if worst_slack is None else min(worst_slack, slack)
        best_success = max(best_success, success)
        ell = 2 ** t + 1
        margin = 2 * len(sep) * (ell * ((2 * m_lift * ell) // n) + 1) - n
        worst_margin = margin if worst_margin is None else min(worst_margin, margin)
    return {"trials": trials, "vertices": n, "lifted_outputs": m_lift,
            "injection_failures": injection_failures, "ceiling_violations": ceiling_violations,
            "worst_ceiling_slack": worst_slack, "best_rphp_success": best_success,
            "worst_greedy_margin": worst_margin}


def main() -> int:
    report = {
        "A1_local_ghz_ceiling": verify_local_ghz_ceiling(),
        "A1_threshold_strategy": threshold_strategy(),
        "A1_leaky_bounds": verify_leaky_bounds(),
        "A2_php_cat": verify_php_cat(),
        "A2_rphp_graphs": verify_rphp_graphs(),
        "A2_game_ceiling": verify_game_ceiling(),
        "A2_separated_bound": verify_separated_bound(),
        "A2_reduction": verify_reduction(),
        "A2_line_cheat": verify_line_cheat(),
        "A2_grid_line_cheat": grid_line_cheat_success(),
        "A2_quadratic_and_gates": verify_quadratic_and_gates(),
        "A2_switching_tail": verify_switching_tail(),
        "A2_parity_depth_wall": verify_parity_depth_wall(),
        "A2_parity_no_short_implicant": verify_parity_no_short_implicant(),
        "A2_tree_normal_forms": verify_tree_normal_forms(),
        "A2_collapsed_ceiling": verify_collapsed_ceiling(),
        "A2_collapsed_loses": verify_collapsed_loses(),
        "A2_collapsed_rphp_ceiling": verify_collapsed_rphp_ceiling(),
    }
    print(json.dumps(report, indent=2, default=str))
    return 0


if __name__ == "__main__":
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        import os
        os.execv(sys.executable, [sys.executable, "-B", "-O", *sys.argv])
    raise SystemExit(main())
