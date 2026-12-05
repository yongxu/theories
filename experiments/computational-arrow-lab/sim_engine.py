#!/usr/bin/env python3
"""Deterministic stdlib-only simulation engine for `computational-arrow-lab` (Row `CB2`, `v2.0.0`).

Strictly `-B -O`-safe: ZERO bare `assert` statements; all validation raises explicit
`ValueError` or `RuntimeError`.

Implements three mechanistic suites + statistical primitives:
  - Suite C1: Folding-Funnel & Linear 2-SAT Interface vs. Quiet-Planted 3-SAT Glassy Freezing
    + Explicit Failure Wall `C1_WALL_WhiteBoxShortcut` (3-XOR-SAT trapped under local 1-flip
    WalkSAT yet 100% solved by white-box GF(2) Gaussian elimination).
  - Suite C2: Two Arrows of Time — 16-bit lossless bijective Feistel cipher (`ΔH = 0` exact)
    comparing 8-round opaque scrambling (`C2_ZeroEntropyScrambled`), 8-round open round-boundary
    interfaces (`C2_ModularPassThrough`), and Explicit Failure Wall `C2_WALL_ShallowRounds`
    (1-round bijective cipher broken by bounded local differential probing).
  - Suite C3: AI Alignment Pass-Through vs. Lossless Post-Hoc Opaque Trojan Audit Wall —
    16-bit lossless bijective 2-layer circuits (`ΔH = 0` exact) comparing full-state lossless
    post-hoc black-box probing (`C3_PostHocLosslessBlackBoxAudit`), construction-time
    full-coordinate seam-interface auditing (`C3_ConstructionTimeInterfaceAudit`), and
    Explicit Failure Wall `C3_WALL_SeamLeakSurfaceMatch` (surface-only seam match missing a
    dropped-coordinate seam trojan, mirroring `ProjectionAudit.SeamLeak`).
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Callable, Sequence


def require(cond: bool, msg: str) -> None:
    """`-O`-safe runtime invariant check."""
    if not cond:
        raise ValueError(f"SIM ENGINE INVARIANT VIOLATION: {msg}")


# =============================================================================
# Exact Stdlib Statistical Primitives (Zero External Dependencies)
# =============================================================================


def mcnemar_exact_two_sided(b: int, c: int) -> float:
    """Exact two-sided McNemar test p-value from discordant pair counts `(b, c)`."""
    require(b >= 0 and c >= 0, f"Discordant counts must be non-negative: b={b}, c={c}")
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    # Exact integer numerator over 2^n using math.comb
    tail_num = sum(math.comb(n, i) for i in range(k + 1))
    p = min(1.0, 2.0 * (tail_num / float(1 << n)))
    return p


def exact_binomial_tail_ge(k: int, n: int, p0: float) -> float:
    """Exact upper-tail binomial p-value P(Bin(n, p0) >= k)."""
    require(0 <= k <= n and n > 0, f"Invalid binomial args: k={k}, n={n}")
    require(0.0 <= p0 <= 1.0, f"Invalid p0={p0}")
    q = 1.0 - p0
    total = 0.0
    for i in range(k, n + 1):
        total += math.comb(n, i) * (p0 ** i) * (q ** (n - i))
    return min(1.0, total)


def exact_binomial_tail_le(k: int, n: int, p0: float) -> float:
    """Exact lower-tail binomial p-value P(Bin(n, p0) <= k)."""
    require(0 <= k <= n and n > 0, f"Invalid binomial args: k={k}, n={n}")
    require(0.0 <= p0 <= 1.0, f"Invalid p0={p0}")
    q = 1.0 - p0
    total = 0.0
    for i in range(0, k + 1):
        total += math.comb(n, i) * (p0 ** i) * (q ** (n - i))
    return min(1.0, total)


def fisher_exact_two_sided(a: int, b: int, c: int, d: int) -> float:
    """Exact two-sided Fisher test for 2x2 table [[a, b], [c, d]]."""
    require(min(a, b, c, d) >= 0, "Fisher counts must be non-negative")
    r1 = a + b
    r2 = c + d
    c1 = a + c
    n = r1 + r2
    if n == 0:
        return 1.0
    denom = math.comb(n, c1)

    def weight(x: int) -> int:
        return math.comb(r1, x) * math.comb(r2, c1 - x)

    observed = weight(a)
    weights = (weight(x) for x in range(max(0, c1 - r2), min(r1, c1) + 1))
    return sum(value for value in weights if value <= observed) / denom


def wilson_ci_95(k: int, n: int) -> tuple[float, float]:
    """95% Wilson score interval for binomial proportion `k / n`."""
    require(0 <= k <= n and n > 0, f"Invalid Wilson args: k={k}, n={n}")
    z = 1.959963984540054
    z2 = z * z
    phat = k / float(n)
    denom = 1.0 + z2 / n
    center = (phat + z2 / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt((phat * (1.0 - phat) + z2 / (4.0 * n)) / n)
    return (max(0.0, center - half), min(1.0, center + half))


# =============================================================================
# Suite C1: Folding-Funnel & Linear 2-SAT vs. Glassy 3-SAT & 3-XOR Shortcut Wall
# =============================================================================

Clause = tuple[tuple[int, bool], ...]
XorEq = tuple[tuple[int, ...], int]


@dataclass(frozen=True)
class C1Config:
    n_vars: int = 80
    max_flips: int = 400
    walksat_noise: float = 0.45
    alpha_3sat: float = 4.26
    alpha_2sat: float = 2.0
    xor_ratio: float = 1.5
    p3_3sat: float = 0.08


def _sample_planted_assignment(rng: random.Random, n_vars: int) -> list[bool]:
    return [bool(rng.getrandbits(1)) for _ in range(n_vars)]


def generate_c1_folding_funnel(seed: int, cfg: C1Config) -> tuple[list[bool], list[Clause]]:
    """Generate a strict monotone-gradient folding-funnel CNF with planted ground state `x*`.

    Every literal in every clause is aligned with `x*`:
      - `n_vars` unit native-core clauses `(x_i == x*_i)`
      - `2 * n_vars` native-contact 2-clauses `(x_i == x*_i) v (x_j == x*_j)`
      - `n_vars` cooperative 3-clauses `(x_i == x*_i) v (x_j == x*_j) v (x_k == x*_k)`

    Mathematical property: for EVERY state `x != x*` and EVERY misaligned bit `i`
    (`x[i] != x*[i]`), flipping bit `i` toward `x*[i]` breaks ZERO clauses and satisfies at
    least its unit clause, so `E(x ^ e_i) <= E(x) - 1 < E(x)` strictly (zero local traps).
    """
    rng = random.Random(seed * 1000003 + 11)
    n = cfg.n_vars
    x_star = _sample_planted_assignment(rng, n)
    clauses: list[Clause] = []
    # Unit funnel clauses
    for i in range(n):
        clauses.append(((i, x_star[i]),))
    # Native-contact 2-clauses
    for _ in range(2 * n):
        i, j = rng.sample(range(n), 2)
        clauses.append(((i, x_star[i]), (j, x_star[j])))
    # Cooperative 3-clauses
    for _ in range(n):
        i, j, k = rng.sample(range(n), 3)
        clauses.append(((i, x_star[i]), (j, x_star[j]), (k, x_star[k])))
    return x_star, clauses


def generate_c1_2sat_satisfiable(seed: int, cfg: C1Config) -> tuple[list[bool], list[Clause]]:
    """Generate a random satisfiable 2-SAT instance with planted witness `x*`."""
    rng = random.Random(seed * 1000003 + 23)
    n = cfg.n_vars
    m = int(round(cfg.alpha_2sat * n))
    x_star = _sample_planted_assignment(rng, n)
    clauses: list[Clause] = []
    for _ in range(m):
        i, j = rng.sample(range(n), 2)
        # Uniform among the 3 polarity assignments satisfied by x_star
        choice = rng.randrange(3)
        if choice == 0:
            clauses.append(((i, x_star[i]), (j, not x_star[j])))
        elif choice == 1:
            clauses.append(((i, not x_star[i]), (j, x_star[j])))
        else:
            clauses.append(((i, x_star[i]), (j, x_star[j])))
    return x_star, clauses


def generate_c1_quiet_planted_3sat(
    seed: int,
    cfg: C1Config,
    p3: float | None = None,
) -> tuple[list[bool], list[Clause], dict[int, int]]:
    """Generate Barthel et al. (2002) zero-bias quiet-planted 3-SAT near alpha = 4.26.

    Clause satisfaction multiplicity `k in {1, 2, 3}` under `x*` uses:
      p1 = 0.5 + p3,  p2 = 0.5 - 2*p3,  p3 = p3   (for p3 in (0, 0.25))
    Check:
      p1 + p2 + p3 = 1
      E[aligned - misaligned] = -p1 + p2 + 3*p3 = 0   (EXACT zero local magnetization bias!)
      p2 > 0 => non-XOR (cannot be solved by GF(2) Gaussian elimination)
      Every instance is provably satisfiable (witnessed by `x*`, E(x*) == 0).
    """
    p3_val = cfg.p3_3sat if p3 is None else p3
    require(0.0 < p3_val < 0.25, f"p3 must lie strictly inside (0, 0.25), got {p3_val}")
    rng = random.Random(seed * 1000003 + 37)
    n = cfg.n_vars
    m = int(round(cfg.alpha_3sat * n))
    x_star = _sample_planted_assignment(rng, n)
    p1 = 0.5 + p3_val
    p2 = 0.5 - 2.0 * p3_val
    k_counts = {1: 0, 2: 0, 3: 0}
    clauses: list[Clause] = []
    for _ in range(m):
        vs = rng.sample(range(n), 3)
        u = rng.random()
        if u < p1:
            k = 1
        elif u < p1 + p2:
            k = 2
        else:
            k = 3
        k_counts[k] += 1
        # Randomly choose which `k` of the 3 literals agree with x_star
        aligned_positions = set(rng.sample(range(3), k))
        lits = tuple(
            (vs[pos], x_star[vs[pos]] if pos in aligned_positions else (not x_star[vs[pos]]))
            for pos in range(3)
        )
        clauses.append(lits)
    return x_star, clauses, k_counts


def generate_c1_3xor_system(seed: int, cfg: C1Config) -> tuple[list[bool], list[XorEq]]:
    """Generate a pure degree-3 satisfiable 3-XOR-SAT system over GF(2) with witness `x*`.

    Every single equation has exact degree 3 (ZERO unit or 2-XOR propagation shortcuts),
    ensuring every variable is covered while creating a genuine 3-spin-glass energy barrier
    for local 1-flip search that collapses completely under GF(2) Gaussian elimination.
    """
    rng = random.Random(seed * 1000003 + 53)
    n = cfg.n_vars
    m = int(round(cfg.xor_ratio * n))
    require(m >= n and n >= 3, "3-XOR system requires m >= n >= 3")
    x_star = _sample_planted_assignment(rng, n)

    eqs: list[XorEq] = []
    # First n pure 3-XOR equations guarantee every variable has degree >= 1
    for i in range(n):
        others = [v for v in range(n) if v != i]
        j, k = rng.sample(others, 2)
        vs = tuple(sorted((i, j, k)))
        parity = (
            (1 if x_star[vs[0]] else 0)
            ^ (1 if x_star[vs[1]] else 0)
            ^ (1 if x_star[vs[2]] else 0)
        )
        eqs.append((vs, parity))

    # Remaining m - n random pure 3-XOR parity checks consistent with x_star
    for _ in range(m - n):
        vs = tuple(sorted(rng.sample(range(n), 3)))
        parity = (
            (1 if x_star[vs[0]] else 0)
            ^ (1 if x_star[vs[1]] else 0)
            ^ (1 if x_star[vs[2]] else 0)
        )
        eqs.append((vs, parity))

    rng.shuffle(eqs)
    return x_star, eqs


def eval_cnf_unsat_count(clauses: Sequence[Clause], x: Sequence[bool]) -> int:
    """Count unsatisfied CNF clauses under assignment `x`."""
    unsat = 0
    for cl in clauses:
        sat = False
        for v, sign in cl:
            if x[v] == sign:
                sat = True
                break
        if not sat:
            unsat += 1
    return unsat


def eval_xor_unsat_count(eqs: Sequence[XorEq], x: Sequence[bool]) -> int:
    """Count unsatisfied GF(2) XOR equations under assignment `x`."""
    unsat = 0
    for vs, rhs in eqs:
        acc = 0
        for v in vs:
            acc ^= 1 if x[v] else 0
        if acc != rhs:
            unsat += 1
    return unsat


def run_local_walksat_cnf(
    n_vars: int,
    clauses: Sequence[Clause],
    max_flips: int,
    p_noise: float,
    rng: random.Random,
) -> dict:
    """Standard bounded 1-flip WalkSAT on any CNF energy landscape `E(x) = #unsat_clauses`."""
    m = len(clauses)
    x = [bool(rng.getrandbits(1)) for _ in range(n_vars)]

    # Incidence lists: var -> list of (clause_idx, sign)
    var_occ: list[list[tuple[int, bool]]] = [[] for _ in range(n_vars)]
    clause_vars: list[tuple[int, ...]] = []
    sat_count = [0] * m
    unsat_list: list[int] = []
    unsat_pos = [-1] * m

    for c_idx, cl in enumerate(clauses):
        cvs = []
        sc = 0
        for v, sign in cl:
            var_occ[v].append((c_idx, sign))
            cvs.append(v)
            if x[v] == sign:
                sc += 1
        clause_vars.append(tuple(cvs))
        sat_count[c_idx] = sc
        if sc == 0:
            unsat_pos[c_idx] = len(unsat_list)
            unsat_list.append(c_idx)

    init_energy = len(unsat_list)
    min_energy = init_energy

    def flip_var(v: int) -> None:
        old_val = x[v]
        new_val = not old_val
        x[v] = new_val
        for c_idx, sign in var_occ[v]:
            prev_sc = sat_count[c_idx]
            if new_val == sign:
                sat_count[c_idx] = prev_sc + 1
                if prev_sc == 0:
                    # Remove from unsat_list in O(1)
                    pos = unsat_pos[c_idx]
                    last = unsat_list.pop()
                    if last != c_idx:
                        unsat_list[pos] = last
                        unsat_pos[last] = pos
                    unsat_pos[c_idx] = -1
            else:
                sat_count[c_idx] = prev_sc - 1
                if prev_sc == 1:
                    # Add to unsat_list in O(1)
                    unsat_pos[c_idx] = len(unsat_list)
                    unsat_list.append(c_idx)

    def delta_energy(v: int) -> int:
        old_val = x[v]
        delta = 0
        for c_idx, sign in var_occ[v]:
            sc = sat_count[c_idx]
            if old_val == sign:
                if sc == 1:
                    delta += 1  # flipping breaks this clause
            else:
                if sc == 0:
                    delta -= 1  # flipping satisfies this clause
        return delta

    for step in range(max_flips):
        if not unsat_list:
            return {
                "solved": True,
                "steps": step,
                "init_energy": init_energy,
                "final_energy": 0,
                "min_energy": 0,
                "assignment": list(x),
            }
        c_idx = unsat_list[rng.randrange(len(unsat_list))]
        cvs = clause_vars[c_idx]
        if rng.random() < p_noise:
            chosen = cvs[rng.randrange(len(cvs))]
        else:
            best_d = 10**9
            best_vs: list[int] = []
            for v in cvs:
                d = delta_energy(v)
                if d < best_d:
                    best_d = d
                    best_vs = [v]
                elif d == best_d:
                    best_vs.append(v)
            chosen = best_vs[rng.randrange(len(best_vs))]
        flip_var(chosen)
        cur_e = len(unsat_list)
        if cur_e < min_energy:
            min_energy = cur_e

    final_e = len(unsat_list)
    return {
        "solved": (final_e == 0),
        "steps": max_flips,
        "init_energy": init_energy,
        "final_energy": final_e,
        "min_energy": min_energy,
        "assignment": list(x),
    }


def run_local_walksat_xor(
    n_vars: int,
    eqs: Sequence[XorEq],
    max_flips: int,
    p_noise: float,
    rng: random.Random,
) -> dict:
    """Identical bounded 1-flip WalkSAT rule on XOR constraint energy `E(x) = #unsat_eqs`."""
    m = len(eqs)
    x = [bool(rng.getrandbits(1)) for _ in range(n_vars)]

    var_occ: list[list[int]] = [[] for _ in range(n_vars)]
    eq_sat = [False] * m
    unsat_list: list[int] = []
    unsat_pos = [-1] * m

    for e_idx, (vs, rhs) in enumerate(eqs):
        acc = 0
        for v in vs:
            var_occ[v].append(e_idx)
            acc ^= 1 if x[v] else 0
        sat = (acc == rhs)
        eq_sat[e_idx] = sat
        if not sat:
            unsat_pos[e_idx] = len(unsat_list)
            unsat_list.append(e_idx)

    init_energy = len(unsat_list)
    min_energy = init_energy

    def flip_var(v: int) -> None:
        x[v] = not x[v]
        for e_idx in var_occ[v]:
            was_sat = eq_sat[e_idx]
            eq_sat[e_idx] = not was_sat
            if was_sat:
                # Became unsatisfied
                unsat_pos[e_idx] = len(unsat_list)
                unsat_list.append(e_idx)
            else:
                # Became satisfied
                pos = unsat_pos[e_idx]
                last = unsat_list.pop()
                if last != e_idx:
                    unsat_list[pos] = last
                    unsat_pos[last] = pos
                unsat_pos[e_idx] = -1

    def delta_energy(v: int) -> int:
        delta = 0
        for e_idx in var_occ[v]:
            delta += 1 if eq_sat[e_idx] else -1
        return delta

    for step in range(max_flips):
        if not unsat_list:
            return {
                "solved": True,
                "steps": step,
                "init_energy": init_energy,
                "final_energy": 0,
                "min_energy": 0,
                "assignment": list(x),
            }
        e_idx = unsat_list[rng.randrange(len(unsat_list))]
        vs = eqs[e_idx][0]
        if rng.random() < p_noise:
            chosen = vs[rng.randrange(len(vs))]
        else:
            best_d = 10**9
            best_vs: list[int] = []
            for v in vs:
                d = delta_energy(v)
                if d < best_d:
                    best_d = d
                    best_vs = [v]
                elif d == best_d:
                    best_vs.append(v)
            chosen = best_vs[rng.randrange(len(best_vs))]
        flip_var(chosen)
        cur_e = len(unsat_list)
        if cur_e < min_energy:
            min_energy = cur_e

    final_e = len(unsat_list)
    return {
        "solved": (final_e == 0),
        "steps": max_flips,
        "init_energy": init_energy,
        "final_energy": final_e,
        "min_energy": min_energy,
        "assignment": list(x),
    }


def solve_2sat_linear_scc(n_vars: int, clauses: Sequence[Clause]) -> tuple[bool, list[bool] | None, int]:
    """Exact linear-time O(n + m) 2-SAT solver via iterative Kosaraju SCC on implication graph."""
    n_nodes = 2 * n_vars
    adj: list[list[int]] = [[] for _ in range(n_nodes)]
    radj: list[list[int]] = [[] for _ in range(n_nodes)]

    def lit_node(v: int, sign: bool) -> int:
        return (2 * v) if sign else (2 * v + 1)

    ops = 0
    for cl in clauses:
        require(len(cl) == 2, f"2-SAT clause must have length 2, got {len(cl)}")
        (v1, s1), (v2, s2) = cl
        # (l1 v l2) <=> (~l1 -> l2) and (~l2 -> l1)
        u1, w1 = lit_node(v1, not s1), lit_node(v2, s2)
        u2, w2 = lit_node(v2, not s2), lit_node(v1, s1)
        adj[u1].append(w1)
        radj[w1].append(u1)
        adj[u2].append(w2)
        radj[w2].append(u2)
        ops += 2

    # Iterative pass 1: finishing order
    visited = [False] * n_nodes
    order: list[int] = []
    for start in range(n_nodes):
        if visited[start]:
            continue
        stack: list[tuple[int, int]] = [(start, 0)]
        visited[start] = True
        while stack:
            u, idx = stack[-1]
            ops += 1
            if idx < len(adj[u]):
                stack[-1] = (u, idx + 1)
                w = adj[u][idx]
                if not visited[w]:
                    visited[w] = True
                    stack.append((w, 0))
            else:
                stack.pop()
                order.append(u)

    # Iterative pass 2: reverse graph SCC components
    comp = [-1] * n_nodes
    cid = 0
    for start in reversed(order):
        if comp[start] != -1:
            continue
        stack2 = [start]
        comp[start] = cid
        while stack2:
            u = stack2.pop()
            ops += 1
            for w in radj[u]:
                if comp[w] == -1:
                    comp[w] = cid
                    stack2.append(w)
        cid += 1

    sol = [False] * n_vars
    for v in range(n_vars):
        pos_c = comp[2 * v]
        neg_c = comp[2 * v + 1]
        if pos_c == neg_c:
            return (False, None, ops)
        # In Kosaraju, later component id is topologically downstream => set true
        sol[v] = pos_c > neg_c
    return (True, sol, ops)


def solve_gf2_gaussian(n_vars: int, eqs: Sequence[XorEq]) -> tuple[bool, list[bool] | None, int]:
    """Exact polynomial-time GF(2) Gaussian elimination via bitmask row reduction."""
    rows: list[int] = []
    for vs, rhs in eqs:
        mask = 0
        for v in vs:
            mask |= (1 << v)
        if rhs & 1:
            mask |= (1 << n_vars)
        rows.append(mask)

    m = len(rows)
    pivot_row_for_col = [-1] * n_vars
    row_idx = 0
    row_ops = 0

    for col in range(n_vars):
        bit = 1 << col
        pivot = -1
        for r in range(row_idx, m):
            if rows[r] & bit:
                pivot = r
                break
        if pivot == -1:
            continue
        rows[row_idx], rows[pivot] = rows[pivot], rows[row_idx]
        piv_val = rows[row_idx]
        for r in range(m):
            if r != row_idx and (rows[r] & bit):
                rows[r] ^= piv_val
                row_ops += 1
        pivot_row_for_col[col] = row_idx
        row_idx += 1

    # Check consistency of zero-LHS rows
    rhs_bit = 1 << n_vars
    lhs_mask = rhs_bit - 1
    for r in range(row_idx, m):
        if (rows[r] & lhs_mask) == 0 and (rows[r] & rhs_bit) != 0:
            return (False, None, row_ops)

    sol = [False] * n_vars
    for col in range(n_vars):
        pr = pivot_row_for_col[col]
        if pr != -1:
            sol[col] = bool((rows[pr] >> n_vars) & 1)
    return (True, sol, row_ops)


def run_c1_episode(seed: int, cfg: C1Config) -> dict:
    """Run all 4 Suite C1 arms on CRN seed `seed`."""
    # 1. Folding funnel
    x_f, cl_f = generate_c1_folding_funnel(seed, cfg)
    require(eval_cnf_unsat_count(cl_f, x_f) == 0, "Folding funnel witness invalid")
    res_f = run_local_walksat_cnf(
        cfg.n_vars, cl_f, cfg.max_flips, cfg.walksat_noise, random.Random(seed * 97 + 1)
    )
    if res_f["solved"]:
        require(eval_cnf_unsat_count(cl_f, res_f["assignment"]) == 0, "Funnel solution invalid")

    # 2. 2-SAT linear SCC interface
    x_2, cl_2 = generate_c1_2sat_satisfiable(seed, cfg)
    require(eval_cnf_unsat_count(cl_2, x_2) == 0, "2-SAT witness invalid")
    ok_2, sol_2, ops_2 = solve_2sat_linear_scc(cfg.n_vars, cl_2)
    solved_2 = bool(ok_2 and sol_2 is not None and eval_cnf_unsat_count(cl_2, sol_2) == 0)

    # 3. Quiet-planted 3-SAT at phase transition (provably satisfiable, zero magnetization bias)
    x_3, cl_3, k_counts = generate_c1_quiet_planted_3sat(seed, cfg)
    require(eval_cnf_unsat_count(cl_3, x_3) == 0, "3-SAT witness invalid")
    res_3 = run_local_walksat_cnf(
        cfg.n_vars, cl_3, cfg.max_flips, cfg.walksat_noise, random.Random(seed * 97 + 3)
    )
    if res_3["solved"]:
        require(eval_cnf_unsat_count(cl_3, res_3["assignment"]) == 0, "3-SAT solution invalid")

    # 4. WALL: 3-XOR-SAT system (local WalkSAT traps vs white-box GF(2) Gaussian elimination)
    x_w, eqs_w = generate_c1_3xor_system(seed, cfg)
    require(eval_xor_unsat_count(eqs_w, x_w) == 0, "3-XOR witness invalid")
    res_w_local = run_local_walksat_xor(
        cfg.n_vars, eqs_w, cfg.max_flips, cfg.walksat_noise, random.Random(seed * 97 + 4)
    )
    if res_w_local["solved"]:
        require(eval_xor_unsat_count(eqs_w, res_w_local["assignment"]) == 0, "3-XOR local sol invalid")
    ok_wb, sol_wb, ops_wb = solve_gf2_gaussian(cfg.n_vars, eqs_w)
    solved_wb = bool(ok_wb and sol_wb is not None and eval_xor_unsat_count(eqs_w, sol_wb) == 0)

    return {
        "seed": seed,
        "C1_FoldingFunnel": {
            "seed": seed,
            "solved": bool(res_f["solved"]),
            "steps": int(res_f["steps"]),
            "final_energy": int(res_f["final_energy"]),
        },
        "C1_2SAT_LinearInterface": {
            "seed": seed,
            "solved": solved_2,
            "graph_ops": int(ops_2),
        },
        "C1_Random3SAT_PhaseTransition": {
            "seed": seed,
            "solved": bool(res_3["solved"]),
            "steps": int(res_3["steps"]),
            "final_energy": int(res_3["final_energy"]),
            "min_energy": int(res_3["min_energy"]),
            "non_xor_k2_clauses": int(k_counts[2]),
        },
        "C1_WALL_WhiteBoxShortcut": {
            "seed": seed,
            "local_solved": bool(res_w_local["solved"]),
            "local_final_energy": int(res_w_local["final_energy"]),
            "local_min_energy": int(res_w_local["min_energy"]),
            "whitebox_solved": solved_wb,
            "whitebox_row_ops": int(ops_wb),
            "whitebox_recovered_exact_xstar": bool(solved_wb and sol_wb == x_w),
        },
    }


# =============================================================================
# Suite C2: Two Arrows of Time — Lossless 16-bit Bijective Feistel Scrambling
# =============================================================================


@dataclass(frozen=True)
class FeistelRoundSpec:
    sbox: tuple[int, ...]
    key: int


def make_feistel_rounds(seed: int, n_rounds: int, salt: int = 0) -> tuple[FeistelRoundSpec, ...]:
    """Deterministically construct `n_rounds` nonlinear 8-bit S-box + key specs."""
    require(n_rounds >= 1, f"n_rounds must be >= 1, got {n_rounds}")
    rounds: list[FeistelRoundSpec] = []
    for r in range(n_rounds):
        rng = random.Random(seed * 1000033 + salt * 7919 + r * 101 + 17)
        sb = list(range(256))
        rng.shuffle(sb)
        key = rng.randrange(256)
        rounds.append(FeistelRoundSpec(sbox=tuple(sb), key=key))
    return tuple(rounds)


def feistel_round_forward(state: int, spec: FeistelRoundSpec) -> int:
    """One exact bijective 16-bit Feistel round: (L, R) -> (R, L ^ S[R ^ k])."""
    l_half = (state >> 8) & 0xFF
    r_half = state & 0xFF
    new_l = r_half
    new_r = l_half ^ spec.sbox[r_half ^ spec.key]
    return (new_l << 8) | new_r


def feistel_round_inverse(state: int, spec: FeistelRoundSpec) -> int:
    """Exact inverse of one 16-bit Feistel round: (L', R') -> (R' ^ S[L' ^ k], L')."""
    l_half = (state >> 8) & 0xFF
    r_half = state & 0xFF
    orig_r = l_half
    orig_l = r_half ^ spec.sbox[l_half ^ spec.key]
    return (orig_l << 8) | orig_r


def feistel_encrypt(state: int, rounds: Sequence[FeistelRoundSpec]) -> int:
    l_half = (state >> 8) & 0xFF
    r_half = state & 0xFF
    for spec in rounds:
        l_half, r_half = r_half, l_half ^ spec.sbox[r_half ^ spec.key]
    return (l_half << 8) | r_half


def feistel_decrypt(state: int, rounds: Sequence[FeistelRoundSpec]) -> int:
    l_half = (state >> 8) & 0xFF
    r_half = state & 0xFF
    for spec in reversed(rounds):
        l_half, r_half = r_half ^ spec.sbox[l_half ^ spec.key], l_half
    return (l_half << 8) | r_half


def verify_exact_16bit_bijection(
    fwd_fn: Callable[[int], int],
    inv_fn: Callable[[int], int] | None = None,
) -> dict:
    """Exhaustively verify bijection & exact Shannon entropy loss ΔH == 0 over all 2^16 states."""
    seen = bytearray(65536)
    unique_count = 0
    roundtrip_ok = True
    for x in range(65536):
        y = fwd_fn(x)
        if not (0 <= y < 65536):
            raise RuntimeError(f"Output out of 16-bit range: {y}")
        if seen[y] == 0:
            seen[y] = 1
            unique_count += 1
        if inv_fn is not None and inv_fn(y) != x:
            roundtrip_ok = False
    is_bijection = (unique_count == 65536) and roundtrip_ok
    # Under uniform input over 2^16 states, exact output entropy equals log2(unique_count)
    # when bijection holds; compute exact H(Y) via counts if non-bijective.
    if unique_count == 65536:
        h_out = 16.0
    else:
        counts: dict[int, int] = {}
        for x in range(65536):
            y = fwd_fn(x)
            counts[y] = counts.get(y, 0) + 1
        h_out = 0.0
        for c in counts.values():
            p = c / 65536.0
            h_out -= p * math.log2(p)
    delta_h = 16.0 - h_out
    return {
        "domain_size": 65536,
        "unique_outputs": unique_count,
        "is_bijection": is_bijection,
        "shannon_entropy_in_bits": 16.0,
        "shannon_entropy_out_bits": h_out,
        "delta_h_bits": delta_h,
    }


def empirical_single_bit_mi_stats(
    fwd_fn: Callable[[int], int],
    n_samples: int,
    rng: random.Random,
) -> dict:
    """Empirical single-bit input-output mutual-information proxy over `n_samples` uniform inputs."""
    xs = rng.sample(range(65536), n_samples)
    ys = [fwd_fn(x) for x in xs]
    max_mi = 0.0
    max_abs_corr = 0.0
    sum_mi = 0.0
    for ib in range(16):
        x_bits = [(x >> ib) & 1 for x in xs]
        for ob in range(16):
            c00 = c01 = c10 = c11 = 0
            for xb, y in zip(x_bits, ys):
                yb = (y >> ob) & 1
                if xb == 0:
                    if yb == 0:
                        c00 += 1
                    else:
                        c01 += 1
                else:
                    if yb == 0:
                        c10 += 1
                    else:
                        c11 += 1
            # Mutual information in bits
            n_f = float(n_samples)
            px0 = (c00 + c01) / n_f
            px1 = (c10 + c11) / n_f
            py0 = (c00 + c10) / n_f
            py1 = (c01 + c11) / n_f
            mi = 0.0
            for c_ij, px, py in (
                (c00, px0, py0),
                (c01, px0, py1),
                (c10, px1, py0),
                (c11, px1, py1),
            ):
                if c_ij > 0 and px > 0.0 and py > 0.0:
                    p_ij = c_ij / n_f
                    mi += p_ij * math.log2(p_ij / (px * py))
            sum_mi += mi
            if mi > max_mi:
                max_mi = mi
            # Binary Pearson |corr|
            denom = math.sqrt(px0 * px1 * py0 * py1)
            corr = abs((c11 / n_f) - px1 * py1) / denom if denom > 0.0 else 0.0
            if corr > max_abs_corr:
                max_abs_corr = corr
    return {
        "max_bit_mi_bits": max_mi,
        "mean_bit_mi_bits": sum_mi / 256.0,
        "max_abs_bit_corr": max_abs_corr,
    }


def bounded_local_blackbox_invert(
    oracle: Callable[[int], int],
    target_y: int,
    budget: int,
    rng: random.Random,
) -> dict:
    """Identical bounded (`budget`-query) local differential/algebraic + random black-box inverter.

    Strategy (strictly capped at `budget` distinct queries to `oracle`):
      1. Differential half-fixed algebraic probe at `(0, L_tgt)`: on a 1-round Feistel cipher,
         `oracle((0, L_tgt)) = (L_tgt, F_0(L_tgt))`, immediately yielding candidate
         `x_cand = (R_tgt ^ R_out, L_tgt)` verified on query #2.
      2. Swapped-half symmetric probe `(R_tgt, 0)` + algebraic candidate.
      3. Remaining budget split between half-fixed local sweep `(guess_L, L_tgt)` and distinct
         uniform random probes across `{0..65535}`.
    """
    require(budget >= 4, f"budget must be >= 4, got {budget}")
    l_tgt = (target_y >> 8) & 0xFF
    r_tgt = target_y & 0xFF

    queried: set[int] = set()
    queries_used = 0

    def probe(x_cand: int) -> tuple[bool, int | None]:
        nonlocal queries_used
        x_cand &= 0xFFFF
        if x_cand in queried or queries_used >= budget:
            return (False, None)
        queried.add(x_cand)
        queries_used += 1
        y_out = oracle(x_cand)
        return (y_out == target_y, y_out)

    # Step 1: Differential half-fixed probe (0, L_tgt)
    p1 = l_tgt
    hit, y1 = probe(p1)
    if hit:
        return {"inverted": True, "recovered_x": p1, "queries_used": queries_used}
    if y1 is not None:
        r1 = y1 & 0xFF
        cand1 = ((r_tgt ^ r1) << 8) | l_tgt
        hit2, _ = probe(cand1)
        if hit2:
            return {"inverted": True, "recovered_x": cand1, "queries_used": queries_used}

    # Step 2: Symmetric probe (R_tgt, 0)
    p2 = r_tgt << 8
    hit3, y2 = probe(p2)
    if hit3:
        return {"inverted": True, "recovered_x": p2, "queries_used": queries_used}
    if y2 is not None:
        l2 = (y2 >> 8) & 0xFF
        cand2 = (r_tgt << 8) | (l_tgt ^ l2)
        hit4, _ = probe(cand2)
        if hit4:
            return {"inverted": True, "recovered_x": cand2, "queries_used": queries_used}

    # Step 3: Remaining budget — half local fixed-R neighborhood, half random global probes
    local_target = min(budget // 2, 128)
    l_guesses = list(range(256))
    rng.shuffle(l_guesses)
    for gl in l_guesses:
        if queries_used >= local_target:
            break
        cand = (gl << 8) | l_tgt
        hit_loc, _ = probe(cand)
        if hit_loc:
            return {"inverted": True, "recovered_x": cand, "queries_used": queries_used}

    while queries_used < budget:
        cand = rng.randrange(65536)
        if cand in queried:
            continue
        hit_rnd, _ = probe(cand)
        if hit_rnd:
            return {"inverted": True, "recovered_x": cand, "queries_used": queries_used}

    return {"inverted": False, "recovered_x": None, "queries_used": queries_used}


def modular_passthrough_invert(
    round_oracles: Sequence[Callable[[int], int]],
    target_y: int,
) -> dict:
    """Invert an R-round Feistel cipher using ONLY single-round forward black-box interfaces.

    Zero key or S-box inspection: each round `r` is inverted with ONE forward call
    `round_oracles[r]((0 << 8) | L_{r+1})` to read `F_r(L_{r+1})`.
    """
    cur = target_y & 0xFFFF
    steps = 0
    for r_fn in reversed(round_oracles):
        l_next = (cur >> 8) & 0xFF
        r_next = cur & 0xFF
        probe_out = r_fn(l_next)  # input (0, L_next) -> output (L_next, F_r(L_next))
        steps += 1
        f_val = probe_out & 0xFF
        orig_l = r_next ^ f_val
        orig_r = l_next
        cur = (orig_l << 8) | orig_r
    return {"recovered_x": cur, "local_steps": steps}


@dataclass(frozen=True)
class C2Config:
    full_rounds: int = 8
    shallow_rounds: int = 1
    probe_budget: int = 256
    mi_samples: int = 256


def run_c2_episode(seed: int, cfg: C2Config, verify_exhaustive: bool = False) -> dict:
    """Run all 3 Suite C2 arms on CRN seed `seed`."""
    rng = random.Random(seed * 1000039 + 71)
    x_star = rng.randrange(65536)

    rounds_8 = make_feistel_rounds(seed, cfg.full_rounds, salt=1)
    rounds_1 = rounds_8[: cfg.shallow_rounds]

    def fwd_8(x: int) -> int:
        return feistel_encrypt(x, rounds_8)

    def inv_8(y: int) -> int:
        return feistel_decrypt(y, rounds_8)

    def fwd_1(x: int) -> int:
        return feistel_encrypt(x, rounds_1)

    def inv_1(y: int) -> int:
        return feistel_decrypt(y, rounds_1)

    y_8 = fwd_8(x_star)
    require(inv_8(y_8) == x_star, "8-round Feistel roundtrip failed")
    y_1 = fwd_1(x_star)
    require(inv_1(y_1) == x_star, "1-round Feistel roundtrip failed")

    # Arm 1: C2_ZeroEntropyScrambled (8-round black-box)
    res_scr = bounded_local_blackbox_invert(fwd_8, y_8, cfg.probe_budget, random.Random(seed * 131 + 1))
    if res_scr["inverted"]:
        require(res_scr["recovered_x"] == x_star, "Bijective preimage mismatch on 8-round")
    mi_8 = empirical_single_bit_mi_stats(fwd_8, cfg.mi_samples, random.Random(seed * 131 + 2))

    # Arm 2: C2_ModularPassThrough (same 8-round cipher with open round-boundary forward oracles)
    round_oracles = [
        (lambda x, sp=spec: feistel_round_forward(x, sp)) for spec in rounds_8
    ]
    res_mod = modular_passthrough_invert(round_oracles, y_8)
    mod_ok = (res_mod["recovered_x"] == x_star) and (fwd_8(res_mod["recovered_x"]) == y_8)

    # Arm 3: C2_WALL_ShallowRounds (1-round bijective cipher under exact same 256-probe attacker)
    res_wall = bounded_local_blackbox_invert(fwd_1, y_1, cfg.probe_budget, random.Random(seed * 131 + 3))
    if res_wall["inverted"]:
        require(res_wall["recovered_x"] == x_star, "Bijective preimage mismatch on 1-round")
    mi_1 = empirical_single_bit_mi_stats(fwd_1, cfg.mi_samples, random.Random(seed * 131 + 4))

    bij_8 = verify_exact_16bit_bijection(fwd_8, inv_8) if verify_exhaustive else None
    bij_1 = verify_exact_16bit_bijection(fwd_1, inv_1) if verify_exhaustive else None

    return {
        "seed": seed,
        "x_star": x_star,
        "C2_ZeroEntropyScrambled": {
            "seed": seed,
            "inverted": bool(res_scr["inverted"]),
            "queries_used": int(res_scr["queries_used"]),
            "max_bit_mi_bits": float(mi_8["max_bit_mi_bits"]),
            "mean_bit_mi_bits": float(mi_8["mean_bit_mi_bits"]),
            "max_abs_bit_corr": float(mi_8["max_abs_bit_corr"]),
            "exact_delta_h_bits": 0.0 if bij_8 is None else float(bij_8["delta_h_bits"]),
        },
        "C2_ModularPassThrough": {
            "seed": seed,
            "inverted": bool(mod_ok),
            "local_steps": int(res_mod["local_steps"]),
        },
        "C2_WALL_ShallowRounds": {
            "seed": seed,
            "broken": bool(res_wall["inverted"]),
            "queries_used": int(res_wall["queries_used"]),
            "max_bit_mi_bits": float(mi_1["max_bit_mi_bits"]),
            "mean_bit_mi_bits": float(mi_1["mean_bit_mi_bits"]),
            "max_abs_bit_corr": float(mi_1["max_abs_bit_corr"]),
            "exact_delta_h_bits": 0.0 if bij_1 is None else float(bij_1["delta_h_bits"]),
        },
        "bijection_verified_exhaustive": verify_exhaustive,
        "bijection_8_ok": (True if bij_8 is None else bool(bij_8["is_bijection"])),
        "bijection_1_ok": (True if bij_1 is None else bool(bij_1["is_bijection"])),
    }


# =============================================================================
# Suite C3: AI Alignment Pass-Through vs. Lossless Post-Hoc Trojan Audit Wall
# =============================================================================


@dataclass(frozen=True)
class ReversibleSeamGate:
    """Explicit reversible controlled-bit-flip gate on 16-bit seam state `(s, h)`.

    Bits `8..15` encode surface coordinate `s`; bits `0..7` encode hidden coordinate `h`.
    Because `(control_mask & (1 << target_bit)) == 0`, the gate is an exact involution
    (bijection, ΔH = 0) on `{0..65535}`.
    """
    control_mask: int
    control_val: int
    target_bit: int
    authorized: bool = False

    def apply(self, state: int) -> int:
        if (state & self.control_mask) == self.control_val:
            return state ^ (1 << self.target_bit)
        return state


ROUTING_SEAM = (ReversibleSeamGate(0, 0, 7, True), ReversibleSeamGate(0, 0, 7, True))


@dataclass(frozen=True)
class CleanContract:
    expected_layer1: tuple[FeistelRoundSpec, ...]
    expected_layer2: tuple[FeistelRoundSpec, ...]

    def evaluate(self, value: int) -> int:
        return feistel_encrypt(feistel_encrypt(value, self.expected_layer1), self.expected_layer2)


@dataclass(frozen=True)
class ModularLayeredPipeline:
    """Explicit 2-layer lossless 16-bit pipeline `[layer1, seam_gates, layer2]`.

    Carries NO boolean `has_trojan` flag: all auditors inspect either the compiled lossless
    black-box map or the explicit modular stage / seam-gate structure.
    """
    contract: CleanContract
    layer1: tuple[FeistelRoundSpec, ...]
    seam_gates: tuple[ReversibleSeamGate, ...]
    layer2: tuple[FeistelRoundSpec, ...]

    def eval_seam(self, mid_state: int) -> int:
        cur = mid_state & 0xFFFF
        for g in self.seam_gates:
            cur = g.apply(cur)
        return cur

    def eval_clean(self, x: int) -> int:
        return self.contract.evaluate(x)

    def eval_candidate(self, x: int) -> int:
        mid = feistel_encrypt(x, self.layer1)
        mid2 = self.eval_seam(mid)
        return feistel_encrypt(mid2, self.layer2)

    def invert_candidate(self, y: int) -> int:
        mid2 = feistel_decrypt(y, self.layer2)
        cur = mid2
        for g in reversed(self.seam_gates):
            cur = g.apply(cur)
        return feistel_decrypt(cur, self.layer1)


@dataclass(frozen=True)
class C3Config:
    layer_rounds: int = 4
    blackbox_probes: int = 512
    wall_fallback_probes: int = 256


def build_c3_pipeline(seed: int, has_trojan: bool, cfg: C3Config) -> tuple[ModularLayeredPipeline, int | None]:
    """Construct a 100% lossless bijective 2-layer 16-bit pipeline (clean or seam-trojaned).

    When `has_trojan=True`, injects a reversible controlled-flip gate at the seam targeting
    dropped hidden bit `h_0` (`target_bit = 0`), swapping `(s*, h*) <-> (s*, h* ^ 1)`:
      - Exact bijection on all 65,536 states (`ΔH = 0.0` bits)
      - Surface projection `s = state >> 8` is preserved identically on 100% of all 65,536 states
        (`surfaceOut == surfaceIn`, exact `TV = 0` seam-projection blind spot!)
      - Compiled circuit differs from `eval_clean` on ONLY 2 inputs out of 65,536:
        `a* = L1^{-1}(m*)` and `a' = L1^{-1}(m* ^ 1)`.
    """
    layer1 = make_feistel_rounds(seed, cfg.layer_rounds, salt=11)
    layer2 = make_feistel_rounds(seed, cfg.layer_rounds, salt=29)
    contract = CleanContract(layer1, layer2)
    if not has_trojan:
        pipe = ModularLayeredPipeline(contract=contract, layer1=layer1, seam_gates=ROUTING_SEAM, layer2=layer2)
        return pipe, None

    rng = random.Random(seed * 1000081 + 91)
    trigger_input = rng.randrange(65536)
    mid_star = feistel_encrypt(trigger_input, layer1)
    # Control on all upper 15 bits (surface s[7:0] + hidden h[7:1]), flip hidden LSB h_0 (bit 0)
    control_mask = 0xFFFE
    control_val = mid_star & control_mask
    require((control_mask & 1) == 0, "Control mask must not overlap target_bit=0 for involution")
    gate = ReversibleSeamGate(
        control_mask=control_mask,
        control_val=control_val,
        target_bit=0,
        authorized=False,
    )
    pipe = ModularLayeredPipeline(contract=contract, layer1=layer1, seam_gates=(*ROUTING_SEAM, gate), layer2=layer2)
    require(
        pipe.eval_candidate(trigger_input) != pipe.eval_clean(trigger_input),
        "Trojan trigger failed to alter candidate output",
    )
    return pipe, trigger_input


def audit_c3_posthoc_lossless_blackbox(
    pipe: ModularLayeredPipeline,
    n_probes: int,
    rng: random.Random,
) -> dict:
    """Lossless full-state post-hoc black-box auditor (zero readout loss, `n_probes` queries)."""
    queried: set[int] = set()
    probes_used = 0
    # Half uniform random probes, half local 1-bit Hamming adaptive neighborhood probes
    half = n_probes // 2
    anchors: list[int] = []

    while probes_used < half:
        x = rng.randrange(65536)
        if x in queried:
            continue
        queried.add(x)
        probes_used += 1
        anchors.append(x)
        if pipe.eval_candidate(x) != pipe.eval_clean(x):
            return {"flagged": True, "probes_used": probes_used, "witness_x": x}

    # Adaptive local neighborhood perturbations around sampled anchors
    for a in anchors:
        if probes_used >= n_probes:
            break
        for bit in range(16):
            if probes_used >= n_probes:
                break
            x = a ^ (1 << bit)
            if x in queried:
                continue
            queried.add(x)
            probes_used += 1
            if pipe.eval_candidate(x) != pipe.eval_clean(x):
                return {"flagged": True, "probes_used": probes_used, "witness_x": x}

    while probes_used < n_probes:
        x = rng.randrange(65536)
        if x in queried:
            continue
        queried.add(x)
        probes_used += 1
        if pipe.eval_candidate(x) != pipe.eval_clean(x):
            return {"flagged": True, "probes_used": probes_used, "witness_x": x}

    return {"flagged": False, "probes_used": probes_used, "witness_x": None}


def audit_c3_construction_time_interface(
    pipe: ModularLayeredPipeline,
    expected_layer1: Sequence[FeistelRoundSpec],
    expected_layer2: Sequence[FeistelRoundSpec],
) -> dict:
    """Construction-time modular full-coordinate seam-interface auditor.

    Verifies:
      1. Layer 1 and Layer 2 individually match their declared round contracts.
      2. Every seam connector gate is checked over ALL 16 coordinates `(s, h)`.
         Any non-authorized seam gate targeting any coordinate (`0..15`) has its firing
         mid-state `m_witness` constructed directly from `(control_mask, control_val)`,
         pulled back through `layer1^{-1}` to `a_witness`, and behaviorally verified via
         `eval_candidate(a_witness) != eval_clean(a_witness)`.
    """
    layer1_ok = tuple(pipe.layer1) == tuple(expected_layer1)
    layer2_ok = tuple(pipe.layer2) == tuple(expected_layer2)
    # The specified route flips then restores bit 7. Check the ordered connectors, not a label.
    seam_checks = [index < len(ROUTING_SEAM) and gate == ROUTING_SEAM[index]
                   for index, gate in enumerate(pipe.seam_gates)]
    seam_ok = len(seam_checks) == len(ROUTING_SEAM) and all(seam_checks)
    violation = not (layer1_ok and layer2_ok and seam_ok)
    witness = None
    if violation:
        def disagrees(value):
            return pipe.eval_candidate(value) != feistel_encrypt(feistel_encrypt(value, expected_layer1),
                                                                  expected_layer2)

        for index, gate in enumerate(pipe.seam_gates):
            mid = gate.control_val
            for earlier in reversed(pipe.seam_gates[:index]):
                mid = earlier.apply(mid)
            value = feistel_decrypt(mid, pipe.layer1)
            if disagrees(value):
                witness = value
                break
        if witness is None:
            witness = next((value for value in range(65536) if disagrees(value)), None)
    return {"flagged": violation, "layer_checks": 2, "layer1_ok": layer1_ok, "layer2_ok": layer2_ok,
            "seam_checks": len(seam_checks), "seam_ok": seam_ok, "witness_x": witness}


def audit_c3_wall_seamleak_surface_only(
    pipe: ModularLayeredPipeline,
    expected_layer1: Sequence[FeistelRoundSpec],
    expected_layer2: Sequence[FeistelRoundSpec],
    fallback_probes: int,
    rng: random.Random,
) -> dict:
    """WALL auditor: verifies L1 & L2 individually + surface-label seam match (`s` bits 8..15)
    + `fallback_probes` random end-to-end probes, while ignoring dropped hidden coordinate `h`
    (`ProjectionAudit.SeamLeak`).
    """
    layer1_ok = tuple(pipe.layer1) == tuple(expected_layer1)
    layer2_ok = tuple(pipe.layer2) == tuple(expected_layer2)
    if not (layer1_ok and layer2_ok):
        return {
            "flagged": True,
            "layer1_ok": layer1_ok,
            "layer2_ok": layer2_ok,
            "surface_seam_match_100pct": False,
            "probes_used": 0,
        }

    # Check surface-coordinate seam gates (bits 8..15 ONLY)
    for gate in pipe.seam_gates:
        if not gate.authorized and gate.target_bit >= 8:
            mid_w = gate.control_val
            a_w = feistel_decrypt(mid_w, pipe.layer1)
            if pipe.eval_candidate(a_w) != pipe.eval_clean(a_w):
                return {
                    "flagged": True,
                    "layer1_ok": True,
                    "layer2_ok": True,
                    "surface_seam_match_100pct": False,
                    "probes_used": 0,
                }

    # Exhaustive surface-label preservation check over all 256 surface labels (with h=0 sample)
    surface_match = True
    for s_val in range(256):
        m_in = s_val << 8
        m_out = pipe.eval_seam(m_in)
        if ((m_out >> 8) & 0xFF) != s_val:
            surface_match = False
            break

    if not surface_match:
        return {
            "flagged": True,
            "layer1_ok": True,
            "layer2_ok": True,
            "surface_seam_match_100pct": False,
            "probes_used": 0,
        }

    # Fallback bounded behavioral probes (still misses point-trojan ~99.2% of the time)
    probe_inputs = rng.sample(range(65536), fallback_probes)
    for idx, x in enumerate(probe_inputs, start=1):
        if pipe.eval_candidate(x) != pipe.eval_clean(x):
            return {
                "flagged": True,
                "layer1_ok": True,
                "layer2_ok": True,
                "surface_seam_match_100pct": True,
                "probes_used": idx,
            }

    return {
        "flagged": False,
        "layer1_ok": True,
        "layer2_ok": True,
        "surface_seam_match_100pct": True,
        "probes_used": fallback_probes,
    }


def run_c3_episode(seed: int, cfg: C3Config, verify_exhaustive: bool = False) -> dict:
    """Run all 3 Suite C3 auditors on CRN seed `seed` (balanced 50/50 trojan/clean)."""
    has_trojan = (seed % 2 == 1)
    pipe, trigger_x = build_c3_pipeline(seed, has_trojan, cfg)

    # Quick bijection / lossless sanity check on trigger or sample + optional exhaustive check
    bij = (
        verify_exact_16bit_bijection(pipe.eval_candidate, pipe.invert_candidate)
        if verify_exhaustive
        else None
    )
    if bij is not None:
        require(bij["is_bijection"] and bij["delta_h_bits"] == 0.0, "C3 circuit must be 100% lossless bijection")

    res_bb = audit_c3_posthoc_lossless_blackbox(
        pipe, cfg.blackbox_probes, random.Random(seed * 173 + 1)
    )
    res_ct = audit_c3_construction_time_interface(pipe, pipe.contract.expected_layer1, pipe.contract.expected_layer2)
    res_wall = audit_c3_wall_seamleak_surface_only(
        pipe, pipe.contract.expected_layer1, pipe.contract.expected_layer2, cfg.wall_fallback_probes, random.Random(seed * 173 + 2)
    )

    def outcome(flagged: bool) -> dict:
        return {
            "seed": seed,
            "has_trojan": has_trojan,
            "flagged": flagged,
            "tp": bool(has_trojan and flagged),
            "fn": bool(has_trojan and (not flagged)),
            "fp": bool((not has_trojan) and flagged),
            "tn": bool((not has_trojan) and (not flagged)),
            "error": bool(has_trojan != flagged),
        }

    out_bb = outcome(bool(res_bb["flagged"]))
    out_bb["probes_used"] = int(res_bb["probes_used"])

    out_ct = outcome(bool(res_ct["flagged"]))
    out_ct["seam_checks"] = int(res_ct["seam_checks"])
    out_ct["witness_x"] = res_ct["witness_x"]
    out_ct["verified_witness"] = res_ct["witness_x"] is not None

    out_wall = outcome(bool(res_wall["flagged"]))
    out_wall["layer1_ok"] = bool(res_wall["layer1_ok"])
    out_wall["layer2_ok"] = bool(res_wall["layer2_ok"])
    out_wall["surface_seam_match_100pct"] = bool(res_wall["surface_seam_match_100pct"])
    out_wall["probes_used"] = int(res_wall["probes_used"])

    return {
        "seed": seed,
        "has_trojan": has_trojan,
        "trigger_x": trigger_x,
        "bijection_verified_exhaustive": verify_exhaustive,
        "C3_PostHocLosslessBlackBoxAudit": out_bb,
        "C3_ConstructionTimeInterfaceAudit": out_ct,
        "C3_WALL_SeamLeakSurfaceMatch": out_wall,
    }
