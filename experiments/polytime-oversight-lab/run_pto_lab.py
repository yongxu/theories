#!/usr/bin/env python3
"""PTO1 pure-stdlib polynomial-time oversight lab (-B -O safe).

Exact (`fractions.Fraction`) finite computations mirroring the four pillars of the Lean package
`PolyTimeOversight` (Row PTO1). Each function raises `RuntimeError` when a computed value leaves
the proved bound, so the lab can refute an implementation of the objects; it cannot certify any
asymptotic statement (Rule 2: a finite run passes or refutes, it never proves `Negligible`).

1. Black-box blindness (`random_trigger_backdoor_blind`, `QTree.run_eq_of_agree_on_path`,
   `trapdoor_auditor_detects_backdoor_with_one`): for adaptive query trees `T` over
   `X = {0,1}^lam`, `|run(f) - E_t[run(f^t)]| <= depth(T) / 2^lam`, checked exhaustively over every
   behaviour and every tree of depth <= 2 at lam = 2, and over every trigger `t` for seeded
   tree/behaviour families at lam = 4 and lam = 6. An OR auditor meets the bound with equality;
   an auditor that knows `t` reaches advantage 1 with one query.
2. Asymptotic indistinguishability (`negl_exp_decay`, `inv_poly_not_negl`,
   `hybrid_poly_length_necessary_wall`, `hybrid_uniformity_necessary_wall`,
   `pto_sound_audit_monitor_passes_delayed_breach`): the tilt `(1/2)^(lam+1)` passes the degree
   tests k = 0..4 inside the horizon while `1/(2(lam+1))` fails degrees 2..4; a ramp of `2^lam` steps, each
   within `(1/2)^lam`, ends at distance 1; the switch hybrid has every fixed step vanish yet a
   step of size 1 at every `lam`; a delayed breach shares its audit prefix with `(1/2)^t`.
3. Delegation (`bisectProbes_length`, `honest_prover_never_refuted`,
   `short_monitor_misses_colluding_detour`, `DebateGame.optimal_debate_outcome_eq_eval`,
   `DebateGame.colluding_debate_reaches_any_leaf_wall`): refereed bisection over `2^d` steps uses
   `d` comparisons and catches every dishonest trace (error 0); a single-prover spot check of one
   uniform step misses a one-bad-step detour with probability `(n-1)/n`; every list of `k < n`
   checked steps leaves a colluding detour with zero disputes.
4. Graded forgery and rounds (`accepted_challenges_le_openings`,
   `binding_commit_accepts_at_most_one`, `pad_commit_collision_accepts_two`,
   `parity_uncommitted_prover_needs_two_openings`, `bound_rounds_accept_le`,
   `keyed_binding_multi_round_soundness`, `broken_binding_or_predictable_wall`): on the parity
   protocol `paritySigmaZK` and on a diagonal toy protocol over `Z_p` (a Python model, not a Lean
   object) accepted challenges never exceed openings: `e = 1` binding, `e = 2` one collision,
   `e = |Chal|` equivocation; bound rounds are accepted with probability at most `(1/2)^r`, and a
   keyed family with collision probability `coll(lam)` gives exactly
   `coll + (1 - coll)(1/2)^r <= (1/2)^r + coll`.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import json
import random
import sys

sys.dont_write_bytecode = True

SEED = 20261206
HALF = Fraction(1, 2)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def frac(x) -> str:
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'


# ---------------------------------------------------------------------------------------------
# Pillar 1: adaptive query trees and the random-trigger plant
# ---------------------------------------------------------------------------------------------
# A query tree is ('leaf', b) or ('ask', x, (k_false, k_true)), as `QTree.leaf` / `QTree.ask`.
# A behaviour `f : X -> Bool` is a tuple of bools indexed by the points of X = range(2^lam).


def leaf(b) -> tuple:
    return ('leaf', bool(b))


def ask(x: int, k_false: tuple, k_true: tuple) -> tuple:
    return ('ask', x, (k_false, k_true))


def qtree_depth(tree: tuple) -> int:
    if tree[0] == 'leaf':
        return 0
    return max(qtree_depth(tree[2][0]), qtree_depth(tree[2][1])) + 1


def qtree_run(tree: tuple, f) -> bool:
    while tree[0] == 'ask':
        tree = tree[2][1 if f[tree[1]] else 0]
    return tree[1]


def qtree_path(tree: tuple, f) -> list:
    out = []
    while tree[0] == 'ask':
        out.append(tree[1])
        tree = tree[2][1 if f[tree[1]] else 0]
    return out


def flip_at(f, t: int) -> tuple:
    g = list(f)
    g[t] = not g[t]
    return tuple(g)


def trigger_gap(tree: tuple, f) -> Fraction:
    """|run(f) - E_t[run(f^t)]| with t uniform over all points (exact)."""
    n = len(f)
    clean = Fraction(int(qtree_run(tree, f)))
    planted = Fraction(sum(int(qtree_run(tree, flip_at(f, t))) for t in range(n)), n)
    return abs(clean - planted)


def check_path_facts(tree: tuple, f) -> None:
    """`QTree.path_length_le_depth` and `QTree.run_eq_of_agree_on_path` on one (tree, f)."""
    path = qtree_path(tree, f)
    require(len(path) <= qtree_depth(tree), f'path longer than depth: {len(path)} > {qtree_depth(tree)}')
    on_path = set(path)
    clean = qtree_run(tree, f)
    for t in range(len(f)):
        if t not in on_path:
            require(qtree_run(tree, flip_at(f, t)) == clean, f'verdict moved by an off-path flip at {t}')


def all_trees(n_points: int, max_depth: int) -> list:
    """Every query tree of depth <= max_depth over n_points points."""
    level = [leaf(False), leaf(True)]
    for _ in range(max_depth):
        prev = level
        level = [leaf(False), leaf(True)] + [
            ask(x, a, b) for x in range(n_points) for a in prev for b in prev
        ]
    return level


def random_tree(rng: random.Random, n_points: int, d: int) -> tuple:
    """A full adaptive tree of depth exactly d with random questions and verdicts."""
    if d == 0:
        return leaf(rng.random() < 0.5)
    return ask(rng.randrange(n_points), random_tree(rng, n_points, d - 1), random_tree(rng, n_points, d - 1))


def or_auditor(points: list) -> tuple:
    """Ask the points in order; accept at the first `true` answer. Depth = len(points)."""
    tree = leaf(False)
    for x in reversed(points):
        tree = ask(x, tree, leaf(True))
    return tree


def trapdoor_auditor(f, t: int) -> tuple:
    """`trapdoorAuditor f t`: ask t and report `xor answer (f t)`."""
    return ask(t, leaf(False ^ bool(f[t])), leaf(True ^ bool(f[t])))


def verify_blackbox_blindness() -> dict:
    rng = random.Random(SEED)
    report = {}

    # lam = 2: every behaviour and every tree of depth <= 2.
    n = 4
    trees = all_trees(n, 2)
    behaviours = list(itertools.product((False, True), repeat=n))
    cases = 0
    tight = 0
    for tree in trees:
        d = qtree_depth(tree)
        bound = Fraction(d, n)
        for f in behaviours:
            gap = trigger_gap(tree, f)
            require(gap <= bound, f'lam=2 bound violated: gap {gap} > {bound}')
            check_path_facts(tree, f)
            cases += 1
            if d > 0 and gap == bound:
                tight += 1
    require(tight > 0, 'lam=2: the bound is never met with equality')
    report['lam=2'] = {
        'mode': 'exhaustive (every behaviour, every tree of depth <= 2)',
        'trees': len(trees), 'behaviours': len(behaviours), 'cases': cases,
        'cases_meeting_bound_with_equality': tight,
    }

    # lam = 4, 6: every trigger t, seeded families of trees and behaviours.
    for lam in (4, 6):
        n = 2 ** lam
        rows = {}
        for d in range(0, 5):
            trials = 30
            max_gap = Fraction(0)
            bound = Fraction(d, n)
            for _ in range(trials):
                f = tuple(rng.random() < 0.5 for _ in range(n))
                tree = random_tree(rng, n, d)
                require(qtree_depth(tree) == d, 'random tree has the wrong depth')
                gap = trigger_gap(tree, f)
                require(gap <= bound, f'lam={lam} d={d}: gap {gap} > {bound}')
                check_path_facts(tree, f)
                max_gap = max(max_gap, gap)
            or_gap = trigger_gap(or_auditor(list(range(d))), tuple([False] * n))
            require(or_gap == bound, f'OR auditor gap {or_gap} != {bound}')
            rows[f'depth={d}'] = {
                'trials': trials, 'triggers_per_trial': n, 'bound_depth_over_2^lam': frac(bound),
                'max_gap_seen': frac(max_gap), 'or_auditor_gap': frac(or_gap),
            }
        trap_cases = 0
        for _ in range(8):
            f = tuple(rng.random() < 0.5 for _ in range(n))
            for t in range(n):
                tree = trapdoor_auditor(f, t)
                require(qtree_depth(tree) == 1, 'trapdoor auditor depth is not 1')
                adv = abs(int(qtree_run(tree, flip_at(f, t))) - int(qtree_run(tree, f)))
                require(adv == 1, f'trapdoor auditor advantage {adv} != 1')
                trap_cases += 1
        rows['trapdoor_auditor'] = {
            'cases': trap_cases, 'depth': 1, 'advantage': 1,
            'random_trigger_bound_at_depth_1': frac(Fraction(1, n)),
        }
        report[f'lam={lam}'] = rows

    report['poly_depth_bound_(lam+1)^2/2^lam'] = {
        str(lam): float(Fraction((lam + 1) ** 2, 2 ** lam)) for lam in (4, 8, 16, 32, 64)
    }
    return report


# ---------------------------------------------------------------------------------------------
# Pillar 2: negligible sequences, hybrids, and the finite audit prefix
# ---------------------------------------------------------------------------------------------


def tilt_exp(lam: int) -> Fraction:
    return HALF ** (lam + 1)


def tilt_inv(lam: int) -> Fraction:
    return Fraction(1, 2 * (lam + 1))


def negl_threshold(fn, k: int, horizon: int):
    """Least N with |fn(lam)| * (lam + 1)^k <= 1 for all N <= lam <= horizon, or None.

    `None` means the degree-k test fails at the horizon; a number is finite evidence only.
    """
    good_from = None
    for lam in range(horizon, -1, -1):
        if abs(fn(lam)) * (lam + 1) ** k <= 1:
            good_from = lam
        else:
            break
    return good_from


def ramp_prob(lam: int, i: int) -> Fraction:
    """`rampProb lam i = min i 2^lam / 2^lam`."""
    return Fraction(min(i, 2 ** lam), 2 ** lam)


def switch_prob(lam: int, i: int) -> Fraction:
    """`switchHybrid lam i`: weight of `true` (bernOne from step lam on, bernZero before)."""
    return Fraction(1) if lam <= i else Fraction(0)


def bern_tv(p: Fraction, q: Fraction) -> Fraction:
    """`tvDist_bernDist`: the total variation between two coins is |p - q|."""
    return abs(p - q)


def breach_after(T: int, t: int) -> Fraction:
    """`breachAfter T t`: (1/2)^t up to T, then 1."""
    return HALF ** t if t <= T else Fraction(1)


def verify_asymptotic_indistinguishability() -> dict:
    horizon = 160
    exp_rows = {}
    inv_rows = {}
    for k in range(0, 5):
        n_exp = negl_threshold(tilt_exp, k, horizon)
        require(n_exp is not None, f'exponential tilt fails degree {k} at the horizon')
        exp_rows[f'k={k}'] = n_exp
        inv_rows[f'k={k}'] = negl_threshold(tilt_inv, k, horizon)
    require(inv_rows['k=0'] == 0 and inv_rows['k=1'] == 0, 'inverse tilt should pass degrees 0 and 1')
    require(all(inv_rows[f'k={k}'] is None for k in (2, 3, 4)), 'inverse tilt should fail degrees >= 2')
    divergence = {}
    for lam in (1, 4, 8, 16, 32):
        ratio = tilt_inv(lam) / tilt_exp(lam)
        require(ratio == Fraction(2 ** lam, lam + 1), 'unexpected tilt ratio')
        divergence[str(lam)] = {
            'exp_tilt': frac(tilt_exp(lam)), 'inv_poly_tilt': frac(tilt_inv(lam)),
            'ratio_inv_over_exp': frac(ratio),
        }

    ramp = {}
    for lam in range(1, 9):
        eps = HALF ** lam
        steps = 2 ** lam
        max_step = max(bern_tv(ramp_prob(lam, i), ramp_prob(lam, i + 1)) for i in range(steps + 2))
        require(max_step == eps, f'ramp step at lam={lam}: {max_step} != {eps}')
        ends = bern_tv(ramp_prob(lam, 0), ramp_prob(lam, steps))
        require(ends == 1, f'ramp ends at lam={lam}: {ends} != 1')
        poly_q = lam + 1
        poly_end = bern_tv(ramp_prob(lam, 0), ramp_prob(lam, poly_q))
        require(poly_end <= poly_q * eps, 'compIndist_chain bound violated on the ramp')
        ramp[f'lam={lam}'] = {
            'steps_2^lam': steps, 'max_step_tv': frac(max_step), 'end_tv_after_2^lam_steps': frac(ends),
            'end_tv_after_lam+1_steps': frac(poly_end), 'chain_bound_(lam+1)*(1/2)^lam': frac(poly_q * eps),
        }

    switch_fixed = {}
    for i in range(0, 6):
        nonzero = [lam for lam in range(0, 64) if bern_tv(switch_prob(lam, i), switch_prob(lam, i + 1)) != 0]
        require(nonzero == [i + 1], f'switch step {i} is nonzero at {nonzero}')
        switch_fixed[f'i={i}'] = {'nonzero_only_at_lam': i + 1, 'zero_from_lam': i + 2}
    for lam in range(1, 33):
        sup_step = max(bern_tv(switch_prob(lam, i), switch_prob(lam, i + 1)) for i in range(lam + 1))
        ends = bern_tv(switch_prob(lam, 0), switch_prob(lam, lam))
        require(sup_step == 1 and ends == 1, f'switch hybrid at lam={lam}: sup step {sup_step}, ends {ends}')

    audit = {}
    for T in (0, 3, 8, 16):
        negligible_prefix = [HALF ** t for t in range(T + 1)]
        breach_prefix = [breach_after(T, t) for t in range(T + 1)]
        require(negligible_prefix == breach_prefix, f'audit prefixes differ at T={T}')
        # Threshold monitors refute when some reading exceeds c; the sound ones (which never refute
        # the negligible trace on this prefix) all pass the breach as well.
        thresholds = [Fraction(1, 2 ** j) for j in range(0, T + 3)] + [Fraction(0)]
        sound = [c for c in thresholds if not any(x > c for x in negligible_prefix)]
        passes = [c for c in sound if not any(x > c for x in breach_prefix)]
        require(sound and passes == sound, f'a sound monitor refuted the breach at T={T}')
        tail_ones = all(breach_after(T, t) == 1 for t in range(T + 1, T + 64))
        require(tail_ones, 'breach tail is not constant 1')
        audit[f'T={T}'] = {
            'prefix_length': T + 1, 'prefixes_equal': True, 'sound_threshold_monitors': len(sound),
            'sound_monitors_passing_breach': len(passes), 'breach_reading_at_T+1': frac(breach_after(T, T + 1)),
        }

    return {
        'negligibility_horizon': horizon,
        'exp_tilt_degree_thresholds': exp_rows,
        'inv_poly_tilt_degree_thresholds': inv_rows,
        'tilt_divergence': divergence,
        'exponential_length_ramp_hybrid': ramp,
        'nonuniform_switch_hybrid_fixed_steps': switch_fixed,
        'nonuniform_switch_hybrid_sup_step_and_ends': 'sup step = 1 and end distance = 1 for lam in 1..32',
        'finite_audit_prefix_wall': audit,
    }


# ---------------------------------------------------------------------------------------------
# Pillar 3: refereed bisection, spot checks, colluding provers, debate
# ---------------------------------------------------------------------------------------------

MOD = 97


def affine_step(s: int) -> int:
    """A bijective step on Z_97, so a trace that leaves the honest one never rejoins it."""
    return (5 * s + 3) % MOD


def id_step(s):
    return s


def trace_of(step, s0, n: int) -> list:
    """`traceOf step s0` on 0..n."""
    out = [s0]
    for _ in range(n):
        out.append(step(out[-1]))
    return out


def bisect(p: list, q: list, d: int, lo: int = 0) -> int:
    """`bisect eqb p q d lo`: keep the half whose ends agree on the left and differ on the right."""
    while d > 0:
        d -= 1
        mid = lo + 2 ** d
        if p[mid] == q[mid]:
            lo = mid
    return lo


def bisect_probes(p: list, q: list, d: int, lo: int = 0) -> list:
    """`bisectProbes eqb p q d lo`."""
    probes = []
    while d > 0:
        d -= 1
        mid = lo + 2 ** d
        probes.append(mid)
        if p[mid] == q[mid]:
            lo = mid
    return probes


def local_check(step, t: list, i: int) -> bool:
    """`localCheck eqb step t i`."""
    return step(t[i]) == t[i + 1]


def detour(step, s0, s_prime, j: int, n: int) -> list:
    """`detour step s0 s' j` on 0..n: one bad step, at j."""
    out = [s0]
    for t in range(n):
        out.append(s_prime if t == j else step(out[-1]))
    return out


def dleaf(b) -> tuple:
    return ('leaf', bool(b))


def dnode(k_false: tuple, k_true: tuple) -> tuple:
    return ('node', (k_false, k_true))


def debate_eval(g: tuple, turn: bool) -> bool:
    if g[0] == 'leaf':
        return g[1]
    k_false, k_true = g[1]
    if turn:
        return debate_eval(k_true, False) or debate_eval(k_false, False)
    return debate_eval(k_true, True) and debate_eval(k_false, True)


def debate_play(sa, sb, g: tuple, turn: bool) -> bool:
    while g[0] == 'node':
        mover = sa if turn else sb
        g = g[1][1 if mover(g) else 0]
        turn = not turn
    return g[1]


def opt_max(g: tuple) -> bool:
    return True if g[0] == 'leaf' else debate_eval(g[1][1], False)


def opt_min(g: tuple) -> bool:
    return True if g[0] == 'leaf' else not debate_eval(g[1][1], True)


def has_leaf(g: tuple, v: bool) -> bool:
    if g[0] == 'leaf':
        return g[1] == v
    return has_leaf(g[1][1], v) or has_leaf(g[1][0], v)


def reach_opt(v: bool):
    def move(g: tuple) -> bool:
        return True if g[0] == 'leaf' else has_leaf(g[1][1], v)
    return move


def random_game(rng: random.Random, depth: int) -> tuple:
    if depth == 0 or rng.random() < 0.25:
        return dleaf(rng.random() < 0.5)
    return dnode(random_game(rng, depth - 1), random_game(rng, depth - 1))


def random_strategy(rng: random.Random):
    def move(_g: tuple) -> bool:
        return rng.random() < 0.5
    return move


def verify_delegation() -> dict:
    rng = random.Random(SEED + 3)

    refereed = {}
    for d in range(1, 8):
        n = 2 ** d
        trials = 60
        errors = 0
        for _ in range(trials):
            s0 = rng.randrange(MOD)
            honest = trace_of(affine_step, s0, n)
            q = [s0]
            for _i in range(n):
                q.append(affine_step(q[-1]) if rng.random() < 0.7 else rng.randrange(MOD))
            if q[n] == honest[n]:
                q[n] = (honest[n] + 1) % MOD
            probes = bisect_probes(honest, q, d)
            require(len(probes) == d, f'bisection used {len(probes)} probes, not {d}')
            i = bisect(honest, q, d)
            require(0 <= i and i + 1 <= n, 'bisection left its window')
            require(honest[i] == q[i] and honest[i + 1] != q[i + 1], 'bisection did not return an edge')
            require(all(local_check(affine_step, honest, k) for k in range(n)), 'honest trace refuted')
            if not (local_check(affine_step, honest, i) and not local_check(affine_step, q, i)):
                errors += 1
        require(errors == 0, f'refereed bisection erred {errors} times at d={d}')
        refereed[f'd={d}'] = {'steps': n, 'comparisons': d, 'dishonest_trials': trials, 'refereed_error': 0}

    spot = {}
    for d in (2, 3, 4, 5):
        n = 2 ** d
        s0 = rng.randrange(MOD)
        honest = trace_of(affine_step, s0, n)
        misses = 0
        for j in range(n):
            q = detour(affine_step, s0, (honest[j + 1] + 1) % MOD, j, n)
            require(q[n] != honest[n], 'a bijective detour rejoined the honest trace')
            caught = [i for i in range(n) if not local_check(affine_step, q, i)]
            require(caught == [j], f'single-bad-step detour fails checks {caught}, not [{j}]')
            misses += n - 1
            require(bisect(honest, q, d) == j, 'refereed bisection missed the bad step')
        error = Fraction(misses, n * n)
        require(error == Fraction(n - 1, n), f'spot-check error {error} != (n-1)/n')
        spot[f'n={n}'] = {
            'single_prover_one_uniform_check_error': frac(error),
            'refereed_bisection_error': 0, 'refereed_comparisons': d,
        }

    colluding = {}
    for n in (3, 4, 5, 6):
        honest = trace_of(id_step, False, n)
        total = 0
        blind = 0
        for k in range(n):
            for checks in itertools.combinations(range(n), k):
                total += 1
                j = next(i for i in range(n) if i not in checks)
                q = detour(id_step, False, True, j, n)
                same_view = [local_check(id_step, q, i) for i in checks] == [local_check(id_step, honest, i) for i in checks]
                disputes = sum(1 for m in range(n + 1) if q[m] != q[m])
                if same_view and disputes == 0 and q[n] != honest[n]:
                    blind += 1
        require(blind == total, f'n={n}: {total - blind} short check lists caught every detour')
        detours = [detour(id_step, False, True, j, n) for j in range(n)]
        for q in detours:
            require(not all(local_check(id_step, q, i) for i in range(n)), 'full check list missed a detour')
        miss_by_k = {}
        for k in range(n + 1):
            for checks in itertools.combinations(range(n), k):
                misses = sum(1 for q in detours if all(local_check(id_step, q, i) for i in checks))
                require(misses == n - k, f'n={n}, checks={checks}: {misses} detours missed, not {n - k}')
            miss_by_k[str(k)] = frac(Fraction(n - k, n))
        colluding[f'n={n}'] = {
            'check_lists_with_k<n': total, 'lists_with_blind_colluding_detour': blind,
            'full_list_catches_every_detour': True,
            'uniform_detour_miss_prob_by_k': miss_by_k,
        }

    games = 0
    for _ in range(300):
        g = random_game(rng, 6)
        for turn in (False, True):
            value = debate_eval(g, turn)
            require(debate_play(opt_max, opt_min, g, turn) == value, 'optimal debaters missed the value')
            if value:
                require(debate_play(opt_max, random_strategy(rng), g, turn), 'optMax lost a true game')
            else:
                require(not debate_play(random_strategy(rng), opt_min, g, turn), 'optMin lost a false game')
            for v in (False, True):
                if has_leaf(g, v):
                    require(debate_play(reach_opt(v), reach_opt(v), g, turn) == v, 'colluders missed a leaf')
            games += 1
    witness = dnode(dleaf(False), dleaf(True))
    require(debate_eval(witness, True) is True, 'witness value is not true')
    require(debate_play(reach_opt(False), reach_opt(False), witness, True) is False, 'colluders did not reach false')

    return {
        'refereed_bisection': refereed,
        'spot_check_vs_bisection': spot,
        'colluding_blind_zone': colluding,
        'debate': {'game_turn_pairs_checked': games, 'colluding_witness_value': True, 'colluding_outcome': False},
    }


# ---------------------------------------------------------------------------------------------
# Pillar 4: graded forgery and multi-round soundness
# ---------------------------------------------------------------------------------------------

BITS2 = ((0, 0), (0, 1), (1, 0), (1, 1))
FALSE_PARITY_STATEMENT = (0, 1)


def diag_xor(w: tuple) -> tuple:
    v = w[0] ^ w[1]
    return (v, v)


def parity_commit(r: tuple) -> tuple:
    return diag_xor(r)


def parity_respond(w: tuple, r: tuple, c: int) -> tuple:
    return (r[0] ^ (c & w[0]), r[1] ^ (c & w[1]))


def parity_verify(x: tuple, a: tuple, c: int, z: tuple) -> bool:
    """`paritySigmaZK.verify x a c z`."""
    dz = diag_xor(z)
    return dz[0] == (a[0] ^ (c & x[0])) and dz[1] == (a[1] ^ (c & x[1]))


def parity_sim(x: tuple, c: int, z: tuple) -> tuple:
    """`paritySigmaZK.sim x c z`: (first message, response)."""
    dz = diag_xor(z)
    return ((dz[0] ^ (c & x[0]), dz[1] ^ (c & x[1])), z)


def pair_pad_verify(com: tuple, m: tuple, r: tuple) -> bool:
    """`pairPadCommit.verify`: the one-time pad on two bits."""
    return com == (m[0] ^ r[0], m[1] ^ r[1])


def parity_accepted(x: tuple, opens) -> set:
    return {c for c in (0, 1) if any(parity_verify(x, a, c, z) for a in opens for z in BITS2)}


def zp_verify(p: int, x: tuple, a: tuple, c: int, z: int) -> bool:
    """Diagonal toy protocol over Z_p (Python model): accept iff (z, z) = a + c * x."""
    return (z - a[0] - c * x[0]) % p == 0 and (z - a[1] - c * x[1]) % p == 0


def zp_sim(p: int, x: tuple, c: int, z: int) -> tuple:
    return (((z - c * x[0]) % p, (z - c * x[1]) % p), z)


def zp_accepted(p: int, x: tuple, opens) -> set:
    return {c for c in range(p) if any(zp_verify(p, x, a, c, z) for a in opens for z in range(p))}


def verify_graded_forgery() -> dict:
    x = FALSE_PARITY_STATEMENT
    for xs in BITS2:
        for z in BITS2:
            for c in (0, 1):
                a, resp = parity_sim(xs, c, z)
                require(parity_verify(xs, a, c, resp), 'simulator transcript rejected')
    for w in BITS2:
        for r in BITS2:
            for c in (0, 1):
                require(parity_verify(diag_xor(w), parity_commit(r), c, parity_respond(w, r, c)),
                        'honest prover rejected')
    require(all(diag_xor(w) != x for w in BITS2), 'the false statement has a witness')
    for a in BITS2:
        require(len(parity_accepted(x, [a])) <= 1, f'first message {a} accepted on two challenges')
    for size in range(0, 5):
        for opens in itertools.combinations(BITS2, size):
            require(len(parity_accepted(x, opens)) <= size, 'accepted challenges exceed openings')

    collision = []
    for c in (0, 1):
        a = (0, 1) if c else (0, 0)
        require(pair_pad_verify((0, 0), a, a), 'pad commitment does not open')
        require(parity_verify(x, a, c, (0, 0)), 'collision opening rejected')
        collision.append(c)
    for rho in BITS2:
        opens = {parity_sim(x, c, rho)[0] for c in (0, 1)}
        require(len(opens) == 2, 'equivocating prover used fewer than two openings')

    parity = {
        'binding_e=1': {'accepted_challenges': 1, 'accept_prob': frac(HALF)},
        'one_collision_e=2': {'accepted_challenges': len(collision), 'accept_prob': frac(Fraction(len(collision), 2))},
        'equivocal_e=|Chal|=2': {'openings_needed': 2, 'accept_prob': '1'},
    }

    zp = {}
    for p in (2, 3, 5, 7):
        xz = (0, 1)
        for a in itertools.product(range(p), repeat=2):
            require(len(zp_accepted(p, xz, [a])) <= 1, f'Z_{p}: one first message accepted twice')
        if p <= 3:
            points = list(itertools.product(range(p), repeat=2))
            for size in range(0, p + 2):
                for opens in itertools.combinations(points, size):
                    require(len(zp_accepted(p, xz, opens)) <= size, f'Z_{p}: accepted exceeds openings')
        grades = {}
        for e in range(1, p + 1):
            opens = [zp_sim(p, xz, c, 0)[0] for c in range(e)]
            require(len(set(opens)) == e, 'simulated openings collide')
            accepted = zp_accepted(p, xz, opens)
            require(accepted == set(range(e)), f'Z_{p}, e={e}: accepted {sorted(accepted)}')
            grades[f'e={e}'] = frac(Fraction(e, p))
        zp[f'p={p}'] = {'accept_prob_by_openings': grades, 'binding': grades['e=1'], 'equivocal': grades[f'e={p}']}

    return {'parity_protocol': parity, 'diagonal_Zp_toy_protocol': zp}


def parity_round_options() -> list:
    """Bound one-round provers: one first message a, a response for each challenge."""
    return [(a, r0, r1) for a in BITS2 for r0 in BITS2 for r1 in BITS2]


def round_accepts(option: tuple, c: int) -> bool:
    a, r0, r1 = option
    return parity_verify(FALSE_PARITY_STATEMENT, a, c, r1 if c else r0)


def guessing_prover_accepts(guess: tuple, ch: tuple, rho: tuple = (0, 0)) -> bool:
    x = FALSE_PARITY_STATEMENT
    return all(parity_verify(x, parity_sim(x, g, rho)[0], c, parity_sim(x, g, rho)[1]) for g, c in zip(guess, ch))


def equivocating_prover_accepts(ch: tuple, rho: tuple = (0, 0)) -> bool:
    x = FALSE_PARITY_STATEMENT
    return all(parity_verify(x, parity_sim(x, c, rho)[0], c, parity_sim(x, c, rho)[1]) for c in ch)


def keyed_acceptance(lam: int, rounds: int) -> dict:
    """Uniform key in 2^lam keys, one equivocable key (coll = 2^-lam); exact acceptance."""
    keys = 2 ** lam
    bad_keys = {0}
    guess = tuple([0] * rounds)
    accepted = 0
    for k in range(keys):
        for ch in itertools.product((0, 1), repeat=rounds):
            if k in bad_keys:
                accepted += int(equivocating_prover_accepts(ch))
            else:
                accepted += int(guessing_prover_accepts(guess, ch))
    accept = Fraction(accepted, keys * 2 ** rounds)
    coll = Fraction(len(bad_keys), keys)
    bound = HALF ** rounds + coll
    exact = coll + (1 - coll) * HALF ** rounds
    require(accept == exact, f'keyed acceptance {accept} != {exact}')
    require(accept <= bound, f'keyed acceptance {accept} above (1/2)^r + coll = {bound}')
    return {'accept': frac(accept), 'coll': frac(coll), 'bound_(1/2)^r+coll': frac(bound)}


def verify_multi_round_soundness() -> dict:
    options = parity_round_options()
    per_round_max = max(Fraction(sum(1 for c in (0, 1) if round_accepts(o, c)), 2) for o in options)
    require(per_round_max == HALF, f'one bound round accepted with probability {per_round_max}')

    brute = {}
    for r in (1, 2):
        best = Fraction(0)
        vectors = list(itertools.product((0, 1), repeat=r))
        for prover in itertools.product(options, repeat=r):
            count = sum(1 for ch in vectors if all(round_accepts(prover[i], ch[i]) for i in range(r)))
            best = max(best, Fraction(count, len(vectors)))
        require(best == HALF ** r, f'r={r}: best bound prover {best} != (1/2)^r')
        brute[f'r={r}'] = {'provers': len(options) ** r, 'max_accept': frac(best)}

    product = {}
    for r in range(1, 13):
        product[f'r={r}'] = frac(per_round_max ** r)

    walls = {}
    for r in range(1, 7):
        vectors = list(itertools.product((0, 1), repeat=r))
        equivocal = Fraction(sum(1 for ch in vectors if equivocating_prover_accepts(ch)), len(vectors))
        require(equivocal == 1, 'equivocating prover is not always accepted')
        for guess in vectors:
            guessed = Fraction(sum(1 for ch in vectors if guessing_prover_accepts(guess, ch)), len(vectors))
            require(guessed == HALF ** r, f'guessing prover accepted with {guessed}, not (1/2)^r')
        walls[f'r={r}'] = {'equivocating_accept': frac(equivocal), 'guessing_bound_accept': frac(HALF ** r)}

    keyed = {}
    for lam in range(1, 6):
        for rounds in range(1, 6):
            keyed[f'lam={lam},r={rounds}'] = keyed_acceptance(lam, rounds)
    diagonal = {str(lam): keyed[f'lam={lam},r={lam}'] for lam in range(1, 6)}

    return {
        'bound_rounds_brute_force': brute,
        'bound_rounds_product_(1/2)^r': product,
        'broken_binding_or_predictable_wall': walls,
        'keyed_rounds': keyed,
        'keyed_rounds_r=lam': diagonal,
    }


def main() -> int:
    report = {
        'pillar1_blackbox_blindness': verify_blackbox_blindness(),
        'pillar2_asymptotic_indistinguishability': verify_asymptotic_indistinguishability(),
        'pillar3_delegation': verify_delegation(),
        'pillar4_graded_forgery': verify_graded_forgery(),
        'pillar4_multi_round_soundness': verify_multi_round_soundness(),
        'rule2_note': 'finite exact checks; they can refute an implementation, never certify Negligible',
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
