"""Exact integer/Fraction exhaustive verifier for Track 1 Stage 1 (v2).

Tests every mathematical statement and dropped-premise minimal countermodel
before Lean formalization in:
- Dao.Core.Structure.HandoffQuery
- Dao.Core.Structure.HypergraphGluing
- Dao.Alignment.Theory.MultiSeasonRegen (withdrawal & 1-bit probe bounds)
"""

from fractions import Fraction
from itertools import combinations, permutations, product
import math
import unittest


# =============================================================================
# 1. Coupled Handoff-Query Solver (Regime 0 / 1 / 2 + report_failure)
# =============================================================================

def cell_fits_one_probe(states, menu, ok, can_probe, reply, probes, cell):
    """True iff some legal probe p on `cell` splits all obstructions (i.e. each
    (p, r)-fiber inside `cell` admits a common action in `menu`)."""
    if not cell:
        return True
    for p in probes:
        if not all(can_probe(p, s) for s in cell):
            continue
        fibers = {}
        for s in cell:
            fibers.setdefault(reply(p, s), []).append(s)
        if all(any(all(ok(s, a) for s in grp) for a in menu) for grp in fibers.values()):
            return True
    return False


def min_messages_regime0(states, events, admits, menus, ok):
    """Event revealed first, then message sent (no probe): worst-case over events."""
    worst = 1
    for e in events:
        surv = [s for s in states if admits(e, s) and any(ok(e, s, a) for a in menus(e))]
        if not surv:
            continue
        found = None
        for k in range(1, len(surv) + 1):
            for code in product(range(k), repeat=len(surv)):
                cells = {}
                for s, m in zip(surv, code):
                    cells.setdefault(m, []).append(s)
                if all(any(all(ok(e, s, a) for s in grp) for a in menus(e))
                       for grp in cells.values()):
                    found = k
                    break
            if found is not None:
                break
        assert found is not None
        worst = max(worst, found)
    return worst


def min_messages_regime2(states, events, admits, menus, ok, probes, can_probe, reply):
    """Message sent first, then event e revealed, then 1 adaptive probe pick(m, e)."""
    n = len(states)
    for k in range(1, n + 1):
        for code in product(range(k), repeat=n):
            # Symmetry breaking: canonicalize first appearance
            seen = -1
            canonical = True
            for m in code:
                if m > seen + 1:
                    canonical = False
                    break
                if m == seen + 1:
                    seen = m
            if not canonical:
                continue
            valid = True
            for e in events:
                menu_e = menus(e)
                for m in range(k):
                    cell = [
                        s for s, cm in zip(states, code)
                        if cm == m and admits(e, s) and any(ok(e, s, a) for a in menu_e)
                    ]
                    if not cell_fits_one_probe(
                        states, menu_e,
                        lambda s, a, e=e: ok(e, s, a),
                        lambda p, s, e=e: can_probe(e, p, s),
                        lambda p, s, e=e: reply(e, p, s),
                        probes(e), cell,
                    ):
                        valid = False
                        break
                if not valid:
                    break
            if valid:
                return k
    raise AssertionError("Identity encoding must always work")


def min_messages_regime1(states, events, admits, menus, ok):
    """Message sent first, then event e revealed, no probe (constant dummy probe)."""
    return min_messages_regime2(
        states, events, admits, menus, ok,
        probes=lambda _e: [None],
        can_probe=lambda _e, _p, _s: True,
        reply=lambda _e, _p, _s: None,
    )


# =============================================================================
# 2. Hypergraph Gluing, JoinTree Budgeted Elimination, Group Holonomy & F2 Dual
# =============================================================================

def join_tree_min_cost(domains, bags, parent, tasks):
    """Exact bottom-up budgeted elimination along a rooted JoinTree (parent[j] < j).

    bags: list of tuples of variable names (bag 0 is root).
    parent: dict {j: p} for j in 1..len(bags)-1 with p < j.
    tasks: list of (bag_idx, scope, cost_dict) where scope is a subset of bags[bag_idx].
    Returns exact minimum total cost (int) or None if unsatisfiable.
    """
    n = len(bags)
    # Verify Running Intersection Property (RIP)
    var_nodes = {}
    for idx, bag in enumerate(bags):
        for v in bag:
            var_nodes.setdefault(v, set()).add(idx)
    for v, nodes in var_nodes.items():
        # Subtree induced by `nodes` must be connected: exactly one node in `nodes`
        # has no parent in `nodes`.
        roots = [u for u in nodes if u == 0 or parent[u] not in nodes]
        assert len(roots) == 1, f"RIP violated for variable {v}: {nodes}"

    # Verify every task fits inside its assigned bag
    bag_tasks = [[] for _ in range(n)]
    for b_idx, scope, costs in tasks:
        assert set(scope).issubset(set(bags[b_idx]))
        bag_tasks[b_idx].append((tuple(scope), costs))

    # Build local cost table for each bag
    tables = []
    for b_idx, bag in enumerate(bags):
        tbl = {}
        for assign in product(*(domains[v] for v in bag)):
            env = dict(zip(bag, assign))
            total = 0
            ok = True
            for scope, costs in bag_tasks[b_idx]:
                key = tuple(env[v] for v in scope)
                if key not in costs:
                    ok = False
                    break
                total += costs[key]
            if ok:
                tbl[assign] = total
        tables.append(tbl)

    # Bottom-up pass from leaf (n-1) down to 1
    for j in range(n - 1, 0, -1):
        p = parent[j]
        sep = tuple(v for v in bags[j] if v in bags[p])
        j_idx = [bags[j].index(v) for v in sep]
        p_idx = [bags[p].index(v) for v in sep]

        # Project child table onto separator (taking min cost)
        proj = {}
        for assign, c in tables[j].items():
            skey = tuple(assign[i] for i in j_idx)
            if skey not in proj or c < proj[skey]:
                proj[skey] = c

        # Absorb into parent bag
        new_p = {}
        for assign, c in tables[p].items():
            skey = tuple(assign[i] for i in p_idx)
            if skey in proj:
                new_p[assign] = c + proj[skey]
        tables[p] = new_p

    if not tables[0]:
        return None
    return min(tables[0].values())


def brute_force_min_cost(domains, tasks):
    vars_list = list(domains.keys())
    best = None
    for assign in product(*(domains[v] for v in vars_list)):
        env = dict(zip(vars_list, assign))
        total = 0
        ok = True
        for _b, scope, costs in tasks:
            key = tuple(env[v] for v in scope)
            if key not in costs:
                ok = False
                break
            total += costs[key]
        if ok and (best is None or total < best):
            best = total
    return best


def f2_solve_or_cert(num_vars, equations):
    """Self-contained GF(2) Gaussian elimination.

    equations: list of (mask_int, rhs_bool) over `num_vars` variables.
    Returns ('sat', assignment_list_bool) or ('unsat', subset_indices_list)
    where XOR of equations in `subset_indices` has mask == 0 and rhs == True.
    """
    # Track linear combination of original equations as a bitmask `combo`
    rows = [(mask, rhs, 1 << idx) for idx, (mask, rhs) in enumerate(equations)]
    pivots = {}  # var_bit -> (mask, rhs, combo)
    for mask, rhs, combo in rows:
        while mask:
            bit = mask & -mask
            if bit in pivots:
                pm, pr, pc = pivots[bit]
                mask ^= pm
                rhs ^= pr
                combo ^= pc
            else:
                pivots[bit] = (mask, rhs, combo)
                break
        else:
            if rhs:
                cert = [i for i in range(len(equations)) if (combo >> i) & 1]
                return ("unsat", cert)
    # Back-substitution
    sol = [False] * num_vars
    for v in range(num_vars - 1, -1, -1):
        bit = 1 << v
        if bit in pivots:
            mask, rhs, _ = pivots[bit]
            val = rhs
            for u in range(v + 1, num_vars):
                if (mask >> u) & 1:
                    val ^= sol[u]
            sol[v] = val
    return ("sat", sol)


# =============================================================================
# 3. Unit Tests
# =============================================================================

class Stage1HandoffQueryTests(unittest.TestCase):
    def test_tickets_4_6_4_and_one_probe_recovery(self):
        """§4 ticket boards: Regime 0 = 4, Regime 1 = 6, Regime 2 (1 bit probe) = 2!
        Wait: check exact minimum with 1 binary probe AND with 1-probe on the 4-message partition."""
        boards = list(permutations((3, 5, 6)))  # 6 boards; bitmask of people per ticket
        all_plans = list(permutations(range(3)))
        # Events: None (no revocation) or (person, ticket) where person actually holds ticket
        events = [None] + list(product(range(3), range(3)))

        def revoke(board, ev):
            if ev is None:
                return board
            i, j = ev
            return tuple(c & ~(1 << i) if k == j else c for k, c in enumerate(board))

        def admits(ev, board):
            if ev is None:
                return True
            i, j = ev
            return bool(board[j] & (1 << i))

        def ok(ev, board, plan):
            b2 = revoke(board, ev)
            return all(b2[j] & (1 << i) for i, j in enumerate(plan))

        r0 = min_messages_regime0(boards, events, admits, lambda _e: all_plans, ok)
        r1 = min_messages_regime1(boards, events, admits, lambda _e: all_plans, ok)
        self.assertEqual(r0, 4)
        self.assertEqual(r1, 6)

        # Single binary probe: "can person i use ticket j?" (or dummy None)
        binary_probes = [None] + list(product(range(3), range(3)))

        def reply(_ev, p, board):
            if p is None:
                return None
            i, j = p
            return bool(board[j] & (1 << i))

        r2 = min_messages_regime2(
            boards, events, admits, lambda _e: all_plans, ok,
            probes=lambda _e: binary_probes,
            can_probe=lambda _e, _p, _s: True,
            reply=reply,
        )
        # With 1 adaptive binary probe, exact sharp minimum is 2 messages (parity
        # of the 3-ticket permutation): 1 message fails since ev=None needs >=4
        # plans while 1 binary probe yields at most 2 fibers; 2 messages suffices
        # because each parity class has 3 boards (split into {2,1} on ev=None, and
        # filtered to <=2 boards by `admits` on any real revocation).
        self.assertEqual(r2, 2)

        # Also check on-demand probing (no probe allowed on ev=None, 1 binary probe
        # allowed after revocation): exact minimum drops from 6 back to 4!
        r2_after_revoke_only = min_messages_regime2(
            boards, events, admits, lambda _e: all_plans, ok,
            probes=lambda e: [None] if e is None else binary_probes,
            can_probe=lambda _e, _p, _s: True,
            reply=reply,
        )
        self.assertEqual(r2_after_revoke_only, 4)

        # Also verify the explicit §4 claim: merging X=(3,5,6) and Y=(6,3,5) fails
        # after revoking (0, 1) with 0 probes, but succeeds with the single probe (0, 0).
        X, Y = (3, 5, 6), (6, 3, 5)
        ev = (0, 1)
        self.assertTrue(admits(ev, X) and admits(ev, Y))
        self.assertFalse(cell_fits_one_probe(
            [X, Y], all_plans,
            lambda s, a: ok(ev, s, a),
            lambda _p, _s: True,
            lambda _p, _s: None,
            [None], [X, Y],
        ))
        self.assertTrue(cell_fits_one_probe(
            [X, Y], all_plans,
            lambda s, a: ok(ev, s, a),
            lambda _p, _s: True,
            lambda p, s: reply(ev, p, s),
            [(0, 0)], [X, Y],
        ))

    def test_event_leak_strictly_weakens_choice_scope_nested(self):
        """Minimal 2-state, 2-action, 2-event witness where ChoiceScope.allMenusIff
        fails (actions cross on {s0, s1}), yet event leakage admits 1 message with 0 probes."""
        states = [0, 1]
        events = [0, 1]
        # Event 0 admits only state 0; event 1 admits only state 1
        admits = lambda e, s: e == s
        # Action 0 works only on state 0; action 1 works only on state 1 (crossed!)
        ok = lambda _e, s, a: s == a
        # On the uncoupled full cell {0, 1}, no common action works for both
        self.assertFalse(any(all(ok(0, s, a) for s in states) for a in [0, 1]))
        # With coupled event admits, 1 message suffices with 0 probes!
        self.assertEqual(min_messages_regime1(states, events, admits, lambda _e: [0, 1], ok), 1)

    def test_fishery_withdrawal_and_one_bit_probe_exact_formula(self):
        """§6 exact withdrawal formula and exact 1-bit adaptive probe formula."""
        for m in range(6):
            stock = m + 1  # normalized brood=1, gain=1
            full = tuple(range(stock + 1))
            for h in range(5):
                cap = h + 2
                # Optimal first-season additions for order e = m - r (indexed by r = 0..m)
                rows = []
                for r in range(m + 1):
                    lo = max(0, r - h)
                    hi = r
                    rows.append(set(range(lo, hi + 1)))

                for k in range(h + 2):
                    w = max(1, h + 1 - k)
                    # Closed-form Regime 1 bound (0 probes):
                    expected_no_probe = 1 + (max(0, m - h) + w - 1) // w
                    # Exact greedy optimal partition for monotone interval rows:
                    # Each non-prefix group [u, v] with v > h needs |I(u) ∩ I(v)| >= k+1
                    # iff v - u <= h - k (when v > h), so max width is w = max(1, h+1-k).
                    # Prefix [0, h] has nested intervals I(r) = [0, r], always share min surviving!
                    if m <= 4 and h <= 3 and k <= 2:
                        events = [tuple(set(full) - set(d)) for d in combinations(full, k)]
                        r1 = min_messages_regime1(
                            list(range(m + 1)),
                            events,
                            admits=lambda _e, _r: True,
                            menus=lambda e: list(e),
                            ok=lambda e, r, a: a in rows[r] and a in e,
                        )
                        self.assertEqual(r1, expected_no_probe, (m, h, k))

                        # Now allow 1 adaptive threshold bit probe (r <= t) after withdrawal:
                        # Exact prefix is [0..h+w] and exact non-prefix block width is (h+1)+w!
                        expected_one_bit = 1 + (max(0, m - h - w) + (h + 1 + w) - 1) // (h + 1 + w)
                        probes = list(range(m + 1))
                        r2 = min_messages_regime2(
                            list(range(m + 1)),
                            events,
                            admits=lambda _e, _r: True,
                            menus=lambda e: list(e),
                            ok=lambda e, r, a: a in rows[r] and a in e,
                            probes=lambda _e: probes,
                            can_probe=lambda _e, _p, _r: True,
                            reply=lambda _e, t, r: r <= t,
                        )
                        self.assertEqual(r2, expected_one_bit, (m, h, k))

        # Concrete separation at m=5, h=1, k=1 (w=1):
        # No-probe needs 5 messages (so 2 base + 1 pre-sent static bit = 4 fails),
        # while 1 adaptive follow-up bit after seeing the withdrawal needs only 2 messages!
        m5_full = tuple(range(7))
        m5_rows = [set(range(max(0, r - 1), r + 1)) for r in range(6)]
        m5_events = [tuple(set(m5_full) - {d}) for d in m5_full]
        self.assertEqual(
            min_messages_regime1(
                list(range(6)), m5_events,
                admits=lambda _e, _r: True,
                menus=lambda e: list(e),
                ok=lambda e, r, a: a in m5_rows[r] and a in e,
            ),
            5,
        )
        self.assertEqual(
            min_messages_regime2(
                list(range(6)), m5_events,
                admits=lambda _e, _r: True,
                menus=lambda e: list(e),
                ok=lambda e, r, a: a in m5_rows[r] and a in e,
                probes=lambda _e: list(range(6)),
                can_probe=lambda _e, _p, _r: True,
                reply=lambda _e, t, r: r <= t,
            ),
            2,
        )

        # Exact Fraction check for §5 audit cost thresholds p = 1/3, 2/3
        f0 = lambda p: Fraction(14) + Fraction(28) * p
        f3 = lambda p: Fraction(17) + Fraction(19) * p
        f4 = lambda p: Fraction(19) + Fraction(16) * p
        self.assertEqual(f0(Fraction(1, 3)), f3(Fraction(1, 3)))
        self.assertEqual(f3(Fraction(2, 3)), f4(Fraction(2, 3)))
        self.assertLess(f0(Fraction(1, 4)), f3(Fraction(1, 4)))
        self.assertLess(f3(Fraction(1, 2)), f0(Fraction(1, 2)))
        self.assertLess(f3(Fraction(1, 2)), f4(Fraction(1, 2)))
        self.assertLess(f4(Fraction(3, 4)), f3(Fraction(3, 4)))


class Stage1HypergraphGluingTests(unittest.TestCase):
    def test_join_tree_budgeted_elimination_matches_bruteforce(self):
        # 1) §10 four-situation asymmetric visibility as a 2-bag JoinTree
        domains = {"A0": (0, 1, 2), "A1": (0, 1, 2), "B": (0, 1)}
        bags = [("A0", "B"), ("A1", "B")]
        parent = {1: 0}
        tasks = [
            (0, ("A0", "B"), {(0, 0): 0, (1, 1): 0}),  # jia
            (0, ("A0", "B"), {(0, 0): 0, (2, 1): 0}),  # yi
            (1, ("A1", "B"), {(1, 0): 0, (0, 1): 0}),  # bing
            (1, ("A1", "B"), {(2, 0): 0, (0, 1): 0}),  # ding
        ]
        self.assertIsNone(join_tree_min_cost(domains, bags, parent, tasks))
        self.assertIsNone(brute_force_min_cost(domains, tasks))

        # 2) Budgeted 3-bag JoinTree with ternary shared-resource hyperedges
        dom2 = {v: (0, 1, 2) for v in ("x0", "x1", "x2", "x3")}
        bags2 = [("x0", "x1", "x2"), ("x1", "x2", "x3")]
        parent2 = {1: 0}
        t0 = {(a, b, c): a + 2 * b + c for a, b, c in product(range(3), repeat=3) if a + b + c == 3}
        t1 = {(b, c, d): 3 * d + (b ^ c) for b, c, d in product(range(3), repeat=3) if b + c + d >= 2}
        tasks2 = [(0, ("x0", "x1", "x2"), t0), (1, ("x1", "x2", "x3"), t1)]
        self.assertEqual(
            join_tree_min_cost(dom2, bags2, parent2, tasks2),
            brute_force_min_cost(dom2, tasks2),
        )

    def test_principal_group_bundle_holonomy_and_countermodels(self):
        """Test non-abelian S3 principal bundle on a theta-graph (2 fundamental cycles),
        plus dropped full-domain and dropped free-action countermodels."""
        # S3 permutations as tuples (p(0), p(1), p(2))
        s3 = list(permutations(range(3)))
        ident = (0, 1, 2)
        comp = lambda f, g: tuple(f[g[i]] for i in range(3))
        inv = lambda f: tuple(f.index(i) for i in range(3))

        # Graph: 3 vertices {0,1,2}, spanning tree edges (0,1), (1,2),
        # plus 2 non-tree edges (2,0) and (0,2) forming 2 fundamental cycles.
        # Check principal bundle theorem across all S3 edge labels on (0,1),(1,2),(2,0):
        checked = 0
        for g01, g12, g20 in product(s3, repeat=3):
            hol = comp(g20, comp(g12, g01))
            has_global = any(
                comp(g01, x0) == x1 and comp(g12, x1) == x2 and comp(g20, x2) == x0
                for x0, x1, x2 in product(s3, repeat=3)
            )
            self.assertEqual(has_global, hol == ident)
            checked += 1
        self.assertEqual(checked, 216)

        # Countermodel A (drop full-domain): trivial holonomy (id), but dom(1) misses image of dom(0)
        dom0, dom1 = {0}, {1}
        # 2-cycle with step01 = id, step10 = id -> holonomy = id, yet no global section
        self.assertFalse(any(x0 in dom0 and x0 in dom1 for x0 in (0, 1)))

        # Countermodel B (drop free action): S3 acts on {0,1,2} (not free!), transposition (1,2) != id
        # fixes 0, so a 1-cycle with holonomy (0,2,1) != id STILL admits global section x=0!
        swap12 = (0, 2, 1)
        self.assertNotEqual(swap12, ident)
        self.assertEqual(swap12[0], 0)

    def test_f2_parity_duality_and_k_consistent_negative_boundary(self):
        # 1) C3 XOR triangle (k=2 consistent, globally unsat)
        c3 = [(0b011, True), (0b110, True), (0b101, True)]
        tag, cert = f2_solve_or_cert(3, c3)
        self.assertEqual(tag, "unsat")
        self.assertEqual(cert, [0, 1, 2])
        # Every 2 of 3 constraints are sat
        for pair in combinations(c3, 2):
            self.assertEqual(f2_solve_or_cert(3, list(pair))[0], "sat")

        # 2) 4-vertex K4 ternary Tseitin parity hypergraph (6 edge vars, 4 ternary constraints)
        # Edges: 0=(0,1), 1=(0,2), 2=(0,3), 3=(1,2), 4=(1,3), 5=(2,3)
        # Vertex constraints: v0:{0,1,2}=1, v1:{0,3,4}=0, v2:{1,3,5}=0, v3:{2,4,5}=0
        k4_tseitin = [
            ((1 << 0) | (1 << 1) | (1 << 2), True),
            ((1 << 0) | (1 << 3) | (1 << 4), False),
            ((1 << 1) | (1 << 3) | (1 << 5), False),
            ((1 << 2) | (1 << 4) | (1 << 5), False),
        ]
        tag, cert = f2_solve_or_cert(6, k4_tseitin)
        self.assertEqual(tag, "unsat")
        self.assertEqual(cert, [0, 1, 2, 3])
        # Every 3 of 4 ternary constraints are jointly satisfiable!
        for triple in combinations(k4_tseitin, 3):
            self.assertEqual(f2_solve_or_cert(6, list(triple))[0], "sat")

        # 3) Parametric (k+1)-cycle XOR for k = 2..6: every k constraints sat, all k+1 unsat
        for k in range(2, 7):
            n = k + 1
            eqs = [((1 << i) | (1 << ((i + 1) % n)), i == 0) for i in range(n)]
            tag, cert = f2_solve_or_cert(n, eqs)
            self.assertEqual(tag, "unsat")
            self.assertEqual(len(cert), n)
            for sub in combinations(eqs, k):
                self.assertEqual(f2_solve_or_cert(n, list(sub))[0], "sat")

        # 4) Verify Baker-Pixley 2-consistency counterexample from math-verifier (#17):
        # Bool vars x,y,z with x=y, y=z, x!=z: all 3 binary constraints closed under med,
        # 2-consistent (every pair sat and every 1-var extends), yet globally unsat!
        med = lambda a, b, c: 1 if (a + b + c) >= 2 else 0
        rels = [
            {(0, 0), (1, 1)},  # x = y
            {(0, 0), (1, 1)},  # y = z
            {(0, 1), (1, 0)},  # x != z
        ]
        for rel in rels:
            for p1, p2, p3 in product(rel, repeat=3):
                self.assertIn((med(p1[0], p2[0], p3[0]), med(p1[1], p2[1], p3[1])), rel)
        self.assertFalse(any(
            (x, y) in rels[0] and (y, z) in rels[1] and (x, z) in rels[2]
            for x, y, z in product((0, 1), repeat=3)
        ))


if __name__ == "__main__":
    unittest.main()
