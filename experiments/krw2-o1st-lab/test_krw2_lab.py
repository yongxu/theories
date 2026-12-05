#!/usr/bin/env python3
"""Unit tests for the KRW2 / O1-ST PAC-Bayes single-trajectory lab.

Run (from the repository root):
    python3 -B -O -m unittest discover -s experiments/krw2-o1st-lab -v

`-O` safe: the file uses only `unittest.TestCase` methods, never the `assert` statement.
Each test names the draft statement it recognises (`drafts/2026-12-06-grand-unification/
krw2-o1st-pacbayes-attack.md`): T1-T7 are proved there on paper and checked here on instances;
E1-E5 are empirical findings, pinned here as regressions, not as proofs.

Every quantity the draft reports is RECOMPUTED here from the lab modules (`instances`,
`pb_trajectory`, `slice_khrapchenko`, `sandwich_regime`, `adversary_bracket`, `ad_refutation`).
Stored `results/*.json` files are only ever compared AGAINST a live recomputation (regression), never
read as the evidence for a claim.  The one exception is E4's 24-minute closure search: its stored rows
are re-decided here by `witness_search.bracket_decide` and two of its pairs are recomputed live.
"""
from __future__ import annotations

import ast
import itertools
import json
import math
import random
import sys
import unittest
from fractions import Fraction
from pathlib import Path

_HERE = Path(__file__).resolve().parent
_ROOT = _HERE.parent.parent
sys.path.insert(0, str(_HERE.parent / "krw-frontier-lab"))
sys.path.insert(0, str(_HERE))

from kw_solver import (  # noqa: E402  read-only import of the landed KRW1 lab
    compose_functions,
    make_kw_function_game,
    make_strong_composition_game,
    standard_functions,
)
from single_trajectory_walk import walk_protocol_trajectory  # noqa: E402
from instances import full_suite, gadget_suite, inner_suite, killer_instances, parity_gadget_family  # noqa: E402
from pb_trajectory import (  # noqa: E402
    CompCtx,
    analyze_instance,
    children,
    collision,
    coupled_count,
    enumerate_leaves,
    exact_false_mass,
    false_block_profile,
    fiber_leaf_ledger,
    free_dodge_exists,
    iter_indices,
    j_marginal,
    leaf_is_legit,
    ledger_and_rigidity,
    literal_cover_check,
    rigidity_condition,
    rect_in_Sc_fiber,
    walk,
)
from adversary_bracket import dual_value, nae3_exact_certificates, primal_lower, primal_value  # noqa: E402
from ad_refutation import analyse_k  # noqa: E402
from sandwich_regime import gamma2_row, parity_upper_closed, parity_upper_recursive  # noqa: E402
from slice_khrapchenko import InnerDepth, analyze_gamma, gamma_of_rect  # noqa: E402
from witness_search import bracket_decide, exact_depth, summarise  # noqa: E402

TOL = 1e-9
_RESULTS = _HERE / "results"


def _load(name: str):
    return json.loads((_RESULTS / name).read_text(encoding="utf-8"))


_CACHE: dict = {}


def _killers():
    return {name: (game, proto, f, g) for name, game, proto, f, g in killer_instances()}


def _suite():
    if "suite" not in _CACHE:
        _CACHE["suite"] = full_suite(include_large=True)
    return _CACHE["suite"]


def _instance(name: str):
    for inst in _suite():
        if inst[0] == name:
            return inst
    raise KeyError(name)


def _gamma(name: str):
    key = ("gamma", name)
    if key not in _CACHE:
        _, game, proto, f, g = _instance(name)
        _CACHE[key] = analyze_gamma(name, game, proto, f, g)
    return _CACHE[key]


def _edge_ledger():
    """Live: for every instance and outer edge (first 64, as the suite), the exact leaf ledger and the DP."""
    if "ledger" not in _CACHE:
        rows = []
        for name, game, proto, f, g in _suite():
            ctx = CompCtx(game, f, g)
            for e in ctx.outer_edges()[:64]:
                rows.append((name, e, fiber_leaf_ledger(ctx, proto, e), free_dodge_exists(ctx, proto, e)))
        _CACHE["ledger"] = rows
    return _CACHE["ledger"]


def _excess(mass: Fraction, depth: int) -> float:
    return math.log2(mass.denominator / mass.numerator) - depth


def _khrap(f) -> Fraction:
    ones = [a for a in range(1 << f.n) if f.tt[a]]
    zeros = [b for b in range(1 << f.n) if not f.tt[b]]
    edges = sum(1 for a in ones for i in range(f.n) if not f.tt[a ^ (1 << i)])
    return Fraction(edges * edges, len(ones) * len(zeros))


def _kw_depth(g) -> int:
    idep = InnerDepth(g)
    ones = tuple(x for x in range(1 << g.n) if g.tt[x])
    zeros = tuple(x for x in range(1 << g.n) if not g.tt[x])
    return idep.depth(ones, zeros)


# ---------------------------------------------------------------------------
# T1  conditioning ceiling (literal cover)
# ---------------------------------------------------------------------------

class TestT1LiteralCeiling(unittest.TestCase):
    def test_literal_rectangles_cover_every_pair(self):
        game, proto, f, g = _killers()["XOR_2<>MAJ_3/P3_Meq_root"]
        ctx = CompCtx(game, f, g)
        for x in ctx.aw:
            for y in ctx.bw:
                self.assertNotEqual(x, y)
                self.assertTrue(any(((x >> c) & 1) != ((y >> c) & 1) for c in range(ctx.N)))

    def test_ceiling_holds_for_three_priors(self):
        for name, (game, proto, f, g) in _killers().items():
            rep = literal_cover_check(CompCtx(game, f, g))
            with self.subTest(name=name):
                self.assertTrue(rep["B1_holds"])
                self.assertGreaterEqual(rep["uniform_max_literal_mass"], rep["floor_1_over_2N"] - TOL)
                self.assertAlmostEqual(rep["certificate_ceiling_bits"], math.log2(2 * rep["N"]), places=6)


# ---------------------------------------------------------------------------
# T2  conditioning KL identity, outer-projection DPI, ledger, Cauchy-Schwarz exchange
# ---------------------------------------------------------------------------

class TestT2LedgerAndExchange(unittest.TestCase):
    def _random_rects(self, ctx, fa, fb, n, seed):
        rng = random.Random(seed)
        ia, ib = list(iter_indices(fa)), list(iter_indices(fb))
        for _ in range(n):
            ua = sum(1 << j for j in rng.sample(ia, rng.randint(1, len(ia))))
            vb = sum(1 << j for j in rng.sample(ib, rng.randint(1, len(ib))))
            yield ua, vb

    def test_conditioning_kl_equals_log_inverse_mass(self):
        # KL(pi(.|R) || pi) = log 1/pi(R)  (generalises WF1 `kl_dirac_eq_log_inv` from points to sets)
        game, proto, f, g = _killers()["XOR_2<>MAJ_3/P3_Meq_root"]
        total = game.num_a * game.num_b
        for am, bm, _ in enumerate_leaves(game, proto)[:12]:
            size = am.bit_count() * bm.bit_count()
            # KL = sum over the |R| pairs of (1/|R|) * log2((1/|R|) / (1/total))
            kl = sum((1 / size) * math.log2(total / size) for _ in range(size))
            self.assertAlmostEqual(kl, math.log2(1 / float(Fraction(size, total))), places=9)

    def test_outer_projection_dpi(self):
        # (X, Y) -> (g(X), g(Y)) is a deterministic Markov kernel: KL of the projected posterior
        # never exceeds KL of the posterior (WH1 `measure_klDiv_markovKernel_dpi`, finite case).
        game, proto, f, g = _killers()["Parity_3<>Parity_3/88leaf_P5xP4"]
        ctx = CompCtx(game, f, g)
        na, nb = game.num_a, game.num_b
        outer_prior = {}
        for ai in range(na):
            for bi in range(nb):
                key = (ctx.a_outer[ai], ctx.b_outer[bi])
                outer_prior[key] = outer_prior.get(key, 0) + 1
        for am, bm, _ in enumerate_leaves(game, proto)[:20]:
            tot = am.bit_count() * bm.bit_count()
            kl_full = math.log2(na * nb / tot)
            post = {}
            for ai in iter_indices(am):
                for bi in iter_indices(bm):
                    key = (ctx.a_outer[ai], ctx.b_outer[bi])
                    post[key] = post.get(key, 0) + 1
            kl_out = sum((c / tot) * math.log2((c / tot) / (outer_prior[k] / (na * nb))) for k, c in post.items())
            self.assertLessEqual(kl_out, kl_full + TOL)

    def test_ledger_exact_cs_and_rigidity_on_protocol_nodes(self):
        for name in ("Parity_3<>Parity_3/88leaf_P5xP4", "XOR_2<>MAJ_3/P3_Meq_root"):
            game, proto, f, g = _killers()[name]
            rep = ledger_and_rigidity(CompCtx(game, f, g), proto)
            with self.subTest(name=name):
                self.assertTrue(rep["ledger_exact"])
                self.assertEqual(rep["cs_exchange_violations"], 0)
                self.assertEqual(rep["rigidity_iff_violations"], 0)
                self.assertEqual(rep["rigidity_mass_bound_violations"], 0)
                self.assertGreater(rep["ledger_rects_checked"], 0)

    def test_ledger_on_mixed_alice_bob_paths_by_brute_force(self):
        # T2b + ledger, recomputed WITHOUT coupled_count: pairs are enumerated one by one, B_diag is read
        # off g's truth table, and the product cost is accumulated step by step along a path that mixes
        # Alice and Bob steps.  Checks (exact Fractions, every node of every path):
        #   pi^c(R) = pi(R) * Ov(R) * B_diag   (ledger with pi(S_c) = 1/B_diag substituted),
        #   prod of per-step kept fractions = pi(R)  (telescoping: KL of the walk = log 1/pi(R)),
        #   pi(R) >= pi^c(R)^2  (T2c).
        for name in ("Parity_3<>Parity_3/88leaf_P5xP4", "XOR_2<>MAJ_3/P3_Meq_root",
                     "XOR_3<>Parity_3/gadget_E[b1:01]+E[b2:01]"):
            _, game, proto, f, g = _instance(name)
            ctx = CompCtx(game, f, g)
            gsize = {c: sum(1 for w in range(1 << g.n) if g.tt[w] == c) for c in (0, 1)}
            mixed_paths = 0
            for a, b, i in ctx.outer_edges():
                fa, fb = ctx.a_fiber[a], ctx.b_fiber[b]
                A = [ctx.aw[t] for t in iter_indices(fa)]
                B = [ctx.bw[t] for t in iter_indices(fb)]
                bdiag = 1
                for r in range(ctx.m):
                    if r != i:
                        bdiag *= gsize[(a >> r) & 1]

                def agree(x, y):
                    return all(ctx.block(x, r) == ctx.block(y, r) for r in range(ctx.m) if r != i)

                sc_total = sum(1 for x in A for y in B if agree(x, y))
                self.assertEqual(Fraction(sc_total, len(A) * len(B)), Fraction(1, bdiag))  # T2b
                for policy in ("left", "right"):
                    node, am, bm, kept, speakers = proto, fa, fb, Fraction(1), set()
                    while True:
                        U = [ctx.aw[t] for t in iter_indices(am)]
                        V = [ctx.bw[t] for t in iter_indices(bm)]
                        pi_r = Fraction(len(U) * len(V), len(A) * len(B))
                        in_sc = sum(1 for x in U for y in V if agree(x, y))
                        self.assertEqual(kept, pi_r)
                        if in_sc:
                            pic_r = Fraction(in_sc, sc_total)
                            ov = Fraction(in_sc, len(U) * len(V))
                            self.assertEqual(pic_r, pi_r * ov * bdiag)
                            self.assertGreaterEqual(pi_r, pic_r * pic_r)
                        if node.kind == "leaf":
                            break
                        speakers.add(node.kind)
                        chs = [(ch, ca, cb) for ch, ca, cb in children(node, am, bm) if ca and cb]
                        spk_a = node.kind == "alice"
                        cur = (am if spk_a else bm).bit_count()
                        if policy == "right":
                            chs = chs[::-1]
                        ch, ca, cb = max(chs, key=lambda t: (t[1] if spk_a else t[2]).bit_count())
                        kept *= Fraction((ca if spk_a else cb).bit_count(), cur)
                        node, am, bm = ch, ca, cb
                    mixed_paths += speakers == {"alice", "bob"}
            with self.subTest(name=name):
                self.assertGreater(mixed_paths, 0)

    def test_coupled_mass_of_fiber_is_inverse_bdiag(self):
        game, proto, f, g = _killers()["Parity_3<>Parity_3/88leaf_P5xP4"]
        ctx = CompCtx(game, f, g)
        for a, b, i in ctx.outer_edges():
            fa, fb = ctx.a_fiber[a], ctx.b_fiber[b]
            pis = Fraction(coupled_count(ctx, fa, fb, i), fa.bit_count() * fb.bit_count())
            bdiag = 1
            for r in range(ctx.m):
                if r != i:
                    bdiag *= ctx.g_sizes[(a >> r) & 1]
            self.assertEqual(pis, Fraction(1, bdiag))
            self.assertAlmostEqual(ctx.b_diag_bits(a, i), math.log2(bdiag), places=12)

    def test_cs_exchange_on_random_rectangles(self):
        # pi(R) >= pi^c(R)^2 for EVERY rectangle in an edge fiber (not only protocol nodes).
        for name in ("Parity_3<>Parity_3/88leaf_P5xP4", "XOR_2<>MAJ_3/P3_Meq_root"):
            game, proto, f, g = _killers()[name]
            ctx = CompCtx(game, f, g)
            for e_idx, (a, b, i) in enumerate(ctx.outer_edges()[:4]):
                fa, fb = ctx.a_fiber[a], ctx.b_fiber[b]
                sa, sb = fa.bit_count(), fb.bit_count()
                tot_c = coupled_count(ctx, fa, fb, i)
                for ua, vb in self._random_rects(ctx, fa, fb, 200, 1000 * e_idx + len(name)):
                    pi_r = Fraction(ua.bit_count() * vb.bit_count(), sa * sb)
                    pic_r = Fraction(coupled_count(ctx, ua, vb, i), tot_c)
                    self.assertGreaterEqual(pi_r, pic_r * pic_r)
                    self.assertEqual(rect_in_Sc_fiber(ctx, ua, vb, i), rigidity_condition(ctx, ua, vb, i))


# ---------------------------------------------------------------------------
# T3  coupled walk: always legit, rate 2
# ---------------------------------------------------------------------------

class TestT3CoupledWalk(unittest.TestCase):
    def test_coupled_walk_legit_and_rate_two_on_suite(self):
        for name, game, proto, f, g in full_suite(include_large=False):
            ctx = CompCtx(game, f, g)
            for e in ctx.outer_edges()[:12]:
                w = walk(ctx, proto, e, "coupled")
                with self.subTest(name=name, edge=e):
                    self.assertTrue(w["legit_leaf"])
                    self.assertTrue(w["rate2_ok"])
                    self.assertLessEqual(w["max_step_kl_bits"], 1.0 + TOL)
                    self.assertLessEqual(w["leaf_product_kl_bits"], 2 * w["kl_bits"] + TOL)

    def test_product_walk_step_at_most_one_bit(self):
        for name, game, proto, f, g in killer_instances():
            ctx = CompCtx(game, f, g)
            for e in ctx.outer_edges():
                self.assertLessEqual(walk(ctx, proto, e, "product")["max_step_kl_bits"], 1.0 + TOL)


# ---------------------------------------------------------------------------
# Killer 1: Parity_3 <> Parity_3, 88-leaf Parity_5 xor Parity_4 protocol
# ---------------------------------------------------------------------------

class TestKiller88Leaf(unittest.TestCase):
    def test_shape_and_exact_false_block_fraction(self):
        ks = _killers()
        for name in ("Parity_3<>Parity_3/88leaf_P5xP4", "Parity_3<>Parity_3/88leaf_P4first"):
            game, proto, f, g = ks[name]
            self.assertTrue(game.verify_protocol(proto)["valid"])
            self.assertEqual(proto.leaves(), 88)
            self.assertEqual(proto.depth(), 8)
            ctx = CompCtx(game, f, g)
            bad = tot = 0
            for am, bm, oi in enumerate_leaves(game, proto):
                r = oi // ctx.k
                for ai in iter_indices(am):
                    for bi in iter_indices(bm):
                        tot += 1
                        bad += ((ctx.a_outer[ai] >> r) & 1) == ((ctx.b_outer[bi] >> r) & 1)
            self.assertEqual(Fraction(bad, tot), Fraction(5, 16))  # 31.25 %
            fb = false_block_profile(ctx, proto)
            self.assertAlmostEqual(fb["mean_edge_false_mass"], 5 / 12, places=6)
            self.assertAlmostEqual(fb["max_edge_false_mass"], 0.5, places=6)

    def test_product_walk_lands_on_false_block_leaf(self):
        game, proto, f, g = _killers()["Parity_3<>Parity_3/88leaf_P5xP4"]
        ctx = CompCtx(game, f, g)
        bad = [walk(ctx, proto, e, "product") for e in ctx.outer_edges()]
        bad = [w for w in bad if not w["legit_leaf"]]
        self.assertEqual(len(bad), 4)  # 4 of 12 outer edges
        for w in bad:
            self.assertEqual(w["edge"][2], 2)
            self.assertEqual(w["leaf_depth"], 6)
            self.assertAlmostEqual(w["kl_bits"], 4.0, places=9)
            self.assertLessEqual(w["max_step_kl_bits"], 1.0 + TOL)

    def test_false_block_landing_is_a_tie_break_artefact(self):
        # E1 / W-A, stated exactly: the product heavy walk's false-block landings depend on how ties
        # between equally heavy children are broken (left-first 4/12, right-first 8/12 on P5xP4), while
        # on 12/12 edges SOME heavy path (every step <= 1 bit) reaches a legitimate leaf (free dodge).
        ks = _killers()
        want = {"Parity_3<>Parity_3/88leaf_P5xP4": (4, 8), "Parity_3<>Parity_3/88leaf_P4first": (4, 4)}
        for name, (left, right) in want.items():
            game, proto, f, g = ks[name]
            ctx = CompCtx(game, f, g)
            edges = ctx.outer_edges()
            with self.subTest(name=name):
                for tb, n_false in (("left", left), ("right", right)):
                    ws = [walk(ctx, proto, e, "product", tie_break=tb) for e in edges]
                    self.assertEqual(sum(1 for w in ws if not w["legit_leaf"]), n_false)
                    self.assertLessEqual(max(w["max_step_kl_bits"] for w in ws), 1.0 + TOL)
                self.assertEqual(sum(1 for e in edges if free_dodge_exists(ctx, proto, e)["free_dodge"]), 12)

    def test_canonical_100_leaf_has_no_false_blocks(self):
        game, proto, f, g = _killers()["Parity_3<>Parity_3/canonical_100leaf"]
        fb = false_block_profile(CompCtx(game, f, g), proto)
        self.assertEqual(proto.leaves(), 100)
        self.assertEqual(fb["all_pairs_false_block_fraction"], 0.0)

    def test_krw1_walk_confirms_false_block_on_p4_branch(self):
        game, proto, f, g = _killers()["Parity_3<>Parity_3/88leaf_P4first"]
        rec = walk_protocol_trajectory(game, proto, f, g, policy="heavy_branch", shallow_depth_cutoff=6)
        self.assertTrue(rec["leaf_false_block_check"]["is_false_block_leaf"])
        self.assertEqual(rec["walk_leaf_depth"], 6)


# ---------------------------------------------------------------------------
# Killer 2: XOR_2 <> MAJ_3 rooted at M_eq -- Step-3 two-block min-entropy spike
# ---------------------------------------------------------------------------

class TestKillerMeqSpike(unittest.TestCase):
    def setUp(self):
        self.game, self.proto, self.f, self.g = _killers()["XOR_2<>MAJ_3/P3_Meq_root"]
        self.rec = walk_protocol_trajectory(self.game, self.proto, self.f, self.g, policy="heavy_branch")

    def test_root_split_is_equitable(self):
        self.assertEqual(self.proto.kind, "alice")
        self.assertEqual((self.game.full_a_mask & self.proto.zero_mask).bit_count(), 16)
        self.assertEqual((self.game.full_a_mask & self.proto.one_mask).bit_count(), 16)

    def test_step0_total_correlation_jump(self):
        s0 = self.rec["steps"][0]
        self.assertAlmostEqual(self.rec["root_metrics"]["alice_tc_bits"], 1.0, places=6)
        self.assertAlmostEqual(s0["after"]["alice_tc_bits"], 1.622556, places=6)
        self.assertEqual(self.rec["first_tc_jump_step"], 0)

    def test_step3_simultaneous_two_block_spike(self):
        steps = self.rec["steps"]
        self.assertEqual(steps[2]["after"]["per_block_def_inf_max"], [0.0, 0.0])
        after = steps[3]["after"]["per_block_def_inf_max"]
        self.assertAlmostEqual(after[0], math.log2(4 / 3), places=6)
        self.assertAlmostEqual(after[1], 1.0, places=6)
        self.assertEqual(steps[3]["blocks_spiked_this_step"], [0, 1])
        self.assertEqual(self.rec["first_simultaneous_multi_block_def_step"], 3)
        self.assertFalse(self.rec["leaf_false_block_check"]["is_false_block_leaf"])

    def test_step3_spike_breaks_only_a_naive_additive_per_step_budget(self):
        # Half-split lemma: if S' is a subset of S with |S'| >= |S| / 2^c, every block's min-entropy
        # deficiency rises by <= c bits, for all blocks at once.  So per block, each rise is <= the
        # step's cost (checked on every step); only the ADDITIVE per-step budget
        # sum_r (rise of def_r) <= step cost breaks, at step 3 (1.415 > 1.0).  Against the speaker's
        # cumulative cost the sum stays inside (1.415 <= 2.415).
        prev = self.rec["root_metrics"]
        cum = {"a": 0.0, "b": 0.0}
        for st in self.rec["steps"]:
            sp = st["speaker"][0]
            cost = -math.log2(st["chosen_mass"])
            cum[sp] += cost
            key = "per_block_def_inf_" + sp
            rises = [after - before for before, after in zip(prev[key], st["after"][key])]
            with self.subTest(step=st["step"]):
                for rise in rises:
                    self.assertLessEqual(rise, cost + 1e-6)
            if st["step"] == 3:
                self.assertAlmostEqual(cost, 1.0, places=9)
                self.assertAlmostEqual(sum(rises), 1 + math.log2(4 / 3), places=6)
                self.assertGreater(sum(rises), cost)
                self.assertLessEqual(sum(st["after"][key]), cum[sp] + 1e-6)
                self.assertAlmostEqual(cum[sp], 2 + math.log2(4 / 3), places=6)
            prev = st["after"]

    def test_meq_protocol_has_no_false_block_mass(self):
        fb = false_block_profile(CompCtx(self.game, self.f, self.g), self.proto)
        self.assertEqual(fb["all_pairs_false_block_fraction"], 0.0)


# ---------------------------------------------------------------------------
# T4  gadget per-step wall; E1 amortised dodge
# ---------------------------------------------------------------------------

class TestT4GadgetWallAndAmortisedDodge(unittest.TestCase):
    def test_gadget_minimax_step_equals_J_for_parity_blocks(self):
        want = {"XOR_2<>Parity_3/gadget_E[b1:01]": 2.0, "XOR_2<>Parity_4/gadget_E[b1:012]": 3.0,
                "XOR_3<>Parity_3/gadget_E[b1:01]+E[b2:01]": 2.0, "XOR_2<>Res2_5/gadget_E[b1:03]": 2.0,
                "XOR_2<>Res1_4/gadget_E[b1:02]": 2.0}
        for name, game, proto, f, g in gadget_suite():
            if name not in want:
                continue
            ctx = CompCtx(game, f, g)
            mm = max(d["minimax_step_kl_bits"] for d in (free_dodge_exists(ctx, proto, e) for e in ctx.outer_edges()))
            with self.subTest(name=name):
                self.assertAlmostEqual(mm, want[name], places=6)

    def test_uniform_marginal_mechanism(self):
        # T4 mechanism: if Y_{r,J} is uniform on g^{-1}(c), Bob's `equal` branch keeps 2^{-|J|} of his fiber.
        fns = standard_functions()
        for g, J in ((fns["Parity_3"], (0, 1)), (fns["Parity_4"], (0, 1, 2))):
            for c in (0, 1):
                words = [y for y in range(1 << g.n) if g.tt[y] == c]
                for w in itertools.product((0, 1), repeat=len(J)):
                    hit = sum(1 for y in words if all(((y >> J[t]) & 1) == w[t] for t in range(len(J))))
                    self.assertEqual(Fraction(hit, len(words)), Fraction(1, 2 ** len(J)))

    def test_suite_edge_ledger_live(self):
        # E2 + T4b + T4c, recomputed live on all 24 instances / 128 edges, twice: by the DP and by the
        # exact leaf ledger (masses read off leaf rectangles).  On this suite the min excess
        # KL - length over legitimate leaves is <= 0 on every edge, exactly 0 on two instances; free
        # dodge fails on 8 instances.  (T4d shows this suite-level finding does NOT extend: excess k - 4.)
        names = {inst[0] for inst in _suite()}
        self.assertEqual(len(names), 24)
        rows = _edge_ledger()
        self.assertEqual(len(rows), 128)
        worst = {}
        free_fail = set()
        kraft_held = exist = 0
        for name, e, leaves, dp in rows:
            legit = [(m, d) for m, d, lg, _ in leaves if lg]
            ex = min(_excess(m, d) for m, d in legit)
            with self.subTest(name=name, edge=e):
                self.assertAlmostEqual(dp["min_excess_kl_minus_length_bits"], ex, places=6)
                self.assertLessEqual(sum(Fraction(1, 2 ** d) for _, d, _, _ in leaves), 1)  # Kraft
            worst[name] = max(worst.get(name, -math.inf), ex)
            if not dp["free_dodge"]:
                free_fail.add(name)
            cond = sum(m for m, _ in legit) >= sum(Fraction(1, 2 ** d) for _, d in legit)
            ok = any(m >= Fraction(1, 2 ** d) for m, d in legit)
            if cond:
                self.assertTrue(ok)  # T4c is sound
            kraft_held += cond
            exist += ok
        self.assertTrue(all(v <= TOL for v in worst.values()))
        self.assertEqual({n for n, v in worst.items() if abs(v) <= TOL},
                         {"XOR_2<>Parity_4/gadget_E[b1:012]", "XOR_3<>Parity_3/gadget_E[b1:01]+E[b2:01]"})
        self.assertEqual((kraft_held, exist), (121, 128))  # T4c's condition is sufficient, not necessary
        self.assertEqual(len(free_fail), 8)
        self.assertIn("XOR_2<>IP_6/xor_flat", free_fail)

    def test_gadget_bill_is_conserved_under_legit_prior(self):
        # T7b, with its premise: for a root gadget E[r : J] in front of a canonical tail (no false
        # blocks), on edges with i != r the false mass is EXACTLY the no-branch mass
        #     F_ab = 1 - sum_w P(w)^2,   P = law of y_{r,J} for y uniform on g^{-1}(a_r),
        # so the legit-leaf prior's up-front price log2 1/(1 - F_ab) = H_2(P) (collision entropy)
        # <= |J|, with equality iff P is uniform.  Non-uniform gadgets (MAJ_3, NAE_3, IP_4) pay LESS.
        uniform_seen = nonuniform_seen = 0
        for name, game, proto, f, g in gadget_suite():
            if "+" in name:
                continue
            J = [int(c) for c in name.split(":")[1].rstrip("]")]
            ctx = CompCtx(game, f, g)
            for e in ctx.outer_edges():
                a, b, i = e
                F = exact_false_mass(ctx, proto, e)
                with self.subTest(name=name, edge=e):
                    if i == 1:
                        self.assertEqual(F, 0)
                        continue
                    col = collision(j_marginal(g, (a >> 1) & 1, J))
                    self.assertEqual(F, 1 - col)
                    self.assertGreaterEqual(col, Fraction(1, 2 ** len(J)))  # H_2 <= |J|
                    if col == Fraction(1, 2 ** len(J)):
                        uniform_seen += 1
                    else:
                        nonuniform_seen += 1
                        self.assertLess(F, 1 - Fraction(1, 2 ** len(J)))  # the old T7b bound fails here
        self.assertGreater(uniform_seen, 0)
        self.assertGreater(nonuniform_seen, 0)

    def test_nonuniform_maj3_gadget_regression(self):
        # Fable P0 counterexample to the unconditioned T7b: MAJ_3 with J = {0,1}: P = (1/2, 1/4, 1/4, 0),
        # F_ab = 5/8 < 3/4, up-front price log2(8/3) = 1.415 < |J| = 2, minimax step 1.0 (no per-step wall).
        _, game, proto, f, g = _instance("XOR_2<>MAJ_3/gadget_E[b1:01]")
        ctx = CompCtx(game, f, g)
        for c in (0, 1):
            self.assertEqual(sorted(j_marginal(g, c, [0, 1]).values()),
                             [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)])
        for e in ctx.outer_edges():
            dp = free_dodge_exists(ctx, proto, e)
            F = exact_false_mass(ctx, proto, e)
            with self.subTest(edge=e):
                self.assertTrue(dp["free_dodge"])
                if e[2] == 0:
                    self.assertEqual(F, Fraction(5, 8))
                    self.assertAlmostEqual(math.log2(1 / (1 - F)), math.log2(8 / 3), places=12)
                    self.assertAlmostEqual(dp["minimax_step_kl_bits"], 1.0, places=9)
        want = {"XOR_2<>NAE_3/gadget_E[b1:01]": {0: Fraction(1, 2), 1: Fraction(13, 18)},
                "XOR_2<>IP_4/gadget_E[b1:02]": {0: Fraction(18, 25), 1: Fraction(2, 3)}}
        for name, by_c in want.items():
            _, game, proto, f, g = _instance(name)
            ctx = CompCtx(game, f, g)
            for e in ctx.outer_edges():
                if e[2] == 0:
                    with self.subTest(name=name, edge=e):
                        self.assertEqual(exact_false_mass(ctx, proto, e), by_c[(e[0] >> 1) & 1])

    def test_double_gadget_false_masses(self):
        _, game, proto, f, g = _instance("XOR_3<>Parity_3/gadget_E[b1:01]+E[b2:01]")
        ctx = CompCtx(game, f, g)
        want = {0: Fraction(15, 16), 1: Fraction(3, 16), 2: Fraction(3, 4)}
        for e in ctx.outer_edges():
            self.assertEqual(exact_false_mass(ctx, proto, e), want[e[2]])
        self.assertAlmostEqual(math.log2(1 / (1 - 15 / 16)), 2 + 2, places=12)


# ---------------------------------------------------------------------------
# T4d / O-AD  refutation of uniform-O(1) amortised dodge on XOR_2 <> Parity_k
# ---------------------------------------------------------------------------

class TestT4dAmortisedDodgeRefuted(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {k: analyse_k(k) for k in (3, 4, 5, 6)}

    def test_every_legit_leaf_has_excess_k_minus_4(self):
        for k in (3, 4, 5, 6):
            name, game, proto, f, g = parity_gadget_family(k)
            ctx = CompCtx(game, f, g)
            self.assertEqual(name, f"XOR_2<>Parity_{k}/gadget_E[b1:{''.join(str(j) for j in range(k - 1))}]")
            for e in ctx.outer_edges():
                legit = [(m, d) for m, d, lg, _ in fiber_leaf_ledger(ctx, proto, e) if lg]
                dp = free_dodge_exists(ctx, proto, e)
                with self.subTest(k=k, edge=e):
                    if e[2] == 0:  # gadget block r = 1 is a false block on this edge
                        for m, d in legit:  # exact: pi(R) = 2^{-(d + k - 4)}
                            self.assertEqual(m, Fraction(1, 2 ** (d + k - 4)))
                            self.assertLessEqual(m, Fraction(1, 2 ** (2 * k)))  # coarse bound
                        self.assertAlmostEqual(dp["min_excess_kl_minus_length_bits"], k - 4, places=9)
                        self.assertAlmostEqual(dp["minimax_step_kl_bits"], k - 1, places=9)  # T4a
                        self.assertFalse(dp["free_dodge"])
                    else:
                        self.assertTrue(dp["free_dodge"])
                        self.assertAlmostEqual(dp["min_excess_kl_minus_length_bits"], -1.0, places=9)

    def test_no_uniform_constant(self):
        mins = [max(x["leaf_min_excess_bits"] for x in self.rows[k]["edges"]) for k in (3, 4, 5, 6)]
        self.assertEqual(mins, [-1.0, 0.0, 1.0, 2.0])
        for k, r in self.rows.items():
            with self.subTest(k=k):
                self.assertTrue(r["theorem_holds_on_every_legit_leaf"])
                self.assertTrue(r["dp_agrees"])
                self.assertEqual(r["protocol_depth"], k + 2 + 2 * math.ceil(math.log2(k)))
                self.assertTrue(r["coarse_mass_bound_holds_on_gadget_edges"])

    def test_cost_over_length_rises_toward_two(self):
        # product cost / length of legit leaves on gadget edges = (2k - 2 + d0) / (k + 2 + d0) -> 2:
        # T3's rate 2 cannot be improved to 1 + o(1) for product cost.
        lo = [min(x["legit_cost_over_length_min"] for x in self.rows[k]["edges"] if x["gadget_block_is_false_block"])
              for k in (3, 4, 5, 6)]
        self.assertEqual(lo, sorted(lo))
        self.assertLess(lo[-1], 2.0)
        self.assertGreater(lo[-1], 1.1)


# ---------------------------------------------------------------------------
# T7a  pigeonhole budget D + log2 1/F_ab
# ---------------------------------------------------------------------------

class TestT7aPigeonholeBudget(unittest.TestCase):
    NAMES = ("Parity_3<>Parity_3/88leaf_P5xP4", "Parity_3<>Parity_3/88leaf_P4first",
             "XOR_3<>Parity_3/gadget_E[b1:01]+E[b2:01]")

    def test_budget_is_D_plus_log_inverse_F(self):
        # Some false-block leaf has pi >= F_ab 2^{-D}; the smallest positive F_ab on the killers is
        # 3/16 (double gadget, i = 1), so the pigeonhole budget is D + log2(16/3) = D + 2.415, NOT D + 2.
        posF = []
        cheapest = {}
        for name in self.NAMES:
            _, game, proto, f, g = _instance(name)
            ctx = CompCtx(game, f, g)
            D = proto.depth()
            for e in ctx.outer_edges():
                leaves = fiber_leaf_ledger(ctx, proto, e)
                F = sum((m for m, _, lg, _ in leaves if not lg), Fraction(0))
                if F == 0:
                    continue
                posF.append(F)
                mf = max(m for m, _, lg, _ in leaves if not lg)
                with self.subTest(name=name, edge=e):
                    self.assertGreaterEqual(mf, F / 2 ** D)  # pigeonhole
                    self.assertLessEqual(math.log2(1 / mf), D + math.log2(1 / F) + TOL)
                cheapest.setdefault(name, set()).add(math.log2(mf.denominator / mf.numerator))
        self.assertEqual(min(posF), Fraction(3, 16))
        self.assertAlmostEqual(math.log2(16 / 3), 2.415037, places=6)
        self.assertGreater(math.log2(16 / 3), 2.0)
        self.assertEqual(cheapest["Parity_3<>Parity_3/88leaf_P5xP4"], {4.0, 6.0})
        self.assertEqual(cheapest["XOR_3<>Parity_3/gadget_E[b1:01]+E[b2:01]"], {3.0, 7.0})


# ---------------------------------------------------------------------------
# E2  xor_flat mechanism and suite regressions
# ---------------------------------------------------------------------------

class TestE2SuiteRegression(unittest.TestCase):
    def test_xor_flat_creates_false_blocks_canonical_does_not(self):
        for gname in ("IP_4", "Res1_4", "Res2_5", "IP_6"):
            fr = {}
            for fam in ("canonical", "xor_flat"):
                _, game, proto, f, g = _instance(f"XOR_2<>{gname}/{fam}")
                fr[fam] = false_block_profile(CompCtx(game, f, g), proto)["all_pairs_false_block_fraction"]
            with self.subTest(g=gname):
                self.assertEqual(fr["canonical"], 0.0)
                self.assertGreater(fr["xor_flat"], 0.25)

    def test_fresh_analysis_matches_stored_json(self):
        # regression only: stored artefact == live recomputation
        stored = {r["instance"]: r for r in _load("pb_suite.json")["reports"]}
        for name, game, proto, f, g in killer_instances():
            fresh = analyze_instance(name, game, proto, f, g, heavy_checks=False)
            with self.subTest(name=name):
                self.assertEqual(fresh["false_block_profile"], stored[name]["false_block_profile"])
                self.assertEqual(fresh["walk_summary"], stored[name]["walk_summary"])

    def test_suite_wide_invariants_live(self):
        # T1, T2 (with T2b substituted), T3 on all 24 instances, recomputed live.
        for name, game, proto, f, g in _suite():
            ctx = CompCtx(game, f, g)
            with self.subTest(name=name):
                self.assertTrue(literal_cover_check(ctx)["B1_holds"])
                for e in ctx.outer_edges()[:64]:
                    w = walk(ctx, proto, e, "coupled")
                    self.assertTrue(w["legit_leaf"])
                    self.assertTrue(w["rate2_ok"])
                if game.num_a <= 512:
                    rep = ledger_and_rigidity(ctx, proto)
                    self.assertTrue(rep["ledger_exact"])
                    self.assertEqual(rep["T2b_coupled_mass_violations"], 0)
                    self.assertEqual(rep["cs_exchange_violations"], 0)
                    self.assertEqual(rep["rigidity_iff_violations"], 0)
                    self.assertEqual(rep["rigidity_mass_bound_violations"], 0)


# ---------------------------------------------------------------------------
# T5  slice-Khrapchenko potential Gamma; E3 trajectory deficit c0
# ---------------------------------------------------------------------------

class TestT5SliceGamma(unittest.TestCase):
    FAST = ("XOR_2<>MAJ_3/canonical", "XOR_2<>MAJ_3/P3_Meq_root", "XOR_2<>NAE_3/canonical",
            "Parity_3<>Parity_3/88leaf_P5xP4", "Parity_3<>Parity_3/canonical_100leaf",
            "XOR_2<>XOR_2/gadget_E[b1:0]", "XOR_2<>MAJ_3/gadget_E[b1:01]")

    def test_root_gamma_equals_inner_depth_plus_log_khrapchenko(self):
        for name in self.FAST:
            _, game, proto, f, g = _instance(name)
            ctx = CompCtx(game, f, g)
            gr = gamma_of_rect(ctx, InnerDepth(g), game.full_a_mask, game.full_b_mask)
            with self.subTest(name=name):
                self.assertAlmostEqual(gr, _kw_depth(g) + math.log2(_khrap(f)), places=9)

    def test_leaf_bound_and_three_bit_child_loss(self):
        for name in self.FAST:
            _, game, proto, f, g = _instance(name)
            r = _gamma(name)
            with self.subTest(name=name):
                self.assertTrue(r["leaf_gamma_le_0"])
                self.assertTrue(r["child_loss_le_3"])
                self.assertGreaterEqual(proto.depth(), r["gamma_root"] / 3 - TOL)  # T5 corollary
                self.assertGreaterEqual(proto.depth(), r["certified_depth_lb"])

    def test_trajectory_deficit_values(self):
        want = {"Parity_3<>Parity_3/88leaf_P5xP4": math.log2(9 / 4), "XOR_2<>MAJ_3/P3_Meq_root": 1.0,
                "Parity_3<>Parity_3/canonical_100leaf": 0.0, "XOR_2<>MAJ_3/canonical": 0.0,
                "XOR_2<>MAJ_3/gadget_E[b1:01]": math.log2(16 / 9)}
        for name, c0 in want.items():
            with self.subTest(name=name):
                self.assertAlmostEqual(_gamma(name)["min_c0_over_paths"], c0, places=6)

    def test_gamma_rows_recomputed_live(self):
        # E3 on all 19 instances with k <= 4 (the `slice_khrapchenko.py` selection), recomputed live
        # (~50 s); the stored JSON is then compared against the live rows as a regression.
        names = [inst[0] for inst in full_suite(include_large=False) if inst[4].n <= 4]
        self.assertEqual(len(names), 19)
        live = [_gamma(n) for n in names]
        self.assertTrue(all(r["leaf_gamma_le_0"] and r["child_loss_le_3"] for r in live))
        self.assertAlmostEqual(max(r["min_c0_over_paths"] for r in live), math.log2(9 / 4), places=6)
        self.assertAlmostEqual(max(r["worst_best_child_loss"] for r in live), 1 + math.log2(9 / 4), places=6)
        self.assertEqual(sum(1 for r in live if r["min_c0_over_paths"] == 0.0), 15)
        stored = {r["instance"]: r for r in _load("slice_khrapchenko.json")["rows"]}
        for r in live:
            with self.subTest(name=r["instance"]):
                self.assertEqual({k: v for k, v in stored[r["instance"]].items() if k != "elapsed_sec"}, r)


# ---------------------------------------------------------------------------
# T6  sandwich and parity regime;  E4 witness search
# ---------------------------------------------------------------------------

class TestT6Sandwich(unittest.TestCase):
    def test_parity_closed_form_and_nine_eighths(self):
        U = parity_upper_recursive(256)
        for n in range(1, 257):
            self.assertEqual(U[n], parity_upper_closed(n))
            self.assertLess(Fraction(U[n], n * n), Fraction(9, 8))
        # analytic maximum of (1+3x)/(1+x)^2 on [0,1] is 9/8 at x = 1/3 (never attained by integers)
        self.assertEqual((1 + 3 * Fraction(1, 3)) / (1 + Fraction(1, 3)) ** 2, Fraction(9, 8))

    def test_parity_ratio_maximum_live(self):
        U = parity_upper_recursive(256)
        ratio, arg = max((Fraction(U[n], n * n), n) for n in range(1, 257))
        self.assertEqual(arg, 171)
        self.assertAlmostEqual(float(ratio), 1.1249957, places=7)
        self.assertLess(Fraction(parity_upper_closed(683), 683 * 683), Fraction(9, 8))
        self.assertAlmostEqual(2 * math.log2(9 / 8), 0.33985, places=5)

    def test_nae3_exact_adversary_certificates(self):
        # E5: Adv(NAE_3)^2 = 9/2 exactly (primal matrix and dual weight scheme both evaluate to 9/2),
        # so gamma2(NAE_3) = log2(6 / 4.5) = log2(4/3) = 0.415, not the 1.0 that the Hamming-1
        # spectral LOWER bound on Adv^2 (= 3) produced.
        g = standard_functions()["NAE_3"]
        G, P = nae3_exact_certificates()
        self.assertAlmostEqual(primal_value(g, G) ** 2, 4.5, places=9)
        self.assertAlmostEqual(dual_value(g, P) ** 2, 4.5, places=9)
        for p in P.values():
            self.assertAlmostEqual(sum(p), 1.0, places=12)

    def test_gamma2_rows_live(self):
        fns = standard_functions()
        inn = inner_suite()
        stored = {r["g"]: r for r in _load("sandwich_regime.json")["gamma2_table"]}
        want = {"NAE_3": (fns["NAE_3"], 6, math.log2(4 / 3)), "MUX_3": (fns["MUX_3"], 4, 0.0),
                "MAJ_3": (fns["MAJ_3"], 5, math.log2(5 / 4))}
        for name, (g, L, gam) in want.items():
            row = gamma2_row(name, g)
            with self.subTest(g=name):
                self.assertEqual(row["L_exact"], L)
                self.assertAlmostEqual(row["gamma2_bits_upper"], gam, places=5)
                self.assertAlmostEqual(row["gamma2_bits_lower"], gam, places=5)
                self.assertGreaterEqual(row["Adv2_lower"], row["Adv2_hamming1_spectral"] - 1e-9)
                self.assertEqual(row, stored[name])  # regression: stored == live
        # MUX_3: the rounded primal reaches the 2x2 all-ones block {011,100} x {010,101}: Adv^2 = 4 = L
        lo, _ = primal_lower(fns["MUX_3"])
        self.assertAlmostEqual(lo * lo, 4.0, places=9)
        # Res1_4: no formula with <= 9 leaves, one with 12, and Adv^2 >= (2 + sqrt 2)^2 > 11, so L = 12
        res = gamma2_row("Res1_4", inn["Res1_4"][0])
        self.assertEqual(res["L_exact"], 12)
        self.assertGreater(res["Adv2_lower"], 11.0)
        self.assertLess(res["gamma2_bits_upper"], 0.05)
        for r in stored.values():
            with self.subTest(g=r["g"]):
                self.assertTrue(r["L_exact_certified"])
                self.assertLessEqual(r["Adv2_lower"], r["Adv2_upper"] + 1e-9)
                self.assertLessEqual(r["Adv2_upper"], r["L_exact"] + 1e-9)  # L >= Adv^2 (LLS 2006)
                self.assertGreaterEqual(r["Adv2_lower"], r["Adv2_hamming1_spectral"] - 1e-9)

    def test_killer_sandwich_numbers(self):
        self.assertAlmostEqual(math.log2(100 / 82), 0.286304, places=6)
        self.assertAlmostEqual(math.log2(20 / 16), 0.321928, places=6)


class TestE4WitnessSearch(unittest.TestCase):
    def test_bracket_decision_logic(self):
        ex = lambda d: {"status": "exact", "depth": d}  # noqa: E731
        unk = lambda d: {"status": "unknown", "decided_gt": d, "layer_size": 9999}  # noqa: E731
        self.assertEqual(bracket_decide({"std": ex(4), "strong": ex(4)}), "no_gap")
        self.assertEqual(bracket_decide({"std": ex(3), "strong": ex(4)}), "gap")
        self.assertEqual(bracket_decide({"std": unk(3), "strong": ex(4)}), "no_gap")  # 4 <= D_std <= 4
        self.assertEqual(bracket_decide({"std": unk(3), "strong": ex(5)}), "unknown")
        self.assertEqual(bracket_decide({"std": unk(4), "strong": unk(4)}), "unknown")
        self.assertEqual(bracket_decide({"std": ex(3), "strong": unk(4)}), "gap")

    def test_search_rows_redecided(self):
        # The stored rows (a 24-minute run) are re-decided here by `bracket_decide`, which uses
        # D_std <= D_strong: 21 pairs have both depths exact, 6 more are decided because the strong depth
        # is exact and equals the std closure's lower bound.  27 decided, all without a gap; 17 unknown.
        w = _load("witness_search.json")
        self.assertEqual(w["num_pairs"], 44)
        self.assertEqual(w["num_npn3_classes"], 10)
        summ = summarise(w["rows"])
        self.assertEqual(summ["num_both_exact"], 21)
        self.assertEqual(summ["num_decided_no_gap"], 27)
        self.assertEqual(summ["num_decided_gap"], 0)
        self.assertEqual(summ["num_undecided"], 17)
        self.assertEqual(len(summ["decided_by_bracket_only"]), 6)
        self.assertEqual(w.get("bracket_summary"), summ)  # regression: stored summary == recomputed

    def test_recompute_two_small_pairs(self):
        fns = standard_functions()
        for fn, gn, d in (("AND_2", "AND_2", 2), ("XOR_2", "XOR_2", 4)):
            f, g = fns[fn], fns[gn]
            std = exact_depth(make_kw_function_game(compose_functions(f, g)))
            strong = exact_depth(make_strong_composition_game(f, g))
            with self.subTest(pair=(fn, gn)):
                self.assertEqual(std, {"status": "exact", "depth": d})
                self.assertEqual(strong, {"status": "exact", "depth": d})


# ---------------------------------------------------------------------------
# Hygiene
# ---------------------------------------------------------------------------

class TestHygiene(unittest.TestCase):
    def test_zero_assert_statements(self):
        for p in sorted(_HERE.glob("*.py")):
            tree = ast.parse(p.read_text(encoding="utf-8"))
            with self.subTest(file=p.name):
                self.assertFalse(any(isinstance(n, ast.Assert) for n in ast.walk(tree)))

    def test_zero_absolute_home_paths(self):
        needle = "/" + "Users" + "/"
        files = [p for p in _HERE.rglob("*") if p.is_file() and "__pycache__" not in p.parts]
        draft = _ROOT / "drafts" / "2026-12-06-grand-unification" / "krw2-o1st-pacbayes-attack.md"
        if draft.exists():
            files.append(draft)
        for p in files:
            with self.subTest(file=p.name):
                self.assertNotIn(needle, p.read_text(encoding="utf-8", errors="replace"))


if __name__ == "__main__":
    unittest.main()
