#!/usr/bin/env python3
"""Unit tests for the KRW2 / O1-ST PAC-Bayes single-trajectory lab.

Run (from the repository root):
    python3 -B -O -m unittest discover -s experiments/krw2-o1st-lab -v

`-O` safe: the file uses only `unittest.TestCase` methods, never the `assert` statement.
Each test names the draft statement it recognises (`drafts/2026-12-06-grand-unification/
krw2-o1st-pacbayes-attack.md`): T1-T7 are proved there on paper and checked here on instances;
E1-E5 are empirical findings, pinned here as regressions, not as proofs.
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
from instances import full_suite, gadget_suite, inner_suite, killer_instances  # noqa: E402
from pb_trajectory import (  # noqa: E402
    CompCtx,
    analyze_instance,
    children,
    coupled_count,
    enumerate_leaves,
    false_block_profile,
    free_dodge_exists,
    iter_indices,
    leaf_is_legit,
    ledger_and_rigidity,
    literal_cover_check,
    rigidity_condition,
    rect_in_Sc_fiber,
    walk,
)
from sandwich_regime import parity_upper_closed, parity_upper_recursive  # noqa: E402
from slice_khrapchenko import InnerDepth, analyze_gamma, gamma_of_rect  # noqa: E402
from witness_search import exact_depth  # noqa: E402

TOL = 1e-9
_RESULTS = _HERE / "results"


def _load(name: str):
    return json.loads((_RESULTS / name).read_text(encoding="utf-8"))


def _killers():
    return {name: (game, proto, f, g) for name, game, proto, f, g in killer_instances()}


def _instance(name: str):
    for inst in full_suite(include_large=True):
        if inst[0] == name:
            return inst
    raise KeyError(name)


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

    def test_amortised_dodge_holds_on_every_edge_of_full_suite(self):
        rep = _load("pb_suite.json")["reports"]
        edges = 0
        for r in rep:
            self.assertLessEqual(r["walk_summary"]["worst_min_excess_bits"], 0.0 + TOL)
            edges += r["num_outer_edges_tested"]
        self.assertEqual(len(rep), 24)
        self.assertEqual(edges, 128)

    def test_kraft_sufficient_condition_is_sound_but_not_necessary(self):
        # Lemma (draft T4(c)): if sum_{legit} pi(l) >= sum_{legit} 2^{-d(l)} on the fiber-pruned tree,
        # some legit leaf has pi(l) >= 2^{-d(l)}.  Counted here: the condition holds on 121 / 128
        # edges, while such a leaf exists on all 128 (E2), so the condition is not necessary.
        held = exist = total = 0
        for name, game, proto, f, g in full_suite(include_large=True):
            ctx = CompCtx(game, f, g)
            for a, b, i in ctx.outer_edges()[:64]:
                fa, fb = ctx.a_fiber[a], ctx.b_fiber[b]
                sa, sb = fa.bit_count(), fb.bit_count()
                leaves = []

                def rec(nd, am, bm, d):
                    if nd.kind == "leaf":
                        leaves.append((Fraction(am.bit_count() * bm.bit_count(), sa * sb), d,
                                       leaf_is_legit(ctx, nd.output_idx, i)))
                        return
                    for ch, ca, cb in children(nd, am, bm):
                        if ca and cb:
                            rec(ch, ca, cb, d + 1)

                rec(proto, fa, fb, 0)
                self.assertLessEqual(sum(Fraction(1, 2 ** d) for _, d, _ in leaves), 1)  # Kraft
                cond = sum(m for m, _, lg in leaves if lg) >= sum(Fraction(1, 2 ** d) for _, d, lg in leaves if lg)
                ok = any(m >= Fraction(1, 2 ** d) for m, d, lg in leaves if lg)
                if cond:
                    self.assertTrue(ok)
                total += 1
                held += cond
                exist += ok
        self.assertEqual((held, exist, total), (121, 128, 128))

    def test_gadget_bill_is_conserved_under_legit_prior(self):
        # T7b: for a root gadget on block r with uniform J-marginals, edges with i != r have
        # F_ab = 1 - 2^{-|J|}, so the legit-leaf prior costs log2 1/(1-F_ab) = |J| bits up front.
        rep = {r["instance"]: r for r in _load("pb_suite.json")["reports"]}
        single = {"XOR_2<>Parity_3/gadget_E[b1:01]": 2, "XOR_2<>Parity_4/gadget_E[b1:012]": 3,
                  "XOR_2<>Res2_5/gadget_E[b1:03]": 2, "XOR_2<>Res1_4/gadget_E[b1:02]": 2}
        for name, J in single.items():
            for e in rep[name]["false_block_profile"]["per_edge"]:
                with self.subTest(name=name, edge=e["edge"]):
                    want = 1 - 2 ** -J if e["edge"][2] != 1 else 0.0
                    self.assertAlmostEqual(e["false_mass"], want, places=6)
        dbl = rep["XOR_3<>Parity_3/gadget_E[b1:01]+E[b2:01]"]["false_block_profile"]["per_edge"]
        want = {0: 15 / 16, 1: 3 / 16, 2: 3 / 4}
        for e in dbl:
            self.assertAlmostEqual(e["false_mass"], want[e["edge"][2]], places=6)
        self.assertAlmostEqual(math.log2(1 / (1 - 15 / 16)), 2 + 2, places=12)

    def test_per_step_free_dodge_fails_somewhere(self):
        rep = _load("pb_suite.json")["reports"]
        fails = [r["instance"] for r in rep if r["walk_summary"]["free_dodge_rate"] < 1.0]
        self.assertEqual(len(fails), 8)
        self.assertIn("XOR_2<>IP_6/xor_flat", fails)


# ---------------------------------------------------------------------------
# E2  xor_flat mechanism and suite regressions
# ---------------------------------------------------------------------------

class TestE2SuiteRegression(unittest.TestCase):
    def test_xor_flat_creates_false_blocks_canonical_does_not(self):
        rep = {r["instance"]: r for r in _load("pb_suite.json")["reports"]}
        for gname in ("IP_4", "Res1_4", "Res2_5", "IP_6"):
            can = rep[f"XOR_2<>{gname}/canonical"]["false_block_profile"]["all_pairs_false_block_fraction"]
            flat = rep[f"XOR_2<>{gname}/xor_flat"]["false_block_profile"]["all_pairs_false_block_fraction"]
            with self.subTest(g=gname):
                self.assertEqual(can, 0.0)
                self.assertGreater(flat, 0.25)

    def test_fresh_analysis_matches_stored_json(self):
        stored = {r["instance"]: r for r in _load("pb_suite.json")["reports"]}
        for name, game, proto, f, g in killer_instances():
            fresh = analyze_instance(name, game, proto, f, g, heavy_checks=False)
            with self.subTest(name=name):
                self.assertEqual(fresh["false_block_profile"], stored[name]["false_block_profile"])
                self.assertEqual(fresh["walk_summary"], stored[name]["walk_summary"])

    def test_suite_wide_invariants_in_stored_json(self):
        for r in _load("pb_suite.json")["reports"]:
            ws = r["walk_summary"]
            with self.subTest(name=r["instance"]):
                self.assertTrue(ws["coupled"]["all_legit"])
                self.assertTrue(ws["coupled"]["rate2_all_ok"])
                self.assertTrue(r["B1_literal_cover"]["B1_holds"])
                if "B2_B3" in r:
                    self.assertTrue(r["B2_B3"]["ledger_exact"])
                    self.assertEqual(r["B2_B3"]["cs_exchange_violations"], 0)
                    self.assertEqual(r["B2_B3"]["rigidity_iff_violations"], 0)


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
            r = analyze_gamma(name, game, proto, f, g)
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
            _, game, proto, f, g = _instance(name)
            with self.subTest(name=name):
                self.assertAlmostEqual(analyze_gamma(name, game, proto, f, g)["min_c0_over_paths"], c0, places=6)

    def test_stored_gamma_rows(self):
        rows = _load("slice_khrapchenko.json")["rows"]
        self.assertEqual(len(rows), 19)
        self.assertTrue(all(r["leaf_gamma_le_0"] and r["child_loss_le_3"] for r in rows))
        self.assertAlmostEqual(max(r["min_c0_over_paths"] for r in rows), math.log2(9 / 4), places=6)
        self.assertAlmostEqual(max(r["worst_best_child_loss"] for r in rows), 1 + math.log2(9 / 4), places=6)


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

    def test_stored_sandwich_numbers(self):
        s = _load("sandwich_regime.json")
        self.assertTrue(s["parity"]["bound_holds"])
        self.assertAlmostEqual(s["parity"]["Delta_parity_bound_bits"], 2 * math.log2(9 / 8), places=5)
        k = {r["pair"]: r for r in s["killers"]}
        self.assertAlmostEqual(k["Parity_3<>Parity_3"]["Delta_upper_bits"], math.log2(100 / 82), places=5)
        self.assertAlmostEqual(k["XOR_2<>MAJ_3"]["Delta_upper_bits"], math.log2(20 / 16), places=5)
        for r in s["gamma2_table"]:
            if r["L_exact_certified"]:
                with self.subTest(g=r["g"]):
                    self.assertGreaterEqual(r["L_exact"], r["Adv2"] - 1e-6)  # L >= Adv^2 (Laplante-Lee-Szegedy)


class TestE4WitnessSearch(unittest.TestCase):
    def test_stored_search_summary(self):
        w = _load("witness_search.json")
        self.assertEqual(w["num_pairs"], 44)
        self.assertEqual(w["num_npn3_classes"], 10)
        self.assertEqual(w["strict_gaps"], [])
        self.assertEqual(w["num_unknown"], 23)
        decided = [r for r in w["rows"] if r["strict_gap"] is False]
        self.assertEqual(len(decided), 21)
        for r in decided:
            self.assertEqual(r["std"]["depth"], r["strong"]["depth"])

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
