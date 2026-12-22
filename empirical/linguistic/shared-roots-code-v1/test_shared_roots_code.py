"""Tests on synthetic text only, plus hash checks once frozen.

    python3 -B -m unittest test_shared_roots_code
    python3 -B test_shared_roots_code.py controls   # planted truths at the real sizes, a few minutes
"""

import bisect
import hashlib
import json
import multiprocessing
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

try:
    import numpy as np

    import build_inputs as B
    import reader as R
    import run as RUN
except ImportError:  # numpy is the only package needed
    np = None


def chars(n, start=0x4E00):
    return [chr(start + i) for i in range(n)]


def segments(rng, stream, low=3, high=15):
    """Join characters into segments of low to high - 1, with breaks between."""
    out, i = [], 0
    while i < len(stream):
        j = i + int(rng.integers(low, high))
        out.append("".join(stream[i:j]))
        i = j
    return " ".join(out)


def zipf(n):
    w = 1.0 / np.arange(1, n + 1)
    return w / w.sum()


class World:
    """A text made from planted groups, or with no group structure at all."""

    def __init__(self, seed, structure=True, n_a=240, k=6, n_other=120, read=40000, held=8000):
        rng = np.random.default_rng(seed)
        self.a = chars(n_a)
        other = chars(n_other, 0x5E00)
        alphabet = self.a + other
        self.lab = np.arange(n_a) % k
        group = np.concatenate((self.lab, np.full(n_other, k)))
        weight = zipf(len(alphabet))[rng.permutation(len(alphabet))]
        mass = np.bincount(group, weights=weight)
        succ = (np.arange(k + 1) + 1) % (k + 1)

        def make(n):
            if not structure:
                return [alphabet[i] for i in rng.choice(len(alphabet), n, p=weight)]
            out, g = [], 0
            for _ in range(n):
                g = succ[g] if rng.random() < 0.8 else rng.choice(k + 1, p=mass)
                members = np.nonzero(group == g)[0]
                w = weight[members]
                out.append(alphabet[rng.choice(members, p=w / w.sum())])
            return out

        def doc(name, n):
            text = segments(rng, make(n))
            return [(name, text, text)]

        self.read = doc("read", read)
        self.held = {"H1": doc("h1", held), "H2": doc("h2", held)}
        self.k = k

    def atlas(self):
        names = {c: "g%d" % g for c, g in zip(self.a, self.lab)}
        return {"dyn": names, "fam": {c: "f%d" % (int(n[1:]) % 3) for c, n in names.items()},
                "older": {c: names[c] for c in self.a[::2]}, "naming": set(self.a[3::20]),
                "particles": set(self.a[::15])}

    def radicals(self):
        return {c: i % 5 for i, c in enumerate(self.a)}

    def setup(self):
        train, tune = B.split_blocks(B.blocks_of(self.read))
        train_text = " ".join(b[0] for b in train)
        tune_text = " ".join(b[0] for b in tune)
        texts = [train_text, tune_text] + [d[0][1] for d in self.held.values()]
        vocab = R.Vocab(self.a, texts)
        reader = R.Reader(vocab, train_text)
        tune_pos = R.Positions(vocab, [(tune_text, None)])
        held_pos = {h: R.Positions(vocab, [(d[0][1], None)]) for h, d in self.held.items()}
        return vocab, reader, tune_pos, held_pos


class RealSizeWorld:
    """Synthetic text in which 文's own labels are the exact truth, at the sizes of the real run.

    The group of the next sign depends only on the group of this one, and the sign inside a
    group only on its frequency. With rest_classes = 1 this is the very model of the reader.
    With more, the signs outside A have hidden classes of their own, which no arm can see.
    right is the share of A whose label is the true one. The labels of the others are dealt
    again among themselves. With true_classes, W is too fine: each of its groups lies inside
    one of so many classes.
    Sizes, share in A and segment lengths copy the real counts. Only the labels come from
    the project; no real text is used."""

    N_REST, SIZES = 3900, {"read": (462000, 0.373), "H1": (135000, 0.234), "H2": (118000, 0.367)}

    def __init__(self, seed, arm, strength, rest_classes=1, right=1.0, true_classes=None):
        rng = np.random.default_rng(seed)
        atlas = R.atlas_groups(B.atlas_files(), B.load_fold(), {})
        self.a = sorted(atlas["dyn"])
        self.lab, self.k = R.as_vector(self.a, atlas[arm])
        na = len(self.a)
        f_a = (1.0 / (np.arange(na) + 11.0) ** 1.1)[rng.permutation(na)]
        f_rest = 1.0 / np.arange(1, self.N_REST + 1) ** 1.05
        truth, k = self.lab.copy(), self.k
        wrong = np.random.default_rng(seed + 70).permutation(na)[:round((1 - right) * na)]
        truth[wrong] = truth[np.random.default_rng(seed + 80).permutation(wrong)]
        if true_classes:
            truth = np.random.default_rng(seed + 90).permutation(np.arange(k) % true_classes)[truth]
            k = true_classes
        n_groups = k + rest_classes
        group = np.concatenate((truth, k + np.arange(self.N_REST) % rest_classes))
        alphabet = np.array(self.a + chars(self.N_REST, 0x20000))
        tilt = np.exp(rng.normal(0, strength, (n_groups, n_groups)))
        members = [np.nonzero(group == g)[0] for g in range(n_groups)]

        def make(n, share):
            f = np.concatenate((share * f_a / f_a.sum(), (1 - share) * f_rest / f_rest.sum()))
            law = tilt * np.bincount(group, weights=f)
            rows = (np.cumsum(law, 1) / law.sum(1, keepdims=True)).tolist()
            groups, g = np.empty(n, dtype=np.int64), k
            for i, x in enumerate(rng.random(n).tolist()):
                g = groups[i] = min(bisect.bisect_right(rows[g], x), n_groups - 1)
            out = np.empty(n, dtype=np.int64)
            for g, inside in enumerate(members):
                at = np.nonzero(groups == g)[0]
                out[at] = rng.choice(inside, len(at), p=f[inside] / f[inside].sum())
            return segments(rng, alphabet[out].tolist(), 1, 9)

        self.text = {name: make(n, share) for name, (n, share) in self.SIZES.items()}

    def setup(self):
        train, tune = B.split_blocks(B.blocks_of([("read", self.text["read"], self.text["read"])]))
        train, tune = (" ".join(b[0] for b in part) for part in (train, tune))
        vocab = R.Vocab(self.a, [train, tune, self.text["H1"], self.text["H2"]])
        reader = R.Reader(vocab, train)
        tune_pos = R.Positions(vocab, [(tune, None)])
        held_pos = {h: R.Positions(vocab, [(self.text[h], None)]) for h in RUN.JUDGED_SETS}
        return vocab, reader, tune_pos, held_pos

    def savings(self, sizes):
        """S1 saving against no groups: W, and learned groups of each size, on H1 and H2."""
        vocab, reader, tune_pos, held_pos = self.setup()
        tune = R.NewPairs(reader, tune_pos)
        held = {h: R.NewPairs(reader, p) for h, p in held_pos.items()}
        none = R.s1(tune, held, None)["bits"]
        arms = {"W": (self.lab, self.k)}
        for k in sizes:
            arms[k] = (R.learn_groups(R.a_matrix(reader), reader.n1[:vocab.na], k)[0], k)
        out = {}
        for name, (lab, k) in arms.items():
            bits = R.s1(tune, held, reader.model(lab, k))["bits"]
            out[name] = [1 - bits[h] / none[h] for h in held]
        return out

    def judged(self, deals=199):
        """Outcome, chosen size, and the numbers behind them, by the code of run.py."""
        vocab, reader, tune_pos, held_pos = self.setup()
        tune = R.NewPairs(reader, tune_pos)
        learned, best, _ = R.learn_and_choose(reader, tune, RUN.PARAMS["learned_sizes"])
        s1 = RUN.s1_report(reader, tune, {h: R.NewPairs(reader, p) for h, p in held_pos.items()},
                           (self.lab, self.k), {"L": (learned[best], best)},
                           R.frequency_bins(reader.n1[:vocab.na]), 500, deals)
        none, own = (R.s2(reader, tune_pos, held_pos, *w) for w in ((None, 0), (self.lab, self.k)))
        judged = {h: RUN.judge(row, RUN.PARAMS) for h, row in s1["sets"].items()}
        return {"outcome": RUN.outcome(judged), "learned_size": best, "judged": judged,
                "net": RUN.cost_line(none, own)["H1_H2_net"],
                "rank": [row["deals"]["rank"] for row in s1["sets"].values()],
                "saving": [row["deals"]["saving_vs_median"] for row in s1["sets"].values()],
                "W_minus_L": [row["W_minus_L"]["mean"] for row in s1["sets"].values()]}


def _world(job):
    arm, rest_classes, right, strength, seed = job
    return job, RealSizeWorld(seed, arm, strength, rest_classes, right).judged()


def _fine(job):
    seed, rest_classes, strength = job
    return job, RealSizeWorld(seed, "dyn", strength, rest_classes, true_classes=30).savings(
        RUN.PARAMS["learned_sizes"])


def controls(seeds=(1, 2, 3, 4)):
    """What the outcome says when we know the truth. Prints the table of PROTOCOL.md."""
    kinds = [(arm, rest, 1.0, s) for arm in ("dyn", "fam") for rest in (1, 30) for s in (0.25, 0.5, 1.0, 2.0)]
    kinds += [(arm, 30, right, s) for arm in ("dyn", "fam") for right in (0.5, 0.0) for s in (1.0, 2.0)]
    with multiprocessing.get_context("spawn").Pool(4) as pool:
        rows = {}
        for (*kind, seed), out in pool.imap(_world, [(*kind, seed) for kind in kinds for seed in seeds]):
            print("  ", kind, "seed", seed, {k: v for k, v in out.items() if k != "judged"}, flush=True)
            rows.setdefault(tuple(kind), []).append(out)
        for (arm, rest, right, strength), outs in rows.items():
            saving = [100 * x for o in outs for x in o["saving"]]
            print("| W_%s | %d%% | %s | %.2f | %.1f to %.1f%% | %s | %d |" % (
                arm, 100 * right, "one class" if rest == 1 else "30 classes", strength, min(saving), max(saving),
                " | ".join(str(sum(o["outcome"] == name for o in outs)) for name in RUN.OUTCOMES),
                sum(o["net"] > 0 for o in outs)), flush=True)
        for job, out in pool.imap(_fine, [(seed, rest, s) for rest in (1, 30) for s in (0.5, 1.0) for seed in seeds]):
            print("30 true classes (seed, classes outside A, strength)", job, "S1 saving % on H1 and H2:",
                  {name: [round(100 * x, 2) for x in row] for name, row in out.items()}, flush=True)


def small_params():
    p = json.loads(json.dumps(RUN.PARAMS))
    p.update(deals=19, side_deals=5, learned_sizes=[3, 6], a2_cuts=[2000, 5000], a3_top=10)
    return p


@unittest.skipIf(np is None, "numpy is absent")
class Laws(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.w = World(1)
        cls.vocab, cls.reader, cls.tune, cls.held = cls.w.setup()
        cls.g = cls.reader.model(cls.w.lab, cls.w.k)

    def every_c(self, p):
        """P_uni, P_group, P and the signs outside the vocabulary, after p."""
        v, r, g = self.vocab, self.reader, self.g
        c = np.arange(v.size)
        ps = np.full(v.size, p)
        outside = R.REPERTOIRE - v.size
        uni_out = outside * r.u_unseen
        grp_out = g.table[g.lab[p], g.k] * uni_out / g.ph[g.k]
        return c, ps, uni_out, grp_out

    def test_each_law_sums_to_one(self):
        r = self.reader
        for p in (0, 7, self.vocab.na - 1, self.vocab.na + 3):
            c, ps, uni_out, grp_out = self.every_c(p)
            self.assertAlmostEqual(r.u.sum() + uni_out, 1.0, places=10)
            self.assertAlmostEqual(self.g.prob(ps, c).sum() + grp_out, 1.0, places=10)
            for m in (0.0, 0.35, 1.0):
                low = m * self.g.prob(ps, c) + (1 - m) * r.u[c]
                low_out = m * grp_out + (1 - m) * uni_out
                for t in (1, 50):
                    full = (r.count(ps, c) + t * low) / (r.ncontext[p] + t)
                    out = t * low_out / (r.ncontext[p] + t)
                    self.assertAlmostEqual(full.sum() + out, 1.0, places=10)

    def test_s1_law_sums_to_one_over_its_candidates(self):
        r, na = self.reader, self.vocab.na
        mass, total = self.g.candidate_mass(), R.NewPairs(r, self.held["H1"]).open_total
        for p in (0, 5, na - 1):
            cand = np.nonzero(~r.seen[p])[0]
            ps = np.full(len(cand), p)
            self.assertAlmostEqual(self.g.prob(ps, cand).sum(), mass[p], places=10)
            for m in (0.0, 0.5, 1.0):
                law = (m * self.g.prob(ps, cand) + (1 - m) * r.u[cand]) / (
                    m * mass[p] + (1 - m) * total[p])
                self.assertAlmostEqual(law.sum(), 1.0, places=10)

    def test_s1_law_without_dropped_signs_sums_to_one(self):
        """A3: a dropped sign is no candidate either, or an arm would pay for expecting it."""
        r, na = self.reader, self.vocab.na
        drop = np.zeros(self.vocab.size, dtype=bool)
        drop[np.argsort(-r.n1)[:40]] = True
        pairs = R.NewPairs(r, self.held["H1"], drop)
        self.assertGreater(pairs.n, 0)
        self.assertFalse((drop[pairs.p] | drop[pairs.c]).any())
        mass = self.g.candidate_mass(pairs.open_u)
        for p in np.unique(pairs.p)[:5]:
            cand = np.nonzero(~r.seen[p] & ~drop[:na])[0]
            low = 0.5 * self.g.prob(np.full(len(cand), p), cand) + 0.5 * r.u[cand]
            self.assertAlmostEqual((low / (0.5 * mass[p] + 0.5 * pairs.open_total[p])).sum(), 1.0, places=10)

    def test_spread_of_a_difference(self):
        pairs = R.NewPairs(self.reader, self.held["H1"])
        out = pairs.difference((self.g, 0.6), (None, 0.0), 1)
        direct = (pairs.bits(self.g, [0.6])[0] - pairs.bits(None, [0.0])[0]) / pairs.n
        self.assertAlmostEqual(out["mean"], direct, places=9)
        self.assertTrue(out["low"] < out["mean"] < out["high"])
        same = pairs.difference((self.g, 0.6), (self.g, 0.6), 1)
        self.assertEqual((same["mean"], same["low"], same["high"]), (0.0, 0.0, 0.0))
        self.assertLessEqual(pairs.weight()["effective_pairs"], pairs.weight()["distinct_pairs"])

    def test_s1_bits_match_a_direct_count(self):
        r = self.reader
        pairs = R.NewPairs(r, self.held["H1"])
        g = self.g
        total = 0.0
        for p, c, w in zip(pairs.p, pairs.c, pairs.w):
            cand = np.nonzero(~r.seen[p])[0]
            low = 0.4 * g.prob(np.full(len(cand), p), cand) + 0.6 * r.u[cand]
            total -= w * np.log2(low[list(cand).index(c)] / low.sum())
        self.assertAlmostEqual(pairs.bits(g, [0.4])[0], total, places=6)

    def test_renaming_groups_changes_nothing(self):
        new = np.random.default_rng(3).permutation(self.w.k)
        other = self.reader.model(new[self.w.lab], self.w.k)
        tune = R.NewPairs(self.reader, self.tune)
        held = {h: R.NewPairs(self.reader, p) for h, p in self.held.items()}
        a, b = R.s1(tune, held, self.g), R.s1(tune, held, other)
        self.assertEqual(a["m"], b["m"])
        for h in held:
            self.assertAlmostEqual(a["bits"][h], b["bits"][h], places=9)
        x = R.s2(self.reader, self.tune, self.held, self.w.lab, self.w.k)
        y = R.s2(self.reader, self.tune, self.held, new[self.w.lab], self.w.k)
        self.assertEqual((x["t"], x["m"], x["table_bits"]), (y["t"], y["m"], y["table_bits"]))
        for h in self.held:
            self.assertAlmostEqual(x["text_bits"][h], y["text_bits"][h], places=6)

    def test_m_zero_makes_every_arm_equal(self):
        pairs = R.NewPairs(self.reader, self.held["H1"])
        shuffled = self.reader.model(R.deal(self.w.lab, R.frequency_bins(self.reader.n1[:self.vocab.na]), 5), 6)
        plain = pairs.bits(None, [0.0])[0]
        for g in (self.g, shuffled):
            self.assertAlmostEqual(pairs.bits(g, [0.0])[0], plain, places=9)
            self.assertAlmostEqual(
                R.total_bits(self.reader, self.held["H1"], 5, g, [0.0])[0],
                R.total_bits(self.reader, self.held["H1"], 5, None, [0.0])[0], places=6)

    def test_deals_keep_sizes_and_bins(self):
        bins = R.frequency_bins(self.reader.n1[:self.vocab.na])
        lab = R.deal(self.w.lab, bins, 11)
        self.assertTrue((lab != self.w.lab).any())
        for b in bins:
            self.assertEqual(sorted(lab[b]), sorted(self.w.lab[b]))
        self.assertTrue((lab == R.deal(self.w.lab, bins, 11)).all())


@unittest.skipIf(np is None, "numpy is absent")
class Planted(unittest.TestCase):
    def scores(self, world, deals=99, learn=True):
        vocab, reader, tune_pos, held_pos = world.setup()
        tune = R.NewPairs(reader, tune_pos)
        held = {h: R.NewPairs(reader, p) for h, p in held_pos.items()}
        bins = R.frequency_bins(reader.n1[:vocab.na])
        learned = (R.learn_groups(R.a_matrix(reader), reader.n1[:vocab.na], world.k)[0]
                   if learn else world.lab)
        return RUN.s1_report(reader, tune, held, (world.lab, world.k), {"L": (learned, world.k)}, bins, 500, deals)

    def test_planted_groups_beat_the_deals_and_learned_ones_come_close(self):
        out = self.scores(World(2))
        for name, row in out["sets"].items():
            self.assertEqual(row["deals"]["rank"], 1, name)
            self.assertGreater(row["deals"]["saving_vs_median"], 0.05)
            gain_w, gain_l = row["none"] - row["W"], row["none"] - row["L"]
            self.assertGreater(gain_l, 0.8 * gain_w)

    def test_no_structure_gives_no_win(self):
        wins = 0
        for seed in range(10, 18):
            out = self.scores(World(seed, structure=False), learn=False)
            wins += sum(row["deals"]["p"] <= 0.05 for row in out["sets"].values())
        self.assertLessEqual(wins, 3)  # 16 tries at level 0.05

    def test_no_exchange_move_is_left(self):
        world = World(4, n_a=24, k=4, n_other=8, read=2500, held=100)
        vocab, reader, _, _ = world.setup()
        matrix = R.a_matrix(reader)
        lab, sweeps = R.learn_groups(matrix, reader.n1[:vocab.na], 4)
        self.assertLess(sweeps, 30)
        best = R.mutual_information(matrix, lab, 4)
        sizes = np.bincount(lab, minlength=4)
        for w in range(vocab.na):
            if sizes[lab[w]] == 1:
                continue
            for g in range(4):
                moved = lab.copy()
                moved[w] = g
                self.assertLessEqual(R.mutual_information(matrix, moved, 4), best + 1e-9)
        again = R.learn_groups(matrix, reader.n1[:vocab.na], 4)[0]
        self.assertTrue((lab == again).all())


@unittest.skipIf(np is None, "numpy is absent")
class RealSize(unittest.TestCase):
    """What the gates do when 文's labels are the truth, at 166 and 7 groups over the real A."""

    def test_a_true_w_dyn_is_the_best_table(self):
        out = RealSizeWorld(1, "dyn", 1.0, 30).judged()
        self.assertEqual((out["outcome"], out["rank"]), ("SIGNAL, LEVEL WITH LEARNED", [1, 1]))

    def test_a_true_w_fam_is_the_best_table(self):
        self.assertEqual(RealSizeWorld(1, "fam", 1.0, 30).judged()["outcome"], "SIGNAL, LEVEL WITH LEARNED")

    def test_wrong_labels_are_not_taken_for_a_signal(self):
        out = RealSizeWorld(1, "dyn", 1.0, 30, right=0.0).judged()
        self.assertEqual(out["outcome"], "NO SIGNAL")


@unittest.skipIf(np is None, "numpy is absent")
class NoLeak(unittest.TestCase):
    def test_copied_text_is_fully_removed(self):
        world = World(5)
        copy = world.read[0][1][500:3000].strip()
        mask = B.overlap_mask(copy, B.read_windows(world.read))
        self.assertEqual(sum(mask), len(copy) - copy.count(" "))
        vocab, reader, _, _ = world.setup()
        pos = R.Positions(vocab, [(copy, mask)])
        self.assertEqual(pos.w.sum() + pos.first.sum(), 0)
        self.assertEqual(R.NewPairs(reader, pos).n, 0)

    def test_overlap_ignores_breaks_and_keeps_new_text(self):
        read = [("r", "甲乙丙丁 戊己庚辛壬癸子丑", "")]
        mask = B.overlap_mask("天地 甲乙丙丁戊己 庚辛壬癸子丑地天", B.read_windows(read))
        self.assertEqual(list(mask), [0, 0] + [1] * 12 + [0, 0])

    def test_held_out_text_changes_nothing_learned_or_tuned(self):
        world = World(6, read=24000, held=1500)
        other = World(7, read=2000, held=1500)
        foreign = "".join(chars(40, 0x6E00))
        changed = {name: [(name, d[0][1] + " " + foreign, "")] for name, d in other.held.items()}
        args = (world.read,)
        a = RUN.compute(*args, world.held, world.atlas(), world.radicals(), small_params())
        b = RUN.compute(*args, changed, world.atlas(), world.radicals(), small_params())
        self.assertEqual(a["tune_s1_positions"], b["tune_s1_positions"])
        for name, arm in a["arms"].items():
            brm = b["arms"][name]
            self.assertEqual(arm["s1"]["m"], brm["s1"]["m"])
        self.assertEqual((a["learned_size"], a["learned_on_tune"]), (b["learned_size"], b["learned_on_tune"]))
        for name, cost in a["cost"].items():
            self.assertEqual([cost[x] for x in ("t", "m", "table_bits")],
                             [b["cost"][name][x] for x in ("t", "m", "table_bits")])
        self.assertEqual(a["A8"]["s1"]["m"], b["A8"]["s1"]["m"])
        for name, arm in a["A1"].items():
            self.assertEqual((arm["m_L"], arm["m_W"]), (b["A1"][name]["m_L"], b["A1"][name]["m_W"]))
        train, tune = B.split_blocks(B.blocks_of(world.read))
        read_chars = set(world.read[0][1])
        for folded, _ in train + tune:
            self.assertLessEqual(set(folded), read_chars)

    def test_blocks_and_split(self):
        docs = [("a", "甲" * 4500, "甲" * 4500), ("b", "乙" * 16000, "乙" * 16000)]
        blocks = B.blocks_of(docs)
        self.assertEqual([len(f.replace(" ", "")) for f, _ in blocks], [2000] * 10 + [500])
        self.assertIn(" ", blocks[2][0])  # the file end is a break
        train, tune = B.split_blocks(blocks)
        self.assertEqual((len(train), len(tune)), (10, 1))
        self.assertEqual(tune[0], blocks[9])


@unittest.skipIf(np is None, "numpy is absent")
class Rules(unittest.TestCase):
    def test_cleaner_on_made_up_pages(self):
        wiki = ("{{header\n|title=[[甲|乙]]\n}}\n==卷一==\n<onlyinclude>天{{另|地|玄}}黃{{*|注，注。}}。"
                "<u>宇宙</u>[[洪|荒]]-{无}-日<ref>引文</ref>月〈小注，不取〉盈〈明彖〉\n{{PD-old}}")
        self.assertEqual(B.clean_text(wiki), "天地黃 宇宙荒无日月盈 明彖")
        page = ("菜单\n登入\n甲篇 ◄\n►  乙篇\n姊妹计划: 数据项\n第一[编辑]\n天地玄黄。\n子舆\n[编辑]\n宇宙洪荒[1]\n"
                "上一篇 全书终\n↑ 脚注\n甲篇\n◄\n↑返回顶部\n►\n乙篇\n")
        self.assertEqual(B.clean_text(page), "天地玄黄 宇宙洪荒")

    def test_cleaner_drops_editors_matter(self):
        wrapped = "天地玄黄〈此注甚长分在数行之中〉\u200b\n〈末尾〉宇宙洪荒如〈去來品〉中說"
        self.assertEqual(B.clean_text(wrapped), "天地玄黄宇宙洪荒如 去來品 中說")
        self.assertEqual(B.clean_text("允迪（由）厥德，汝一作“女”聞，舛一作「㐬」馳，又一作業。"), "允迪厥德 汝聞 舛馳 又一作業")
        for sentence in B.EDITOR_SENTENCES:
            self.assertEqual(B.clean_text("天地" + sentence + "玄黄"), "天地玄黄")
        self.assertEqual(B.clean_text("末句。\n四书\n大学 | 中庸 | 论语 | 孟子 |"), "末句")

    def test_group_choice_rule(self):
        import tempfile
        glyphs = {"glyphs": [{"char": "著", "family": "f", "senses": [{"id": "s1"}, {"id": "s2"}]},
                             {"char": "甲", "family": "g", "senses": [{"id": "s3"}]}]}
        edges = {"mappings": [
            {"sense_id": "s1", "dynamic_id": "late", "fit": "wall_marker"},
            {"sense_id": "s2", "dynamic_id": "first", "fit": "exact_primitive"},
            {"sense_id": "s2", "dynamic_id": "second", "fit": "exact_primitive"}]}
        with tempfile.TemporaryDirectory() as tmp:
            paths = []
            for name, obj in (("g.json", glyphs), ("e.json", edges)):
                paths.append(os.path.join(tmp, name))
                with open(paths[-1], "w", encoding="utf-8") as fh:
                    json.dump(obj, fh)
            fold = {ord("著"): ord("着")}
            out = R.atlas_groups(paths, fold, {})
            self.assertEqual((out["dyn"], out["sense"]), ({"着": "first"}, {"着": "s2"}))
            # two entries become one sign: the form that TRAIN writes gives the label
            glyphs["glyphs"].append({"char": "着", "family": "h", "senses": [{"id": "s4"}]})
            edges["mappings"].append({"sense_id": "s4", "dynamic_id": "third", "fit": "partial_facet"})
            for name, obj in zip(paths, (glyphs, edges)):
                with open(name, "w", encoding="utf-8") as fh:
                    json.dump(obj, fh)
            for text, label, family in (("著著着", "first", "f"), ("著着着", "third", "h")):
                out = R.atlas_groups(paths, fold, R.written_forms([("着着着", text)]))
                self.assertEqual((out["dyn"]["着"], out["fam"]["着"]), (label, family))
                self.assertEqual(out["merged"], [("著", "着")])

    def test_deals_of_a_side_line_move_only_what_stays(self):
        lab, drop = np.arange(40) % 4, np.arange(60) % 3 == 0
        bins = R.frequency_bins(np.arange(40.0))
        out = R.deal(lab, [b[~drop[b]] for b in bins], 3)
        self.assertTrue((out[drop[:40]] == lab[drop[:40]]).all())
        self.assertTrue((out != lab).any())
        self.assertEqual(sorted(out), sorted(lab))

    def test_table_bits(self):
        # 3 ways to cut four signs in two pairs, 2 size lists (3+1, 2+2)
        self.assertAlmostEqual(R.table_bits(np.array([0, 0, 1, 1]), 2), np.log2(3) + np.log2(2))
        self.assertEqual([R.partitions(7, k) for k in range(1, 8)], [1, 3, 4, 3, 2, 1, 1])

    def test_outcome_words(self):
        def one(p=0.001, saving=0.01, none=10.0, w=9.0, l=9.0):
            return RUN.judge({"deals": {"p": p, "saving_vs_median": saving}, "none": none, "W": w, "L": l}, RUN.PARAMS)
        def word(h1, h2):
            return RUN.outcome({"H1": h1, "H2": h2})
        self.assertEqual(word(one(), one()), "SIGNAL, LEVEL WITH LEARNED")
        self.assertEqual(word(one(), one(l=8.995)), "SIGNAL, LEVEL WITH LEARNED")  # inside the 0.1% tolerance
        self.assertEqual(word(one(), one(l=8.98)), "SIGNAL, BELOW LEARNED")
        self.assertEqual(word(one(saving=0.004), one()), "TRACE")
        self.assertEqual(word(one(), one(p=0.006)), "NO SIGNAL")
        self.assertEqual(word(one(none=9.0), one()), "NO SIGNAL")  # W must beat no groups

    def test_radical_of_the_commonest_train_form(self):
        forms = R.written_forms([("干干干", "乾乾干")])
        self.assertEqual(R.radical_labels(["干", "甲"], forms, {"乾": 5, "干": 51, "甲": 102}),
                         {"干": 5, "甲": 102})


@unittest.skipIf(np is None, "numpy is absent")
class Files(unittest.TestCase):
    def test_pinned_inputs(self):
        if not os.path.exists(B.INPUTS_PATH):
            self.skipTest("no INPUTS.json")
        if not B.tag_present():
            self.skipTest("tag archive/v1-final is absent (shallow clone); input hashes not checked")
        with open(B.INPUTS_PATH, encoding="utf-8") as fh:
            inputs = json.load(fh)["inputs"]
        self.assertEqual({e["role"] for e in inputs}, {"READ", "H1", "H2", "H3"})
        for e in inputs:
            self.assertEqual(hashlib.sha256(B.cat_blob(e["blob"])).hexdigest(), e["sha256"], e["path"])
        names = [e["path"].rsplit("/", 1)[1] for e in inputs if e["role"] == "READ"]
        self.assertFalse({"BS01.txt", "P07.txt", "S10.txt"} & set(names))
        bodies = [B.body_of(B.cat_blob(e["blob"]), e["path"]) for e in inputs]
        for sentence in B.EDITOR_SENTENCES:
            self.assertEqual(sum(b.count(sentence) for b in bodies), 1, sentence)

    def test_freeze_hashes_and_results(self):
        if not os.path.exists(RUN.FREEZE_PATH):
            self.skipTest("not frozen yet")
        RUN.verify_freeze()
        if os.path.exists(RUN.RESULTS_PATH):
            with open(RUN.RESULTS_PATH, encoding="utf-8") as fh:
                result = json.load(fh)
            self.assertEqual(result["freeze_spec_sha256"], RUN.sha256_file(RUN.FREEZE_PATH))
            for arm in result["arms"].values():
                judged = {h: RUN.judge(row, RUN.PARAMS) for h, row in arm["s1"]["sets"].items()}
                self.assertEqual((arm["judged"], arm["outcome"]), (judged, RUN.outcome(judged)))
            self.assertEqual(result["outcome"], max((result["arms"][w]["outcome"] for w in RUN.PRIMARY),
                                                    key=RUN.OUTCOMES.index))


if __name__ == "__main__":
    if sys.argv[1:] == ["controls"]:
        controls()
    else:
        unittest.main()
