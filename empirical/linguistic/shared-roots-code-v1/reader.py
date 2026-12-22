"""The reader, the groups and the scores of shared-roots-code-v1.

A text is a string of Han characters with a space at every break. Character
indices put the atlas set A first, so a label vector over A plus one "rest"
label describes a whole grouping.
"""

import json
import math
from collections import Counter

import numpy as np

REPERTOIRE = 30000
BETA = 50.0
M_GRID = np.arange(21) / 20.0
T_GRID = (1, 2, 5, 10, 20, 50, 100, 200, 500)
FIT_ORDER = ("exact_primitive", "partial_facet", "structural_analogy", "counter_regime", "wall_marker")
SPACE = 32
SPREAD_BLOCK = 2000


# ---------------------------------------------------------------- groups

def _load(path):
    with open(path, encoding="utf-8") as fh:
        return json.load(fh)


def written_forms(train):
    """{folded sign: Counter of its unfolded forms} over TRAIN blocks [(folded, unfolded)]."""
    forms = {}
    for folded, unfolded in train:
        for f, u in zip(folded, unfolded):
            if f != " ":
                forms.setdefault(f, Counter())[u] += 1
    return forms


def atlas_groups(files, fold, forms, without_eras=()):
    """{'dyn': {char: id}, 'fam': {char: id}, ...} over A, folded forms.

    Also 'entry' and 'sense' (which atlas entry and sense gave the label) and 'merged'.
    A sense is mapped if it has an edge, whatever its status field says. When the fold
    makes one sign of two entries, the entry whose own form TRAIN writes most often
    gives the labels (a tie keeps the first). forms: see written_forms. Senses dated to
    one of without_eras are passed over."""
    glyph_files, edge_file = files[:-1], files[-1]
    by_sense = {}
    for i, edge in enumerate(_load(edge_file)["mappings"]):
        by_sense.setdefault(edge["sense_id"], []).append((i, edge))
    dyn, fam, source, used, merged = {}, {}, {}, {}, []
    for path in glyph_files:
        for glyph in _load(path)["glyphs"]:
            found = [(FIT_ORDER.index(e["fit"]), pos, i, e["dynamic_id"], sense["id"])
                     for pos, sense in enumerate(glyph["senses"]) if sense.get("era") not in without_eras
                     for i, e in by_sense.get(sense["id"], [])]
            if not found:
                continue
            char = glyph["char"].translate(fold)
            if char in source:
                merged.append((source[char], glyph["char"]))
                written = forms.get(char, {})
                if written.get(glyph["char"], 0) <= written.get(source[char], 0):
                    continue
            source[char] = glyph["char"]
            dyn[char], used[char] = min(found)[3:]
            fam[char] = glyph["family"]
    return {"dyn": dyn, "fam": fam, "entry": source, "sense": used, "merged": merged}


def radical_labels(a_chars, forms, radicals):
    """Radical of each character's most frequent unfolded form in TRAIN."""
    out = {}
    for c in a_chars:
        row = forms.get(c)
        form = min(row, key=lambda u: (-row[u], u)) if row else c
        out[c] = radicals[form]
    return out


def as_vector(a_chars, labels):
    """Label vector 0..K-1 over A, in order of the sorted label names."""
    names = sorted(set(labels[c] for c in a_chars))
    index = {name: i for i, name in enumerate(names)}
    return np.array([index[labels[c]] for c in a_chars], dtype=np.int64), len(names)


# ---------------------------------------------------------------- texts

class Vocab:
    def __init__(self, a_chars, texts):
        others = set()
        for t in texts:
            others.update(t)
        others.difference_update(a_chars)
        others.discard(" ")
        self.na = len(a_chars)
        ordered = list(a_chars) + sorted(others)
        self.size = len(ordered)
        self.sorted_codes = np.array(sorted(ord(c) for c in ordered), dtype=np.int64)
        index = {c: i for i, c in enumerate(ordered)}
        self.index_of_sorted = np.array([index[chr(o)] for o in self.sorted_codes], dtype=np.int64)

    def encode(self, text):
        """(pair p, pair c, first chars, pair-c position, first position).

        Positions count Han characters only, to line up with overlap masks."""
        codes = np.frombuffer(text.encode("utf-32-le"), dtype=np.uint32).astype(np.int64)
        is_char = codes != SPACE
        ids = np.full(len(codes), -1, dtype=np.int64)
        ids[is_char] = self.index_of_sorted[np.searchsorted(self.sorted_codes, codes[is_char])]
        position = np.cumsum(is_char) - 1
        prev = np.concatenate(([-1], ids[:-1]))
        pair = is_char & (prev >= 0)
        first = is_char & (prev < 0)
        return prev[pair], ids[pair], ids[first], position[pair], position[first]


class Positions:
    """Scored positions of one set, gathered by (p, c)."""

    def __init__(self, vocab, docs):
        """docs: [(text, mask or None)]; mask flags removed Han characters."""
        keys, firsts = [np.empty(0, np.int64)], [np.empty(0, np.int64)]
        blocks, start = [np.empty(0, np.int64)], 0
        for text, mask in docs:
            p, c, f, at, fat = vocab.encode(text)
            length = len(text) - text.count(" ")
            if mask is not None:
                keep = np.frombuffer(bytes(mask), dtype=np.uint8) == 0
                p, c, f, at = p[keep[at]], c[keep[at]], f[keep[fat]], at[keep[at]]
            keys.append(p * vocab.size + c)
            firsts.append(f)
            blocks.append((start + at) // SPREAD_BLOCK)
            start += length
        # in text order: the pair key and the 2,000-character block of each position
        self.key, self.block = np.concatenate(keys), np.concatenate(blocks)
        key, w = np.unique(self.key, return_counts=True)
        self.p, self.c = key // vocab.size, key % vocab.size
        self.w = w.astype(float)
        self.first = np.bincount(np.concatenate(firsts), minlength=vocab.size).astype(float)


# ---------------------------------------------------------------- reader

class Reader:
    def __init__(self, vocab, train_text):
        self.vocab = vocab
        p, c, f, _, _ = vocab.encode(train_text)
        n1 = np.bincount(np.concatenate((c, f)), minlength=vocab.size).astype(float)
        self.n1 = n1
        total, types = n1.sum(), float((n1 > 0).sum())
        self.u_unseen = types / REPERTOIRE / (total + types)
        self.u = (n1 + types / REPERTOIRE) / (total + types)
        key, count = np.unique(p * vocab.size + c, return_counts=True)
        self.bkey, self.bn = key, count.astype(float)
        self.bp, self.bc = key // vocab.size, key % vocab.size
        self.ncontext = np.bincount(p, minlength=vocab.size).astype(float)
        na = vocab.na
        seen = np.zeros((na, na), dtype=bool)
        inside = (self.bp < na) & (self.bc < na)
        seen[self.bp[inside], self.bc[inside]] = True
        self.seen = seen
        self.unseen_p, self.unseen_c = np.nonzero(~seen)
        self.unseen_u = self.u[self.unseen_c]

    def count(self, p, c):
        key = p * self.vocab.size + c
        if not len(self.bkey):
            return np.zeros(len(key))
        i = np.minimum(np.searchsorted(self.bkey, key), len(self.bkey) - 1)
        return np.where(self.bkey[i] == key, self.bn[i], 0.0)

    def model(self, lab, k):
        return Grouping(self, lab, k)


class Grouping:
    """One grouping of A (labels 0..k-1), with every other sign in group k."""

    def __init__(self, reader, lab, k):
        self.reader, self.k = reader, k
        size, na = reader.vocab.size, reader.vocab.na
        self.lab = np.full(size, k, dtype=np.int64)
        self.lab[:na] = lab
        ph = np.bincount(lab, weights=reader.u[:na], minlength=k + 1)
        ph[k] = 1.0 - ph[:k].sum()
        counts = np.bincount(self.lab[reader.bp] * (k + 1) + self.lab[reader.bc],
                             weights=reader.bn, minlength=(k + 1) ** 2).reshape(k + 1, k + 1)
        self.ph = ph
        self.table = (counts + BETA * ph) / (counts.sum(1, keepdims=True) + BETA)

    def prob(self, p, c):
        """P_group(c|p)."""
        hc = self.lab[c]
        return self.table[self.lab[p], hc] * self.reader.u[c] / self.ph[hc]

    def candidate_mass(self, open_u=None):
        """For each p in A: the sum of P_group(c'|p) over c' in A not seen after p.

        open_u: P_uni over reader.unseen_c, zero where c' is no candidate (default: all are)."""
        r, k = self.reader, self.k
        na = r.vocab.na
        by_group = np.bincount(r.unseen_p * (k + 1) + self.lab[r.unseen_c],
                               weights=r.unseen_u if open_u is None else open_u,
                               minlength=na * (k + 1)).reshape(na, k + 1)
        ratio = self.table[self.lab[:na]] / np.where(self.ph > 0, self.ph, 1.0)
        return (by_group * ratio).sum(1)


# ---------------------------------------------------------------- scores

class NewPairs:
    """S1: positions with p and c in A and the pair not seen in TRAIN.

    drop: flags over the vocabulary. A dropped sign is no context, no outcome and no
    candidate, so the law still sums to one over what can be scored."""

    def __init__(self, reader, pos, drop=None):
        na, size = reader.vocab.na, reader.vocab.size
        keep = (pos.p < na) & (pos.c < na)
        if drop is not None:
            keep &= ~(drop[pos.p] | drop[pos.c])
        keep[keep] = ~reader.seen[pos.p[keep], pos.c[keep]]
        self.reader = reader
        self.p, self.c, self.w = pos.p[keep], pos.c[keep], pos.w[keep]
        self.n = int(self.w.sum())
        self.open_u = reader.unseen_u
        if drop is not None:
            self.open_u = np.where(drop[reader.unseen_c], 0.0, reader.unseen_u)
        self.open_total = np.bincount(reader.unseen_p, weights=self.open_u, minlength=na)
        # each scored position in text order: its row in p, c, w and its block
        rows = self.p * size + self.c
        inside = np.isin(pos.key, rows)
        self.row, self.block = np.searchsorted(rows, pos.key[inside]), pos.block[inside]

    def weight(self):
        """Distinct pairs, and how many equally common pairs the mean weighs like."""
        return {"distinct_pairs": len(self.w),
                "effective_pairs": float(self.n ** 2 / (self.w ** 2).sum()) if self.n else 0.0}

    def parts(self, grouping):
        """(numerator, denominator) of the group law at each position."""
        return grouping.prob(self.p, self.c), grouping.candidate_mass(self.open_u)[self.p]

    def each(self, grouping, ms):
        """S1 bits of each distinct pair (columns) for each m (rows)."""
        uc, ud = self.reader.u[self.c], self.open_total[self.p]
        g, gd = self.parts(grouping) if grouping is not None else (uc, ud)
        m = np.asarray(ms)[:, None]
        return -np.log2((m * g + (1 - m) * uc) / (m * gd + (1 - m) * ud))

    def bits(self, grouping, ms=M_GRID):
        """Total S1 bits for each m."""
        return self.each(grouping, ms) @ self.w

    def difference(self, one, other, seed, draws=2000):
        """Mean bits of `one` minus `other`, each (grouping, m), with a 95% block bootstrap.

        The held-out text is cut into blocks of 2,000 characters, and whole blocks are drawn
        again with replacement. Reported only; no gate reads it."""
        if not self.n:
            return None
        gap = (self.each(one[0], [one[1]]) - self.each(other[0], [other[1]]))[0][self.row]
        _, block = np.unique(self.block, return_inverse=True)
        total, count = np.bincount(block, weights=gap), np.bincount(block)
        rng = np.random.Generator(np.random.PCG64(seed))
        pick = rng.integers(0, len(count), (draws, len(count)))
        means = total[pick].sum(1) / count[pick].sum(1)
        low, high = np.quantile(means, [0.025, 0.975])
        return {"mean": float(gap.mean()), "low": float(low), "high": float(high)}


def s1(tune, held, grouping):
    """m on TUNE, then bits per position in each held-out set. grouping None is m = 0."""
    if grouping is None:
        m = 0.0
    else:
        m = float(M_GRID[int(np.argmin(tune.bits(grouping)))])
    out = {"m": m, "bits": {}}
    for name, h in held.items():
        total = h.bits(grouping if m else None, [m])[0]
        out["bits"][name] = float(total / h.n) if h.n else None
    return out


def total_bits(reader, pos, t, grouping, ms):
    """Total bits of all positions under P(c|p), for each m."""
    u = reader.u
    uc = u[pos.c]
    g = grouping.prob(pos.p, pos.c) if grouping is not None else uc
    npc, np_ = reader.count(pos.p, pos.c), reader.ncontext[pos.p]
    first = -float(np.log2(u[pos.first > 0]) @ pos.first[pos.first > 0])
    m = np.asarray(ms)[:, None]
    return first - np.log2((npc + t * (m * g + (1 - m) * uc)) / (np_ + t)) @ pos.w


def log2_choose(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def partitions(n, k):
    """The number of ways to write n as a sum of k positive parts, order ignored."""
    row = [1] + [0] * (n - k)  # parts of size at most k, after taking 1 from each of the k
    for part in range(1, k + 1):
        for i in range(part, n - k + 1):
            row[i] += row[i - part]
    return row[n - k]


def table_bits(lab, k):
    """What the split of A costs: log2 of the number of ways to cut A into groups of these
    sizes, plus log2 of the number of size lists. Groups have no names here, as the reader
    uses none."""
    sizes = np.bincount(lab, minlength=k)
    sizes = sizes[sizes > 0].tolist()
    ln = math.lgamma(len(lab) + 1) - sum(math.lgamma(s + 1) for s in sizes)
    ln -= sum(math.lgamma(same + 1) for same in Counter(sizes).values())
    return ln / math.log(2) + math.log2(partitions(len(lab), len(sizes)))


def s2(reader, tune_pos, held_pos, lab, k):
    """Text bits with t and m chosen together on TUNE, and the table (none when m = 0).

    lab None is a reader with no groups."""
    grouping = None if lab is None else reader.model(lab, k)
    ms = [0.0] if grouping is None else M_GRID
    grid = np.array([total_bits(reader, tune_pos, t, grouping, ms) for t in T_GRID])
    at_t, at_m = np.unravel_index(int(np.argmin(grid)), grid.shape)
    t, m = T_GRID[at_t], float(ms[at_m])
    return {"t": t, "m": m, "table_bits": table_bits(lab, k) if m else 0.0,
            "text_bits": {name: float(total_bits(reader, pos, t, grouping if m else None, [m])[0])
                          for name, pos in held_pos.items()}}


# ---------------------------------------------------------------- deals

def frequency_bins(n_train, n_bins=10):
    """A sorted by TRAIN count (ties by index), cut into ten equal bins."""
    order = np.lexsort((np.arange(len(n_train)), n_train))
    return np.array_split(order, n_bins)


def deal(lab, bins, seed):
    rng = np.random.Generator(np.random.PCG64(seed))
    out = lab.copy()
    for b in bins:
        out[b] = lab[rng.permutation(b)]
    return out


# ---------------------------------------------------------------- learned groups

def a_matrix(reader):
    """TRAIN adjacent pairs over A, with every other sign as one last node."""
    na = reader.vocab.na
    p, c = np.minimum(reader.bp, na), np.minimum(reader.bc, na)
    return np.bincount(p * (na + 1) + c, weights=reader.bn,
                       minlength=(na + 1) ** 2).reshape(na + 1, na + 1)


def _xlogx(x):
    return x * np.log(np.where(x > 0, x, 1.0))


def mutual_information(matrix, lab, k):
    """Average mutual information of adjacent groups, in bits."""
    full = np.append(lab, k)
    g = np.zeros((k + 1, k + 1))
    np.add.at(g, (full[:, None], full[None, :]), matrix)
    n = g.sum()
    return float((_xlogx(g).sum() - _xlogx(g.sum(0)).sum() - _xlogx(g.sum(1)).sum() + _xlogx(n))
                 / (n * math.log(2)))


def learn_groups(matrix, n_train, k, sweeps=30):
    """Brown-style exchange. Deterministic. Returns (labels over A, sweeps used)."""
    na = matrix.shape[0] - 1
    order = np.lexsort((np.arange(na), -n_train))
    lab = np.empty(na + 1, dtype=np.int64)
    lab[order] = np.arange(na) % k
    lab[na] = k
    groups = np.zeros((k + 1, k + 1))
    np.add.at(groups, (lab[:, None], lab[None, :]), matrix)
    left, right = groups.sum(1), groups.sum(0)
    size = np.bincount(lab[:na], minlength=k)
    out_sum, in_sum = matrix.sum(1), matrix.sum(0)
    used = 0
    for _ in range(sweeps):
        used += 1
        moved = 0
        for w in order:
            a = lab[w]
            if size[a] == 1:
                continue  # the number of groups stays fixed
            s = matrix[w, w]
            row, col = matrix[w].copy(), matrix[:, w].copy()
            row[w] = col[w] = 0.0
            r = np.bincount(lab, weights=row, minlength=k + 1)
            l = np.bincount(lab, weights=col, minlength=k + 1)
            o, i = out_sum[w], in_sum[w]
            groups[a, :] -= r
            groups[:, a] -= l
            groups[a, a] -= s
            left[a] -= o
            right[a] -= i
            h, g = np.nonzero(r)[0], np.nonzero(l)[0]
            x = groups[:k][:, h]
            gain = (_xlogx(x + r[h]) - _xlogx(x)).sum(1)
            y = groups[g][:, :k]
            gain += (_xlogx(y + l[g][:, None]) - _xlogx(y)).sum(0)
            d = groups.diagonal()[:k]
            gain += _xlogx(d + r[:k] + l[:k] + s) - _xlogx(d + r[:k]) - _xlogx(d + l[:k]) + _xlogx(d)
            gain -= _xlogx(left[:k] + o) - _xlogx(left[:k])
            gain -= _xlogx(right[:k] + i) - _xlogx(right[:k])
            b = int(np.argmax(gain))
            if not gain[b] > gain[a] + 1e-7:
                b = a
            else:
                moved += 1
            groups[b, :] += r
            groups[:, b] += l
            groups[b, b] += s
            left[b] += o
            right[b] += i
            size[a] -= 1
            size[b] += 1
            lab[w] = b
        if not moved:
            break
    return lab[:na].copy(), used


def learn_and_choose(reader, tune, sizes):
    """Learned groups of each size, and the size whose S1 on TUNE is best (a tie: the fewest groups)."""
    matrix, n_train = a_matrix(reader), reader.n1[:reader.vocab.na]
    learned, on_tune = {}, {}
    for k in sorted(sizes):
        learned[k] = learn_groups(matrix, n_train, k)[0]
        on_tune[k] = float(tune.bits(reader.model(learned[k], k)).min() / tune.n)
    best = min(sorted(sizes), key=lambda k: on_tune[k])
    return learned, best, on_tune


# ---------------------------------------------------------------- A1

MIX = [(i / 10.0, j / 10.0) for i in range(11) for j in range(11 - i)]


def s1_two(tune, held, first, second):
    """S1 with P_low = m1*P_first + m2*P_second + (1-m1-m2)*P_uni, (m1, m2) on TUNE."""
    def laws(pairs):
        u, ud = pairs.reader.u[pairs.c], pairs.open_total[pairs.p]
        return (u, ud) + pairs.parts(first) + pairs.parts(second)

    def total(law, pairs, m1, m2):
        u, ud, g1, d1, g2, d2 = law
        m3 = 1.0 - m1 - m2
        return float(-(np.log2((m1 * g1 + m2 * g2 + m3 * u) / (m1 * d1 + m2 * d2 + m3 * ud)) @ pairs.w))

    law = laws(tune)
    best = min(MIX, key=lambda m: total(law, tune, *m))
    out = {"m1": best[0], "m2": best[1], "bits": {}}
    for name, h in held.items():
        out["bits"][name] = total(laws(h), h, *best) / h.n if h.n else None
    return out
