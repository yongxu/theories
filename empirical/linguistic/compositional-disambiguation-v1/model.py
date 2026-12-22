"""Exact-Fraction bilateral disambiguation models, MI clustering, and ListenerLoss audit.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(zero bare ``assert`` statements). Every primary probability, Brier score,
accuracy, and ListenerLoss 3-part decomposition uses exact ``int`` / ``Fraction``
arithmetic with zero floating-point rounding.
"""
from __future__ import annotations

import math
import random
from collections import Counter, defaultdict
from fractions import Fraction
from typing import Any, Callable, Iterable

Q_DENOM = 10000
SINGLE_KEY_ALPHAS: tuple[str | int, ...] = ("prior", 1, 2, 5, 10, 20, 50, 100)
BILAT_ALPHA1: tuple[str | int, ...] = ("prior", 2, 5, 10, 20, 50)
BILAT_ALPHA2: tuple[str | int, ...] = ("none", 2, 10, 50)
DEALS_COUNT = 999
DEALS_SEED_BASE = 20261222
STRATA_BINS = 10

Instance = tuple[tuple[str, str], int, str, str]  # (pair_key, z in {0,1}, l, r)


def quantize_ratio_int(num: int, den: int, q_denom: int = Q_DENOM) -> int:
    """Exact round-half-to-even of (num / den) * q_denom, clamped to [1, q_denom - 1].

    Bit-for-bit identical to clamping ``round(Fraction(num, den) * q_denom)``.
    """
    if den <= 0:
        raise ValueError(f"Denominator must be positive, got {den}")
    scaled = num * q_denom
    q, r = divmod(scaled, den)
    twice_r = 2 * r
    if twice_r > den or (twice_r == den and (q & 1)):
        q += 1
    if q < 1:
        return 1
    if q >= q_denom:
        return q_denom - 1
    return q


def quantize_fraction(val: Fraction, q_denom: int = Q_DENOM) -> int:
    return quantize_ratio_int(val.numerator, val.denominator, q_denom)


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def frac_dict(f: Fraction) -> dict[str, Any]:
    return {
        "num": f.numerator,
        "den": f.denominator,
        "exact": frac_str(f),
        "approx": round(float(f), 8),
    }


def slice_instances(
    insts: list[Instance],
    slice_name: str,
    train_seen_frames: frozenset[tuple[tuple[str, str], str, str]],
    a_slot: set[str],
    particles: frozenset[str],
) -> list[Instance]:
    if slice_name == "ALL":
        return list(insts)
    if slice_name == "INT":
        return [x for x in insts if x[2] != "^" and x[3] != "$"]
    if slice_name == "INT_UNSEEN":
        return [
            x for x in insts
            if x[2] != "^" and x[3] != "$" and (x[0], x[2], x[3]) not in train_seen_frames
        ]
    if slice_name == "INT_BOTH_ATLAS":
        return [
            x for x in insts
            if x[2] != "^" and x[3] != "$" and x[2] in a_slot and x[3] in a_slot
        ]
    if slice_name == "INT_BOTH_ATLAS_NONPART":
        return [
            x for x in insts
            if x[2] != "^" and x[3] != "$"
            and x[2] in a_slot and x[3] in a_slot
            and x[2] not in particles and x[3] not in particles
        ]
    raise ValueError(f"Unknown slice: {slice_name}")


def make_char_mapper(label_map: dict[str, str], default_label: str = "rest") -> Callable[[str], str]:
    def mapper(ch: str) -> str:
        if ch == "^" or ch == "$":
            return ch
        return label_map.get(ch, default_label)
    return mapper


def identity_mapper(ch: str) -> str:
    return ch


def build_p_func_a(a_slot: list[str], particles: frozenset[str]) -> dict[str, str]:
    return {ch: ("particle" if ch in particles else "content") for ch in a_slot}


def build_p_func_all_mapper(particles: frozenset[str]) -> Callable[[str], str]:
    def mapper(ch: str) -> str:
        if ch == "^" or ch == "$":
            return ch
        return "particle" if ch in particles else "content"
    return mapper


def learn_distributional_groups(
    a_slot: list[str],
    train_char_counts: Counter[str],
    train_bigram_counts: Counter[tuple[str, str]],
    num_groups: int,
    max_sweeps: int = 20,
) -> dict[str, str]:
    """Unsupervised MI-exchange clustering over A_slot from TRAIN bigrams only.

    Deterministic round-robin initialization ordered by descending TRAIN frequency
    (ties broken lexicographically). 'rest' group is fixed outside A_slot.
    """
    if num_groups < 2:
        raise ValueError("num_groups must be >= 2")
    vocab = sorted(a_slot, key=lambda c: (-train_char_counts.get(c, 0), c))
    n_vocab = len(vocab)
    idx_of = {c: i for i, c in enumerate(vocab)}
    rest_g = num_groups
    total_g = num_groups + 1

    # Build sparse neighbor counts per character (both outgoing c->* and incoming *->c)
    out_edges: list[dict[int, int]] = [defaultdict(int) for _ in range(n_vocab)]
    in_edges: list[dict[int, int]] = [defaultdict(int) for _ in range(n_vocab)]
    self_loops: list[int] = [0] * n_vocab
    out_rest: list[int] = [0] * n_vocab
    in_rest: list[int] = [0] * n_vocab
    rest_rest = 0

    for (u, v), cnt in train_bigram_counts.items():
        iu = idx_of.get(u, -1)
        iv = idx_of.get(v, -1)
        if iu >= 0 and iv >= 0:
            if iu == iv:
                self_loops[iu] += cnt
            else:
                out_edges[iu][iv] += cnt
                in_edges[iv][iu] += cnt
        elif iu >= 0:
            out_rest[iu] += cnt
        elif iv >= 0:
            in_rest[iv] += cnt
        else:
            rest_rest += cnt

    # Deterministic round-robin init
    group_of = [i % num_groups for i in range(n_vocab)]
    group_size = [0] * num_groups
    for g in group_of:
        group_size[g] += 1

    # Maintain group-to-group count matrix C[g1][g2], row sums R[g1], col sums K[g2]
    C = [[0] * total_g for _ in range(total_g)]
    R = [0] * total_g
    K = [0] * total_g
    total_bigrams = 0

    for (u, v), cnt in train_bigram_counts.items():
        gu = group_of[idx_of[u]] if u in idx_of else rest_g
        gv = group_of[idx_of[v]] if v in idx_of else rest_g
        C[gu][gv] += cnt
        R[gu] += cnt
        K[gv] += cnt
        total_bigrams += cnt

    if total_bigrams == 0:
        return {c: f"L{num_groups}_{group_of[i]:02d}" for i, c in enumerate(vocab)}

    def xlogx(x: int) -> float:
        return 0.0 if x <= 0 else x * math.log(x)

    for _sweep in range(max_sweeps):
        moved = False
        for i in range(n_vocab):
            old_g = group_of[i]
            if group_size[old_g] <= 1:
                continue

            # Aggregate i's outgoing/incoming counts by current group
            out_by_g = [0] * total_g
            in_by_g = [0] * total_g
            out_by_g[rest_g] = out_rest[i]
            in_by_g[rest_g] = in_rest[i]
            for v, cnt in out_edges[i].items():
                out_by_g[group_of[v]] += cnt
            for u, cnt in in_edges[i].items():
                in_by_g[group_of[u]] += cnt
            sl = self_loops[i]
            r_i = sum(out_by_g) + sl
            k_i = sum(in_by_g) + sl
            if r_i == 0 and k_i == 0:
                continue

            # Compute exact MI delta (up to constant -N log N) for moving i: old_g -> new_g
            best_g = old_g
            best_delta = 0.0

            # Precompute current contribution of row/col old_g
            for new_g in range(num_groups):
                if new_g == old_g:
                    continue
                # Affected cells: (old_g, *), (new_g, *), (*, old_g), (*, new_g)
                # Row sums R[old_g] -= r_i, R[new_g] += r_i; Col sums K[old_g] -= k_i, K[new_g] += k_i
                delta = 0.0
                delta -= (xlogx(R[old_g] - r_i) - xlogx(R[old_g]))
                delta -= (xlogx(R[new_g] + r_i) - xlogx(R[new_g]))
                delta -= (xlogx(K[old_g] - k_i) - xlogx(K[old_g]))
                delta -= (xlogx(K[new_g] + k_i) - xlogx(K[new_g]))

                # Cells with row in {old_g, new_g} and col not in {old_g, new_g}
                for g in range(total_g):
                    if g == old_g or g == new_g:
                        continue
                    oc = out_by_g[g]
                    if oc:
                        delta += xlogx(C[old_g][g] - oc) - xlogx(C[old_g][g])
                        delta += xlogx(C[new_g][g] + oc) - xlogx(C[new_g][g])
                    ic = in_by_g[g]
                    if ic:
                        delta += xlogx(C[g][old_g] - ic) - xlogx(C[g][old_g])
                        delta += xlogx(C[g][new_g] + ic) - xlogx(C[g][new_g])

                # 2x2 corner cells: (old_g, old_g), (old_g, new_g), (new_g, old_g), (new_g, new_g)
                oo_old = C[old_g][old_g]
                on_old = C[old_g][new_g]
                no_old = C[new_g][old_g]
                nn_old = C[new_g][new_g]

                oo_new = oo_old - out_by_g[old_g] - in_by_g[old_g] - sl
                on_new = on_old - out_by_g[new_g] + in_by_g[old_g]
                no_new = no_old - in_by_g[new_g] + out_by_g[old_g]
                nn_new = nn_old + out_by_g[new_g] + in_by_g[new_g] + sl

                delta += (xlogx(oo_new) - xlogx(oo_old))
                delta += (xlogx(on_new) - xlogx(on_old))
                delta += (xlogx(no_new) - xlogx(no_old))
                delta += (xlogx(nn_new) - xlogx(nn_old))

                if delta > best_delta + 1e-12:
                    best_delta = delta
                    best_g = new_g

            if best_g != old_g:
                # Commit move old_g -> best_g
                group_of[i] = best_g
                group_size[old_g] -= 1
                group_size[best_g] += 1
                R[old_g] -= r_i
                R[best_g] += r_i
                K[old_g] -= k_i
                K[best_g] += k_i
                for g in range(total_g):
                    if g == old_g or g == best_g:
                        continue
                    oc = out_by_g[g]
                    if oc:
                        C[old_g][g] -= oc
                        C[best_g][g] += oc
                    ic = in_by_g[g]
                    if ic:
                        C[g][old_g] -= ic
                        C[g][best_g] += ic
                C[old_g][old_g] -= (out_by_g[old_g] + in_by_g[old_g] + sl)
                C[old_g][best_g] += (in_by_g[old_g] - out_by_g[best_g])
                C[best_g][old_g] += (out_by_g[old_g] - in_by_g[best_g])
                C[best_g][best_g] += (out_by_g[best_g] + in_by_g[best_g] + sl)
                moved = True
        if not moved:
            break

    return {c: f"L{num_groups}_{group_of[i]:02d}" for i, c in enumerate(vocab)}


def make_frequency_bins(
    a_slot: list[str],
    train_char_counts: Counter[str],
    n_bins: int = STRATA_BINS,
) -> list[list[str]]:
    ordered = sorted(a_slot, key=lambda c: (-train_char_counts.get(c, 0), c))
    n = len(ordered)
    bins: list[list[str]] = []
    for b in range(n_bins):
        lo = (b * n) // n_bins
        hi = ((b + 1) * n) // n_bins
        bins.append(ordered[lo:hi])
    return bins


def random_deal_labels(
    base_map: dict[str, str],
    freq_bins: list[list[str]],
    seed: int,
) -> dict[str, str]:
    rng = random.Random(seed)
    out: dict[str, str] = {}
    for b in freq_bins:
        labs = [base_map[c] for c in b]
        rng.shuffle(labs)
        for c, lab in zip(b, labs):
            out[c] = lab
    return out


class PairPrior:
    """Exact Laplace-smoothed rational pair prior from TRAIN."""

    def __init__(self, train_insts: list[Instance]) -> None:
        self.counts: dict[tuple[str, str], list[int]] = {}
        for pk, z, _, _ in train_insts:
            entry = self.counts.get(pk)
            if entry is None:
                entry = [0, 0]
                self.counts[pk] = entry
            entry[0] += 1
            entry[1] += z
        self.p0_num: dict[tuple[str, str], int] = {}
        self.p0_den: dict[tuple[str, str], int] = {}
        self.p0_q: dict[tuple[str, str], int] = {}
        for pk, (tot, ones) in self.counts.items():
            num = ones + 1
            den = tot + 2
            self.p0_num[pk] = num
            self.p0_den[pk] = den
            self.p0_q[pk] = quantize_ratio_int(num, den)


def score_predictions(
    insts: list[Instance],
    preds_m: list[int],
    q_denom: int = Q_DENOM,
) -> dict[str, Any]:
    """Compute exact Fraction Brier loss, exact Fraction Accuracy, and float log2 bits."""
    n = len(insts)
    if n == 0:
        raise ValueError("Cannot score empty instance list")
    if len(preds_m) != n:
        raise ValueError("Prediction count mismatch")
    half = q_denom // 2
    sum_sq = 0
    correct = 0
    bits_sum = 0.0
    for (_, z, _, _), m in zip(insts, preds_m):
        if z == 1:
            diff = q_denom - m
            sum_sq += diff * diff
            if m >= half:
                correct += 1
            bits_sum -= math.log2(m / q_denom)
        else:
            sum_sq += m * m
            if m < half:
                correct += 1
            bits_sum -= math.log2((q_denom - m) / q_denom)
    brier = Fraction(sum_sq, n * q_denom * q_denom)
    acc = Fraction(correct, n)
    return {
        "n": n,
        "brier": brier,
        "acc": acc,
        "bits": bits_sum / n,
    }


def _single_key_stats(
    train_insts: list[Instance],
    key_fn: Callable[[Instance], Any],
) -> dict[tuple[tuple[str, str], Any], tuple[int, int]]:
    totals: dict[tuple[tuple[str, str], Any], list[int]] = {}
    for inst in train_insts:
        k = (inst[0], key_fn(inst))
        e = totals.get(k)
        if e is None:
            e = [0, 0]
            totals[k] = e
        e[0] += 1
        e[1] += inst[1]
    return {k: (v[0], v[1]) for k, v in totals.items()}


def predict_single_key(
    insts: list[Instance],
    prior: PairPrior,
    stats: dict[tuple[tuple[str, str], Any], tuple[int, int]],
    key_fn: Callable[[Instance], Any],
    alpha: str | int,
) -> list[int]:
    if alpha == "prior":
        return [prior.p0_q[inst[0]] for inst in insts]
    a = int(alpha)
    out: list[int] = []
    for inst in insts:
        pk = inst[0]
        tot, ones = stats.get((pk, key_fn(inst)), (0, 0))
        p0_n = prior.p0_num[pk]
        p0_d = prior.p0_den[pk]
        num = ones * p0_d + a * p0_n
        den = (tot + a) * p0_d
        out.append(quantize_ratio_int(num, den))
    return out


def tune_single_key(
    train_insts: list[Instance],
    tune_insts: list[Instance],
    prior: PairPrior,
    key_fn: Callable[[Instance], Any],
    alphas: tuple[str | int, ...] = SINGLE_KEY_ALPHAS,
) -> tuple[str | int, dict[tuple[tuple[str, str], Any], tuple[int, int]], Fraction]:
    stats = _single_key_stats(train_insts, key_fn)
    # Deterministic conservative tie-break order: "prior" first, then largest alpha down to smallest
    ordered = sorted(
        alphas,
        key=lambda a: (0, 0) if a == "prior" else (1, -int(a)),
    )
    best_a = ordered[0]
    best_brier: Fraction | None = None
    for a in ordered:
        preds = predict_single_key(tune_insts, prior, stats, key_fn, a)
        brier = score_predictions(tune_insts, preds)["brier"]
        if best_brier is None or brier < best_brier:
            best_brier = brier
            best_a = a
    assert_brier = best_brier if best_brier is not None else Fraction(1, 1)
    return best_a, stats, assert_brier


class UnorderedBilateralStats:
    """Position-blind neighbor-bag count tables matching BilateralStats capacity.

    Pools left and right single-neighbor counts into ``any_side[(pk, c)]`` and
    tracks unordered joint pair counts ``joint[(pk, min(l,r), max(l,r))]``.
    """

    def __init__(self, train_insts: list[Instance]) -> None:
        any_side: dict[tuple[tuple[str, str], str], list[int]] = {}
        joint: dict[tuple[tuple[str, str], str, str], list[int]] = {}
        for pk, z, l, r in train_insts:
            for c in (l, r):
                e = any_side.get((pk, c))
                if e is None:
                    any_side[(pk, c)] = [1, z]
                else:
                    e[0] += 1
                    e[1] += z
            u, v = (l, r) if l <= r else (r, l)
            e = joint.get((pk, u, v))
            if e is None:
                joint[(pk, u, v)] = [1, z]
            else:
                e[0] += 1
                e[1] += z
        self.any_side = {k: (v[0], v[1]) for k, v in any_side.items()}
        self.joint = {k: (v[0], v[1]) for k, v in joint.items()}


def _unordered_predict_one_int(
    pk: tuple[str, str],
    u: str,
    v: str,
    base_num: int,
    base_den: int,
    stats: UnorderedBilateralStats,
    alpha_1: str | int,
    alpha_2: str | int,
) -> int:
    if alpha_1 == "prior":
        nb_num = base_num
        nb_den = base_den
    else:
        a1 = int(alpha_1)
        u_tot, u_one = stats.any_side.get((pk, u), (0, 0))
        v_tot, v_one = stats.any_side.get((pk, v), (0, 0))
        u_num = u_one * base_den + a1 * base_num
        u_den = (u_tot + a1) * base_den
        u_comp = u_den - u_num
        v_num = v_one * base_den + a1 * base_num
        v_den = (v_tot + a1) * base_den
        v_comp = v_den - v_num
        nb_num = u_num * v_num * (base_den - base_num)
        nb_den = nb_num + u_comp * v_comp * base_num

    if alpha_2 == "none":
        return quantize_ratio_int(nb_num, nb_den)

    a2 = int(alpha_2)
    j_tot, j_one = stats.joint.get((pk, u, v), (0, 0))
    if j_tot == 0:
        return quantize_ratio_int(nb_num, nb_den)
    fin_num = j_one * nb_den + a2 * nb_num
    fin_den = (j_tot + a2) * nb_den
    return quantize_ratio_int(fin_num, fin_den)


def predict_unordered_bilateral(
    insts: list[Instance],
    prior: PairPrior,
    stats: UnorderedBilateralStats,
    alpha_1: str | int,
    alpha_2: str | int,
) -> list[int]:
    cache: dict[tuple[tuple[str, str], str, str], int] = {}
    out: list[int] = []
    for pk, _, l, r in insts:
        u, v = (l, r) if l <= r else (r, l)
        ck = (pk, u, v)
        m = cache.get(ck)
        if m is None:
            m = _unordered_predict_one_int(
                pk, u, v, prior.p0_num[pk], prior.p0_den[pk], stats, alpha_1, alpha_2
            )
            cache[ck] = m
        out.append(m)
    return out


def tune_unordered_bilateral(
    train_insts: list[Instance],
    tune_insts: list[Instance],
    prior: PairPrior,
) -> tuple[tuple[str | int, str | int], UnorderedBilateralStats, Fraction]:
    stats = UnorderedBilateralStats(train_insts)
    grid = _bilat_grid_ordered()
    grouped: dict[tuple[tuple[str, str], str, str], list[int]] = {}
    for pk, z, l, r in tune_insts:
        u, v = (l, r) if l <= r else (r, l)
        ck = (pk, u, v)
        e = grouped.get(ck)
        if e is None:
            grouped[ck] = [1, z]
        else:
            e[0] += 1
            e[1] += z
    items = list(grouped.items())
    n_tot = len(tune_insts)
    best_hp = grid[0]
    best_sq: int | None = None
    for a1, a2 in grid:
        sq = 0
        for (pk, u, v), (cnt, ones) in items:
            m = _unordered_predict_one_int(
                pk, u, v, prior.p0_num[pk], prior.p0_den[pk], stats, a1, a2
            )
            d1 = Q_DENOM - m
            sq += ones * d1 * d1 + (cnt - ones) * m * m
        if best_sq is None or sq < best_sq:
            best_sq = sq
            best_hp = (a1, a2)
    brier = Fraction(best_sq if best_sq is not None else 0, n_tot * Q_DENOM * Q_DENOM)
    return best_hp, stats, brier


class BilateralStats:
    """Exact TRAIN count tables for a bilateral mapper G(l), G(r)."""

    def __init__(self, train_insts: list[Instance], mapper: Callable[[str], str]) -> None:
        self.mapper = mapper
        left: dict[tuple[tuple[str, str], str], list[int]] = {}
        right: dict[tuple[tuple[str, str], str], list[int]] = {}
        joint: dict[tuple[tuple[str, str], str, str], list[int]] = {}
        for pk, z, l, r in train_insts:
            gl = mapper(l)
            gr = mapper(r)
            e = left.get((pk, gl))
            if e is None:
                left[(pk, gl)] = [1, z]
            else:
                e[0] += 1
                e[1] += z
            e = right.get((pk, gr))
            if e is None:
                right[(pk, gr)] = [1, z]
            else:
                e[0] += 1
                e[1] += z
            e = joint.get((pk, gl, gr))
            if e is None:
                joint[(pk, gl, gr)] = [1, z]
            else:
                e[0] += 1
                e[1] += z
        self.left = {k: (v[0], v[1]) for k, v in left.items()}
        self.right = {k: (v[0], v[1]) for k, v in right.items()}
        self.joint = {k: (v[0], v[1]) for k, v in joint.items()}


def _bilat_predict_one_int(
    pk: tuple[str, str],
    gl: str,
    gr: str,
    base_num: int,
    base_den: int,
    stats: BilateralStats,
    alpha_1: str | int,
    alpha_2: str | int,
) -> int:
    """Exact rational Naive Bayes + joint backoff computed purely in Python int."""
    if alpha_1 == "prior":
        nb_num = base_num
        nb_den = base_den
    else:
        a1 = int(alpha_1)
        l_tot, l_one = stats.left.get((pk, gl), (0, 0))
        r_tot, r_one = stats.right.get((pk, gr), (0, 0))
        # qL = l_num / l_den, 1 - qL = (l_den - l_num) / l_den
        l_num = l_one * base_den + a1 * base_num
        l_den = (l_tot + a1) * base_den
        l_comp = l_den - l_num

        r_num = r_one * base_den + a1 * base_num
        r_den = (r_tot + a1) * base_den
        r_comp = r_den - r_num

        # Naive Bayes: (qL * qR * (1 - base)) / (qL * qR * (1 - base) + (1 - qL) * (1 - qR) * base)
        # Note l_den * r_den cancels identically!
        nb_num = l_num * r_num * (base_den - base_num)
        nb_den = nb_num + l_comp * r_comp * base_num

    if alpha_2 == "none":
        return quantize_ratio_int(nb_num, nb_den)

    a2 = int(alpha_2)
    j_tot, j_one = stats.joint.get((pk, gl, gr), (0, 0))
    if j_tot == 0:
        return quantize_ratio_int(nb_num, nb_den)
    fin_num = j_one * nb_den + a2 * nb_num
    fin_den = (j_tot + a2) * nb_den
    return quantize_ratio_int(fin_num, fin_den)


def predict_bilateral(
    insts: list[Instance],
    prior: PairPrior,
    stats: BilateralStats,
    alpha_1: str | int,
    alpha_2: str | int,
    base_preds_m: list[int] | None = None,
) -> list[int]:
    mapper = stats.mapper
    if base_preds_m is None:
        cache: dict[tuple[tuple[str, str], str, str], int] = {}
        out: list[int] = []
        for pk, _, l, r in insts:
            gl = mapper(l)
            gr = mapper(r)
            ck = (pk, gl, gr)
            m = cache.get(ck)
            if m is None:
                m = _bilat_predict_one_int(
                    pk, gl, gr, prior.p0_num[pk], prior.p0_den[pk], stats, alpha_1, alpha_2
                )
                cache[ck] = m
            out.append(m)
        return out

    out_h: list[int] = []
    for (pk, _, l, r), bm in zip(insts, base_preds_m):
        gl = mapper(l)
        gr = mapper(r)
        out_h.append(
            _bilat_predict_one_int(pk, gl, gr, bm, Q_DENOM, stats, alpha_1, alpha_2)
        )
    return out_h


def _bilat_grid_ordered() -> list[tuple[str | int, str | int]]:
    grid = [(a1, a2) for a1 in BILAT_ALPHA1 for a2 in BILAT_ALPHA2]
    return sorted(
        grid,
        key=lambda p: (
            (0, 0) if p[0] == "prior" else (1, -int(p[0])),
            (0, 0) if p[1] == "none" else (1, -int(p[1])),
        ),
    )


def tune_bilateral(
    train_insts: list[Instance],
    tune_insts: list[Instance],
    prior: PairPrior,
    mapper: Callable[[str], str],
    base_tune_m: list[int] | None = None,
) -> tuple[tuple[str | int, str | int], BilateralStats, Fraction]:
    stats = BilateralStats(train_insts, mapper)
    grid = _bilat_grid_ordered()

    if base_tune_m is None:
        # Fast exact grouping by (pk, gl, gr)
        grouped: dict[tuple[tuple[str, str], str, str], list[int]] = {}
        for pk, z, l, r in tune_insts:
            ck = (pk, mapper(l), mapper(r))
            e = grouped.get(ck)
            if e is None:
                grouped[ck] = [1, z]
            else:
                e[0] += 1
                e[1] += z
        items = list(grouped.items())
        n_tot = len(tune_insts)
        best_hp = grid[0]
        best_sq: int | None = None
        for a1, a2 in grid:
            sq = 0
            for (pk, gl, gr), (cnt, ones) in items:
                m = _bilat_predict_one_int(
                    pk, gl, gr, prior.p0_num[pk], prior.p0_den[pk], stats, a1, a2
                )
                d1 = Q_DENOM - m
                sq += ones * d1 * d1 + (cnt - ones) * m * m
            if best_sq is None or sq < best_sq:
                best_sq = sq
                best_hp = (a1, a2)
        brier = Fraction(best_sq if best_sq is not None else 0, n_tot * Q_DENOM * Q_DENOM)
        return best_hp, stats, brier

    best_hp = grid[0]
    best_brier: Fraction | None = None
    for a1, a2 in grid:
        preds = predict_bilateral(tune_insts, prior, stats, a1, a2, base_preds_m=base_tune_m)
        brier = score_predictions(tune_insts, preds)["brier"]
        if best_brier is None or brier < best_brier:
            best_brier = brier
            best_hp = (a1, a2)
    return best_hp, stats, (best_brier if best_brier is not None else Fraction(1, 1))


def fast_score_grouped_bilateral(
    eval_insts: list[Instance],
    prior: PairPrior,
    stats: BilateralStats,
    alpha_1: str | int,
    alpha_2: str | int,
) -> Fraction:
    """Exact Fraction Brier score using grouped distinct keys (identical to score_predictions)."""
    mapper = stats.mapper
    grouped: dict[tuple[tuple[str, str], str, str], list[int]] = {}
    for pk, z, l, r in eval_insts:
        ck = (pk, mapper(l), mapper(r))
        e = grouped.get(ck)
        if e is None:
            grouped[ck] = [1, z]
        else:
            e[0] += 1
            e[1] += z
    sq = 0
    for (pk, gl, gr), (cnt, ones) in grouped.items():
        m = _bilat_predict_one_int(
            pk, gl, gr, prior.p0_num[pk], prior.p0_den[pk], stats, alpha_1, alpha_2
        )
        d1 = Q_DENOM - m
        sq += ones * d1 * d1 + (cnt - ones) * m * m
    return Fraction(sq, len(eval_insts) * Q_DENOM * Q_DENOM)


def decompose_listener_loss(
    insts: list[Instance],
    channel_fn: Callable[[Instance], Any],
    preds_m: list[int],
    source_fn: Callable[[Instance], Any] | None = None,
    q_denom: int = Q_DENOM,
) -> dict[str, Any]:
    """Exact Fraction quadratic ListenerLoss 3-part decomposition.

    For source X = source_fn(inst) (default: (pk, l, r)), channel Y = channel_fn(inst)
    which must be a deterministic function of X, and quantized listener prediction
    q(Y) = preds_m[i] / q_denom (constant on Y-fibers):

        loss(Y, q) == undecided(X) + gap(X -> Y) + misread(Y, q)

    with exact Fraction residual == 0.
    """
    n = len(insts)
    if n == 0:
        raise ValueError("Cannot decompose empty dataset")
    if len(preds_m) != n:
        raise ValueError("Prediction count mismatch")
    if source_fn is None:
        source_fn = lambda inst: (inst[0], inst[2], inst[3])

    x_counts: dict[Any, list[int]] = {}
    x_to_y: dict[Any, Any] = {}
    y_counts: dict[Any, list[int]] = {}
    y_pred: dict[Any, int] = {}

    sum_sq = 0
    for inst, m in zip(insts, preds_m):
        x = source_fn(inst)
        y = channel_fn(inst)
        z = inst[1]

        prev_y = x_to_y.get(x)
        if prev_y is None:
            x_to_y[x] = y
        elif prev_y != y:
            raise ValueError(f"Channel is not a function of source X: {x} -> {prev_y} vs {y}")

        prev_m = y_pred.get(y)
        if prev_m is None:
            y_pred[y] = m
        elif prev_m != m:
            raise ValueError(f"Listener q is not constant on channel Y={y}: {prev_m} vs {m}")

        ex = x_counts.get(x)
        if ex is None:
            x_counts[x] = [1, z]
        else:
            ex[0] += 1
            ex[1] += z

        ey = y_counts.get(y)
        if ey is None:
            y_counts[y] = [1, z]
        else:
            ey[0] += 1
            ey[1] += z

        diff = (q_denom - m) if z == 1 else m
        sum_sq += diff * diff

    loss = Fraction(sum_sq, n * q_denom * q_denom)

    # undecided(X) = (1/N) * sum_x cnt_x * p_x * (1 - p_x) = (1/N) * sum_x (k_x * (cnt_x - k_x) / cnt_x)
    # Fast exact accumulation by grouping equal denominators cnt_x
    und_by_den: dict[int, int] = defaultdict(int)
    for cnt, ones in x_counts.values():
        if ones > 0 and ones < cnt:
            und_by_den[cnt] += ones * (cnt - ones)
    undecided = sum((Fraction(num, den) for den, num in und_by_den.items()), Fraction(0, 1)) / n

    # record_sum(Y) = (1/N) * sum_y cnt_y * p_y * (1 - p_y) = undecided(X) + gap(X -> Y)
    # Compute gap directly via sum_x cnt_x * (p_x - p_y)^2 to verify recordShowsTheSum independently!
    gap_num = Fraction(0, 1)
    # Group by (cnt_x, cnt_y) or compute directly over distinct x?
    # Note: p_x - p_y = (ones_x * cnt_y - ones_y * cnt_x) / (cnt_x * cnt_y)
    # Using exact per-y accumulation keeps denominators small!
    y_to_xs: dict[Any, list[Any]] = defaultdict(list)
    for x, y in x_to_y.items():
        y_to_xs[y].append(x)

    gap_total = Fraction(0, 1)
    misread_total = Fraction(0, 1)
    rec_by_den: dict[int, int] = defaultdict(int)

    for y, (cy, ky) in y_counts.items():
        if ky > 0 and ky < cy:
            rec_by_den[cy] += ky * (cy - ky)
        m = y_pred[y]
        # misread term for y: cy * (ky/cy - m/Q)^2 = (ky*Q - m*cy)^2 / (cy * Q^2)
        md = ky * q_denom - m * cy
        if md:
            misread_total += Fraction(md * md, cy * q_denom * q_denom)

        # gap contribution inside fiber y:
        # sum_{x in fiber(y)} cx * (kx/cx - ky/cy)^2
        # = (sum_{x in fiber(y)} kx^2 / cx) - ky^2 / cy
        # Check: cx * (kx/cx - ky/cy)^2 = kx^2/cx - 2 kx ky/cy + cx ky^2/cy^2,
        # summing over x in fiber(y) gives (sum kx^2/cx) - ky^2/cy! Exact algebraic identity!
        inner_by_den: dict[int, int] = defaultdict(int)
        for x in y_to_xs[y]:
            cx, kx = x_counts[x]
            if kx:
                inner_by_den[cx] += kx * kx
        inner_sum = sum((Fraction(num, den) for den, num in inner_by_den.items()), Fraction(0, 1))
        gap_y = inner_sum - Fraction(ky * ky, cy)
        gap_total += gap_y

    gap = gap_total / n
    misread = misread_total / n
    record_sum = sum((Fraction(num, den) for den, num in rec_by_den.items()), Fraction(0, 1)) / n

    conservation_residual = loss - (undecided + gap + misread)
    record_sum_residual = record_sum - (undecided + gap)

    return {
        "n": n,
        "distinct_x": len(x_counts),
        "distinct_y": len(y_counts),
        "loss": loss,
        "undecided": undecided,
        "gap": gap,
        "misread": misread,
        "record_sum": record_sum,
        "conservation_residual": conservation_residual,
        "record_sum_residual": record_sum_residual,
        "misread_nonneg": misread >= 0,
    }


def verify_retelling_adds(
    insts: list[Instance],
    y_fn: Callable[[Instance], Any],
    v_fn: Callable[[Instance], Any],
    source_fn: Callable[[Instance], Any] | None = None,
) -> dict[str, Any]:
    """Verify exact Fraction ListenerLoss.retellingAdds: gap(X->V) == gap(X->Y) + gap(Y->V)."""
    if source_fn is None:
        source_fn = lambda inst: (inst[0], inst[2], inst[3])
    dummy_m = [Q_DENOM // 2] * len(insts)
    dec_xy = decompose_listener_loss(insts, y_fn, dummy_m, source_fn=source_fn)
    dec_xv = decompose_listener_loss(insts, v_fn, dummy_m, source_fn=source_fn)
    dec_yv = decompose_listener_loss(insts, v_fn, dummy_m, source_fn=y_fn)
    residual = dec_xv["gap"] - (dec_xy["gap"] + dec_yv["gap"])
    return {
        "gap_x_to_y": dec_xy["gap"],
        "gap_y_to_v": dec_yv["gap"],
        "gap_x_to_v": dec_xv["gap"],
        "residual": residual,
        "exact_zero": residual == 0,
    }
