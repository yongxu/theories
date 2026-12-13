"""PC3. A decision receives numeric packets and paid, local, noisy examples only."""
from __future__ import annotations

RIDGE = 1e-9


def effect(mathlib, packet, x):
    if not packet:
        return 0.0
    (p, m, c), = packet
    a, b = mathlib.dot(p, x), mathlib.dot(m, x)
    return c * 0.5 * (a * a - b * b)


def fit_pair(lib, matrix, examples, basis=None):
    """One signed pair even when the weighted sum has rank greater than two."""
    vals, axes = lib.jacobi_sym_eigh(matrix, max_sweeps=4096)
    where = range(len(vals))
    hi = max(where, key=vals.__getitem__)
    lo = min(where, key=vals.__getitem__)
    if vals[hi] == vals[lo]:
        return ()

    def lift(axis):
        if basis is None:
            return tuple(axis)
        return tuple(lib.dot(axis, column) for column in zip(*basis))

    p, m = lift(axes[hi]), lift(axes[lo])
    z = [effect(lib, ((p, m, 1.0),), x) for x, _ in examples]
    c = lib.dot(z, (y for _, y in examples)) / (lib.dot(z, z) + RIDGE)
    return ((p, m, c),)


def combine(lib, own, incoming, examples):
    packets = [q for q in (own, incoming) if q]
    if not packets:
        return ()
    y = [target for _, target in examples]
    terms = [[effect(lib, q, x) for x, _ in examples] for q in packets]
    a = terms[0]
    aa, ay = lib.dot(a, a) + RIDGE, lib.dot(a, y)
    if len(terms) == 1:
        weights = [ay / aa]
    else:
        b = terms[1]
        bb, ab, by = lib.dot(b, b) + RIDGE, lib.dot(a, b), lib.dot(b, y)
        det = aa * bb - ab * ab
        weights = [(bb * ay - ab * by) / det, (aa * by - ab * ay) / det]
    # The common factor 1/2 does not affect the two axes or the scalar refit.
    def entry(i, j):
        return sum(w * c * (p[i] * p[j] - m[i] * m[j])
                   for w, ((p, m, c),) in zip(weights, packets, strict=True))
    indices = range(lib.DIM)
    return fit_pair(lib, [[entry(i, j) for j in indices] for i in indices], examples)


def from_probe(lib, phi, examples):
    basis = lib.complete_kernel_basis(phi, lib.DIM)
    rows = [lib.mat_vec(basis, x) for x, _ in examples]
    avg = sum(y for _, y in examples) / len(examples)
    differences = [y - avg for _, y in examples]
    matrix = lib.compute_stein_tensor_half(rows, differences, len(basis))
    return fit_pair(lib, matrix, examples, basis)


def compare(lib, own, incoming, examples):
    """A missing packet is unavailable, not an alternative predicting zero."""
    if not (own and incoming):
        return int(bool(incoming)), []
    card = [[y, effect(lib, own, x), effect(lib, incoming, x)] for x, y in examples]
    old = sum((y - a) ** 2 for y, a, _ in card)
    other = sum((y - b) ** 2 for y, _, b in card)
    return int(other < old), card
