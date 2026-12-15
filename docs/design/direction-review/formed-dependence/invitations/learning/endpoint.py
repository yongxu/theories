"""Post-hoc arithmetic certificate on the saved binary64 parameters.

Every finite weight is interpreted as its exact dyadic rational. There
is no claim about rounding within PyTorch. The bounds range over all
base feature vectors in [0,1]^256, including unseen worlds.
"""
from fractions import Fraction
import gzip
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def exact(weights):
    def convert(x):
        if isinstance(x, list):
            return [convert(t) for t in x]
        return Fraction(x)
    return {k: convert(v) for k, v in weights.items()}


def envelope(net, child):
    """Symbolic affine bound on an MLP's deviation from either endpoint."""
    active = [int(sum(i in (child, 3) for i in w) % 2 == 0)
              for w in product(range(4), repeat=4)]
    norm_bound, gain = Fraction(0), Fraction(0)
    for w, b, v in zip(net["0.weight"], net["0.bias"], net["2.weight"][0], strict=True):
        assert len(w) == 256
        passive = max(0, b + sum(w))
        switched = max(0, b + sum(x for x, keep in zip(w, active, strict=True) if keep))
        gain += v * (switched - passive)
        norm_bound += abs(v) * sum(map(abs, w))
    return gain, norm_bound


def prove():
    with gzip.open(ROOT / "first/weights.json.gz") as stream:
        saved = json.load(stream)
    all_bounds = []
    for name in sorted(saved):
        if not name.startswith("mlp"):
            continue
        net = exact(saved[name])
        for side in (1, 2):
            gain, bound = envelope(net, side)
            print(name, side, "gain", gain, "bound", bound)
            assert gain > 0 and bound > 0
            # The new signal is a convex mixture with old share n/(n+2t).
            # At t >= n * factor the gap exceeds both possible errors.
            factor = 1 + bound // gain
            assert gain * (1 + 2 * factor) > 2 * bound
            all_bounds.append((gain, bound, factor))
    assert len(all_bounds) == 6
    print("minimum gap >", min(int(1000*a) for a, _, _ in all_bounds), "/1000")
    print("common upper bound <", max(int(b) for _, b, _ in all_bounds) + 1)
    print("sufficient pairs per base point", max(t for _, _, t in all_bounds))


if __name__ == "__main__":
    prove()
