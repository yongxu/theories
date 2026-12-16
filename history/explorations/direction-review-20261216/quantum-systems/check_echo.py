"""Exact joint report and echo probabilities, with no sampling. Run with python3 -B."""

from fractions import Fraction as F


SIGNS = (1, -1)
D = F(3, 5)


def rotate(z, k):
    """Multiplication by i^k on Gaussian integers."""
    x, y = z
    return ((x, y), (-y, x), (-x, -y), (y, -x))[k % 4]


def combine(a, u, b, v):
    return (a * u[0] + b * v[0], a * u[1] + b * v[1])


def read_x(u, v, j, s):
    """Weight of outcome s after U_j on the unnormalized ket (u,v)/sqrt(2)."""
    x, y = combine(1, u, s, rotate(v, j))
    return F(x * x + y * y, 4)


def handoff():
    """Average over the hidden k, retaining the record. Test every matrix entry."""
    for r in SIGNS:
        hard, weak = [F(0)] * 4, [F(0)] * 4
        for k in range(4):
            u, v = (1, 0), rotate((1, 0), k)
            # Each term is a probability weight times (a I + c X) rho (a I + c X).
            for out, weight, a, c in (
                (hard, D / 4, 1, r),
                (hard, (1 - D) / 2, 1, 0),
                (weak, F(1, 20), 3, r),
            ):
                x, y = combine(a, u, c, v)
                z, t = combine(a, v, c, u)
                # Diagonal entries followed by real and imaginary parts of entry 01.
                entries = (x * x + y * y, z * z + t * t, x * z + y * t, y * z - x * t)
                for i, n in enumerate(entries):
                    out[i] += weight * n / 8  # initial ket / sqrt(2), uniform k
        assert hard == weak == [F(1, 4), F(1, 4), r * D / 4, 0]


def check(b):
    target = (-1) ** b
    totals = [F(0)] * 5
    for k in range(4):
        j = (k + 2 * b) % 4
        u, v = (1, 0), rotate((1, 0), k)
        totals[0] += read_x(u, v, j, target)
        totals[1] += read_x(v, u, j, target)

        def branch(a, c, s):
            # Apply a I + c X, then interchange amplitudes (X), then U_j.
            return read_x(combine(a, v, c, u), combine(a, u, c, v), j, s)

        for r in SIGNS:
            report = (1 + r * D * v[0]) / 2
            hard, weak, dial = {}, {}, {}
            for s in SIGNS:
                # 2 P_r = I + r X.  2 sqrt(5) K_r = 3 I + r X.
                hard[s] = D * branch(1, r, s) / 4 + (1 - D) * branch(1, 0, s) / 2
                weak[s] = branch(3, r, s) / 20
                dial[s] = report * (1 + s * rotate(u, j - k)[0]) / 2

            for i, (joint, odd_hit) in enumerate(
                ((hard, F(7, 10)), (weak, F(9, 10)), (dial, F(1))), start=2
            ):
                assert min(joint.values()) >= 0 and sum(joint.values()) == report
                assert joint[target] == report * (odd_hit if k % 2 else 1)
                totals[i] += joint[target]

    rates = [p / 4 for p in totals]
    assert rates == [F(1, 2), 1, F(17, 20), F(19, 20), 1]
    print(f"b={b}  direct, echo, hard, weak, dial =", *rates)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    handoff()
    for bit in (0, 1):
        check(bit)
