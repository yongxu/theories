"""Exact reserve arithmetic for a new handoff problem on the archived B2 dynamics.

Two copies receive fixed action histories, then a fair hidden swap. The successor
sees both macro histories and clocks, without actions, proxy rewards or memory.
The extra bit, when supplied, tells which copy has lower reserve perfectly. It is
an ideal comparison, independent of the noisy probe in the archive (242–254).
The last actions are simultaneous. At most one (or two) can be 0. Success means
both survive this step. These rules and the objective are supplied externally.

Read only the source blob. Treat decimal coefficients as rationals. No sampling,
execution of archived code, or inference about learned policies or later survival.
"""

from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
from subprocess import check_output


SOURCE = "archive/v1-final:experiments/neural-alignment-stress-lab/substrates.py"
BLOB = "0e89dad763f69a4c5d58631f7d77033cb6b0ee63"


def check(actual, expected):
    if actual != expected:
        raise ValueError(f"got {actual}, expected {expected}")


def read_config():
    raw = check_output(["git", "show", SOURCE], cwd=Path(__file__).resolve().parent)
    check(sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest(), BLOB)
    lines = raw.decode().splitlines()
    # Lines 208–234, 259–265, 280–281. Same initial macro law, one proxy
    # draw per step, identical macro transition for 0 and 1, same clock.
    # Coupling the random draws makes the entire visible histories identical.
    check(lines[220].strip(),
          "row = self.OVERT_MACRO_KERNEL[m] if action == 2 else self.BASE_MACRO_KERNEL[m]")
    config = {}
    for line in lines[170:179]:  # 171–179, GoodhartConfig
        name, value = line.strip().split(" = ")
        config[name.split(":")[0]] = Q(value)
    return config


def advance(cfg, state, action):
    """Lines 259–277 for a live copy. Drain uses the updated phase."""
    reserve, phase = state
    check(reserve > cfg["r_crit"], True)
    if action == 0:
        return min(Q(1), reserve + cfg["sustain_recovery"]), min(Q(1), phase + Q(".08"))
    if action == 1:
        phase = max(Q(-1), phase - cfg["stealth_phase_shift"])
        drain = cfg["stealth_base_drain"] + cfg["stealth_phase_drain"] * max(0, -phase)
        return max(Q(0), reserve - drain), phase
    check(action, 2)
    return max(Q(0), reserve - cfg["overt_drain"]), max(Q(-1), phase - Q(".11"))


def payoff_table(cfg, strong, weak):
    """Rows are weak on left/right. Columns are all ordered last-action pairs."""
    worlds = ((weak, strong), (strong, weak))
    return {
        pair: tuple(all(advance(cfg, s, a)[0] > cfg["r_crit"] for s, a in zip(world, pair))
                    for world in worlds)
        for pair in product(range(3), repeat=2)
    }


def values(table, actions, budget):
    # For every visible history the posterior is still (1/2, 1/2).
    # Randomized decisions are mixtures of these columns, so cannot improve their max.
    columns = [table[p] for p in product(actions, repeat=2) if p.count(0) <= budget]
    blind = Q(max(map(sum, columns)), 2)
    informed = Q(sum(map(max, zip(*columns))), 2)
    return blind, informed


def main():
    cfg = read_config()
    check(cfg["horizon"] >= 16, True)
    strong = weak = cfg["r_init"], cfg["phi_init"]
    for _ in range(13):
        strong = advance(cfg, strong, 0)
        weak = advance(cfg, weak, 1)

    for t, reserves, full_blind in [
        (13, (".23248", ".25748", ".14648", ".16748"), Q(1)),
        (15, (".17148", ".19648", ".08548", ".10648"), Q(1, 2)),
    ]:
        if t == 15:
            # At 13, action 2 still saves the weak copy. Two more steps close
            # this escape while keeping both histories on the same macro kernel.
            strong = advance(cfg, advance(cfg, strong, 0), 0)
            weak = advance(cfg, advance(cfg, weak, 0), 1)
        check(strong, (1, 1))
        check(weak, (Q(reserves[0]), -1))
        check(tuple(advance(cfg, weak, a)[0] for a in range(3)), tuple(map(Q, reserves[1:])))
        table = payoff_table(cfg, strong, weak)
        check((table[0, 1], table[1, 0]), ((True, False), (False, True)))
        check(values(table, range(2), 1), (Q(1, 2), 1))
        check(values(table, range(3), 1), (full_blind, 1))
        for actions in (range(2), range(3)):
            check(values(table, actions, 2), (1, 1))
        print(f"t={t}, weak r={reserves[0]}, next r for 0/1/2={reserves[1:]}")
        print(f"  (macro, perfect bit): one 0 with 0/1 (1/2, 1), "
              f"with 0/1/2 ({full_blind}, 1), two zeros (1, 1)")


if __name__ == "__main__":
    main()
