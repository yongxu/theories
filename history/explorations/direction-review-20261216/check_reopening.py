"""Finite checks for WISDOM-AND-REOPENING-2026-12-12.zh.md. No model data."""

from functools import cache
from itertools import product


def can_reopen(n, horizon, delay, *, pressure_read=True, need_return=False):
    """Search causal return choices. Changes 1..horizon, or 0 for never.

    A cell is empty (0), last (1), or spare (2). Width only affects a
    newly delivered piece. Keep all change times consistent with the
    observed path together. A return choice cannot inspect a hidden time.
    n - 3 is the number of right misses affordable on the always-short
    history. The second starting point (after the gift) has the same
    usable stock, with tick 1 corresponding to absolute tick 7.
    """
    # Follow two dispatches beyond the last deadline: uninterrupted
    # residence forces a right return by then, even without pressure.
    last = horizon + delay - 1 + 2

    @cache
    def win(t, stock, left, to_right, worlds):
        if t > last:
            # By this point a successful changed history cannot look
            # like the always-short history: they differ on a return.
            if any(not when for when, _, _ in worlds):
                return len(worlds) == 1 and (
                    not to_right or (left == 2 and stock >= 2)
                )
            # One common alternating tail suffices in all changed worlds.
            return all((left, right) == ((2, 1) if to_right else (1, 2))
                       for _, right, _ in worlds)

        new_left = left - 1 if to_right else 2
        if new_left == 0:
            return False
        groups = {}
        for when, right, heard in worlds:
            hit = (right if to_right else left) > 0
            remaining = stock - 1 + int(hit)
            if to_right:
                new_right = 2 if 0 < when <= t else 1
            else:
                new_right = max(right - 1, 0)
            heard = heard or (to_right and hit)
            if not remaining:
                return False
            if when and t >= when + delay - 1 and (not new_right or (need_return and not heard)):
                return False
            pressure = (new_left if to_right else new_right) > 0
            observation = (hit, pressure and pressure_read)
            groups.setdefault(observation, []).append((when, new_right, heard))

        # On a miss the outbound flip stands. On a hit a return can
        # touch the vane (same side next) or bypass it (other side next).
        for (hit, _), group in groups.items():
            choices = (False, True) if hit else (not to_right,)
            if not any(win(t + 1, stock - 1 + int(hit), new_left, side, tuple(group))
                       for side in choices):
                return False
        return True

    # The preceding left return can set the first direction in both models.
    initial = tuple((when, 0, False) for when in range(horizon + 1))
    return any(win(1, n - 2, 2, side, initial) for side in (False, True))


def coverage(spare, width, pressure_read):
    """Paper bound, independent of the game search. Width counts eligible landings."""
    if width <= 0 or spare < (1 if pressure_read else 2):
        return 0
    if width == 1:
        return 1
    if pressure_read:
        return spare * width
    return max(m * width + 2 * (spare - 2 * m) for m in range(1, spare // 2 + 1))


def check_handoff():
    """Enumerate admissible answers, including both counterfactuals on failure."""
    def orders(gate, keep, wait):
        return {name for name, fits in (
            ("before", not gate and wait >= 2),
            ("between", keep and wait >= 4),
        ) if fits}

    answers = []
    for gate, keep, wait in product((False, True), (False, True), (2, 4)):
        valid = orders(gate, keep, wait)
        if not valid:
            valid = {(bool(orders(gate, True, wait)), bool(orders(gate, keep, 4)))}
        answers.append(valid)
    full = min(len(set(row)) for row in product(*answers))
    simple = min(len({a if isinstance(a, str) else None for a in row})
                 for row in product(*answers))
    if (simple, full) != (3, 5):
        raise AssertionError((simple, full))
    return simple, full


if __name__ == "__main__":
    count = 0
    for h, d, n, sensor, report in product(range(1, 13), range(1, 9), range(3, 11),
                                           (False, True), (False, True)):
        expected = h <= coverage(n - 3, d - 2 * int(report), sensor)
        actual = can_reopen(n, h, d, pressure_read=sensor, need_return=report)
        if actual != expected:
            raise AssertionError((h, d, n, sensor, report, actual, expected))
        count += 1
    print(f"Reopening: {count} finite games. Handoff: {check_handoff()} messages.")
