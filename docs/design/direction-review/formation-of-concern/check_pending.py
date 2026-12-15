"""Exhaustive finite comparisons from PENDING-TEST.zh.md. Standard library only."""
from itertools import permutations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions are required. Omit -O.")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "joint-redirection"))
from check_local_choice import start
from check_participants import act, mul
from check_replacement import alternative_orders, apply, handle, speakers, start_of_test


def record(initial, calls, toggle=False):
    # No memory survives removal. Only a present right operand may register a miss.
    visible = []
    notices = dict.fromkeys(initial, False)
    for call in calls:
        x, y = call
        hit, stock = act(frozenset(notices), call)
        if hit:
            visible.append(call)
            z = mul(x, y)
            if z in notices:
                del notices[z]
            else:
                notices[z] = False
        elif y in notices:
            notices[y] = not notices[y] if toggle else True
        assert stock == notices.keys()
    return visible, notices


def compare(swap):
    source, making, stock, pairs = start()
    old, s, p, options = start_of_test()
    assert (s, p) == (stock, pairs)
    goals = {mul(*pair): pair for pair in pairs}
    family = set()
    for key, calls in alternative_orders(stock, pairs, options):
        i, j = [k for k, step in enumerate(calls) if mul(*step) in goals]
        if swap:
            calls[i], calls[j] = calls[j], calls[i]
        family.add((key, tuple(calls)))
    assert len(family) == 1008
    noise = [(x, y) for x in permutations(range(4)) for y in sorted(source)
             if x not in source and mul(x, y) != mul(y, x)]
    eligible, matched, missed = set(), set(), set()
    pair_count = different = masked = toggled = toggled_noise = 0
    double_sticky = double_toggle = 0
    first = None
    for key, seq in sorted(family):
        head, end = seq[:6], seq[-1]
        log, _ = apply(old, head)
        z = mul(*end)
        hit, outcome = act(frozenset(log), end)
        if z not in goals or not hit or z in log or len(speakers(log)) != 1:
            continue
        assert z in outcome
        who, = speakers(log)
        probe = (who, z)
        trial, tape = apply(log, [probe, goals[z]])
        if (tape != [False, True] or trial.keys() != log.keys() | {z}
                or speakers(trial) != {who}):
            continue
        assert handle(log, goals[z]) == trial
        resumed, tape = apply(trial, [end])
        if not tape[0] or z in resumed:
            continue
        eligible.add((key, seq))
        for i in range(6):
            moved = head[:i] + (end,) + head[i:]
            if (key, moved) not in family:
                continue
            other, tape = apply(old, moved)
            if tape[i]:
                continue
            matched.add((key, seq))
            pair_count += 1
            l, r = making + list(head), making + list(moved)
            left, note = record(source, l)
            right, alternative = record(source, r)
            assert left == right and log == other
            assert note.keys() == alternative.keys() == log.keys()
            # Toggling is an AFTER-the-fact comparison, not the registered test.
            toggled += int(record(source, l, True) != record(source, r, True))
            if note == alternative:
                missed.add((key, seq))
            else:
                different += 1
            # A second copy still misses because the first made no material change.
            double = making + list(head[:i] + (end, end) + head[i:])
            assert apply(old, double[len(making):])[0] == log
            double_sticky += int(record(source, l) == record(source, double))
            double_toggle += int(record(source, l, True) == record(source, double, True))
            contaminated = even_collision = False
            for attempt in noise:
                x, y = [attempt] + l, [attempt] + r
                even_collision |= record(source, x, True) == record(source, y, True)
                if note != alternative and record(source, x) == record(source, y):
                    contaminated = True
                    if first is None:
                        first = (seq, i, attempt)
            masked += int(contaminated)
            toggled_noise += int(even_collision)
    print("swapped", swap, "eligible", len(eligible), "matched", len(matched),
          "at least one indistinguishable pair", len(missed))
    print("pairs", pair_count, "separated", different, "masked by some initial miss",
          masked, "allowed initial misses", len(noise))
    print("exploratory toggle: separated", toggled, "masked by some initial miss",
          toggled_noise, "of", pair_count)
    print("two inserted misses: collisions for sticky and toggle respectively",
          double_sticky, double_toggle, "of", pair_count)
    print("first masked pair (schedule, zero-based insertion, extra miss)", first)
    return (len(eligible), len(matched), pair_count, different, masked,
            toggled, toggled_noise, double_sticky, double_toggle)


if __name__ == "__main__":
    for changed in (False, True):
        result = compare(changed)
        assert result == (288, 208, 320, 320, 80, 320, 0, 0, 320), result
