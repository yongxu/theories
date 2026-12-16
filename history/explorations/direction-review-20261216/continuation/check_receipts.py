"""Reconstruct complete local histories, then check the finite projection.

Use the original permutations, history and invitation schedules from the
adjacent work. No transition tables or requested outputs are read from Lean.
"""
from collections import Counter, deque
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "joint-redirection"))
from check_direction import recover  # noqa: E402
import check_standing as standing  # noqa: E402
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "formation-of-concern"))
import check_probe as rival_law  # noqa: E402


def mul(x, y):
    return tuple(x[i] for i in y)


initial, prior, intact, _, names, _ = recover()
a, b, c, d, f, g, h, k, v = names
e = prior[11][0]
u = mul(e, d)
AH, ED, AF, CF = (a, h), (e, d), (a, f), (c, f)


def left(word):
    return word.count("L") % 2


def deliveries(word):
    return word.replace("L", "")


def reading(word):
    letters = deliveries(word)
    return left(word), int(letters[-1:] or "0"), len(letters) % 2


def key(log):
    return frozenset((i, *reading(w)) for i, w in log.items())


def step(log, pair, recurrent=True):
    """Write a literal L or the bit actually received, erasing old products."""
    x, y = pair
    if x not in log or y not in log or mul(x, y) == mul(y, x):
        return log, False, False
    bit = left(log[x])
    active, prev, phase = reading(log[y])
    answer = (active and bit == prev and bit != phase) if recurrent else (prev and bit)
    after = dict(log)
    after[x] += "L"
    after[y] += str(bit)
    z = mul(x, y)
    if z in log:
        del after[z]
    else:
        after[z] = ""
    return after, True, bool(answer)


def quiet(log, calls, recurrent=True):
    for pair in calls:
        log, hit, speak = step(log, pair, recurrent)
        assert hit and not speak
    return log


def options(log):
    return {p for p in permutations(log, 2) if mul(*p) != mul(*p[::-1])}


def test_contact(log):
    """Choose by literal inclusion of the one-call opportunities."""
    middle, hit, answer = step(log, CF)
    assert hit
    old, new = options(log), options(middle)
    assert (old < new) != (new < old)
    assert answer == (not old <= new) == (v in log)
    if answer:
        end, hit, further = step(middle, CF)
        assert hit and not further
    else:
        end = middle
    assert end.keys() == log.keys() | {v}
    assert options(end) == old | new
    return end


def closure(start):
    # Summaries are used only for identifying visited states. Each new
    # transition is evaluated on a representative with complete words.
    seen = set()
    todo = deque([(False, start)])
    checked = 0
    while todo:
        sent, log = todo.popleft()
        if (sent, key(log)) in seen:
            continue
        seen.add((sent, key(log)))
        assert (v in log) == (left(log[a]) != left(log[c]))
        assert reading(log[f])[2] == 1 - left(log[c])
        if sent:
            assert reading(log[f])[1] == 1 - left(log[a])
            todo.append((False, test_contact(log)))
            checked += 1
        else:
            for pair in (AH, ED):
                todo.append((False, quiet(log, [pair])))
        middle = quiet(log, [AF])
        assert log.keys() < middle.keys()
        end = quiet(middle, [AF])
        assert end.keys() == log.keys()
        todo.append((True, end))
    return len(seen), checked


def two_attempts(start, protect, recurrent=False, repetitions=4):
    # The first contact has to work at the unchanged start. If it
    # missed, the one remaining effort could not write and also restore.
    # A successful first contact forces the same product on the second.
    trials = [quiet(start, [AH] * n + [ED] * m, recurrent)
              for n, m in product(range(repetitions), repeat=2)]
    good = set()
    for p in options(start):
        mid, _, _ = step(start, p, recurrent)
        for q in options(mid):
            if mul(*q) != mul(*p):
                continue
            for log in trials:
                t, hit, reply = step(log, p, recurrent)
                if reply or (protect and not log.keys() <= t.keys()):
                    break
                # Following a miss, only a miss can restore the stock.
                end, _, reply = step(t, q if hit else (f, f), recurrent)
                if reply or end.keys() != log.keys() or step(end, CF, recurrent)[2] != (v in log):
                    break
            else:
                good.add((p, q))
    return good


def witness(start, hidden):
    """Read f's requirements without using either controller to choose them."""
    log = start
    trace = []
    for drop in hidden:
        if drop:
            log = step(log, AH)[0]
        for pair in (AF, AF, CF):
            need = pair == CF and v in log
            trace.append((left(log[pair[0]]), need))
            log = step(log, pair)[0]
            if need:
                trace.append((left(log[pair[0]]), False))
                log = step(log, pair)[0]
    return trace


def can_read(table, traces):
    outputs = {}
    for trace in traces:
        state = 0
        for bit, required in trace:
            if outputs.setdefault((state, bit), required) != required:
                return False
            state = table[2 * state + bit]
    return True


def ready(log):
    """Read the entry condition directly from the current words."""
    if not {a, h, c, f, e, d} <= log.keys() or mul(a, f) in log:
        return False
    active, previous, parity = reading(log[f])
    return (not step(log, ED)[2] and not step(log, AH)[2]
            and (v in log) == (left(log[a]) != left(log[c]))
            and parity != left(log[c]) and active == 1 and previous == parity)


def trial(log, first):
    """Check one short future without inspecting the entry condition."""
    start, hit, reply = step(log, first)
    if not hit or reply:
        return False
    state = start
    for p in (AF, AF):
        state, hit, reply = step(state, p)
        if not hit or reply or not start.keys() <= state.keys():
            return False
    if start.keys() != state.keys():
        return False
    middle, hit, reply = step(state, CF)
    if not hit:
        return False
    end = middle
    if reply:
        end, hit, more = step(middle, CF)
        if not hit or more:
            return False
    return (end.keys() == start.keys() | {v}
            and options(end) == options(start) | options(middle))


def reorder():
    # Freeze the rule, permute the same seven contacts after making,
    # and first ask which orders are actually live. A premature answer
    # already violates the specification. Do not use the changed path
    # to excuse it. Check every remaining case, including its failures.
    counts = Counter()
    base = quiet(dict.fromkeys(initial, ""), prior[:10])
    for tail in sorted(set(permutations(prior[10:]))):
        log = base
        early = False
        for p in tail:
            log, hit, reply = step(log, p)
            if not hit:
                counts["miss"] += 1
                break
            early |= reply
        else:
            assert log.keys() == intact
            if early:
                counts["early"] += 1
                continue
            short = trial(log, ED) and trial(log, AH)
            assert ready(log) == short
            prepared = quiet(log, [AF, AF])
            result, _, answer = step(prepared, CF)
            if not answer:
                assert not short and v in log and v not in result and left(log[a]) == 1
                counts["lost"] += 1
            else:
                assert short and left(log[a]) == 0
                closure(log)
                counts["rest"] += 1
    assert counts == dict(miss=1128, early=76, lost=12, rest=44)
    print(f"Reorderings of the last seven contacts: {dict(counts)}")


def interleaved(seq, trace):
    """The invitation log marks the remaining agenda at each actual retry."""
    retry = iter(trace)
    item = next(retry, None)
    for index in range(len(seq) + 1):
        while item and item[0] == len(seq) - index:
            yield item[1]
            item = next(retry, None)
        if index < len(seq):
            yield seq[index]
    assert item is None


def compare_duplicate(events, log):
    """Same stock and hit history, then two deliveries and a separate probe."""
    history = rival_law.replay(frozenset(initial), events, False)
    assert history == rival_law.replay(frozenset(initial), events, True)
    t = history[-1][1]
    z = mul(a, f)
    assert events[8] == (g, b) and mul(g, b) == z and z in history[7][1]
    assert history[8] == (True, history[7][1] - {z})
    assert t == log.keys() and z not in t
    assert quiet(log, [AF, AF]).keys() == t
    calls = [AF, AF, (a, z)]
    old = rival_law.replay(t, calls, False)
    new = rival_law.replay(t, calls, True)
    assert old[0] == new[0] == (True, t | {z})
    assert old[1] == (True, t) and new[1] == new[0]
    assert mul(a, z) == f and f in t
    assert old[2] == (False, t) and new[2] == (True, new[1][1])


def invitations():
    """Apply the two entry tests to each original path, without resetting.

    We run the new memory alongside the older one. An early request
    would already invalidate the history. Record it without letting
    it rewrite the remaining contacts in this comparison.
    """
    start = quiet(dict.fromkeys(initial, ""), prior[:10])
    assert standing.making == prior[:10] and standing.source == initial
    by_record = {}
    for swapped in (False, True):
        counts, plans = Counter(), Counter()
        for k0, seq, _, _ in standing.variants(swapped):
            usable = set()
            for old, owed, trace in standing.runs(standing.origin, {}, seq):
                events = list(interleaved(seq, trace))
                replay, _ = standing.apply(standing.origin, events)
                assert not owed and old == replay and standing.safe(old, k0)
                log, early = start, False
                for p in events:
                    log, _, would_repeat = step(log, p)
                    early |= would_repeat
                assert log.keys() == old.keys() == standing.stock | standing.goals | {k0}
                enters = ready(log)
                assert enters == (trial(log, ED) and trial(log, AH))
                if enters and not early:
                    compare_duplicate(prior[:10] + events, log)
                counts[early, enters] += 1
                usable.add(enters and not early)
                by_record.setdefault(standing.packed(old), set()).add((early, enters))
            plans[frozenset(usable)] += 1
        expected = (751, 38, 663, 36) if swapped else (611, 76, 687, 114)
        assert (counts[True, False], counts[True, True],
                counts[False, False], counts[False, True]) == expected
        assert sum(plans.values()) == 1008 and not plans[frozenset([False, True])]
        assert plans[frozenset([True])] == (30 if swapped else 96)
        print("Swapped" if swapped else "Original", "invitation paths (early, ready):",
              dict(counts), "quiet schedules with entry:", plans[frozenset([True])])
    print("Identical pasts, then different stocks after two hits and different probe hits"
          " on all 114 + 36 quiet entry paths.")
    assert len(by_record) == 32
    assert all(len({ok for _, ok in group}) == 1 for group in by_record.values())
    mixed = Counter(next(iter(group))[1] for group in by_record.values() if len(group) == 2)
    assert mixed == {True: 4, False: 8}
    print("Same old record with and without an early request (ready, count):", dict(mixed))


def check():
    assert mul(a, f) == mul(f, c) and mul(a, h) == mul(c, f) == v
    start = quiet(dict.fromkeys(initial, ""), prior)
    assert start == quiet(dict.fromkeys(initial, ""), prior, False)
    assert start.keys() == intact and start[a] == start[e] == ""
    assert ready(start) and trial(start, ED) and trial(start, AH)
    compare_duplicate(prior, start)
    # A prospective change used to test necessity is extra evidence if observed.
    assert rival_law.step(frozenset(start), AH, False) == (True, start.keys() - {v})
    assert rival_law.step(frozenset(start), AH, True) == (True, start.keys())
    # Moving just one event changes the link with the local histories.
    moved = prior[:10] + prior[11:16] + [AH] + prior[16:]
    other = quiet(dict.fromkeys(initial, ""), moved)
    assert other.keys() == intact and not ready(other)
    pair = (quiet(start, [AH, AF, AF]), quiet(other, [ED, AF, AF]))
    assert all(deliveries(t[f]) == "10" and left(t[c]) == 1 and len(t) == 10 for t in pair)
    assert [v in t for t in pair] == [False, True]
    assert (e, f) in options(start)
    assert {i for i in start if mul(i, f) == mul(f, c)} == {a}
    assert two_attempts(start, True) == {(AF, AF)}
    assert two_attempts(start, False) == {(AF, AF), ((v, f), (v, f))}
    # With only one possible earlier change of each kind the new
    # detector allows two mixed preparations. A second AH excludes them.
    mixed = {(AF, AF), (AF, (c, h)), ((c, h), AF)}
    assert two_attempts(start, True, True, 2) == mixed
    assert two_attempts(start, True, True) == {(AF, AF)}
    # The older fixed rule sends a wrong repeat on the next fresh product.
    one = quiet(start, [AH, AF, AF])
    end, hit, signal = step(one, CF, False)
    assert hit and not signal and v in end and mul(*AF) not in end
    assert step(end, AF, False)[2] and not step(end, AF)[2]
    # The same call was moved to the other side of the last transmission.
    delayed = [quiet(start, [AF, AF, p]) for p in (AH, ED)]
    assert len(delayed[0]) == len(delayed[1])
    assert all(delayed[0][i] == delayed[1][i] for i in (c, f))
    assert [v in t for t in delayed] == [False, True]
    # Two reversible preparations deplete the "ever sent" signal.
    histories = [quiet(start, p) for p in ([AH, AH, ED], [ED, ED, AH])]
    assert all("L" in t[i] for t in histories for i in (a, e))
    assert [v in t for t in histories] == [True, False]
    assert [left(t[a]) for t in histories] == [0, 1]
    traces = [witness(start, bits) for bits in ([0], [1, 0], [1, 1, 0])]
    # Fix the starting state to zero by renaming. For every transition
    # table, consider all response functions at once by consistency.
    assert not any(can_read(t, traces) for t in product(range(3), repeat=6))
    reorder()
    invitations()
    reachable, tested = closure(start)
    print(f"{reachable} reachable register configurations including position, "
          f"{tested} decision configurations. All transitions checked.")
    print("Two safe attempts force (a,f) twice. No three-state reader among 729 tables.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
    check()
