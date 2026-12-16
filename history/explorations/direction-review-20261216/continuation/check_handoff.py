"""Let a real reply change the history, the invitations and both memories.

Use exactly the two once-only families of check_standing. An immediate
reply runs before a new invitation or another item on the agenda.
"""
from collections import Counter
from itertools import permutations, product
from typing import NamedTuple

import check_receipts as signals
from check_receipts import a, b, c, d, f, g, h, u, v, mul, standing
from check_replacement import handle


def advance(old, log, notes, pair):
    new, hit, repeat = signals.step(log, pair)
    field, owed = standing.advance(old, notes, pair)
    assert field.keys() == new.keys()
    if repeat:
        assert hit
        new, again, more = signals.step(new, pair)
        assert again and not more
        field, owed = standing.advance(field, owed, pair)
        assert field.keys() == new.keys()
    return field, new, owed, repeat


class Request(NamedTuple):
    """queued and after3 are for the audit only, never used by marked."""
    queued: int
    sent: bool
    before3: bool
    after3: bool

    @property
    def marked(self):
        return self.sent and self.before3


def request(queued, old, after, pair):
    # A false bit anywhere in the uncompressed history means level 3.
    x, y = pair
    return Request(queued, old[x][0], not all(old[y][1]), not all(after[y][1]))


def replay_order(order):
    """Fixed order, including misses. No standing invitations here."""
    old, log = standing.initial, dict.fromkeys(signals.initial, "")
    requests = []
    live = True
    for i, p in enumerate(order):
        live &= signals.step(log, p)[1]
        after, log, _, repeat = advance(old, log, {}, p)
        if repeat:
            requests.append(request(len(order) - i - 1, old, after, p))
        old = after
    return old, log, live, requests


def check_signals():
    # Use the original history from the two seeds without a restart.
    old, log, live, requests = replay_order(signals.prior)
    assert live and not requests and signals.ready(log)
    assert standing.safe(old, signals.k)
    before_first(old, log, signals.k)
    count = Counter()
    for tail in sorted(set(permutations(signals.prior[10:]))):
        _, _, live, requests = replay_order(signals.prior[:10] + list(tail))
        count[live, any(r.after3 for r in requests), any(r.marked for r in requests)] += 1
    assert count == {(False, False, False): 910, (False, True, False): 218,
                     (True, False, False): 56, (True, True, False): 76}
    print("Changed orders with actual repeats (all hit, earlier rule, marked):", dict(count))


def outcomes(old, log, notes, queue, requests=()):
    # The agenda is fixed. The current notes and currently possible
    # meetings are recomputed after every step, including actual repeats.
    choices = [(pair, queue) for pair in sorted((x, y) for y, x in notes.items())
               if signals.step(log, pair)[1]]
    if queue:
        choices.append((queue[0], queue[1:]))
    if not choices:
        yield old, log, notes, requests
    for pair, rest in choices:
        field, new, owed, repeat = advance(old, log, notes, pair)
        assert 2 * len(rest) + len(owed) < 2 * len(queue) + len(notes)
        step = ()
        if repeat:
            # First attempt used the level *after* the repeat. The new
            # reading uses the incoming bit at the time of the request.
            step = (request(len(rest), old, field, pair),)
        yield from outcomes(field, new, owed, rest, requests + step)


def shared_marks(field, k):
    """Premises shared by lastWord and handback in the Lean proof."""
    marks = {i: (sent, level) for i, sent, level in standing.packed(field)}
    assert marks[k] == (True, 2) and not marks[u][0] and not marks[v][0]
    assert all(marks[i][1] != 2 for i in standing.stock - {f})
    assert all(marks[i][1] == 3 for i in (d, g, h))
    return marks


def before_first(old, log, k):
    """Even two changes mean that the first sender is no longer fresh."""
    marks = shared_marks(old, k)
    assert not marks[a][0] and marks[c][0] and marks[f] == (True, 0)
    for changes in ([], [signals.AH], [signals.AH, signals.AH]):
        queue = changes + [signals.AF, signals.AF, signals.CF]
        (field, new, owed, requests), = outcomes(old, log, {}, queue)
        assert [r.queued for r in requests if r.marked] == ([] if changes else [0])
        assert not owed and signals.ready(new)
        updated = shared_marks(field, k)
        assert updated[f] == (True, 2 if changes else 3)
        assert standing.speakers(field) == ({k, f} if changes else {k})
        assert standing.safe(field, k) == (not changes)

    # Interchange two round trips, one for each goal. Equal full local
    # words here retain every L and every received parity since the last
    # birth. They do not contain partner names or a global clock.
    first = [signals.ED, signals.ED, signals.AF, signals.AF, signals.CF]
    second = [signals.AH, signals.AH, signals.AF, signals.AF, signals.CF]
    (one, x, nx, left), = outcomes(old, log, {}, first + second)
    (two, y, ny, right), = outcomes(old, log, {}, second + first)
    assert [r.queued for r in left if r.marked] == [len(second), 0]
    assert not any(r.marked for r in right)
    assert [r.queued for r in right if r.sent] == [len(first), 0]
    assert one[k] == old[k] == two[k] and x[k] == log[k] == y[k]
    assert not nx and not ny and x == y and x.keys() == log.keys() and signals.ready(x)
    assert x[f] == "L01100110"
    assert standing.packed(one) ^ standing.packed(two) == {
        (f, True, 3), (f, True, 2)}
    assert standing.safe(one, k) and standing.speakers(two) == {k, f}


def restore(old, log, k, target):
    """Check the two failing requests and the handback invariant."""
    assert k == mul(g, f) and log.keys() == target - {b}
    ways = {p for p in signals.options(log) if mul(*p) == b}
    assert ways == {(k, f), (u, d), (g, u)}
    for p in ways:
        field, new, owed, repeat = advance(old, log, {}, p)
        assert not owed and not repeat and new.keys() == target
        assert standing.speakers(field) == {k}
        # Old question about u, resuming just the original protocol.
        later, hits = standing.apply(field, [(k, u), (k, u)])
        assert all(hits)
        assert standing.speakers(later) == ({k, u} if p == (u, d) else {k})
        # New response, starting with a round with no hidden changes.
        end = signals.quiet(new, [signals.AF, signals.AF])
        end, hit, reply = signals.step(end, signals.CF)
        assert hit and v not in end
        assert bool(reply) == (p != (k, f))
        assert signals.ready(new) == (p != (k, f))
        assert standing.safe(field, k) == (p != (u, d))
        if p == (g, u):
            assert shared_marks(field, k)[f][1] == 3
        if p == (u, d):
            # Immediate handback fails. A round starting with a change
            # of u clears its old mark, even if it is put back at once.
            for changes in ([signals.ED], [signals.ED, signals.ED]):
                queue = changes + [signals.AF, signals.AF, signals.CF]
                (done, log2, pending, _), = outcomes(field, new, {}, queue)
                assert not pending and signals.ready(log2) and standing.safe(done, k)
                assert (u in done) == (len(changes) == 2)


def run(swapped):
    start = signals.quiet(dict.fromkeys(signals.initial, ""), standing.making)
    paths, cases = Counter(), Counter()
    passive, mixed = Counter(), Counter()
    offered = Counter()
    before_only = 0
    for k, queue, _, _ in standing.variants(swapped):
        target = standing.stock | {k} | standing.goals
        # Compare schedules, not path indices. Active replies can
        # change whether an invitation exists or is ever executable.
        before = set()
        for _, _, trace in standing.runs(standing.origin, {}, queue):
            previous = start
            for p in signals.interleaved(queue, trace):
                previous = signals.step(previous, p)[0]
            before.add(signals.ready(previous))
        assert len(before) == 1
        earlier, = before
        passive[earlier] += 1
        results = set()
        for old, log, notes, requests in outcomes(standing.origin, start, {}, queue):
            early = bool(requests)
            assert all(not r.sent for r in requests)
            before_only += any(r.before3 for r in requests)
            offered[early, any(r.after3 for r in requests), any(r.marked for r in requests)] += 1
            can_return = not notes and standing.safe(old, k) and old.keys() == target
            can_enter = not notes and signals.ready(log)
            assert signals.ready(log) == (
                signals.trial(log, signals.ED) and signals.trial(log, signals.AH))
            if can_enter and can_return:
                before_first(old, log, k)
            if can_enter and not can_return:
                assert not earlier
                restore(old, log, k, target)
            assert not (early and can_return and can_enter)
            results.add((can_return, can_enter))
            paths[can_return, can_enter] += 1
        assert results
        if len(results) > 1:
            mixed[frozenset(results)] += 1
        cases[earlier, all(old for old, _ in results), all(new for _, new in results)] += 1
    assert paths == (Counter({(True, True): 36, (True, False): 663,
                              (False, True): 52, (False, False): 683}) if swapped else
                     Counter({(True, True): 114, (True, False): 687,
                              (False, True): 30, (False, False): 571}))
    totals = tuple(cases[t] for t in [(True, True, True), (True, False, False),
                   (False, True, False), (False, False, True), (False, False, False)])
    assert sum(totals) == sum(cases.values()) == 1008
    assert mixed == {frozenset({(True, False), (False, False)}): 42}
    assert passive[True] == (62 if swapped else 162)
    assert sum(paths.values()) == (1434 if swapped else 1402)
    assert offered == {(False, False, False): 699 if swapped else 801,
                       (True, True, False): 735 if swapped else 601}
    assert before_only == (576 if swapped else 458)
    print("Invitation paths (repeat, earlier rule, marked):", dict(offered),
          "testing the level before without the incoming bit:", before_only)
    assert totals == ((30, 32, 438, 52, 456) if swapped else (96, 66, 444, 30, 372))
    print("Swapped" if swapped else "Original", "actual paths (old, new):", dict(paths))
    print("Schedules (passive entry, old retained, new entry):", dict(cases))
    print(f"{passive[True]} schedules permit passive entry. "
          f"Verified both orders of two rounds on {paths[True, True]} paths "
          f"and all three replacements for b on {paths[False, True]} paths.")


def first_mark(order):
    """Physical clock. Read no contact after the first marked repeat."""
    old, log = standing.initial, dict.fromkeys(signals.initial, "")
    clock = 0
    for pair in order:
        after, log, owed, repeat = advance(old, log, {}, pair)
        assert not owed
        clock += 1 + int(repeat)
        if repeat and request(0, old, after, pair).marked:
            return clock
        old = after
    return None


class Frame(NamedTuple):
    field: dict
    odd: bool
    requested: bool
    owed: bool
    sent: bool


def beats(order):
    """One row per contact, including the inside of each repeated pair."""
    old, log = standing.initial, dict.fromkeys(signals.initial, "")
    marked = requested = False
    yield Frame(old, False, False, False, False)
    for pair in order:
        log, hit, repeat = signals.step(log, pair)
        after, tape = standing.apply(old, [pair])
        assert hit and tape == [True] and after.keys() == log.keys()
        assert not repeat or pair[1] == f
        requested |= repeat and request(0, old, after, pair).marked
        yield Frame(after, bool(signals.reading(log.get(f, ""))[2]), requested, repeat, marked)
        if repeat:
            log, hit, again = signals.step(log, pair)
            after, tape = standing.apply(after, [pair])
            assert hit and not again and tape == [True] and after.keys() == log.keys()
            marked = requested
            yield Frame(after, bool(signals.reading(log[f])[2]), requested, False, marked)
        old = after


def at(frames, t):
    return frames[min(max(t, 0), len(frames)-1)]


def heard_by_beat(frames, delay, due):
    return [at(frames, t-delay).sent for t in range(due+1)]


def receive(slots, opening, due, consents, waiting, heard):
    """Return the first passage on the physical clock, or no passage."""
    votes = set()
    for now, event in enumerate(slots, opening + 1):
        if now > due or event == "tick":
            return None
        if event == "restart":
            votes.clear()
            continue
        if event == waiting and not heard[now]:
            continue
        if event in consents:
            votes.add(event)
        if votes >= {1, 3}:
            return now
    return None


schedules = ((1, 1, 3, "tick"), (3, 1, "tick"))


def check_delivery():
    # AfterDeparture.schedule false and true, and its expired alternative.
    expired = (1, "tick", "restart", 1, 3)
    checks = 0
    for size in range(4):
        for early in product((signals.ED, signals.AH), repeat=size):
            for extra in range(3):
                first = list(early) + [signals.AF] * (2 + 2*extra) + [signals.CF]
                more = [signals.AH, signals.AF, signals.AF, signals.CF]
                completion = first_mark(signals.prior + first)
                assert first_mark(signals.prior + first + more) == completion
                expected = 21 + size + 2*extra
                good = signals.AH not in early
                assert completion == (expected if good else None)
                frames = list(beats(signals.prior + first + more))
                for delay in (0, 1, 3):
                    heard = heard_by_beat(frames, delay, expected + delay + 4)
                    assert all(bit == (completion is not None and t >= completion + delay)
                               for t, bit in enumerate(heard))
                    for waiting, last in ((1, 2), (3, 1)):
                        for consents in (set(), {1}, {3}, {1, 3}):
                            for due in range(expected + delay - 1, expected + delay + 5):
                                openings = [0, *range(expected + delay - 5, due + 2)]
                                achieved = {}
                                for opening in openings:
                                    args = opening, due, consents, waiting, heard
                                    times = [receive(w, *args) for w in schedules]
                                    both = None not in times
                                    achieved[opening] = both
                                    assert both == (good and consents == {1, 3}
                                                    and opening + 3 <= due
                                                    and expected + delay <= opening + last)
                                    assert receive(expired, *args) is None
                                    checks += 1
                                assert any(achieved.values()) == achieved[due-3] == (
                                    good and consents == {1, 3}
                                    and expected + delay + 3 - last <= due)
    print(f"{checks} timed ballot comparisons, including consent, arrival and expiry.")


def check_old_actions(field, seen):
    """Actually ask, toggle and change speaker. Never delete the extra item."""
    key = frozenset(field.items())
    if key in seen:
        return
    seen.add(key)
    extra = mul(*signals.AF)
    k = signals.k
    assert standing.speakers(field) == {k}
    if extra in field:
        assert field[extra] == (False, ())
        assert not standing.safe(field, k)
    assert standing.safe({x: v for x, v in field.items() if x != extra}, k)
    for pair in standing.pairs:
        changed, tape = standing.apply(field, [pair])
        assert tape == [True] and field.keys() ^ changed.keys() == {mul(*pair)}
        assert standing.speakers(changed) == {k}
        answer = handle(field, pair)
        assert answer.keys() == field.keys() | {mul(*pair)}
    vacant, tape = standing.apply(field, [standing.options[k][0]])
    assert tape == [True] and vacant.keys() == field.keys() - {k}
    assert not standing.speakers(vacant)
    for new, (birth, left, right) in standing.options.items():
        for order in set(permutations((left, left, right, right))):
            after, tape = standing.apply(vacant, [birth, *order])
            assert all(tape) and after.keys() == vacant.keys() | {new}
            assert standing.speakers(after) == {new}


def choose(frames, due, delay, back, last):
    # Read at the earlier of the two possible openings, before any vote.
    t = due - back - 4
    row = at(frames, t)
    return t if (last <= delay + back or row.requested or (back == 1 and not row.odd)) else t+1


def stop_dispatch(order, when):
    """Let one action, including any requested repeat, finish before stopping."""
    old, log = standing.initial, dict.fromkeys(signals.initial, "")
    clock = 0
    for pair in order:
        if clock >= when:
            break
        old, log, asked, repeat = advance(old, log, {}, pair)
        assert not asked and old.keys() == log.keys()
        clock += 1 + int(repeat)
    return max(clock, when), old


def check_switch():
    # Do not use the time formula to find the first vote or the moment to switch.
    checks, openings = 0, 0
    seen = set()
    suffix = [signals.AF, signals.AF, signals.CF]
    tails = [[], [signals.AH] + suffix, suffix + suffix]
    tails.extend([signals.ED]*n + suffix for n in range(10))
    for size in range(4):
        for changes in product((signals.ED, signals.AH), repeat=size):
            for extra in range(3):
                base = signals.prior + list(changes) + [signals.AF]*(2 + 2*extra) + [signals.CF]
                rows = [list(beats(base + tail)) for tail in tails]
                T = 21 + size + 2*extra
                good = signals.AH not in changes
                for tail, frames in zip(tails, rows):
                    assert at(frames, T-3).odd and not at(frames, T-2).odd
                    assert next((t for t, r in enumerate(frames) if r.requested), None) == (
                        T-1 if good else None)
                    assert next((t for t, r in enumerate(frames) if r.sent), None) == (
                        T if good else None)
                    for t, row in enumerate(frames):
                        if row.sent:
                            check_old_actions(row.field, seen)
                            end, result = stop_dispatch(base + tail, t)
                            assert end == t + int(row.owed)
                            assert result == at(frames, end).field and not at(frames, end).owed
                    assert stop_dispatch(base + tail, len(frames)+1) == (
                        len(frames)+1, frames[-1].field)
                for delay, back in product(range(4), repeat=2):
                    for waiting, last in ((1, 2), (3, 1)):
                        threshold = T + delay + back + (3-last) + int(last <= delay + back)
                        horizon = threshold + 2
                        heard = [heard_by_beat(fm, delay, horizon) for fm in rows]
                        worst = {}
                        for k in range(horizon-back-2):
                            endings = []
                            for frames, arrivals in zip(rows, heard):
                                for slots in schedules:
                                    j = receive(slots, k, horizon, {1, 3}, waiting, arrivals)
                                    if j is None:
                                        endings.append(None)
                                        continue
                                    assert j == k + (3 if slots == schedules[0] else 2)
                                    cut = j + back
                                    end = cut + int(at(frames, cut).owed)
                                    assert at(frames, end).sent and not at(frames, end).owed
                                    assert standing.speakers(at(frames, end).field) == {signals.k}
                                    endings.append(end)
                            if None not in endings:
                                worst[k] = max(endings)
                            assert (k in worst) == (good and T + delay <= k + last)
                            if k in worst:
                                assert worst[k] == k + 3 + back + int(T <= k + back)
                            openings += 1
                        for due in range(threshold-1, horizon+1):
                            possible = {k for k, end in worst.items() if end <= due}
                            assert bool(possible) == (good and due >= threshold)
                            picked = {choose(fm, due, delay, back, last) for fm in rows}
                            if possible:
                                assert len(picked) == 1 and picked <= possible
                            if size < 2 and extra == 0 and waiting == 1 and good and due == 24:
                                if delay + back == 1:
                                    assert possible == {20+size-back}
                            checks += 1
    short, long = (list(beats(signals.prior + early + suffix)) for early in ([], [signals.ED]))
    assert not any(x.requested for fm in (short, long) for x in fm[:20])
    assert short[17].field[f] == long[17].field[f] == (True, ())
    assert short[19].field[f][1] == (False, True) and long[19].field[f][1] == (False,)
    assert not short[19].odd and long[19].odd
    assert not any(x.sent for fm in (short, long) for x in fm[:21])
    extra_pair = list(beats(signals.prior + [signals.AF]*2 + suffix))
    assert short[:20] == extra_pair[:20]
    assert choose(short, 24, 0, 1, 2) == choose(extra_pair, 24, 0, 1, 2) == 19
    assert short[21].sent and not extra_pair[22].sent and extra_pair[23].sent
    for early, expected_stop in (([], 25), ([signals.ED], 24)):
        order = signals.prior + suffix + early + suffix
        assert stop_dispatch(order, 24)[0] == expected_stop
    print(f"{checks} switch deadlines, {openings} openings, {len(tails)} finite suffixes. "
          f"Replayed all old single events at {len(seen)} distinct marked states.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are active.")
    check_signals()
    check_delivery()
    check_switch()
    run(False)
    run(True)
