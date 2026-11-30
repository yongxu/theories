"""Independent enumeration of the frozen funded run and two-rest pulse costs."""


def run(steps, *, capacity=5, request_for=lambda success: success + 1,
        match=False, renew=True, restart=True, clear=True):
    drawing, success, reserve = True, 0, capacity
    states, takes = [], []
    for _ in range(steps):
        states.append((drawing, success, reserve))
        request = request_for(success)
        supply = request if match else request_for(0)
        paid = min(request, reserve + supply) if drawing else 0
        takes.append(paid)
        if drawing:
            success += paid
            reserve += supply - paid
            drawing = reserve > 0
        elif renew:
            if clear:
                success = 0
            reserve = min(capacity, reserve + 1)
            drawing = restart and reserve == capacity
    return states, takes


def pushes(threshold):
    def end(x):
        for _ in range(5):
            x = 0 if x < threshold else 5
        return x

    return (next(d for d in range(6) if end(5 - d) == 0),
            next(d for d in range(6) if end(d) == 5))


states, takes = run(19)
first_drop = next(t for t in range(1, 5) if takes[t] < takes[t - 1])
first_empty = next(t for t, (_, _, r) in enumerate(states) if r == 0)
assert takes[:5] == [1, 2, 4, 2, 0]
assert (first_drop, first_empty) == (3, 4)
assert states[4] == (False, 9, 0) and states[9] == states[18] == states[0]
assert all(r == 5 for _, _, r in run(19, match=True)[0])
assert all(x == (False, 9, 0) for x in run(19, renew=False)[0][4:])
assert all(x == (False, 0, 5) for x in run(19, restart=False)[0][9:])
pulses = [pushes(t) for t in (2, 3, 4)]
assert pulses == [(4, 2), (3, 3), (2, 4)]
print(f'paid {takes[:5]}, first decline at {first_drop}, first empty at {first_empty}, returns at 9 and 18')
print(f'H=5, thresholds 2, 3, 4, (down, up) = {pulses}')

assert run(5, capacity=10)[1] == [1, 2, 4, 7, 0]
assert run(10, clear=False)[0][9] == (True, 9, 5)
count = 0
for base in range(1, 5):
    for slope in range(1, 5):
        def request_for(success):
            return base + slope * success

        for capacity in range(1, 41):
            states, takes = run(capacity + 3, capacity=capacity, request_for=request_for)
            empty = next(i for i, (_, _, reserve) in enumerate(states) if reserve == 0)
            assert 2 <= empty <= capacity + 1 and takes[0] < takes[1] and takes[empty] == 0
            for i in range(1, empty):
                _, success, reserve = states[i]
                previous = takes[i - 1]
                assert (takes[i] < previous) == (states[i - 1][2] + 2 * base < 2 * previous)
                if request_for(success) > reserve + base:
                    assert takes[i] == reserve + base and i + 1 == empty
            count += 1
print(f'Exact fall and clipping checked on {count} courses; capacity ten rises to the stop.')
